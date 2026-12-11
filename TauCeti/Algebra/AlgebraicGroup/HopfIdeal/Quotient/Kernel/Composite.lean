/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tensor
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.FinitePresentation
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.RingTheory.RingHom.Quotient

/-!
# Kernels of composite affine group morphisms

For affine group morphisms `G → H → Q`, restriction gives `ker(G → Q) → ker(H → Q)`.
Its scheme-theoretic kernel is `ker(G → H)`. If `G → H` is faithfully flat and finitely
presented, so is this restriction, giving the short exact sequence of kernels in the fppf
topology. We construct the restriction in Hopf coordinates and identify its kernel ideal.

All statements hold over an arbitrary commutative base ring, including for nonreduced groups.
The coordinates of the restriction are obtained by base change along the quotient defining
`ker(H → Q)`.

The restriction is also a base change of `G → H` in a second way. In coordinates, let `f : H ⟶ K`
and `g : K ⟶ L`. The kernel-pair equivalence `TauCeti.CommHopfAlgCat.kernelPairTensorEquiv` of `f`
base changes along `g` to an equivalence `L ⊗[H] K ≃ₐ[L] L ⊗[R] (K ⧸ kernelHopfIdeal f)`
(`TauCeti.CommHopfAlgCat.kernelPairMixedEquiv`). Together with the kernel-pair equivalence of
`f ≫ g` it identifies the base change `L ⊗[H] g` of `g` with the base change to `L` of
`kernelCompositeMap f g` (`TauCeti.CommHopfAlgCat.kernelPairTensorEquiv_comp_lTensor`). Hence a
property of `g` that descends along `H → L` can be tested on the restriction to kernels. As a
first consequence, the restriction is injective on coordinate algebras when `g` is and `L` is flat
over `H` (`CommHopfAlgCat.Hom.kernelCompositeMap_injective`).

## References

* J. S. Milne, *Algebraic Groups* (2017), §5, exact sequences of affine groups.
-/

public section

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v

variable {R : Type u} [CommRing R] {H K L : _root_.CommHopfAlgCat.{v} R}

/-- The coordinate morphism of the restriction `ker(Spec L → Spec H) → ker(Spec K → Spec H)`
of the group morphism represented by `g`. -/
noncomputable def kernelCompositeMap (f : H ⟶ K) (g : K ⟶ L) :
    quotient K (kernelHopfIdeal f) ⟶ quotient L (kernelHopfIdeal (f ≫ g)) :=
  liftQuotient (kernelHopfIdeal f) (g ≫ mkQuotient L (kernelHopfIdeal (f ≫ g))) (by
    intro x hx
    apply (mkQuotient_eq_zero_iff L (kernelHopfIdeal (f ≫ g)) (g.hom x)).mpr
    rw [kernelHopfIdeal_comp]
    exact HopfIdeal.mem_map_of_mem g.hom (HopfIdeal.mem_toIdeal.mp hx))

/-- The restriction on kernels sends a quotient representative to the class of its image. -/
@[simp]
theorem kernelCompositeMap_mk (f : H ⟶ K) (g : K ⟶ L) (x : K) :
    (kernelCompositeMap f g).hom (Ideal.Quotient.mk (kernelHopfIdeal f).toIdeal x) =
      Ideal.Quotient.mk (kernelHopfIdeal (f ≫ g)).toIdeal (g.hom x) := by
  exact (liftQuotient_mk (kernelHopfIdeal f)
    (g ≫ mkQuotient L (kernelHopfIdeal (f ≫ g))) _ x).trans
    (mkQuotient_apply L (kernelHopfIdeal (f ≫ g)) (g.hom x))

/-- Restriction to kernels commutes with their inclusions into the ambient groups. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_kernelCompositeMap (f : H ⟶ K) (g : K ⟶ L) :
    mkQuotient K (kernelHopfIdeal f) ≫ kernelCompositeMap f g =
      g ≫ mkQuotient L (kernelHopfIdeal (f ≫ g)) := by
  exact mkQuotient_comp_liftQuotient _ _ _

/-- Restriction along the identity is the identity after identifying its target quotient. -/
@[simp]
theorem kernelCompositeMap_id (f : H ⟶ K) :
    kernelCompositeMap f (𝟙 K) =
      eqToHom (congrArg (quotient K)
        (congrArg kernelHopfIdeal (Category.comp_id f)).symm) := by
  apply mkQuotient_hom_ext
  rw [mkQuotient_comp_kernelCompositeMap, Category.id_comp]
  exact (mkQuotient_comp_eqToHom (congrArg kernelHopfIdeal (Category.comp_id f))).symm

/-- Successive restrictions agree with restriction along the composite, after identifying
the target quotients by associativity. -/
@[simp]
theorem kernelCompositeMap_comp {M : _root_.CommHopfAlgCat.{v} R}
    (f : H ⟶ K) (g : K ⟶ L) (h : L ⟶ M) :
    kernelCompositeMap f g ≫ kernelCompositeMap (f ≫ g) h =
      kernelCompositeMap f (g ≫ h) ≫ eqToHom (congrArg (quotient M)
        (congrArg kernelHopfIdeal (Category.assoc f g h)).symm) := by
  apply mkQuotient_hom_ext
  simp only [← Category.assoc, mkQuotient_comp_kernelCompositeMap]
  simp only [Category.assoc, mkQuotient_comp_kernelCompositeMap, mkQuotient_comp_eqToHom]

/-- The kernel of the restriction on composite kernels is the original kernel, viewed as a
closed subgroup of the composite kernel. -/
@[simp]
theorem kernelHopfIdeal_kernelCompositeMap (f : H ⟶ K) (g : K ⟶ L) :
    kernelHopfIdeal (kernelCompositeMap f g) =
      (kernelHopfIdeal g).map (mkQuotient L (kernelHopfIdeal (f ≫ g))).hom := by
  rw [← kernelHopfIdeal_comp_of_surjective (mkQuotient K (kernelHopfIdeal f))
    (mkQuotient_surjective K (kernelHopfIdeal f)), mkQuotient_comp_kernelCompositeMap]
  exact kernelHopfIdeal_comp g _

/-- The scheme-theoretic kernel of the restriction on composite kernels is isomorphic to
the original kernel, including its possibly nonreduced scheme structure. -/
noncomputable def kernelCompositeKernelIso (f : H ⟶ K) (g : K ⟶ L) :
    quotient (quotient L (kernelHopfIdeal (f ≫ g)))
        (kernelHopfIdeal (kernelCompositeMap f g)) ≅ quotient L (kernelHopfIdeal g) :=
  quotientIsoOfKerOfSurjectiveEq (quotientMapOfLe L (kernelHopfIdeal_comp_le f g))
    (quotientMapOfLe_surjective L (kernelHopfIdeal_comp_le f g)) (by
      rw [kernelHopfIdeal_kernelCompositeMap]
      exact kerOfSurjective_quotientMapOfLe L (kernelHopfIdeal_comp_le f g))

/-- The kernel identification respects the inclusion into the composite kernel. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_kernelCompositeKernelIso_hom (f : H ⟶ K) (g : K ⟶ L) :
    mkQuotient (quotient L (kernelHopfIdeal (f ≫ g)))
        (kernelHopfIdeal (kernelCompositeMap f g)) ≫ (kernelCompositeKernelIso f g).hom =
      quotientMapOfLe L (kernelHopfIdeal_comp_le f g) :=
  mkQuotient_comp_quotientIsoOfKerOfSurjectiveEq_hom _ _ _

/-- Properties stable under base change pass to the restriction on composite kernels. -/
private theorem kernelCompositeMap_property
    {P : ∀ {A B : Type v} [CommRing A] [CommRing B], (A →+* B) → Prop}
    (hP : RingHom.IsStableUnderBaseChange P) (hiso : RingHom.RespectsIso P)
    (f : H ⟶ K) (g : K ⟶ L) (hg : P g.hom.toAlgHom.toRingHom) :
    P (kernelCompositeMap f g).hom.toAlgHom.toRingHom := by
  let I := (kernelHopfIdeal f).toIdeal
  have he : (kernelHopfIdeal (f ≫ g)).toIdeal = I.map g.hom.toAlgHom.toRingHom := by
    rw [kernelHopfIdeal_comp, HopfIdeal.map_toIdeal]
    rfl
  let e := Ideal.quotientEquivAlgOfEq L he.symm
  have hp := hiso.left (Ideal.quotientMap (I.map g.hom.toAlgHom.toRingHom)
    g.hom.toAlgHom.toRingHom Ideal.le_comap_map) e.toRingEquiv
    (hP.quotientMap g.hom.toAlgHom.toRingHom I hg)
  convert hp using 1
  ext x
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, e]
  exact kernelCompositeMap_mk f g x

/-- A faithfully flat affine group morphism remains faithfully flat on composite kernels. -/
theorem faithfullyFlat_kernelCompositeMap (f : H ⟶ K) (g : K ⟶ L)
    (hg : g.hom.toAlgHom.toRingHom.FaithfullyFlat) :
    (kernelCompositeMap f g).hom.toAlgHom.toRingHom.FaithfullyFlat :=
  kernelCompositeMap_property RingHom.FaithfullyFlat.isStableUnderBaseChange
    RingHom.FaithfullyFlat.respectsIso f g hg

/-- A finitely presented affine group morphism remains finitely presented on composite kernels. -/
theorem finitePresentation_kernelCompositeMap (f : H ⟶ K) (g : K ⟶ L)
    (hg : g.hom.toAlgHom.toRingHom.FinitePresentation) :
    (kernelCompositeMap f g).hom.toAlgHom.toRingHom.FinitePresentation :=
  kernelCompositeMap_property RingHom.finitePresentation_isStableUnderBaseChange
    RingHom.finitePresentation_respectsIso f g hg

section KernelPair

variable (f : H ⟶ K) (g : K ⟶ L)

/-- The coordinate algebra of `Spec L ×_{Spec H} Spec K` is the tensor product of `L` with the
coordinate algebra of the kernel of `Spec K → Spec H`: the base change along `g` of the
kernel-pair equivalence of `f`. On points it sends `(x, n)` to `(x, g(x) n)`. -/
noncomputable def kernelPairMixedEquiv :
    letI := f.hom.toAlgHom.toAlgebra
    letI := g.hom.toAlgHom.toAlgebra
    letI := (f ≫ g).hom.toAlgHom.toAlgebra
    L ⊗[H] K ≃ₐ[L] L ⊗[R] (K ⧸ (kernelHopfIdeal f).toIdeal) := by
  letI := f.hom.toAlgHom.toAlgebra
  letI := g.hom.toAlgHom.toAlgebra
  letI := (f ≫ g).hom.toAlgHom.toAlgebra
  haveI : IsScalarTower H K L := f.isScalarTower_toAlgebra_comp g
  exact ((Algebra.TensorProduct.baseChangeTowerAlgEquiv H K K L).symm.trans
    (Algebra.TensorProduct.congr AlgEquiv.refl (kernelPairTensorEquiv f))).trans
    (Algebra.TensorProduct.baseChangeTowerAlgEquiv R K (K ⧸ (kernelHopfIdeal f).toIdeal) L)

/-- On pure tensors, the base-changed kernel-pair equivalence multiplies the first factor by the
image of the comultiplication of the second under `g ⊗ π`, where `π` is the quotient map onto the
coordinate algebra of the kernel of `f`. -/
@[simp]
theorem kernelPairMixedEquiv_tmul (x : L) (y : K) :
    letI := f.hom.toAlgHom.toAlgebra
    letI := g.hom.toAlgHom.toAlgebra
    letI := (f ≫ g).hom.toAlgHom.toAlgebra
    kernelPairMixedEquiv f g (x ⊗ₜ[H] y) =
      (x ⊗ₜ[R] (1 : K ⧸ (kernelHopfIdeal f).toIdeal)) *
        Algebra.TensorProduct.map g.hom.toAlgHom
          (Ideal.Quotient.mkₐ R (kernelHopfIdeal f).toIdeal) (Coalgebra.comul (R := R) y) := by
  let := f.hom.toAlgHom.toAlgebra
  let := g.hom.toAlgHom.toAlgebra
  let := (f ≫ g).hom.toAlgHom.toAlgebra
  have : IsScalarTower H K L := f.isScalarTower_toAlgebra_comp g
  have hg : IsScalarTower.toAlgHom R K L = g.hom.toAlgHom :=
    AlgHom.ext fun z ↦ by simp [RingHom.algebraMap_toAlgebra]
  -- The second tower comparison sends `1 ⊗ t` to the image of `t` under `g ⊗ id`. The last goal
  -- closes by reflexivity because `Algebra.TensorProduct.rTensor _ g` is an abbreviation of
  -- `Algebra.TensorProduct.map g (AlgHom.id R _)`.
  have hone (t : K ⊗[R] (K ⧸ (kernelHopfIdeal f).toIdeal)) :
      Algebra.TensorProduct.baseChangeTowerAlgEquiv R K (K ⧸ (kernelHopfIdeal f).toIdeal) L
        ((1 : L) ⊗ₜ[K] t) =
      Algebra.TensorProduct.map g.hom.toAlgHom (AlgHom.id R _) t := by
    rw [← Algebra.TensorProduct.baseChangeTowerAlgEquiv_symm_rTensor R K
      (K ⧸ (kernelHopfIdeal f).toIdeal) L t, AlgEquiv.apply_symm_apply, hg]
  -- Hence it sends `x ⊗ t = x • (1 ⊗ t)` to `(x ⊗ 1)` times that image, by linearity over `L`.
  have htower (t : K ⊗[R] (K ⧸ (kernelHopfIdeal f).toIdeal)) :
      Algebra.TensorProduct.baseChangeTowerAlgEquiv R K (K ⧸ (kernelHopfIdeal f).toIdeal) L
        (x ⊗ₜ[K] t) =
      (x ⊗ₜ[R] 1) * Algebra.TensorProduct.map g.hom.toAlgHom (AlgHom.id R _) t := by
    have hx : x ⊗ₜ[K] t = x • ((1 : L) ⊗ₜ[K] t) := by simp [TensorProduct.smul_tmul']
    rw [hx, map_smul, hone]
    simp [Algebra.smul_def]
  rw [kernelPairMixedEquiv]
  simp only [AlgEquiv.trans_apply, Algebra.TensorProduct.baseChangeTowerAlgEquiv_symm_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
    AlgEquiv.coe_refl, id_eq, kernelPairTensorEquiv_tmul, ← Algebra.TensorProduct.one_def,
    one_mul, htower]
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, AlgHom.id_comp]

/-- The kernel-pair equivalences intertwine the base change `L ⊗ g` of `g` along `f ≫ g` with
the base change to `L` of the restriction of `g` to kernels. -/
theorem kernelPairTensorEquiv_comp_lTensor :
    letI := f.hom.toAlgHom.toAlgebra
    letI := g.hom.toAlgHom.toAlgebra
    letI := (f ≫ g).hom.toAlgHom.toAlgebra
    haveI : IsScalarTower H K L := f.isScalarTower_toAlgebra_comp g
    (kernelPairTensorEquiv (f ≫ g)).toAlgHom.comp
        (Algebra.TensorProduct.lTensor (S := L) L (IsScalarTower.toAlgHom H K L)) =
      (Algebra.TensorProduct.map (AlgHom.id L L) (kernelCompositeMap f g).hom.toAlgHom).comp
        (kernelPairMixedEquiv f g).toAlgHom := by
  let := f.hom.toAlgHom.toAlgebra
  let := g.hom.toAlgHom.toAlgebra
  let := (f ≫ g).hom.toAlgHom.toAlgebra
  have : IsScalarTower H K L := f.isScalarTower_toAlgebra_comp g
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · ext y
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, AlgEquiv.coe_toAlgHom,
      kernelPairMixedEquiv_tmul, Algebra.TensorProduct.map_tmul]
    have hy : IsScalarTower.toAlgHom H K L y = g.hom y := by
      simp [RingHom.algebraMap_toAlgebra]
    simp only [AlgHom.id_apply, hy, kernelPairTensorEquiv_tmul, ← Algebra.TensorProduct.one_def,
      one_mul]
    rw [← CoalgHomClass.map_comp_comul_apply g.hom y]
    generalize Coalgebra.comul (R := R) y = t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      simpa using congrArg (fun z ↦ g.hom a ⊗ₜ[R] z) (kernelCompositeMap_mk f g b).symm
    | add s t hs ht => simp only [map_add, hs, ht]

end KernelPair

/-- If `L` is flat over `H` and `g : K ⟶ L` is injective, then the restriction of `g` to the
kernels of the morphisms to `Spec H` is injective on coordinate algebras. -/
theorem _root_.CommHopfAlgCat.Hom.kernelCompositeMap_injective (f : H ⟶ K) (g : K ⟶ L)
    (hfg : (f ≫ g).hom.toAlgHom.toRingHom.Flat) (hg : Function.Injective g.hom) :
    Function.Injective (kernelCompositeMap f g).hom := by
  let := f.hom.toAlgHom.toAlgebra
  let := g.hom.toAlgHom.toAlgebra
  let := (f ≫ g).hom.toAlgHom.toAlgebra
  have : IsScalarTower H K L := f.isScalarTower_toAlgebra_comp g
  have : Module.Flat H L := hfg
  have hl : Function.Injective
      (Algebra.TensorProduct.lTensor (S := L) L (IsScalarTower.toAlgHom H K L)) :=
    Module.Flat.lTensor_preserves_injective_linearMap
      (IsScalarTower.toAlgHom H K L).toLinearMap hg
  have hmap : Function.Injective (Algebra.TensorProduct.map (AlgHom.id L L)
      (kernelCompositeMap f g).hom.toAlgHom) := by
    have hcomp : Function.Injective
        (⇑(Algebra.TensorProduct.map (AlgHom.id L L) (kernelCompositeMap f g).hom.toAlgHom) ∘
          ⇑(kernelPairMixedEquiv f g)) := by
      have hfun : ⇑(Algebra.TensorProduct.map (AlgHom.id L L)
          (kernelCompositeMap f g).hom.toAlgHom) ∘ ⇑(kernelPairMixedEquiv f g) =
          ⇑(kernelPairTensorEquiv (f ≫ g)) ∘
            ⇑(Algebra.TensorProduct.lTensor (S := L) L (IsScalarTower.toAlgHom H K L)) :=
        funext fun t ↦ (AlgHom.congr_fun (kernelPairTensorEquiv_comp_lTensor f g) t).symm
      rw [hfun]
      exact (kernelPairTensorEquiv (f ≫ g)).injective.comp hl
    exact hcomp.of_comp_right (kernelPairMixedEquiv f g).surjective
  intro x x' hxx'
  have h1 : (1 : L) ⊗ₜ[R] x = (1 : L) ⊗ₜ[R] x' := hmap (by simp [hxx'])
  simpa using congrArg (fun t ↦ Algebra.TensorProduct.lid R _
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R L) (AlgHom.id R _) t)) h1

end TauCeti.CommHopfAlgCat
