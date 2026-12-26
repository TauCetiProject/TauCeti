/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ReducedFree
public import TauCeti.Algebra.MonoidAlgebra.Pointed.TensorProduct
public import TauCeti.AlgebraicTopology.CyclicObject.Bar.Algebra.Basic
public import TauCeti.AlgebraicTopology.CyclicObject.Bar.Weight
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import TauCeti.Algebra.Homology.HomologicalComplex.Colimits
import TauCeti.CategoryTheory.Category.Pointed.Limits

/-!
# The cyclic bar construction of a pointed monoid algebra

Let `P` be a monoid with zero and `k` a commutative ring. The nonzero elements of `P` are a basis of
the pointed monoid algebra `k(P)`, so the tuples of nonzero elements of `P` are a basis of the
tensor powers of `k(P)`. The structure maps of the cyclic bar construction multiply neighbouring
entries, insert `1` and rotate, and so they preserve this basis up to zero. Hence the cyclic bar
construction of `k(P)` over `k` is the reduced free `k`-module on the reduced cyclic bar
construction of `P`, as a cyclic module:

```text
B^cy(k(P)/k) ≅ k~[B^cy(P)].
```

More generally, if `k` is an algebra over a commutative ring `R`, then `k(P)` is `k ⊗[R] R(P)`, and
the cyclic bar construction over `R` splits as a degreewise tensor product

```text
B^cy(k(P)/R) ≅ B^cy(k/R) ⊗ R~[B^cy(P)].
```

Both isomorphisms are natural and compatible with the decomposition of `B^cy(P)` into the parts of a
fixed weight. Since they are isomorphisms of cyclic modules, they respect Connes' operator and all
theories defined from the cyclic structure. In particular the Hochschild homology of `k(P)` over `k`
is the reduced homology of `B^cy(P)` with coefficients in `k`, and it is the direct sum of the
reduced homology groups of the weight parts.

The second isomorphism concerns the bar construction with underived tensor powers over `R`. It
computes the derived Hochschild homology of `k` and of `k(P)` over `R` when `k` is flat over `R`.

## Main definitions

* `TauCeti.reducedCyclicBarLinearIso k P`: the isomorphism `k~[B^cy(P)] ≅ B^cy(k(P)/k)`.
* `TauCeti.reducedCyclicBarTensorIso R k P`: the isomorphism
  `B^cy(k/R) ⊗ R~[B^cy(P)] ≅ B^cy(k(P)/R)`.
* `TauCeti.cyclicBarLinearIso k M`: the isomorphism `k[B^cy(M)] ≅ B^cy(k[M]/k)` for a monoid `M`.
* `TauCeti.reducedCyclicBar.isColimitLinearWeightPart`,
  `TauCeti.reducedCyclicBar.isColimitTensorWeightPart`: the weight decompositions of `B^cy(k(P)/k)`
  and `B^cy(k(P)/R)`.
* `TauCeti.ConnesCyclicObject.reducedHomology k n`: the reduced homology of a cyclic pointed set.
* `TauCeti.reducedCyclicBarHomologyIso k P n`: the reduced homology of `B^cy(P)` is the Hochschild
  homology of `k(P)` over `k`.
* `TauCeti.reducedCyclicBar.isColimitHomologyWeightPart`: the weight decomposition of the Hochschild
  homology of `k(P)`.

## Main results

* `TauCeti.reducedCyclicBarLinearIso_hom_naturality`,
  `TauCeti.reducedCyclicBarTensorIso_hom_naturality`,
  `TauCeti.reducedCyclicBarHomologyIso_hom_naturality`: naturality in `P` and, for the splitting
  over a base ring, in `k`.

## References

* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §3 and Lemma 29.
* L. Hesselholt, T. Nikolaus, *Algebraic K-theory of planar cuspidal curves*,
  [arXiv:1903.08295](https://arxiv.org/abs/1903.08295), §1.
* J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §7.4.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite PiTensorProduct
open scoped TensorProduct

universe w u

namespace TauCeti

open ParacyclicCategory (toCyclic barMap)
open ModuleCat (reducedFree reducedFreeMk)

/-! ### The linear splitting -/

section Splitting

variable (k P : Type u) [CommRing k] [MonoidWithZero P]

/-- In a fixed degree, the free module on the nonzero elements of a smash power of `P` is the tensor
power of `k(P)`. -/
private def reducedCyclicBarLinearAppIso (a : CyclicCategory) :
    (reducedFree k).obj ((reducedCyclicBar P).obj (op a)) ≅
      (algebraCyclicBar k (PointedMonoidAlgebra k P)).obj (op a) :=
  (reducedFree k).mapIso (reducedCyclicBar.objIso (op a)) ≪≫
    ((ModuleCat.reducedFreeBasis (R := k)).equiv
      (Basis.piTensorProduct fun _ : Fin (a.len + 1) ↦ PointedMonoidAlgebra.basis k P)
      (Pointed.smashPow.piNePointEquiv (.of (0 : P)) (Fin (a.len + 1))).symm).toModuleIso ≪≫
    (algebraCyclicBar.objIso k _ (op a)).symm

variable {k P} in
private lemma reducedCyclicBarLinearAppIso_hom_mk {a : CyclicCategory} (x : Fin (a.len + 1) → P) :
    (reducedCyclicBarLinearAppIso k P a).hom.hom (reducedFreeMk (reducedCyclicBar.mk x)) =
      algebraCyclicBar.mk k (PointedMonoidAlgebra.of k P ∘ x) := by
  by_cases hx : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := hx
    rw [reducedCyclicBar.mk_eq_point_iff.2 ⟨i, hi⟩, ModuleCat.reducedFreeMk_point, map_zero,
      algebraCyclicBar.mk_eq_zero k i (by simp [hi])]
  · push Not at hx
    let y (i : Fin (a.len + 1)) : {x : P // x ≠ 0} := ⟨x i, hx i⟩
    have h := (ModuleCat.reducedFreeBasis (R := k)).equiv_apply
      (Pointed.smashPow.piNePointEquiv (.of (0 : P)) (Fin (a.len + 1)) y)
      (Basis.piTensorProduct fun _ : Fin (a.len + 1) ↦ PointedMonoidAlgebra.basis k P)
      (Pointed.smashPow.piNePointEquiv (.of (0 : P)) (Fin (a.len + 1))).symm
    rw [Equiv.symm_apply_apply, Basis.piTensorProduct_apply, ModuleCat.reducedFreeBasis_apply,
      Pointed.smashPow.coe_piNePointEquiv_apply] at h
    simp only [PointedMonoidAlgebra.basis_apply] at h
    rw [reducedCyclicBarLinearAppIso, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom,
      ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      ModuleCat.reducedFree_map_mk, reducedCyclicBar.objIso_hom_mk]
    exact (congrArg (algebraCyclicBar.objIso k _ (op a)).inv.hom h).trans
      (algebraCyclicBar.objIso_inv_tprod k _)

/-- **The linear splitting.** The cyclic bar construction of the pointed monoid algebra `k(P)` over
`k` is the cyclic module of reduced chains with coefficients in `k` of the reduced cyclic bar
construction of `P`. The class of a tuple `(x₀, …, xₙ)` corresponds to `x₀ ⊗ ⋯ ⊗ xₙ`. -/
def reducedCyclicBarLinearIso :
    reducedCyclicBar P ⋙ reducedFree k ≅ algebraCyclicBar k (PointedMonoidAlgebra k P) :=
  ConnesCyclicObject.isoMk (fun a ↦ reducedCyclicBarLinearAppIso k P a.unop) fun a b f ↦ by
    refine ModuleCat.reducedFree_hom_ext (reducedCyclicBar.mk_surjective.forall.2 fun x ↦ ?_)
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      Functor.comp_map, ModuleCat.reducedFree_map_mk]
    exact (congrArg _ (congrArg _ (reducedCyclicBar.map_toCyclic_map_mk f x))).trans <|
      (reducedCyclicBarLinearAppIso_hom_mk _).trans <|
        (congrArg _ (ParacyclicCategory.comp_barMap (PointedMonoidAlgebra.of k P) f x)).trans <|
          (algebraCyclicBar.map_toCyclic_map_mk f _).symm.trans
            (congrArg _ (reducedCyclicBarLinearAppIso_hom_mk x).symm)

variable {k P}

/-- The linear splitting sends the generator of a tuple to the pure tensor of its entries. -/
lemma reducedCyclicBarLinearIso_hom_app_mk {a : CyclicCategory} (x : Fin (a.len + 1) → P) :
    ((reducedCyclicBarLinearIso k P).hom.app (op a)).hom
      (reducedFreeMk (reducedCyclicBar.mk x)) =
        algebraCyclicBar.mk k (PointedMonoidAlgebra.of k P ∘ x) := by
  rw [reducedCyclicBarLinearIso, ConnesCyclicObject.isoMk_hom_app]
  exact reducedCyclicBarLinearAppIso_hom_mk x

/-- The inverse of the linear splitting on pure tensors of elements of `P`. -/
lemma reducedCyclicBarLinearIso_inv_app_mk {a : CyclicCategory} (x : Fin (a.len + 1) → P) :
    ((reducedCyclicBarLinearIso k P).inv.app (op a)).hom
      (algebraCyclicBar.mk k (PointedMonoidAlgebra.of k P ∘ x)) =
        reducedFreeMk (reducedCyclicBar.mk x) := by
  rw [← reducedCyclicBarLinearIso_hom_app_mk]
  exact (reducedCyclicBarLinearIso k P).hom_inv_id_app_apply (op a) _

/-- The linear splitting is natural in the monoid with zero. -/
@[reassoc]
lemma reducedCyclicBarLinearIso_hom_naturality {Q : Type u} [MonoidWithZero Q] (φ : P →*₀ Q) :
    Functor.whiskerRight (reducedCyclicBarMap φ) (reducedFree k) ≫
        (reducedCyclicBarLinearIso k Q).hom =
      (reducedCyclicBarLinearIso k P).hom ≫ algebraCyclicBarMap (PointedMonoidAlgebra.map k φ) := by
  refine NatTrans.ext (funext fun ⟨a⟩ ↦ ModuleCat.reducedFree_hom_ext
    (reducedCyclicBar.mk_surjective.forall.2 fun x ↦ ?_))
  rw [NatTrans.comp_app, NatTrans.comp_app, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, reducedCyclicBarLinearIso_hom_app_mk,
    algebraCyclicBarMap_app_mk, Functor.whiskerRight_app, ModuleCat.reducedFree_map_mk,
    reducedCyclicBarMap_app_mk]
  refine (reducedCyclicBarLinearIso_hom_app_mk _).trans (congrArg _ (funext fun i ↦ ?_))
  simp

end Splitting

/-! ### The splitting over a base ring -/

section Tensor

variable (R k P : Type u) [CommRing R] [CommRing k] [Algebra R k] [MonoidWithZero P]

/-- **The splitting over a base ring.** For an algebra `k` over `R`, the cyclic bar construction of
the pointed monoid algebra `k(P)` over `R` is the degreewise tensor product of the cyclic bar
construction of `k` over `R` and the reduced chains with coefficients in `R` of the reduced cyclic
bar construction of `P`. -/
def reducedCyclicBarTensorIso :
    algebraCyclicBar R k ⊗ (reducedCyclicBar P ⋙ reducedFree R) ≅
      algebraCyclicBar R (PointedMonoidAlgebra k P) :=
  (Iso.refl _ ⊗ᵢ reducedCyclicBarLinearIso R P) ≪≫ algebraCyclicBar.tensorIso R k _ ≪≫
    algebraCyclicBarCongr ((PointedMonoidAlgebra.scalarTensorEquiv R k P).restrictScalars R)

variable {R k P}

/-- The splitting over a base ring sends `(c₀ ⊗ ⋯ ⊗ cₙ) ⊗ (x₀, …, xₙ)` to `c₀x₀ ⊗ ⋯ ⊗ cₙxₙ`. -/
lemma reducedCyclicBarTensorIso_hom_app_mk_tmul_mk {a : CyclicCategory} (c : Fin (a.len + 1) → k)
    (x : Fin (a.len + 1) → P) :
    ((reducedCyclicBarTensorIso R k P).hom.app (op a)).hom
      (algebraCyclicBar.mk R c ⊗ₜ reducedFreeMk (reducedCyclicBar.mk x)) =
        algebraCyclicBar.mk R fun i ↦ c i • PointedMonoidAlgebra.of k P (x i) := by
  have h : ((Iso.refl (algebraCyclicBar R k) ⊗ᵢ reducedCyclicBarLinearIso R P).hom.app (op a)).hom
      (algebraCyclicBar.mk R c ⊗ₜ reducedFreeMk (reducedCyclicBar.mk x)) =
        algebraCyclicBar.mk R c ⊗ₜ algebraCyclicBar.mk R (PointedMonoidAlgebra.of R P ∘ x) :=
    -- The tensor product of morphisms of cyclic modules is degreewise the tensor product of linear
    -- maps by definition.
    congrArg (algebraCyclicBar.mk R c ⊗ₜ ·) (reducedCyclicBarLinearIso_hom_app_mk x)
  rw [reducedCyclicBarTensorIso, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app,
    ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, h,
    algebraCyclicBar.tensorIso_hom_app_mk_tmul_mk, algebraCyclicBarCongr_hom]
  refine (algebraCyclicBarMap_app_mk _ _).trans (congrArg _ (funext fun i ↦ ?_))
  simp

/-- The inverse of the splitting over a base ring separates coefficients and elements of `P`. -/
lemma reducedCyclicBarTensorIso_inv_app_mk {a : CyclicCategory} (c : Fin (a.len + 1) → k)
    (x : Fin (a.len + 1) → P) :
    ((reducedCyclicBarTensorIso R k P).inv.app (op a)).hom
      (algebraCyclicBar.mk R fun i ↦ c i • PointedMonoidAlgebra.of k P (x i)) =
        algebraCyclicBar.mk R c ⊗ₜ reducedFreeMk (reducedCyclicBar.mk x) := by
  rw [← reducedCyclicBarTensorIso_hom_app_mk_tmul_mk]
  exact (reducedCyclicBarTensorIso R k P).hom_inv_id_app_apply (op a) _

/-- Morphisms out of a term of `B^cy(k/R) ⊗ R~[B^cy(P)]` agree if they agree on the tensor products
of a pure tensor and a tuple. -/
lemma algebraCyclicBar.tensor_reducedCyclicBar_hom_ext {a : CyclicCategory} {M : ModuleCat.{u} R}
    {f g : (algebraCyclicBar R k ⊗ (reducedCyclicBar P ⋙ reducedFree R)).obj (op a) ⟶ M}
    (h : ∀ (c : Fin (a.len + 1) → k) (x : Fin (a.len + 1) → P),
      f.hom (algebraCyclicBar.mk R c ⊗ₜ reducedFreeMk (reducedCyclicBar.mk x)) =
        g.hom (algebraCyclicBar.mk R c ⊗ₜ reducedFreeMk (reducedCyclicBar.mk x))) : f = g :=
  ModuleCat.hom_ext <| TensorProduct.ext <| congrArg ModuleCat.Hom.hom <|
    algebraCyclicBar.hom_ext (f := ModuleCat.ofHom _) (g := ModuleCat.ofHom _) fun c ↦
      congrArg ModuleCat.Hom.hom <| ModuleCat.reducedFree_hom_ext (f := ModuleCat.ofHom _)
        (g := ModuleCat.ofHom _) <| reducedCyclicBar.mk_surjective.forall.2 fun x ↦ h c x

/-- The splitting over a base ring is natural in the algebra `k` and in the monoid with zero. -/
@[reassoc]
lemma reducedCyclicBarTensorIso_hom_naturality {l Q : Type u} [CommRing l] [Algebra R l]
    [MonoidWithZero Q] (f : k →ₐ[R] l) (φ : P →*₀ Q) :
    (algebraCyclicBarMap f ⊗ₘ Functor.whiskerRight (reducedCyclicBarMap φ) (reducedFree R)) ≫
        (reducedCyclicBarTensorIso R l Q).hom =
      (reducedCyclicBarTensorIso R k P).hom ≫ algebraCyclicBarMap
        ((PointedMonoidAlgebra.mapAlgHom Q f).comp
          ((PointedMonoidAlgebra.map k φ).restrictScalars R)) := by
  refine NatTrans.ext (funext fun ⟨a⟩ ↦ algebraCyclicBar.tensor_reducedCyclicBar_hom_ext
    fun c x ↦ ?_)
  have h : ((algebraCyclicBarMap f ⊗ₘ
      Functor.whiskerRight (reducedCyclicBarMap φ) (reducedFree R)).app (op a)).hom
        (algebraCyclicBar.mk R c ⊗ₜ reducedFreeMk (reducedCyclicBar.mk x)) =
          algebraCyclicBar.mk R (f ∘ c) ⊗ₜ reducedFreeMk (reducedCyclicBar.mk (φ ∘ x)) :=
    -- The tensor product of morphisms of cyclic modules is degreewise the tensor product of linear
    -- maps by definition.
    congrArg₂ (· ⊗ₜ ·) (algebraCyclicBarMap_app_mk f c) <|
      (ModuleCat.reducedFree_map_mk _ _).trans (congrArg _ (reducedCyclicBarMap_app_mk φ x))
  rw [NatTrans.comp_app, NatTrans.comp_app, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, LinearMap.comp_apply, h, reducedCyclicBarTensorIso_hom_app_mk_tmul_mk,
    reducedCyclicBarTensorIso_hom_app_mk_tmul_mk, algebraCyclicBarMap_app_mk]
  exact congrArg _ (funext fun i ↦ by simp)

end Tensor

/-! ### Monoid algebras -/

section MonoidAlgebra

open scoped MonoidAlgebra

variable (k M : Type u) [CommRing k] [Monoid M]

/-- The cyclic bar construction of the monoid algebra `k[M]` over `k` is the cyclic module of chains
with coefficients in `k` of the cyclic bar construction of `M`. -/
def cyclicBarLinearIso : cyclicBar M ⋙ ModuleCat.free k ≅ algebraCyclicBar k k[M] :=
  Functor.isoWhiskerLeft (cyclicBar M) (ModuleCat.typeToPointedCompReducedFreeIso k).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (cyclicBarWithZeroIso M) (reducedFree k) ≪≫
        reducedCyclicBarLinearIso k (WithZero M) ≪≫
          algebraCyclicBarCongr (PointedMonoidAlgebra.withZeroEquiv k M)

variable {k M}

/-- The generator of a tuple corresponds to the pure tensor of its entries. -/
lemma cyclicBarLinearIso_hom_app_freeMk {a : CyclicCategory} (x : Fin (a.len + 1) → M) :
    ((cyclicBarLinearIso k M).hom.app (op a)).hom
      (ModuleCat.freeMk (X := (cyclicBar M).obj (op a)) x) =
        algebraCyclicBar.mk k (MonoidAlgebra.of k M ∘ x) := by
  have h₁ := ModuleCat.typeToPointedCompReducedFreeIso_inv_app_freeMk (R := k)
    (X := (cyclicBar M).obj (op a)) x
  have h₂ := (ModuleCat.reducedFree_map_mk (R := k) ((cyclicBarWithZeroIso M).hom.app (op a))
    _).trans (congrArg reducedFreeMk (cyclicBarWithZeroIso_hom_app_some M a x))
  have h₃ := reducedCyclicBarLinearIso_hom_app_mk (k := k) fun i ↦ (x i : WithZero M)
  have h₄ := algebraCyclicBarMap_app_mk (PointedMonoidAlgebra.withZeroEquiv k M).toAlgHom
    (PointedMonoidAlgebra.of k (WithZero M) ∘ fun i ↦ (x i : WithZero M))
  -- The components of the composite isomorphism are evaluated one after the other, by definition.
  refine ((congrArg _ ((congrArg _ ((congrArg _ h₁).trans h₂)).trans h₃)).trans h₄).trans
    (congrArg _ (funext fun i ↦ ?_))
  exact PointedMonoidAlgebra.withZeroEquiv_of_coe k (x i)

end MonoidAlgebra

/-! ### Weights -/

namespace reducedCyclicBar

variable {P : Type u} [MonoidWithZero P] {W : Type w} [AddCommMonoid W]

/-- **The weight decomposition of the linear splitting.** The cyclic bar construction of `k(P)` over
`k` is the coproduct of the reduced chains of the weight parts of `B^cy(P)`. -/
def isColimitLinearWeightPart (k : Type u) [CommRing k] (w : PointedMonoidWeight P W) :
    IsColimit (Cofan.mk (algebraCyclicBar k (PointedMonoidAlgebra k P)) fun m ↦
      Functor.whiskerRight (weightPartι w m) (reducedFree k) ≫
        (reducedCyclicBarLinearIso k P).hom) :=
  have := ((ModuleCat.reducedFreeAdj k).whiskerRight CyclicCategoryᵒᵖ).isLeftAdjoint
  (isColimitCofanMkObjOfIsColimit ((Functor.whiskeringRight _ _ _).obj (reducedFree k)) _ _
    (isColimitWeightPart w)).ofIsoColimit (Cofan.ext (reducedCyclicBarLinearIso k P) fun _ ↦ rfl)

/-- **The weight decomposition of the splitting over a base ring.** The cyclic bar construction of
`k(P)` over `R` is the coproduct of the tensor products of the cyclic bar construction of `k` over
`R` with the reduced chains of the weight parts of `B^cy(P)`. -/
def isColimitTensorWeightPart (R k : Type u) [CommRing R] [CommRing k] [Algebra R k]
    (w : PointedMonoidWeight P W) :
    IsColimit (Cofan.mk (algebraCyclicBar R (PointedMonoidAlgebra k P)) fun m ↦
      algebraCyclicBar R k ◁ Functor.whiskerRight (weightPartι w m) (reducedFree R) ≫
        (reducedCyclicBarTensorIso R k P).hom) :=
  have := ((ModuleCat.reducedFreeAdj R).whiskerRight CyclicCategoryᵒᵖ).isLeftAdjoint
  have : PreservesColimitsOfShape (Discrete W) (tensorLeft (algebraCyclicBar R k)) :=
    preservesColimitsOfShape_of_evaluation _ _ fun a ↦
      -- The tensor product of cyclic modules is formed degreewise by definition.
      inferInstanceAs (PreservesColimitsOfShape _
        ((evaluation _ _).obj a ⋙ tensorLeft ((algebraCyclicBar R k).obj a)))
  (isColimitCofanMkObjOfIsColimit ((Functor.whiskeringRight _ _ _).obj (reducedFree R) ⋙
    tensorLeft (algebraCyclicBar R k)) _ _ (isColimitWeightPart w)).ofIsoColimit
      (Cofan.ext (reducedCyclicBarTensorIso R k P) fun _ ↦ rfl)

end reducedCyclicBar

/-! ### Hochschild homology -/

section Homology

variable (k : Type u) [CommRing k] (P : Type u) [MonoidWithZero P] (n : ℕ)

/-- The reduced homology in degree `n`, with coefficients in `k`, of a cyclic pointed set: the
homology of the chain complex of its reduced free `k`-modules with the alternating sum of the faces
as differential. -/
@[expose]
def ConnesCyclicObject.reducedHomology : ConnesCyclicObject Pointed.{u} ⥤ ModuleCat.{u} k :=
  (ConnesCyclicObject.whiskering _ _).obj (reducedFree k) ⋙ ConnesCyclicObject.toSimplicial _ ⋙
    AlgebraicTopology.alternatingFaceMapComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- Reduced homology of cyclic pointed sets preserves coproducts. -/
instance {W : Type w} [UnivLE.{w, u}] :
    PreservesColimitsOfShape (Discrete W) (ConnesCyclicObject.reducedHomology k n) :=
  have : PreservesColimitsOfShape (Discrete W) ((ConnesCyclicObject.whiskering _ _).obj
      (reducedFree k) ⋙ ConnesCyclicObject.toSimplicial _ ⋙
        AlgebraicTopology.alternatingFaceMapComplex _) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ fun m ↦
      -- By definition, the term of degree `m` is the reduced free module on the `m`-simplices.
      inferInstanceAs (PreservesColimitsOfShape _
        ((evaluation _ Pointed.{u}).obj (op (CyclicCategory.mk m)) ⋙ reducedFree k))
  have : HasExactColimitsOfShape (Discrete W) (ModuleCat.{u} k) :=
    .of_domain_equivalence _ (Discrete.equivalence (equivShrink.{u} W).symm)
  inferInstanceAs (PreservesColimitsOfShape _ (((ConnesCyclicObject.whiskering _ _).obj
    (reducedFree k) ⋙ ConnesCyclicObject.toSimplicial _ ⋙
      AlgebraicTopology.alternatingFaceMapComplex _) ⋙ HomologicalComplex.homologyFunctor _ _ n))

/-- **Hochschild homology of a pointed monoid algebra.** The Hochschild homology of `k(P)` over `k`
is the reduced homology of `B^cy(P)` with coefficients in `k`. -/
def reducedCyclicBarHomologyIso :
    (ConnesCyclicObject.reducedHomology k n).obj (reducedCyclicBar P) ≅
      hochschildHomology k (PointedMonoidAlgebra k P) (PointedMonoidAlgebra k P) n :=
  (AlgebraicTopology.alternatingFaceMapComplex _ ⋙
    HomologicalComplex.homologyFunctor _ _ n).mapIso
      ((ConnesCyclicObject.toSimplicial _).mapIso (reducedCyclicBarLinearIso k P) ≪≫
        (algebraCyclicBar.hochschildSimplicialIso k _).symm)

variable {P}

/-- The identification of the Hochschild homology of `k(P)` is natural in the monoid with zero. -/
@[reassoc]
lemma reducedCyclicBarHomologyIso_hom_naturality {Q : Type u} [MonoidWithZero Q] (φ : P →*₀ Q) :
    (ConnesCyclicObject.reducedHomology k n).map (reducedCyclicBarMap φ) ≫
        (reducedCyclicBarHomologyIso k Q n).hom =
      (reducedCyclicBarHomologyIso k P n).hom ≫
        ModuleCat.ofHom (hochschildHomologyMap (PointedMonoidAlgebra.map k φ)
          (PointedMonoidAlgebra.map k φ).toLinearMap (by simp) (by simp) n) := by
  let S := ConnesCyclicObject.toSimplicial (ModuleCat.{u} k)
  let H := AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} k) ⋙
    HomologicalComplex.homologyFunctor _ _ n
  -- The corresponding square of simplicial modules.
  have h : S.map (Functor.whiskerRight (reducedCyclicBarMap φ) (reducedFree k)) ≫
      S.map (reducedCyclicBarLinearIso k Q).hom ≫
        (algebraCyclicBar.hochschildSimplicialIso k _).inv =
      (S.map (reducedCyclicBarLinearIso k P).hom ≫
        (algebraCyclicBar.hochschildSimplicialIso k _).inv) ≫
          hochschildSimplicialMap (PointedMonoidAlgebra.map k φ)
            (PointedMonoidAlgebra.map k φ).toLinearMap (by simp) (by simp) := by
    rw [← Category.assoc, Iso.comp_inv_eq, ← S.map_comp, reducedCyclicBarLinearIso_hom_naturality,
      S.map_comp, Category.assoc, Category.assoc,
      algebraCyclicBar.hochschildSimplicialIso_hom_naturality, Iso.inv_hom_id_assoc]
  rw [hochschildHomologyMap_def, hochschildChainComplexMap_def]
  -- All four morphisms are images under `H` of morphisms of simplicial modules by definition.
  exact (H.map_comp _ _).symm.trans ((congrArg H.map h).trans (H.map_comp _ _))

/-- **The weight decomposition of Hochschild homology.** The Hochschild homology of `k(P)` over `k`
is the direct sum of the reduced homology groups of the weight parts of `B^cy(P)`. -/
def reducedCyclicBar.isColimitHomologyWeightPart {W : Type w} [AddCommMonoid W] [UnivLE.{w, u}]
    (w : PointedMonoidWeight P W) :
    IsColimit (Cofan.mk
      (hochschildHomology k (PointedMonoidAlgebra k P) (PointedMonoidAlgebra k P) n) fun m ↦
        (ConnesCyclicObject.reducedHomology k n).map (weightPartι w m) ≫
          (reducedCyclicBarHomologyIso k P n).hom) :=
  (isColimitCofanMkObjOfIsColimit (ConnesCyclicObject.reducedHomology k n) _ _
    (isColimitWeightPart w)).ofIsoColimit
      (Cofan.ext (reducedCyclicBarHomologyIso k P n) fun _ ↦ rfl)

end Homology

end TauCeti
