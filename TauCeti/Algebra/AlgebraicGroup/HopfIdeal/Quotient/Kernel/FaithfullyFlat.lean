/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Composite
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.Algebra.HopfAlgebra.TensorShear
import TauCeti.Algebra.TensorProduct.Ideal
import TauCeti.RingTheory.Flat.Descent
import TauCeti.RingTheory.Flat.ResidueBasis
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Faithful flatness of an affine group morphism through kernels

Let `G → Q` be a homomorphism of affine groups with coordinate map `g : H ⟶ K`. This file gives
three criteria for `g` to be faithfully flat in terms of kernels. None assumes that the groups
are reduced or of finite type.

## Local lifts

If the kernel of `G → Q` is flat over the base, and every closed point of `Q` is in the image of a
flat morphism `Spec B → Q` which lifts to `G`, then `G → Q` is faithfully flat
(`CommHopfAlgCat.Hom.faithfullyFlat_of_forall_isMaximal_exists_comp_eq_algebraMap`). Over such a
`Spec B` the morphism `G → Q` becomes the projection from `Spec B × ker (G → Q)`, by the
kernel-pair equivalence `TauCeti.CommHopfAlgCat.kernelPairTensorEquiv`, and flatness descends to
the local rings of `Q`. Neither flatness of `G` nor a covering of `Q` of finite type is needed.

## Dévissage along a quotient

Let `f : H₀ ⟶ H` be a second morphism, the coordinate map of `Q → Q₀`. If the composite
`G → Q₀` is faithfully flat and the restriction `ker (G → Q₀) → ker (Q → Q₀)` of `G → Q` is
faithfully flat, then `G → Q` is faithfully flat
(`CommHopfAlgCat.Hom.faithfullyFlat_of_comp_of_kernelCompositeMap`). The restriction to
kernels is `TauCeti.CommHopfAlgCat.kernelCompositeMap`; conversely it is faithfully flat when
`G → Q` is (`TauCeti.CommHopfAlgCat.faithfullyFlat_kernelCompositeMap`).

For the proof, faithful flatness of `g` may be tested after the faithfully flat base change
`H₀ → K`. The kernel-pair equivalence `TauCeti.CommHopfAlgCat.kernelPairTensorEquiv` identifies
`K ⊗[H₀] K` with `K ⊗ (K ⧸ H₀⁺K)`, and its base change
`TauCeti.CommHopfAlgCat.kernelPairMixedEquiv` along `g` identifies `K ⊗[H₀] H` with
`K ⊗ (H ⧸ H₀⁺H)`. Under these identifications `K ⊗[H₀] g` becomes the base change to `K` of the
restriction of `g` to kernels (`TauCeti.CommHopfAlgCat.kernelPairTensorEquiv_comp_lTensor`).

## Infinitesimal quotients

Let `f : H ⟶ K` be injective and suppose that the augmentation ideal `H⁺` of `H` is nilpotent, so
that `Spec H` is an infinitesimal group. Let `π : K → C = K ⧸ H⁺K` be the quotient map onto the
coordinate algebra of the kernel, and let `v i` be lifts to `K` of a basis `c i` of `C` over the
base ring. Then the `v i` form a basis of `K` over `H`
(`CommHopfAlgCat.Hom.basisOfInjectiveOfIsNilpotentAugmentation`). So if `C` is free over the base
ring, in particular over a field, then `K` is free over `H`
(`CommHopfAlgCat.Hom.free_of_injective_of_isNilpotent_augmentation`), and hence faithfully flat
(`CommHopfAlgCat.Hom.faithfullyFlat_of_injective_of_isNilpotent_augmentation`).

The `v i` span `K` over `H` by Nakayama's lemma for the nilpotent ideal `H⁺`. For independence,
the kernel-pair equivalence `K ⊗[H] K ≃ K ⊗ C` sends `1 ⊗ v i` to `w i = (id ⊗ π) (Δ (v i))`, and
`f` is injective, so it suffices to show that the `w i` are linearly independent over `K`. The
ideal `H⁺K` of `K` is nilpotent and `K ⊗ C` is free over `K`, so by
`Module.Flat.linearIndependent_of_isLeftTNilpotent` this can be tested modulo `H⁺K`. There `w i`
becomes `Δ (c i)`, the image of the standard basis vector `1 ⊗ c i` of `C ⊗ C` over `C` under the
shear automorphism `a ⊗ b ↦ (a ⊗ 1) Δ(b)`.

Infinitesimal quotients arise from Hopf subalgebras that are large enough: see
`TauCeti.CommHopfAlgCat.isNilpotent_augmentation_quotient_kernelHopfIdeal_hopfSubalgebraι`.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes* (1979), §14 and Exercise 14.5.
* M. Takeuchi, *A correspondence between Hopf ideals and sub-Hopf algebras*, Manuscripta Math.
  **7** (1972), 251–270, Theorem 3.1.
-/

public section

open CategoryTheory
open scoped TensorProduct
open _root_.CommHopfAlgCat

namespace TauCeti.CommHopfAlgCat

universe u v

noncomputable section

section LocalLift

universe w

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{v} R}

/-- Let `f : H ⟶ K` be the coordinate morphism of `G → Q`, whose kernel is flat over the base. The
base change of `G → Q` along a morphism `Spec B → Q` which lifts to `G` is flat: it is a trivial
torsor under the kernel. -/
theorem _root_.CommHopfAlgCat.Hom.flat_tensorProduct_of_comp_eq_algebraMap (f : H ⟶ K)
    [Module.Flat R (K ⧸ (kernelHopfIdeal f).toIdeal)] {B : Type w} [CommRing B] [Algebra H B]
    (z : K →+* B) (hz : z.comp f.hom.toAlgHom.toRingHom = algebraMap H B) :
    letI := f.hom.toAlgHom.toAlgebra
    Module.Flat B (B ⊗[H] K) := by
  let := f.hom.toAlgHom.toAlgebra
  let := z.toAlgebra
  let : Algebra R B := ((algebraMap K B).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower H K B := .of_algebraMap_eq fun x ↦ (RingHom.congr_fun hz x).symm
  have : IsScalarTower R K B := .of_algebraMap_eq fun _ ↦ rfl
  -- `B ⊗[H] K ≃ B ⊗[K] (K ⊗[H] K) ≃ B ⊗[K] (K ⊗[R] (K ⧸ H⁺K)) ≃ B ⊗[R] (K ⧸ H⁺K)`
  exact .of_linearEquiv <|
    (TensorProduct.AlgebraTensorModule.cancelBaseChange H K B B K).symm.trans <|
      (TensorProduct.AlgebraTensorModule.congr (.refl B B)
        (kernelPairTensorEquiv f).toLinearEquiv).trans <|
          TensorProduct.AlgebraTensorModule.cancelBaseChange R K B B
            (K ⧸ (kernelHopfIdeal f).toIdeal)

/-- **A homomorphism of affine groups with flat kernel and local lifts is faithfully flat.** Let
`f : H ⟶ K` be the coordinate morphism of `G → Q`, whose kernel is flat over the base. Suppose that
for every maximal ideal `m` of `H` there is a flat morphism `Spec B → Q`, with `m` in its image,
which lifts to `G`. Then `G → Q` is faithfully flat. -/
theorem _root_.CommHopfAlgCat.Hom.faithfullyFlat_of_forall_isMaximal_exists_comp_eq_algebraMap
    (f : H ⟶ K) [Module.Flat R (K ⧸ (kernelHopfIdeal f).toIdeal)]
    (h : ∀ m : Ideal H, m.IsMaximal → ∃ (B : Type w) (_ : CommRing B) (_ : Algebra H B)
      (p : PrimeSpectrum B), p.asIdeal.comap (algebraMap H B) = m ∧ Module.Flat H B ∧
        ∃ z : K →+* B, z.comp f.hom.toAlgHom.toRingHom = algebraMap H B) :
    f.hom.toAlgHom.toRingHom.FaithfullyFlat := by
  let := f.hom.toAlgHom.toAlgebra
  have hflat : Module.Flat H K := .of_forall_isMaximal_exists_flat_tensorProduct fun m hm ↦ by
    obtain ⟨B, _, _, p, hp, hB, z, hz⟩ := h m hm
    exact ⟨B, inferInstance, inferInstance, p, hp, hB,
      f.flat_tensorProduct_of_comp_eq_algebraMap z hz⟩
  refine .of_flat_of_forall_isMaximal_mem_range_comap hflat fun m hm ↦ ?_
  obtain ⟨B, _, _, p, hp, -, z, hz⟩ := h m hm
  refine ⟨p.comap z, PrimeSpectrum.ext ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply, hz]
  exact hp

end LocalLift

section Devissage

variable {R : Type u} [CommRing R] {H₀ H K : _root_.CommHopfAlgCat.{v} R}

/-- A morphism `g : H ⟶ K` of commutative Hopf algebras is faithfully flat as soon as, for some
morphism `f : H₀ ⟶ H`, the composite `f ≫ g` is faithfully flat and so is the restriction of `g`
to the kernels of the two morphisms to `Spec H₀`. -/
theorem _root_.CommHopfAlgCat.Hom.faithfullyFlat_of_comp_of_kernelCompositeMap (g : H ⟶ K)
    (f : H₀ ⟶ H)
    (hfg : (f ≫ g).hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hker : (kernelCompositeMap f g).hom.toAlgHom.toRingHom.FaithfullyFlat) :
    g.hom.toAlgHom.toRingHom.FaithfullyFlat := by
  let := f.hom.toAlgHom.toAlgebra
  let := g.hom.toAlgHom.toAlgebra
  let := (f ≫ g).hom.toAlgHom.toAlgebra
  have : IsScalarTower H₀ H K := f.isScalarTower_toAlgebra_comp g
  have : Module.FaithfullyFlat H₀ K := hfg
  refine RingHom.FaithfullyFlat.of_lTensor (S := K) K (f := IsScalarTower.toAlgHom H₀ H K) ?_
  have hm : (Algebra.TensorProduct.lTensor (S := K) K
      (kernelCompositeMap f g).hom.toAlgHom).FaithfullyFlat :=
    RingHom.FaithfullyFlat.lTensor (S := K) K hker
  have h₁ : (kernelPairMixedEquiv f g).toAlgHom.toRingHom.FaithfullyFlat :=
    .of_bijective (kernelPairMixedEquiv f g).bijective
  have h₂ : (kernelPairTensorEquiv (f ≫ g)).symm.toAlgHom.toRingHom.FaithfullyFlat :=
    .of_bijective (kernelPairTensorEquiv (f ≫ g)).symm.bijective
  have hsq : (Algebra.TensorProduct.lTensor (S := K) K
      (IsScalarTower.toAlgHom H₀ H K)).toRingHom =
      (kernelPairTensorEquiv (f ≫ g)).symm.toAlgHom.toRingHom.comp
        ((Algebra.TensorProduct.lTensor (S := K) K
          (kernelCompositeMap f g).hom.toAlgHom).toRingHom.comp
          (kernelPairMixedEquiv f g).toAlgHom.toRingHom) :=
    RingHom.ext fun t ↦ ((kernelPairTensorEquiv (f ≫ g)).eq_symm_apply).mpr
      (AlgHom.congr_fun (kernelPairTensorEquiv_comp_lTensor f g) t)
  rw [hsq]
  exact (h₁.comp hm).comp h₂

end Devissage

section Infinitesimal

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{v} R}

section Shear

variable (I : HopfIdeal R K)

/-- Reducing the first factor of `(id ⊗ π) (Δ x)` gives the comultiplication of `π x` in the
quotient Hopf algebra. -/
private theorem map_mk_map_mk_comul (x : K) :
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I.toIdeal) (AlgHom.id R (K ⧸ I.toIdeal))
        (Algebra.TensorProduct.map (AlgHom.id R K) (Ideal.Quotient.mkₐ R I.toIdeal)
          (Coalgebra.comul (R := R) x)) =
      Coalgebra.comul (R := R) (Ideal.Quotient.mk I.toIdeal x) := by
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, AlgHom.id_comp,
    Bialgebra.Quotient.comul_mk, ← AlgHom.toLinearMap_apply,
    Algebra.TensorProduct.toLinearMap_map, TensorProduct.AlgebraTensorModule.map_eq]

variable {ι : Type*} (c : Module.Basis ι R (K ⧸ I.toIdeal)) (v : ι → K)

/-- Modulo `I`, a `K`-linear combination of the elements `(id ⊗ π) (Δ (v i))` is the tensor shear
of the corresponding combination of the standard basis `1 ⊗ c i` of `(K ⧸ I) ⊗ (K ⧸ I)`. -/
private theorem map_mk_linearCombination_comul
    (hv : ∀ i, Ideal.Quotient.mk I.toIdeal (v i) = c i) (l : ι →₀ K) :
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I.toIdeal) (AlgHom.id R (K ⧸ I.toIdeal))
        (Finsupp.linearCombination K (fun i ↦ Algebra.TensorProduct.map (AlgHom.id R K)
          (Ideal.Quotient.mkₐ R I.toIdeal) (Coalgebra.comul (R := R) (v i))) l) =
      HopfAlgebra.tensorShearMulRight (R := R)
        (Finsupp.linearCombination (K ⧸ I.toIdeal)
          (Algebra.TensorProduct.basis (K ⧸ I.toIdeal) c)
          (l.mapRange (Ideal.Quotient.mk I.toIdeal) (map_zero _))) := by
  induction l using Finsupp.induction_linear with
  | zero => simp
  | add l₁ l₂ h₁ h₂ => simp only [map_add, Finsupp.mapRange_add', h₁, h₂]
  | single i x =>
    simp [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul',
      HopfAlgebra.tensorShearMulRight_tmul, Algebra.smul_def, map_mk_map_mk_comul, hv]

/-- For a nilpotent Hopf ideal `I` of `K`, with quotient map `π : K → K ⧸ I`, and lifts `v i` of
a basis of `K ⧸ I` over the base ring, the elements `(id ⊗ π) (Δ (v i))` of `K ⊗ (K ⧸ I)` are
linearly independent over `K`. -/
private theorem linearIndependent_map_mk_comul (hI : IsNilpotent I.toIdeal)
    (hv : ∀ i, Ideal.Quotient.mk I.toIdeal (v i) = c i) :
    LinearIndependent K fun i ↦ Algebra.TensorProduct.map (AlgHom.id R K)
      (Ideal.Quotient.mkₐ R I.toIdeal) (Coalgebra.comul (R := R) (v i)) := by
  have : Module.Free K (K ⊗[R] (K ⧸ I.toIdeal)) := .of_basis (Algebra.TensorProduct.basis K c)
  have hT : IsLeftTNilpotent ((I.toIdeal.map (algebraMap K K) : Ideal K) : Set K) := by
    rw [Algebra.algebraMap_self, Ideal.map_id]
    exact .of_isNilpotent hI
  refine Module.Flat.linearIndependent_of_isLeftTNilpotent (R := K) (I := I.toIdeal)
    (J := I.toIdeal) hT (by rw [Algebra.algebraMap_self, Ideal.map_id]) ?_ fun l hl i ↦ ?_
  · rw [eq_top_iff]
    intro m _
    obtain ⟨l, hl⟩ := Finsupp.mapRange_surjective (Ideal.Quotient.mk I.toIdeal) (map_zero _)
      Ideal.Quotient.mk_surjective ((Algebra.TensorProduct.basis (K ⧸ I.toIdeal) c).repr
        ((HopfAlgebra.tensorShearMulRight (R := R)).symm (Algebra.TensorProduct.map
          (Ideal.Quotient.mkₐ R I.toIdeal) (AlgHom.id R (K ⧸ I.toIdeal)) m)))
    have hm := (Ideal.mem_smul_top_iff_tensorProduct_map_quotient_id_eq_zero I.toIdeal).mpr <|
      (map_sub _ m _).trans <| sub_eq_zero.mpr <|
        ((map_mk_linearCombination_comul I c v hv l).trans (by
          rw [hl, Module.Basis.linearCombination_repr, AlgEquiv.apply_symm_apply])).symm
    exact Submodule.mem_sup.mpr ⟨_, Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨l, rfl⟩, _, hm,
      add_sub_cancel _ _⟩
  · have h0 := (HopfAlgebra.tensorShearMulRight (R := R)).injective <|
      (map_mk_linearCombination_comul I c v hv l).symm.trans <|
        ((Ideal.mem_smul_top_iff_tensorProduct_map_quotient_id_eq_zero I.toIdeal).mp hl).trans
          (map_zero _).symm
    have hi := DFunLike.congr_fun (linearIndependent_iff.mp
      (Algebra.TensorProduct.basis (K ⧸ I.toIdeal) c).linearIndependent _ h0) i
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hi)

end Shear

section Lift

variable (f : H ⟶ K) {ι : Type*} (c : Module.Basis ι R (K ⧸ (kernelHopfIdeal f).toIdeal))
  (v : ι → K)

/-- Lifts to `K` of a basis of the coordinate algebra of the kernel of `Spec K → Spec H` span `K`
over `H` when the augmentation ideal of `H` is nilpotent, by Nakayama's lemma. -/
private theorem span_eq_top_of_mk_eq_basis
    (hH : IsNilpotent (HopfIdeal.augmentation R H).toIdeal)
    (hv : ∀ i, Ideal.Quotient.mk (kernelHopfIdeal f).toIdeal (v i) = c i) :
    letI := f.hom.toAlgHom.toAlgebra
    Submodule.span H (Set.range v) = ⊤ := by
  let := f.hom.toAlgHom.toAlgebra
  refine (isSuperfluous_smul_top_of_isNilpotent hH).eq_top_of_sup_eq_top
    (eq_top_iff.mpr fun x _ ↦ ?_)
  let y := Finsupp.linearCombination R v (c.repr (Ideal.Quotient.mk _ x))
  have hy : Ideal.Quotient.mk (kernelHopfIdeal f).toIdeal y = Ideal.Quotient.mk _ x := by
    have h := Finsupp.apply_linearCombination R
      (Ideal.Quotient.mkₐ R (kernelHopfIdeal f).toIdeal).toLinearMap v
      (c.repr (Ideal.Quotient.mk _ x))
    have hc : ⇑(Ideal.Quotient.mkₐ R (kernelHopfIdeal f).toIdeal).toLinearMap ∘ v = c :=
      funext fun i ↦ by
        rw [Function.comp_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, hv]
    rwa [hc, c.linearCombination_repr, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk] at h
  have hxy : x - y ∈ (HopfIdeal.augmentation R H).toIdeal • (⊤ : Submodule H K) := by
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
    exact kernelHopfIdeal_toIdeal f ▸ Ideal.Quotient.eq.mp hy.symm
  have hyspan : y ∈ Submodule.span H (Set.range v) :=
    Submodule.span_le_restrictScalars R H _
      (Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨_, rfl⟩)
  exact Submodule.mem_sup.mpr ⟨_, hxy, _, hyspan, sub_add_cancel x y⟩

/-- Lifts to `K` of a basis of the coordinate algebra of the kernel of `Spec K → Spec H` are
linearly independent over `H` when `f` is injective and the augmentation ideal of `H` is
nilpotent: the kernel-pair equivalence sends `1 ⊗ v i` to the `K`-linearly independent elements
`(id ⊗ π) (Δ (v i))`. -/
private theorem linearIndependent_of_mk_eq_basis (hf : Function.Injective f.hom)
    (hH : IsNilpotent (HopfIdeal.augmentation R H).toIdeal)
    (hv : ∀ i, Ideal.Quotient.mk (kernelHopfIdeal f).toIdeal (v i) = c i) :
    letI := f.hom.toAlgHom.toAlgebra
    LinearIndependent H v := by
  let := f.hom.toAlgHom.toAlgebra
  have hI : IsNilpotent (kernelHopfIdeal f).toIdeal := by
    obtain ⟨n, hn⟩ := hH
    exact ⟨n, by rw [kernelHopfIdeal_toIdeal, ← Ideal.map_pow, hn, Ideal.zero_eq_bot,
      Ideal.map_bot, Ideal.zero_eq_bot]⟩
  let φ : K →ₗ[H] K ⊗[R] (K ⧸ (kernelHopfIdeal f).toIdeal) :=
    ((kernelPairTensorEquiv f).toLinearEquiv.restrictScalars H).toLinearMap ∘ₗ
      TensorProduct.mk H K K 1
  refine LinearIndependent.of_comp φ ?_
  have hφ : φ ∘ v = fun i ↦ Algebra.TensorProduct.map (AlgHom.id R K)
      (Ideal.Quotient.mkₐ R (kernelHopfIdeal f).toIdeal) (Coalgebra.comul (R := R) (v i)) :=
    funext fun i ↦ by simp [φ, ← Algebra.TensorProduct.one_def]
  rw [hφ]
  exact (linearIndependent_map_mk_comul (kernelHopfIdeal f) c v hI hv).restrict_scalars
    fun a b hab ↦ hf (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hab)

end Lift


/-- **A basis over an infinitesimal Hopf subalgebra.** Let `f : H ⟶ K` be an injective morphism of
commutative Hopf algebras such that the augmentation ideal of `H` is nilpotent. Any lifts `v i` to
`K` of a basis `c i` over the base ring of the coordinate algebra `K ⧸ H⁺K` of the kernel of
`Spec K → Spec H` form a basis of `K` over `H`. -/
def _root_.CommHopfAlgCat.Hom.basisOfInjectiveOfIsNilpotentAugmentation (f : H ⟶ K)
    (hf : Function.Injective f.hom) (hH : IsNilpotent (HopfIdeal.augmentation R H).toIdeal)
    {ι : Type*} (c : Module.Basis ι R (K ⧸ (kernelHopfIdeal f).toIdeal)) (v : ι → K)
    (hv : ∀ i, Ideal.Quotient.mk (kernelHopfIdeal f).toIdeal (v i) = c i) :
    letI := f.hom.toAlgHom.toAlgebra
    Module.Basis ι H K :=
  letI := f.hom.toAlgHom.toAlgebra
  .mk (linearIndependent_of_mk_eq_basis f c v hf hH hv) (span_eq_top_of_mk_eq_basis f c v hH hv).ge

/-- The vectors of the basis of `K` over an infinitesimal `H` are the chosen lifts. -/
@[simp]
theorem _root_.CommHopfAlgCat.Hom.coe_basisOfInjectiveOfIsNilpotentAugmentation (f : H ⟶ K)
    (hf : Function.Injective f.hom) (hH : IsNilpotent (HopfIdeal.augmentation R H).toIdeal)
    {ι : Type*} (c : Module.Basis ι R (K ⧸ (kernelHopfIdeal f).toIdeal)) (v : ι → K)
    (hv : ∀ i, Ideal.Quotient.mk (kernelHopfIdeal f).toIdeal (v i) = c i) :
    letI := f.hom.toAlgHom.toAlgebra
    ⇑(f.basisOfInjectiveOfIsNilpotentAugmentation hf hH c v hv) = v :=
  letI := f.hom.toAlgHom.toAlgebra
  Module.Basis.coe_mk _ _

/-- **Freeness over an infinitesimal Hopf subalgebra.** Let `f : H ⟶ K` be an injective morphism
of commutative Hopf algebras such that the augmentation ideal of `H` is nilpotent and the
coordinate algebra `K ⧸ H⁺K` of the kernel of `Spec K → Spec H` is free over the base ring, as it
is over a field. Then `K` is a free `H`-module. -/
theorem _root_.CommHopfAlgCat.Hom.free_of_injective_of_isNilpotent_augmentation (f : H ⟶ K)
    [Module.Free R (K ⧸ (kernelHopfIdeal f).toIdeal)] (hf : Function.Injective f.hom)
    (hH : IsNilpotent (HopfIdeal.augmentation R H).toIdeal) :
    letI := f.hom.toAlgHom.toAlgebra
    Module.Free H K := by
  let := f.hom.toAlgHom.toAlgebra
  let c := Module.Free.chooseBasis R (K ⧸ (kernelHopfIdeal f).toIdeal)
  choose v hv using fun i ↦ Ideal.Quotient.mk_surjective (c i)
  exact .of_basis (f.basisOfInjectiveOfIsNilpotentAugmentation hf hH c v hv)

/-- An injective morphism `f : H ⟶ K` of commutative Hopf algebras whose source has nilpotent
augmentation ideal is faithfully flat, provided the coordinate algebra `K ⧸ H⁺K` of its kernel is
free over the base ring. Over a field the last condition is automatic. -/
theorem _root_.CommHopfAlgCat.Hom.faithfullyFlat_of_injective_of_isNilpotent_augmentation
    (f : H ⟶ K)
    [Module.Free R (K ⧸ (kernelHopfIdeal f).toIdeal)] (hf : Function.Injective f.hom)
    (hH : IsNilpotent (HopfIdeal.augmentation R H).toIdeal) :
    f.hom.toAlgHom.toRingHom.FaithfullyFlat := by
  let := f.hom.toAlgHom.toAlgebra
  have := f.free_of_injective_of_isNilpotent_augmentation hf hH
  cases subsingleton_or_nontrivial R with
  | inl hR =>
    -- Over the zero ring `H` is zero and has no maximal ideal.
    have : Subsingleton H := Module.subsingleton R H
    exact ⟨fun m hm ↦ (hm.ne_top (Subsingleton.elim _ _)).elim⟩
  | inr hR =>
    have : Nontrivial H := Bialgebra.nontrivial R
    have : Nontrivial K := hf.nontrivial
    exact (inferInstance : Module.FaithfullyFlat H K)

end Infinitesimal

end

end TauCeti.CommHopfAlgCat
