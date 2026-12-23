/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MixedImage
public import TauCeti.RingTheory.Ideal.Quotient.CongruenceLattice
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ModuleCovolume

/-!
# The covolume of a congruence lattice of a number field

Let `K` be a number field, `v` a nonzero ideal of its integers `𝓞 K`, of absolute norm `q`, and
`a : ι → 𝓞 K ⧸ v` a finite family of residues. The congruence lattice `v.congruenceLattice a` of
the tuples `x : Option ι → 𝓞 K` with `x (some j) ≡ a j * x none` modulo `v` is carried by the
mixed embedding in every coordinate to a full lattice `v.congruenceMixedLattice a` of
`Option ι → mixedSpace K`, of real dimension `[K : ℚ] * (#ι + 1)`. Its covolume is

```text
covol = q ^ #ι * covol (𝓞 K) ^ (#ι + 1) = q ^ #ι * (2 ^ (-r₂) * √|Δ_K|) ^ (#ι + 1).
```

The factor `2 ^ (-r₂)` comes from Mathlib's volume on `mixedSpace K`, which is Lebesgue measure
`dx dy` on each complex factor; with the measure `2 dx dy` there the covolume of `𝓞 K` is
`√|Δ_K|` and the formula reads `|Δ_K| ^ ((#ι + 1) / 2) * q ^ #ι`. Minkowski's theorem in this
lattice produces tuples of small algebraic integers with prescribed residue ratios, the small
fractions behind Groenewegen's bounds for computing tame kernels.

## Main definitions

* `Ideal.congruenceMixedLattice v a`: the image of `v.congruenceLattice a` in
  `Option ι → mixedSpace K`.

## Main results

* `Ideal.mem_congruenceMixedLattice`: its points are the coordinatewise mixed embeddings of the
  tuples of the congruence lattice.
* `Ideal.isZLattice_congruenceMixedLattice`: for `v ≠ ⊥` it is a full lattice; it is discrete in
  any case (an instance).
* `Ideal.covolume_congruenceMixedLattice`: the covolume formula above.

## Implementation notes

The covolume is computed by `Submodule.covolume_mixedImage_of_pseudoBasis` for the basis of
`Option ι → K` obtained from the standard one by the transvection `y ↦ y + y none • ã`, where `ã`
lifts the residues `a` and vanishes at `none`. In its coordinates the congruence lattice is
`𝓞 K` at `none` and `v` at every `some j`, and the transvection has determinant one.

## References

* R. P. Groenewegen, *Bounds for computing the tame kernel*, Math. Comp. **73** (2004),
  1443–1458, Lemma 6 (the covolume of the congruence lattice).
-/

public section

open Module NumberField NumberField.mixedEmbedding

variable {K : Type*} [Field K] {ι : Type*}

namespace Ideal

variable (v : Ideal (𝓞 K)) (a : ι → 𝓞 K ⧸ v)

/-- The **congruence lattice in the mixed space**: the image of the congruence lattice
`v.congruenceLattice a` of tuples of integers of `K` in `Option ι → mixedSpace K`, under the mixed
embedding in every coordinate. -/
noncomputable def congruenceMixedLattice : Submodule ℤ (Option ι → mixedSpace K) :=
  ((v.congruenceLattice a).map
    (LinearMap.compLeft (Algebra.linearMap (𝓞 K) K) (Option ι))).mixedImage

/-- The congruence lattice in the mixed space is the `Submodule.mixedImage` of the congruence
lattice, viewed in `Option ι → K`. -/
theorem congruenceMixedLattice_eq_mixedImage :
    v.congruenceMixedLattice a = ((v.congruenceLattice a).map
      (LinearMap.compLeft (Algebra.linearMap (𝓞 K) K) (Option ι))).mixedImage :=
  (rfl)

variable {v a}

@[simp]
theorem mem_congruenceMixedLattice {y : Option ι → mixedSpace K} :
    y ∈ v.congruenceMixedLattice a ↔
      ∃ x ∈ v.congruenceLattice a, (fun i ↦ mixedEmbedding K (x i)) = y := by
  simp [congruenceMixedLattice_eq_mixedImage, Submodule.mem_mixedImage, LinearMap.compLeft_apply]

/-- For `v ≠ ⊥` the congruence lattice spans `Option ι → K` over `K`: it contains `c` times every
standard basis vector, for any nonzero `c ∈ v`. -/
private theorem span_congruenceLattice_map_eq_top [Finite ι] (hv : v ≠ ⊥) :
    Submodule.span K ((v.congruenceLattice a).map
      (LinearMap.compLeft (Algebra.linearMap (𝓞 K) K) (Option ι)) : Set (Option ι → K)) = ⊤ := by
  classical
  obtain ⟨c, hcv, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  have hc0' : (c : K) ≠ 0 := by exact_mod_cast hc0
  rw [eq_top_iff, ← (Pi.basisFun K (Option ι)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  -- The tuple `c • eᵢ` has all its coordinates in `v`, so it lies in the congruence lattice.
  have hsingle (k : Option ι) : (Pi.single i c : Option ι → 𝓞 K) k ∈ v := by
    rcases eq_or_ne k i with rfl | hk
    · simpa using hcv
    · simp [hk]
  have himage : Pi.single i (c : K) ∈ (v.congruenceLattice a).map
      (LinearMap.compLeft (Algebra.linearMap (𝓞 K) K) (Option ι)) :=
    ⟨_, mem_congruenceLattice_of_forall_mem hsingle, funext fun k ↦ by
      rcases eq_or_ne k i with rfl | hk <;> simp [*]⟩
  have : Pi.basisFun K (Option ι) i = (c : K)⁻¹ • Pi.single i (c : K) := by
    rw [Pi.basisFun_apply, ← Pi.single_smul', smul_eq_mul, inv_mul_cancel₀ hc0']
  rw [SetLike.mem_coe, this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span himage)

variable [NumberField K]

instance [Finite ι] : DiscreteTopology (v.congruenceMixedLattice a) :=
  Submodule.discreteTopology_mixedImage_iff.mpr
    ((IsNoetherian.noetherian (v.congruenceLattice a)).map _)

open scoped Classical in
/-- For a nonzero ideal `v` the congruence lattice is a full lattice of
`Option ι → mixedSpace K`. -/
theorem isZLattice_congruenceMixedLattice [Fintype ι] (hv : v ≠ ⊥) :
    IsZLattice ℝ (v.congruenceMixedLattice a) :=
  Submodule.isZLattice_mixedImage (span_congruenceLattice_map_eq_top hv)

open scoped Classical in
/-- **The covolume of a congruence lattice.** For a nonzero ideal `v` of `𝓞 K`, the congruence
lattice of the residues `a : ι → 𝓞 K ⧸ v` in `Option ι → mixedSpace K` has covolume
`N(v) ^ #ι * (2 ^ (-r₂) * √|Δ_K|) ^ (#ι + 1)`: its index `N(v) ^ #ι` in `(𝓞 K) ^ (#ι + 1)` times
the covolume of `(𝓞 K) ^ (#ι + 1)`. -/
theorem covolume_congruenceMixedLattice [Fintype ι] (hv : v ≠ ⊥) :
    ZLattice.covolume (v.congruenceMixedLattice a) =
      (absNorm v : ℝ) ^ Fintype.card ι *
        ((2⁻¹) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)|) ^ (Fintype.card ι + 1) := by
  -- Lifts `ã` of the residues, extended by `0` at `none`, and the transvection they define.
  choose b hb using fun j ↦ Quotient.mk_surjective (a j)
  let c : Option ι → K := fun o ↦ o.elim 0 fun j ↦ (b j : K)
  have hc : (LinearMap.proj none : Dual K (Option ι → K)) c = 0 := by simp [c]
  let T : (Option ι → K) ≃ₗ[K] Option ι → K := LinearEquiv.transvection hc
  let B := (Pi.basisFun K (Option ι)).map T
  have hrepr (x : Option ι → K) (i : Option ι) : B.repr x i = x i - x none * c i := by
    rw [Basis.map_repr, LinearEquiv.trans_apply,
      LinearEquiv.transvection.symm_eq hc (by rw [map_neg, hc, neg_zero]),
      LinearEquiv.transvection.apply]
    simp [c, sub_eq_add_neg]
  have hT : LinearMap.det (T : (Option ι → K) →ₗ[K] Option ι → K) = 1 := by
    rw [← LinearEquiv.coe_det, show LinearEquiv.det T = 1 from
      LinearEquiv.transvection.det_eq_one _, Units.val_one]
  have hdet : (Matrix.of ⇑B).det = 1 := by
    rw [← Pi.basisFun_det_apply, Basis.coe_map, ← LinearEquiv.coe_toLinearMap, Basis.det_comp,
      Basis.det_self, mul_one, hT]
  -- The coefficient ideals: `𝓞 K` at the denominator and `v` at the other coordinates.
  let J : Option ι → Ideal (𝓞 K) := fun o ↦ o.elim ⊤ fun _ ↦ v
  have hJ (i : Option ι) : J i ≠ ⊥ := by
    cases i with
    | none => exact top_ne_bot
    | some j => exact hv
  have hΛ (x : Option ι → K) :
      x ∈ (v.congruenceLattice a).map
          (LinearMap.compLeft (Algebra.linearMap (𝓞 K) K) (Option ι)) ↔
        ∀ i, B.repr x i ∈ IsLocalization.coeSubmodule K (J i) := by
    simp only [Option.forall, hrepr, IsLocalization.mem_coeSubmodule, Submodule.mem_map,
      mem_congruenceLattice_iff_of_mk_eq hb]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨y none, by simp [J], by simp [c]⟩, fun j ↦ ⟨_, hy j, ?_⟩⟩
      simp [c, mul_comm]
    · rintro ⟨⟨y₀, -, hy₀⟩, hz⟩
      choose z hzv hz using hz
      refine ⟨fun o ↦ o.elim y₀ fun j ↦ z j + b j * y₀, fun j ↦ by simpa [J] using hzv j,
        funext fun o ↦ ?_⟩
      cases o with
      | none => simpa [c] using hy₀
      | some j =>
        have hx : x none = y₀ := by simpa [c] using hy₀.symm
        have hzj : (z j : K) = x (some j) - x none * b j := by simpa [c] using hz j
        simp only [LinearMap.compLeft_apply, Function.comp_apply, Option.elim_some,
          Algebra.linearMap_apply]
        push_cast
        linear_combination hzj - (b j : K) * hx
  rw [congruenceMixedLattice_eq_mixedImage, Submodule.covolume_mixedImage_of_pseudoBasis B hJ hΛ]
  simp [hdet, covolume_integerLattice, Fintype.prod_option, J]

end Ideal
