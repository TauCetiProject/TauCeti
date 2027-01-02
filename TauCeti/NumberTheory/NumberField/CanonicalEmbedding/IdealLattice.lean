/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
public import TauCeti.NumberTheory.NumberField.FractionalIdeal.Basic
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.RingTheory.FractionalIdeal.Norm

/-!
# Ideal lattices in the mixed embedding

An invertible fractional ideal `I` of a number field `K` is a full `ℤ`-lattice in `K`, and its
image `mixedEmbedding.idealLattice K I` is a full lattice in the mixed space.  If `J ≤ I` are two
such ideals, the index of `J` in `I` is the ratio of their absolute norms.  This is the
lattice-theoretic meaning of the norm of a fractional ideal: for an integral ideal `𝔞`, the
lattice of `I * 𝔞` has index `N 𝔞` in the lattice of `I`, which is how congruence conditions
modulo `𝔞` are counted among the lattice points of `I`.

The index is computed in `K` by `NumberField.relIndex_fractionalIdeal_eq_absNorm_div_absNorm`, and
transported to the mixed space along the injective embedding. The embedding also identifies the
nonzero elements of `I` with the nonzero lattice points. The covolume formulas express complex
powers of the lattice covolume in terms of the ideal norm, the number of complex places, and the
absolute discriminant.

## Main definitions

* `NumberField.mixedEmbedding.idealLatticeEquiv`: the bijection between the points of a fractional
  ideal `I` and the points of its lattice `idealLattice K I`, given by the mixed embedding.
* `NumberField.mixedEmbedding.coeIdealLatticeEquiv`: the same bijection for the fractional ideal
  `I` in place of its underlying submodule.
* `NumberField.mixedEmbedding.nonzeroIdealPointEquiv`: the mixed embedding on nonzero points of
  a fractional ideal and its lattice.
* `Ideal.mixedBasisElem`: the `ν`-th `ℤ`-basis element of a nonzero integral ideal `I` in `K`,
  indexed by `NumberField.mixedEmbedding.index K`.
* `Ideal.mixedLatticeBasis`: an `ℝ`-basis of `mixedSpace K` indexed by `index K` whose `ℤ`-span is
  the mixed-space lattice of `I`.

## Main results

* `NumberField.mixedEmbedding.relIndex_idealLattice`: the index of the lattice of `J` in the
  lattice of `I` is `absNorm J / absNorm I`.
* `NumberField.mixedEmbedding.relIndex_idealLattice_mul_mk0`: the lattice of `I * 𝔞` has index
  `N 𝔞` in the lattice of `I`.
* `NumberField.mixedEmbedding.covolume_idealLattice_mul_mk0`: the covolume of the lattice of
  `I * 𝔞` is `N 𝔞` times the covolume of the lattice of `I`.
* `NumberField.mixedEmbedding.covolume_sq_idealLattice_cpow`: the complex power of the squared
  covolume in terms of the ideal norm, the number of complex places, and the discriminant.
* `NumberField.mixedEmbedding.covolume_sq_idealLattice_cpow_mul_absNorm_cpow`: the inverse norm
  and complex-place factors cancel in that power, leaving the discriminant factor.
* `NumberField.mixedEmbedding.norm_ne_zero_of_mem_idealLattice`: the nonzero points of an ideal
  lattice have nonzero norm.
* `NumberField.mixedEmbedding.exists_coeIdeal_eq_spanSingleton_mul_and_absNorm_le`: for a nonzero
  `x ∈ I⁻¹` of mixed norm at most `c`, the product `x I` is a nonzero ideal of `𝓞 K` of norm at most
  `c * N(I)`.
* `NumberField.mixedEmbedding.mixedEmbedding_mul_mem_idealLattice_iff`: multiplication by the
  image of `a ∈ Kˣ` carries the lattice of `I` onto the lattice of `(a) I`.
* `NumberField.mixedEmbedding.norm_coe_idealLattice_eq_zero_iff`: a point of `idealLattice K I`
  has mixed norm zero iff it is zero.
* `NumberField.mixedEmbedding.summable_indicator_one_add_norm_pow_inv`: `ξ ↦ (1 + ‖σ ξ‖)^(-k)` is
  summable over a fractional ideal once `k` exceeds the rank of its lattice.
* `Ideal.mixedBasisElem_mem`, `Ideal.linearIndependent_mixedBasisElem`,
  `Ideal.span_int_mixedBasisElem`: `Ideal.mixedBasisElem` lies in `IsLocalization.coeSubmodule K I`,
  is `ℤ`-linearly independent, and spans `IsLocalization.coeSubmodule K I` over `ℤ`.
* `Ideal.mem_coeSubmodule_iff_mem_span_mixedLatticeBasis`,
  `Ideal.isAddFundamentalDomain_mixedLatticeBasis`,
  `Ideal.abs_det_stdBasis_mixedLatticeBasis`: the `ℤ`-span, fundamental domain, and change-of-basis
  determinant (`N(I) * covolume 𝓞_K`) of `Ideal.mixedLatticeBasis`.
-/

public section

open MeasureTheory Module NumberField NumberField.mixedEmbedding Set
open scoped nonZeroDivisors

namespace NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- The ideal lattice of `I` is the image of `I` under the mixed embedding, as an additive
subgroup. -/
theorem idealLattice_toAddSubgroup (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (idealLattice K I).toAddSubgroup =
      (I : Submodule (𝓞 K) K).toAddSubgroup.map (mixedEmbedding K).toAddMonoidHom := by
  ext x
  simp [eq_comm]

/-- **The index of one ideal lattice in another is the ratio of the norms.**  For invertible
fractional ideals `J ≤ I` of a number field, the lattice of `J` has index `absNorm J / absNorm I`
in the lattice of `I`. -/
theorem relIndex_idealLattice {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJI : (J : FractionalIdeal (𝓞 K)⁰ K) ≤ I) :
    ((idealLattice K J).toAddSubgroup.relIndex (idealLattice K I).toAddSubgroup : ℚ) =
      FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) /
        FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [idealLattice_toAddSubgroup, idealLattice_toAddSubgroup,
    AddSubgroup.relIndex_map_map_of_injective _ _ (mixedEmbedding_injective K),
    relIndex_fractionalIdeal_eq_absNorm_div_absNorm hJI]

/-- **The index of the lattice of `I * 𝔞`.**  For an integral ideal `𝔞`, the lattice of `I * 𝔞`
has index `N 𝔞` in the lattice of `I`. -/
theorem relIndex_idealLattice_mul_mk0 (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (𝔞 : (Ideal (𝓞 K))⁰) :
    (idealLattice K (I * FractionalIdeal.mk0 K 𝔞)).toAddSubgroup.relIndex
      (idealLattice K I).toAddSubgroup = Ideal.absNorm (𝔞 : Ideal (𝓞 K)) := by
  have hI : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.absNorm_eq_zero_iff.not.mpr I.ne_zero
  have := relIndex_idealLattice (I := I) (J := I * FractionalIdeal.mk0 K 𝔞)
    (mul_le_of_le_one_right' FractionalIdeal.coeIdeal_le_one)
  rw [Units.val_mul, map_mul, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm,
    mul_div_cancel_left₀ _ hI] at this
  exact_mod_cast this

open scoped Classical in
/-- **The covolume of the lattice of `I * 𝔞`** is `N 𝔞` times the covolume of the lattice of
`I`. -/
theorem covolume_idealLattice_mul_mk0 (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (𝔞 : (Ideal (𝓞 K))⁰) :
    ZLattice.covolume (idealLattice K (I * FractionalIdeal.mk0 K 𝔞)) =
      Ideal.absNorm (𝔞 : Ideal (𝓞 K)) * ZLattice.covolume (idealLattice K I) := by
  rw [covolume_idealLattice, covolume_idealLattice, Units.val_mul, map_mul,
    FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm]
  push_cast
  ring

open Complex InfinitePlace in
open scoped Classical in
/-- Complex power `(V_{σ(I)} ^ 2) ^ (s / 2)` expanded in terms of `N(I)`, `2 ^ (-r₂)`, and
`|d_K|`. -/
theorem covolume_sq_idealLattice_cpow (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : ℂ) :
    (ZLattice.covolume (idealLattice K I) ^ 2 : ℂ) ^ (s / 2) =
      ((FractionalIdeal.absNorm I.val : ℝ) : ℂ) ^ s *
        (((2⁻¹ : ℝ) : ℂ) ^ s) ^ nrComplexPlaces K *
        (((|discr K| : ℤ) : ℂ)) ^ (s / 2) := by
  set N_I : ℝ := (FractionalIdeal.absNorm I.val : ℝ)
  set D_K : ℝ := ((|discr K| : ℤ) : ℝ)
  have hNI_pos : 0 < N_I := Rat.cast_pos.mpr (FractionalIdeal.absNorm_pos I.ne_zero)
  have hDK_pos : 0 < D_K := Int.cast_pos.mpr (abs_pos.mpr (discr_ne_zero K))
  have hV_pos : 0 < ZLattice.covolume (idealLattice K I) := ZLattice.covolume_pos (idealLattice K I)
  have h1 : (ZLattice.covolume (idealLattice K I) ^ 2 : ℂ) ^ (s / 2) =
      (ZLattice.covolume (idealLattice K I) : ℂ) ^ s := by
    rw [TauCeti.ofReal_pow_cpow hV_pos.le 2 (s / 2), Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero]
  have hcov : ZLattice.covolume (idealLattice K I) = N_I * 2⁻¹ ^ nrComplexPlaces K * √D_K := by
    rw [covolume_idealLattice]
    simp [N_I, D_K]
  rw [h1, hcov, ofReal_mul,
    Complex.ofReal_mul_cpow (mul_nonneg hNI_pos.le (by positivity)),
    ofReal_mul, Complex.ofReal_mul_cpow hNI_pos.le, ofReal_pow,
    TauCeti.ofReal_pow_cpow (by positivity) (nrComplexPlaces K) s, cpow_nat_mul,
    Real.sqrt_eq_rpow, ← cpow_mul_ofReal_nonneg hDK_pos.le, ofReal_intCast |discr K|]
  congr 2
  push_cast
  ring

open Complex InfinitePlace in
open scoped Classical in
/-- In the covolume power, the inverse ideal norm and the complex-place powers of two cancel,
leaving the absolute discriminant to the power `s / 2`. -/
theorem covolume_sq_idealLattice_cpow_mul_absNorm_cpow
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : ℂ) :
    (ZLattice.covolume (idealLattice K I) ^ 2 : ℂ) ^ (s / 2) *
      ((FractionalIdeal.absNorm I.val : ℚ) : ℂ) ^ (-s) * ((2 : ℂ) ^ s) ^ nrComplexPlaces K =
      ((|discr K| : ℤ) : ℂ) ^ (s / 2) := by
  set N_I : ℝ := (FractionalIdeal.absNorm I.val : ℝ)
  have hNI : 0 < N_I := Rat.cast_pos.mpr (FractionalIdeal.absNorm_pos I.ne_zero)
  have hnorm : (N_I : ℂ) ^ s * ((FractionalIdeal.absNorm I.val : ℚ) : ℂ) ^ (-s) = 1 := by
    rw [← ofReal_ratCast, ← cpow_add _ _ (ofReal_ne_zero.mpr hNI.ne'), add_neg_cancel,
      cpow_zero]
  have htwo :
      (((2⁻¹ : ℝ) : ℂ) ^ s) ^ nrComplexPlaces K * ((2 : ℂ) ^ s) ^ nrComplexPlaces K = 1 := by
    rw [← ofReal_ofNat, ← mul_pow, ← Complex.ofReal_mul_cpow (by positivity)]
    norm_num
  rw [covolume_sq_idealLattice_cpow]
  calc
    _ = ((N_I : ℂ) ^ s * ((FractionalIdeal.absNorm I.val : ℚ) : ℂ) ^ (-s)) *
        ((((2⁻¹ : ℝ) : ℂ) ^ s) ^ nrComplexPlaces K * ((2 : ℂ) ^ s) ^ nrComplexPlaces K) *
        ((|discr K| : ℤ) : ℂ) ^ (s / 2) := by ring
    _ = _ := by rw [hnorm, htwo, one_mul, one_mul]

/-- A nonzero point of an ideal lattice has nonzero norm: it is the image of a nonzero element of
`K`, whose norm `|N(a)|` does not vanish. -/
theorem norm_ne_zero_of_mem_idealLattice {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {x : mixedSpace K}
    (hx : x ∈ idealLattice K I) (h0 : x ≠ 0) : mixedEmbedding.norm x ≠ 0 := by
  obtain ⟨a, -, rfl⟩ := (mem_idealLattice K I).mp hx
  exact fun h ↦ h0 ((norm_eq_zero_iff' (mem_range_self a)).mp h)

/-- **The cofactor ideal of an element of bounded norm.** If `x` is a nonzero element of the inverse
of a fractional ideal `I`, and the norm of its image in the mixed space is at most `c`, then `x I`
is a nonzero ideal of `𝓞 K` of absolute norm at most `c * N(I)`. -/
theorem exists_coeIdeal_eq_spanSingleton_mul_and_absNorm_le {I : FractionalIdeal (𝓞 K)⁰ K} {x : K}
    (hx0 : x ≠ 0) (hx : x ∈ I⁻¹) {c : ℝ} (hc : mixedEmbedding.norm (mixedEmbedding K x) ≤ c) :
    ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧
      (J : FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ x * I ∧
      (Ideal.absNorm J : ℝ) ≤ c * FractionalIdeal.absNorm I := by
  have hI : I ≠ 0 := fun h ↦ hx0 <| by simpa [h] using hx
  obtain ⟨J, hJ, hJN⟩ := FractionalIdeal.exists_coeIdeal_eq_spanSingleton_mul_of_mem_inv hx
  refine ⟨J, FractionalIdeal.coeIdeal_ne_zero (K := K).1 <| hJ ▸
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.2 hx0) hI, hJ, ?_⟩
  rw [norm_eq_norm] at hc
  calc (Ideal.absNorm J : ℝ) = |Algebra.norm ℚ x| * FractionalIdeal.absNorm I := by
        exact_mod_cast hJN
    _ ≤ c * FractionalIdeal.absNorm I := by
        gcongr
        exact_mod_cast FractionalIdeal.absNorm_nonneg I

/-- Multiplication by the image of `a ∈ Kˣ` carries the lattice of `I` onto the lattice of
`(a) I`. -/
theorem mixedEmbedding_mul_mem_idealLattice_iff (a : Kˣ) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {x : mixedSpace K} :
    mixedEmbedding K (a : K) * x ∈ idealLattice K (toPrincipalIdeal (𝓞 K) K a * I) ↔
      x ∈ idealLattice K I := by
  simp only [mem_idealLattice, Units.val_mul, coe_toPrincipalIdeal, SetLike.mem_coe,
    FractionalIdeal.mem_singleton_mul]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
    exact ⟨z, hz, (a.isUnit.map (mixedEmbedding K)).mul_right_injective
      ((map_mul _ _ _).symm.trans h)⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, map_mul _ _ _⟩

/-- A point of `idealLattice K I` has mixed norm zero if and only if it is zero. -/
@[simp]
theorem norm_coe_idealLattice_eq_zero_iff {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    {x : idealLattice K I} :
    mixedEmbedding.norm (x : mixedSpace K) = 0 ↔ x = 0 := by
  obtain ⟨a, _, ha⟩ := (mem_idealLattice K I).mp x.property
  rw [← ha, norm_eq_zero_iff' ⟨a, rfl⟩, ha, Submodule.coe_eq_zero]

/-- The points of a fractional ideal are in bijection with the points of its lattice in the mixed
space, which is the image of the ideal under the mixed embedding. -/
noncomputable def idealLatticeEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (I : Submodule (𝓞 K) K) ≃ idealLattice K I :=
  (LinearEquiv.ofInjective _ ((mixedEmbedding_injective K).comp Subtype.val_injective)).toEquiv

/-- `idealLatticeEquiv` sends a point of the ideal to its mixed embedding. -/
@[simp]
theorem coe_idealLatticeEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a : (I : Submodule (𝓞 K) K)) :
    (idealLatticeEquiv I a : mixedSpace K) = mixedEmbedding K a :=
  LinearEquiv.ofInjective_apply (h := (mixedEmbedding_injective K).comp Subtype.val_injective) _ a

/-- The mixed embedding identifies the nonzero elements of a fractional ideal with the
nonzero points of its ideal lattice. -/
noncomputable def nonzeroIdealPointEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    {a : (I : Submodule (𝓞 K) K) // (a : K) ≠ 0} ≃ {z : idealLattice K I // z ≠ 0} :=
  Equiv.subtypeEquiv (idealLatticeEquiv I) fun a ↦ by
    have h := (Submodule.coe_eq_zero (p := idealLattice K I) (x := idealLatticeEquiv I a)).not
    rwa [coe_idealLatticeEquiv, map_eq_zero_iff _ (mixedEmbedding_injective K)] at h

/-- On nonzero points, `nonzeroIdealPointEquiv` acts by the mixed embedding. -/
@[simp]
theorem coe_nonzeroIdealPointEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (a : {a : (I : Submodule (𝓞 K) K) // (a : K) ≠ 0}) :
    ((nonzeroIdealPointEquiv I a).val : mixedSpace K) = mixedEmbedding K (a.val : K) := by
  simp only [nonzeroIdealPointEquiv, Equiv.subtypeEquiv_apply, coe_idealLatticeEquiv]

/-- The points of a fractional ideal `I` are in bijection with the points of its lattice
`idealLattice K I`, by the mixed embedding. This is `idealLatticeEquiv` for the fractional ideal
`I` in place of its underlying submodule. -/
noncomputable def coeIdealLatticeEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    {x : K // x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)} ≃ idealLattice K I :=
  (Equiv.subtypeEquivRight fun _ ↦ FractionalIdeal.mem_coeToSubmodule.symm).trans
    (idealLatticeEquiv I)

/-- `coeIdealLatticeEquiv` sends a point of the ideal to its mixed embedding. -/
@[simp]
theorem coe_coeIdealLatticeEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (x : {x : K // x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)}) :
    (coeIdealLatticeEquiv I x : mixedSpace K) = mixedEmbedding K x := by
  simp [coeIdealLatticeEquiv]

open scoped Classical in
/-- On a fractional ideal `I`, extended by zero to `K`, the function `ξ ↦ (1 + ‖σ ξ‖)^(-k)` of the
mixed embedding `σ` is summable over `K` once `k` exceeds the rank of the lattice of `I`. -/
theorem summable_indicator_one_add_norm_pow_inv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {k : ℕ}
    (hk : finrank ℤ (idealLattice K I) < k) :
    Summable (((I : FractionalIdeal (𝓞 K)⁰ K) : Set K).indicator
      fun ξ ↦ ((1 + ‖mixedEmbedding K ξ‖) ^ k)⁻¹) := by
  rw [← summable_subtype_iff_indicator]
  refine ((coeIdealLatticeEquiv I).summable_iff.2
    (ZLattice.summable_one_add_norm_pow_inv _ hk)).congr fun x ↦ ?_
  simp [SetLike.coe_sort_coe]

end NumberField.mixedEmbedding

noncomputable section

namespace Ideal

variable {K : Type*} [Field K] [NumberField K] {I : Ideal (𝓞 K)}

/-- The nonzero fractional ideal unit attached to a nonzero ideal `I` of `𝓞 K`. -/
private abbrev toFractionalIdealUnit (hI : I ≠ ⊥) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr hI)

open Classical in
/-- Equivalence between `index K` and the `ℤ`-basis index of `I`. -/
private def indexEquivChooseBasis (hI : I ≠ ⊥) :
    index K ≃ Free.ChooseBasisIndex ℤ (toFractionalIdealUnit hI) :=
  Fintype.equivOfCardEq <| by
    rw [← finrank_eq_card_chooseBasisIndex, fractionalIdeal_rank, RingOfIntegers.rank,
      ← mixedEmbedding.finrank K, ← finrank_eq_card_basis (stdBasis K)]

open Classical in
/-- The `ν`-th `ℤ`-basis element of `I` in `K`, indexed by `index K`. -/
def mixedBasisElem (hI : I ≠ ⊥) (ν : index K) : K :=
  basisOfFractionalIdeal K (toFractionalIdealUnit hI) (indexEquivChooseBasis hI ν)

open Classical in
/-- An `ℝ`-basis of `mixedSpace K` indexed by `index K` whose `ℤ`-span is the mixed-space lattice
of the nonzero ideal `I`. -/
def mixedLatticeBasis (hI : I ≠ ⊥) : Basis (index K) ℝ (mixedSpace K) :=
  (fractionalIdealLatticeBasis K (toFractionalIdealUnit hI)).reindex
    (indexEquivChooseBasis hI).symm

/-- `Ideal.mixedLatticeBasis` embeds `Ideal.mixedBasisElem` via `mixedEmbedding K`. -/
@[simp]
theorem mixedLatticeBasis_apply (hI : I ≠ ⊥) (ν : index K) :
    I.mixedLatticeBasis hI ν = mixedEmbedding K (I.mixedBasisElem hI ν) := by
  classical
  rw [mixedLatticeBasis, Basis.reindex_apply, Equiv.symm_symm,
    fractionalIdealLatticeBasis_apply, mixedBasisElem]

/-- A scalar `x : K` lies in `I` if and only if its mixed embedding lies in the `ℤ`-span of
`I.mixedLatticeBasis hI`. -/
theorem mem_coeSubmodule_iff_mem_span_mixedLatticeBasis (hI : I ≠ ⊥) (x : K) :
    x ∈ IsLocalization.coeSubmodule K I ↔
      mixedEmbedding K x ∈ Submodule.span ℤ (range (I.mixedLatticeBasis hI)) := by
  classical
  rw [mixedLatticeBasis, Basis.coe_reindex, range_comp, Equiv.range_eq_univ, image_univ,
    span_idealLatticeBasis, mem_idealLattice]
  refine ⟨fun hx ↦ ⟨x, ?_, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
  · simpa [toFractionalIdealUnit] using hx
  · obtain rfl := mixedEmbedding_injective K hyx
    simpa [toFractionalIdealUnit] using hy

/-- The family `I.mixedBasisElem hI` is linearly independent over `ℤ`. -/
theorem linearIndependent_mixedBasisElem (hI : I ≠ ⊥) :
    LinearIndependent ℤ (I.mixedBasisElem hI) :=
  ((basisOfFractionalIdeal K (toFractionalIdealUnit hI)).linearIndependent.restrict_scalars' ℤ).comp
    _ (indexEquivChooseBasis hI).injective

open Classical in
private theorem mixedBasisElem_eq_comp (hI : I ≠ ⊥) :
    I.mixedBasisElem hI =
      basisOfFractionalIdeal K (toFractionalIdealUnit hI) ∘ indexEquivChooseBasis hI :=
  funext fun _ ↦ rfl

/-- The `ℤ`-span of `I.mixedBasisElem hI` in `K` is `IsLocalization.coeSubmodule K I`. -/
@[simp]
theorem span_int_mixedBasisElem (hI : I ≠ ⊥) :
    Submodule.span ℤ (range (I.mixedBasisElem hI)) =
      (IsLocalization.coeSubmodule K I).restrictScalars ℤ := by
  classical
  ext x
  rw [I.mixedBasisElem_eq_comp hI, Submodule.restrictScalars_mem, range_comp, Equiv.range_eq_univ,
    image_univ, mem_span_basisOfFractionalIdeal]
  simp [toFractionalIdealUnit]

/-- Every element `I.mixedBasisElem hI ν` belongs to `IsLocalization.coeSubmodule K I`. -/
theorem mixedBasisElem_mem (hI : I ≠ ⊥) (ν : index K) :
    I.mixedBasisElem hI ν ∈ IsLocalization.coeSubmodule K I := by
  rw [← Submodule.restrictScalars_mem ℤ, ← I.span_int_mixedBasisElem hI]
  exact Submodule.subset_span (mem_range_self ν)

open Classical in
/-- The `ℤ`-fundamental domain of `I.mixedLatticeBasis hI` is a fundamental domain for the
mixed-space lattice of `I`. -/
theorem isAddFundamentalDomain_mixedLatticeBasis (hI : I ≠ ⊥) :
    IsAddFundamentalDomain
      (idealLattice K
        (Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr hI)))
      (ZSpan.fundamentalDomain (I.mixedLatticeBasis hI)) := by
  rw [mixedLatticeBasis, ZSpan.fundamentalDomain_reindex]
  exact fundamentalDomain_idealLattice K (toFractionalIdealUnit hI)

open Classical in
/-- The change-of-basis determinant from `stdBasis K` to `I.mixedLatticeBasis hI` has absolute
value `N(I) * covolume (mixedEmbedding.integerLattice K)`. -/
theorem abs_det_stdBasis_mixedLatticeBasis (hI : I ≠ ⊥) :
    |(stdBasis K).det (I.mixedLatticeBasis hI)| =
      (I.absNorm : ℝ) * ZLattice.covolume (mixedEmbedding.integerLattice K) := by
  have hcov : ZLattice.covolume (idealLattice K (toFractionalIdealUnit hI)) =
      |(stdBasis K).det (I.mixedLatticeBasis hI)| := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
        (I.isAddFundamentalDomain_mixedLatticeBasis hI), measureReal_def,
      ZSpan.measure_fundamentalDomain (I.mixedLatticeBasis hI) volume (stdBasis K),
      volume_fundamentalDomain_stdBasis, mul_one, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [← hcov, covolume_idealLattice, covolume_integerLattice]
  simp [toFractionalIdealUnit, FractionalIdeal.coeIdeal_absNorm, mul_assoc]

end Ideal

end
