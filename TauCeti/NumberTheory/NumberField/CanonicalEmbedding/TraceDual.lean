/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation.Basic
import Mathlib.LinearAlgebra.Complex.Determinant
import TauCeti.NumberTheory.NumberField.Discriminant.Different
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
import TauCeti.RingTheory.FractionalIdeal.Norm

/-!
# The Euclidean dual of an ideal lattice is its trace dual

The mixed space `mixedSpace K = ℝ^r₁ × ℂ^r₂` of a number field `K` carries two pairings: the
Euclidean pairing `mixedInner`, in which a complex coordinate counts once and which is positive
definite, and the trace form `Tr_{K/ℚ} (x y)`, which is defined on `K` and is not positive at a
complex place. The linear automorphism `traceToEuclidean K`, the identity on the real coordinates
and `z ↦ 2 conj z` on the complex coordinates, converts one into the other: for `x y : K`,

`mixedInner K (σ x) (traceToEuclidean K (σ y)) = Tr_{K/ℚ} (x y)`

(`mixedInner_mixedEmbedding_traceToEuclidean`), where `σ = mixedEmbedding K`.

Consequently the Euclidean dual `mixedDual K σ(I)` of the lattice of a fractional ideal `I` is the
lattice of its trace dual `I^∨ = FractionalIdeal.dual ℤ ℚ I`, which is `(I 𝔡)⁻¹` for the different
`𝔡` of `K` (Mathlib's `FractionalIdeal.dual_eq_mul_inv`), moved by `traceToEuclidean K`
(`mixedDual_idealLattice`). One complex coordinate of `traceToEuclidean K` has real determinant
`-4` (`det_traceToEuclidean`), so comparing covolumes gives
`covol σ(I^∨) = 4^(-r₂) covol σ(I)⁻¹` (`covolume_idealLattice_dual`). This is the form in which
the dual lattice enters the theta transformation of Hecke's proof of the functional equation of
the Dedekind zeta function.

The identification also bounds the dual from below. Scale `σ(I)` by a point `u` with nonzero
real coordinates. A nonzero vector of the dual of the scaled lattice is `u⁻¹ τ(σ β)` for a
nonzero `β ∈ I^∨`, with `τ = traceToEuclidean K`, so its norm is
`4 ^ r₂ |N(β)| / |∏_w u_w ^ mult w|`, and `|N(β)| ≥ N(I^∨) = (|d_K| N(I))⁻¹`. The
arithmetic–geometric mean inequality between the Euclidean length and the norm
(`finrank_mul_rpow_le_mixedInner_self`) turns this into a lower bound for the squared length,
`[K : ℚ] (4 ^ r₂ / (|d_K| N(I) ∏_w u_w ^ mult w)²) ^ (1 / [K : ℚ])`
(`finrank_mul_rpow_le_mixedInner_self_of_mem_mixedDual`). Together with a covering transference
theorem, which bounds the covering radius of a lattice by the length of its shortest nonzero dual
vector, this shows that a suitably scaled ideal lattice covers the mixed space, which is how strong
approximation with explicit radii is proved.

## Main definitions

* `TauCeti.NumberField.mixedEmbedding.traceToEuclidean`: the identity on the real coordinates and
  `z ↦ 2 conj z` on the complex coordinates of the mixed space.

## Main statements

* `TauCeti.NumberField.mixedEmbedding.mixedInner_mixedEmbedding_traceToEuclidean`:
  `mixedInner K (σ x) (traceToEuclidean K (σ y)) = Tr_{K/ℚ} (x y)`.
* `TauCeti.NumberField.mixedEmbedding.mixedInner_traceToEuclidean_comm`: `traceToEuclidean K` is
  symmetric for `mixedInner`.
* `exists_mixedEmbedding_eq_of_forall_mixedInner_traceToEuclidean_eq_ratCast` (in
  `TauCeti.NumberField.mixedEmbedding`): a point `y` of the mixed space whose pairings
  `mixedInner K y (traceToEuclidean K (σ b))`, `b ∈ K`, are all rational is `σ a` for some `a ∈ K`.
* `TauCeti.NumberField.mixedEmbedding.normAtPlace_traceToEuclidean`: it multiplies the absolute
  value at `w` by `mult w`.
* `TauCeti.NumberField.mixedEmbedding.norm_traceToEuclidean`: it multiplies the norm by `4 ^ r₂`.
* `TauCeti.NumberField.mixedEmbedding.det_traceToEuclidean`: its determinant is `(-4) ^ r₂`.
* `TauCeti.NumberField.mixedEmbedding.comap_mixedDual_idealLattice`,
  `TauCeti.NumberField.mixedEmbedding.mixedDual_idealLattice`: the Euclidean dual of `σ(I)` is
  `traceToEuclidean K` applied to `σ(I^∨)`.
* `TauCeti.NumberField.mixedEmbedding.idealLatticeEquivMixedDual`: the same identification as a
  bijection `σ(I^∨) ≃ mixedDual K σ(I)`.
* `TauCeti.NumberField.mixedEmbedding.covolume_idealLattice_dual`:
  `covol σ(I^∨) = (4 ^ r₂)⁻¹ * covol σ(I)⁻¹`.
* `TauCeti.NumberField.mixedEmbedding.finrank_mul_rpow_le_mixedInner_self_of_mem_mixedDual`: the
  lower bound for the squared length of a nonzero vector of the dual of a scaled ideal lattice.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §5 and Chapter VII, §3.
* OpenAI, *Arithmetic tensor geometry*, December 11, 2026 edition, Lemma 16.3 (p. 78, proof
  pp. 78–79); not peer reviewed. The lower bound for the dual of a scaled ideal lattice
  (`finrank_mul_rpow_le_mixedInner_self_of_mem_mixedDual`) follows this proof: the dual is computed
  from the trace dual, and the arithmetic–geometric mean inequality is combined with
  `|N(β)| ≥ (|d_K| N(I))⁻¹`.
* grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic PBC), file
  `grh/src/Lib/Adelic/Adeles/StrongApproximation.lean`:
  `exists_mixedEmbedding_eq_of_forall_mixedInner_traceToEuclidean_eq_ratCast` adapts
  `New.exists_eq_Φ_of_forall_sum_re_rat`, which is stated for totally complex fields through
  chosen complex embeddings; here it is stated in the mixed space of any number field.
-/

public section

open Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ComplexConjugate nonZeroDivisors

namespace TauCeti.NumberField.mixedEmbedding

variable (K : Type*) [Field K]

/-! ### The change of pairing -/

/-- The linear automorphism of the mixed space that is the identity on the real coordinates and
`z ↦ 2 conj z` on the complex coordinates. It carries the trace form of `K` to the Euclidean
pairing: `mixedInner K (σ x) (traceToEuclidean K (σ y)) = Tr_{K/ℚ} (x y)`
(`mixedInner_mixedEmbedding_traceToEuclidean`). -/
noncomputable def traceToEuclidean : mixedSpace K ≃L[ℝ] mixedSpace K :=
  (ContinuousLinearEquiv.refl ℝ _).prodCongr
    (ContinuousLinearEquiv.piCongrRight fun _ ↦
      Complex.conjCLE.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)))

variable {K}

@[simp]
theorem traceToEuclidean_apply_isReal (x : mixedSpace K) (w : {w : InfinitePlace K // IsReal w}) :
    (traceToEuclidean K x).1 w = x.1 w := by
  simp [traceToEuclidean]

@[simp]
theorem traceToEuclidean_apply_isComplex (x : mixedSpace K)
    (w : {w : InfinitePlace K // IsComplex w}) :
    (traceToEuclidean K x).2 w = 2 * conj (x.2 w) := by
  simp [traceToEuclidean, Units.smul_def, Complex.real_smul]

/-- `traceToEuclidean K` multiplies the absolute value at each infinite place by its
multiplicity: it fixes the real coordinates and doubles the complex ones. -/
@[simp]
theorem normAtPlace_traceToEuclidean (x : mixedSpace K) (w : InfinitePlace K) :
    normAtPlace w (traceToEuclidean K x) = mult w * normAtPlace w x := by
  rcases isReal_or_isComplex w with hw | hw
  · rw [normAtPlace_apply_of_isReal hw, normAtPlace_apply_of_isReal hw,
      traceToEuclidean_apply_isReal, mult_isReal ⟨w, hw⟩, Nat.cast_one, one_mul]
  · rw [normAtPlace_apply_of_isComplex hw, normAtPlace_apply_of_isComplex hw,
      traceToEuclidean_apply_isComplex, mult_isComplex ⟨w, hw⟩, norm_mul, Complex.norm_conj,
      Complex.norm_ofNat, Nat.cast_ofNat]

variable [NumberField K]

/-- `traceToEuclidean K` multiplies the norm `mixedEmbedding.norm` by `4 ^ r₂`, with `r₂` the
number of complex places: it doubles each complex coordinate, which counts twice in the norm. -/
@[simp]
theorem norm_traceToEuclidean (x : mixedSpace K) :
    mixedEmbedding.norm (traceToEuclidean K x) =
      4 ^ nrComplexPlaces K * mixedEmbedding.norm x := by
  simp_rw [mixedEmbedding.norm_apply, normAtPlace_traceToEuclidean, mul_pow,
    Finset.prod_mul_distrib, prod_mult_pow_mult K ℝ]

open scoped Classical in
/-- **The Euclidean pairing against `traceToEuclidean` is the trace form**: for `x y : K`,
`mixedInner K (σ x) (traceToEuclidean K (σ y)) = Tr_{K/ℚ} (x y)`. -/
theorem mixedInner_mixedEmbedding_traceToEuclidean (x y : K) :
    mixedInner K (mixedEmbedding K x) (traceToEuclidean K (mixedEmbedding K y)) =
      Algebra.trace ℚ K (x * y) := by
  rw [← InfinitePlace.sum_mult_mul_re_embedding_eq_trace, sum_eq_sum_add_sum, mixedInner_def]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ ↦ ?_
  · rw [mult_isReal, Nat.cast_one, one_mul, ← embedding_of_isReal_apply w.property,
      Complex.ofReal_re,
      map_mul]
    simp
  · simp only [mixedEmbedding_apply_isComplex, traceToEuclidean_apply_isComplex, map_mul,
      Complex.conj_conj, mult_isComplex, Nat.cast_ofNat]
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

/-- `traceToEuclidean K` is symmetric for the Euclidean pairing: both sides are the trace form
`∑_{w real} x_w y_w + ∑_{w complex} 2 Re (x_w y_w)`. -/
theorem mixedInner_traceToEuclidean_comm (x y : mixedSpace K) :
    mixedInner K x (traceToEuclidean K y) = mixedInner K y (traceToEuclidean K x) := by
  simp only [mixedInner_def, traceToEuclidean_apply_isReal, traceToEuclidean_apply_isComplex,
    map_mul, map_ofNat, Complex.conj_conj, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
    Complex.im_ofNat]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

open scoped Classical in
/-- **A point of the mixed space with rational trace pairings against `K` lies in `K`**: if
`mixedInner K y (traceToEuclidean K (σ b))` is rational for every `b : K`, then `y = σ a` for some
`a : K`. -/
theorem exists_mixedEmbedding_eq_of_forall_mixedInner_traceToEuclidean_eq_ratCast
    {y : mixedSpace K}
    (h : ∀ b : K, ∃ q : ℚ, mixedInner K y (traceToEuclidean K (mixedEmbedding K b)) = q) :
    ∃ a : K, mixedEmbedding K a = y := by
  set β := latticeBasis K
  set v := integralBasis K
  -- the pairing of `y` against `σ b` is linear in the coordinates of `y` in the basis `σ v`
  have hpair (b : K) : mixedInner K y (traceToEuclidean K (mixedEmbedding K b)) =
      ∑ i, β.repr y i * Algebra.trace ℚ K (v i * b) := by
    rw [← mixedInnerBilin_apply]
    conv_lhs => rw [← β.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      mixedInnerBilin_apply, β, v, latticeBasis_apply, mixedInner_mixedEmbedding_traceToEuclidean]
  -- pairing with the trace dual basis picks out a coordinate, which is therefore rational
  have hrat (j) : ∃ q : ℚ, β.repr y j = q := by
    obtain ⟨q, hq⟩ := h (v.traceDual j)
    refine ⟨q, ?_⟩
    rw [← hq, hpair, Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
    simp
  choose q hq using hrat
  refine ⟨∑ j, q j • v j, ?_⟩
  conv_rhs => rw [← β.sum_repr y]
  simp only [map_sum, map_rat_smul, hq, Rat.cast_smul_eq_qsmul, β, latticeBasis_apply, v]

variable (K)

open scoped Classical in
/-- The determinant of `traceToEuclidean K` is `(-4) ^ r₂`: each complex coordinate
`z ↦ 2 conj z` has real determinant `2 ^ 2 * (-1) = -4`. -/
theorem det_traceToEuclidean :
    LinearMap.det (traceToEuclidean K : mixedSpace K →ₗ[ℝ] mixedSpace K) =
      (-4) ^ nrComplexPlaces K := by
  have h : (traceToEuclidean K : mixedSpace K →ₗ[ℝ] mixedSpace K) =
      LinearMap.prodMap LinearMap.id (LinearMap.pi fun w ↦
        ((2 : ℝ) • Complex.conjAe.toLinearEquiv.toLinearMap) ∘ₗ LinearMap.proj w) := by
    refine LinearMap.ext fun x ↦ ?_
    ext w
    · simp
    · simp [Complex.real_smul]
  rw [h, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_pi, Finset.prod_const,
    LinearMap.det_smul, Complex.finrank_real_complex, Complex.det_conjAe, Finset.card_univ,
    nrComplexPlaces]
  norm_num

open scoped Classical in
/-- The absolute value of the determinant of `traceToEuclidean K` is `4 ^ r₂`. -/
theorem abs_det_traceToEuclidean :
    |LinearMap.det (traceToEuclidean K : mixedSpace K →ₗ[ℝ] mixedSpace K)| =
      4 ^ nrComplexPlaces K := by
  rw [det_traceToEuclidean, abs_pow, abs_neg, abs_of_pos four_pos]

/-! ### The dual of an ideal lattice -/

variable {K}

open scoped Classical in
/-- **The Euclidean dual of an ideal lattice is its trace dual**: pulled back along
`traceToEuclidean K`, the Euclidean dual `mixedDual K σ(I)` of the lattice of a fractional ideal
`I` is the lattice `σ(J)` of its trace dual `J = I^∨ = FractionalIdeal.dual ℤ ℚ I`. -/
theorem comap_mixedDual_idealLattice {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K)) :
    ZLattice.comap ℝ (mixedDual K (idealLattice K I)) (traceToEuclidean K).toLinearMap =
      idealLattice K J := by
  ext y
  simp only [ZLattice.mem_comap, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv,
    mem_mixedDual, mem_idealLattice]
  constructor
  · intro h
    -- Read the integral pairings of `y` against the basis `σ(β)` of `σ(I)` as the coordinates of
    -- a point of `J` in the trace dual basis `β^∨`.
    let β := basisOfFractionalIdeal K I
    have hβ (i) : β i ∈ (I : Set K) :=
      (mem_span_basisOfFractionalIdeal K).mp (Submodule.subset_span (Set.mem_range_self i))
    choose n hn using fun i ↦ h _ ⟨β i, hβ i, rfl⟩
    refine ⟨∑ i, (n i : ℚ) • β.traceDual i, ?_, ?_⟩
    · have hspan : (FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) :
          Submodule (𝓞 K) K).restrictScalars ℤ = Submodule.span ℤ (Set.range β.traceDual) := by
        rw [FractionalIdeal.coeToSubmodule_dual _ _ I.ne_zero]
        refine Submodule.traceDual_span_of_basis ℤ _ β ?_
        ext x
        simp [β, mem_span_basisOfFractionalIdeal]
      have : ∑ i, (n i : ℚ) • β.traceDual i ∈ Submodule.span ℤ (Set.range β.traceDual) :=
        Submodule.sum_mem _ fun i _ ↦ by
          rw [Int.cast_smul_eq_zsmul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
      rw [← hspan] at this
      rwa [SetLike.mem_coe, hJ]
    · refine (traceToEuclidean K).injective
        (eq_of_forall_mixedInner_eq K (fractionalIdealLatticeBasis K I) fun i ↦ ?_)
      rw [fractionalIdealLatticeBasis_apply, mixedInner_mixedEmbedding_traceToEuclidean, hn i]
      simp [Finset.mul_sum, β]
  · rintro ⟨x, hx, rfl⟩ _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, hJ, FractionalIdeal.mem_dual I.ne_zero] at hx
    obtain ⟨n, hn⟩ := hx a ha
    refine ⟨n, ?_⟩
    rw [mixedInner_mixedEmbedding_traceToEuclidean, mul_comm, ← Algebra.traceForm_apply, ← hn]
    simp

open scoped Classical in
/-- **The Euclidean dual of an ideal lattice is its trace dual**: the Euclidean dual
`mixedDual K σ(I)` of the lattice of a fractional ideal `I` is the image under
`traceToEuclidean K` of the lattice `σ(J)` of its trace dual
`J = I^∨ = FractionalIdeal.dual ℤ ℚ I`. -/
theorem mixedDual_idealLattice {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K)) :
    mixedDual K (idealLattice K I) =
      (idealLattice K J).map ((traceToEuclidean K).toLinearMap.restrictScalars ℤ) := by
  rw [← comap_mixedDual_idealLattice hJ, ZLattice.comap]
  exact (Submodule.map_comap_eq_of_surjective
    (f := (traceToEuclidean K).toLinearMap.restrictScalars ℤ) (traceToEuclidean K).surjective
    _).symm

open scoped Classical in
/-- `traceToEuclidean K` maps the lattice `σ(J)` of the trace dual `J = I^∨` bijectively onto the
Euclidean dual `mixedDual K σ(I)` of the lattice of `I`. -/
noncomputable def idealLatticeEquivMixedDual {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K)) :
    idealLattice K J ≃ mixedDual K (idealLattice K I) :=
  (traceToEuclidean K).toEquiv.subtypeEquiv fun y ↦ by
    rw [← comap_mixedDual_idealLattice hJ, ZLattice.mem_comap, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toEquiv]

open scoped Classical in
@[simp]
theorem coe_idealLatticeEquivMixedDual {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K)) (y : idealLattice K J) :
    (idealLatticeEquivMixedDual hJ y : mixedSpace K) = traceToEuclidean K y :=
  (rfl)

open scoped Classical in
/-- **The covolume of the trace dual**: `covol σ(J) = (4 ^ r₂)⁻¹ * covol σ(I)⁻¹` for the trace
dual `J = I^∨ = FractionalIdeal.dual ℤ ℚ I` of a fractional ideal `I`. -/
theorem covolume_idealLattice_dual {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hJ : (J : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K)) :
    ZLattice.covolume (idealLattice K J) =
      (4 ^ nrComplexPlaces K : ℝ)⁻¹ * (ZLattice.covolume (idealLattice K I))⁻¹ := by
  rw [← comap_mixedDual_idealLattice hJ,
    ZLattice.covolume_comap_continuousLinearEquiv _ (traceToEuclidean K) MeasureTheory.volume,
    abs_det_traceToEuclidean, covolume_mixedDual]

open scoped Classical in
/-- **The dual of a scaled ideal lattice has no short vectors.** Let `I` be a fractional ideal and
`u` a point with real coordinates. Every nonzero vector `y` of the Euclidean dual of the lattice
`u σ(I)` has squared Euclidean length at least
`[K : ℚ] (4 ^ r₂ / (|d_K| N(I) ∏_w u_w ^ mult w)²) ^ (1 / [K : ℚ])`, where `r₂` is the number of
complex places and `d_K` the discriminant. If a coordinate of `u` vanishes, the bound is `0`. -/
theorem finrank_mul_rpow_le_mixedInner_self_of_mem_mixedDual {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    {u : realSpace K} {y : mixedSpace K}
    (hy : y ∈ mixedDual K
      ((idealLattice K I).map (LinearMap.mulLeft ℤ (mixedSpaceOfRealSpace u))))
    (hy₀ : y ≠ 0) :
    finrank ℚ K * (4 ^ nrComplexPlaces K / (|(discr K : ℝ)| *
      (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) * ∏ w, u w ^ mult w) ^ 2) ^
        (finrank ℚ K : ℝ)⁻¹ ≤ mixedInner K y y := by
  set P : ℝ := ∏ w, u w ^ mult w with hPdef
  by_cases hP : P = 0
  · rw [hP, mul_zero, zero_pow two_ne_zero, div_zero,
      Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr finrank_pos.ne')), mul_zero]
    exact mixedInner_self_nonneg K y
  have hu (w : InfinitePlace K) : u w ≠ 0 :=
    fun h ↦ hP (Finset.prod_eq_zero (Finset.mem_univ w) (by simp [h]))
  set J : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    Units.mk0 (FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K))
      (FractionalIdeal.dual_ne_zero ℤ ℚ I.ne_zero) with hJ
  rw [mixedDual_map_mulLeft K _ hu, mixedDual_idealLattice (J := J) rfl] at hy
  obtain ⟨_, ⟨_, hz, rfl⟩, rfl⟩ := hy
  obtain ⟨β, hβ, rfl⟩ := (mem_idealLattice K J).mp hz
  simp only [LinearMap.mulLeft_apply, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv] at hy₀ ⊢
  have hβ₀ : β ≠ 0 := by rintro rfl; simp at hy₀
  -- the norm of `y = u⁻¹ τ(σ β)` is `4 ^ r₂ |N(β)| / |∏_w u_w ^ mult w|`
  have hnorm : mixedEmbedding.norm (mixedSpaceOfRealSpace u⁻¹ *
      traceToEuclidean K (mixedEmbedding K β)) =
        4 ^ nrComplexPlaces K * |(Algebra.norm ℚ β : ℝ)| / |P| := by
    have hu' : mixedEmbedding.norm (mixedSpaceOfRealSpace u⁻¹) = |P|⁻¹ := by
      have h (w : InfinitePlace K) : normAtPlace w (mixedSpaceOfRealSpace u⁻¹) = |u w|⁻¹ := by
        rcases isReal_or_isComplex w with hw | hw <;>
          simp [normAtPlace_apply_of_isReal, normAtPlace_apply_of_isComplex, hw,
            mixedSpaceOfRealSpace_apply]
      simp_rw [hPdef, Finset.abs_prod, abs_pow, mixedEmbedding.norm_apply, h, inv_pow,
        Finset.prod_inv_distrib]
    rw [map_mul, hu', norm_traceToEuclidean, norm_eq_norm, Rat.cast_abs, div_eq_inv_mul]
  -- `|N(β)| ≥ N(I^∨) = (|d_K| N(I))⁻¹`
  have hβN : (|(discr K : ℝ)| * (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ))⁻¹ ≤
      |(Algebra.norm ℚ β : ℝ)| := by
    have := FractionalIdeal.absNorm_le_abs_norm_of_mem _ hβ hβ₀
    rw [hJ, Units.val_mk0, absNorm_dual] at this
    exact_mod_cast this
  have hD : 0 < |(discr K : ℝ)| * (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) :=
    mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
      (Rat.cast_pos.mpr (FractionalIdeal.absNorm_pos I.ne_zero))
  have : 0 < |P| := abs_pos.mpr hP
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
    (Nat.cast_nonneg _)).trans (finrank_mul_rpow_le_mixedInner_self K _)
  rw [hnorm, ← sq_abs (_ * P), abs_mul, abs_of_pos hD]
  calc (4 : ℝ) ^ nrComplexPlaces K / (|(discr K : ℝ)| *
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) * |P|) ^ 2
      = 4 ^ nrComplexPlaces K * ((|(discr K : ℝ)| *
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ))⁻¹) ^ 2 / |P| ^ 2 := by
        field_simp
    _ ≤ 4 ^ nrComplexPlaces K * |(Algebra.norm ℚ β : ℝ)| ^ 2 / |P| ^ 2 := by gcongr
    _ = (4 ^ nrComplexPlaces K * |(Algebra.norm ℚ β : ℝ)| / |P|) ^ 2 /
          4 ^ nrComplexPlaces K := by field_simp

end TauCeti.NumberField.mixedEmbedding
