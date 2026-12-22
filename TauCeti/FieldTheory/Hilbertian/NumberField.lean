/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.FieldTheory.Hilbertian.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Analysis.Polynomial.Puiseux.AtTop
import TauCeti.FieldTheory.Hilbertian.RootFree
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Number fields are Hilbertian

This file proves Hilbert's irreducibility theorem over number fields:
`TauCeti.isHilbertian_rat` shows that `ℚ` is Hilbertian, and `TauCeti.isHilbertian_of_numberField`
transfers this to every number field through `TauCeti.IsHilbertian.of_finite_extension`.

## Proof

We follow the argument of Hilbert and Dörge, as presented by Dèbes (*Arithmétique des
revêtements de la droite*, Theorem 5.2.9) and Serre (*Lectures on the Mordell-Weil theorem*,
§9.6). By `TauCeti.isHilbertian_iff_forall_exists_notMem_forall_eval_ne_zero` it suffices to find,
for finitely many irreducible separable `p ∈ ℚ(T)[Y]` of degree at least two, a parameter outside
any finite set at which no specialization `p(t, Y)` has a rational root.

* Clearing denominators turns `p` into a monic model `Q ∈ ℚ[T][Y]` whose coefficients are
  integer valued at integers, with nonzero discriminant and no root in `ℚ[T]`; at all but finitely
  many integers `t`, a rational root of `p(t, Y)` yields a root of `Q(t, Y)`, which is then an
  integer.
* By `TauCeti.exists_map_evalRingHom_eq_prod_X_sub_C_atTop`, for large real `t` the roots of
  `Q(t, Y)` are Puiseux branches `t ^ D u_i(t ^ (-1 / N))`. No branch agrees with a polynomial in
  `t`, since `Q` has no root in `ℚ[T]`, so by `TauCeti.eventually_card_le_of_branch` each branch
  takes integer values at boundedly many integers in every window `[x, x + x ^ β]` with `x`
  large.
* Hence the integers at which some `p(t, Y)` has a rational root meet every such window in a
  bounded number of points, while the window contains arbitrarily many integers.
-/

public section

open Filter Polynomial

namespace TauCeti

open RationalSpecialization

namespace HilbertianRat

/-- A polynomial over `ℚ` becomes integer valued on `ℤ` after multiplication by a nonzero
integer. -/
private theorem exists_ne_zero_forall_mul_eval_eq_intCast (f : ℚ[X]) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ t : ℤ, ∃ m : ℤ, (d : ℚ) * f.eval (t : ℚ) = m := by
  obtain ⟨b, hb, hg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f
  refine ⟨b, nonZeroDivisors.ne_zero hb, fun t ↦
    ⟨(IsLocalization.integerNormalization (nonZeroDivisors ℤ) f).eval t, ?_⟩⟩
  have h := congrArg (eval (t : ℚ)) hg
  rw [eval_intCast_map, eval_smul, zsmul_eq_mul] at h
  simpa using h.symm

/-- A polynomial over `ℚ[T]` becomes integer valued in its coefficients, at integer parameters,
after multiplication by a nonzero integer. -/
private theorem exists_ne_zero_forall_mul_eval_coeff_eq_intCast (P : ℚ[X][X]) :
    ∃ e : ℤ, e ≠ 0 ∧ ∀ (k : ℕ) (t : ℤ), ∃ m : ℤ, (e : ℚ) * (P.coeff k).eval (t : ℚ) = m := by
  classical
  choose d hd0 hd using fun k ↦ exists_ne_zero_forall_mul_eval_eq_intCast (P.coeff k)
  refine ⟨∏ k ∈ Finset.range (P.natDegree + 1), d k,
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hd0 k, fun k t ↦ ?_⟩
  by_cases hk : k ∈ Finset.range (P.natDegree + 1)
  · obtain ⟨m, hm⟩ := hd k t
    refine ⟨(∏ j ∈ (Finset.range (P.natDegree + 1)).erase k, d j) * m, ?_⟩
    rw [← Finset.prod_erase_mul _ _ hk, Int.cast_mul, Int.cast_mul, mul_assoc, hm]
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hk)]
    exact ⟨0, by simp⟩

/-- **An integral model.** Every `p ∈ ℚ(T)[Y]` is a nonzero multiple `c p` of the image of some
`p₂ ∈ ℚ[T][Y]` whose coefficients take integer values at integer parameters. At every parameter
where the coefficients of `p` are regular, a root of `p(t, Y)` is a root of `p₂(t, Y)`. -/
private theorem exists_map_eq_C_mul (p : (RatFunc ℚ)[X]) :
    ∃ (p₂ : ℚ[X][X]) (c : RatFunc ℚ), c ≠ 0 ∧ p₂.map (algebraMap ℚ[X] (RatFunc ℚ)) = C c * p ∧
      (∀ (k : ℕ) (t : ℤ), ∃ m : ℤ, (p₂.coeff k).eval (t : ℚ) = m) ∧
      ∀ t : ℚ, (∀ n, (p.coeff n).denom.eval t ≠ 0) → ∀ y : ℚ, (specialize t p).eval y = 0 →
        (p₂.map (evalRingHom t)).eval y = 0 := by
  have hφ : Function.Injective (algebraMap ℚ[X] (RatFunc ℚ)) := IsFractionRing.injective _ _
  -- Clear the denominators of the coefficients in `ℚ[T]`, then in `ℤ`.
  obtain ⟨b, hb, hp₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) p
  set p₁ := IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) p
  rw [← algebraMap_smul (RatFunc ℚ) b p, smul_eq_C_mul] at hp₁
  obtain ⟨e, he0, he⟩ := exists_ne_zero_forall_mul_eval_coeff_eq_intCast p₁
  refine ⟨C (C (e : ℚ)) * p₁,
    algebraMap ℚ[X] (RatFunc ℚ) (C (e : ℚ)) * algebraMap ℚ[X] (RatFunc ℚ) b,
    mul_ne_zero ((map_ne_zero_iff _ hφ).mpr (C_ne_zero.mpr (by exact_mod_cast he0)))
      ((map_ne_zero_iff _ hφ).mpr (nonZeroDivisors.ne_zero hb)), ?_, fun k t ↦ ?_,
    fun t ht y hy ↦ ?_⟩
  · rw [Polynomial.map_mul, map_C, hp₁, ← mul_assoc, ← C_mul]
  · rw [coeff_C_mul, eval_mul, eval_C]
    exact he k t
  · have hCreg (n : ℕ) :
        ((C (algebraMap ℚ[X] (RatFunc ℚ) b)).coeff n).denom.eval t ≠ 0 := by
      rw [coeff_C]
      split_ifs <;> simp [RatFunc.denom_algebraMap]
    rw [Polynomial.map_mul, ← specialize_map_algebraMap t p₁, hp₁, specialize_mul hCreg ht, map_C,
      eval_mul, eval_mul, hy, mul_zero, mul_zero]

/-- Over a field, the integral normalization of a nonzero multiple of an irreducible polynomial
of degree at least two has no root. -/
private theorem eval_integralNormalization_C_mul_ne_zero {K : Type*} [Field K] {p : K[X]}
    (hirr : Irreducible p) (hdeg : 2 ≤ p.natDegree) {c : K} (hc : c ≠ 0) (z : K) :
    (integralNormalization (C c * p)).eval z ≠ 0 := by
  intro h
  have hr0 : (C c * p).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (mul_ne_zero (C_ne_zero.mpr hc) hirr.ne_zero)
  have h2 := integralNormalization_eval₂_leadingCoeff_mul (p := C c * p)
    (by rw [natDegree_C_mul hc]; omega) (RingHom.id _) (z / (C c * p).leadingCoeff)
  rw [RingHom.id_apply, mul_div_cancel₀ _ hr0, eval₂_id, eval₂_id, h, eq_comm,
    mul_eq_zero, or_iff_right (pow_ne_zero _ hr0), eval_mul, eval_C,
    mul_eq_zero, or_iff_right hc] at h2
  have h1 := degree_eq_one_of_irreducible_of_root hirr h2
  rw [degree_eq_natDegree hirr.ne_zero] at h1
  norm_cast at h1
  omega

/-- **A monic integral model.** An irreducible separable `p ∈ ℚ(T)[Y]` of degree at least two
has a monic model `Q ∈ ℚ[T][Y]` with nonzero discriminant and no root in `ℚ[T]`, whose
coefficients take integer values at integer parameters, and such that, at every parameter where
the coefficients of `p` are regular, a rational root of `p(t, Y)` gives a rational root of
`Q(t, Y)`. The model is the integral normalization of the model of `exists_map_eq_C_mul`. -/
private theorem exists_monic_model {p : (RatFunc ℚ)[X]} (hirr : Irreducible p)
    (hsep : p.Separable) (hdeg : 2 ≤ p.natDegree) :
    ∃ Q : ℚ[X][X], Q.Monic ∧ Q.discr ≠ 0 ∧ (∀ P : ℚ[X], Q.eval P ≠ 0) ∧
      (∀ (k : ℕ) (t : ℤ), ∃ m : ℤ, (Q.coeff k).eval (t : ℚ) = m) ∧
      ∀ t : ℚ, (∀ n, (p.coeff n).denom.eval t ≠ 0) → ∀ y : ℚ, (specialize t p).eval y = 0 →
        ∃ z : ℚ, (Q.map (evalRingHom t)).eval z = 0 := by
  have hφ : Function.Injective (algebraMap ℚ[X] (RatFunc ℚ)) := IsFractionRing.injective _ _
  obtain ⟨p₂, c, hc, hp₂, hint₂, hroot₂⟩ := exists_map_eq_C_mul p
  have hr0 : (C c * p).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (mul_ne_zero (C_ne_zero.mpr hc) hirr.ne_zero)
  have hdeg₂ : p₂.natDegree = p.natDegree := by
    rw [← natDegree_map_eq_of_injective hφ, hp₂, natDegree_C_mul hc]
  have hp₂0 : p₂ ≠ 0 := fun h ↦ by
    rw [h, natDegree_zero] at hdeg₂
    omega
  have hQ : (integralNormalization p₂).map (algebraMap ℚ[X] (RatFunc ℚ)) =
      integralNormalization (C c * p) := by
    rw [← hp₂, integralNormalization_map _ _
      ((map_ne_zero_iff _ hφ).mpr (leadingCoeff_ne_zero.mpr hp₂0))]
  have hQmonic := monic_integralNormalization hp₂0
  refine ⟨integralNormalization p₂, hQmonic, ?_, fun P hP ↦ ?_, fun k t ↦ ?_,
    fun t ht y hy ↦ ⟨p₂.leadingCoeff.eval t * y, ?_⟩⟩
  · -- Separability over `ℚ(T)` survives the integral normalization.
    rw [hQmonic.discr_ne_zero_iff_separable_map (RatFunc ℚ), hQ]
    have h : (integralNormalization (C c * p) * C (C c * p).leadingCoeff).Separable := by
      rw [integralNormalization_mul_C_leadingCoeff]
      exact (Separable.unit_mul (isUnit_C.mpr hc.isUnit) hsep).scaleRoots hr0.isUnit
    exact h.of_mul_left
  · -- A root `P` of `Q` in `ℚ[T]` would give a root of `p` in `ℚ(T)`.
    have h := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hP
    rw [map_zero, ← eval₂_hom, ← eval_map, hQ] at h
    exact eval_integralNormalization_C_mul_ne_zero hirr hdeg hc _ h
  · -- The coefficients stay integer valued.
    rw [integralNormalization_coeff]
    split_ifs
    · exact ⟨1, by simp⟩
    · obtain ⟨m₁, hm₁⟩ := hint₂ k t
      obtain ⟨m₂, hm₂⟩ := hint₂ p₂.natDegree t
      exact ⟨m₁ * m₂ ^ (p₂.natDegree - 1 - k), by
        rw [eval_mul, eval_pow, hm₁, leadingCoeff, hm₂]
        push_cast
        rfl⟩
  · -- Transfer the root through the integral normalization.
    have h2 := integralNormalization_eval₂_leadingCoeff_mul (by omega) (evalRingHom t) y
      (p := p₂)
    rw [coe_evalRingHom] at h2
    rw [eval_map, h2, ← eval_map, hroot₂ t ht y hy, mul_zero]

/-! ### Sets of integers that are sparse in short windows -/

/-- A set `B` of integers is *sparse in short windows* if for some `β > 0` and `M`, every window
`[x, x + x ^ β]` with `x` large enough contains at most `M` elements of `B`. -/
private def SparseInWindows (B : Set ℤ) : Prop :=
  ∃ β : ℝ, 0 < β ∧ ∃ M : ℕ, ∀ᶠ x : ℝ in atTop, ∀ s : Finset ℤ,
    (∀ t ∈ s, x ≤ t ∧ (t : ℝ) ≤ x + x ^ β ∧ t ∈ B) → s.card ≤ M

private theorem SparseInWindows.mono {B B' : Set ℤ} (h : SparseInWindows B') (hB : B ⊆ B') :
    SparseInWindows B := by
  obtain ⟨β, hβ, M, h⟩ := h
  exact ⟨β, hβ, M, h.mono fun x hx s hs ↦ hx s fun t ht ↦
    ⟨(hs t ht).1, (hs t ht).2.1, hB (hs t ht).2.2⟩⟩

private theorem SparseInWindows.union {B₁ B₂ : Set ℤ} (h₁ : SparseInWindows B₁)
    (h₂ : SparseInWindows B₂) : SparseInWindows (B₁ ∪ B₂) := by
  classical
  obtain ⟨β₁, hβ₁, M₁, h₁⟩ := h₁
  obtain ⟨β₂, hβ₂, M₂, h₂⟩ := h₂
  refine ⟨min β₁ β₂, lt_min hβ₁ hβ₂, M₁ + M₂, ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop 1] with x hx₁ hx₂ hx s hs
  have hw {β : ℝ} (hβ : min β₁ β₂ ≤ β) {t : ℤ} (ht : t ∈ s) : (t : ℝ) ≤ x + x ^ β := by
    have := Real.rpow_le_rpow_of_exponent_le hx hβ
    linarith [(hs t ht).2.1]
  calc s.card ≤ (s.filter (· ∈ B₁)).card + (s.filter (· ∈ B₂)).card := by
        refine (Finset.card_le_card fun t ht ↦ ?_).trans (Finset.card_union_le _ _)
        rcases (hs t ht).2.2 with h | h <;> simp [ht, h]
    _ ≤ M₁ + M₂ := by
        refine add_le_add (hx₁ _ fun t ht ↦ ?_) (hx₂ _ fun t ht ↦ ?_) <;>
          obtain ⟨hts, htB⟩ := Finset.mem_filter.mp ht
        · exact ⟨(hs t hts).1, hw (min_le_left _ _) hts, htB⟩
        · exact ⟨(hs t hts).1, hw (min_le_right _ _) hts, htB⟩

private theorem sparseInWindows_of_finite {B : Set ℤ} (hB : B.Finite) : SparseInWindows B :=
  ⟨1, one_pos, hB.toFinset.card, Eventually.of_forall fun _ _ hs ↦
    Finset.card_le_card fun t ht ↦ hB.mem_toFinset.mpr (hs t ht).2.2⟩

private theorem sparseInWindows_biUnion {ι : Type*} (s : Finset ι) {B : ι → Set ℤ}
    (h : ∀ i ∈ s, SparseInWindows (B i)) : SparseInWindows (⋃ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sparseInWindows_of_finite Set.finite_empty
  | insert i _ _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self _ _)).union
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem sparseInWindows_setOf_le (T : ℝ) : SparseInWindows {t : ℤ | (t : ℝ) ≤ T} := by
  refine ⟨1, one_pos, 0, ?_⟩
  filter_upwards [eventually_gt_atTop T] with x hx s hs
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro t ht
  have := hs t ht
  linarith [this.1, this.2.2]

/-- The complement of a set that is sparse in short windows is nonempty. -/
private theorem SparseInWindows.exists_notMem {B : Set ℤ} (h : SparseInWindows B) :
    ∃ t, t ∉ B := by
  obtain ⟨β, hβ, M, h⟩ := h
  obtain ⟨x, hx, hxM⟩ :=
    (h.and ((tendsto_rpow_atTop hβ).eventually_ge_atTop ((M : ℝ) + 1))).exists
  by_contra! hB
  have hcard := hx (Finset.Icc ⌈x⌉ (⌈x⌉ + M)) fun t ht ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
    refine ⟨(Int.le_ceil x).trans (by exact_mod_cast h1), ?_, hB t⟩
    have h2' : (t : ℝ) ≤ ⌈x⌉ + M := by exact_mod_cast h2
    linarith [Int.ceil_lt_add_one x]
  rw [Int.card_Icc] at hcard
  omega

/-! ### Integer specializations with a rational root -/

/-- Over `ℚ`, the specialization of a polynomial over `ℚ[T]` along `ℚ → ℂ` commutes with
evaluation at rational parameters. -/
private theorem map_map_evalRingHom_ratCast (Q : ℚ[X][X]) (q : ℚ) :
    (Q.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom (q : ℂ)) =
      (Q.map (evalRingHom q)).map (algebraMap ℚ ℂ) := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext <;> simp

/-- A monic polynomial over `ℚ[T]` whose discriminant is nonzero is separable at all complex
parameters of large absolute value. -/
private theorem exists_forall_separable_map_evalRingHom {Q : ℚ[X][X]} (hQ : Q.Monic)
    (hdisc : Q.discr ≠ 0) : ∃ R : ℝ, ∀ t : ℂ, R < ‖t‖ →
      ((Q.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom t)).Separable := by
  set Δ : ℂ[X] := Q.discr.map (algebraMap ℚ ℂ)
  have hΔ : Δ ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hdisc
  refine ⟨∑ z ∈ Δ.roots.toFinset, ‖z‖, fun t ht ↦ ?_⟩
  rw [Polynomial.map_map, separable_map_iff_map_discr_ne_zero _ _ (by simp [hQ.leadingCoeff])]
  intro h0
  have hmem : t ∈ Δ.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hΔ, IsRoot.def]
    simpa [Δ] using h0
  exact (ht.trans_le (Finset.single_le_sum (fun z _ ↦ norm_nonneg z) hmem)).false

/-- A rational root of a monic polynomial over `ℚ[T]` with integer-valued coefficients,
specialized at an integer, is an integer. -/
private theorem exists_intCast_eq_of_eval_map_evalRingHom_eq_zero {Q : ℚ[X][X]} (hQ : Q.Monic)
    (hint : ∀ (k : ℕ) (t : ℤ), ∃ m : ℤ, (Q.coeff k).eval (t : ℚ) = m) {t : ℤ} {z : ℚ}
    (hz : (Q.map (evalRingHom (t : ℚ))).eval z = 0) : ∃ m : ℤ, (m : ℚ) = z := by
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic (f := algebraMap ℤ ℚ)
    ((lifts_iff_coeff_lifts _).mpr fun k ↦ by
      obtain ⟨m, hm⟩ := hint k t
      exact ⟨m, by rw [coeff_map, coe_evalRingHom, hm]; simp⟩) (hQ.map _)
  obtain ⟨m, hm⟩ := isInteger_of_is_root_of_monic hqm (r := z)
    (by rw [aeval_def, ← eval_map, hq, hz])
  exact ⟨m, by simpa using hm⟩

/-- If `Q` has no root in `ℚ[T]`, then none of its Puiseux branches at infinity agrees with a
polynomial in `ℚ[T]` on a half-line: otherwise that polynomial would be a root of `Q` at
infinitely many integers. -/
private theorem exists_branch_ne_eval₂ {Q : ℚ[X][X]} (hQ : ∀ P : ℚ[X], Q.eval P ≠ 0) {N D n : ℕ}
    {T : ℝ} {u : Fin n → ℂ → ℂ} (hfac : ∀ t : ℝ, T < t →
      (Q.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom (t : ℂ)) =
        ∏ i, (X - C ((t : ℂ) ^ D * u i ((t ^ (-(N : ℝ)⁻¹) : ℝ)))))
    (i : Fin n) (P : ℚ[X]) (T' : ℝ) : ∃ t > T',
      (t : ℂ) ^ D * u i ((t ^ (-(N : ℝ)⁻¹) : ℝ)) ≠ ((P.eval₂ (algebraMap ℚ ℝ) t : ℝ) : ℂ) := by
  by_contra! hc
  apply hQ P
  refine eq_zero_of_infinite_isRoot _ (((Set.Ioi_infinite ⌈max T T'⌉₊).image
    Nat.cast_injective.injOn).mono ?_)
  rintro _ ⟨k, hk, rfl⟩
  have hkT : max T T' < k := (Nat.le_ceil _).trans_lt (by exact_mod_cast hk)
  have h := congrArg (eval (((P.eval (k : ℚ) : ℚ) : ℂ)))
    (hfac k ((le_max_left _ _).trans_lt hkT))
  rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by
    rw [eval_sub, eval_X, eval_C, hc k ((le_max_right _ _).trans_lt hkT), sub_eq_zero,
      show (k : ℝ) = algebraMap ℚ ℝ (k : ℚ) by simp, eval₂_hom]
    simp)] at h
  rw [show ((k : ℝ) : ℂ) = ((k : ℚ) : ℂ) by simp, map_map_evalRingHom_ratCast, eval_map,
    show (((P.eval (k : ℚ) : ℚ) : ℂ)) = algebraMap ℚ ℂ (P.eval (k : ℚ)) from rfl, eval₂_hom,
    map_eq_zero, eval_map] at h
  change eval (k : ℚ) (eval₂ (RingHom.id _) P Q) = 0
  rwa [← coe_evalRingHom, hom_eval₂, RingHom.comp_id]

/-- **Integers where `p(t, Y)` has a rational root are sparse in short windows.** Up to finitely
many exceptions and a bounded set, such an integer `t` makes some Puiseux branch at infinity of
the monic model of `p` take an integer value at `t`. -/
private theorem sparseInWindows_setOf_exists_eval_specialize_eq_zero {p : (RatFunc ℚ)[X]}
    (hirr : Irreducible p) (hsep : p.Separable) (hdeg : 2 ≤ p.natDegree) :
    SparseInWindows {t : ℤ | ∃ y : ℚ, (specialize (t : ℚ) p).eval y = 0} := by
  obtain ⟨Q, hQm, hdisc, hQroot, hint, htrans⟩ := exists_monic_model hirr hsep hdeg
  obtain ⟨R, hsepc⟩ := exists_forall_separable_map_evalRingHom hQm hdisc
  obtain ⟨N, D, T, u, -, hu, hfac⟩ := exists_map_evalRingHom_eq_prod_X_sub_C_atTop
    (hQm.map (mapRingHom (algebraMap ℚ ℂ))) hsepc
  have hE : {t : ℤ | ∃ n, (p.coeff n).denom.eval (t : ℚ) = 0}.Finite :=
    ((finite_setOf_exists_eval_denom_coeff_eq_zero_or_natDegree_ne p).preimage
      Int.cast_injective.injOn).subset fun t ht ↦ Or.inl ht
  -- The integers at which a given branch takes an integer value are sparse.
  have hbranch (i : Fin _) : SparseInWindows {t : ℤ | ∃ k : ℤ,
      ((t : ℝ) : ℂ) ^ D * u i (((t : ℝ) ^ (-(N : ℝ)⁻¹) : ℝ)) = k} :=
    ⟨(2 * ((D + 1 : ℕ) : ℝ) ^ 2)⁻¹, by positivity, D + 1,
      eventually_card_le_of_branch (hu i) N D (exists_branch_ne_eval₂ hQroot hfac i)⟩
  refine ((sparseInWindows_setOf_le T).union ((sparseInWindows_of_finite hE).union
    (sparseInWindows_biUnion Finset.univ fun i _ ↦ hbranch i))).mono ?_
  rintro t ⟨y, hy⟩
  by_cases htT : (t : ℝ) ≤ T
  · exact Or.inl htT
  by_cases hreg : ∃ n, (p.coeff n).denom.eval (t : ℚ) = 0
  · exact Or.inr (Or.inl hreg)
  refine Or.inr (Or.inr ?_)
  -- The rational root `z` of the monic integral polynomial `Q(t, Y)` is an integer `m`.
  obtain ⟨z, hz⟩ := htrans t (fun n h ↦ hreg ⟨n, h⟩) y hy
  obtain ⟨m, hm⟩ := exists_intCast_eq_of_eval_map_evalRingHom_eq_zero hQm hint hz
  have h := congrArg (eval (m : ℂ)) (hfac t (not_le.mp htT))
  rw [show ((t : ℝ) : ℂ) = ((t : ℚ) : ℂ) by simp, map_map_evalRingHom_ratCast, eval_map,
    show (m : ℂ) = algebraMap ℚ ℂ z by rw [← hm]; simp, eval₂_hom, hz, map_zero,
    eval_prod, eq_comm, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, -, hi⟩ := h
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
  exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, m, hi.symm.trans (by rw [← hm]; simp)⟩

end HilbertianRat

open HilbertianRat

/-- **Hilbert's irreducibility theorem over `ℚ`.** The rational numbers form a Hilbertian field.
The proof follows Hilbert and Dörge as presented by Dèbes, Theorem 5.2.9 (see also Serre,
*Lectures on the Mordell-Weil theorem*, §9.6): integers at which an irreducible polynomial
of degree at least two acquires a rational root are sparse in short windows `[x, x + x ^ β]`,
by Puiseux expansions at infinity and an iterated derivative estimate. -/
theorem isHilbertian_rat : IsHilbertian ℚ := by
  classical
  refine isHilbertian_iff_forall_exists_notMem_forall_eval_ne_zero.mpr fun s hs A hA ↦ ?_
  obtain ⟨t, ht⟩ := ((sparseInWindows_biUnion s fun p hp ↦
    sparseInWindows_setOf_exists_eval_specialize_eq_zero (hs p hp).1 (hs p hp).2.1
      (hs p hp).2.2).union (sparseInWindows_of_finite
        (hA.preimage Int.cast_injective.injOn))).exists_notMem
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_preimage, not_or,
    not_exists] at ht
  exact ⟨t, ht.2, fun p hp y hy ↦ ht.1 p hp y hy⟩

/-- **Hilbert's irreducibility theorem for number fields.** Every number field is Hilbertian,
being a finite extension of `ℚ` (Serre, *Topics in Galois Theory*, §3.2.1). -/
theorem isHilbertian_of_numberField (K : Type*) [Field K] [NumberField K] : IsHilbertian K :=
  isHilbertian_rat.of_finite_extension K

end TauCeti
