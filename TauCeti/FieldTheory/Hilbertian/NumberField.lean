/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.FieldTheory.Hilbertian.Basic
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Analysis.Polynomial.CauchyBound
import TauCeti.Analysis.Polynomial.Puiseux.AtTop
import TauCeti.FieldTheory.Hilbertian.RootFree
import TauCeti.RingTheory.Localization.IntegerMultiple
import TauCeti.RingTheory.Polynomial.Monic.Normalization
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Number fields are Hilbertian

This file proves Hilbert's irreducibility theorem over number fields:
`TauCeti.isHilbertian_rat` shows that `ℚ` is Hilbertian, and `TauCeti.isHilbertian_of_numberField`
transfers this to every number field through `TauCeti.IsHilbertian.of_finite_extension`. The
quantitative form behind it, `Irreducible.exists_eventually_card_le_of_eval_specialize_eq_zero`,
bounds the number of integers `t` in a short window at which `p(t, Y)` has a rational root.

## Proof

We follow the argument of Hilbert and Dörge, as presented by Dèbes (*Arithmétique des
revêtements de la droite*, Theorem 5.2.9) and Serre (*Lectures on the Mordell-Weil theorem*,
§9.6). By `TauCeti.isHilbertian_iff_forall_exists_notMem_forall_eval_ne_zero` it suffices to find,
for finitely many irreducible separable `p ∈ ℚ(T)[Y]` of degree at least two, a parameter outside
any finite set at which no specialization `p(t, Y)` has a rational root.

* Clearing denominators turns `p` into a monic model `Q` with coefficients in `ℤ[T]`, with nonzero
  discriminant and no root in `ℚ[T]`; at all but finitely many integers `t`, a rational root of
  `p(t, Y)` yields a rational root of `Q(t, Y)`, which is then an integer.
* By `Polynomial.Monic.exists_map_evalRingHom_eq_prod_X_sub_C_atTop`, for large real `t` the roots
  of `Q(t, Y)` are Puiseux branches `t ^ D u_i(t ^ (-1 / N))`. Since `Q` has no root in `ℚ[T]`, no
  branch agrees for all large `t` with a polynomial with rational coefficients. So by
  `AnalyticAt.eventually_card_le_of_branch` each branch takes integer values at boundedly many
  integers in every window `[x, x + x ^ β]` with `x` large.
* Hence the integers at which some `p(t, Y)` has a rational root meet every such window in a
  bounded number of points, while the window contains arbitrarily many integers.
-/

public section

open Filter Polynomial

namespace TauCeti

open RationalSpecialization

namespace HilbertianRat

/-- **An integral model.** Every `p ∈ ℚ(T)[Y]` is, up to a nonzero factor `c`, the image of some
`q ∈ ℤ[T][Y]`. At every parameter where the coefficients of `p` are regular, a root of `p(t, Y)`
is a root of `q(t, Y)`. -/
private theorem exists_map_eq_C_mul (p : (RatFunc ℚ)[X]) :
    ∃ (q : ℤ[X][X]) (c : RatFunc ℚ), c ≠ 0 ∧
      (q.map (mapRingHom (algebraMap ℤ ℚ))).map (algebraMap ℚ[X] (RatFunc ℚ)) = C c * p ∧
      ∀ t : ℚ, (∀ n, (p.coeff n).denom.eval t ≠ 0) → ∀ y : ℚ, (specialize t p).eval y = 0 →
        (q.map (mapRingHom (algebraMap ℤ ℚ))).evalEval t y = 0 := by
  have hφ : Function.Injective (algebraMap ℚ[X] (RatFunc ℚ)) := IsFractionRing.injective _ _
  -- Clear the denominators of the coefficients in `ℚ[T]`, then in `ℤ`.
  obtain ⟨b, hb, hp₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) p
  set p₁ := IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) p
  rw [← algebraMap_smul (RatFunc ℚ) b p, smul_eq_C_mul] at hp₁
  obtain ⟨e, q, hq⟩ := IsLocalization.exists_bivariate_map_eq_smul (nonZeroDivisors ℤ) p₁
  have he0 : ((e : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero e)
  have hq' : q.map (mapRingHom (algebraMap ℤ ℚ)) = C (C ((e : ℤ) : ℚ)) * p₁ := by
    rw [hq, ← Int.cast_smul_eq_zsmul ℚ, ← algebraMap_smul ℚ[X], algebraMap_eq, smul_eq_C_mul]
  refine ⟨q, algebraMap ℚ[X] (RatFunc ℚ) (C ((e : ℤ) : ℚ)) * algebraMap ℚ[X] (RatFunc ℚ) b,
    mul_ne_zero ((map_ne_zero_iff _ hφ).mpr (C_ne_zero.mpr he0))
      ((map_ne_zero_iff _ hφ).mpr (nonZeroDivisors.ne_zero hb)), ?_, fun t ht y hy ↦ ?_⟩
  · rw [hq', Polynomial.map_mul, map_C, hp₁, ← mul_assoc, ← C_mul]
  · have hCreg (n : ℕ) :
        ((C (algebraMap ℚ[X] (RatFunc ℚ) b)).coeff n).denom.eval t ≠ 0 := by
      rw [coeff_C]
      split_ifs <;> simp [RatFunc.denom_algebraMap]
    rw [hq', evalEval_mul, ← map_evalRingHom_eval t y p₁, ← specialize_map_algebraMap t p₁, hp₁,
      specialize_mul hCreg ht, eval_mul, hy, mul_zero, mul_zero]

/-- **A monic integral model.** An irreducible `p ∈ ℚ(T)[Y]` of degree at least two has a monic
model `Q ∈ ℚ[T][Y]` with nonzero discriminant and no root in `ℚ[T]`, such that, at every integer
`t` where the coefficients of `p` are regular, if `p(t, Y)` has a rational root then `Q(t, Y)` has
an integer root. The model is the integral normalization of the model over `ℤ[T]` of
`exists_map_eq_C_mul`. -/
private theorem exists_monic_model {p : (RatFunc ℚ)[X]} (hirr : Irreducible p)
    (hdeg : 2 ≤ p.natDegree) :
    ∃ Q : ℚ[X][X], Q.Monic ∧ Q.discr ≠ 0 ∧ (∀ P : ℚ[X], Q.eval P ≠ 0) ∧
      ∀ t : ℤ, (∀ n, (p.coeff n).denom.eval (t : ℚ) ≠ 0) →
        ∀ y : ℚ, (specialize (t : ℚ) p).eval y = 0 → ∃ m : ℤ, Q.evalEval (t : ℚ) (m : ℚ) = 0 := by
  obtain ⟨q, c, hc, hq, hroot⟩ := exists_map_eq_C_mul p
  have hι : Function.Injective (mapRingHom (algebraMap ℤ ℚ)) :=
    map_injective _ (algebraMap ℤ ℚ).injective_int
  have hφ : Function.Injective (algebraMap ℚ[X] (RatFunc ℚ)) := IsFractionRing.injective _ _
  -- The multiple `c p` is still irreducible, of the same degree.
  have hirr' : Irreducible (C c * p) := (irreducible_isUnit_mul (isUnit_C.mpr hc.isUnit)).mpr hirr
  have hdegq : q.natDegree = p.natDegree := by
    rw [← natDegree_map_eq_of_injective hι, ← natDegree_map_eq_of_injective hφ, hq,
      natDegree_C_mul hc]
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hdegq
    omega
  have hlc : mapRingHom (algebraMap ℤ ℚ) q.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ hι).mpr (leadingCoeff_ne_zero.mpr hq0)
  have hQ : ((integralNormalization q).map (mapRingHom (algebraMap ℤ ℚ))).map
      (algebraMap ℚ[X] (RatFunc ℚ)) = integralNormalization (C c * p) := by
    rw [← integralNormalization_map _ _ hlc, ← hq, ← integralNormalization_map (algebraMap _ _)]
    rwa [leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc, map_ne_zero_iff _ hφ]
  have hmonic := monic_integralNormalization hq0
  refine ⟨_, hmonic.map (mapRingHom (algebraMap ℤ ℚ)), ?_, fun P hP ↦ ?_, fun t ht y hy ↦ ?_⟩
  · -- Separability over `ℚ(T)` survives the integral normalization.
    rw [(hmonic.map _).discr_ne_zero_iff_separable_map (RatFunc ℚ), hQ]
    have h : (integralNormalization (C c * p) * C (C c * p).leadingCoeff).Separable := by
      rw [integralNormalization_mul_C_leadingCoeff]
      exact hirr'.separable.scaleRoots (leadingCoeff_ne_zero.mpr hirr'.ne_zero).isUnit
    exact h.of_mul_left
  · -- A root `P` of `Q` in `ℚ[T]` would give a root of the normalization of `c p` in `ℚ(T)`.
    have h := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hP
    rw [map_zero, ← eval₂_hom, ← eval_map, hQ] at h
    exact hirr'.eval_integralNormalization_ne_zero (by rw [natDegree_C_mul hc]; omega) _ h
  · -- The root transfers to a rational root of the monic polynomial `Q(t, Y)` over `ℤ`.
    have hcomp : (evalRingHom (t : ℚ)).comp (mapRingHom (algebraMap ℤ ℚ)) =
        (algebraMap ℤ ℚ).comp (evalRingHom t) := by ext <;> simp
    have h := hroot t ht y hy
    rw [← map_evalRingHom_eval, eval_map, eval₂_map, hcomp] at h
    have h2 := integralNormalization_eval₂_leadingCoeff_mul (p := q) (by omega)
      ((algebraMap ℤ ℚ).comp (evalRingHom t)) y
    rw [h, mul_zero, ← eval₂_map, ← aeval_def] at h2
    obtain ⟨m, hm⟩ := isInteger_of_is_root_of_monic (hmonic.map _) h2
    refine ⟨m, ?_⟩
    rw [← map_evalRingHom_eval, eval_map, eval₂_map, hcomp, ← eval₂_map, ← aeval_def,
      ← eq_intCast (algebraMap ℤ ℚ) m, hm, h2]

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

/-- If `Q(t, Y)`, read over `ℂ`, is the product of the linear factors `Y - r i`, then the rational
roots of `Q(t, Y)` are the rational numbers among the `r i`. -/
private theorem evalEval_eq_zero_iff_exists_eq {Q : ℚ[X][X]} {n : ℕ} {r : Fin n → ℂ} {z : ℂ}
    (hfac : (Q.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom z) = ∏ i, (X - C (r i)))
    {t : ℚ} (hz : z = t) (y : ℚ) : Q.evalEval t y = 0 ↔ ∃ i, r i = y := by
  have h := congrArg (eval (algebraMap ℚ ℂ y)) hfac
  rw [map_evalRingHom_eval, hz, ← eq_ratCast (algebraMap ℚ ℂ) t, map_mapRingHom_evalEval,
    eval_prod] at h
  rw [← map_eq_zero (algebraMap ℚ ℂ), h, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, eq_ratCast, sub_eq_zero]
  exact exists_congr fun i ↦ eq_comm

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
  have hPk : P.eval₂ (algebraMap ℚ ℝ) k = ((P.eval (k : ℚ) : ℚ) : ℝ) := by
    rw [← map_natCast (algebraMap ℚ ℝ) k, eval₂_hom, eq_ratCast]
  have h := (evalEval_eq_zero_iff_exists_eq (hfac k ((le_max_left _ _).trans_lt hkT)) (t := k)
    (by simp) (P.eval (k : ℚ))).mpr
      ⟨i, by rw [hc k ((le_max_right _ _).trans_lt hkT), hPk, Complex.ofReal_ratCast]⟩
  rwa [← map_evalRingHom_eval, eval_map, ← coe_evalRingHom, eval₂_hom] at h

/-- The integers `t` at which `p(t, Y)` has a rational root are sparse in short windows. For `t`
large, outside the finite set where a coefficient of `p` has a pole, some Puiseux branch at infinity
of the monic model of `p` takes an integer value at `t`. -/
private theorem sparseInWindows_setOf_exists_eval_specialize_eq_zero {p : (RatFunc ℚ)[X]}
    (hirr : Irreducible p) (hdeg : 2 ≤ p.natDegree) :
    SparseInWindows {t : ℤ | ∃ y : ℚ, (specialize (t : ℚ) p).eval y = 0} := by
  obtain ⟨Q, hQm, hdisc, hQroot, hint⟩ := exists_monic_model hirr hdeg
  have hQc := hQm.map (mapRingHom (algebraMap ℚ ℂ))
  have hdiscc : (Q.map (mapRingHom (algebraMap ℚ ℂ))).discr ≠ 0 := by
    rw [hQm.discr_map]
    exact (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hdisc
  obtain ⟨N, D, T, u, -, hu, hfac⟩ := hQc.exists_map_evalRingHom_eq_prod_X_sub_C_atTop
    fun t ht ↦ hQc.separable_map_evalRingHom_of_cauchyBound_le_norm hdiscc ht.le
  have hE : {t : ℤ | ∃ n, (p.coeff n).denom.eval (t : ℚ) = 0}.Finite :=
    ((finite_setOf_exists_eval_denom_coeff_eq_zero_or_natDegree_ne p).preimage
      Int.cast_injective.injOn).subset fun t ht ↦ Or.inl ht
  -- The integers at which a given branch takes an integer value are sparse.
  have hbranch (i : Fin _) : SparseInWindows {t : ℤ | ∃ k : ℤ,
      ((t : ℝ) : ℂ) ^ D * u i (((t : ℝ) ^ (-(N : ℝ)⁻¹) : ℝ)) = k} :=
    ⟨(2 * ((D + 1 : ℕ) : ℝ) ^ 2)⁻¹, by positivity, D + 1,
      (hu i).eventually_card_le_of_branch N D (exists_branch_ne_eval₂ hQroot hfac i)⟩
  refine ((sparseInWindows_setOf_le T).union ((sparseInWindows_of_finite hE).union
    (sparseInWindows_biUnion Finset.univ fun i _ ↦ hbranch i))).mono ?_
  rintro t ⟨y, hy⟩
  by_cases htT : (t : ℝ) ≤ T
  · exact Or.inl htT
  by_cases hreg : ∃ n, (p.coeff n).denom.eval (t : ℚ) = 0
  · exact Or.inr (Or.inl hreg)
  refine Or.inr (Or.inr ?_)
  obtain ⟨m, hm⟩ := hint t (fun n h ↦ hreg ⟨n, h⟩) y hy
  obtain ⟨i, hi⟩ := (evalEval_eq_zero_iff_exists_eq (hfac t (not_le.mp htT)) (by simp) m).mp hm
  exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, m, by simpa using hi⟩

end HilbertianRat

open HilbertianRat

/-- **Hilbert–Dörge bound for specializations with a rational root.** Let `p ∈ ℚ(T)[Y]` be
irreducible of degree at least two. There are `β > 0` and `M` such that, for every large `x`, at
most `M` of the integers `t` in the window `[x, x + x ^ β]` are such that `p(t, Y)` has a rational
root. -/
theorem _root_.Irreducible.exists_eventually_card_le_of_eval_specialize_eq_zero
    {p : (RatFunc ℚ)[X]} (hirr : Irreducible p) (hdeg : 2 ≤ p.natDegree) :
    ∃ β : ℝ, 0 < β ∧ ∃ M : ℕ, ∀ᶠ x : ℝ in atTop, ∀ s : Finset ℤ,
      (∀ t ∈ s, x ≤ t ∧ (t : ℝ) ≤ x + x ^ β ∧ ∃ y : ℚ, (specialize (t : ℚ) p).eval y = 0) →
        s.card ≤ M := by
  simpa only [SparseInWindows, Set.mem_ofPred_eq] using
    sparseInWindows_setOf_exists_eval_specialize_eq_zero hirr hdeg

/-- **Hilbert's irreducibility theorem over `ℚ`.** The rational numbers form a Hilbertian field.
The proof follows Hilbert and Dörge as presented by Dèbes, Theorem 5.2.9 (see also Serre,
*Lectures on the Mordell-Weil theorem*, §9.6): integers at which an irreducible polynomial
of degree at least two acquires a rational root are sparse in short windows `[x, x + x ^ β]`,
by Puiseux expansions at infinity and an iterated derivative estimate. -/
theorem isHilbertian_rat : IsHilbertian ℚ := by
  classical
  refine isHilbertian_iff_forall_exists_notMem_forall_eval_ne_zero.mpr fun s hs A hA ↦ ?_
  obtain ⟨t, ht⟩ := ((sparseInWindows_biUnion s fun p hp ↦
    sparseInWindows_setOf_exists_eval_specialize_eq_zero (hs p hp).1 (hs p hp).2.2).union
      (sparseInWindows_of_finite (hA.preimage Int.cast_injective.injOn))).exists_notMem
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_preimage, not_or,
    not_exists] at ht
  exact ⟨t, ht.2, fun p hp y hy ↦ ht.1 p hp y hy⟩

/-- **Hilbert's irreducibility theorem for number fields.** Every number field is Hilbertian,
being a finite extension of `ℚ` (Serre, *Topics in Galois Theory*, §3.2.1). -/
theorem isHilbertian_of_numberField (K : Type*) [Field K] [NumberField K] : IsHilbertian K :=
  isHilbertian_rat.of_finite_extension K

end TauCeti
