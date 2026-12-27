/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.FieldTheory.Hilbertian.Basic
public import TauCeti.NumberTheory.SparseInWindows
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Analysis.Calculus.IteratedDeriv.PuiseuxBranch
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
bounds the number of integers `t` in a short window at which `p(t, Y)` has a rational root, so the
integers outside a Hilbert set of `ℚ` are sparse in short windows
(`TauCeti.sparseInWindows_setOf_intCast_notMem_hilbertSet`). Consequently Hilbert sets of a number
field contain infinitely many natural numbers (`TauCeti.infinite_setOf_natCast_mem_hilbertSet`).

## Proof

We follow the argument of Hilbert and Dörge, as presented by Dèbes (*Arithmétique des
revêtements de la droite*, Theorem 5.2.9) and Serre (*Lectures on the Mordell-Weil theorem*,
§9.6). By `TauCeti.RationalSpecialization.exists_setOf_forall_eval_ne_zero_diff_subset_hilbertSet`,
up to finitely many parameters the Hilbert set of an irreducible polynomial contains the parameters
at which finitely many irreducible separable `p ∈ ℚ(T)[Y]` of degree at least two have no
specialization `p(t, Y)` with a rational root.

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
        ((C (algebraMap ℚ[X] (RatFunc ℚ) b)).coeff n).denom.eval t ≠ 0 :=
      eval_denomProduct_ne_zero_iff.mp (by simp) n
    have hspec : p₁.map (evalRingHom t) =
        specialize t (C (algebraMap ℚ[X] (RatFunc ℚ) b)) * specialize t p := by
      rw [← specialize_map_algebraMap, hp₁, specialize_mul hCreg ht]
    have hp₁0 : p₁.evalEval t y = 0 := by simp [← map_evalRingHom_eval, hspec, hy]
    rw [hq', evalEval_mul, hp₁0, mul_zero]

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
  have hq0 : q ≠ 0 := ne_zero_of_natDegree_gt (n := 1) (by omega)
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
    have heval (P : ℤ[X][X]) (z : ℚ) : (P.map (mapRingHom (algebraMap ℤ ℚ))).evalEval (t : ℚ) z =
        P.eval₂ ((algebraMap ℤ ℚ).comp (evalRingHom t)) z := by
      have hcomp : (evalRingHom (t : ℚ)).comp (mapRingHom (algebraMap ℤ ℚ)) =
          (algebraMap ℤ ℚ).comp (evalRingHom t) := by ext <;> simp
      rw [← eval₂_evalRingHom, eval₂_map, hcomp]
    have h := integralNormalization_eval₂_leadingCoeff_mul (p := q) (by omega)
      ((algebraMap ℤ ℚ).comp (evalRingHom t)) y
    rw [← heval q, hroot t ht y hy, mul_zero, ← eval₂_map, ← aeval_def] at h
    obtain ⟨m, hm⟩ := isInteger_of_is_root_of_monic (hmonic.map (evalRingHom t)) h
    exact ⟨m, by rwa [heval, ← eq_intCast (algebraMap ℤ ℚ) m, hm, ← eval₂_map, ← aeval_def]⟩

/-! ### Integer specializations with a rational root -/

/-- If `Q` has no root in `ℚ[T]`, then none of its Puiseux branches at infinity agrees with a
polynomial in `ℚ[T]` on a half-line: otherwise that polynomial would be a root of `Q` at
all large integers. -/
private theorem exists_branch_ne_eval₂ {Q : ℚ[X][X]} (hQ : ∀ P : ℚ[X], Q.eval P ≠ 0) {N D n : ℕ}
    {T : ℝ} {u : Fin n → ℂ → ℂ} (hfac : ∀ t : ℝ, T < t →
      (Q.map (mapRingHom (algebraMap ℚ ℂ))).map (evalRingHom (t : ℂ)) =
        ∏ i, (X - C ((t : ℂ) ^ D * u i ((t ^ (-(N : ℝ)⁻¹) : ℝ)))))
    (i : Fin n) (P : ℚ[X]) (T' : ℝ) : ∃ t > T',
      (t : ℂ) ^ D * u i ((t ^ (-(N : ℝ)⁻¹) : ℝ)) ≠ ((P.eval₂ (algebraMap ℚ ℝ) t : ℝ) : ℂ) := by
  by_contra! hc
  obtain ⟨k, hk, hkT⟩ := ((eventually_atTop_not_isRoot_natCast (hQ P)).and
    (eventually_gt_atTop (max T T')).natCast_atTop).exists
  apply hk
  have hPk : P.eval₂ (algebraMap ℚ ℝ) k = ((P.eval (k : ℚ) : ℚ) : ℝ) := by
    rw [eval₂_at_natCast, eq_ratCast]
  have h := (evalEval_eq_zero_iff_exists_eq_of_map_eq_prod (algebraMap ℚ ℂ).injective (x := (k : ℚ))
    (by rw [eq_ratCast, Rat.cast_natCast, ← Complex.ofReal_natCast]
        exact hfac k ((le_max_left _ _).trans_lt hkT)) (P.eval (k : ℚ))).mpr
      ⟨i, Finset.mem_univ i, by
        rw [hc k ((le_max_right _ _).trans_lt hkT), hPk, Complex.ofReal_ratCast, eq_ratCast]⟩
  rwa [← map_evalRingHom_eval, eval_map, ← coe_evalRingHom, eval₂_hom] at h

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
  suffices h : Set.SparseInWindows {t : ℤ | ∃ y : ℚ, (specialize (t : ℚ) p).eval y = 0} by
    simpa only [Set.sparseInWindows_iff, Set.mem_ofPred_eq] using h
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
  have hbranch (i : Fin _) : Set.SparseInWindows {t : ℤ | ∃ k : ℤ,
      ((t : ℝ) : ℂ) ^ D * u i (((t : ℝ) ^ (-(N : ℝ)⁻¹) : ℝ)) = k} :=
    Set.sparseInWindows_iff.mpr ⟨(2 * ((D + 1 : ℕ) : ℝ) ^ 2)⁻¹, by positivity, D + 1,
      (hu i).eventually_card_le_of_branch N D (exists_branch_ne_eval₂ hQroot hfac i)⟩
  -- For `t` large and away from the poles of the coefficients of `p`, if `p(t, Y)` has a rational
  -- root then some branch takes an integer value at `t`.
  have hT : BddAbove {t : ℤ | (t : ℝ) ≤ T} := ⟨⌊T⌋, fun _ ht ↦ Int.le_floor.mpr ht⟩
  refine (hT.sparseInWindows.union (hE.sparseInWindows.union
    (Set.sparseInWindows_biUnion_finset.mpr fun i (_ : i ∈ Finset.univ) ↦ hbranch i))).mono ?_
  rintro t ⟨y, hy⟩
  by_cases htT : (t : ℝ) ≤ T
  · exact Or.inl htT
  by_cases hreg : ∃ n, (p.coeff n).denom.eval (t : ℚ) = 0
  · exact Or.inr (Or.inl hreg)
  refine Or.inr (Or.inr ?_)
  obtain ⟨m, hm⟩ := hint t (fun n h ↦ hreg ⟨n, h⟩) y hy
  obtain ⟨i, hi, him⟩ := (evalEval_eq_zero_iff_exists_eq_of_map_eq_prod (algebraMap ℚ ℂ).injective
    (by rw [eq_ratCast, Rat.cast_intCast, ← Complex.ofReal_intCast]
        exact hfac t (not_le.mp htT)) (m : ℚ)).mp hm
  exact Set.mem_iUnion₂.mpr ⟨i, hi, m, by simpa using him⟩

/-- **Hilbert's irreducibility theorem over `ℚ`, quantitative form.** For a finite family of
irreducible polynomials in `ℚ(T)[Y]`, the integers outside its Hilbert set are sparse in short
windows `[x, x + x ^ β]`. By
`TauCeti.RationalSpecialization.exists_setOf_forall_eval_ne_zero_diff_subset_hilbertSet`, up to
finitely many integers they are integers at which an irreducible polynomial of degree at least two
acquires a rational root, and these are sparse by
`Irreducible.exists_eventually_card_le_of_eval_specialize_eq_zero`. -/
theorem sparseInWindows_setOf_intCast_notMem_hilbertSet {s : Finset (RatFunc ℚ)[X]}
    (hs : ∀ p ∈ s, Irreducible p) :
    {t : ℤ | (t : ℚ) ∉ hilbertSet (s : Set (RatFunc ℚ)[X])}.SparseInWindows := by
  have hf (f : (RatFunc ℚ)[X]) (hf : f ∈ s) :
      {t : ℤ | (t : ℚ) ∉ hilbertSet {f}}.SparseInWindows := by
    obtain ⟨s', A, hA, hs', hsub⟩ :=
      exists_setOf_forall_eval_ne_zero_diff_subset_hilbertSet (hs f hf) (hs f hf).separable
    refine ((hA.preimage Int.cast_injective.injOn).sparseInWindows.union
      (Set.sparseInWindows_biUnion_finset (B := fun p ↦
        {t : ℤ | ∃ y : ℚ, (specialize (t : ℚ) p).eval y = 0}).mpr fun p hp ↦
          Set.sparseInWindows_iff.mpr
        ((hs' p hp).1.exists_eventually_card_le_of_eval_specialize_eq_zero (hs' p hp).2.2))).mono
      fun t ht ↦ ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, not_or,
      not_exists] at h
    exact ht (hsub ⟨fun p hp y ↦ h.2 p hp y, h.1⟩)
  refine (Set.sparseInWindows_biUnion_finset.mpr hf).mono fun t ht ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_hilbertSet, Finset.mem_coe, not_forall] at ht
  obtain ⟨p, hp, hpt⟩ := ht
  exact Set.mem_iUnion₂.mpr ⟨p, hp, by simpa using hpt⟩

/-- **Hilbert's irreducibility theorem over `ℚ`.** The rational numbers form a Hilbertian field.
The proof follows Hilbert and Dörge as presented by Dèbes, Theorem 5.2.9 (see also Serre,
*Lectures on the Mordell-Weil theorem*, §9.6): integers at which an irreducible polynomial
of degree at least two acquires a rational root are sparse in short windows `[x, x + x ^ β]`,
by Puiseux expansions at infinity and an iterated derivative estimate. -/
theorem isHilbertian_rat : IsHilbertian ℚ := isHilbertian_iff.mpr fun s hs ↦ by
  obtain ⟨t, ht⟩ := (sparseInWindows_setOf_intCast_notMem_hilbertSet fun p hp ↦
    (hs p hp).1).infinite_compl.nonempty
  exact ⟨t, not_not.mp ht⟩

/-- **Hilbert's irreducibility theorem for number fields.** Every number field is Hilbertian,
being a finite extension of `ℚ` (Serre, *Topics in Galois Theory*, §3.2.1). -/
theorem isHilbertian_of_numberField (K : Type*) [Field K] [NumberField K] : IsHilbertian K :=
  isHilbertian_rat.of_finite_extension K

/-- **Natural numbers in Hilbert sets.** Over a number field `K`, the Hilbert set of every finite
family of irreducible polynomials in `K(T)[Y]` contains infinitely many natural numbers. Over `ℚ`
the integers outside the Hilbert set are sparse in short windows
(`TauCeti.sparseInWindows_setOf_intCast_notMem_hilbertSet`), and Hilbert sets of `K` contain those
of `ℚ` up to finitely many parameters
(`TauCeti.RationalSpecialization.exists_hilbertSet_diff_subset_preimage_hilbertSet`). -/
theorem infinite_setOf_natCast_mem_hilbertSet (K : Type*) [Field K] [NumberField K]
    {s : Finset (RatFunc K)[X]} (hs : ∀ p ∈ s, Irreducible p) :
    {n : ℕ | (n : K) ∈ hilbertSet (s : Set (RatFunc K)[X])}.Infinite := by
  obtain ⟨S, A, hS, hA, hsub⟩ :=
    exists_hilbertSet_diff_subset_preimage_hilbertSet (K := ℚ) (L := K) hs
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  have hN : BddAbove {t : ℤ | t ≤ N} := ⟨N, fun _ h ↦ h⟩
  obtain ⟨t, ht⟩ := ((sparseInWindows_setOf_intCast_notMem_hilbertSet fun r hr ↦ (hS r hr).1).union
    (hN.sparseInWindows.union (hA.preimage Int.cast_injective.injOn).sparseInWindows)
    ).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or,
    not_not, not_le] at ht
  obtain ⟨htS, htN, htA⟩ := ht
  have ht0 : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg (by omega)
  refine ⟨t.toNat, ?_, by omega⟩
  have h := hsub ⟨htS, htA⟩
  rwa [Set.mem_preimage, ← ht0, Int.cast_natCast, map_natCast] at h

end TauCeti
