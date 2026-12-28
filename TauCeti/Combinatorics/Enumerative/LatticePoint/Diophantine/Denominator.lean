/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import TauCeti.Combinatorics.Enumerative.LatticePoint.Diophantine.CompletelyFundamental
public import TauCeti.RingTheory.MvPowerSeries.GenFun
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Trunc
import TauCeti.Algebra.BigOperators.Associated
import TauCeti.RingTheory.MvPolynomial.OneSubMonomial

/-!
# The denominator theorem for linear homogeneous Diophantine systems

Let `E_Φ` be the monoid of the vectors `α : ι → ℕ` with `Φ α = 0`, let `Ē_Φ` be the set of those
with all coordinates positive, and let `D = ∏ (1 - x^β)` be the product over the finitely many
completely fundamental solutions `β`. Stanley's denominator theorem says that the generating
functions `E(x)` and `Ē(x)` of `E_Φ` and `Ē_Φ` are polynomials divided by `D`, and that `D` is the
least denominator: over a domain, a polynomial `Q` makes `Q · E(x)` a polynomial exactly when `D`
divides `Q`, and the same holds for `Ē(x)` if there is a positive solution. For `Ē(x)` this
hypothesis is needed, since `Ē(x) = 0` has the denominator `1` if there is none.

Both sets are of the form `{α ∈ E_Φ | w ≤ α}` for a vector `w` of lower bounds, with `w = 0` and
`w = 1`, and the theorem is proved for all `w`.

Stanley's proof cuts the cone of solutions into simplicial cones. The proof here works directly
with coefficients. Let `d ∈ E_Φ` be so large on the support of some completely fundamental `β`
that subtracting `β` does not violate the lower bounds there. Then the factor `1 - x^β` cancels the
coefficient at `d`. A solution `d` for which there is no such `β` is determined up to
finitely many choices by its small coordinates: if two solutions `d ≤ d'` have the same small
coordinates, then `d' - d` is a solution supported on the large coordinates, so it is zero, as
otherwise its support would contain that of a completely fundamental solution. By Dickson's lemma
there are only finitely many such `d`.

For the leastness, the factors `1 - x^β` are pairwise nonassociated primes, so it is enough that
none of them can be omitted from `D`. If `1 - x^β` is omitted, the coefficients at `α + k • β` are
all equal to `1`, where `α` is a solution with the least possible sum of the coordinates outside
the support of `β`.

## Main definitions

* `Matrix.solutionDenominator R Φ`: the polynomial `D = ∏ (1 - x^β)`.

## Main statements

* `Matrix.exists_genFun_mul_solutionDenominator_eq_coe`: `D` is a denominator of the generating
  function of `{α ∈ E_Φ | w ≤ α}`, over every commutative ring.
* `Matrix.exists_mul_genFun_eq_coe_iff`: over a domain it is the least one, if this set is
  nonempty.
* `Matrix.exists_genFun_solutionMonoid_mul_solutionDenominator_eq_coe`,
  `Matrix.exists_genFun_positiveSolutions_mul_solutionDenominator_eq_coe`,
  `Matrix.exists_mul_genFun_solutionMonoid_eq_coe_iff`,
  `Matrix.exists_mul_genFun_positiveSolutions_eq_coe_iff`: the statements for `E(x)` and `Ē(x)`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press, 2012,
  Theorem 4.5.11.
* R. P. Stanley, *Linear homogeneous Diophantine equations and magic labelings of graphs*, Duke
  Math. J. 40 (1973), 607–632.
-/

public section

open Finset Function MvPowerSeries TauCeti

namespace Matrix

variable {κ ι : Type*} [Fintype ι] {Φ : Matrix κ ι ℤ}

/-! ### The coefficients of a product of factors `1 - x^β` -/

section Support

variable {R ι : Type*} [CommRing R] [Finite ι]

/-- A product of factors `1 - x^β` with `β ≠ 0` has constant coefficient `1`. -/
private theorem constantCoeff_prod_one_sub_monomial {B : Finset (ι → ℕ)} (hB : ∀ β ∈ B, β ≠ 0) :
    MvPolynomial.constantCoeff
      (∏ β ∈ B, (1 - MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (1 : R))) = 1 := by
  rw [map_prod]
  exact prod_eq_one fun β hβ => MvPolynomial.constantCoeff_one_sub_monomial
    (fun h => hB β hβ ((Equiv.symm_apply_eq _).1 h)) 1

/-- The exponents of a product of factors `1 - x^β` lie in every submonoid containing the `β`. -/
private theorem coe_mem_of_mem_support_prod {S : AddSubmonoid (ι → ℕ)} {B : Finset (ι → ℕ)}
    (hB : ∀ β ∈ B, β ∈ S) {d : ι →₀ ℕ}
    (hd : d ∈ (∏ β ∈ B, (1 - MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (1 : R)) :
      MvPolynomial ι R).support) : ⇑d ∈ S := by
  classical
  induction B using Finset.induction_on generalizing d with
  | empty =>
    rw [prod_empty, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hd
    obtain rfl : d = 0 := by_contra fun h => hd (by simp [h])
    exact S.zero_mem
  | insert β B hβ ih =>
    rw [prod_insert hβ] at hd
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hd)
    rw [FunLike.coe_add]
    refine S.add_mem ?_ (ih (fun γ hγ => hB γ (mem_insert_of_mem hγ)) hb)
    rw [MvPolynomial.mem_support_iff] at ha
    by_cases ha0 : a = 0
    · exact ha0 ▸ S.zero_mem
    · by_cases haβ : a = Finsupp.equivFunOnFinite.symm β
      · simpa [haβ] using hB β (mem_insert_self β B)
      · exact absurd (by simp [MvPolynomial.coeff_one, MvPolynomial.coeff_monomial, ha0, haβ]) ha

end Support

/-! ### The denominator -/

section Denominator

variable (R : Type*) [CommRing R] (Φ)

/-- The product `∏ (1 - x^β)` over the completely fundamental solutions `β` of `Φ α = 0`, the least
denominator of the generating function of the solution monoid. -/
noncomputable def solutionDenominator : MvPolynomial ι R :=
  ∏ β ∈ (finite_setOf_isCompletelyFundamental_solutionMonoid Φ).toFinset,
    (1 - MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) 1)

variable {Φ} in
/-- The denominator is the product of the factors `1 - x^β` over any finite set `s` consisting of
the completely fundamental solutions `β`. -/
theorem solutionDenominator_eq_prod {s : Finset (ι → ℕ)}
    (hs : ∀ β, β ∈ s ↔ IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β) :
    Φ.solutionDenominator R =
      ∏ β ∈ s, (1 - MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) 1) :=
  prod_congr (Finset.ext fun β => by simp [hs]) fun _ _ => rfl

/-- The denominator has constant coefficient `1`; in particular it is invertible as a power
series. -/
@[simp]
theorem constantCoeff_solutionDenominator :
    MvPolynomial.constantCoeff (Φ.solutionDenominator R) = 1 :=
  constantCoeff_prod_one_sub_monomial fun _ hβ => ((Set.Finite.mem_toFinset _).1 hβ).ne_zero

theorem solutionDenominator_ne_zero [Nontrivial R] : Φ.solutionDenominator R ≠ 0 := fun h => by
  simpa [h] using Φ.constantCoeff_solutionDenominator R

/-- The denominator is defined over `ℤ`, and so is compatible with change of coefficients. -/
@[simp]
theorem map_solutionDenominator {S : Type*} [CommRing S] (f : R →+* S) :
    MvPolynomial.map f (Φ.solutionDenominator R) = Φ.solutionDenominator S := by
  simp [solutionDenominator]

end Denominator

/-! ### Rationality -/

/-- Only finitely many solutions have a coordinate less than `N` in the support of every completely
fundamental solution. -/
private theorem finite_setOf_forall_exists_lt (Φ : Matrix κ ι ℤ) (N : ℕ) :
    {α | α ∈ Φ.solutionMonoid ∧ ∀ β, IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β →
      ∃ i ∈ support β, α i < N}.Finite := by
  -- Two such solutions `α ≤ α'` with the same truncation at `N` are equal.
  refine Set.Finite.of_finite_fibers (fun α i => min (α i) N)
    ((Set.Finite.pi' fun _ : ι => Set.finite_Iic N).subset ?_) fun t _ =>
      WellQuasiOrderedLE.finite_of_isAntichain ?_
  · rintro _ ⟨α, -, rfl⟩ i
    exact min_le_right (α i) N
  rintro α ⟨⟨hα, hαβ⟩, hαt⟩ α' ⟨⟨hα', -⟩, hαt'⟩ hne hle
  have hdiff : α' - α ≠ 0 := fun h => hne (le_antisymm hle fun i =>
    Nat.sub_eq_zero_iff_le.1 (congrFun h i))
  obtain ⟨β, hβ, hsupp⟩ := exists_isCompletelyFundamental_support_subset
    (tsub_mem_solutionMonoid hα hα' hle) hdiff
  obtain ⟨i, hi, hlt⟩ := hαβ β hβ
  have h0 : α' i - α i ≠ 0 := hsupp hi
  have h1 : min (α i) N = min (α' i) N := (congrFun hαt i).trans (congrFun hαt' i).symm
  lia

section Rationality

variable (R : Type*) [CommRing R] (Φ) (w : ι → ℕ)

omit [Fintype ι] in
private theorem coe_one_sub_monomial (γ : ι →₀ ℕ) :
    ((1 - MvPolynomial.monomial γ 1 : MvPolynomial ι R) : MvPowerSeries ι R) =
      1 - monomial γ 1 := by
  simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one]
  simp

/-- The factor `1 - x^β` cancels the coefficient at `d` of the generating function of
`{α ∈ E_Φ | w ≤ α}` if `d` is large on the support of the solution `β`. -/
private theorem coeff_genFun_mul_one_sub_monomial_eq_zero {β : ι → ℕ} (hβ : β ∈ Φ.solutionMonoid)
    {d : ι →₀ ℕ} (hd : ∀ i ∈ support β, w i + β i ≤ d i) :
    coeff d (genFun R {α | α ∈ Φ.solutionMonoid ∧ w ≤ α} *
      (1 - monomial (Finsupp.equivFunOnFinite.symm β) 1)) = 0 := by
  classical
  have hle : β ≤ ⇑d := fun i => by
    by_cases hi : β i = 0
    · simp [hi]
    · exact (Nat.le_add_left _ _).trans (hd i hi)
  have hle' : Finsupp.equivFunOnFinite.symm β ≤ d := hle
  have hiff : (⇑d ∈ Φ.solutionMonoid ∧ w ≤ ⇑d) ↔
      (⇑d - β ∈ Φ.solutionMonoid ∧ w ≤ ⇑d - β) := by
    refine and_congr ⟨fun h => tsub_mem_solutionMonoid hβ h hle, fun h => ?_⟩
      (forall_congr' fun i => ?_)
    · have := add_mem h hβ
      rwa [show ⇑d - β + β = ⇑d from funext fun i => Nat.sub_add_cancel (hle i)] at this
    · by_cases hi : β i = 0
      · simp [hi]
      · have := hd i hi
        simp only [Pi.sub_apply]
        lia
  have hsub : ⇑(d - Finsupp.equivFunOnFinite.symm β) = ⇑d - β := by ext; simp
  rw [mul_sub, mul_one, map_sub, coeff_mul_monomial, ite_eq_left hle', mul_one, coeff_genFun,
    coeff_genFun, hsub]
  simp only [Set.mem_ofPred_eq, hiff, sub_self]

/-- If `d` is large on the support of the solution `β`, then a polynomial multiple of `1 - x^β`
cancels the coefficient at `d` of the generating function of `{α ∈ E_Φ | w ≤ α}`. -/
private theorem coeff_genFun_mul_one_sub_monomial_mul_eq_zero {β : ι → ℕ}
    (hβ : β ∈ Φ.solutionMonoid) (D : MvPolynomial ι R) {d : ι →₀ ℕ}
    (hd : ∀ s ∈ D.support, ∀ i ∈ support β, w i + β i + s i ≤ d i) :
    coeff d (genFun R {α | α ∈ Φ.solutionMonoid ∧ w ≤ α} *
      (((1 - MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) 1) * D : MvPolynomial ι R) :
        MvPowerSeries ι R)) = 0 := by
  classical
  rw [MvPolynomial.coe_mul, ← mul_assoc, coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  rw [mem_antidiagonal] at hp
  by_cases hs : p.2 ∈ D.support
  · rw [coe_one_sub_monomial, coeff_genFun_mul_one_sub_monomial_eq_zero Φ R w hβ, zero_mul]
    intro i hi
    have h₁ := hd p.2 hs i hi
    have h₂ : p.1 i + p.2 i = d i := by simp [← hp]
    lia
  · rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hs, mul_zero]

/-- The exponents of the product of `genFun R {α ∈ E_Φ | w ≤ α}` with a product of factors
`1 - x^β`, for solutions `β`, are solutions. -/
private theorem coeff_genFun_mul_prod_eq_zero {B : Finset (ι → ℕ)}
    (hB : ∀ β ∈ B, β ∈ Φ.solutionMonoid) {d : ι →₀ ℕ} (hd : ⇑d ∉ Φ.solutionMonoid) :
    coeff d (genFun R {α | α ∈ Φ.solutionMonoid ∧ w ≤ α} *
      ((∏ β ∈ B, (1 - MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (1 : R)) :
        MvPolynomial ι R) : MvPowerSeries ι R)) = 0 := by
  classical
  rw [coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  rw [mem_antidiagonal] at hp
  by_contra h
  have h₁ := left_ne_zero_of_mul h
  have h₂ := right_ne_zero_of_mul h
  rw [coeff_genFun, ne_eq, ite_eq_right_iff, not_forall] at h₁
  rw [MvPolynomial.coeff_coe, ← MvPolynomial.mem_support_iff] at h₂
  refine hd (hp ▸ ?_)
  rw [FunLike.coe_add]
  exact add_mem h₁.choose.1 (coe_mem_of_mem_support_prod hB h₂)

/-- **The denominator theorem** (Stanley), rationality: over every commutative ring, the generating
function of the solutions `α ≥ w` of `Φ α = 0`, multiplied by the denominator `∏ (1 - x^β)`, is a
polynomial. -/
theorem exists_genFun_mul_solutionDenominator_eq_coe :
    ∃ P : MvPolynomial ι R,
      genFun R {α | α ∈ Φ.solutionMonoid ∧ w ≤ α} * (Φ.solutionDenominator R : MvPowerSeries ι R) =
        P := by
  classical
  set C := (finite_setOf_isCompletelyFundamental_solutionMonoid Φ).toFinset with hC
  have hmem {β : ι → ℕ} :
      β ∈ C ↔ IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β := by simp [hC]
  let D (β : ι → ℕ) : MvPolynomial ι R :=
    ∏ γ ∈ C.erase β, (1 - MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ) 1)
  -- A bound `N` for all the shifts of coordinates that occur.
  obtain ⟨N, hN⟩ : ∃ N, ∀ β ∈ C, ∀ s ∈ (D β).support, ∀ i, w i + β i + s i ≤ N :=
    ⟨∑ β ∈ C, ∑ s ∈ (D β).support, ∑ i, (w i + β i + s i), fun β hβ s hs i =>
      (single_le_sum_of_canonicallyOrdered (f := fun i => w i + β i + s i) (mem_univ i)).trans <|
      (single_le_sum_of_canonicallyOrdered
        (f := fun s : ι →₀ ℕ => ∑ i, (w i + β i + s i)) hs).trans <|
      single_le_sum_of_canonicallyOrdered
        (f := fun β => ∑ s ∈ (D β).support, ∑ i, (w i + β i + s i)) hβ⟩
  have hfin := (finite_setOf_forall_exists_lt Φ N).preimage
    (DFunLike.coe_injective (F := ι →₀ ℕ)).injOn
  refine ⟨truncFinset R hfin.toFinset
    (genFun R {α | α ∈ Φ.solutionMonoid ∧ w ≤ α} * (Φ.solutionDenominator R : MvPowerSeries ι R)),
    MvPowerSeries.ext fun d => ?_⟩
  rw [MvPolynomial.coeff_coe]
  by_cases hd : d ∈ hfin.toFinset
  · rw [coeff_truncFinset_of_mem _ hd]
  rw [coeff_truncFinset_eq_zero _ hd]
  by_cases hdE : ⇑d ∈ Φ.solutionMonoid
  swap
  · exact coeff_genFun_mul_prod_eq_zero Φ R w (fun β hβ => (hmem.1 hβ).mem) hdE
  -- Take a completely fundamental `β` on whose support `d` is large.
  obtain ⟨β, hβ, hdβ⟩ : ∃ β, IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β ∧
      ∀ i ∈ support β, N ≤ d i := by simpa using mt (hfin.mem_toFinset.2 ⟨hdE, ·⟩) hd
  rw [solutionDenominator, ← mul_prod_erase C _ (hmem.2 hβ)]
  exact coeff_genFun_mul_one_sub_monomial_mul_eq_zero Φ R w hβ.mem _ fun s hs i hi =>
    (hN β (hmem.2 hβ) s hs i).trans (hdβ i hi)

end Rationality

/-! ### Leastness -/

section Leastness

variable {R : Type*} [CommRing R] {w : ι → ℕ}

/-- A completely fundamental solution `γ ≠ β` is not supported in the support of the completely
fundamental solution `β`. -/
private theorem exists_apply_eq_zero_and_ne_zero {β γ : ι → ℕ}
    (hβ : IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β)
    (hγ : IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) γ) (hne : γ ≠ β) :
    ∃ i, β i = 0 ∧ γ i ≠ 0 := by
  by_contra! h
  obtain ⟨n, hn⟩ := exists_eq_nsmul_of_isCompletelyFundamental hβ hγ.mem fun i hi hi' =>
    hi (h i hi')
  rw [hγ.eq_one_of_eq_nsmul hβ.mem hn, one_nsmul] at hn
  exact hne hn

/-- If the solution `α ≥ w` has the least possible sum of the coordinates outside the support of
`β`, then all the coefficients at `α + k • β` are `1` if the factor `1 - x^β` of the denominator is
omitted. -/
private theorem coeff_genFun_mul_prod_eq_one {β : ι → ℕ}
    (hβ : IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β) {B : Finset (ι → ℕ)}
    (hB : ∀ γ ∈ B, IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) γ ∧ γ ≠ β)
    {α : ι → ℕ} (hα : α ∈ Φ.solutionMonoid) (hwα : w ≤ α)
    (hmin : ∀ e ∈ Φ.solutionMonoid, w ≤ e → ∑ i with β i = 0, α i ≤ ∑ i with β i = 0, e i)
    (k : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm (α + k • β))
      (genFun R {α | α ∈ Φ.solutionMonoid ∧ w ≤ α} *
        ((∏ γ ∈ B, (1 - MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ) (1 : R)) :
          MvPolynomial ι R) : MvPowerSeries ι R)) = 1 := by
  classical
  let μ : (ι → ℕ) →+ ℕ := ∑ i with β i = 0, Pi.evalAddMonoidHom (fun _ => ℕ) i
  have hμ (s : ι → ℕ) : μ s = ∑ i with β i = 0, s i := by simp [μ]
  have hμβ : μ β = 0 := by simp [hμ]
  -- The nonzero exponents of the product are not supported in the support of `β`.
  let S : AddSubmonoid (ι → ℕ) :=
    { carrier := {s | μ s = 0 → s = 0}
      zero_mem' := fun _ => rfl
      add_mem' := fun {a b} ha hb h => by
        rw [map_add, Nat.add_eq_zero_iff] at h
        rw [ha h.1, hb h.2, add_zero] }
  have hBS : ∀ γ ∈ B, γ ∈ S := fun γ hγ h => by
    obtain ⟨i, hi, hi'⟩ := exists_apply_eq_zero_and_ne_zero hβ (hB γ hγ).1 (hB γ hγ).2
    rw [hμ, sum_eq_zero_iff] at h
    exact absurd (h i (by simp [hi])) hi'
  rw [coeff_mul,
    sum_eq_single_of_mem (Finsupp.equivFunOnFinite.symm (α + k • β), 0) (by simp)]
  · have h1 : α + k • β ∈ {α | α ∈ Φ.solutionMonoid ∧ w ≤ α} :=
      ⟨add_mem hα (nsmul_mem hβ.mem k), hwα.trans (le_add_of_nonneg_right zero_le)⟩
    rw [coeff_genFun, Finsupp.coe_equivFunOnFinite_symm, ite_eq_left h1, one_mul,
      MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq]
    exact constantCoeff_prod_one_sub_monomial fun γ hγ => (hB γ hγ).1.ne_zero
  rintro ⟨e, s⟩ hes hne
  rw [mem_antidiagonal] at hes
  by_contra h
  have h₁ := left_ne_zero_of_mul h
  have h₂ := right_ne_zero_of_mul h
  rw [coeff_genFun, ne_eq, ite_eq_right_iff, not_forall] at h₁
  rw [MvPolynomial.coeff_coe, ← MvPolynomial.mem_support_iff] at h₂
  -- Otherwise `e` is a solution with a smaller sum of these coordinates.
  have hs : μ s ≠ 0 := fun hs => hne <| by
    obtain rfl : s = 0 := DFunLike.coe_injective (coe_mem_of_mem_support_prod hBS h₂ hs)
    exact Prod.ext (by simpa using hes) rfl
  have hsum : μ e + μ s = μ α := by
    rw [← map_add, ← FunLike.coe_add, hes, Finsupp.coe_equivFunOnFinite_symm, map_add, map_nsmul,
      hμβ, smul_zero, add_zero]
  have := hmin e h₁.choose.1 h₁.choose.2
  rw [← hμ, ← hμ] at this
  lia

/-- No factor `1 - x^β` of the denominator can be omitted. -/
private theorem genFun_mul_prod_ne_coe [Nontrivial R] {β : ι → ℕ}
    (hβ : IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β)
    (hne : {α | α ∈ Φ.solutionMonoid ∧ w ≤ α}.Nonempty) {B : Finset (ι → ℕ)}
    (hB : ∀ γ ∈ B, IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) γ ∧ γ ≠ β)
    (W : MvPolynomial ι R) :
    genFun R {α | α ∈ Φ.solutionMonoid ∧ w ≤ α} *
      ((∏ γ ∈ B, (1 - MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ) (1 : R)) :
        MvPolynomial ι R) : MvPowerSeries ι R) ≠ W := by
  intro hW
  obtain ⟨α, ⟨hα, hwα⟩, hmin⟩ :=
    (measure fun α : ι → ℕ => ∑ i with β i = 0, α i).wf.has_min _ hne
  have hcoeff (k : ℕ) : W.coeff (Finsupp.equivFunOnFinite.symm (α + k • β)) = 1 := by
    rw [← MvPolynomial.coeff_coe, ← hW]
    exact coeff_genFun_mul_prod_eq_one hβ hB hα hwα
      (fun e he hwe => not_lt.1 (hmin e ⟨he, hwe⟩)) k
  refine Set.infinite_of_injective_forall_mem (α := ℕ)
    (f := fun k => Finsupp.equivFunOnFinite.symm (α + k • β)) (fun k l h => ?_)
    (fun k => ?_) W.support.finite_toSet
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ.ne_zero
    have h' := congrFun (Finsupp.equivFunOnFinite.symm.injective h) i
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) (by simpa using h')
  · rw [mem_coe, MvPolynomial.mem_support_iff, hcoeff k]
    exact one_ne_zero

variable [IsDomain R]

/-- **The denominator theorem** (Stanley), leastness: over a domain, if there is a solution
`α ≥ w` of `Φ α = 0`, then the denominators of the generating function of all these solutions are
the multiples of `∏ (1 - x^β)`. -/
theorem exists_mul_genFun_eq_coe_iff (hne : {α | α ∈ Φ.solutionMonoid ∧ w ≤ α}.Nonempty)
    {Q : MvPolynomial ι R} :
    (∃ P : MvPolynomial ι R, (Q : MvPowerSeries ι R) *
      genFun R {α | α ∈ Φ.solutionMonoid ∧ w ≤ α} = P) ↔ Φ.solutionDenominator R ∣ Q := by
  classical
  obtain ⟨N, hN⟩ := Φ.exists_genFun_mul_solutionDenominator_eq_coe R w
  constructor
  swap
  · rintro ⟨Q', rfl⟩
    exact ⟨N * Q', by rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← hN]; ring⟩
  rintro ⟨P, hP⟩
  set C := (finite_setOf_isCompletelyFundamental_solutionMonoid Φ).toFinset with hC
  have hmem {β : ι → ℕ} :
      β ∈ C ↔ IsCompletelyFundamental (Φ.solutionMonoid : Set (ι → ℕ)) β := by simp [hC]
  have hprime (β : ι → ℕ) (hβ : β ∈ C) :
      Prime (1 - MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) (1 : R)) := by
    refine MvPolynomial.prime_one_sub_monomial_iff.2 fun m γ hγ => ?_
    have hγ' : β = m • ⇑γ := by simpa using congrArg (⇑· : (ι →₀ ℕ) → ι → ℕ) hγ
    have hβ' := hmem.1 hβ
    refine hβ'.eq_one_of_eq_nsmul (((nsmulSaturated_solutionMonoid Φ)
      (hγ' ▸ hβ'.mem)).resolve_left ?_) hγ'
    rintro rfl
    exact hβ'.ne_zero (hγ'.trans (zero_nsmul _))
  have hQN : Q * N = P * Φ.solutionDenominator R := (MvPolynomial.coe_injective (σ := ι) R) <| by
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← hN, ← hP, mul_assoc]
  refine prod_primes_dvd_of_pairwise_not_dvd hprime (fun β hβ γ hγ hne h =>
    hne (Finsupp.equivFunOnFinite.symm.injective <|
      MvPolynomial.associated_one_sub_monomial_iff.1 <|
        (hprime β hβ).associated_of_dvd (hprime γ hγ) h)) fun β hβ => ?_
  have hprod := (mul_prod_erase C (fun γ : ι → ℕ =>
    1 - MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ) (1 : R)) hβ).symm
  refine ((hprime β hβ).dvd_or_dvd (hQN ▸ Dvd.dvd.mul_left ⟨_, hprod⟩ P)).resolve_right ?_
  rintro ⟨W, hW⟩
  refine genFun_mul_prod_ne_coe (hmem.1 hβ) hne (B := C.erase β) (fun γ hγ =>
    ⟨hmem.1 (mem_of_mem_erase hγ), ne_of_mem_erase hγ⟩) W ?_
  refine mul_left_cancel₀ (a := ((1 - MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) 1 :
    MvPolynomial ι R) : MvPowerSeries ι R)) ?_ ?_
  · exact mt MvPolynomial.coe_eq_zero_iff.1 (hprime β hβ).ne_zero
  · rw [← MvPolynomial.coe_mul, ← hW, ← hN, mul_left_comm, ← MvPolynomial.coe_mul, ← hprod]
    rfl

end Leastness

/-! ### All solutions and positive solutions -/

section Main

variable (R : Type*) [CommRing R] (Φ)

private theorem setOf_zero_le_eq : {α | α ∈ Φ.solutionMonoid ∧ 0 ≤ α} = Φ.solutionMonoid :=
  Set.ext fun _ => and_iff_left fun _ => Nat.zero_le _

private theorem setOf_one_le_eq : {α | α ∈ Φ.solutionMonoid ∧ 1 ≤ α} = Φ.positiveSolutions :=
  Set.ext fun _ => Φ.mem_positiveSolutions.symm

/-- **Stanley's denominator theorem** for the generating function `E(x)` of the solutions of
`Φ α = 0` in natural numbers: `E(x) · ∏ (1 - x^β)` is a polynomial, for the product over the
completely fundamental solutions `β`. -/
theorem exists_genFun_solutionMonoid_mul_solutionDenominator_eq_coe :
    ∃ P : MvPolynomial ι R,
      genFun R (Φ.solutionMonoid : Set (ι → ℕ)) * (Φ.solutionDenominator R : MvPowerSeries ι R) =
        P := by
  simpa only [setOf_zero_le_eq] using Φ.exists_genFun_mul_solutionDenominator_eq_coe R 0

/-- **Stanley's denominator theorem** for the generating function `Ē(x)` of the solutions of
`Φ α = 0` in positive integers: `Ē(x) · ∏ (1 - x^β)` is a polynomial, for the product over the
completely fundamental solutions `β`. -/
theorem exists_genFun_positiveSolutions_mul_solutionDenominator_eq_coe :
    ∃ P : MvPolynomial ι R,
      genFun R Φ.positiveSolutions * (Φ.solutionDenominator R : MvPowerSeries ι R) = P := by
  simpa only [setOf_one_le_eq] using Φ.exists_genFun_mul_solutionDenominator_eq_coe R 1

variable {R Φ} [IsDomain R] {Q : MvPolynomial ι R}

/-- **Stanley's denominator theorem**, leastness for all solutions: over a domain, the polynomials
`Q` for which `Q · E(x)` is a polynomial are the multiples of `∏ (1 - x^β)`. -/
theorem exists_mul_genFun_solutionMonoid_eq_coe_iff :
    (∃ P : MvPolynomial ι R,
      (Q : MvPowerSeries ι R) * genFun R (Φ.solutionMonoid : Set (ι → ℕ)) = P) ↔
        Φ.solutionDenominator R ∣ Q := by
  simpa only [setOf_zero_le_eq] using exists_mul_genFun_eq_coe_iff (Φ := Φ) (R := R) (Q := Q)
    (w := 0) ⟨0, zero_mem _, le_rfl⟩

/-- **Stanley's denominator theorem**, leastness for positive solutions: over a domain, if there is
a positive solution, then the polynomials `Q` for which `Q · Ē(x)` is a polynomial are the
multiples of `∏ (1 - x^β)`. -/
theorem exists_mul_genFun_positiveSolutions_eq_coe_iff (hpos : Φ.positiveSolutions.Nonempty) :
    (∃ P : MvPolynomial ι R, (Q : MvPowerSeries ι R) * genFun R Φ.positiveSolutions = P) ↔
      Φ.solutionDenominator R ∣ Q := by
  rw [← setOf_one_le_eq] at hpos ⊢
  exact exists_mul_genFun_eq_coe_iff hpos

end Main

end Matrix
