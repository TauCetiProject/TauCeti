/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Analysis.IonicCrystal.PeriodicCharge
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum

/-!
# The energy per site of an ionic crystal

Let `L` be a lattice, `ε` an `N`-periodic charge distribution on it and `p` an interaction, a
function of the squared distance. The energy per site is the average over the sites `y` of a period
cell of the energies `∑_{x ≠ y} ε x * ε y * p (‖x - y‖²)`. It does not depend on the period or on
the basis used to compute it. If `p` is a Laplace transform on `(0, ∞)`, as every completely
monotone interaction is, the energy is a mixture of the energies for the Gaussian interactions.
Born's problem asks for its minimum over all admissible charge distributions.

The definitions use only the norm of `L` and a finite `ℤ`-basis, so they are stated for a normed
additive commutative group `Λ`, which can be any lattice `L : Submodule ℤ E` in a normed space.

## Main definitions and statements

* `TauCeti.siteEnergy`, `TauCeti.ionicEnergy`: the energy of a site, and the energy per site.
* `TauCeti.ionicEnergy_mul_period`: independence of the period. Independence of the basis and of
  the set of representatives are `TauCeti.ionicEnergy_eq_of_basis` and
  `TauCeti.ionicEnergy_eq_sum_of_bijOn`.
* `TauCeti.ionicEnergy_comp_add_right`, `TauCeti.ionicEnergy_neg`: invariance under translations
  and under reversal of the charges.
* `TauCeti.IsAdmissibleCharge.inv_mul_sum_tsum_eq_ionicEnergy_add`: including the diagonal terms
  adds `p 0`.
* `TauCeti.ionicEnergy_eq_integral`: the energy for a Laplace transform is the mixture of the
  Gaussian energies.
* `TauCeti.measure_singleton_zero_eq_zero_of_summable`: absolute convergence excludes an atom of
  the representing measure at `0`.
* `TauCeti.IsPeriodicCharge.summable_mul_exp`: the Gaussian energies converge absolutely.

## References

* L. Bétermin, M. Faulhuber, S. Steinerberger, *A variational principle for Gaussian lattice sums*,
  Forum Math. Pi 14 (2026), arXiv:2110.06008v2, Appendix A.4.
-/

public section

open MeasureTheory Module
open scoped ENNReal NNReal

namespace TauCeti

variable {Λ ι ι' : Type*} [NormedAddCommGroup Λ] {N : ℕ} {p q : ℝ → ℝ} {ε : Λ → ℝ}

/-- The energy of the interaction of the site `y` with all the other sites, for the charge
distribution `ε` and the interaction `p` of the squared distance:
`∑_{x ≠ y} ε x * ε y * p (‖x - y‖²)`. It is a `tsum`, so it is `0` if the sum does not converge
absolutely. -/
noncomputable def siteEnergy (p : ℝ → ℝ) (ε : Λ → ℝ) (y : Λ) : ℝ :=
  ∑' x : {x : Λ // x ≠ y}, ε x * ε y * p (‖(x : Λ) - y‖ ^ 2)

/-- The defining formula of the site energy. -/
theorem siteEnergy_def (p : ℝ → ℝ) (ε : Λ → ℝ) (y : Λ) :
    siteEnergy p ε y = ∑' x : {x : Λ // x ≠ y}, ε x * ε y * p (‖(x : Λ) - y‖ ^ 2) := by
  rw [siteEnergy]

private theorem sq_norm_sub_pos {y : Λ} (x : {x : Λ // x ≠ y}) : 0 < ‖(x : Λ) - y‖ ^ 2 := by
  have := norm_pos_iff.mpr (sub_ne_zero.mpr x.property)
  positivity

/-- The site energies of a translate of `ε` are the translates of the site energies of `ε`. -/
theorem siteEnergy_comp_add_right (p : ℝ → ℝ) (ε : Λ → ℝ) (z y : Λ) :
    siteEnergy p (fun x ↦ ε (x + z)) y = siteEnergy p ε (y + z) := by
  rw [siteEnergy_def, siteEnergy_def]
  let e : {x // x ≠ y} ≃ {x // x ≠ y + z} := (Equiv.addRight z).subtypeEquiv fun x ↦ by simp
  rw [← e.tsum_eq]
  simp [e]

/-- Reversing all the charges does not change the site energies. -/
@[simp]
theorem siteEnergy_neg (p : ℝ → ℝ) (ε : Λ → ℝ) (y : Λ) :
    siteEnergy p (-ε) y = siteEnergy p ε y := by
  simp [siteEnergy_def]

/-- The site energies depend only on the values of the interaction on `(0, ∞)`. -/
theorem siteEnergy_congr (h : Set.EqOn p q (Set.Ioi 0)) (ε : Λ → ℝ) (y : Λ) :
    siteEnergy p ε y = siteEnergy q ε y := by
  simp only [siteEnergy_def, h (sq_norm_sub_pos _)]

/-- If the sum over all sites, `y` included, converges, the site energy at `y` is its value minus
the diagonal term `ε y ^ 2 * p 0`. -/
theorem siteEnergy_eq_sub_of_hasSum {y : Λ} {s : ℝ}
    (h : HasSum (fun x ↦ ε x * ε y * p (‖x - y‖ ^ 2)) s) :
    siteEnergy p ε y = s - ε y ^ 2 * p 0 := by
  have h₀ := hasSum_unique ((fun x ↦ ε x * ε y * p (‖x - y‖ ^ 2)) ∘ ((↑) : ({y} : Set Λ) → Λ))
  simp only [Function.comp_apply, Set.default_coe_singleton, sub_self, norm_zero,
    zero_pow two_ne_zero, ← sq (ε y)] at h₀
  -- The elements of `{y}ᶜ` are by definition the `x` with `x ≠ y`.
  exact (siteEnergy_def p ε y).trans (h₀.hasSum_iff_compl.mp h).tsum_eq

/-- The site energies of an `N`-periodic charge distribution are `N`-periodic. -/
theorem IsPeriodicCharge.siteEnergy (h : IsPeriodicCharge N ε) (p : ℝ → ℝ) :
    IsPeriodicCharge N (TauCeti.siteEnergy p ε) := isPeriodicCharge_iff.mpr fun z y ↦ by
  rw [← siteEnergy_comp_add_right, (h.periodic z).funext]

variable [Fintype ι] [Fintype ι']

/-- The energy per site `N ^ (-d) * ∑_{y ∈ K_N} ∑_{x ≠ y} ε x * ε y * p (‖x - y‖²)` of an
`N`-periodic charge distribution `ε`, for the interaction `p` of the squared distance. Here `K_N`
is the period cell with side `N` of the basis `b` and `d` is the rank. The inner sums are the site
energies `TauCeti.siteEnergy`. -/
noncomputable def ionicEnergy (b : Basis ι ℤ Λ) (N : ℕ) (p : ℝ → ℝ) (ε : Λ → ℝ) : ℝ :=
  ((N : ℝ) ^ Fintype.card ι)⁻¹ * ∑ y ∈ b.periodCell N, siteEnergy p ε y

/-- The defining formula of the energy per site. -/
theorem ionicEnergy_def (b : Basis ι ℤ Λ) (N : ℕ) (p : ℝ → ℝ) (ε : Λ → ℝ) :
    ionicEnergy b N p ε =
      ((N : ℝ) ^ Fintype.card ι)⁻¹ * ∑ y ∈ b.periodCell N, siteEnergy p ε y := by
  rw [ionicEnergy]

/-- **The energy per site does not depend on the period**: for `k ≠ 0` an `N`-periodic charge
distribution has the same energy per site when it is viewed as `k * N`-periodic. No convergence is
needed. -/
theorem ionicEnergy_mul_period (b : Basis ι ℤ Λ) {k : ℕ} (hk : k ≠ 0) (p : ℝ → ℝ)
    (hε : IsPeriodicCharge N ε) : ionicEnergy b (k * N) p ε = ionicEnergy b N p ε := by
  rw [ionicEnergy_def, ionicEnergy_def,
    b.sum_periodCell_mul k (hε.siteEnergy p).periodic, nsmul_eq_mul]
  push_cast
  rw [mul_pow, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (by positivity)]

/-- In the energy per site the period cell can be replaced by any set of representatives of the
lattice modulo `N`. -/
theorem ionicEnergy_eq_sum_of_bijOn (b : Basis ι ℤ Λ) (p : ℝ → ℝ)
    (hε : IsPeriodicCharge N ε) {s : Finset Λ}
    (hs : Set.BijOn (ModN.mkQ N) (s : Set Λ) Set.univ) :
    ionicEnergy b N p ε = ((N : ℝ) ^ Fintype.card ι)⁻¹ * ∑ y ∈ s, siteEnergy p ε y := by
  rw [ionicEnergy_def, b.sum_periodCell_eq_sum_of_bijOn (hε.siteEnergy p).periodic hs]

/-- The energy per site does not depend on the basis of the lattice. -/
theorem ionicEnergy_eq_of_basis (b : Basis ι ℤ Λ) (b' : Basis ι' ℤ Λ) (p : ℝ → ℝ)
    (hε : IsPeriodicCharge N ε) : ionicEnergy b N p ε = ionicEnergy b' N p ε := by
  have := b.sum_periodCell_comp_add b' (hε.siteEnergy p).periodic 0
  simp only [add_zero] at this
  rw [ionicEnergy_def, ionicEnergy_def, this, Fintype.card_congr (b.indexEquiv b')]

/-- A charge distribution and its translates have the same energy per site. -/
theorem ionicEnergy_comp_add_right (b : Basis ι ℤ Λ) (p : ℝ → ℝ) (hε : IsPeriodicCharge N ε)
    (z : Λ) : ionicEnergy b N p (fun x ↦ ε (x + z)) = ionicEnergy b N p ε := by
  simp only [ionicEnergy_def, siteEnergy_comp_add_right,
    b.sum_periodCell_comp_add b (hε.siteEnergy p).periodic z]

/-- Reversing all the charges does not change the energy per site. -/
@[simp]
theorem ionicEnergy_neg (b : Basis ι ℤ Λ) (N : ℕ) (p : ℝ → ℝ) (ε : Λ → ℝ) :
    ionicEnergy b N p (-ε) = ionicEnergy b N p ε := by
  simp [ionicEnergy_def]

/-- The energy per site depends only on the values of the interaction on `(0, ∞)`. -/
theorem ionicEnergy_congr (h : Set.EqOn p q (Set.Ioi 0)) (b : Basis ι ℤ Λ) (N : ℕ) (ε : Λ → ℝ) :
    ionicEnergy b N p ε = ionicEnergy b N q ε := by
  simp only [ionicEnergy_def, siteEnergy_congr h]

/-- The energy per site is homogeneous in the interaction. -/
theorem ionicEnergy_const_mul (b : Basis ι ℤ Λ) (N : ℕ) (c : ℝ) (p : ℝ → ℝ) (ε : Λ → ℝ) :
    ionicEnergy b N (fun r ↦ c * p r) ε = c * ionicEnergy b N p ε := by
  simp only [ionicEnergy_def, siteEnergy_def, mul_left_comm _ c, tsum_mul_left, ← Finset.mul_sum]

/-- The energy per site is additive in the interaction, on absolutely summable interactions. -/
theorem ionicEnergy_add {b : Basis ι ℤ Λ}
    (hp : ∀ y ∈ b.periodCell N,
      Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * p (‖(x : Λ) - y‖ ^ 2))
    (hq : ∀ y ∈ b.periodCell N,
      Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * q (‖(x : Λ) - y‖ ^ 2)) :
    ionicEnergy b N (fun r ↦ p r + q r) ε = ionicEnergy b N p ε + ionicEnergy b N q ε := by
  rw [ionicEnergy_def, ionicEnergy_def, ionicEnergy_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  simp only [siteEnergy_def, mul_add]
  exact (hp y hy).tsum_add (hq y hy)

/-- For an admissible charge distribution, including the diagonal terms `x = y` in the sums adds
`p 0` to the energy per site. So the two energies have the same minimisers. -/
theorem IsAdmissibleCharge.inv_mul_sum_tsum_eq_ionicEnergy_add [NeZero N] {b : Basis ι ℤ Λ}
    (hε : IsAdmissibleCharge b N ε)
    (hp : ∀ y ∈ b.periodCell N,
      Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * p (‖(x : Λ) - y‖ ^ 2)) :
    ((N : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ y ∈ b.periodCell N, ∑' x, ε x * ε y * p (‖x - y‖ ^ 2) =
      ionicEnergy b N p ε + p 0 := by
  have key (y : Λ) (hy : y ∈ b.periodCell N) :
      ∑' x, ε x * ε y * p (‖x - y‖ ^ 2) = siteEnergy p ε y + ε y ^ 2 * p 0 := by
    have hs : Summable fun x ↦ ε x * ε y * p (‖x - y‖ ^ 2) :=
      ((Set.finite_singleton y).summable_compl_iff).mp (hp y hy)
    rw [siteEnergy_eq_sub_of_hasSum hs.hasSum, sub_add_cancel]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.sum_mul, hε.sum_sq_eq, mul_add,
    ← ionicEnergy_def, inv_mul_cancel_left₀ (pow_ne_zero _ (NeZero.ne _))]

section Laplace

variable {ν : Measure ℝ≥0}

private theorem integrable_term (hν : RepresentsLaplaceOnIoi ν p) {y : Λ} (c : ℝ)
    (x : {x : Λ // x ≠ y}) :
    Integrable (fun s : ℝ≥0 ↦ c * Real.exp (-(s * ‖(x : Λ) - y‖ ^ 2))) ν := by
  simpa only [mul_comm] using (hν.integrable (sq_norm_sub_pos x)).const_mul c

private theorem integral_term (hν : RepresentsLaplaceOnIoi ν p) {y : Λ} (c : ℝ)
    (x : {x : Λ // x ≠ y}) :
    ∫ s : ℝ≥0, c * Real.exp (-(s * ‖(x : Λ) - y‖ ^ 2)) ∂ν = c * p (‖(x : Λ) - y‖ ^ 2) := by
  rw [integral_const_mul, hν.eq_laplaceTransform (sq_norm_sub_pos x), laplaceTransform_apply]
  simp only [mul_comm]

private theorem summable_integral_norm_term (hν : RepresentsLaplaceOnIoi ν p) {y : Λ}
    (hp : Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * p (‖(x : Λ) - y‖ ^ 2)) :
    Summable fun x : {x : Λ // x ≠ y} ↦
      ∫ s : ℝ≥0, ‖ε x * ε y * Real.exp (-(s * ‖(x : Λ) - y‖ ^ 2))‖ ∂ν := by
  refine hp.norm.congr fun x ↦ ?_
  simp only [norm_mul (ε x * ε y), Real.norm_of_nonneg (Real.exp_nonneg _), integral_term hν,
    hν.eq_laplaceTransform (sq_norm_sub_pos x), Real.norm_of_nonneg (laplaceTransform_nonneg _ _)]

/-- If `ν` represents the interaction `p` as a Laplace transform on `(0, ∞)` and the site energies
for `p` converge absolutely, the Gaussian energies per site are `ν`-integrable. -/
theorem integrable_ionicEnergy (hν : RepresentsLaplaceOnIoi ν p) {b : Basis ι ℤ Λ}
    (hp : ∀ y ∈ b.periodCell N,
      Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * p (‖(x : Λ) - y‖ ^ 2)) :
    Integrable (fun s : ℝ≥0 ↦ ionicEnergy b N (fun r ↦ Real.exp (-(s * r))) ε) ν := by
  have : Countable Λ := b.equivFun.toEquiv.countable_iff.mpr inferInstance
  simp only [ionicEnergy_def, siteEnergy_def]
  exact (integrable_finsetSum _ fun y hy ↦ integrable_tsum_of_summable_integral_norm
    (fun x ↦ integrable_term hν _ x) (summable_integral_norm_term hν (hp y hy))).const_mul _

/-- **The energy per site is a mixture of Gaussian energies.** If `ν` represents the interaction `p`
as a Laplace transform on `(0, ∞)`, `p r = ∫ exp (-(s * r)) dν(s)`, and the site energies for `p`
converge absolutely, then the energy per site for `p` is the integral over `ν` of the energies per
site for the Gaussian interactions `r ↦ exp (-(s * r))`. -/
theorem ionicEnergy_eq_integral (hν : RepresentsLaplaceOnIoi ν p) {b : Basis ι ℤ Λ}
    (hp : ∀ y ∈ b.periodCell N,
      Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * p (‖(x : Λ) - y‖ ^ 2)) :
    ionicEnergy b N p ε = ∫ s, ionicEnergy b N (fun r ↦ Real.exp (-(s * r))) ε ∂ν := by
  have : Countable Λ := b.equivFun.toEquiv.countable_iff.mpr inferInstance
  simp only [ionicEnergy_def, siteEnergy_def]
  rw [integral_const_mul, integral_finsetSum _ fun y hy ↦ integrable_tsum_of_summable_integral_norm
    (fun x ↦ integrable_term hν _ x) (summable_integral_norm_term hν (hp y hy))]
  congr 1
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [← integral_tsum_of_summable_integral_norm (fun x ↦ integrable_term hν _ x)
    (summable_integral_norm_term hν (hp y hy))]
  simp only [integral_term hν]

/-- For a completely monotone interaction on `(0, ∞)` a single measure `ν` expresses all the
absolutely convergent energies per site, for all periods, as mixtures of Gaussian energies. This is
`TauCeti.ionicEnergy_eq_integral` for the measure given by Bernstein's theorem. -/
theorem exists_forall_ionicEnergy_eq_integral (hp : IsCompletelyMonotoneOnIoi p)
    (b : Basis ι ℤ Λ) :
    ∃ ν : Measure ℝ≥0, RepresentsLaplaceOnIoi ν p ∧ ∀ (N : ℕ) (ε : Λ → ℝ),
      (∀ y ∈ b.periodCell N,
        Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * p (‖(x : Λ) - y‖ ^ 2)) →
      ionicEnergy b N p ε = ∫ s, ionicEnergy b N (fun r ↦ Real.exp (-(s * r))) ε ∂ν := by
  obtain ⟨ν, hν⟩ := exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi hp
  exact ⟨ν, hν, fun _ _ ↦ ionicEnergy_eq_integral hν⟩

omit [Fintype ι] in
/-- If `ν` represents the interaction `p` on `(0, ∞)` and the site energy of an `N`-periodic charge
distribution converges absolutely at a site with nonzero charge, then `ν` has no atom at `0`:
otherwise `p` is bounded below by a positive constant. -/
theorem measure_singleton_zero_eq_zero_of_summable [Nonempty ι] [NeZero N]
    (hν : RepresentsLaplaceOnIoi ν p) (b : Basis ι ℤ Λ) (hε : IsPeriodicCharge N ε) {y : Λ}
    (hy : ε y ≠ 0)
    (hp : Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * p (‖(x : Λ) - y‖ ^ 2)) :
    ν {0} = 0 := by
  -- The interaction is bounded below by the mass of the atom at `0`.
  have hle {r : ℝ} (hr : 0 < r) : ν.real {0} ≤ p r := by
    rw [hν.eq_laplaceTransform hr, laplaceTransform_apply]
    have h := setIntegral_le_integral (s := {0}) (hν.integrable hr)
      (.of_forall fun s ↦ (Real.exp_pos _).le)
    rwa [integral_singleton, NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, smul_eq_mul,
      mul_one] at h
  have hfin : ν {0} < ∞ := by
    have h := (hν.integrable one_pos).integrableOn (s := {0})
    rw [integrableOn_singleton_iff] at h
    exact h.resolve_left (eNorm_ne_zero.mpr (Real.exp_ne_zero _))
  -- So the interactions of `y` with the sites `y + N • (k + 1) • b i` are bounded below.
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hrepr (k : ℕ) : b.repr (N • (k + 1) • b i) i = N * (k + 1) := by
    simp [mul_add]
  have hne (k : ℕ) : y + N • (k + 1) • b i ≠ y := fun h ↦ by
    have := hrepr k
    rw [add_eq_left.mp h] at this
    simp [NeZero.ne N] at this
    omega
  let e (k : ℕ) : {x : Λ // x ≠ y} := ⟨y + N • (k + 1) • b i, hne k⟩
  have he : Function.Injective e := fun k l h ↦ by
    have := hrepr k
    rw [add_left_cancel (congrArg Subtype.val h), hrepr] at this
    simpa [NeZero.ne N, eq_comm] using this
  have hs : Summable fun _ : ℕ ↦ ε y * ε y * ν.real {0} := by
    refine (hp.comp_injective he).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (mul_self_nonneg _) measureReal_nonneg) fun k ↦ ?_
    simp only [Function.comp_apply, e, (hε.periodic _) y]
    exact mul_le_mul_of_nonneg_left (hle (sq_norm_sub_pos (e k))) (mul_self_nonneg _)
  have h0 := (mul_eq_zero.mp ((summable_const_iff _).mp hs)).resolve_left (mul_self_ne_zero.mpr hy)
  exact (measureReal_eq_zero_iff hfin.ne).mp h0

end Laplace

/-- On a discrete subgroup of a finite-dimensional space, the site energies of a periodic charge
distribution converge absolutely for the Gaussian interactions `r ↦ exp (-(t * r))`, `t > 0`. -/
theorem IsPeriodicCharge.summable_mul_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [NeZero N] {ε : L → ℝ}
    (hε : IsPeriodicCharge N ε) {t : ℝ} (ht : 0 < t) (y : L) :
    Summable fun x : {x : L // x ≠ y} ↦ ε x * ε y * Real.exp (-(t * ‖(x : L) - y‖ ^ 2)) := by
  obtain ⟨C, hC⟩ := (hε.finite_range.image abs).bddAbove
  have hC (x : L) : |ε x| ≤ C := hC ⟨_, ⟨x, rfl⟩, rfl⟩
  have hs := (ZLattice.summable_exp_neg_mul_norm_add_sq L ht (-(y : E))).mul_left (C * |ε y|)
  refine Summable.subtype (f := fun x : L ↦ ε x * ε y * Real.exp (-(t * ‖x - y‖ ^ 2)))
    (hs.of_norm_bounded fun x ↦ ?_) _
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), neg_add_eq_sub, neg_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _))
    (Real.exp_nonneg _)

end TauCeti
