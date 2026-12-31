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
import TauCeti.MeasureTheory.Integral.Bochner.Markov
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The energy per site of an ionic crystal

Let `L` be a lattice, `ε` an `N`-periodic charge distribution on it and `p` an interaction, a
function of the squared distance. The energy per site is the average over the sites `y` of a period
cell of the energies `∑_{x ≠ y} ε x * ε y * p (‖x - y‖²)`. It is the same for all nonzero periods
of `ε` and for all bases. If `p` is a Laplace transform on `(0, ∞)`, as every completely
monotone interaction is, and the sums over `x ≠ y` converge absolutely at every site `y` of the
period cell, the energy is a mixture of the energies for the Gaussian interactions. Born's problem
asks for its minimum over all admissible charge distributions.

The definitions use only the norm of `L` and a finite `ℤ`-basis, so they are stated for a normed
additive commutative group `Λ`, which can be any lattice `L : Submodule ℤ E` in a normed space.

## Main definitions and statements

* `TauCeti.siteEnergy`, `Module.Basis.ionicEnergy`: the energy of a site, and the energy per site.
* `Module.Basis.ionicEnergy_mul_period`: passing from the period `N` of a charge distribution to a
  multiple `k * N` with `k ≠ 0` does not change its energy per site. For an `N`-periodic charge
  distribution, independence of the basis and of the set of representatives are
  `Module.Basis.ionicEnergy_eq_of_basis` and `Module.Basis.ionicEnergy_eq_sum_of_bijOn`.
* `Module.Basis.ionicEnergy_comp_add_right`, `Module.Basis.ionicEnergy_neg`: invariance under
  translations, for an `N`-periodic charge distribution, and under reversal of the charges.
  By `Module.Basis.ionicEnergy_smul`, multiplying the charges by `c` multiplies the energy by
  `c ^ 2`.
* `Module.Basis.inv_mul_sum_tsum_eq_ionicEnergy_add`: if the site energies converge absolutely,
  including the diagonal terms adds `p 0` times the mean of `ε²` over the period cell. This is `p 0`
  for a nonzero period and normalised charges (`∑ ε² = N ^ d`), by
  `Module.Basis.inv_mul_sum_tsum_eq_ionicEnergy_add_of_sum_sq_eq`.
* `Module.Basis.ionicEnergy_eq_integral`: if the site energies converge absolutely, the energy for a
  Laplace transform is the mixture of the Gaussian energies. The same for a single site is
  `TauCeti.RepresentsLaplaceOnIoi.siteEnergy_eq_integral`.
* `TauCeti.RepresentsLaplaceOnIoi.measure_singleton_zero_eq_zero_of_summable`: in positive rank and
  for a nonzero period, absolute convergence of the site energy at a site with nonzero charge
  excludes an atom of the representing measure at `0`.
* `TauCeti.IsPeriodicCharge.summable_mul_exp`: for a nonzero period, the Gaussian energies on a
  discrete lattice in a finite-dimensional space converge absolutely. For any bounded charge
  distribution this is `TauCeti.summable_mul_exp_of_abs_le`.

## References

* L. Bétermin, M. Faulhuber, S. Steinerberger, *A variational principle for Gaussian lattice sums*,
  Forum Math. Pi 14 (2026), arXiv:2110.06008v2, Appendix A.4.
-/

public section

open MeasureTheory Module
open scoped NNReal

namespace TauCeti

variable {Λ : Type*} [NormedAddCommGroup Λ] {N : ℕ} {p q : ℝ → ℝ} {ε : Λ → ℝ}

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

/-- The site energies of a translate of `ε` are the translates of the site energies of `ε`. -/
theorem siteEnergy_comp_add_right (p : ℝ → ℝ) (ε : Λ → ℝ) (z y : Λ) :
    siteEnergy p (fun x ↦ ε (x + z)) y = siteEnergy p ε (y + z) := by
  rw [siteEnergy_def, siteEnergy_def]
  let e : {x // x ≠ y} ≃ {x // x ≠ y + z} := (Equiv.addRight z).subtypeEquiv fun x ↦ by simp
  rw [← e.tsum_eq]
  simp [e]

/-- Multiplying all the charges by `c` multiplies the site energies by `c ^ 2`. -/
theorem siteEnergy_smul (c : ℝ) (p : ℝ → ℝ) (ε : Λ → ℝ) (y : Λ) :
    siteEnergy p (c • ε) y = c ^ 2 * siteEnergy p ε y := by
  simp only [siteEnergy_def, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left]
  exact tsum_congr fun x ↦ by ring

/-- Reversing all the charges does not change the site energies. -/
@[simp]
theorem siteEnergy_neg (p : ℝ → ℝ) (ε : Λ → ℝ) (y : Λ) :
    siteEnergy p (-ε) y = siteEnergy p ε y := by
  simpa using siteEnergy_smul (-1) p ε y

/-- The site energies depend only on the values of the interaction on `(0, ∞)`. -/
theorem _root_.Set.EqOn.siteEnergy_eq (h : Set.EqOn p q (Set.Ioi 0)) (ε : Λ → ℝ) (y : Λ) :
    siteEnergy p ε y = siteEnergy q ε y := by
  rw [siteEnergy_def, siteEnergy_def]
  exact tsum_congr fun x ↦ by rw [h (pow_pos (norm_sub_pos_iff.mpr x.property) 2)]

/-- The site energies are homogeneous in the interaction. -/
theorem siteEnergy_const_mul (c : ℝ) (p : ℝ → ℝ) (ε : Λ → ℝ) (y : Λ) :
    siteEnergy (fun r ↦ c * p r) ε y = c * siteEnergy p ε y := by
  simp only [siteEnergy_def, mul_left_comm _ c, tsum_mul_left]

/-- The site energies are additive in the interaction, on absolutely summable interactions. -/
theorem _root_.Summable.siteEnergy_add {y : Λ}
    (hp : Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * p (‖(x : Λ) - y‖ ^ 2))
    (hq : Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * q (‖(x : Λ) - y‖ ^ 2)) :
    siteEnergy (fun r ↦ p r + q r) ε y = siteEnergy p ε y + siteEnergy q ε y := by
  simp only [siteEnergy_def, mul_add]
  exact hp.tsum_add hq

/-- If the sum over all sites, `y` included, converges, the site energy at `y` is its value minus
the diagonal term `ε y ^ 2 * p 0`. -/
theorem _root_.HasSum.siteEnergy_eq_sub {y : Λ} {s : ℝ}
    (h : HasSum (fun x ↦ ε x * ε y * p (‖x - y‖ ^ 2)) s) :
    siteEnergy p ε y = s - ε y ^ 2 * p 0 := by
  have h₀ := hasSum_singleton y fun x ↦ ε x * ε y * p (‖x - y‖ ^ 2)
  simp only [Set.domRestrict_eq, sub_self, norm_zero, zero_pow two_ne_zero, ← sq (ε y)] at h₀
  -- The elements of `{y}ᶜ` are by definition the `x` with `x ≠ y`.
  exact (siteEnergy_def p ε y).trans (h₀.hasSum_iff_compl.mp h).tsum_eq

/-- The site energies of an `N`-periodic charge distribution are `N`-periodic. -/
theorem IsPeriodicCharge.siteEnergy (h : IsPeriodicCharge N ε) (p : ℝ → ℝ) :
    IsPeriodicCharge N (TauCeti.siteEnergy p ε) := isPeriodicCharge_iff.mpr fun z y ↦ by
  rw [← siteEnergy_comp_add_right, (h.periodic z).funext]

section Laplace

variable {ν : Measure ℝ≥0} {y : Λ}

private theorem integrable_term (hν : RepresentsLaplaceOnIoi ν p) (c : ℝ)
    (x : {x : Λ // x ≠ y}) :
    Integrable (fun s : ℝ≥0 ↦ c * Real.exp (-(s * ‖(x : Λ) - y‖ ^ 2))) ν := by
  simpa only [mul_comm] using
    (hν.integrable (pow_pos (norm_sub_pos_iff.mpr x.property) 2)).const_mul c

private theorem integral_term (hν : RepresentsLaplaceOnIoi ν p) (c : ℝ)
    (x : {x : Λ // x ≠ y}) :
    ∫ s : ℝ≥0, c * Real.exp (-(s * ‖(x : Λ) - y‖ ^ 2)) ∂ν = c * p (‖(x : Λ) - y‖ ^ 2) := by
  rw [integral_const_mul, hν.eq_laplaceTransform (pow_pos (norm_sub_pos_iff.mpr x.property) 2),
    laplaceTransform_apply]
  simp only [mul_comm]

private theorem summable_integral_norm_term (hν : RepresentsLaplaceOnIoi ν p)
    (hp : Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * p (‖(x : Λ) - y‖ ^ 2)) :
    Summable fun x : {x : Λ // x ≠ y} ↦
      ∫ s : ℝ≥0, ‖ε x * ε y * Real.exp (-(s * ‖(x : Λ) - y‖ ^ 2))‖ ∂ν := by
  refine hp.norm.congr fun x ↦ ?_
  simp only [norm_mul (ε x * ε y), Real.norm_of_nonneg (Real.exp_nonneg _), integral_term hν,
    hν.eq_laplaceTransform (pow_pos (norm_sub_pos_iff.mpr x.property) 2),
    Real.norm_of_nonneg (laplaceTransform_nonneg _ _)]

private theorem siteEnergy_eq_tsum_support (q : ℝ → ℝ) :
    siteEnergy q ε y = ∑' x : Function.support fun x : {x : Λ // x ≠ y} ↦ ε x * ε y,
      ε x * ε y * q (‖(x : Λ) - y‖ ^ 2) := by
  rw [siteEnergy_def]
  exact (tsum_subtype_eq_of_support_subset
    (f := fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * q (‖(x : Λ) - y‖ ^ 2)) fun x hx ↦
      left_ne_zero_of_mul (Function.mem_support.mp hx)).symm

/-- If the site energy at `y` converges absolutely for the transform of a nonzero measure, which is
positive on `(0, ∞)`, only countably many sites interact with `y`. -/
private theorem countable_support_of_summable [NeZero ν] (hν : RepresentsLaplaceOnIoi ν p)
    (hp : Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * p (‖(x : Λ) - y‖ ^ 2)) :
    (Function.support fun x : {x : Λ // x ≠ y} ↦ ε x * ε y).Countable := by
  refine hp.countable_support.mono fun x hx ↦ mul_ne_zero hx ?_
  have hr := pow_pos (norm_sub_pos_iff.mpr x.property) 2
  rw [hν.eq_laplaceTransform hr, laplaceTransform_apply]
  exact (integral_exp_pos (hν.integrable hr)).ne'

/-- If `ν` represents the interaction `p` as a Laplace transform on `(0, ∞)` and the site energy at
`y` for `p` converges absolutely, the Gaussian site energies at `y` are `ν`-integrable. -/
theorem RepresentsLaplaceOnIoi.integrable_siteEnergy (hν : RepresentsLaplaceOnIoi ν p)
    (hp : Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * p (‖(x : Λ) - y‖ ^ 2)) :
    Integrable (fun s : ℝ≥0 ↦ siteEnergy (fun r ↦ Real.exp (-(s * r))) ε y) ν := by
  rcases eq_zero_or_neZero ν with rfl | _
  · exact integrable_zero_measure
  have := (countable_support_of_summable hν hp).to_subtype
  simp only [siteEnergy_eq_tsum_support]
  exact integrable_tsum_of_summable_integral_norm (fun x ↦ integrable_term hν _ x.val)
    ((summable_integral_norm_term hν hp).subtype _)

/-- If `ν` represents the interaction `p` as a Laplace transform on `(0, ∞)` and the site energy at
`y` for `p` converges absolutely, it is the integral over `ν` of the site energies at `y` for the
Gaussian interactions `r ↦ exp (-(s * r))`. -/
theorem RepresentsLaplaceOnIoi.siteEnergy_eq_integral (hν : RepresentsLaplaceOnIoi ν p)
    (hp : Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * p (‖(x : Λ) - y‖ ^ 2)) :
    siteEnergy p ε y = ∫ s : ℝ≥0, siteEnergy (fun r ↦ Real.exp (-(s * r))) ε y ∂ν := by
  rcases eq_zero_or_neZero ν with rfl | _
  · have h₀ : Set.EqOn p 0 (Set.Ioi 0) := fun r hr ↦ by simp [hν.eq_laplaceTransform hr]
    simp [h₀.siteEnergy_eq, siteEnergy_def]
  have := (countable_support_of_summable hν hp).to_subtype
  simp only [siteEnergy_eq_tsum_support]
  refine .trans ?_ (integral_tsum_of_summable_integral_norm (fun x ↦ integrable_term hν _ x.val)
    ((summable_integral_norm_term hν hp).subtype _))
  simp only [integral_term hν]

end Laplace

/-- Let `Λ` be a nontrivial torsion-free group, for instance a lattice of positive rank, and let
`N ≠ 0`. If `ν` represents the interaction `p` on `(0, ∞)` and the site energy of an `N`-periodic
charge distribution converges absolutely at a site with nonzero charge, then `ν` has no atom at `0`:
otherwise `p` is bounded below by a positive constant. For a group with a `ℤ`-basis `b` the instance
`HasUniqueDiv Λ` is `Module.isTorsionFree_int_iff_hasUniqueDiv.mp b.isTorsionFree`. -/
theorem RepresentsLaplaceOnIoi.measure_singleton_zero_eq_zero_of_summable [Nontrivial Λ]
    [HasUniqueDiv Λ] [NeZero N] {ν : Measure ℝ≥0} (hν : RepresentsLaplaceOnIoi ν p)
    (hε : IsPeriodicCharge N ε) {y : Λ} (hy : ε y ≠ 0)
    (hp : Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * p (‖(x : Λ) - y‖ ^ 2)) :
    ν {0} = 0 := by
  have := hν.sigmaFinite
  -- The interaction is bounded below by the mass of the atom at `0`.
  have hle {r : ℝ} (hr : 0 < r) : ν.real {0} ≤ p r := by
    rw [hν.eq_laplaceTransform hr, laplaceTransform_apply]
    simpa using measureReal_singleton_mul_le_integral (.of_forall fun s ↦ (Real.exp_pos _).le)
      (hν.integrable hr) 0
  -- So the interactions of `y` with the sites `y + N • (k + 1) • z` are bounded below.
  obtain ⟨z, hz⟩ := exists_ne (0 : Λ)
  let e (k : ℕ) : {x : Λ // x ≠ y} := ⟨y + N • (k + 1) • z, by simp [NeZero.ne N, hz]⟩
  have he : Function.Injective e := fun k l h ↦
    Nat.succ_injective <| IsAddTorsionFree.nsmul_left_injective hz <|
      nsmul_right_injective (NeZero.ne N) <| add_left_cancel (congrArg Subtype.val h)
  have hs : Summable fun _ : ℕ ↦ ε y * ε y * ν.real {0} := by
    refine (hp.comp_injective he).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (mul_self_nonneg _) measureReal_nonneg) fun k ↦ ?_
    simp only [Function.comp_apply, e, (hε.periodic _) y]
    exact mul_le_mul_of_nonneg_left (hle (pow_pos (norm_sub_pos_iff.mpr (e k).property) 2))
      (mul_self_nonneg _)
  have h0 := (mul_eq_zero.mp ((summable_const_iff _).mp hs)).resolve_left (mul_self_ne_zero.mpr hy)
  exact (measureReal_eq_zero_iff measure_singleton_lt_top.ne).mp h0

/-- On a discrete subgroup of a finite-dimensional space, the site energies of a bounded charge
distribution converge absolutely for the Gaussian interactions `r ↦ exp (-(t * r))`, `t > 0`. -/
theorem summable_mul_exp_of_abs_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] {ε : L → ℝ} {C : ℝ}
    (hC : ∀ x, |ε x| ≤ C) {t : ℝ} (ht : 0 < t) (y : L) :
    Summable fun x : {x : L // x ≠ y} ↦ ε x * ε y * Real.exp (-(t * ‖(x : L) - y‖ ^ 2)) := by
  have hs := (ZLattice.summable_exp_neg_mul_norm_add_sq L ht (-(y : E))).mul_of_abs_le hC
  refine ((hs.mul_right (ε y)).subtype _).congr fun x ↦ ?_
  rw [Function.comp_apply, ← Submodule.norm_coe, Submodule.coe_sub, neg_add_eq_sub, neg_mul]
  ring

/-- On a discrete subgroup of a finite-dimensional space, the site energies of a charge
distribution with a nonzero period converge absolutely for the Gaussian interactions
`r ↦ exp (-(t * r))`, `t > 0`. -/
theorem IsPeriodicCharge.summable_mul_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [NeZero N] {ε : L → ℝ}
    (hε : IsPeriodicCharge N ε) {t : ℝ} (ht : 0 < t) (y : L) :
    Summable fun x : {x : L // x ≠ y} ↦ ε x * ε y * Real.exp (-(t * ‖(x : L) - y‖ ^ 2)) := by
  obtain ⟨C, hC⟩ := (hε.finite_range.image abs).bddAbove
  exact summable_mul_exp_of_abs_le (fun x ↦ hC ⟨_, ⟨x, rfl⟩, rfl⟩) ht y

end TauCeti

namespace Module.Basis

open TauCeti

variable {Λ ι ι' : Type*} [NormedAddCommGroup Λ] [Fintype ι] [Fintype ι'] {N : ℕ} {p q : ℝ → ℝ}
  {ε : Λ → ℝ}

/-- The energy per site `N ^ (-d) * ∑_{y ∈ K_N} ∑_{x ≠ y} ε x * ε y * p (‖x - y‖²)` of an
`N`-periodic charge distribution `ε`, for the interaction `p` of the squared distance. Here `K_N`
is the period cell with side `N` of the basis `b` and `d` is the rank. The inner sums are the site
energies `TauCeti.siteEnergy`. -/
noncomputable def ionicEnergy (b : Basis ι ℤ Λ) (N : ℕ) (p : ℝ → ℝ) (ε : Λ → ℝ) : ℝ :=
  ((N : ℝ) ^ Fintype.card ι)⁻¹ * ∑ y ∈ b.periodCell N, siteEnergy p ε y

/-- The defining formula of the energy per site. -/
theorem ionicEnergy_def (b : Basis ι ℤ Λ) (N : ℕ) (p : ℝ → ℝ) (ε : Λ → ℝ) :
    b.ionicEnergy N p ε =
      ((N : ℝ) ^ Fintype.card ι)⁻¹ * ∑ y ∈ b.periodCell N, siteEnergy p ε y := by
  rw [ionicEnergy]

/-- **The energy per site does not depend on the period**: for `k ≠ 0` an `N`-periodic charge
distribution has the same energy per site when it is viewed as `k * N`-periodic. No convergence is
needed. -/
theorem ionicEnergy_mul_period (b : Basis ι ℤ Λ) {k : ℕ} (hk : k ≠ 0) (p : ℝ → ℝ)
    (hε : IsPeriodicCharge N ε) : b.ionicEnergy (k * N) p ε = b.ionicEnergy N p ε := by
  rw [ionicEnergy_def, ionicEnergy_def,
    b.sum_periodCell_mul k (hε.siteEnergy p).periodic, nsmul_eq_mul]
  push_cast
  rw [mul_pow, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (by positivity)]

/-- In the energy per site of an `N`-periodic charge distribution the period cell can be replaced by
any set of representatives of the lattice modulo `N`. -/
theorem ionicEnergy_eq_sum_of_bijOn (b : Basis ι ℤ Λ) (p : ℝ → ℝ)
    (hε : IsPeriodicCharge N ε) {s : Finset Λ}
    (hs : Set.BijOn (ModN.mkQ N) (s : Set Λ) Set.univ) :
    b.ionicEnergy N p ε = ((N : ℝ) ^ Fintype.card ι)⁻¹ * ∑ y ∈ s, siteEnergy p ε y := by
  rw [ionicEnergy_def, b.sum_periodCell_eq_sum_of_bijOn (hε.siteEnergy p).periodic hs]

/-- The energy per site of an `N`-periodic charge distribution does not depend on the basis of the
lattice. -/
theorem ionicEnergy_eq_of_basis (b : Basis ι ℤ Λ) (b' : Basis ι' ℤ Λ) (p : ℝ → ℝ)
    (hε : IsPeriodicCharge N ε) : b.ionicEnergy N p ε = b'.ionicEnergy N p ε := by
  have := b.sum_periodCell_comp_add b' (hε.siteEnergy p).periodic 0
  simp only [add_zero] at this
  rw [ionicEnergy_def, ionicEnergy_def, this, Fintype.card_congr (b.indexEquiv b')]

/-- An `N`-periodic charge distribution and its translates have the same energy per site. -/
theorem ionicEnergy_comp_add_right (b : Basis ι ℤ Λ) (p : ℝ → ℝ) (hε : IsPeriodicCharge N ε)
    (z : Λ) : b.ionicEnergy N p (fun x ↦ ε (x + z)) = b.ionicEnergy N p ε := by
  simp only [ionicEnergy_def, siteEnergy_comp_add_right,
    b.sum_periodCell_comp_add b (hε.siteEnergy p).periodic z]

/-- Multiplying all the charges by `c` multiplies the energy per site by `c ^ 2`. -/
theorem ionicEnergy_smul (b : Basis ι ℤ Λ) (N : ℕ) (c : ℝ) (p : ℝ → ℝ) (ε : Λ → ℝ) :
    b.ionicEnergy N p (c • ε) = c ^ 2 * b.ionicEnergy N p ε := by
  simp only [ionicEnergy_def, siteEnergy_smul, ← Finset.mul_sum, mul_left_comm _ (c ^ 2)]

/-- Reversing all the charges does not change the energy per site. -/
@[simp]
theorem ionicEnergy_neg (b : Basis ι ℤ Λ) (N : ℕ) (p : ℝ → ℝ) (ε : Λ → ℝ) :
    b.ionicEnergy N p (-ε) = b.ionicEnergy N p ε := by
  simpa using b.ionicEnergy_smul N (-1) p ε

/-- The energy per site depends only on the values of the interaction on `(0, ∞)`. -/
theorem ionicEnergy_congr (b : Basis ι ℤ Λ) (N : ℕ) (h : Set.EqOn p q (Set.Ioi 0)) (ε : Λ → ℝ) :
    b.ionicEnergy N p ε = b.ionicEnergy N q ε := by
  simp only [ionicEnergy_def, h.siteEnergy_eq]

/-- The energy per site is homogeneous in the interaction. -/
theorem ionicEnergy_const_mul (b : Basis ι ℤ Λ) (N : ℕ) (c : ℝ) (p : ℝ → ℝ) (ε : Λ → ℝ) :
    b.ionicEnergy N (fun r ↦ c * p r) ε = c * b.ionicEnergy N p ε := by
  simp only [ionicEnergy_def, siteEnergy_const_mul, mul_left_comm _ c, ← Finset.mul_sum]

/-- The energy per site is additive in the interaction, on absolutely summable interactions. -/
theorem ionicEnergy_add (b : Basis ι ℤ Λ)
    (hp : ∀ y ∈ b.periodCell N,
      Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * p (‖(x : Λ) - y‖ ^ 2))
    (hq : ∀ y ∈ b.periodCell N,
      Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * q (‖(x : Λ) - y‖ ^ 2)) :
    b.ionicEnergy N (fun r ↦ p r + q r) ε = b.ionicEnergy N p ε + b.ionicEnergy N q ε := by
  rw [ionicEnergy_def, ionicEnergy_def, ionicEnergy_def, ← mul_add, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun y hy ↦ (hp y hy).siteEnergy_add (hq y hy)]

/-- If the site energies converge absolutely, including the diagonal terms `x = y` in the sums adds
`N ^ (-d) * (∑ ε²) * p 0` to the energy per site, the sum running over the period cell. -/
theorem inv_mul_sum_tsum_eq_ionicEnergy_add (b : Basis ι ℤ Λ)
    (hp : ∀ y ∈ b.periodCell N,
      Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * p (‖(x : Λ) - y‖ ^ 2)) :
    ((N : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ y ∈ b.periodCell N, ∑' x, ε x * ε y * p (‖x - y‖ ^ 2) =
      b.ionicEnergy N p ε +
        ((N : ℝ) ^ Fintype.card ι)⁻¹ * (∑ y ∈ b.periodCell N, ε y ^ 2) * p 0 := by
  have key (y : Λ) (hy : y ∈ b.periodCell N) :
      ∑' x, ε x * ε y * p (‖x - y‖ ^ 2) = siteEnergy p ε y + ε y ^ 2 * p 0 := by
    -- The elements of `{y}ᶜ` are by definition the `x` with `x ≠ y`.
    have hs : Summable fun x ↦ ε x * ε y * p (‖x - y‖ ^ 2) :=
      ((Set.finite_singleton y).summable_compl_iff).mp (hp y hy)
    rw [hs.hasSum.siteEnergy_eq_sub, sub_add_cancel]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.sum_mul, mul_add,
    ← ionicEnergy_def, mul_assoc]

/-- For `N ≠ 0` and a charge distribution with `∑ ε² = N ^ d` over the period cell whose site
energies converge absolutely, including the diagonal terms `x = y` in the sums adds `p 0` to the
energy per site. The first hypothesis holds for admissible charge distributions, by
`Module.Basis.IsAdmissibleCharge.sum_sq_eq`. -/
theorem inv_mul_sum_tsum_eq_ionicEnergy_add_of_sum_sq_eq [NeZero N] (b : Basis ι ℤ Λ)
    (hε : ∑ y ∈ b.periodCell N, ε y ^ 2 = (N : ℝ) ^ Fintype.card ι)
    (hp : ∀ y ∈ b.periodCell N,
      Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * p (‖(x : Λ) - y‖ ^ 2)) :
    ((N : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ y ∈ b.periodCell N, ∑' x, ε x * ε y * p (‖x - y‖ ^ 2) =
      b.ionicEnergy N p ε + p 0 := by
  rw [b.inv_mul_sum_tsum_eq_ionicEnergy_add hp, hε,
    inv_mul_cancel₀ (pow_ne_zero _ (NeZero.ne _)), one_mul]

section Laplace

variable {ν : Measure ℝ≥0}

/-- If `ν` represents the interaction `p` as a Laplace transform on `(0, ∞)` and the site energies
for `p` converge absolutely, the Gaussian energies per site are `ν`-integrable. -/
theorem integrable_ionicEnergy (b : Basis ι ℤ Λ) (hν : RepresentsLaplaceOnIoi ν p)
    (hp : ∀ y ∈ b.periodCell N,
      Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * p (‖(x : Λ) - y‖ ^ 2)) :
    Integrable (fun s : ℝ≥0 ↦ b.ionicEnergy N (fun r ↦ Real.exp (-(s * r))) ε) ν := by
  simp only [ionicEnergy_def]
  exact (integrable_finsetSum _ fun y hy ↦ hν.integrable_siteEnergy (hp y hy)).const_mul _

/-- **The energy per site is a mixture of Gaussian energies.** If `ν` represents the interaction `p`
as a Laplace transform on `(0, ∞)`, `p r = ∫ exp (-(s * r)) dν(s)`, and the site energies for `p`
converge absolutely, then the energy per site for `p` is the integral over `ν` of the energies per
site for the Gaussian interactions `r ↦ exp (-(s * r))`. -/
theorem ionicEnergy_eq_integral (b : Basis ι ℤ Λ) (hν : RepresentsLaplaceOnIoi ν p)
    (hp : ∀ y ∈ b.periodCell N,
      Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * p (‖(x : Λ) - y‖ ^ 2)) :
    b.ionicEnergy N p ε = ∫ s, b.ionicEnergy N (fun r ↦ Real.exp (-(s * r))) ε ∂ν := by
  simp only [ionicEnergy_def]
  rw [integral_const_mul, integral_finsetSum _ fun y hy ↦ hν.integrable_siteEnergy (hp y hy),
    Finset.sum_congr rfl fun y hy ↦ hν.siteEnergy_eq_integral (hp y hy)]

/-- For a completely monotone interaction on `(0, ∞)` a single measure `ν` expresses all the
absolutely convergent energies per site, for all periods, as mixtures of Gaussian energies. This is
`Module.Basis.ionicEnergy_eq_integral` for the measure given by Bernstein's theorem. -/
theorem exists_forall_ionicEnergy_eq_integral (b : Basis ι ℤ Λ)
    (hp : IsCompletelyMonotoneOnIoi p) :
    ∃ ν : Measure ℝ≥0, RepresentsLaplaceOnIoi ν p ∧ ∀ (N : ℕ) (ε : Λ → ℝ),
      (∀ y ∈ b.periodCell N,
        Summable fun x : {x : Λ // x ≠ y} ↦ ε x * ε y * p (‖(x : Λ) - y‖ ^ 2)) →
      b.ionicEnergy N p ε = ∫ s, b.ionicEnergy N (fun r ↦ Real.exp (-(s * r))) ε ∂ν := by
  obtain ⟨ν, hν⟩ := exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi hp
  exact ⟨ν, hν, fun _ _ ↦ b.ionicEnergy_eq_integral hν⟩

end Laplace

end Module.Basis
