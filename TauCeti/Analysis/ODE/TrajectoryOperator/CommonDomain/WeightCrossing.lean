/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.ShiftPath
import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Shift
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.Analysis.Normed.Group.Basic

/-!
# The index of the trajectory operator as a weight crosses an eigenvalue, on a common domain

Let `ι : D →L[ℝ] H` be a compact operator from a Banach space into a real Hilbert space and
`B : D →L[ℝ] H` an operator symmetric through `ι`, such as the asymptotic operator `J₀ ∂ₜ + S` of
the Floer equation with `D = H¹` and `H = L²`. Multiplying by `exp w` conjugates the trajectory
operator `u ↦ (ι ∘ u)' + B u` on the weighted spaces `{u | exp w • u ∈ W^{1,2}}` to the
unweighted trajectory operator of the path of shifts `s ↦ B - w'(s) ι`, the operator studied
here; the conjugation itself is carried out in finite dimensions in
`TauCeti.Analysis.ODE.EnergyEstimate.Weighted`. When the slope `w'` tends to `c₋` at `-∞` and to
`c₊` at `∞`, with `B - c₋ ι` and `B - c₊ ι` invertible, the trajectory operator of the path of
shifts is Fredholm (`TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator_sub_smul`),
and this file computes its index:

`ind = N(c₊, c₋) - N(c₋, c₊)`,

where `N(x, y)` is the number of eigenvalues of the pencil `B x = c ι x` in the open interval
`(x, y)`, counted with multiplicity
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum`).
At most one of the two terms is nonzero. The index of a path of shifts is its spectral flow
(`eventually_index_familyDomainTrajectoryOperator_sub_smul_eq_domainSpectralFlow` in the namespace
`TauCeti.WeakDerivStep`), which counts the eigenvalues crossed by the slope
(`TauCeti.domainSpectralFlow_sub_smul_comp_eq_finsum_sub_finsum`); the slope approaches its limits
through intervals without eigenvalues, since the eigenvalues are isolated.

So the index only depends on the weight through the position of the limits of its slope relative
to the eigenvalues, and it changes only when one of them crosses an eigenvalue. A decay weight
`exp (δ |s|)` has slopes `c₊ = δ` and `c₋ = -δ`. Making it stronger moves `c₊` up, which decreases
the index by the number of eigenvalues crossed by `c₊`
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finsum_atTop`), and
moves `c₋` down, which decreases the index by the number of eigenvalues crossed by `c₋`
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finsum_atBot`),
counted with multiplicity. In particular, as the weight increases through one eigenvalue at either
end, the index decreases by its multiplicity. When the limits `c₋ < c₊` of the slope enclose a
single eigenvalue `c`, the index is minus its multiplicity
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_neg_finrank`); for
`c = 0` this is the index of a decay weight `e^(δ |s|)` at an end where `B` has a kernel, with `δ`
inside the gap between `0` and the other eigenvalues. This extends to a compactly embedded common
domain the finite-dimensional statement
`TauCeti.WeakDerivStep.index_trajectoryOperator_eq_add_finrank_pointSpectralSubspace_Ico`, where the
eigenvalues below a slope can be counted outright. For the Floer asymptotic operator, whose
eigenvalues accumulate at both `±∞`, the eigenvalues below a slope cannot be counted, and only
those between two slopes are.

**Families of operators.** The same jumps hold for the trajectory operator of `A(s) - λ(s) ι`, for
a family `A(s)` converging to `ι`-symmetric operators `B₋` and `B₊` at `-∞` and `∞` as in
`TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator`, such as the linearized Floer
operator along a trajectory between two orbits. If `λ'` has the same limit as `λ` at `-∞`, the
operators for `λ` and `λ'` differ, up to catenation
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_add`), by the path of shifts of `B₊`
from `c₊` to `c₊'`, whose index is computed above. So, in the namespace `TauCeti.WeakDerivStep`,
moving the limit of the slope at `∞` changes the index by the signed number of eigenvalues of `B₊`
crossed (`index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atTop`), and
likewise at `-∞` with the eigenvalues of `B₋`, provided `B₋ - B₊` is bounded through `ι`
(`index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atBot`). Passing
through an intermediate slope, which moves the limit at `∞` only, gives both ends at once
(`index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum`). In particular, as a
decay weight increases through one eigenvalue at either end, the index decreases by its
multiplicity (`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop`,
`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot`).

## Main results

In the namespace `TauCeti.WeakDerivStep`:

* `isFredholm_familyDomainTrajectoryOperator_sub_smul`: the trajectory operator of the path of
  shifts `B - λ(s) ι` is Fredholm.
* `index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum`: the index of the
  trajectory operator of the path of shifts `B - λ(s) ι` is the signed number of eigenvalues
  between the limits of `λ`.
* `index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finsum_atTop`,
  `index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finsum_atBot`: moving the limit of the
  slope outward at one end decreases the index by the number of eigenvalues crossed.
* `index_familyDomainTrajectoryOperator_sub_smul_eq_neg_finrank`: limits of the slope enclosing a
  single eigenvalue give the index minus its multiplicity.
* `index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atTop`,
  `index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atBot`: for a family
  `A(s) - λ(s) ι`, moving the limit of the slope at one end changes the index by the signed number
  of eigenvalues of the limit of `A` at that end crossed.
* `index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum`: the same with both
  limits of the slope moved.
* `index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop`,
  `index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot`: as a weight increases
  through a single eigenvalue at either end, the index of the family decreases by its
  multiplicity.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1--33, §4.
* R. B. Lockhart and R. C. McOwen, *Elliptic differential operators on noncompact manifolds*,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **12** (1985), 409–447 (the index on weighted spaces
  changes only at the exceptional weights, by the dimension of the crossed asymptotic
  eigenspace).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7** (1999), 143--229, §2 (exponential weights at the ends of Floer trajectories).
-/

public section

namespace TauCeti.WeakDerivStep

open ContinuousLinearMap Filter Function MeasureTheory Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι B : D →L[ℝ] H}

omit [CompleteSpace D] in
/-- An invertible shift `B - c ι` has trivial kernel: `c` is not an eigenvalue of the pencil. -/
private theorem ker_sub_smul_eq_bot {c : ℝ} (h : (B - c • ι).IsInvertible) :
    (B - c • ι).ker = ⊥ :=
  LinearMap.ker_eq_bot.2 h.injective

/-- If `λ` tends to `c` and `B - c ι` is invertible, then eventually every shift `B - c' ι` with
`c'` between `λ(s)` and `c` is invertible. -/
private theorem eventually_forall_mem_uIcc_isInvertible_sub_smul {l : Filter ℝ} {lam : ℝ → ℝ}
    {c : ℝ} (hlam : Tendsto lam l (𝓝 c)) (hc : (B - c • ι).IsInvertible) :
    ∀ᶠ s in l, ∀ c' ∈ uIcc (lam s) c, (B - c' • ι).IsInvertible := by
  have hcont : Continuous fun c' : ℝ ↦ B - c' • ι := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hcont.tendsto c).eventually hc.eventually_nhds)
  filter_upwards [Metric.tendsto_nhds.1 hlam ε hε] with s hs c' hc'
  refine hball (lt_of_le_of_lt ?_ hs)
  rw [Real.dist_eq, Real.dist_eq]
  exact abs_sub_left_of_mem_uIcc (uIcc_comm (lam s) c ▸ hc')

omit [CompleteSpace D] in
/-- If `X - Y` is bounded through `ι` with constant `C`, then so is the difference of shifts
`(X - a • ι) - (Y - b • ι)`, with constant `C + |b - a|`. -/
private theorem norm_sub_smul_sub_sub_smul_apply_le {X Y : D →L[ℝ] H} {C : ℝ}
    (h : ∀ x, ‖(X - Y) x‖ ≤ C * ‖ι x‖) (a b : ℝ) (x : D) :
    ‖((X - a • ι) - (Y - b • ι)) x‖ ≤ (C + |b - a|) * ‖ι x‖ := by
  rw [show ((X - a • ι) - (Y - b • ι)) x = (X - Y) x + (b - a) • ι x by
      simp only [sub_apply, smul_apply]; module, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (h x) (le_of_eq ?_))
  rw [norm_smul, Real.norm_eq_abs]

omit [CompleteSpace D] in
/-- The difference of two shifts `B - c • ι` and `B - c' • ι` is bounded through `ι`. -/
private theorem exists_norm_sub_smul_sub_sub_smul_apply_le (c c' : ℝ) :
    ∃ C, ∀ x, ‖((B - c • ι) - (B - c' • ι)) x‖ ≤ C * ‖ι x‖ :=
  ⟨_, norm_sub_smul_sub_sub_smul_apply_le (C := 0) (fun _ ↦ by simp) c c'⟩

omit [CompleteSpace D] in
/-- If `A(s)` differs from `B₊` on every bounded interval by an operator bounded through `ι`, then
for a continuous slope `λ` so does `A(s) - λ(s) • ι` from any shift `B₊ - c • ι`. -/
private theorem exists_forall_ae_norm_sub_smul_sub_sub_smul_apply_le {A : ℝ → D →L[ℝ] H}
    {Btop : D →L[ℝ] H}
    (hc : ∀ T, ∃ C, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ C * ‖ι x‖)
    {lam : ℝ → ℝ} (hlam : Continuous lam) (c T : ℝ) :
    ∃ C, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T →
      ∀ x, ‖((A s - lam s • ι) - (Btop - c • ι)) x‖ ≤ C * ‖ι x‖ := by
  obtain ⟨C, hC⟩ := hc T
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-T) T) hlam.continuousOn
  refine ⟨C + (K + |c|), ?_⟩
  filter_upwards [hC] with s hs hsT x
  have hlamK : |c - lam s| ≤ K + |c| := by
    have := Real.norm_eq_abs _ ▸ hK s (Ioo_subset_Icc_self hsT)
    linarith [abs_sub c (lam s)]
  refine (norm_sub_smul_sub_sub_smul_apply_le (hs hsT) (lam s) c x).trans ?_
  gcongr

omit [CompleteSpace D] in
/-- A path of shifts `B - λ(s) • ι` with `λ` continuous differs from any shift `B - c • ι` on every
bounded interval by an operator bounded through `ι`. -/
private theorem exists_forall_ae_norm_const_sub_smul_sub_sub_smul_apply_le {lam : ℝ → ℝ}
    (hlam : Continuous lam) (c T : ℝ) :
    ∃ C, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T →
      ∀ x, ‖((B - lam s • ι) - (B - c • ι)) x‖ ≤ C * ‖ι x‖ :=
  exists_forall_ae_norm_sub_smul_sub_sub_smul_apply_le (A := fun _ ↦ B)
    (fun _ ↦ ⟨0, .of_forall fun _ _ _ ↦ by simp⟩) hlam c T

omit [CompleteSpace D] in
/-- If `A(s) - λ(s) • ι` has an `L∞` class and `μ - λ` is continuous with limits at `±∞`, then
`A(s) - μ(s) • ι` has an `L∞` class. -/
private theorem exists_ae_eq_sub_smul {A : ℝ → D →L[ℝ] H} {lam mu : ℝ → ℝ}
    {AL : Lp (D →L[ℝ] H) ∞ μ₀} (hAL : AL =ᵐ[μ₀] fun s ↦ A s - lam s • ι)
    (hcont : Continuous fun s ↦ mu s - lam s)
    {a b : ℝ} (hbot : Tendsto (fun s ↦ mu s - lam s) atBot (𝓝 a))
    (htop : Tendsto (fun s ↦ mu s - lam s) atTop (𝓝 b)) :
    ∃ AL' : Lp (D →L[ℝ] H) ∞ μ₀, AL' =ᵐ[μ₀] fun s ↦ A s - mu s • ι := by
  have hcont' : Continuous fun s ↦ (mu s - lam s) • ι := hcont.smul continuous_const
  obtain ⟨K, hK⟩ := exists_forall_norm_le_of_tendsto hcont' (hbot.smul_const ι)
    (htop.smul_const ι)
  have hm := memLp_top_of_bound (μ := μ₀) hcont'.aestronglyMeasurable K (ae_of_all _ hK)
  refine ⟨AL - hm.toLp _, ?_⟩
  filter_upwards [Lp.coeFn_sub AL (hm.toLp _), hAL, hm.coeFn_toLp] with s h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, h₂, h₃, sub_smul]
  abel

omit [CompleteSpace D] in
/-- A path of shifts `B - μ(s) • ι` of a fixed operator, with `μ` continuous with limits at `±∞`,
has an `L∞` class. -/
private theorem exists_ae_eq_const_sub_smul (B : D →L[ℝ] H) {mu : ℝ → ℝ} (hmu : Continuous mu)
    {a b : ℝ} (hbot : Tendsto mu atBot (𝓝 a)) (htop : Tendsto mu atTop (𝓝 b)) :
    ∃ AL : Lp (D →L[ℝ] H) ∞ μ₀, AL =ᵐ[μ₀] fun s ↦ B - mu s • ι :=
  exists_ae_eq_sub_smul (A := fun _ ↦ B) (lam := fun _ ↦ 0)
    (AL := (memLp_top_const (μ := μ₀) B).toLp _)
    ((memLp_top_const (μ := μ₀) B).coeFn_toLp.mono fun s hs ↦ by rw [hs]; simp)
    (hmu.sub continuous_const) (hbot.sub_const 0) (htop.sub_const 0)

variable [CompleteSpace H]

/-- **The path of shifts of a symmetric operator is Fredholm.** Let `ι : D → H` be a compact
operator from a Banach space into a real Hilbert space and `B : D → H` an operator symmetric
through `ι`. Let `λ` be a continuous real function with limits `c₋` at `-∞` and `c₊` at `∞`, at
which the shifts `B - c₋ • ι` and `B - c₊ • ι` are invertible. Then
`u ↦ (ι ∘ u)' + (B - λ(s) • ι) u` from `L²(ℝ, D) ∩ W^{1,2}(ℝ, H)` to `L²(ℝ, H)` is Fredholm. -/
theorem isFredholm_familyDomainTrajectoryOperator_sub_smul (hι : IsCompactOperator ι)
    (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) {lam : ℝ → ℝ} (hlam : Continuous lam)
    {cbot ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    (hBbot : (B - cbot • ι).IsInvertible) (hBtop : (B - ctop • ι).IsInvertible)
    {AL : Lp (D →L[ℝ] H) ∞ μ₀} (hAL : AL =ᵐ[μ₀] fun s ↦ B - lam s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL).IsFredholm :=
  isFredholm_familyDomainTrajectoryOperator_of_forall_symm hι
    (fun s ↦ inner_sub_smul_apply_comm hSymm (lam s)) hBbot hBtop hAL
    (tendsto_const_nhds.sub (hbot.smul_const ι)) (tendsto_const_nhds.sub (htop.smul_const ι))
    (exists_forall_ae_norm_const_sub_smul_sub_sub_smul_apply_le hlam ctop)

/-- **The index of the trajectory operator of a path of shifts.** Let `ι : D → H` be a compact
operator from a Banach space into a real Hilbert space and `B : D → H` an operator symmetric
through `ι`. Let `λ` be a continuous real function with limits `c₋` at `-∞` and `c₊` at `∞`, at
which the shifts `B - c₋ • ι` and `B - c₊ • ι` are invertible. Then the index of
`u ↦ (ι ∘ u)' + (B - λ(s) • ι) u` from `L²(ℝ, D) ∩ W^{1,2}(ℝ, H)` to `L²(ℝ, H)` is the number of
eigenvalues of the pencil `B x = c • ι x` in `(c₊, c₋)` minus the number in `(c₋, c₊)`, counted
with multiplicity. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum
    (hι : IsCompactOperator ι) (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) {lam : ℝ → ℝ}
    (hlam : Continuous lam) {cbot ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot))
    (htop : Tendsto lam atTop (𝓝 ctop)) (hBbot : (B - cbot • ι).IsInvertible)
    (hBtop : (B - ctop • ι).IsInvertible) (AL : Lp (D →L[ℝ] H) ∞ μ₀)
    (hAL : AL =ᵐ[μ₀] fun s ↦ B - lam s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL).index =
      ∑ᶠ c ∈ Ioo ctop cbot, (finrank ℝ (B - c • ι).ker : ℤ) -
        ∑ᶠ c ∈ Ioo cbot ctop, (finrank ℝ (B - c • ι).ker : ℤ) := by
  -- For `a` far to the left and `b` far to the right, the index is the spectral flow from `a` to
  -- `b`, and no eigenvalue lies between `λ a` and `c₋` or between `λ b` and `c₊`.
  obtain ⟨⟨a, b⟩, hidx, ⟨ha, hb⟩, hab⟩ :=
    ((eventually_index_familyDomainTrajectoryOperator_sub_smul_eq_domainSpectralFlow hι hSymm
      hlam hbot htop hBbot hBtop AL hAL).and
      (((eventually_forall_mem_uIcc_isInvertible_sub_smul hbot hBbot).prod_mk
        (eventually_forall_mem_uIcc_isInvertible_sub_smul htop hBtop)).and
        ((eventually_le_atBot 0).prod_mk (eventually_ge_atTop 0)))).exists
  dsimp only at hidx hab ha hb
  have hla := ha (lam a) left_mem_uIcc
  have hlb := hb (lam b) left_mem_uIcc
  rw [hidx, domainSpectralFlow_sub_smul_comp_eq_finsum_sub_finsum hι hSymm (hab.1.trans hab.2)
    hlam.continuousOn hla hlb]
  -- There are no eigenvalues between `λ a` and `c₋` or between `λ b` and `c₊`.
  have hz {x y : ℝ} (h : ∀ c ∈ uIcc x y, (B - c • ι).IsInvertible) :
      ∑ᶠ c ∈ Ioo x y, (finrank ℝ (B - c • ι).ker : ℤ) = 0 ∧
        ∑ᶠ c ∈ Ioo y x, (finrank ℝ (B - c • ι).ker : ℤ) = 0 :=
    ⟨finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero fun c hc ↦
      ker_sub_smul_eq_bot (h c (Ioo_subset_Icc_self.trans Icc_subset_uIcc hc)),
    finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero fun c hc ↦
      ker_sub_smul_eq_bot (h c (Ioo_subset_Icc_self.trans Icc_subset_uIcc' hc))⟩
  -- The signed count from `λ a` to `λ b` splits at `c₋` and `c₊`.
  have h₁ := finsum_mem_Ioo_finrank_ker_sub_smul_sub_finsum_eq_add hι hBbot
    (ker_sub_smul_eq_bot hla) (ker_sub_smul_eq_bot hBbot) (ker_sub_smul_eq_bot hlb)
  have h₂ := finsum_mem_Ioo_finrank_ker_sub_smul_sub_finsum_eq_add hι hBbot
    (ker_sub_smul_eq_bot hBbot) (ker_sub_smul_eq_bot hBtop) (ker_sub_smul_eq_bot hlb)
  rw [(hz ha).1, (hz ha).2] at h₁
  rw [(hz hb).1, (hz hb).2] at h₂
  linarith

/-- **Crossing eigenvalues at `∞`.** Let `λ` and `λ'` be continuous slopes with the same limit
`c₋` at `-∞` and limits `c₊ ≤ c₊'` at `∞`, at which the shifts of `B` are invertible. Then the
index of the trajectory operator of `B - λ' ι` is that of `B - λ ι` minus the number of
eigenvalues of the pencil `B x = c • ι x` in `(c₊, c₊')`, counted with multiplicity: moving the
limit at `∞` upwards decreases the index by the multiplicity of each eigenvalue it crosses. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finsum_atTop
    (hι : IsCompactOperator ι) (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam') {cbot ctop ctop' : ℝ}
    (hbot : Tendsto lam atBot (𝓝 cbot)) (hbot' : Tendsto lam' atBot (𝓝 cbot))
    (htop : Tendsto lam atTop (𝓝 ctop)) (htop' : Tendsto lam' atTop (𝓝 ctop'))
    (hBbot : (B - cbot • ι).IsInvertible) (hBtop : (B - ctop • ι).IsInvertible)
    (hBtop' : (B - ctop' • ι).IsInvertible) (hle : ctop ≤ ctop') (AL AL' : Lp (D →L[ℝ] H) ∞ μ₀)
    (hAL : AL =ᵐ[μ₀] fun s ↦ B - lam s • ι) (hAL' : AL' =ᵐ[μ₀] fun s ↦ B - lam' s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (familyDomainTrajectoryOperator (p := 2) ι AL).index -
        ∑ᶠ c ∈ Ioo ctop ctop', (finrank ℝ (B - c • ι).ker : ℤ) := by
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum hι hSymm hlam' hbot'
      htop' hBbot hBtop' AL' hAL',
    index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum hι hSymm hlam hbot htop
      hBbot hBtop AL hAL,
    finsum_mem_Ioo_finrank_ker_sub_smul_sub_finsum_eq_add hι hBbot (ker_sub_smul_eq_bot hBbot)
      (ker_sub_smul_eq_bot hBtop) (ker_sub_smul_eq_bot hBtop'),
    Ioo_eq_empty_of_le hle, finsum_mem_empty]
  ring

/-- **Crossing eigenvalues at `-∞`.** Let `λ` and `λ'` be continuous slopes with limits
`c₋' ≤ c₋` at `-∞` and the same limit `c₊` at `∞`, at which the shifts of `B` are invertible.
Then the index of the trajectory operator of `B - λ' ι` is that of `B - λ ι` minus the number of
eigenvalues of the pencil `B x = c • ι x` in `(c₋', c₋)`, counted with multiplicity: moving the
limit at `-∞` downwards decreases the index by the multiplicity of each eigenvalue it crosses. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finsum_atBot
    (hι : IsCompactOperator ι) (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam') {cbot cbot' ctop : ℝ}
    (hbot : Tendsto lam atBot (𝓝 cbot)) (hbot' : Tendsto lam' atBot (𝓝 cbot'))
    (htop : Tendsto lam atTop (𝓝 ctop)) (htop' : Tendsto lam' atTop (𝓝 ctop))
    (hBbot : (B - cbot • ι).IsInvertible) (hBbot' : (B - cbot' • ι).IsInvertible)
    (hBtop : (B - ctop • ι).IsInvertible) (hle : cbot' ≤ cbot) (AL AL' : Lp (D →L[ℝ] H) ∞ μ₀)
    (hAL : AL =ᵐ[μ₀] fun s ↦ B - lam s • ι) (hAL' : AL' =ᵐ[μ₀] fun s ↦ B - lam' s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (familyDomainTrajectoryOperator (p := 2) ι AL).index -
        ∑ᶠ c ∈ Ioo cbot' cbot, (finrank ℝ (B - c • ι).ker : ℤ) := by
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum hι hSymm hlam' hbot'
      htop' hBbot' hBtop AL' hAL',
    index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum hι hSymm hlam hbot htop
      hBbot hBtop AL hAL,
    finsum_mem_Ioo_finrank_ker_sub_smul_sub_finsum_eq_add hι hBbot (ker_sub_smul_eq_bot hBbot')
      (ker_sub_smul_eq_bot hBbot) (ker_sub_smul_eq_bot hBtop),
    Ioo_eq_empty_of_le hle, finsum_mem_empty]
  ring

/-- **Crossing a single eigenvalue.** Let `λ` be a continuous slope with limits `c₋` at `-∞` and
`c₊` at `∞`, and let `c ∈ (c₋, c₊)` be the only possible eigenvalue of the pencil `B x = c' • ι x`
in `[c₋, c₊]`: every other shift `B - c' • ι` with `c'` there is invertible. Then the trajectory
operator of `B - λ ι` has index `-dim ker (B - c • ι)`. For `c = 0` and `B` not invertible, these
are the slopes `∓δ` of a decay weight `e^(δ |s|)` with `δ` smaller than the gap between `0` and
the other eigenvalues. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_neg_finrank
    (hι : IsCompactOperator ι) (hSymm : ∀ x y, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) {lam : ℝ → ℝ}
    (hlam : Continuous lam) {cbot c ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot))
    (htop : Tendsto lam atTop (𝓝 ctop)) (hc : c ∈ Ioo cbot ctop)
    (hgap : ∀ c' ∈ Icc cbot ctop, c' ≠ c → (B - c' • ι).IsInvertible)
    (AL : Lp (D →L[ℝ] H) ∞ μ₀) (hAL : AL =ᵐ[μ₀] fun s ↦ B - lam s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL).index = -(finrank ℝ (B - c • ι).ker : ℤ) := by
  have hle : cbot ≤ ctop := (hc.1.trans hc.2).le
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum hι hSymm hlam hbot htop
      (hgap cbot (left_mem_Icc.2 hle) hc.1.ne) (hgap ctop (right_mem_Icc.2 hle) hc.2.ne') AL hAL,
    Ioo_eq_empty_of_le hle, finsum_mem_empty, zero_sub,
    finsum_mem_Ioo_finrank_ker_sub_smul_eq_finrank hc fun c' hc' hne ↦
      ker_sub_smul_eq_bot (hgap c' (Ioo_subset_Icc_self hc') hne)]

/-! ### Weight crossing for a family of operators -/

section Family

variable {Bbot Btop : D →L[ℝ] H} {A : ℝ → D →L[ℝ] H}

/-- **Moving the weight at `∞` for a family of operators.** Let `ι : D → H` be a compact operator
from a Banach space into a real Hilbert space, and let `A(s)` converge to operators `B₋` at `-∞`
and `B₊` at `∞` which are symmetric through `ι`, differing from `B₊` on every bounded interval by
an operator bounded through `ι`. Let `λ` and `λ'` be continuous slopes with the same limit `c₋` at
`-∞`, and limits `c₊` and `c₊'` at `∞`, such that `B₋ - c₋ • ι`, `B₊ - c₊ • ι` and `B₊ - c₊' • ι`
are invertible. Then the index of `u ↦ (ι ∘ u)' + (A(s) - λ'(s) • ι) u` is that of
`u ↦ (ι ∘ u)' + (A(s) - λ(s) • ι) u` plus the number of eigenvalues of the pencil `B₊ x = c • ι x`
in `(c₊', c₊)` minus the number in `(c₊, c₊')`, counted with multiplicity: the index of the path
of shifts of `B₊` from `c₊` to `c₊'`
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum`). -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atTop
    (hι : IsCompactOperator ι) (hSymmbot : ∀ x y, ⟪Bbot x, ι y⟫_ℝ = ⟪ι x, Bbot y⟫_ℝ)
    (hSymmtop : ∀ x y, ⟪Btop x, ι y⟫_ℝ = ⟪ι x, Btop y⟫_ℝ) (hbot : Tendsto A atBot (𝓝 Bbot))
    (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ C, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ C * ‖ι x‖)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam') {cbot ctop ctop' : ℝ}
    (hlbot : Tendsto lam atBot (𝓝 cbot)) (hlbot' : Tendsto lam' atBot (𝓝 cbot))
    (hltop : Tendsto lam atTop (𝓝 ctop)) (hltop' : Tendsto lam' atTop (𝓝 ctop'))
    (hBbot : (Bbot - cbot • ι).IsInvertible) (hBtop : (Btop - ctop • ι).IsInvertible)
    (hBtop' : (Btop - ctop' • ι).IsInvertible) {AL AL' : Lp (D →L[ℝ] H) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ A s - lam s • ι) (hAL' : AL' =ᵐ[μ₀] fun s ↦ A s - lam' s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (familyDomainTrajectoryOperator (p := 2) ι AL).index +
        (∑ᶠ c ∈ Ioo ctop' ctop, (finrank ℝ (Btop - c • ι).ker : ℤ) -
          ∑ᶠ c ∈ Ioo ctop ctop', (finrank ℝ (Btop - c • ι).ker : ℤ)) := by
  -- By catenation, `A - λ' ι` is `A - λ ι` followed by the path of shifts `B₊ - μ ι`, whose slope
  -- `μ = λ' - λ + c₊` runs from `c₊` to `c₊'`.
  set mu : ℝ → ℝ := fun s ↦ lam' s - lam s + ctop
  have hmu : Continuous mu := (hlam'.sub hlam).add continuous_const
  have hmubot : Tendsto mu atBot (𝓝 ctop) := by
    simpa [mu] using (hlbot'.sub hlbot).add_const ctop
  have hmutop : Tendsto mu atTop (𝓝 ctop') := by
    simpa [mu] using (hltop'.sub hltop).add_const ctop
  obtain ⟨PL, hPL⟩ := exists_ae_eq_const_sub_smul (ι := ι) Btop hmu hmubot hmutop
  rw [index_familyDomainTrajectoryOperator_eq_add hι (inner_sub_smul_apply_comm hSymmbot cbot)
      hBbot (inner_sub_smul_apply_comm hSymmtop ctop) hBtop
      (inner_sub_smul_apply_comm hSymmtop ctop') hBtop'
      (exists_norm_sub_smul_sub_sub_smul_apply_le ctop ctop') hAL
      (hbot.sub (hlbot.smul_const ι)) (htop.sub (hltop.smul_const ι))
      (exists_forall_ae_norm_sub_smul_sub_sub_smul_apply_le hc hlam ctop) hPL
      (tendsto_const_nhds.sub (hmubot.smul_const ι)) (tendsto_const_nhds.sub (hmutop.smul_const ι))
      (exists_forall_ae_norm_const_sub_smul_sub_sub_smul_apply_le hmu ctop') hAL'
      (hbot.sub (hlbot'.smul_const ι)) (htop.sub (hltop'.smul_const ι))
      (exists_forall_ae_norm_sub_smul_sub_sub_smul_apply_le hc hlam' ctop'),
    index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum hι hSymmtop hmu hmubot
      hmutop hBtop hBtop' PL hPL]

/-- **Moving the weight at `-∞` for a family of operators.** Let `ι : D → H` be a compact operator
from a Banach space into a real Hilbert space, and let `A(s)` converge to operators `B₋` at `-∞`
and `B₊` at `∞` which are symmetric through `ι`, differing from `B₊` on every bounded interval by
an operator bounded through `ι`, and with `B₋ - B₊` bounded through `ι`. Let `λ` and `λ'` be
continuous slopes with limits `c₋` and `c₋'` at `-∞` and the same limit `c₊` at `∞`, such that
`B₋ - c₋ • ι`, `B₋ - c₋' • ι` and `B₊ - c₊ • ι` are invertible. Then the index of
`u ↦ (ι ∘ u)' + (A(s) - λ'(s) • ι) u` is that of `u ↦ (ι ∘ u)' + (A(s) - λ(s) • ι) u` plus the
number of eigenvalues of the pencil `B₋ x = c • ι x` in `(c₋, c₋')` minus the number in
`(c₋', c₋)`, counted with multiplicity: the index of the path of shifts of `B₋` from `c₋'` to
`c₋`. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atBot
    (hι : IsCompactOperator ι) (hSymmbot : ∀ x y, ⟪Bbot x, ι y⟫_ℝ = ⟪ι x, Bbot y⟫_ℝ)
    (hSymmtop : ∀ x y, ⟪Btop x, ι y⟫_ℝ = ⟪ι x, Btop y⟫_ℝ)
    (hB : ∃ C, ∀ x, ‖(Bbot - Btop) x‖ ≤ C * ‖ι x‖) (hbot : Tendsto A atBot (𝓝 Bbot))
    (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ C, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ C * ‖ι x‖)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam') {cbot cbot' ctop : ℝ}
    (hlbot : Tendsto lam atBot (𝓝 cbot)) (hlbot' : Tendsto lam' atBot (𝓝 cbot'))
    (hltop : Tendsto lam atTop (𝓝 ctop)) (hltop' : Tendsto lam' atTop (𝓝 ctop))
    (hBbot : (Bbot - cbot • ι).IsInvertible) (hBbot' : (Bbot - cbot' • ι).IsInvertible)
    (hBtop : (Btop - ctop • ι).IsInvertible) {AL AL' : Lp (D →L[ℝ] H) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ A s - lam s • ι) (hAL' : AL' =ᵐ[μ₀] fun s ↦ A s - lam' s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (familyDomainTrajectoryOperator (p := 2) ι AL).index +
        (∑ᶠ c ∈ Ioo cbot cbot', (finrank ℝ (Bbot - c • ι).ker : ℤ) -
          ∑ᶠ c ∈ Ioo cbot' cbot, (finrank ℝ (Bbot - c • ι).ker : ℤ)) := by
  -- By catenation, `A - λ' ι` is the path of shifts `B₋ - μ ι`, whose slope `μ = λ' - λ + c₋`
  -- runs from `c₋'` to `c₋`, followed by `A - λ ι`. Catenating at `B₋ - c₋ ι` needs
  -- `B₋ - B₊` to be bounded through `ι`.
  set mu : ℝ → ℝ := fun s ↦ lam' s - lam s + cbot
  have hmu : Continuous mu := (hlam'.sub hlam).add continuous_const
  have hmubot : Tendsto mu atBot (𝓝 cbot') := by
    simpa [mu] using (hlbot'.sub hlbot).add_const cbot
  have hmutop : Tendsto mu atTop (𝓝 cbot) := by
    simpa [mu] using (hltop'.sub hltop).add_const cbot
  obtain ⟨PL, hPL⟩ := exists_ae_eq_const_sub_smul (ι := ι) Bbot hmu hmubot hmutop
  obtain ⟨C, hC⟩ := hB
  have h₁₂ : ∃ C, ∀ x, ‖((Bbot - cbot • ι) - (Btop - ctop • ι)) x‖ ≤ C * ‖ι x‖ :=
    ⟨_, norm_sub_smul_sub_sub_smul_apply_le hC cbot ctop⟩
  rw [index_familyDomainTrajectoryOperator_eq_add hι (inner_sub_smul_apply_comm hSymmbot cbot')
      hBbot' (inner_sub_smul_apply_comm hSymmbot cbot) hBbot
      (inner_sub_smul_apply_comm hSymmtop ctop) hBtop h₁₂ hPL
      (tendsto_const_nhds.sub (hmubot.smul_const ι)) (tendsto_const_nhds.sub (hmutop.smul_const ι))
      (exists_forall_ae_norm_const_sub_smul_sub_sub_smul_apply_le hmu cbot) hAL
      (hbot.sub (hlbot.smul_const ι)) (htop.sub (hltop.smul_const ι))
      (exists_forall_ae_norm_sub_smul_sub_sub_smul_apply_le hc hlam ctop) hAL'
      (hbot.sub (hlbot'.smul_const ι)) (htop.sub (hltop'.smul_const ι))
      (exists_forall_ae_norm_sub_smul_sub_sub_smul_apply_le hc hlam' ctop),
    index_familyDomainTrajectoryOperator_sub_smul_eq_finsum_sub_finsum hι hSymmbot hmu hmubot
      hmutop hBbot' hBbot PL hPL]
  ring

/-- **Moving the weights at both ends for a family of operators.** Let `ι : D → H` be a compact
operator from a Banach space into a real Hilbert space, and let `A(s)` converge to operators `B₋`
at `-∞` and `B₊` at `∞` which are symmetric through `ι`, differing from `B₊` on every bounded
interval by an operator bounded through `ι`, and with `B₋ - B₊` bounded through `ι`. Let `λ` and
`λ'` be continuous slopes with limits `c₋`, `c₋'` at `-∞` and `c₊`, `c₊'` at `∞`, at which the
shifts of `B₋` and of `B₊` are invertible. Then the index of
`u ↦ (ι ∘ u)' + (A(s) - λ'(s) • ι) u` is that of `u ↦ (ι ∘ u)' + (A(s) - λ(s) • ι) u` plus the
signed number of eigenvalues of `B₋` between `c₋` and `c₋'` and of `B₊` between `c₊'` and `c₊`,
counted with multiplicity. So the index depends on the slope only through the positions of its
limits relative to the eigenvalues of the limits of `A`. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum
    (hι : IsCompactOperator ι) (hSymmbot : ∀ x y, ⟪Bbot x, ι y⟫_ℝ = ⟪ι x, Bbot y⟫_ℝ)
    (hSymmtop : ∀ x y, ⟪Btop x, ι y⟫_ℝ = ⟪ι x, Btop y⟫_ℝ)
    (hB : ∃ C, ∀ x, ‖(Bbot - Btop) x‖ ≤ C * ‖ι x‖) (hbot : Tendsto A atBot (𝓝 Bbot))
    (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ C, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ C * ‖ι x‖)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    {cbot cbot' ctop ctop' : ℝ} (hlbot : Tendsto lam atBot (𝓝 cbot))
    (hlbot' : Tendsto lam' atBot (𝓝 cbot')) (hltop : Tendsto lam atTop (𝓝 ctop))
    (hltop' : Tendsto lam' atTop (𝓝 ctop')) (hBbot : (Bbot - cbot • ι).IsInvertible)
    (hBbot' : (Bbot - cbot' • ι).IsInvertible) (hBtop : (Btop - ctop • ι).IsInvertible)
    (hBtop' : (Btop - ctop' • ι).IsInvertible) {AL AL' : Lp (D →L[ℝ] H) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ A s - lam s • ι) (hAL' : AL' =ᵐ[μ₀] fun s ↦ A s - lam' s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (familyDomainTrajectoryOperator (p := 2) ι AL).index +
        (∑ᶠ c ∈ Ioo cbot cbot', (finrank ℝ (Bbot - c • ι).ker : ℤ) -
          ∑ᶠ c ∈ Ioo cbot' cbot, (finrank ℝ (Bbot - c • ι).ker : ℤ)) +
        (∑ᶠ c ∈ Ioo ctop' ctop, (finrank ℝ (Btop - c • ι).ker : ℤ) -
          ∑ᶠ c ∈ Ioo ctop ctop', (finrank ℝ (Btop - c • ι).ker : ℤ)) := by
  -- The intermediate slope `μ = λ + χ (λ' - λ)` runs from `c₋` to `c₊'`, for a cutoff `χ` from
  -- `0` to `1`.
  set χ := Real.smoothTransition
  have hχbot : Tendsto χ atBot (𝓝 0) := tendsto_const_nhds.congr'
    ((eventually_le_atBot 0).mono fun s hs ↦ (Real.smoothTransition.zero_of_nonpos hs).symm)
  have hχtop : Tendsto χ atTop (𝓝 1) := tendsto_const_nhds.congr'
    ((eventually_ge_atTop 1).mono fun s hs ↦ (Real.smoothTransition.one_of_one_le hs).symm)
  set mu : ℝ → ℝ := fun s ↦ lam s + χ s * (lam' s - lam s)
  have hmu : Continuous mu :=
    hlam.add (Real.smoothTransition.continuous.mul (hlam'.sub hlam))
  have hdbot : Tendsto (fun s ↦ mu s - lam s) atBot (𝓝 0) := by
    simpa [mu] using hχbot.mul (hlbot'.sub hlbot)
  have hdtop : Tendsto (fun s ↦ mu s - lam s) atTop (𝓝 (ctop' - ctop)) := by
    simpa [mu] using hχtop.mul (hltop'.sub hltop)
  have hmubot : Tendsto mu atBot (𝓝 cbot) := by
    simpa using hlbot.add hdbot
  have hmutop : Tendsto mu atTop (𝓝 ctop') := by
    simpa using hltop.add hdtop
  obtain ⟨ML, hML⟩ := exists_ae_eq_sub_smul hAL (hmu.sub hlam) hdbot hdtop
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atBot hι hSymmbot
      hSymmtop hB hbot htop hc hmu hlam' hmubot hlbot' hmutop hltop' hBbot hBbot' hBtop' hML hAL',
    index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atTop hι hSymmbot
      hSymmtop hbot htop hc hlam hmu hlbot hmubot hltop hmutop hBbot hBtop hBtop' hAL hML]
  ring

/-- **Crossing a single eigenvalue at `∞` for a family of operators.** In the setting of
`index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atTop`,
let the limit of the slope at `∞` increase from `c₊` to `c₊'` through a single eigenvalue `c` of
the pencil `B₊ x = c • ι x`: every other shift `B₊ - c' • ι` with `c' ∈ [c₊, c₊']` is invertible.
Then the index decreases by the multiplicity of `c`. For a decay weight `e^(δ |s|)`, whose slope
tends to `δ` at `∞`, this is the index jump as `δ` increases through an eigenvalue of `B₊`. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop
    (hι : IsCompactOperator ι) (hSymmbot : ∀ x y, ⟪Bbot x, ι y⟫_ℝ = ⟪ι x, Bbot y⟫_ℝ)
    (hSymmtop : ∀ x y, ⟪Btop x, ι y⟫_ℝ = ⟪ι x, Btop y⟫_ℝ) (hbot : Tendsto A atBot (𝓝 Bbot))
    (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ C, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ C * ‖ι x‖)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam') {cbot c ctop ctop' : ℝ}
    (hlbot : Tendsto lam atBot (𝓝 cbot)) (hlbot' : Tendsto lam' atBot (𝓝 cbot))
    (hltop : Tendsto lam atTop (𝓝 ctop)) (hltop' : Tendsto lam' atTop (𝓝 ctop'))
    (hBbot : (Bbot - cbot • ι).IsInvertible) (hcmem : c ∈ Ioo ctop ctop')
    (hgap : ∀ c' ∈ Icc ctop ctop', c' ≠ c → (Btop - c' • ι).IsInvertible)
    {AL AL' : Lp (D →L[ℝ] H) ∞ μ₀} (hAL : AL =ᵐ[μ₀] fun s ↦ A s - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ A s - lam' s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (familyDomainTrajectoryOperator (p := 2) ι AL).index -
        (finrank ℝ (Btop - c • ι).ker : ℤ) := by
  have hle : ctop ≤ ctop' := (hcmem.1.trans hcmem.2).le
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atTop hι hSymmbot
      hSymmtop hbot htop hc hlam hlam' hlbot hlbot' hltop hltop' hBbot
      (hgap ctop (left_mem_Icc.2 hle) hcmem.1.ne) (hgap ctop' (right_mem_Icc.2 hle) hcmem.2.ne')
      hAL hAL',
    Ioo_eq_empty_of_le hle, finsum_mem_empty,
    finsum_mem_Ioo_finrank_ker_sub_smul_eq_finrank hcmem fun c' hc' hne ↦
      ker_sub_smul_eq_bot (hgap c' (Ioo_subset_Icc_self hc') hne)]
  ring

/-- **Crossing a single eigenvalue at `-∞` for a family of operators.** In the setting of
`index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atBot`,
let the limit of the slope at `-∞` decrease from `c₋` to `c₋'` through a single eigenvalue `c` of
the pencil `B₋ x = c • ι x`: every other shift `B₋ - c' • ι` with `c' ∈ [c₋', c₋]` is invertible.
Then the index decreases by the multiplicity of `c`. For a decay weight `e^(δ |s|)`, whose slope
tends to `-δ` at `-∞`, this is the index jump as `δ` increases through `-c`. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot
    (hι : IsCompactOperator ι) (hSymmbot : ∀ x y, ⟪Bbot x, ι y⟫_ℝ = ⟪ι x, Bbot y⟫_ℝ)
    (hSymmtop : ∀ x y, ⟪Btop x, ι y⟫_ℝ = ⟪ι x, Btop y⟫_ℝ)
    (hB : ∃ C, ∀ x, ‖(Bbot - Btop) x‖ ≤ C * ‖ι x‖) (hbot : Tendsto A atBot (𝓝 Bbot))
    (htop : Tendsto A atTop (𝓝 Btop))
    (hc : ∀ T, ∃ C, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - Btop) x‖ ≤ C * ‖ι x‖)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam') {cbot cbot' c ctop : ℝ}
    (hlbot : Tendsto lam atBot (𝓝 cbot)) (hlbot' : Tendsto lam' atBot (𝓝 cbot'))
    (hltop : Tendsto lam atTop (𝓝 ctop)) (hltop' : Tendsto lam' atTop (𝓝 ctop))
    (hcmem : c ∈ Ioo cbot' cbot)
    (hgap : ∀ c' ∈ Icc cbot' cbot, c' ≠ c → (Bbot - c' • ι).IsInvertible)
    (hBtop : (Btop - ctop • ι).IsInvertible) {AL AL' : Lp (D →L[ℝ] H) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ A s - lam s • ι) (hAL' : AL' =ᵐ[μ₀] fun s ↦ A s - lam' s • ι) :
    (familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (familyDomainTrajectoryOperator (p := 2) ι AL).index -
        (finrank ℝ (Bbot - c • ι).ker : ℤ) := by
  have hle : cbot' ≤ cbot := (hcmem.1.trans hcmem.2).le
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum_atBot hι hSymmbot
      hSymmtop hB hbot htop hc hlam hlam' hlbot hlbot' hltop hltop'
      (hgap cbot (right_mem_Icc.2 hle) hcmem.2.ne') (hgap cbot' (left_mem_Icc.2 hle) hcmem.1.ne)
      hBtop hAL hAL',
    Ioo_eq_empty_of_le hle, finsum_mem_empty,
    finsum_mem_Ioo_finrank_ker_sub_smul_eq_finrank hcmem fun c' hc' hne ↦
      ker_sub_smul_eq_bot (hgap c' (Ioo_subset_Icc_self hc') hne)]
  ring

end Family

end TauCeti.WeakDerivStep
