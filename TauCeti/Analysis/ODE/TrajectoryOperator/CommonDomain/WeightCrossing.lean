/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.ShiftPath
import TauCeti.Analysis.Fredholm.Spectral.CommonDomain.Shift
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum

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
    (familyDomainTrajectoryOperator (p := 2) ι AL).IsFredholm := by
  refine isFredholm_familyDomainTrajectoryOperator_of_forall_symm hι (fun s x y ↦ ?_) hBbot hBtop
    hAL (tendsto_const_nhds.sub (hbot.smul_const ι)) (tendsto_const_nhds.sub (htop.smul_const ι))
    fun T ↦ ?_
  · simp [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hSymm]
  -- On a bounded interval the shifts differ from `B - c₊ • ι` by a bounded multiple of `ι`.
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-T) T) hlam.continuousOn
  refine ⟨C + |ctop|, .of_forall fun s hs x ↦ ?_⟩
  have hdiff : ((B - lam s • ι) - (B - ctop • ι)) x = (ctop - lam s) • ι x := by
    simp [sub_smul]
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  gcongr
  calc |ctop - lam s| ≤ |ctop| + |lam s| := abs_sub _ _
    _ ≤ C + |ctop| := by
      rw [add_comm]
      gcongr
      exact Real.norm_eq_abs _ ▸ hC s (Ioo_subset_Icc_self hs)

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

end TauCeti.WeakDerivStep
