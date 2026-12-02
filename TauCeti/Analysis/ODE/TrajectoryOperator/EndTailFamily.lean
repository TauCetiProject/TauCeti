/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.ConstantNullity
public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain
public import TauCeti.Analysis.ODE.TrajectoryOperator.FreeEndpoint
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Free endpoint variables along parameter families

Let `ι : D →L[ℝ] H` embed a Banach space `D` into a Banach space `H`, and let `A x : ℝ → D →L[ℝ] H`
be a family of coefficients depending on a parameter `x`, with limit `A₀ x i` at the end `i`, such
as the asymptotic operators `-J ∂ₜ - S` of a family of Floer cylinders at a degenerate end. The
extended trajectory operator of `TauCeti.Analysis.ODE.TrajectoryOperator.FreeEndpoint` adjoins to
the weighted trajectory operator the free endpoint variables `v i ∈ ker A₀ x i`, through their
end tails `endTail w (χ i) ι (A x) (v i) = exp w • (χ i' • ι v i + χ i • A x v i)`
(`TauCeti.WeakDerivStep.endTailL`). Its domain moves with `x`, since the kernels of the asymptotic
operators do. On a range of parameters where these kernels have constant dimension they form a
bundle, with continuous local parametrizations by a fixed space. This file shows that the end tails
of the free variables read through such parametrizations depend continuously on the parameter, so
that the extended operators form a continuous family of operators between fixed spaces.

* **Continuity of the end tails** (`TauCeti.tendsto_eLpNorm_sum_endTail_sub`): if the weighted-tail
  condition holds on a set `S` of parameters with constants independent of the parameter, the
  coefficients `A x s` are continuous in `x` for each `s`, and the free variables
  `u x i ∈ ker A₀ x i` are continuous in `x`, then the sums of their end tails converge in `Lᵖ`,
  for `p < ∞`. The pointwise bound `TauCeti.norm_endTail_le`, which is linear in the free variable,
  dominates them uniformly near `x₀`, so this is dominated convergence.
* **Continuity of the free-variable operators**
  (`TauCeti.WeakDerivStep.continuous_endTailL_comp_piMap_rangeRestrict`): for continuous
  parametrizations `P x i : V i →L[ℝ] D` of the free variables, with `A₀ x i ∘ P x i = 0`, the
  operators `v ↦ endTailL w χ ι (A x) (P x v)` from the fixed space `Π i, V i` to `Lᵖ(ℝ, H)` depend
  continuously on `x ∈ S`. So do the extended operators
  `(ξ, v) ↦ D_{A x - w' ι} ξ + endTailL w χ ι (A x) (P x v)` when the weighted coefficients depend
  continuously on `x` in `L∞`
  (`TauCeti.WeakDerivStep.continuous_coprod_endTailL_comp_piMap_rangeRestrict`), and their
  Fredholm property and index are then locally constant on `S`
  (`TauCeti.WeakDerivStep.eventually_isFredholm_and_index_eq_coprod_endTailL_comp`).
* **The kernel bundle of the asymptotic operators.** If the asymptotic operators `A₀ x i` are
  Fredholm at `x₀` and continuous in `x`, then near `x₀` there are continuous parametrizations
  `P x i : ker A₀ x₀ i →L[ℝ] D`, injective with range `ker A₀ x i` wherever the kernel has the
  dimension it has at `x₀`
  (`ContinuousLinearMap.IsFredholm.exists_continuousOn_ker_parametrization`).
  On every set `S` of such parameters with a uniform weighted-tail condition, they satisfy the
  hypotheses above, so the end tails of all the kernel elements, read through `P`, depend
  continuously on the parameter. Where the dimension of a kernel drops, the free variables do not
  form a bundle, and the change of index is the subject of the weight crossing theorem instead.

## References

* F. Bourgeois, *A Morse–Bott approach to contact homology*, PhD thesis, Stanford, 2002,
  Chapter 4 (Fredholm theory for Morse–Bott asymptotics, with free asymptotic variables).
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix A.2 (Fredholm families and their kernel bundles).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti

section EndTail

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {w χ : ℝ → ℝ} {ι : D →L[ℝ] H} {C ε : ℝ}

/-- The bound of `TauCeti.norm_endTail_le` lies in every `Lᵖ`. -/
private theorem memLp_endTailBound (hw : Continuous w) (hχ : ContDiff ℝ 1 χ)
    (hχ' : HasCompactSupport (deriv χ)) (hε : 0 < ε) (p : ℝ≥0∞) :
    MemLp (fun s ↦ Real.exp (w s) * |deriv χ s| * ‖ι‖ + C * Real.exp (-(ε * |s|))) p := by
  refine MemLp.add ?_ ((memLp_exp_neg_mul_abs hε p).const_mul C)
  exact ((hw.rexp.mul (hχ.continuous_deriv le_rfl).abs).mul continuous_const)
    |>.memLp_of_hasCompactSupport (hχ'.comp_left abs_zero).mul_left.mul_right

end EndTail

section Family

variable {X D H : Type*} [TopologicalSpace X] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {w : ℝ → ℝ} {ι : D →L[ℝ] H} {κ : Type*} [Fintype κ]
  {χ : κ → ℝ → ℝ} {A : X → ℝ → D →L[ℝ] H} {A₀ : X → κ → D →L[ℝ] H} {S : Set X} {x₀ : X}
  {C ε : ℝ}

/-- **The end tails of continuous free variables depend continuously on the parameter.** Let the
coefficients `A x` satisfy the weighted-tail condition at each end `i`, toward the limit `A₀ x i`,
with constants `C` and `ε` that do not depend on `x ∈ S`, and let `A x s` be continuous in `x`
within `S` at `x₀ ∈ S` for every `s`. If the free variables `u x i ∈ ker A₀ x i` are continuous in
`x` within `S` at `x₀`, the sums of their end tails tend to that at `x₀` in `Lᵖ` for every finite
`p`. -/
theorem tendsto_eLpNorm_sum_endTail_sub [(𝓝[S] x₀).IsCountablyGenerated] {p : ℝ≥0∞} (hp : p ≠ ∞)
    (hw : Continuous w) (hχ : ∀ i, ContDiff ℝ 1 (χ i))
    (hχ' : ∀ i, HasCompactSupport (deriv (χ i))) (hA : ∀ x, Continuous (A x))
    (hAx : ∀ s, ContinuousWithinAt (fun x ↦ A x s) S x₀) {u : X → κ → D}
    (hu : ∀ i, ContinuousWithinAt (fun x ↦ u x i) S x₀) (hx₀ : x₀ ∈ S)
    (hAu : ∀ x ∈ S, ∀ i, A₀ x i (u x i) = 0) (hε : 0 < ε)
    (htail : ∀ x ∈ S, ∀ i s,
      Real.exp (w s) * |χ i s| * ‖A x s - A₀ x i‖ ≤ C * Real.exp (-(ε * |s|))) :
    Tendsto (fun x ↦ eLpNorm ((fun s ↦ ∑ i, endTail w (χ i) ι (A x) (u x i) s) -
      fun s ↦ ∑ i, endTail w (χ i) ι (A x₀) (u x₀ i) s) p volume) (𝓝[S] x₀) (𝓝 0) := by
  -- The free variables are bounded by `B` near `x₀`, so the bound of `norm_endTail_le`, summed
  -- over the ends, dominates the end tails there.
  set g : ℝ → ℝ := fun s ↦ ∑ i, (Real.exp (w s) * |deriv (χ i) s| * ‖ι‖ +
    |C| * Real.exp (-(ε * |s|)))
  have hg : MemLp g p := memLp_finsetSum _ fun i _ ↦
    memLp_endTailBound (ι := ι) (C := |C|) hw (hχ i) (hχ' i) hε p
  have hg0 (s : ℝ) : 0 ≤ g s := Finset.sum_nonneg fun i _ ↦ by positivity
  set B : ℝ := ∑ i, (‖u x₀ i‖ + 1)
  have hB (i : κ) : ‖u x₀ i‖ + 1 ≤ B :=
    Finset.single_le_sum (f := fun i ↦ ‖u x₀ i‖ + 1) (fun i _ ↦ by positivity) (Finset.mem_univ i)
  have hbound (x : X) (hx : x ∈ S) (hux : ∀ i, ‖u x i‖ ≤ B) (s : ℝ) :
      ‖∑ i, endTail w (χ i) ι (A x) (u x i) s‖ ≤ B * g s := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ (norm_endTail_le (A₀ := A₀ x i) (C := |C|) (hAu x hx i)
      (fun s ↦ (htail x hx i s).trans (by gcongr; exact le_abs_self C)) s).trans ?_
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hux i) (by positivity)
  have hnear : ∀ᶠ x in 𝓝[S] x₀, x ∈ S ∧ ∀ i, ‖u x i‖ ≤ B :=
    eventually_mem_nhdsWithin.and (eventually_all.2 fun i ↦
      ((hu i).norm.eventually_lt_const (lt_add_one _)).mono fun x hx ↦ hx.le.trans (hB i))
  refine tendsto_eLpNorm_sub_of_ae_tendsto (C := (2 * B).toNNReal) hp
    (.of_forall fun x ↦ (continuous_finsetSum _ fun i _ ↦
      continuous_endTail hw (hχ i) (hA x) _).aestronglyMeasurable) hg
    (hnear.mono fun x ⟨hx, hux⟩ ↦ .of_forall fun s ↦ ?_) (.of_forall fun s ↦ ?_)
  · -- Domination by `2 B g`.
    have hle := (norm_sub_le _ _).trans (add_le_add (hbound x hx hux s)
      (hbound x₀ hx₀ (fun i ↦ (le_add_of_nonneg_right zero_le_one).trans (hB i)) s))
    rw [← two_mul, ← mul_assoc] at hle
    rw [Real.eNorm_eq_ofReal (hg0 s), ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal',
      ← ENNReal.ofReal_mul (le_max_right _ _), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hle.trans (by gcongr; exact le_max_left _ _))
  · -- Pointwise convergence: each end tail is continuous in the parameter.
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    simp only [endTail_apply]
    exact (((ι.continuous.continuousAt.comp_continuousWithinAt (hu i)).const_smul _).add
      (((hAx s).clm_apply (hu i)).const_smul _)).const_smul _

namespace WeakDerivStep

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {V : κ → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, NormedSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)] {P : X → Π i, V i →L[ℝ] D}

local notation "μ⊤" => volume.restrict ((⊤ : Opens ℝ) : Set ℝ)

/-- **The free-variable operators of a parameter family are continuous.** Let the weighted-tail
condition hold on a set `S` of parameters with constants independent of the parameter, with `A x s`
continuous in `x ∈ S` for every `s`. If the parametrizations `P x i : V i →L[ℝ] D` of the free
variables at the ends are continuous on `S`, with values in the kernels of the asymptotic operators
`A₀ x i`, then the operators `v ↦ endTailL w χ ι (A x) (P x v)` from the fixed space `Π i, V i`
to `Lᵖ(ℝ, H)` depend continuously on `x ∈ S`, for every finite `p`. -/
theorem continuous_endTailL_comp_piMap_rangeRestrict [FirstCountableTopology X] (hp : p ≠ ∞)
    (hw : Continuous w) (hχ : ∀ i, ContDiff ℝ 1 (χ i))
    (hχ' : ∀ i, HasCompactSupport (deriv (χ i))) (hA : ∀ x, Continuous (A x))
    (hAs : ∀ s, ContinuousOn (fun x ↦ A x s) S) (hP : ∀ i, ContinuousOn (fun x ↦ P x i) S)
    (hAP : ∀ x ∈ S, ∀ i, A₀ x i ∘L P x i = 0) (hε : 0 < ε)
    (htail : ∀ x ∈ S, ∀ i s,
      Real.exp (w s) * |χ i s| * ‖A x s - A₀ x i‖ ≤ C * Real.exp (-(ε * |s|)))
    (hmem : ∀ x : S, ∀ i, ∀ v ∈ LinearMap.range (P x i : V i →ₗ[ℝ] D),
      MemLp (endTail w (χ i) ι (A x) v) p) :
    Continuous fun x : S ↦
      (endTailL w χ ι (A x) (hmem x)).comp
        (ContinuousLinearMap.piMap fun i ↦ (P x i).rangeRestrict) := by
  refine continuous_clm_apply.2 fun v ↦ continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  rw [ContinuousAt, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  -- Read the classes through their representatives, the sums of end tails, and apply
  -- `tendsto_eLpNorm_sum_endTail_sub` within `S`.
  have hlim := tendsto_eLpNorm_sum_endTail_sub (ι := ι) (u := fun x i ↦ P x i (v i)) hp hw hχ hχ'
    hA (fun s ↦ hAs s x₀ x₀.property)
    (fun i ↦ (hP i x₀ x₀.property).clm_apply continuousWithinAt_const) x₀.property
    (fun x hx i ↦ by simpa using congr($(hAP x hx i) (v i))) hε htail
  rw [tendsto_nhdsWithin_iff_subtype x₀.property] at hlim
  refine hlim.congr fun x ↦ ?_
  rw [Set.domRestrict_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    eLpNorm_congr_ae ((endTailL_apply_ae (hmem x) _).sub (endTailL_apply_ae (hmem x₀) _)),
    Opens.coe_top, Measure.restrict_univ]
  simp only [ContinuousLinearMap.coe_piMap', Pi.map_apply,
    ContinuousLinearMap.coe_codRestrict_apply]

/-- **The extended operators of a parameter family are continuous.** Under the hypotheses of
`TauCeti.WeakDerivStep.continuous_endTailL_comp_piMap_rangeRestrict`, if moreover the weighted
coefficients `AL x` depend continuously on `x ∈ S` in `L∞`, the extended operators
`(ξ, v) ↦ D_{AL x} ξ + endTailL w χ ι (A x) (P x v)`, between the fixed spaces of weighted paths
and free variables `Π i, V i` and `Lᵖ(ℝ, H)`, depend continuously on `x ∈ S`. -/
theorem continuous_coprod_endTailL_comp_piMap_rangeRestrict [FirstCountableTopology X]
    [CompleteSpace H] (hp : p ≠ ∞) (hw : Continuous w) (hχ : ∀ i, ContDiff ℝ 1 (χ i))
    (hχ' : ∀ i, HasCompactSupport (deriv (χ i))) (hA : ∀ x, Continuous (A x))
    (hAs : ∀ s, ContinuousOn (fun x ↦ A x s) S) (hP : ∀ i, ContinuousOn (fun x ↦ P x i) S)
    (hAP : ∀ x ∈ S, ∀ i, A₀ x i ∘L P x i = 0) (hε : 0 < ε)
    (htail : ∀ x ∈ S, ∀ i s,
      Real.exp (w s) * |χ i s| * ‖A x s - A₀ x i‖ ≤ C * Real.exp (-(ε * |s|)))
    (hmem : ∀ x : S, ∀ i, ∀ v ∈ LinearMap.range (P x i : V i →ₗ[ℝ] D),
      MemLp (endTail w (χ i) ι (A x) v) p)
    {AL : X → Lp (D →L[ℝ] H) ∞ μ⊤} (hAL : ContinuousOn AL S) :
    Continuous fun x : S ↦
      (familyDomainTrajectoryOperator ι (AL x)).coprod
        ((endTailL w χ ι (A x) (hmem x)).comp
          (ContinuousLinearMap.piMap fun i ↦ (P x i).rangeRestrict)) :=
  ((continuous_familyDomainTrajectoryOperator (p := p) ι).comp
    hAL.domRestrict).continuousLinearMapCoprod
    (continuous_endTailL_comp_piMap_rangeRestrict hp hw hχ hχ' hA hAs hP hAP hε htail hmem)

/-- **The extended operators of a parameter family have locally constant Fredholm index.** Under
the hypotheses of `TauCeti.WeakDerivStep.continuous_coprod_endTailL_comp_piMap_rangeRestrict`, if
the extended operator at `x₀ ∈ S` is Fredholm, then so are those at the parameters of `S` near `x₀`,
with the same index. -/
theorem eventually_isFredholm_and_index_eq_coprod_endTailL_comp
    [FirstCountableTopology X] [CompleteSpace D] [CompleteSpace H] (hp : p ≠ ∞)
    (hw : Continuous w) (hχ : ∀ i, ContDiff ℝ 1 (χ i))
    (hχ' : ∀ i, HasCompactSupport (deriv (χ i))) (hA : ∀ x, Continuous (A x))
    (hAs : ∀ s, ContinuousOn (fun x ↦ A x s) S) (hP : ∀ i, ContinuousOn (fun x ↦ P x i) S)
    (hAP : ∀ x ∈ S, ∀ i, A₀ x i ∘L P x i = 0) (hε : 0 < ε)
    (htail : ∀ x ∈ S, ∀ i s,
      Real.exp (w s) * |χ i s| * ‖A x s - A₀ x i‖ ≤ C * Real.exp (-(ε * |s|)))
    (hmem : ∀ x : S, ∀ i, ∀ v ∈ LinearMap.range (P x i : V i →ₗ[ℝ] D),
      MemLp (endTail w (χ i) ι (A x) v) p)
    {AL : X → Lp (D →L[ℝ] H) ∞ μ⊤} (hAL : ContinuousOn AL S) (x₀ : S)
    (hfred : ((familyDomainTrajectoryOperator ι (AL x₀)).coprod
        ((endTailL w χ ι (A x₀) (hmem x₀)).comp
          (ContinuousLinearMap.piMap fun i ↦ (P x₀ i).rangeRestrict))).IsFredholm) :
    ∀ᶠ x : S in 𝓝 x₀,
      ((familyDomainTrajectoryOperator ι (AL x)).coprod
        ((endTailL w χ ι (A x) (hmem x)).comp
          (ContinuousLinearMap.piMap fun i ↦ (P x i).rangeRestrict))).IsFredholm ∧
      ((familyDomainTrajectoryOperator ι (AL x)).coprod
          ((endTailL w χ ι (A x) (hmem x)).comp
            (ContinuousLinearMap.piMap fun i ↦ (P x i).rangeRestrict))).index =
        ((familyDomainTrajectoryOperator ι (AL x₀)).coprod
          ((endTailL w χ ι (A x₀) (hmem x₀)).comp
            (ContinuousLinearMap.piMap fun i ↦ (P x₀ i).rangeRestrict))).index :=
  have hcont := (continuous_coprod_endTailL_comp_piMap_rangeRestrict hp hw hχ hχ' hA hAs hP hAP
    hε htail hmem hAL).continuousAt (x := x₀)
  (hcont.eventually hfred.eventually_nhds).and ((hcont.eventually
    hfred.eventually_nhds_index_eq).mono fun _ hx ↦ by simpa only [ContinuousLinearMap.index_def])

end WeakDerivStep

end Family

end TauCeti
