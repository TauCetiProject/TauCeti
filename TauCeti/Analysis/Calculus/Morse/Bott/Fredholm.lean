/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Fredholm
public import TauCeti.Analysis.Calculus.Morse.WeightedTail
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Analysis.InnerProductSpace.Spectral.NullityGap
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.LinearAlgebra.Eigenspace.Isolated

/-!
# The linearized operator along a Morse–Bott gradient trajectory

Let `γ` be a negative gradient trajectory, `γ' = -∇f(γ)`, of a `C²` function `f` on a
finite-dimensional real inner product space `E`, running from a critical point `p` at `-∞` to a
critical point `q` at `+∞`. When `p` and `q` lie on critical manifolds `C` and `D` of a Morse–Bott
function, the Hessians at the ends have kernels `ker Hess f(p) = T_p C` and
`ker Hess f(q) = T_q D`, so if either kernel is nonzero, the linearized operator
`ξ ↦ ξ' + Hess f(γ) ξ` is not Fredholm on `W^{1,2}(ℝ, E)`. It becomes Fredholm on exponentially
weighted spaces, and the trajectories near
`γ`, which converge to other points of `C` and `D`, are recovered by adjoining the free endpoint
variables `v ∈ ker Hess f(p)` at `-∞` and `v ∈ ker Hess f(q)` at `+∞`, extended into the line by
cutoffs `χ`. Conjugating by the weight `exp w`, with slope `c = w'`, this extended operator is

`(trajectoryOperator AL).coprod (endTailL w χ (.id ℝ E) (Hess f ∘ γ) hmem)`,

with `AL` the class of `s ↦ Hess f(γ s) - c s • id` (see
`TauCeti.Analysis.ODE.TrajectoryOperator.FreeEndpoint`). Two conditions on the weight make it
work:

* the end tails of the free variables must lie in `L²`, which holds when the weight grows more
  slowly than the trajectory converges to its ends
  (`IsIntegralCurveOn.exists_forall_memLp_endTail_hessianOperator_atBot` and its `atTop`
  companion);
* the limits `δ⁻ < 0 < δ⁺` of the slope must lie below the spectral gaps at zero, `Hess f(p)`
  having no eigenvalue in `[δ⁻, 0)` and `Hess f(q)` none in `(0, δ⁺]`; then the extended operator
  is Fredholm of index `λ_C - λ_D + dim C`, by
  `WeakDerivStep.index_coprod_endTailL_ker_eq_finrank_pointSpectralSubspace_sub_finrank_add`
  in the namespace `TauCeti`.

Both conditions can be met along any continuous path approaching `p` and `q` and solving
the negative gradient equation on two rays `(-∞, T⁻)` and `(T⁺, ∞)`. No relation between
`T⁻` and `T⁺` is imposed. If `T⁻ < T⁺`, the intervening path can be any continuous connection.
If `f` is `C³` at the ends and satisfies the Łojasiewicz gradient inequality with
exponent `1 / 2` at each end, only the difference `f p - f x` near the negative end `p` and
`f x - f q` near the positive end `q` need to be controlled. The stronger two-sided
inequality holds in product coordinates at a point of a Morse–Bott critical manifold
(`TauCeti.exists_mul_abs_sub_le_norm_fderiv_sq_of_ker_le`). There is a threshold `δ₀ > 0`, smaller
than the rates of exponential convergence at both ends and than both spectral gaps, such that
every continuous weight of growth rate below `δ₀` with continuous slope tending to limits
in `(-δ₀, 0)` and `(0, δ₀)` meets both conditions. The extended operator is then
Fredholm of index
`morseIndex f p - morseIndex f q + dim ker Hess f(p)`. For a genuine negative gradient trajectory
from `C` to `D` this equals `λ_C - λ_D + dim C`, the expected dimension before dividing by
time translations. The local dimension interpretation requires a global solution at which the
trajectory equation is regular. The spectral gaps come from the
finiteness of the spectrum (`Module.End.eventually_nhdsNE_not_hasEigenvalue`).

For the weight `δ log (cosh s)`, of slope `δ tanh s`, this holds for every `0 < δ < δ₀`. The
threshold is assembled from a statement for explicitly given one-sided spectral gaps, which
assumes the weighted-tail condition instead of proving it
(`ContDiff.isFredholm_and_index_coprod_endTailL_hessianOperator`), and from its threshold
form below both spectral gaps, which holds at any critical points and still assumes the
weighted-tail condition
(`ContDiff.exists_isFredholm_and_index_coprod_endTailL_hessianOperator`). When `p` is a
nondegenerate critical point, the free variable at `-∞` vanishes and the index is the Morse count
`morseIndex f p - morseIndex f q`, with no `C³` or Łojasiewicz assumption at `p` beyond the global
`C²` hypothesis; the weighted-tail condition for the free variables at `q` is still assumed. When
`q` is nondegenerate too, the free variables vanish and the index agrees with that of the
unweighted linearized operator, `IsIntegralCurve.index_trajectoryOperator_hessianOperator`.

The threshold can be chosen uniformly over compact sets of ends. On compact sets `K⁻` and
`K⁺` of ends on each of which the nullity of the Hessian is locally constant, as on compact subsets
of two critical manifolds of a Morse–Bott function, the nonzero spectrum of the Hessian is bounded
away from zero uniformly (`IsCompact.exists_pos_forall_le_norm_of_hasEigenvalue`). If moreover `f`
is `C³` and satisfies the Łojasiewicz inequality at every point of `K⁻` and `K⁺`, and is constant
on each, continuous paths from `K⁻` to `K⁺` solving the equation near both ends converge at one
common exponential rate (`IsCompact.exists_pos_forall_norm_sub_le_mul_exp_atBot` and its
`atTop` counterpart). The admissible weight growth rate then comes from
`IsCompact.exists_forall_memLp_endTail_hessianOperator_atBot` and its `atTop` counterpart.
One threshold `δ₀ > 0` serves every such path. Every continuous weight of growth rate below
`δ₀` with continuous slope tending to limits in `(-δ₀, 0)` and `(0, δ₀)` meets the
weighted-tail condition and makes each extended operator Fredholm of index
`morseIndex f p - morseIndex f q + dim ker Hess f(p)`. The case of singletons gives the
statement for a single path.

## Main results

* `ContDiff.isFredholm_and_index_coprod_endTailL_hessianOperator`: for slopes with limits
  `δ⁻ < 0 < δ⁺` such that `Hess f(p)` has no eigenvalue in `[δ⁻, 0)` and `Hess f(q)` none in
  `(0, δ⁺]`, and weights meeting the weighted-tail condition, the extended operator is Fredholm of
  index `morseIndex f p - morseIndex f q + dim ker Hess f(p)`.
* `ContDiff.exists_isFredholm_and_index_coprod_endTailL_hessianOperator`: a threshold
  `δ₀ > 0`, below both spectral gaps, for which the same holds for every slope with limits in
  `(-δ₀, 0)` and `(0, δ₀)`, assuming the weighted-tail condition.
* `ContDiff.exists_forall_isFredholm_and_index_coprod_endTailL_hessianOperator_of_isCompact`: one
  threshold `δ₀ > 0` for all paths from a compact set `K⁻` to a compact set `K⁺`, on each of which
  the nullity of the Hessian is locally constant, assuming the weighted-tail condition.
* `IsCompact.exists_forall_memLp_endTail_and_isFredholm_and_index_coprod_endTailL_hessianOperator`:
  one threshold `δ₀ > 0` for all continuous paths from `K⁻` to `K⁺` solving the equation near
  both ends. Weights with growth and slope limits as above give the weighted-tail condition
  and the extended operators are Fredholm of index
  `morseIndex f p - morseIndex f q + dim ker Hess f(p)`.
* `ContDiff.exists_memLp_endTail_and_isFredholm_and_index_coprod_endTailL_hessianOperator`:
  the same for a single such path.
* `exists_memLp_endTail_and_isFredholm_and_index_coprod_endTailL_hessianOperator_log_cosh`
  (namespace `ContDiff`): the same for the weights `δ log (cosh s)` with `0 < δ < δ₀`.
* `exists_isFredholm_and_index_coprod_endTailL_hessianOperator_of_isNondegenerateCriticalPoint`
  (namespace `ContDiff`): from a nondegenerate critical point the extended operator is Fredholm
  of index `morseIndex f p - morseIndex f q`, assuming the weighted-tail condition at `q`.

## References

* F. Bourgeois, *A Morse–Bott approach to contact homology*, PhD thesis, Stanford, 2002,
  Chapter 4 (Fredholm theory with exponential weights below the spectral gap and free asymptotic
  variables).
* R. B. Lockhart and R. C. McOwen, *Elliptic differential operators on noncompact manifolds*,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) **12** (1985), 409–447.
-/

public section

open Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.WeakDerivStep
open scoped ENNReal Gradient Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {γ : ℝ → E} {p q : E}

namespace ContDiff

/-- **The Morse–Bott linearization with free endpoints, for given spectral gaps.** Let `γ` be a
continuous path, for instance a negative gradient trajectory, of a `C²` function `f` on a
finite-dimensional real inner product space, from `p` at `-∞` to `q` at `+∞`. Let `c` be a
continuous slope with limits `δ⁻ < 0` at `-∞` and `δ⁺ > 0` at `+∞`, such that `Hess f(p)` has no
eigenvalue in `[δ⁻, 0)` and `Hess f(q)` none in `(0, δ⁺]`. For any weight `w` and cutoffs `χ`
whose end tails of the free variables `v ∈ ker Hess f(p)` and `v ∈ ker Hess f(q)` lie in `L²` (the
hypothesis `hmem`), the trajectory operator `u ↦ u' + (Hess f(γ) - c) u` with these free variables
adjoined is Fredholm of index `morseIndex f p - morseIndex f q + dim ker Hess f(p)`.

No `C³` or Łojasiewicz assumption is made at the ends, beyond the global `C²` hypothesis: the
gaps and the weighted-tail condition are hypotheses, so this form can be applied with gaps chosen
uniformly over a family of trajectories. Such `δ⁻` and `δ⁺` exist by
`Module.End.exists_pos_forall_dist_lt_not_hasEigenvalue`. -/
theorem isFredholm_and_index_coprod_endTailL_hessianOperator
    (hf : ContDiff ℝ 2 f) (hγ : Continuous γ)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q))
    {c : ℝ → ℝ} {δminus δplus : ℝ} (hc : Continuous c) (hcbot : Tendsto c atBot (𝓝 δminus))
    (hctop : Tendsto c atTop (𝓝 δplus)) (hδminus : δminus < 0) (hδplus : 0 < δplus)
    (hgapminus : ∀ μ ∈ Ico δminus 0,
      ¬Module.End.HasEigenvalue (hessianOperator f p : E →ₗ[ℝ] E) μ)
    (hgapplus : ∀ μ ∈ Ioc 0 δplus,
      ¬Module.End.HasEigenvalue (hessianOperator f q : E →ₗ[ℝ] E) μ)
    {w : ℝ → ℝ} {χ : Fin 2 → ℝ → ℝ}
    (hmem : ∀ i, ∀ v ∈ ![LinearMap.ker (hessianOperator f p : E →ₗ[ℝ] E),
            LinearMap.ker (hessianOperator f q : E →ₗ[ℝ] E)] i,
      MemLp (endTail w (χ i) (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) v) 2)
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator f (γ s) - c s • ContinuousLinearMap.id ℝ E) :
    ((trajectoryOperator (p := 2) AL).coprod
        (endTailL w χ (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) hmem)).IsFredholm ∧
      ((trajectoryOperator (p := 2) AL).coprod
          (endTailL w χ (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) hmem)).index =
        (morseIndex f p : ℤ) - morseIndex f q +
          Module.finrank ℝ (LinearMap.ker (hessianOperator f p : E →ₗ[ℝ] E)) := by
  have hH := (hf.contDiff_hessianOperator (m := 0) (by norm_num)).continuous
  have hA : Continuous fun s ↦ hessianOperator f (γ s) := hH.comp hγ
  have hsymp := (hf.contDiffAt (x := p)).isSelfAdjoint_hessianOperator.isSymmetric
  have hsymq := (hf.contDiffAt (x := q)).isSelfAdjoint_hessianOperator.isSymmetric
  refine ⟨(isFredholm_trajectoryOperator_sub_smul_id hA hsymp hsymq ((hH.tendsto p).comp hbot)
    ((hH.tendsto q).comp htop) hc hcbot hctop (hgapminus δminus ⟨le_rfl, hδminus⟩)
    (hgapplus δplus ⟨hδplus, le_rfl⟩) AL hAL).coprod_of_finiteDimensional _, ?_⟩
  rw [index_coprod_endTailL_ker_eq_finrank_pointSpectralSubspace_sub_finrank_add hA hsymp hsymq
      ((hH.tendsto p).comp hbot) ((hH.tendsto q).comp htop) hc hcbot hctop hδminus hδplus
      hgapminus hgapplus hmem AL hAL,
    (hf.contDiffAt (x := p)).morseIndex_eq_finrank_pointSpectralSubspace,
    (hf.contDiffAt (x := q)).morseIndex_eq_finrank_pointSpectralSubspace]

/-- **A spectral-gap threshold for the Morse–Bott linearization.** Let `γ` be a continuous path,
for instance a negative gradient trajectory, of a `C²` function `f` on a finite-dimensional real
inner product space, from a critical point `p` at `-∞` to a critical point `q` at `+∞`. There is
a threshold `δ₀ > 0`, below the spectral gaps of `Hess f(p)` and `Hess f(q)` at zero, such that for
every continuous slope with limits in `(-δ₀, 0)` at `-∞` and `(0, δ₀)` at `+∞`, and every weight
and cutoffs meeting the weighted-tail condition `hmem` (which is assumed here), the extended
operator is Fredholm of index `morseIndex f p - morseIndex f q + dim ker Hess f(p)`. No `C³` or
Łojasiewicz assumption is made at the ends beyond the global `C²` hypothesis. -/
theorem exists_isFredholm_and_index_coprod_endTailL_hessianOperator
    (hf : ContDiff ℝ 2 f) (hγ : Continuous γ)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q)) :
    ∃ δ₀ > 0, ∀ {w c : ℝ → ℝ} {χ : Fin 2 → ℝ → ℝ} {δminus δplus : ℝ},
      Continuous c → Tendsto c atBot (𝓝 δminus) → Tendsto c atTop (𝓝 δplus) →
      -δ₀ < δminus → δminus < 0 → 0 < δplus → δplus < δ₀ →
      ∀ hmem (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))),
        AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
          (fun s ↦ hessianOperator f (γ s) - c s • ContinuousLinearMap.id ℝ E) →
        ((trajectoryOperator (p := 2) AL).coprod (endTailL
            (K := ![LinearMap.ker (hessianOperator f p : E →ₗ[ℝ] E),
              LinearMap.ker (hessianOperator f q : E →ₗ[ℝ] E)])
            w χ (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) hmem)).IsFredholm ∧
          ((trajectoryOperator (p := 2) AL).coprod (endTailL
            (K := ![LinearMap.ker (hessianOperator f p : E →ₗ[ℝ] E),
              LinearMap.ker (hessianOperator f q : E →ₗ[ℝ] E)])
            w χ (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) hmem)).index =
            (morseIndex f p : ℤ) - morseIndex f q +
              Module.finrank ℝ (LinearMap.ker (hessianOperator f p : E →ₗ[ℝ] E)) := by
  obtain ⟨εp, hεp, hgapp⟩ := Module.End.exists_pos_forall_dist_lt_not_hasEigenvalue
    (hessianOperator f p : E →ₗ[ℝ] E) 0
  obtain ⟨εq, hεq, hgapq⟩ := Module.End.exists_pos_forall_dist_lt_not_hasEigenvalue
    (hessianOperator f q : E →ₗ[ℝ] E) 0
  exact ⟨min εp εq, lt_min hεp hεq, fun hc hcbot hctop hδminus' hδminus hδplus hδplus' hmem AL hAL ↦
    hf.isFredholm_and_index_coprod_endTailL_hessianOperator hγ hbot htop hc hcbot hctop
      hδminus hδplus
      (fun μ hμ ↦ hgapp μ hμ.2.ne (by
        rw [Real.dist_0_eq_abs, abs_of_neg hμ.2]; linarith [hμ.1, min_le_left εp εq]))
      (fun μ hμ ↦ hgapq μ hμ.1.ne' (by
        rw [Real.dist_0_eq_abs, abs_of_pos hμ.1]; linarith [hμ.2, min_le_right εp εq]))
      hmem AL hAL⟩

/-- **A spectral-gap threshold uniform over compact sets of ends.** Let `f` be a `C²` function on
a finite-dimensional real inner product space, and `K⁻` and `K⁺` compact sets, for instance compact
subsets of two critical manifolds of a Morse–Bott function, on each of which the nullity of the
Hessian is locally constant (it suffices that near each `x` within the set it is eventually at
least its value at `x`). There is one threshold `δ₀ > 0`, below the nonzero spectrum of `Hess f(x)`
in absolute value for every `x ∈ K⁻ ∪ K⁺`, such that for every continuous path `γ` from a point
`p ∈ K⁻` at `-∞` to a point `q ∈ K⁺` at `+∞`, every continuous slope with limits in `(-δ₀, 0)` at
`-∞` and `(0, δ₀)` at `+∞`, and every weight and cutoffs meeting the weighted-tail condition `hmem`
(which is assumed here), the extended operator is Fredholm of index
`morseIndex f p - morseIndex f q + dim ker Hess f(p)`. The uniform gaps are
`IsCompact.exists_pos_forall_le_norm_of_hasEigenvalue`. -/
theorem exists_forall_isFredholm_and_index_coprod_endTailL_hessianOperator_of_isCompact
    (hf : ContDiff ℝ 2 f) {Kminus Kplus : Set E} (hKminus : IsCompact Kminus)
    (hKplus : IsCompact Kplus)
    (hkerminus : ∀ x ∈ Kminus, ∀ᶠ y in 𝓝[Kminus] x,
      Module.finrank ℝ (LinearMap.ker (hessianOperator f x : E →ₗ[ℝ] E)) ≤
        Module.finrank ℝ (LinearMap.ker (hessianOperator f y : E →ₗ[ℝ] E)))
    (hkerplus : ∀ x ∈ Kplus, ∀ᶠ y in 𝓝[Kplus] x,
      Module.finrank ℝ (LinearMap.ker (hessianOperator f x : E →ₗ[ℝ] E)) ≤
        Module.finrank ℝ (LinearMap.ker (hessianOperator f y : E →ₗ[ℝ] E))) :
    ∃ δ₀ > 0, ∀ {γ : ℝ → E} {p q : E}, p ∈ Kminus → q ∈ Kplus → Continuous γ →
      Tendsto γ atBot (𝓝 p) → Tendsto γ atTop (𝓝 q) →
      ∀ {w c : ℝ → ℝ} {χ : Fin 2 → ℝ → ℝ} {δminus δplus : ℝ},
      Continuous c → Tendsto c atBot (𝓝 δminus) → Tendsto c atTop (𝓝 δplus) →
      -δ₀ < δminus → δminus < 0 → 0 < δplus → δplus < δ₀ →
      ∀ hmem (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))),
        AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
          (fun s ↦ hessianOperator f (γ s) - c s • ContinuousLinearMap.id ℝ E) →
        ((trajectoryOperator (p := 2) AL).coprod (endTailL
            (K := ![LinearMap.ker (hessianOperator f p : E →ₗ[ℝ] E),
              LinearMap.ker (hessianOperator f q : E →ₗ[ℝ] E)])
            w χ (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) hmem)).IsFredholm ∧
          ((trajectoryOperator (p := 2) AL).coprod (endTailL
            (K := ![LinearMap.ker (hessianOperator f p : E →ₗ[ℝ] E),
              LinearMap.ker (hessianOperator f q : E →ₗ[ℝ] E)])
            w χ (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) hmem)).index =
            (morseIndex f p : ℤ) - morseIndex f q +
              Module.finrank ℝ (LinearMap.ker (hessianOperator f p : E →ₗ[ℝ] E)) := by
  have hH := (hf.contDiff_hessianOperator (m := 0) (by norm_num)).continuous
  have hsym (x : E) := (hf.contDiffAt (x := x)).isSelfAdjoint_hessianOperator.isSymmetric
  obtain ⟨εminus, hεminus, hgapminus⟩ :=
    hKminus.exists_pos_forall_le_norm_of_hasEigenvalue hH.continuousOn (fun x _ ↦ hsym x) hkerminus
  obtain ⟨εplus, hεplus, hgapplus⟩ :=
    hKplus.exists_pos_forall_le_norm_of_hasEigenvalue hH.continuousOn (fun x _ ↦ hsym x) hkerplus
  refine ⟨min εminus εplus, lt_min hεminus hεplus, fun hp hq hγ hbot htop _ _ _ _ _ hc hcbot hctop
    hδminus' hδminus hδplus hδplus' hmem AL hAL ↦
      hf.isFredholm_and_index_coprod_endTailL_hessianOperator hγ hbot htop hc hcbot hctop hδminus
        hδplus (fun μ hμ hμe ↦ ?_) (fun μ hμ hμe ↦ ?_) hmem AL hAL⟩
  · have := hgapminus _ hp μ hμe hμ.2.ne
    rw [Real.norm_eq_abs, abs_of_neg hμ.2] at this
    linarith [hμ.1, min_le_left εminus εplus]
  · have := hgapplus _ hq μ hμe hμ.1.ne'
    rw [Real.norm_eq_abs, abs_of_pos hμ.1] at this
    linarith [hμ.2, min_le_right εminus εplus]

/-- **A nondegenerate starting point.** Let `γ` be a continuous path, for instance a negative
gradient trajectory, of a `C²` function from a nondegenerate critical point `p` to a critical
point `q`. The Hessian at `p` has zero kernel, so the free endpoint variable at `-∞` vanishes,
and there is a threshold `δ₀ > 0` such that for every slope with limits in `(-δ₀, 0)` and
`(0, δ₀)`, and every weight and cutoffs meeting the weighted-tail condition `hmem` (which is
assumed here, and is vacuous at `p`), the extended operator is Fredholm of index
`morseIndex f p - morseIndex f q`. No `C³` or Łojasiewicz
assumption is made at `p` beyond the global `C²` hypothesis. When `q` is nondegenerate too, both
free endpoint variables vanish and the index agrees with that of the unweighted linearized operator,
`IsIntegralCurve.index_trajectoryOperator_hessianOperator`. -/
theorem exists_isFredholm_and_index_coprod_endTailL_hessianOperator_of_isNondegenerateCriticalPoint
    (hf : ContDiff ℝ 2 f) (hγ : Continuous γ)
    (hp : IsNondegenerateCriticalPoint f p) (hbot : Tendsto γ atBot (𝓝 p))
    (htop : Tendsto γ atTop (𝓝 q)) :
    ∃ δ₀ > 0, ∀ {w c : ℝ → ℝ} {χ : Fin 2 → ℝ → ℝ} {δminus δplus : ℝ},
      Continuous c → Tendsto c atBot (𝓝 δminus) → Tendsto c atTop (𝓝 δplus) →
      -δ₀ < δminus → δminus < 0 → 0 < δplus → δplus < δ₀ →
      ∀ hmem (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))),
        AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
          (fun s ↦ hessianOperator f (γ s) - c s • ContinuousLinearMap.id ℝ E) →
        ((trajectoryOperator (p := 2) AL).coprod (endTailL
            (K := ![LinearMap.ker (hessianOperator f p : E →ₗ[ℝ] E),
              LinearMap.ker (hessianOperator f q : E →ₗ[ℝ] E)])
            w χ (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) hmem)).IsFredholm ∧
          ((trajectoryOperator (p := 2) AL).coprod (endTailL
            (K := ![LinearMap.ker (hessianOperator f p : E →ₗ[ℝ] E),
              LinearMap.ker (hessianOperator f q : E →ₗ[ℝ] E)])
            w χ (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) hmem)).index =
            (morseIndex f p : ℤ) - morseIndex f q := by
  obtain ⟨δ₀, hδ₀, hgap⟩ := hf.exists_isFredholm_and_index_coprod_endTailL_hessianOperator hγ hbot
    htop
  refine ⟨δ₀, hδ₀, fun hc hcbot hctop hδminus' hδminus hδplus hδplus' hmem AL hAL ↦ ?_⟩
  have h := hgap hc hcbot hctop hδminus' hδminus hδplus hδplus' hmem AL hAL
  refine ⟨h.1, ?_⟩
  rw [h.2, LinearMap.ker_eq_bot.2 hp.isInvertible_hessianOperator.injective, finrank_bot,
    Nat.cast_zero, add_zero]

end ContDiff

namespace IsCompact

/-- **The Morse–Bott linearization with free endpoints, uniformly over compact families.** Let `f`
be a `C²` function on a finite-dimensional real inner product space, and `K⁻` and `K⁺` compact
sets on which `f` takes the values `a` and `b`, at each point of which `f` is `C³` and
satisfies a Łojasiewicz inequality with positive constant, bounding `lam * (f p - f x)` near
each `p ∈ K⁻` and `lam * (f x - f q)` near each `q ∈ K⁺` by `‖∇f x‖ ^ 2`. Assume the nullity of
the Hessian is locally constant on each set, as on compact pieces of two critical manifolds
of a Morse–Bott function. There is one threshold `δ₀ > 0`, below a common rate of exponential
convergence of the trajectories at their ends and below the nonzero spectrum of all the Hessians
at points of `K⁻ ∪ K⁺` in absolute value, with the following property. Let `γ` be any continuous
path from `p ∈ K⁻` at `-∞` to `q ∈ K⁺` at `+∞` solving the negative gradient equation on
`(-∞, T⁻)` and `(T⁺, ∞)` for arbitrary times `T⁻` and `T⁺`. Let `w` be a
continuous weight growing at most like `δ |s| + C` on the supports of the cutoffs, with `δ < δ₀`,
let `c` be a continuous slope with limits `δ⁻ ∈ (-δ₀, 0)` at `-∞` and `δ⁺ ∈ (0, δ₀)` at `+∞`, and
let `χ 0` and `χ 1` be `C¹` cutoffs bounded by `1`, with compactly supported derivatives, vanishing
on half-lines `(b₀, ∞)` and `(-∞, b₁)`. Then:

* the end tails of the free variables `v ∈ ker Hess f(p)` through `χ 0` and `v ∈ ker Hess f(q)`
  through `χ 1` lie in `L²`;
* the trajectory operator `u ↦ u' + (Hess f(γ) - c) u` from `W^{1,2}(ℝ, E)` to `L²(ℝ, E)` with
  these free variables adjoined is Fredholm of index
  `morseIndex f p - morseIndex f q + dim ker Hess f(p)`.

So one weight, for instance `δ log (cosh s)` with `0 < δ < δ₀`, serves every such path between the
two families. The common convergence rate comes from
`IsCompact.exists_pos_forall_norm_sub_le_mul_exp_atBot` and its `atTop` counterpart.
The admissible weight growth rate comes from
`IsCompact.exists_forall_memLp_endTail_hessianOperator_atBot` and its `atTop` counterpart,
and the common spectral gap from
`ContDiff.exists_forall_isFredholm_and_index_coprod_endTailL_hessianOperator_of_isCompact`. The
case of a single trajectory, with `K⁻ = {p}` and `K⁺ = {q}`, is
`ContDiff.exists_memLp_endTail_and_isFredholm_and_index_coprod_endTailL_hessianOperator`. -/
theorem exists_forall_memLp_endTail_and_isFredholm_and_index_coprod_endTailL_hessianOperator
    {Kminus Kplus : Set E} {a b : ℝ} (hKminus : IsCompact Kminus) (hKplus : IsCompact Kplus)
    (hf : ContDiff ℝ 2 f) (hf₃minus : ∀ p ∈ Kminus, ContDiffAt ℝ 3 f p)
    (hf₃plus : ∀ q ∈ Kplus, ContDiffAt ℝ 3 f q) (hfminus : ∀ p ∈ Kminus, f p = a)
    (hfplus : ∀ q ∈ Kplus, f q = b)
    (hlojminus : ∀ p ∈ Kminus, ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * (f p - f x) ≤ ‖∇ f x‖ ^ 2)
    (hlojplus : ∀ q ∈ Kplus, ∃ lam > 0, ∀ᶠ x in 𝓝 q, lam * (f x - f q) ≤ ‖∇ f x‖ ^ 2)
    (hkerminus : ∀ x ∈ Kminus, ∀ᶠ y in 𝓝[Kminus] x,
      Module.finrank ℝ (LinearMap.ker (hessianOperator f x : E →ₗ[ℝ] E)) ≤
        Module.finrank ℝ (LinearMap.ker (hessianOperator f y : E →ₗ[ℝ] E)))
    (hkerplus : ∀ x ∈ Kplus, ∀ᶠ y in 𝓝[Kplus] x,
      Module.finrank ℝ (LinearMap.ker (hessianOperator f x : E →ₗ[ℝ] E)) ≤
        Module.finrank ℝ (LinearMap.ker (hessianOperator f y : E →ₗ[ℝ] E))) :
    ∃ δ₀ > 0, ∀ {γ : ℝ → E} {p q : E} {Tminus Tplus : ℝ}, Continuous γ →
      IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Iio Tminus) →
      IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ioi Tplus) →
      p ∈ Kminus → q ∈ Kplus → Tendsto γ atBot (𝓝 p) → Tendsto γ atTop (𝓝 q) →
      ∀ {w c : ℝ → ℝ} {χ : Fin 2 → ℝ → ℝ} {δ C b₀ b₁ δminus δplus : ℝ},
      Continuous w → (∀ i, ∀ s ∈ Function.support (χ i), w s ≤ δ * |s| + C) → δ < δ₀ →
      Continuous c → Tendsto c atBot (𝓝 δminus) → Tendsto c atTop (𝓝 δplus) →
      -δ₀ < δminus → δminus < 0 → 0 < δplus → δplus < δ₀ →
      (∀ i, ContDiff ℝ 1 (χ i)) → (∀ i, HasCompactSupport (deriv (χ i))) →
      (∀ i s, |χ i s| ≤ 1) → Function.support (χ 0) ⊆ Iic b₀ →
      Function.support (χ 1) ⊆ Ici b₁ →
      (∀ i, ∀ v ∈ ![LinearMap.ker (hessianOperator f p : E →ₗ[ℝ] E),
          LinearMap.ker (hessianOperator f q : E →ₗ[ℝ] E)] i,
        MemLp (endTail w (χ i) (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) v) 2) ∧
      ∀ hmem (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))),
        AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
          (fun s ↦ hessianOperator f (γ s) - c s • ContinuousLinearMap.id ℝ E) →
        ((trajectoryOperator (p := 2) AL).coprod (endTailL (K := ![LinearMap.ker
            (hessianOperator f p : E →ₗ[ℝ] E), LinearMap.ker (hessianOperator f q : E →ₗ[ℝ] E)])
            w χ (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) hmem)).IsFredholm ∧
          ((trajectoryOperator (p := 2) AL).coprod (endTailL (K := ![LinearMap.ker
            (hessianOperator f p : E →ₗ[ℝ] E), LinearMap.ker (hessianOperator f q : E →ₗ[ℝ] E)])
            w χ (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) hmem)).index =
            (morseIndex f p : ℤ) - morseIndex f q +
              Module.finrank ℝ (LinearMap.ker (hessianOperator f p : E →ₗ[ℝ] E)) := by
  obtain ⟨κminus, hκminus, hmemminus⟩ :=
    hKminus.exists_forall_memLp_endTail_hessianOperator_atBot hf hf₃minus hfminus hlojminus
  obtain ⟨κplus, hκplus, hmemplus⟩ :=
    hKplus.exists_forall_memLp_endTail_hessianOperator_atTop hf hf₃plus hfplus hlojplus
  obtain ⟨ε, hε, hgap⟩ :=
    hf.exists_forall_isFredholm_and_index_coprod_endTailL_hessianOperator_of_isCompact hKminus
      hKplus hkerminus hkerplus
  -- The threshold lies below both rates of convergence and both spectral gaps.
  have h₁ : min (min κminus κplus) ε ≤ κminus := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : min (min κminus κplus) ε ≤ κplus := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : min (min κminus κplus) ε ≤ ε := min_le_right _ _
  refine ⟨min (min κminus κplus) ε, lt_min (lt_min hκminus hκplus) hε, ?_⟩
  intro γ p q Tminus Tplus hγ hminus hplus hp hq hbot htop w c χ δ C b₀ b₁ δminus δplus hw hwδ
    hδ hc hcbot hctop hδminus' hδminus hδplus hδplus' hχ hχ' hχ₁ hχ₀ hχ₁'
  exact ⟨Fin.forall_fin_two.2 ⟨fun v hv ↦ hmemminus hγ hminus hp hbot hw (hχ 0) (hχ' 0) (hχ₁ 0) hχ₀
    (hwδ 0) (hδ.trans_le h₁) (LinearMap.mem_ker.1 hv) 2 two_ne_zero, fun v hv ↦ hmemplus hγ hplus hq
    htop hw (hχ 1) (hχ' 1) (hχ₁ 1) hχ₁' (hwδ 1) (hδ.trans_le h₂) (LinearMap.mem_ker.1 hv) 2
    two_ne_zero⟩,
    hgap hp hq hγ hbot htop hc hcbot hctop ((neg_le_neg h₃).trans_lt hδminus') hδminus
      hδplus (hδplus'.trans_le h₃)⟩

end IsCompact

namespace ContDiff

/-- **The Morse–Bott linearization with free endpoints is Fredholm.** Let `γ` be a continuous
path in a finite-dimensional real inner product space solving the negative gradient equation
for a `C²` function `f` on two rays `(-∞, T⁻)` and `(T⁺, ∞)`. Suppose `γ` runs from
`p` at `-∞` to `q` at `+∞`, where `f` is `C³` and satisfies the Łojasiewicz inequalities
`lam * (f p - f x) ≤ ‖∇f x‖ ^ 2` near `p` and `lam * (f x - f q) ≤ ‖∇f x‖ ^ 2` near `q` for
some positive constant at each end. There is a threshold `δ₀ > 0` with the following property.
Let `w` be a continuous weight growing at most like `δ |s| + C` on the supports of the cutoffs,
with `δ < δ₀`. Let `c` be a continuous slope with limits `δ⁻ ∈ (-δ₀, 0)` at `-∞` and
`δ⁺ ∈ (0, δ₀)` at `+∞`. Let `χ 0` and `χ 1` be `C¹` cutoffs bounded by `1`, with compactly
supported derivatives, vanishing on half-lines `(b₀, ∞)` and `(-∞, b₁)`. Then:

* the end tails of the free variables `v ∈ ker Hess f(p)` through `χ 0` and `v ∈ ker Hess f(q)`
  through `χ 1` lie in `L²`;
* the trajectory operator `u ↦ u' + (Hess f(γ) - c) u` from `W^{1,2}(ℝ, E)` to `L²(ℝ, E)` with
  these free variables adjoined is Fredholm of index
  `morseIndex f p - morseIndex f q + dim ker Hess f(p)`.

For `c = w'` this is the linearization along `γ` on the spaces weighted by `exp w`, and the index
is `λ_C - λ_D + dim C` for a trajectory from a critical manifold `C` to a critical manifold `D`. -/
theorem exists_memLp_endTail_and_isFredholm_and_index_coprod_endTailL_hessianOperator
    (hf : ContDiff ℝ 2 f) {Tminus Tplus : ℝ} (hγ : Continuous γ)
    (hminus : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Iio Tminus))
    (hplus : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ioi Tplus))
    (hp : ContDiffAt ℝ 3 f p) (hq : ContDiffAt ℝ 3 f q)
    (hlojp : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * (f p - f x) ≤ ‖∇ f x‖ ^ 2)
    (hlojq : ∃ lam > 0, ∀ᶠ x in 𝓝 q, lam * (f x - f q) ≤ ‖∇ f x‖ ^ 2)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q)) :
    ∃ δ₀ > 0, ∀ {w c : ℝ → ℝ} {χ : Fin 2 → ℝ → ℝ} {δ C b₀ b₁ δminus δplus : ℝ},
      Continuous w → (∀ i, ∀ s ∈ Function.support (χ i), w s ≤ δ * |s| + C) → δ < δ₀ →
      Continuous c → Tendsto c atBot (𝓝 δminus) → Tendsto c atTop (𝓝 δplus) →
      -δ₀ < δminus → δminus < 0 → 0 < δplus → δplus < δ₀ →
      (∀ i, ContDiff ℝ 1 (χ i)) → (∀ i, HasCompactSupport (deriv (χ i))) →
      (∀ i s, |χ i s| ≤ 1) → Function.support (χ 0) ⊆ Iic b₀ →
      Function.support (χ 1) ⊆ Ici b₁ →
      (∀ i, ∀ v ∈ ![LinearMap.ker (hessianOperator f p : E →ₗ[ℝ] E),
          LinearMap.ker (hessianOperator f q : E →ₗ[ℝ] E)] i,
        MemLp (endTail w (χ i) (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) v) 2) ∧
      ∀ hmem (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))),
        AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
          (fun s ↦ hessianOperator f (γ s) - c s • ContinuousLinearMap.id ℝ E) →
        ((trajectoryOperator (p := 2) AL).coprod (endTailL (K := ![LinearMap.ker
            (hessianOperator f p : E →ₗ[ℝ] E), LinearMap.ker (hessianOperator f q : E →ₗ[ℝ] E)])
            w χ (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) hmem)).IsFredholm ∧
          ((trajectoryOperator (p := 2) AL).coprod (endTailL (K := ![LinearMap.ker
            (hessianOperator f p : E →ₗ[ℝ] E), LinearMap.ker (hessianOperator f q : E →ₗ[ℝ] E)])
            w χ (.id ℝ E) (fun s ↦ hessianOperator f (γ s)) hmem)).index =
            (morseIndex f p : ℤ) - morseIndex f q +
              Module.finrank ℝ (LinearMap.ker (hessianOperator f p : E →ₗ[ℝ] E)) := by
  -- The singleton case of the uniform statement: on a singleton the nullity is constant.
  have hker {x : E} : ∀ y ∈ ({x} : Set E), ∀ᶠ z in 𝓝[{x}] y,
      Module.finrank ℝ (LinearMap.ker (hessianOperator f y : E →ₗ[ℝ] E)) ≤
        Module.finrank ℝ (LinearMap.ker (hessianOperator f z : E →ₗ[ℝ] E)) := fun y hy ↦
    eventually_nhdsWithin_of_forall fun z hz ↦ by
      rw [Set.mem_singleton_iff.1 hy, Set.mem_singleton_iff.1 hz]
  exact (isCompact_singleton
    |>.exists_forall_memLp_endTail_and_isFredholm_and_index_coprod_endTailL_hessianOperator
      isCompact_singleton hf (by simpa using hp) (by simpa using hq)
      (fun _ h ↦ congrArg f (Set.mem_singleton_iff.1 h))
      (fun _ h ↦ congrArg f (Set.mem_singleton_iff.1 h)) (by simpa using hlojp)
      (by simpa using hlojq) hker hker).imp fun _ ⟨hδ₀, h⟩ ↦
        ⟨hδ₀, h hγ hminus hplus (Set.mem_singleton p) (Set.mem_singleton q) hbot htop⟩

/-- **The weights `δ log (cosh s)`.** Under the hypotheses of
`ContDiff.exists_memLp_endTail_and_isFredholm_and_index_coprod_endTailL_hessianOperator`,
there is a threshold `δ₀ > 0` such that for every `0 < δ < δ₀` the weight `δ log (cosh s)`, of
slope `δ tanh s`, meets the weighted-tail condition for the free variables `ker Hess f(p)` and
`ker Hess f(q)`, and the extended operator is Fredholm of index
`morseIndex f p - morseIndex f q + dim ker Hess f(p)`. -/
theorem exists_memLp_endTail_and_isFredholm_and_index_coprod_endTailL_hessianOperator_log_cosh
    (hf : ContDiff ℝ 2 f) {Tminus Tplus : ℝ} (hγ : Continuous γ)
    (hminus : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Iio Tminus))
    (hplus : IsIntegralCurveOn γ (fun _ x ↦ -∇ f x) (Ioi Tplus))
    (hp : ContDiffAt ℝ 3 f p) (hq : ContDiffAt ℝ 3 f q)
    (hlojp : ∃ lam > 0, ∀ᶠ x in 𝓝 p, lam * (f p - f x) ≤ ‖∇ f x‖ ^ 2)
    (hlojq : ∃ lam > 0, ∀ᶠ x in 𝓝 q, lam * (f x - f q) ≤ ‖∇ f x‖ ^ 2)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q)) :
    ∃ δ₀ > 0, ∀ {χ : Fin 2 → ℝ → ℝ} {δ b₀ b₁ : ℝ}, 0 < δ → δ < δ₀ →
      (∀ i, ContDiff ℝ 1 (χ i)) → (∀ i, HasCompactSupport (deriv (χ i))) →
      (∀ i s, |χ i s| ≤ 1) → Function.support (χ 0) ⊆ Iic b₀ →
      Function.support (χ 1) ⊆ Ici b₁ →
      (∀ i, ∀ v ∈ ![LinearMap.ker (hessianOperator f p : E →ₗ[ℝ] E),
            LinearMap.ker (hessianOperator f q : E →ₗ[ℝ] E)] i,
        MemLp (endTail (fun s ↦ δ * Real.log (Real.cosh s)) (χ i) (.id ℝ E)
          (fun s ↦ hessianOperator f (γ s)) v) 2) ∧
      ∀ hmem (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))),
        AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
          (fun s ↦ hessianOperator f (γ s) - (δ * Real.tanh s) • ContinuousLinearMap.id ℝ E) →
        ((trajectoryOperator (p := 2) AL).coprod (endTailL
            (K := ![LinearMap.ker (hessianOperator f p : E →ₗ[ℝ] E),
              LinearMap.ker (hessianOperator f q : E →ₗ[ℝ] E)])
            (fun s ↦ δ * Real.log (Real.cosh s)) χ (.id ℝ E)
            (fun s ↦ hessianOperator f (γ s)) hmem)).IsFredholm ∧
          ((trajectoryOperator (p := 2) AL).coprod (endTailL
            (K := ![LinearMap.ker (hessianOperator f p : E →ₗ[ℝ] E),
              LinearMap.ker (hessianOperator f q : E →ₗ[ℝ] E)])
            (fun s ↦ δ * Real.log (Real.cosh s)) χ (.id ℝ E)
            (fun s ↦ hessianOperator f (γ s)) hmem)).index =
            (morseIndex f p : ℤ) - morseIndex f q +
              Module.finrank ℝ (LinearMap.ker (hessianOperator f p : E →ₗ[ℝ] E)) := by
  obtain ⟨δ₀, hδ₀, h⟩ :=
    hf.exists_memLp_endTail_and_isFredholm_and_index_coprod_endTailL_hessianOperator hγ hminus
      hplus hp hq hlojp hlojq hbot htop
  refine ⟨δ₀, hδ₀, fun hδ hδδ₀ hχ hχ' hχ₁ hχ₀ hχ₁' ↦ h (C := 0)
    (continuous_const.mul (Real.continuous_cosh.log fun s ↦ (Real.cosh_pos s).ne'))
    (fun _ s _ ↦ by simpa using mul_le_mul_of_nonneg_left (Real.log_cosh_le_abs s) hδ.le) hδδ₀
    (continuous_const.mul Real.continuous_tanh)
    (by simpa using Real.tendsto_tanh_atBot.const_mul _)
    (by simpa using Real.tendsto_tanh_atTop.const_mul _) (neg_lt_neg hδδ₀) (neg_lt_zero.2 hδ) hδ
    hδδ₀ hχ hχ' hχ₁ hχ₀ hχ₁'⟩

end ContDiff
