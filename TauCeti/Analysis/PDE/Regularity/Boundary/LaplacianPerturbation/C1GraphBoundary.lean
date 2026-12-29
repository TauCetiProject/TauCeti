/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Graph.Patch
public import TauCeti.Analysis.PDE.Regularity.Boundary.LaplacianPerturbation
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.PDE.Regularity.Boundary.GraphGradientLp
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Analysis.Sobolev.LipschitzDomain.MeasureDensity
import TauCeti.Analysis.Sobolev.W1p.Hardy
import TauCeti.Topology.MetricSpace.Bounded

/-!
# The Laplacian is `W^{1,q}`-regular on a bounded `C¹` domain

Meyers' perturbation argument
(`TauCeti.Analysis.PDE.Regularity.Boundary.LaplacianPerturbation`) proves the `W^{1,p}` theory of
`-div (a ∇u) = div F` near `p = 2`, for measurable uniformly elliptic `a`, on every domain `Ω` of
finite measure on which the Laplacian is `W^{1,q}`-regular for some `q > 2`: every `w ∈ H¹₀(Ω)`
solving `-Δw = -div H` with `H ∈ L^q(Ω)` has `‖∇w‖_q ≤ K ‖H‖_q`
(`TauCeti.PDE.LaplacianW1qRegular`). The range of exponents and the constants are explicit in `K`
and the ellipticity ratio. For the solutions of the Dirichlet problem below `2` in the usual weak
sense, the argument also asks that such a `w` have the gradient of an element of `W^{1,q}_0(Ω)`
(`TauCeti.PDE.LaplacianW1q0Regular`).

This file proves that both hypotheses hold on every bounded open set `Ω ⊆ ℝ^{n+1}` with `C¹` graph
boundary (`Set.HasC1GraphBoundary`), for every finite `q > 2`:

* `TauCeti.PDE.exists_laplacianW1qRegular_of_hasC1GraphBoundary`: there is `K` with
  `LaplacianW1qRegular volume Ω q K`. This is the global `W^{1,q}` estimate up to a `C¹` boundary
  (`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph`) for
  the identity coefficient field.
* `TauCeti.PDE.exists_laplacianW1q0Regular_of_hasC1GraphBoundary`: there is `K` with
  `LaplacianW1q0Regular volume Ω q K`. A bounded `C¹` domain is a Lipschitz domain, and on a
  bounded Lipschitz domain `W^{1,q}`-regularity implies `W^{1,q}_0`-regularity with the same
  constant (`TauCeti.PDE.laplacianW1q0Regular_of_isLipschitzDomain`): the complement has positive
  density at its points up to a fixed scale
  (`Set.IsLipschitzDomain.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff`), and on such a
  set an element of `H¹₀(Ω)` whose gradient lies in `L^q(Ω)` lies in `W^{1,q}_0(Ω)`
  (`TauCeti.W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff`).

So the explicit-constant form of Meyers' Theorem 1 applies on bounded `C¹` domains. In particular,
for measurable `a`, uniformly elliptic in the inverse-coercive sense
(`TauCeti.PDE.IsUniformlyEllipticAE`), the Dirichlet problem for `-div (a ∇u) = div F` is well posed
in `W^{1,p'}_0(Ω)` for `2 - ε < p' < 2`, with `‖∇u‖_{p'} ≤ C ‖F‖_{p'}`
(`exists_forall_existsUnique_energyFormIntegral_eq_and_eLpNorm_gradient_le_of_hasC1GraphBoundary`).
Some regularity of the boundary is needed for the second hypothesis: on the punctured disc it fails
(see `TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_laplacianW1q0Regular`).

## References

* N. G. Meyers, *An `Lᵖ`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa **17** (1963), 189–206, Theorem 1.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Distributions Gradient

namespace TauCeti

namespace PDE

/-- **`W^{1,q}`-regularity implies `W^{1,q}_0`-regularity on a bounded Lipschitz domain.** Let
`Ω` be a bounded Lipschitz domain and `1 ≤ q < ∞`. If the Laplacian is `W^{1,q}`-regular on `Ω`
with constant `K` (`TauCeti.PDE.LaplacianW1qRegular`), it is `W^{1,q}_0`-regular on `Ω` with the
same constant (`TauCeti.PDE.LaplacianW1q0Regular`). The complement of `Ω` has positive density at
its points up to a fixed scale
(`Set.IsLipschitzDomain.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff`), so an element
of `H¹₀(Ω)` whose gradient lies in `L^q(Ω)` lies in `W^{1,q}_0(Ω)`
(`TauCeti.W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff`). -/
theorem laplacianW1q0Regular_of_isLipschitzDomain {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ ι)}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {K : ℝ≥0} (hq_top : q ≠ ⊤)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (hLip : (Ω : Set (EuclideanSpace ℝ ι)).IsLipschitzDomain F)
    (hlap : LaplacianW1qRegular mu Ω q K) : LaplacianW1q0Regular mu Ω q K := by
  -- The complement of the Lipschitz domain `Ω` has positive density up to the scale `1`.
  obtain ⟨θ, hθ, hdens⟩ := hLip.exists_pos_mul_measureReal_ball_le_measureReal_ball_diff
    (μ := mu) hΩ.isCompact_frontier one_pos
  refine laplacianW1q0Regular_iff.2 ⟨hlap, fun w hw H hwH hH => ?_⟩
  have hwq : MemLp (W1p.gradient w) q (mu.restrict Ω) :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2 <|
      (hlap.eLpNorm_gradient_le hw hwH hH).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top hH.eLpNorm_lt_top)
  obtain ⟨u, hu0, -, hug⟩ :=
    W1p.exists_mem_w1p0Submodule_value_gradient_ae_eq_of_measureReal_ball_diff hq_top hΩ hθ
      one_pos hdens hw hwq
  exact ⟨⟨u, hu0⟩, hug⟩

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The Laplacian is `W^{1,q}`-regular on a bounded `C¹` domain.** Let `Ω ⊆ ℝ^{n+1}` be a
bounded open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`) and let `2 < q < ∞`. There
is a constant `K` such that every `w ∈ H¹₀(Ω)` solving `-Δw = -div H` against test functions, with
`H ∈ L^q(Ω; ℝ^{n+1})`, has `‖∇w‖_{L^q(Ω)} ≤ K ‖H‖_{L^q(Ω)}`
(`TauCeti.PDE.LaplacianW1qRegular`). So Meyers' perturbation theorems, such as
`TauCeti.PDE.memLp_gradient_and_eLpNorm_gradient_le_of_laplacianW1qRegular`, hold on `Ω`. -/
theorem exists_laplacianW1qRegular_of_hasC1GraphBoundary {q : ℝ≥0∞} (hq : 2 < q)
    (hq_top : q ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC1GraphBoundary) :
    ∃ K : ℝ≥0, LaplacianW1qRegular volume Ω q K := by
  -- The case `a = 1` of the global `W^{1,q}` estimate up to a `C¹` boundary.
  obtain ⟨K, hK⟩ :=
    exists_memLp_gradient_and_eLpNorm_le_of_continuousWithinAt_of_contDiff_graph hq hq_top hΩ hbdry
      aestronglyMeasurable_const (fun _ _ => continuousWithinAt_const)
      (uniformlyEllipticOn_const_one_one _)
  exact ⟨K, laplacianW1qRegular_iff.2 fun w hw H hwH hH => (hK w H hw hwH hH).2⟩

/-- **The Laplacian is `W^{1,q}_0`-regular on a bounded `C¹` domain.** Let `Ω ⊆ ℝ^{n+1}` be a
bounded open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`) and let `2 < q < ∞`. There
is a constant `K` such that every `w ∈ H¹₀(Ω)` solving `-Δw = -div H` against test functions,
with `H ∈ L^q(Ω; ℝ^{n+1})`, has `‖∇w‖_{L^q(Ω)} ≤ K ‖H‖_{L^q(Ω)}` and the gradient of an element of
`W^{1,q}_0(Ω)` (`TauCeti.PDE.LaplacianW1q0Regular`). So Meyers' well-posedness below `2` for the
usual weak solutions,
`existsUnique_forall_energyFormIntegral_eq_divergence_of_laplacianW1q0Regular` in the
`TauCeti.PDE` namespace, holds on `Ω`. -/
theorem exists_laplacianW1q0Regular_of_hasC1GraphBoundary {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 2 < q) (hq_top : q ≠ ⊤) {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (hbdry : (Ω : Set E).HasC1GraphBoundary) :
    ∃ K : ℝ≥0, LaplacianW1q0Regular volume Ω q K := by
  obtain ⟨K, hK⟩ := exists_laplacianW1qRegular_of_hasC1GraphBoundary hq hq_top hΩ hbdry
  exact ⟨K, laplacianW1q0Regular_of_isLipschitzDomain (F := EuclideanSpace ℝ (Fin n)) hq_top hΩ
    (hbdry.hasLipschitzGraphBoundary.isLipschitzDomain (n := n) (by simp)) hK⟩

/-- **Meyers' Theorem 1 below `2` on a bounded `C¹` domain.** Let `Ω ⊆ ℝ^{n+1}` be a bounded open
set with `C¹` graph boundary (`Set.HasC1GraphBoundary`) and let `0 < λ ≤ Λ`. There are `0 < ε < 1`
and `C`, depending only on `Ω`, `λ` and `Λ`, with the following property. Let `a` be measurable and
uniformly elliptic on `Ω` in the inverse-coercive sense with constants `λ, Λ`, not necessarily
symmetric, and let `2 - ε < p' < 2` have Hölder conjugate `p`. Then for every
`F ∈ L^{p'}(Ω; ℝ^{n+1})` the Dirichlet problem `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`, has
exactly one solution `u ∈ W^{1,p'}_0(Ω)`, tested against every `v ∈ W^{1,p}_0(Ω)`, and
`‖∇u‖_{p'} ≤ C ‖F‖_{p'}`. This is
`exists_forall_existsUnique_energyFormIntegral_eq_and_eLpNorm_gradient_le_of_laplacianW1q0Regular`
with `q = 3`. -/
theorem
    exists_forall_existsUnique_energyFormIntegral_eq_and_eLpNorm_gradient_le_of_hasC1GraphBoundary
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ≥0, ∀ {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
      IsUniformlyEllipticAE volume (Ω : Set E) a lam Lam →
      AEStronglyMeasurable a (volume.restrict Ω) →
      ∀ {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p'.HolderConjugate p],
      ENNReal.ofReal (2 - ε) < p' → p' < 2 → ∀ {F : E → E}, MemLp F p' (volume.restrict Ω) →
      (∃! u : W1p0 volume Ω p', ∀ v : W1p0 volume Ω p, energyFormIntegral (volume.restrict Ω) a 0 0
        (jetField (u : W1p volume Ω p')) (jetField (v : W1p volume Ω p)) =
          -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω p) x⟫_ℝ) ∧
      ∀ u : W1p0 volume Ω p', (∀ v : W1p0 volume Ω p, energyFormIntegral (volume.restrict Ω) a 0 0
        (jetField (u : W1p volume Ω p')) (jetField (v : W1p volume Ω p)) =
          -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω p) x⟫_ℝ) →
        eLpNorm (W1p.gradient (u : W1p volume Ω p')) p' (volume.restrict Ω) ≤
          C * eLpNorm F p' (volume.restrict Ω) := by
  have h3 : (2 : ℝ≥0∞) < 3 := by norm_num
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨K, hK⟩ := exists_laplacianW1q0Regular_of_hasC1GraphBoundary h3 (by simp) hΩ hbdry
  obtain ⟨ε, hε, C, hC⟩ :=
    exists_forall_existsUnique_energyFormIntegral_eq_and_eLpNorm_gradient_le_of_laplacianW1q0Regular
      (ι := Fin (n + 1)) (mu := volume) h3 K hlam hle
  exact ⟨ε, hε, C, hC hΩ.measure_lt_top.ne hK⟩

end PDE

end TauCeti
