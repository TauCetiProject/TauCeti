/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Boundary.Curved.VanishingMeanOscillation.Regularity
public import TauCeti.Analysis.PDE.Regularity.Boundary.LowerRange
import TauCeti.Analysis.Matrix.EuclideanLin.BoundedMeanOscillation
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Data.ENNReal.Holder

/-!
# The `W^{1,p}` Dirichlet problem below `2` for coefficients of vanishing mean oscillation

Let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`), and let
`a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, neither
symmetric nor continuous, whose operators `a(x)` have vanishing mean oscillation. Let `1 < p ≤ 2`,
and let `q ≥ 2` be the conjugate exponent. This file proves the `W^{1,p}` estimate, existence and
uniqueness for the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`,

with `F ∈ Lᵖ(Ω; ℝ^{n+1})`, which need not be square integrable.

* **The estimate.** There is a constant `C` such that every `u ∈ W^{1,p}_0(Ω)` with
  `∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)` with `∇v ∈ L^q(Ω)` satisfies
  `‖∇u‖_{Lᵖ(Ω)} ≤ C ‖F‖_{Lᵖ(Ω)}`
  (`TauCeti.PDE.exists_eLpNorm_gradient_le_of_memVMO_of_contDiff_graph_of_le_two`), and the same
  holds for solutions tested against `W^{1,q}_0(Ω)`
  (`exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_memVMO_of_contDiff_graph`, in the
  `TauCeti.PDE` namespace).
* **Existence.** For every `F ∈ Lᵖ(Ω; ℝ^{n+1})` there is `u ∈ W^{1,p}_0(Ω)` with
  `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)` and `‖∇u‖_{Lᵖ(Ω)} ≤ C ‖F‖_{Lᵖ(Ω)}`
  (`exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le_of_memVMO`, in the
  `TauCeti.PDE` namespace).
* **Well-posedness.** Two such solutions with the same datum are equal
  (`TauCeti.PDE.eq_of_forall_energyFormIntegral_eq_divergence_of_memVMO_of_contDiff_graph`), so the
  problem has exactly one solution in `W^{1,p}_0(Ω)`
  (`existsUnique_forall_energyFormIntegral_eq_divergence_of_memVMO_of_contDiff_graph`, in the
  `TauCeti.PDE` namespace).

Together with global `W^{1,p}` regularity for `2 < p < ∞`
(`TauCeti.PDE.exists_memLp_gradient_and_eLpNorm_le_of_memVMO_of_contDiff_graph`), this gives the
global gradient estimate for the Dirichlet problem on a bounded `C¹` domain with coefficients of
vanishing mean oscillation at every exponent `1 < p < ∞`, as in Auscher and Qafsaoui. For
coefficients continuous up to the boundary these are the theorems of
`TauCeti.Analysis.PDE.Regularity.Boundary.LowerRange`.

## The argument

As for continuous coefficients, the estimate is the dual of the regularity statement above `2`
applied to the adjoint problem
(`TauCeti.PDE.exists_eLpNorm_gradient_le_of_le_two_of_forall_memLp_gradient_transpose`). For a
bounded field `g` vanishing off a set of finite measure, the solution `v ∈ H¹₀(Ω)` of
`-∂ⱼ(aⁱʲ ∂ᵢv) = ∂ᵢgⁱ` has `‖∇v‖_{L^q} ≤ C ‖g‖_{L^q}`: for `q = 2` this is the energy estimate, and
for `q > 2` it is global `W^{1,q}` regularity for the coefficient `aᵀ`. That coefficient is
uniformly elliptic with the constants of `a`, and its operators, the adjoints of those of `a`,
again have vanishing mean oscillation (`Matrix.memVMO_toEuclideanCLM_transpose_iff`). Existence
follows by density
(`TauCeti.PDE.exists_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le`), and
uniqueness from the estimate with datum `0`
(`TauCeti.PDE.eq_of_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le`). The two
classes of test functions agree on a bounded Lipschitz domain
(`TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_isLipschitzDomain`).

## References

* N. G. Meyers, *An `Lᵖ`-estimate for the gradient of solutions of second order elliptic
  divergence equations*, Ann. Scuola Norm. Sup. Pisa **17** (1963), 189–206, Theorem 1 (the
  duality argument below `2`).
* P. Auscher, M. Qafsaoui, *Observations on `W^{1,p}` estimates for divergence elliptic equations
  with VMO coefficients*, Boll. Unione Mat. Ital. Sez. B (8) **5** (2002), 487–509.
-/

public section

open MeasureTheory Set TopologicalSpace Matrix
open scoped ENNReal NNReal InnerProductSpace Distributions Gradient

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The global `W^{1,p}` estimate on a bounded `C¹` domain for coefficients of vanishing mean
oscillation, `1 < p ≤ 2`.** Let `1 < p ≤ 2` with conjugate exponent `q`, and let `Ω ⊆ ℝ^{n+1}` be a
bounded open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`). Let `a` be a coefficient
matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, neither symmetric nor continuous,
whose operators `a(x)` have vanishing mean oscillation. There is a constant `C` such that every
`u ∈ W^{1,p}_0(Ω)` solving `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in the sense that `∫_Ω ⟪∇v, a ∇u⟫ = -∫_Ω ⟪F, ∇v⟫`
for every `v ∈ H¹₀(Ω)` with `∇v ∈ L^q(Ω)` satisfies

`‖∇u‖_{Lᵖ(Ω)} ≤ C ‖F‖_{Lᵖ(Ω)}`.

The constant depends on `Ω`, `p`, `λ`, `Λ` and `a`, but not on `u` or `F`. For coefficients
continuous up to the boundary this is
`TauCeti.PDE.exists_eLpNorm_gradient_le_of_continuousWithinAt_of_contDiff_graph_of_le_two`. -/
theorem exists_eLpNorm_gradient_le_of_memVMO_of_contDiff_graph_of_le_two
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2) {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ C : ℝ≥0, ∀ (u : W1p0 volume Ω p) (F : E → E),
      (∀ v : W1p0 volume Ω 2,
        MemLp (W1p.gradient (v : W1p volume Ω 2)) q (volume.restrict Ω) →
        ∫ x in Ω, matrixBilinearForm (a x) (W1p.gradient (v : W1p volume Ω 2) x)
          (W1p.gradient (u : W1p volume Ω p) x) =
            -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ) →
      eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
        C * eLpNorm F p (volume.restrict Ω) := by
  have hq_top : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  have ham : AEStronglyMeasurable a volume := aestronglyMeasurable_toEuclideanCLM_iff.1
    hvmo.memBMO.locallyIntegrable.aestronglyMeasurable
  -- Above `2`, the adjoint problem is regular: its coefficient `aᵀ` again has vanishing mean
  -- oscillation.
  exact exists_eLpNorm_gradient_le_of_le_two_of_forall_memLp_gradient_transpose hp2
    hΩ.measure_lt_top.ne (hell.mono_set (subset_univ _)) ham.restrict fun hq2 =>
      exists_memLp_gradient_and_eLpNorm_le_of_memVMO_of_contDiff_graph hq2 hq_top hΩ hbdry
        (memVMO_toEuclideanCLM_transpose_iff.2 hvmo) hell.transpose

/-- **The global `W^{1,p}` estimate on a bounded `C¹` domain for coefficients of vanishing mean
oscillation, `1 < p ≤ 2`, against `W^{1,q}_0` test functions.** Let `1 < p ≤ 2` with conjugate
exponent `q`, and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary
(`Set.HasC1GraphBoundary`). Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with
constants `λ, Λ`, neither symmetric nor continuous, whose operators `a(x)` have vanishing mean
oscillation. There is a constant `C` such that every `u ∈ W^{1,p}_0(Ω)` solving
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in the sense that `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)`
satisfies `‖∇u‖_{Lᵖ(Ω)} ≤ C ‖F‖_{Lᵖ(Ω)}`. -/
theorem exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_memVMO_of_contDiff_graph
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ C : ℝ≥0, ∀ (u : W1p0 volume Ω p) (F : E → E),
      (∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
          (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
        -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ) →
      eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
        C * eLpNorm F p (volume.restrict Ω) := by
  have hq : 2 ≤ q :=
    not_lt.1 fun h => (ENNReal.HolderConjugate.two_lt (p := q) (q := p) h).not_ge hp2
  have hq_top : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  obtain ⟨C, hC⟩ := exists_eLpNorm_gradient_le_of_memVMO_of_contDiff_graph_of_le_two
    (q := q) hp hp2 hΩ hbdry hvmo hell
  exact ⟨C, fun u F hu => hC u F ((forall_energyFormIntegral_eq_iff_of_isLipschitzDomain
    (hbdry.hasLipschitzGraphBoundary.isLipschitzDomain (n := n) (by simp)) hΩ hq hq_top a F _).1
      hu)⟩

/-- **The Dirichlet problem on a bounded `C¹` domain with `Lᵖ` divergence data and coefficients of
vanishing mean oscillation, `1 < p ≤ 2`.** Let `1 < p ≤ 2` with conjugate exponent `q`, and let
`Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary (`Set.HasC1GraphBoundary`). Let `a` be
a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic with constants `λ, Λ`, neither symmetric nor
continuous, whose operators `a(x)` have vanishing mean oscillation. There is a constant `C` such
that for every `F ∈ Lᵖ(Ω; ℝ^{n+1})`, which need not be square integrable, the problem
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in `Ω`, `u = 0` on `∂Ω`, has a solution `u ∈ W^{1,p}_0(Ω)` in the sense that
`a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)`, with

`‖∇u‖_{Lᵖ(Ω)} ≤ C ‖F‖_{Lᵖ(Ω)}`. -/
theorem exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le_of_memVMO
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) :
    ∃ C : ℝ≥0, ∀ F : E → E, MemLp F p (volume.restrict Ω) →
      ∃ u : W1p0 volume Ω p,
        (∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
            (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
          -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ) ∧
        eLpNorm (W1p.gradient (u : W1p volume Ω p)) p (volume.restrict Ω) ≤
          C * eLpNorm F p (volume.restrict Ω) := by
  have ham : AEStronglyMeasurable a volume := aestronglyMeasurable_toEuclideanCLM_iff.1
    hvmo.memBMO.locallyIntegrable.aestronglyMeasurable
  obtain ⟨C, hC⟩ := exists_eLpNorm_gradient_le_of_memVMO_of_contDiff_graph_of_le_two
    (q := q) hp hp2 hΩ hbdry hvmo hell
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  refine ⟨C, fun F hF => exists_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le
    (q := q) hp2 (hell.mono_set (subset_univ _)) ham.restrict hΩ.measure_lt_top.ne
    ENNReal.coe_ne_top (fun {G w} _ hw => ?_) hF⟩
  -- The `H¹₀(Ω)` solution `w`, read in `W^{1,p}_0(Ω)`, satisfies the estimate.
  have hle := hC (W1p0.ofExponentLEL hp2 w) G fun v _ => by
    rw [W1p0.coe_ofExponentLEL, W1p.coeFn_gradient_ofExponentLE, ← hw v,
      energyFormH1_zero_zero_eq_setIntegral]
  rwa [W1p0.coe_ofExponentLEL, W1p.coeFn_gradient_ofExponentLE] at hle

/-- **Uniqueness for the Dirichlet problem on a bounded `C¹` domain with divergence data and
coefficients of vanishing mean oscillation, `1 < p ≤ 2`.** Let `1 < p ≤ 2` with conjugate exponent
`q`, and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary
(`Set.HasC1GraphBoundary`). Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic,
whose operators `a(x)` have vanishing mean oscillation. If `u₁, u₂ ∈ W^{1,p}_0(Ω)` both solve
`-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in the sense that `a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)`, then
`u₁ = u₂`. -/
theorem eq_of_forall_energyFormIntegral_eq_divergence_of_memVMO_of_contDiff_graph
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) {F : E → E} {u₁ u₂ : W1p0 volume Ω p}
    (hu₁ : ∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
        (jetField (u₁ : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
      -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ)
    (hu₂ : ∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
        (jetField (u₂ : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
      -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ) :
    u₁ = u₂ := by
  have ham : AEStronglyMeasurable a volume := aestronglyMeasurable_toEuclideanCLM_iff.1
    hvmo.memBMO.locallyIntegrable.aestronglyMeasurable
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_memVMO_of_contDiff_graph (q := q)
      hp hp2 hΩ hbdry hvmo hell
  exact eq_of_forall_energyFormIntegral_eq_divergence_of_eLpNorm_gradient_le
    (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2) (hell.mono_set (subset_univ _)) ham.restrict hC
    hu₁ hu₂

/-- **Well-posedness of the Dirichlet problem on a bounded `C¹` domain with `Lᵖ` divergence data
and coefficients of vanishing mean oscillation, `1 < p ≤ 2`.** Let `1 < p ≤ 2` with conjugate
exponent `q`, and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C¹` graph boundary
(`Set.HasC1GraphBoundary`). Let `a` be a coefficient matrix on `ℝ^{n+1}`, uniformly elliptic,
neither symmetric nor continuous, whose operators `a(x)` have vanishing mean oscillation. For every
`F ∈ Lᵖ(Ω; ℝ^{n+1})`, which need not be square integrable, the problem `-∂ᵢ(aⁱʲ ∂ⱼu) = ∂ᵢFⁱ` in
`Ω`, `u = 0` on `∂Ω`, has exactly one solution `u ∈ W^{1,p}_0(Ω)` in the sense that
`a(u, v) = -∫_Ω ⟪F, ∇v⟫` for every `v ∈ W^{1,q}_0(Ω)`. It obeys the estimate
`exists_eLpNorm_gradient_le_of_forall_energyFormIntegral_eq_of_memVMO_of_contDiff_graph`, in the
`TauCeti.PDE` namespace. -/
theorem existsUnique_forall_energyFormIntegral_eq_divergence_of_memVMO_of_contDiff_graph
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp : 1 < p) (hp2 : p ≤ 2)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (hbdry : (Ω : Set E).HasC1GraphBoundary)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hvmo : MemVMO (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) volume) {lam Lam : ℝ}
    (hell : UniformlyEllipticOn univ a lam Lam) {F : E → E} (hF : MemLp F p (volume.restrict Ω)) :
    ∃! u : W1p0 volume Ω p, ∀ v : W1p0 volume Ω q, energyFormIntegral (volume.restrict Ω) a 0 0
        (jetField (u : W1p volume Ω p)) (jetField (v : W1p volume Ω q)) =
      -∫ x in Ω, ⟪F x, W1p.gradient (v : W1p volume Ω q) x⟫_ℝ := by
  obtain ⟨_, hex⟩ :=
    exists_forall_energyFormIntegral_eq_divergence_and_eLpNorm_gradient_le_of_memVMO (q := q) hp
      hp2 hΩ hbdry hvmo hell
  obtain ⟨u, hu, -⟩ := hex F hF
  exact ⟨u, hu, fun w hw =>
    eq_of_forall_energyFormIntegral_eq_divergence_of_memVMO_of_contDiff_graph hp hp2 hΩ hbdry hvmo
      hell hw hu⟩

end PDE

end TauCeti
