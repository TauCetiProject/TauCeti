/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.FlatBoundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables
import TauCeti.Analysis.PDE.Regularity.HigherOrder
import TauCeti.Analysis.PDE.Regularity.Interior.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Flattening
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Bounds
import TauCeti.Analysis.Sobolev.Wkp.ClosedGraph
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Topology.Instances.Matrix

/-!
# `H²` and `H^{m+2}` regularity up to a curved boundary

Let `Ω ⊆ ℝⁿ` be open, let `a` be uniformly elliptic and Lipschitz, let `b, c ∈ L∞(Ω)` and
`f ∈ L²(Ω)`, and let `u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = f` in `Ω`.

This file proves that `u` is `H²` up to every part of `∂Ω` that is a `C^{1,1}` graph and on which
`u` vanishes
(`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_locallyLipschitz_fderiv_graph`),
and hence that the weak solution `u ∈ H¹₀(Ω)` of the Dirichlet problem on a bounded open set with
`C^{1,1}` boundary lies in `H²(Ω)`
(`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_locallyLipschitz_fderiv_graph`). A
`C^{1,1}` boundary is described as in Evans, Appendix C.1, with a weaker height: near each
boundary point, in rigid coordinates `e : ℝⁿ ≃ ℝ × E` centred there, `Ω` is the region above the
graph of a differentiable function `γ : E → ℝ` with locally Lipschitz derivative and `γ 0 = 0`,
inside a normal cylinder. Every `C²` boundary is of this kind. The regularity comes with the global
estimate `‖u‖_{H²(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖f‖_{L²(Ω)})`, in the namespace `TauCeti.PDE`
`UniformlyEllipticOn.exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph`,
with `C` depending only on `Ω` and the coefficients. Evans and Gilbarg–Trudinger assume a `C²`
boundary; Grisvard proves the `C^{1,1}` case for the Dirichlet problem.

Each derivative of the data buys one more derivative of the solution when the boundary allows
it. Let `m ≥ 0`. If the boundary portion is the graph of a `C^{m+2}` function, the entries of `a`
are of class `C^{m+1}` up to it and `u` solves `-∂ᵢ(aⁱʲ ∂ⱼu) = F` with `F ∈ W^{m,2}(Ω)`, then `u`
is `H^{m+2}` up to that portion
(`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiff_graph`). On a
bounded open set with `C^{m+2}` boundary, with `a` of class `C^{m+1}` and `b`, `c` of class `Cᵐ`
up to the boundary, the weak solution `u ∈ H¹₀(Ω)` of the Dirichlet problem for
`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = F` with `F ∈ W^{m,2}(Ω)` lies in `H^{m+2}(Ω)`
(`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_of_contDiff_graph`), with the global
estimate `‖u‖_{H^{m+2}(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖F‖_{W^{m,2}(Ω)})`
(`TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_norm_value_of_value_eq_value_of_contDiff_graph`).
This is Evans, §6.3.2, Theorem 5, whose hypotheses are a `C^{m+2}` boundary and coefficients of
class `C^{m+1}` up to it; here `b` and `c` need only be `Cᵐ`. The case `m = 0` is the `H²` theorem
above.

## The argument

The classical proof (Evans, §6.3.2, Theorem 4) flattens the boundary. Only first derivatives of
the flattening enter the weak form of the equation, and only Lipschitz bounds on its second
derivatives enter the rest of the argument, which is why a `C^{1,1}` boundary suffices.

* **Flattening.** The shear `Ψ(t, y) = (t - γ y, y)` and its inverse `Φ`, conjugated by `e`, are
  changes of variables of order one with Jacobian one
  (`TauCeti.exists_isChangeOfVariables_of_contDiff`), `Φ` maps the half-space
  `{0 < (e x).fst}` near the boundary point onto `Ω` near it, fixing the boundary point
  (`TauCeti.exists_isChangeOfVariables_halfSpace_of_contDiff_graph`), and the derivative of `Ψ` is
  locally Lipschitz (`TauCeti.locallyLipschitz_fderiv_graphFlattening_conj`).
* **The transformed equation.** The function `u ∘ Φ` is a weak solution of an equation of the same
  form on the flat side (`TauCeti.PDE.energyFormH1_compL_eq_setIntegral`), whose principal
  coefficient is again uniformly elliptic (`TauCeti.PDE.UniformlyEllipticOn.pullbackPrincipal`) and
  Lipschitz (`TauCeti.PDE.exists_uniformlyEllipticOn_and_lipschitzOnWith_pullbackPrincipal`), since
  `Φ` and `DΨ ∘ Φ` are Lipschitz on compact convex sets, and whose lower-order terms and right-hand
  side stay bounded and square integrable. Zero boundary values are carried along by cutting off
  near the image of the support and pulling back.
* **The flat case.** Near the flat boundary, `u ∘ Φ` is `H²`
  (`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_halfSpace`), and
  precomposing with `Ψ`, whose derivative is Lipschitz on compact sets
  (`TauCeti.Wkp.compOfLipschitzFDerivL`), carries this back to `u` near the boundary point. For a
  `C^{m+2}` boundary the same step is precomposition with a change of variables of order `m + 2`
  (`TauCeti.Wkp.compL`).
* **Gluing.** On a bounded domain finitely many such neighbourhoods, together with balls inside
  `Ω` where interior regularity applies
  (`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_locallyLipschitzOn`), cover
  the compact closure, and the local second derivatives glue
  (`TauCeti.Wkp.exists_value_ae_eq_of_isCompact`).
* **The estimate.** The pairs `(u, f)` of a weak solution `u ∈ H¹₀(Ω)` of `L u = f` and its
  datum `f ∈ L²(Ω)` form a closed subspace of `H¹(Ω) × L²(Ω)` (`TauCeti.PDE.dirichletGraph`,
  `TauCeti.PDE.isClosed_dirichletGraph`), and so do the pairs `(w, f)` with
  `w ∈ W^{2,2}(Ω)` whose first-order part solves `L u = f`. Forgetting the second derivatives maps
  the second space continuously onto the first, by the regularity theorem, so the open mapping
  theorem (`ContinuousLinearMap.exists_preimage_norm_le`) bounds `‖w‖_{W^{2,2}}` by
  `C (‖u‖_{H¹} + ‖f‖_{L²})`. Gårding's inequality applied to the equation tested against `u`
  bounds `‖u‖_{H¹}` by `‖u‖_{L²}` and `‖f‖_{L²}`
  (`TauCeti.PDE.UniformlyEllipticOn.norm_le_of_isWeakSolutionDirichlet_of_norm_le`). The
  constant is not explicit; as in Evans's theorem, it depends only on `Ω` and the coefficients.
* **Higher derivatives.** For a `C^{m+2}` boundary the flattening and its inverse are `C^{m+2}`
  and are changes of variables of order `m + 2`. The transformed principal coefficient, built from
  `a ∘ Φ` and `DΨ ∘ Φ`, is then `C^{m+1}`
  (`TauCeti.PDE.contDiffOn_pullbackPrincipal_apply`), which is what the flat model
  `TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_halfSpace` asks of it; the
  transformed right-hand side is
  `F ∘ Φ ∈ W^{m,2}` (`TauCeti.PDE.energyFormH1_w1pCompL_restrictL_eq_setIntegral`), and the flat
  `H^{m+2}` theorem applies to `u ∘ Φ`; precomposing with `Ψ` in `W^{m+2,2}` carries this back.
  Interior points are covered by interior `H^{m+2}` regularity
  (`TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn`), and the local
  pieces glue. Lower-order terms are moved to the right-hand side by induction on `m`: once
  `u ∈ H^{m+2}(Ω)`, the forcing `F - ⟨b, ∇u⟩ - c u` of the principal equation lies in
  `W^{m+1,2}(Ω)` when `F` does
  (`TauCeti.PDE.exists_wkp_forcing_energyFormH1_principal_eq_of_contDiffOn`), so
  `u ∈ H^{m+3}(Ω)`. The global `H^{m+2}` estimate follows from regularity as the `H²` one does:
  the closed graph theorem (`TauCeti.Wkp.exists_norm_le_of_forall_exists_value_ae_eq`) bounds
  `‖u‖_{H^{m+2}}` by `‖u‖_{H¹} + ‖F‖_{W^{m,2}}`, and Gårding's inequality removes the gradient of
  `u`.

## Main declarations

* `TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_locallyLipschitz_fderiv_graph`:
  local `H²` regularity near a `C^{1,1}` boundary portion on which the solution vanishes.
* `TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_locallyLipschitz_fderiv_graph`: `H²`
  regularity of the Dirichlet problem on a bounded open set with `C^{1,1}` boundary.
* The global `H²` estimate in terms of `‖u‖_{H¹}` and `‖f‖_{L²}`, in the namespace `TauCeti.PDE`:
  `UniformlyEllipticOn.exists_lowerOrder_eq_and_norm_le_of_locallyLipschitz_fderiv_graph`.
* The global `H²` estimate in terms of `‖u‖_{L²}` and `‖f‖_{L²}` (Evans, §6.3.2, Theorem 4, for a
  `C²` boundary), in the namespace `TauCeti.PDE`:
  `UniformlyEllipticOn.exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph`
* `TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiff_graph`: local
  `H^{m+2}` regularity near a `C^{m+2}` boundary portion on which the solution vanishes.
* `TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_of_contDiff_graph`: `H^{m+2}` regularity
  of the Dirichlet problem on a bounded open set with `C^{m+2}` boundary (Evans, §6.3.2,
  Theorem 5).
* `TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_norm_value_of_value_eq_value_of_contDiff_graph`:
  the global `H^{m+2}` estimate in terms of `‖u‖_{L²}` and `‖F‖_{W^{m,2}}`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.3.2, Theorems 4 and 5, and
  Appendix C.1.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.12.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, §2.2.2, Theorem 2.2.2.3 (`H²` regularity
  of the Dirichlet problem on domains with `C^{1,1}` boundary).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace NNReal

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

section Local

variable [DecidableEq ι] {Omega W : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {lam Lam : ℝ} {K : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq ι] in
/-- **Pushing local regularity forward along a straightening chart.** Let `Φ` and `Ψ` be mutually
inverse changes of variables of order one between open sets `U'` and `U`, with Jacobian
determinants at least one in absolute value, such that precomposition with `Ψ` carries `W^{k,2}`
into `W^{k,2}` on every open set lying in a compact subset of `U`. Let `closedBall y₀ r ⊆ U'`, let
`O = U ∩ Ψ⁻¹ B(y₀, r)`, and let `Φ` map `Ω'` into `Ω ∩ O`, with `Ψ` mapping `Ω ∩ O` back into `Ω'`.
If `u ∘ Φ` is `W^{k,2}` on `Ω' ∩ B(y₀, r / 2)`, then `u` is `W^{k,2}` on `Ω ∩ V` for the open
neighbourhood `V = U ∩ Ψ⁻¹ B(y₀, r / 2)` of `Φ y₀`. -/
private theorem exists_value_eq_value_restrictL_of_push {k : ℕ}
    {U' U O Ω' : Opens (EuclideanSpace ℝ ι)} {Φ Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {L : ℝ} (hΦ : Wkp.IsChangeOfVariables 1 U' U Φ L 1)
    (hΨ : Wkp.IsChangeOfVariables 1 U U' Ψ L 1)
    (hpush : ∀ K : Set (EuclideanSpace ℝ ι), IsCompact K → K ⊆ U →
      ∀ A B : Opens (EuclideanSpace ℝ ι), (A : Set (EuclideanSpace ℝ ι)) ⊆ K → MapsTo Ψ A B →
      ∀ w : Wkp mu B 2 k, ∃ w' : Wkp mu A 2 k,
        Wkp.value k w' =ᵐ[mu.restrict A] fun y => Wkp.value k w (Ψ y))
    (hΨΦ : ∀ x, Ψ (Φ x) = x) (hΦΨ : ∀ y, Φ (Ψ y) = y) (hΨc : Continuous Ψ)
    {y₀ : EuclideanSpace ℝ ι} (hy₀ : y₀ ∈ (U' : Set (EuclideanSpace ℝ ι))) {r : ℝ} (hr : 0 < r)
    (hrB : closedBall y₀ r ⊆ (U' : Set (EuclideanSpace ℝ ι)))
    (hO : (O : Set (EuclideanSpace ℝ ι)) = (U : Set (EuclideanSpace ℝ ι)) ∩ Ψ ⁻¹' ball y₀ r)
    (hΦ' : Wkp.IsChangeOfVariables 1 Ω' (Omega ⊓ O) Φ L 1)
    (hΨmaps : MapsTo Ψ (Omega ⊓ O : Opens (EuclideanSpace ℝ ι)) Ω') {u : W1p mu Omega 2}
    {w'' : Wkp mu (Ω' ⊓ ⟨ball y₀ (r / 2), isOpen_ball⟩) 2 k}
    (hw'' : Wkp.value k w'' = W1p.value (W1p.restrictL inf_le_left
      (hΦ'.w1pCompL ENNReal.ofNat_ne_top (W1p.restrictL inf_le_left u)))) :
    ∃ V : Opens (EuclideanSpace ℝ ι), Φ y₀ ∈ V ∧
      ∃ w : Wkp mu (Omega ⊓ V) 2 k, Wkp.value k w = W1p.value (W1p.restrictL inf_le_left u) := by
  let V : Opens (EuclideanSpace ℝ ι) := ⟨U ∩ Ψ ⁻¹' ball y₀ (r / 2),
    hΨc.continuousOn.isOpen_inter_preimage U.isOpen isOpen_ball⟩
  have hVO : Omega ⊓ V ≤ Omega ⊓ O := fun y hy => ⟨hy.1, hO.symm.subset
    ⟨hy.2.1, mem_preimage.2 (ball_subset_ball (half_le_self hr.le) hy.2.2)⟩⟩
  have hΨV := hΨ.mono_set (U₁ := Omega ⊓ V) (V₁ := Ω' ⊓ ⟨ball y₀ (r / 2), isOpen_ball⟩)
    (fun y hy => (hO.subset (hVO hy).2).1) fun y hy => ⟨hΨmaps (hVO hy), hy.2.2⟩
  -- `Ω ∩ V` lies in the compact set `Φ (closedBall y₀ r) ⊆ U`, on which `Ψ` pushes `w''` forward.
  obtain ⟨w', hw'⟩ := hpush _ ((isCompact_closedBall y₀ r).image_of_continuousOn
      (hΦ.contDiffOn.continuousOn.mono hrB)) (image_subset_iff.2 fun x hx => hΦ.mapsTo (hrB hx))
    (Omega ⊓ V) _ (fun y hy => ⟨Ψ y,
      ball_subset_closedBall (ball_subset_ball (half_le_self hr.le) hy.2.2), hΦΨ y⟩) hΨV.mapsTo w''
  exact ⟨V, ⟨hΦ.mapsTo hy₀, by rw [mem_preimage, hΨΦ]; exact mem_ball_self (half_pos hr)⟩, w',
    Wkp.value_eq_value_restrictL_of_w1pCompL ENNReal.ofNat_ne_top inf_le_left hΦ' hΨV
      (fun y _ => hΦΨ y) hw'' hw'⟩

omit [DecidableEq ι] in
/-- **Transferring local regularity across a straightened boundary portion.** Let `Φ` and `Ψ` be
mutually inverse continuous maps which are changes of variables of order one between open sets
`U'` and `U`, with Jacobian determinants at least one in absolute value, such that `Φ` maps the
part of `U'` in the half-space `H = {c₀ < ⟪x, ν⟫}` onto `Ω ∩ U`, and such that precomposition
with `Ψ` carries `W^{k,2}` into `W^{k,2}` on every open set lying in a compact subset of `U`. Let
`y₀ ∈ U'` lie in the closure of `H`, with `Φ y₀ ∈ W`, and let `u ∈ H¹(Ω)` vanish on `∂Ω ∩ W`.
Suppose that for every small ball `B = B(y₀, r)` and open `Ω' ⊆ B` with `Ω' ∩ B = H ∩ B`
nonempty, the function `u ∘ Φ`, which vanishes on `∂Ω' ∩ B`, is `W^{k,2}` on `Ω' ∩ V''` for every
open `V''` with compact closure in `B`. Then `u` is `W^{k,2}` on `Ω ∩ V` for an open neighbourhood
`V` of `Φ y₀`. -/
private theorem exists_value_eq_value_restrictL_of_isChangeOfVariables_of_flat {k : ℕ}
    {U' U : Opens (EuclideanSpace ℝ ι)}
    {Φ Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ}
    (hΦ : Wkp.IsChangeOfVariables 1 U' U Φ L 1) (hΨ : Wkp.IsChangeOfVariables 1 U U' Ψ L 1)
    (hpush : ∀ K : Set (EuclideanSpace ℝ ι), IsCompact K → K ⊆ U →
      ∀ A B : Opens (EuclideanSpace ℝ ι), (A : Set (EuclideanSpace ℝ ι)) ⊆ K → MapsTo Ψ A B →
      ∀ w : Wkp mu B 2 k, ∃ w' : Wkp mu A 2 k,
        Wkp.value k w' =ᵐ[mu.restrict A] fun y => Wkp.value k w (Ψ y))
    (hΨΦ : ∀ x, Ψ (Φ x) = x) (hΦΨ : ∀ y, Φ (Ψ y) = y) (hΦc : Continuous Φ) (hΨc : Continuous Ψ)
    {ν : EuclideanSpace ℝ ι} (hν : ν ≠ 0) {c₀ : ℝ}
    (himage : Φ '' ({x | c₀ < ⟪x, ν⟫_ℝ} ∩ U') = (Omega : Set (EuclideanSpace ℝ ι)) ∩ U)
    {y₀ : EuclideanSpace ℝ ι} (hy₀ : y₀ ∈ (U' : Set (EuclideanSpace ℝ ι)))
    (hy₀H : y₀ ∈ closure {x | c₀ < ⟪x, ν⟫_ℝ}) (hy₀W : Φ y₀ ∈ W) {u : W1p mu Omega 2}
    (hu0 : ∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ W → ∃ v : W1p0 mu Omega 2,
        W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x => ψ x * W1p.value u x)
    (hflat : ∀ [Nonempty ι] (H : Opens (EuclideanSpace ℝ ι)), (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) →
      ∀ r, closedBall y₀ r ⊆ (U' : Set (EuclideanSpace ℝ ι)) ∩ Φ ⁻¹' W →
      ∀ Ω' D : Opens (EuclideanSpace ℝ ι), (Ω' : Set (EuclideanSpace ℝ ι)) ⊆ ball y₀ r →
      (Ω' : Set (EuclideanSpace ℝ ι)) ∩ ball y₀ r = (H : Set (EuclideanSpace ℝ ι)) ∩ ball y₀ r →
      ((Ω' : Set (EuclideanSpace ℝ ι)) ∩ ball y₀ r).Nonempty →
      ∀ (hD : D ≤ Omega) (hΦ' : Wkp.IsChangeOfVariables 1 Ω' D Φ L 1),
      Wkp.IsChangeOfVariables 1 D Ω' Ψ L 1 →
      MapsTo Φ Ω' ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) →
      (∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ ball y₀ r → ∃ v : W1p0 mu Ω' 2,
          W1p.value (v : W1p mu Ω' 2) =ᵐ[mu.restrict Ω'] fun x =>
            ψ x * W1p.value (hΦ'.w1pCompL ENNReal.ofNat_ne_top (W1p.restrictL hD u)) x) →
      ∀ V'' : Opens (EuclideanSpace ℝ ι), IsCompact (closure (V'' : Set (EuclideanSpace ℝ ι))) →
        closure (V'' : Set (EuclideanSpace ℝ ι)) ⊆ ball y₀ r →
        ∃ w : Wkp mu (Ω' ⊓ V'') 2 k, Wkp.value k w = W1p.value
          (W1p.restrictL inf_le_left (hΦ'.w1pCompL ENNReal.ofNat_ne_top (W1p.restrictL hD u)))) :
    ∃ V : Opens (EuclideanSpace ℝ ι), Φ y₀ ∈ V ∧
      ∃ w : Wkp mu (Omega ⊓ V) 2 k, Wkp.value k w = W1p.value (W1p.restrictL inf_le_left u) := by
  -- `ι` is nonempty, since `ν ≠ 0`.
  have : Nonempty ι := not_isEmpty_iff.1 fun _ => hν (by ext i; exact isEmptyElim i)
  let H : Opens (EuclideanSpace ℝ ι) := ⟨{x | c₀ < ⟪x, ν⟫_ℝ}, isOpen_lt continuous_const
    (continuous_id.inner continuous_const)⟩
  -- A closed ball about `y₀` in `U'` on which `Φ` lands in `W`.
  obtain ⟨r, hr, hrB⟩ := nhds_basis_closedBall.mem_iff.1
    ((U'.isOpen.inter (W.isOpen.preimage hΦc)).mem_nhds ⟨hy₀, hy₀W⟩)
  -- The flat domain `Ω' = H ∩ B(y₀, r)` and the curved one `D = Ω ∩ O`, `O = U ∩ Ψ⁻¹ B(y₀, r)`.
  let B'' : Opens (EuclideanSpace ℝ ι) := ⟨ball y₀ r, isOpen_ball⟩
  let Ω' : Opens (EuclideanSpace ℝ ι) := H ⊓ B''
  have hBU' : (B'' : Set (EuclideanSpace ℝ ι)) ⊆ U' :=
    ball_subset_closedBall.trans (hrB.trans inter_subset_left)
  obtain ⟨O, hO, hΦB, hΦ', hΨk, -⟩ := exists_isChangeOfVariables_inf_of_image_eq (H := H) hΦ hΨ
    (fun x _ => hΨΦ x) (fun y _ => hΦΨ y) himage hBU'
  replace hO : (O : Set (EuclideanSpace ℝ ι)) = (U : Set (EuclideanSpace ℝ ι)) ∩ Ψ ⁻¹' ball y₀ r :=
    hO
  let D : Opens (EuclideanSpace ℝ ι) := Omega ⊓ O
  have hOW : (O : Set (EuclideanSpace ℝ ι)) ⊆ W := fun y hy => by
    have h := (hrB (ball_subset_closedBall (hO.subset hy).2)).2
    rwa [mem_preimage, hΦΨ] at h
  have hΦmaps : MapsTo Φ Ω' D := hΦ'.mapsTo
  have hΨmaps : MapsTo Ψ D Ω' := hΨk.mapsTo
  -- `u ∘ Φ` vanishes on `∂Ω' ∩ B(y₀, r)`.
  have hu0' := hΦ'.exists_w1p0_value_ae_eq_mul_value_w1pCompL ENNReal.ofNat_ne_top
    hΦc.continuousOn hΨc.continuousOn hΨmaps (fun x _ => hΨΦ x) hΦB.mapsTo
    (fun χ hχ hχc hχs => hu0 χ hχ hχc (hχs.trans hOW))
  -- Regularity near the flat boundary, on `Ω' ∩ B(y₀, r / 2)`.
  let V'' : Opens (EuclideanSpace ℝ ι) := ⟨ball y₀ (r / 2), isOpen_ball⟩
  obtain ⟨z, hzH, hz⟩ := Metric.mem_closure_iff.1 hy₀H r hr
  obtain ⟨w'', hw''⟩ := hflat H (fun _ => Iff.rfl) r hrB Ω' D (fun _ hx => hx.2)
    (by rw [Opens.coe_inf, inter_assoc]; exact congrArg _ (inter_self _))
    ⟨z, ⟨hzH, mem_ball_comm.1 hz⟩, mem_ball_comm.1 hz⟩ inf_le_left hΦ'
    hΨk (fun x hx => ⟨(hΦmaps hx).1, hOW (hΦmaps hx).2⟩) hu0' V''
    ((isCompact_closedBall y₀ (r / 2)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall)
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hr)))
  -- Push forward to a neighbourhood of `Φ y₀`.
  exact exists_value_eq_value_restrictL_of_push hΦ hΨ hpush hΨΦ hΦΨ hΨc hy₀ hr
    (hrB.trans inter_subset_left) hO hΦ' hΨmaps hw''

/-- **Local `H²` regularity near a straightened boundary portion.** Let `Φ` and `Ψ` be mutually
inverse changes of variables of order one between open sets `U'` and `U`, with Jacobian
determinants at least one in absolute value, such that the derivative of `Ψ` is locally Lipschitz
on `U` and `Φ` maps the part of `U'` in the half-space `H = {c₀ < ⟪x, ν⟫}` onto `Ω ∩ U`. Let
`y₀ ∈ U'` lie in the closure of `H`, with `Φ y₀ ∈ W`. Under the hypotheses of
`UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_locallyLipschitz_fderiv_graph`, `u` is
`H²` on `Ω ∩ V` for an open neighbourhood `V` of `Φ y₀`. -/
private theorem exists_lowerOrder_eq_restrictL_of_isChangeOfVariables
    {U' U : Opens (EuclideanSpace ℝ ι)} {Φ Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ}
    (hΦ : Wkp.IsChangeOfVariables 1 U' U Φ L 1) (hΨ : Wkp.IsChangeOfVariables 1 U U' Ψ L 1)
    (hΨM : LocallyLipschitzOn U (fderiv ℝ Ψ))
    (hΨΦ : ∀ x, Ψ (Φ x) = x) (hΦΨ : ∀ y, Φ (Ψ y) = y) (hΦc : Continuous Φ) (hΨc : Continuous Ψ)
    {ν : EuclideanSpace ℝ ι} (hν : ν ≠ 0) {c₀ : ℝ}
    (himage : Φ '' ({x | c₀ < ⟪x, ν⟫_ℝ} ∩ U') = (Omega : Set (EuclideanSpace ℝ ι)) ∩ U)
    {y₀ : EuclideanSpace ℝ ι} (hy₀ : y₀ ∈ (U' : Set (EuclideanSpace ℝ ι)))
    (hy₀H : y₀ ∈ closure {x | c₀ < ⟪x, ν⟫_ℝ}) (hy₀W : Φ y₀ ∈ W)
    (ha : UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x))
      ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W))
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hu0 : ∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ W → ∃ v : W1p0 mu Omega 2,
        W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x => ψ x * W1p.value u x) :
    ∃ V : Opens (EuclideanSpace ℝ ι), Φ y₀ ∈ V ∧
      ∃ w : Wkp mu (Omega ⊓ V) 2 2, Wkp.lowerOrder 1 w = W1p.restrictL inf_le_left u := by
  -- Precomposition with `Ψ`, whose derivative is Lipschitz on compact subsets of `U`, preserves
  -- `W^{2,2}` there.
  have hpush (K : Set (EuclideanSpace ℝ ι)) (hK : IsCompact K) (hKU : K ⊆ U)
      (A B : Opens (EuclideanSpace ℝ ι)) (hAK : (A : Set (EuclideanSpace ℝ ι)) ⊆ K)
      (hmaps : MapsTo Ψ A B) (w : Wkp mu B 2 2) : ∃ w' : Wkp mu A 2 2,
        Wkp.value 2 w' =ᵐ[mu.restrict A] fun y => Wkp.value 2 w (Ψ y) := by
    obtain ⟨M, hM⟩ := (hΨM.mono hKU).exists_lipschitzOnWith_of_compact hK
    have hΨA := hΨ.mono_set (fun y hy => hKU (hAK hy)) hmaps
    exact ⟨Wkp.compOfLipschitzFDerivL hΨA (hM.mono hAK) ENNReal.ofNat_ne_top w,
      Wkp.value_compOfLipschitzFDerivL_ae hΨA (hM.mono hAK) ENNReal.ofNat_ne_top w⟩
  obtain ⟨V, hV, w, hw⟩ := exists_value_eq_value_restrictL_of_isChangeOfVariables_of_flat
    hΦ hΨ hpush hΨΦ hΦΨ hΦc hΨc hν himage hy₀ hy₀H hy₀W hu0
    fun H hH r hrB Ω' D _ hΩU hne hD hΦ' hΨ' hΦmaps hu0' V'' hV hVU => by
      -- On the flat side, `u ∘ Φ` solves an equation of the same form, with uniformly elliptic
      -- and Lipschitz principal coefficient.
      obtain ⟨hb', hc', f', hu₁⟩ := exists_forall_energyFormH1_compL_restrictL_eq (mu := mu) hD
        hΦ' hΨ' (fun x _ => hΨΦ x) (fun y _ => hΦΨ y) hb hc hu
      obtain ⟨lam', Lam', K', hellip, hK'⟩ :=
        exists_uniformlyEllipticOn_and_lipschitzOnWith_pullbackPrincipal hΦ hΨ hΨM
          (fun x _ => hΨΦ x) (fun y _ => hΦΨ y) (isCompact_closedBall y₀ r)
          (convex_closedBall y₀ r) (hrB.trans inter_subset_left)
          (fun x (hx : x ∈ (Ω' : Set (EuclideanSpace ℝ ι)) ∩ ball y₀ r) =>
            ball_subset_closedBall hx.2)
          hne (fun x hx => hΦmaps hx.1) ha hK
      -- `H²` regularity near the flat boundary.
      obtain ⟨w'', hw''⟩ := UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_halfSpace
        (H := H) (U := ⟨ball y₀ r, isOpen_ball⟩) hν hH hΩU hellip hK' hb' hc' hu₁ hu0' hV hVU
      exact ⟨w'', by rw [← Wkp.value_lowerOrder_one, hw'']⟩
  exact ⟨V, hV, w, W1p.ext_value (by rw [Wkp.value_lowerOrder_one, hw])⟩

/-- **Local `H²` regularity near a `C^{1,1}` boundary portion.** Let `Ω` be open, and suppose that
in rigid coordinates `e` centred at `x₀ = e⁻¹ 0`, inside the normal cylinder of half-height `h₀` and
radius `r₀`, `Ω` is the region above the graph of a differentiable function `γ` with locally
Lipschitz derivative and `γ 0 = 0`; a `C²` function is an instance. Let `W` be
an open neighbourhood of `x₀`, let `a` be uniformly elliptic on `Ω ∩ W`, with `x ↦ a(x)` Lipschitz
on `Ω ∩ W` in the operator norm of its bilinear forms, let `b, c ∈ L∞(Ω)`, and let `u ∈ H¹(Ω)` be
a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = f` in `Ω`, with `f ∈ L²(Ω)`,

such that `ψ u ∈ H¹₀(Ω)` for every smooth `ψ` compactly supported in `W`: `u` vanishes on
`∂Ω ∩ W`. Then there is an open neighbourhood `V` of `x₀` such that the restriction of `u` to
`Ω ∩ V` is the first-order part of an element of `W^{2,2}(Ω ∩ V)`. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_locallyLipschitz_fderiv_graph
    {e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {h₀ r₀ : ℝ} (hh₀ : 0 < h₀)
    (hr₀ : 0 < r₀) (hγ0 : γ 0 = 0) (hγ : Differentiable ℝ γ) (hDγ : LocallyLipschitz (fderiv ℝ γ))
    (hgraph : ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : e.symm 0 ∈ W)
    (ha : UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x))
      ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W))
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hu0 : ∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ W → ∃ v : W1p0 mu Omega 2,
        W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x => ψ x * W1p.value u x) :
    ∃ V : Opens (EuclideanSpace ℝ ι), e.symm 0 ∈ V ∧
      ∃ w : Wkp mu (Omega ⊓ V) 2 2, Wkp.lowerOrder 1 w = W1p.restrictL inf_le_left u := by
  -- Flatten the boundary: `Φ` maps the flat side `U'` into `U`, inverse to `Ψ`, and fixes `x₀`;
  -- `Φ` and `Ψ` are `C¹`, and the derivative of `Ψ` is locally Lipschitz.
  have hγ1 : ContDiff ℝ 1 γ := contDiff_one_iff_fderiv.2 ⟨hγ, hDγ.continuous⟩
  obtain ⟨U', U, L, ν, c₀, hΦ, hΨ, hν, himage, hx₀U', hx₀H, hΦx₀⟩ :=
    exists_isChangeOfVariables_halfSpace_of_contDiff_graph le_rfl hh₀ hr₀ hγ0 hγ1 hgraph
  have h := exists_lowerOrder_eq_restrictL_of_isChangeOfVariables hΦ hΨ
    (locallyLipschitz_fderiv_graphFlattening_conj hγ hDγ).locallyLipschitzOn
    (fun x => by simp [-graphFlattening_apply, -graphFlattening_symm_apply])
    (fun y => by simp [-graphFlattening_apply, -graphFlattening_symm_apply])
    (e.symm.continuous.comp ((graphFlattening γ hγ.continuous).symm.continuous.comp e.continuous))
    (e.symm.continuous.comp ((graphFlattening γ hγ.continuous).continuous.comp e.continuous)) hν
    himage hx₀U' hx₀H (by rwa [hΦx₀]) ha hK hb hc hu hu0
  rwa [hΦx₀] at h

/-- **`H²` regularity up to a `C^{1,1}` boundary.** Let `Ω` be a bounded open set with `C^{1,1}`
boundary: at every boundary point `x`, in rigid coordinates `e` with `e x = 0`, inside a normal
cylinder, `Ω` is the region above the graph of a differentiable function `γ` with locally Lipschitz
derivative and `γ 0 = 0`; a `C²` boundary is an instance. Let `a` be uniformly
elliptic on `Ω` and Lipschitz on `Ω` in the operator norm of its bilinear forms, let
`b, c ∈ L∞(Ω)`, and let `u ∈ H¹₀(Ω)` be a weak solution of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = f` in `Ω`, `u = 0` on `∂Ω`, with `f ∈ L²(Ω)`.

Then `u ∈ H²(Ω)`: it is the first-order part of an element of `W^{2,2}(Ω)`. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_of_locallyLipschitz_fderiv_graph
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ Differentiable ℝ γ ∧
          LocallyLipschitz (fderiv ℝ γ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2} (hu0 : u ∈ w1p0Submodule mu Omega 2)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) :
    ∃ w : Wkp mu Omega 2 2, Wkp.lowerOrder 1 w = u := by
  -- Every point of `closure Ω` has a neighbourhood `V` with `u ∈ H²(Ω ∩ V)`.
  have hloc (x : EuclideanSpace ℝ ι) (hx : x ∈ closure (Omega : Set (EuclideanSpace ℝ ι))) :
      ∃ V : Opens (EuclideanSpace ℝ ι), x ∈ V ∧
        ∃ w : Wkp mu (Omega ⊓ V) 2 2, Wkp.lowerOrder 1 w = W1p.restrictL inf_le_left u := by
    by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ ι))
    · -- Interior points, by interior regularity on a small ball.
      obtain ⟨ρ, hρ, hρΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Omega.isOpen.mem_nhds hxΩ)
      have hcl : closure ((Omega ⊓ ⟨ball x ρ, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) :
          Set (EuclideanSpace ℝ ι)) ⊆ closedBall x ρ :=
        (closure_mono inter_subset_right).trans closure_ball_subset_closedBall
      exact ⟨⟨ball x ρ, isOpen_ball⟩, mem_ball_self hρ,
        ha.exists_lowerOrder_eq_restrictL_of_locallyLipschitzOn
          (fun _ _ => ⟨K, _, self_mem_nhdsWithin, hK⟩) hb hc hu
          ((isCompact_closedBall x ρ).of_isClosed_subset isClosed_closure hcl) (hcl.trans hρΩ)⟩
    · -- Boundary points, by flattening the boundary.
      obtain ⟨e, γ, h₀, r₀, hex, hh₀, hr₀, hγ0, hγ, hDγ, hgraph⟩ :=
        hbdry x ⟨hx, by rwa [Omega.isOpen.interior_eq]⟩
      have hx₀ : e.symm 0 = x := by rw [← hex, e.symm_apply_apply]
      obtain ⟨V, hV, hw⟩ := (ha.mono_set inter_subset_left)
        |>.exists_lowerOrder_eq_restrictL_of_locallyLipschitz_fderiv_graph
        (W := ⊤) hh₀ hr₀ hγ0 hγ hDγ hgraph trivial (hK.mono inter_subset_left) hb hc hu
        fun ψ hψ hψc _ => W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc hu0
      exact ⟨V, hx₀ ▸ hV, hw⟩
  -- Finitely many such neighbourhoods cover the compact set `closure Ω`; glue.
  obtain ⟨v, hv⟩ := Wkp.exists_value_ae_eq_of_isCompact hΩ.isCompact_closure subset_closure 2
    (u := W1p.value u) fun x hx => by
      obtain ⟨V, hxV, w, hw⟩ := hloc x hx
      refine ⟨V, hxV, w, ?_⟩
      rw [← Wkp.value_lowerOrder_one, hw]
      exact W1p.value_restrictL_ae inf_le_left u
  exact ⟨v, W1p.ext_value (Lp.ext (by rw [Wkp.value_lowerOrder_one]; exact hv))⟩

end Local

/-! ### The global `H²` estimate -/

/-- The arithmetic step of the global estimates: a bound `X ≤ C (U + A)` by the `H¹` norm `U` of a
solution and the norm `A` of its forcing, together with Gårding's bound `U ≤ 2 / λ (A + κ B)` by its
`L²` norm `B`, gives the bound `X ≤ C (1 + 2 / λ + 2 κ / λ) (B + A)`. -/
private theorem le_mul_add_of_le_mul_add_of_le_div_mul {X U A B C lam κ : ℝ} (hC : 0 ≤ C)
    (hlam : 0 < lam) (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hX : X ≤ C * (U + A))
    (hU : U ≤ 2 / lam * (A + κ * B)) : X ≤ C * (1 + 2 / lam + 2 * κ / lam) * (B + A) :=
  calc X ≤ C * (2 / lam * (A + κ * B) + A) := hX.trans (by gcongr)
    _ = C * (1 + 2 / lam + 2 * κ / lam) * (B + A) -
        C * ((1 + 2 / lam) * B + 2 * κ / lam * A) := by ring
    _ ≤ C * (1 + 2 / lam + 2 * κ / lam) * (B + A) := sub_le_self _ (by positivity)

/-- Shortcut normed group instance on `W^{1,2}(Ω)`. Without it, the normed structure of a subspace
of `W^{1,2}(Ω) × L²(Ω)` or of `W^{1,2}(Ω) × W^{1,2}(Ω)` and its module structure are found along
paths that do not unify. -/
private noncomputable local instance instNormedAddCommGroupW1pTwo
    {Omega : Opens (EuclideanSpace ℝ ι)} : NormedAddCommGroup (W1p mu Omega 2) := inferInstance

/-- Shortcut normed space instance on `W^{1,2}(Ω)`, for the same reason. -/
private noncomputable local instance instNormedSpaceW1pTwo {Omega : Opens (EuclideanSpace ℝ ι)} :
    NormedSpace ℝ (W1p mu Omega 2) := inferInstance

section Estimate

variable {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {lam Lam : ℝ} {K : ℝ≥0} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [DecidableEq ι]

/-- **The global `H²` estimate up to a `C^{1,1}` boundary, in terms of the `H¹` norm.** Under the
hypotheses of `UniformlyEllipticOn.exists_lowerOrder_eq_of_locallyLipschitz_fderiv_graph`, there
is a constant `C` such that every weak solution `u ∈ H¹₀(Ω)` of the Dirichlet problem for
`L u = f` with `f ∈ L²(Ω)` is the first-order part of some `w ∈ W^{2,2}(Ω)` with

`‖w‖_{W^{2,2}(Ω)} ≤ C (‖u‖_{H¹(Ω)} + ‖f‖_{L²(Ω)})`.

The element `w` is unique (`TauCeti.Wkp.ext_lowerOrder`). The constant depends on `Ω` and on the
coefficients, but not on `u` or `f`. -/
theorem UniformlyEllipticOn.exists_lowerOrder_eq_and_norm_le_of_locallyLipschitz_fderiv_graph
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ Differentiable ℝ γ ∧
          LocallyLipschitz (fderiv ℝ γ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega)) :
    ∃ C : ℝ, ∀ {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2},
      u ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∃ w : Wkp mu Omega 2 2, Wkp.lowerOrder 1 w = u ∧ ‖w‖ ≤ C * (‖u‖ + ‖f‖) := by
  -- The coefficients are essentially bounded, so the energy form is a continuous bilinear form.
  have hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega) :=
    memLp_energyIntegrand_of_memLp_top ha.upper_nonneg
      ((continuousOn_of_continuousOn_matrixBilinearForm hK.continuousOn).aestronglyMeasurable
        Omega.isOpen.measurableSet) (fun _ hx => ha.upper_bound hx) hb hc
  -- The map `(w, f) ↦ (w', f)`, where `w'` is the first-order part of `w`, from the closed
  -- subspace of solutions in `W^{2,2}(Ω) × L²(Ω)` onto the graph of the Dirichlet problem.
  let X := dirichletGraph hcoeff
  let P : Wkp mu Omega 2 2 × Lp ℝ 2 (mu.restrict Omega) →L[ℝ]
      W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega) :=
    (Wkp.lowerOrderL 1).prodMap (ContinuousLinearMap.id ℝ _)
  have hP : ∀ q, P q = (Wkp.lowerOrder 1 q.1, q.2) := fun q =>
    Prod.ext (Wkp.lowerOrderL_apply 1 q.1) rfl
  let S := X.comap P.toLinearMap
  have hX : IsClosed (X : Set (W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega))) :=
    isClosed_dirichletGraph hcoeff
  have : CompleteSpace X := hX.completeSpace_coe
  have : CompleteSpace S := (hX.preimage P.continuous).completeSpace_coe
  let π : S →L[ℝ] X := (P.comp S.subtypeL).codRestrict X fun q => q.property
  -- `π` has the values of `P` (`ContinuousLinearMap.coe_codRestrict_apply`).
  have hπ : ∀ q : S, (π q : W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega)) = P q := fun _ => rfl
  -- By the qualitative regularity theorem it is surjective, so the open mapping theorem bounds
  -- a preimage.
  have hsurj : Function.Surjective π := by
    rintro ⟨⟨u, f⟩, hX⟩
    have hu0 := ((mem_dirichletGraph_iff hcoeff).1 hX).1
    obtain ⟨w, hw⟩ := ha.exists_lowerOrder_eq_of_locallyLipschitz_fderiv_graph hΩ hbdry hK hb hc hu0
      ((isWeakSolutionDirichlet_iff f ⟨u, hu0⟩).1 ((mk_mem_dirichletGraph_iff hcoeff _ f).1 hX))
    have hPwf : P (w, f) = (u, f) := (hP (w, f)).trans (Prod.ext hw rfl)
    have hmem : P (w, f) ∈ X := hPwf ▸ hX
    exact ⟨⟨(w, f), Submodule.mem_comap.2 hmem⟩, Subtype.ext ((hπ _).trans hPwf)⟩
  obtain ⟨C, hC, hpre⟩ := π.exists_preimage_norm_le hsurj
  refine ⟨C, fun {f u} hu0 hu => ?_⟩
  obtain ⟨⟨⟨w, g⟩, hq⟩, hwg, hnorm⟩ :=
    hpre ⟨(u, f), (mk_mem_dirichletGraph_iff hcoeff ⟨u, hu0⟩ f).2
      ((isWeakSolutionDirichlet_iff f _).2 hu)⟩
  have hw : P (w, g) = (u, f) := (hπ _).symm.trans (congrArg Subtype.val hwg)
  rw [hP] at hw
  refine ⟨w, (Prod.ext_iff.1 hw).1, ?_⟩
  calc ‖w‖ ≤ ‖((w, g) : Wkp mu Omega 2 2 × Lp ℝ 2 (mu.restrict Omega))‖ :=
        norm_fst_le ((w, g) : Wkp mu Omega 2 2 × Lp ℝ 2 (mu.restrict Omega))
    _ ≤ C * max ‖u‖ ‖f‖ := hnorm
    _ ≤ C * (‖u‖ + ‖f‖) := by
      gcongr
      exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)

/-- **The global `H²` estimate up to a `C^{1,1}` boundary** (Evans, §6.3.2, Theorem 4, for a `C²`
boundary). Let `Ω` be a bounded open set with `C^{1,1}` boundary, described as in
`UniformlyEllipticOn.exists_lowerOrder_eq_of_locallyLipschitz_fderiv_graph`, let `a` be uniformly
elliptic and Lipschitz on `Ω`, and let `b, c` be essentially bounded on `Ω`. There is a
constant `C` such that every weak solution `u ∈ H¹₀(Ω)` of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = f` in `Ω`, `u = 0` on `∂Ω`, with `f ∈ L²(Ω)`,

is the first-order part of some `w ∈ W^{2,2}(Ω)` with

`‖w‖_{W^{2,2}(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖f‖_{L²(Ω)})`.

The constant depends on `Ω` and on the coefficients, but not on `u` or `f`. No sign condition on
`c` and no smallness of `b` is assumed, so `u` need not be unique, and the `L²` norm of `u` cannot
be dropped from the right-hand side. -/
theorem
    UniformlyEllipticOn.exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ Differentiable ℝ γ ∧
          LocallyLipschitz (fderiv ℝ γ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega)
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega)) :
    ∃ C : ℝ, ∀ {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2},
      u ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∃ w : Wkp mu Omega 2 2, Wkp.lowerOrder 1 w = u ∧
        ‖w‖ ≤ C * (‖W1p.value u‖ + ‖f‖) := by
  obtain ⟨C, hC⟩ :=
    ha.exists_lowerOrder_eq_and_norm_le_of_locallyLipschitz_fderiv_graph hΩ hbdry hK hb hc
  -- The `L^∞` norms of `b` and `c` bound them almost everywhere on `Ω`.
  set beta := lpNorm b ⊤ (mu.restrict Omega)
  set gamma := lpNorm c ⊤ (mu.restrict Omega)
  have hlam : 0 < lam := ha.pos
  set κ := lam / 2 + |gamma| + beta ^ 2 / (2 * lam)
  refine ⟨max C 0 * (1 + 2 / lam + 2 * κ / lam), fun {f u} hu0 hu => ?_⟩
  obtain ⟨w, hw, hwle⟩ := hC hu0 hu
  refine ⟨w, hw, ?_⟩
  -- Gårding's inequality and the equation tested against `u` itself bound `‖u‖_{H¹}`.
  have hu_le : ‖u‖ ≤ 2 / lam * (‖f‖ + κ * ‖W1p.value u‖) :=
    ha.norm_le_of_isWeakSolutionDirichlet_of_norm_le (u := ⟨u, hu0⟩)
      ((continuousOn_of_continuousOn_matrixBilinearForm hK.continuousOn).aestronglyMeasurable
        Omega.isOpen.measurableSet) hb.aestronglyMeasurable hc.aestronglyMeasurable
      (ae_le_lpNorm_exponent_top hb) (ae_le_lpNorm_exponent_top hc)
      ((isWeakSolutionDirichlet_iff f _).2 hu)
  exact le_mul_add_of_le_mul_add_of_le_div_mul (le_max_right C 0) hlam (by positivity)
    (norm_nonneg f) (norm_nonneg _)
    (hwle.trans (by gcongr; exact le_max_left C 0)) hu_le

end Estimate

/-! ### `H^{m+2}` regularity up to a `C^{m+2}` boundary -/

section HigherOrder

variable [DecidableEq ι] {Omega W : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- **Local `H^{m+2}` regularity near a straightened boundary portion.** Let `Φ` and `Ψ` be
mutually inverse continuous maps which are changes of variables of order `m + 2` between open sets
`U'` and `U`, with Jacobian determinants at least one in absolute value, such that `Φ` maps the
part of `U'` in the half-space `H = {c₀ < ⟪x, ν⟫}` onto `Ω ∩ U`. Let `y₀ ∈ U'` lie in the closure
of `H`, with `Φ y₀ ∈ W`. Under the hypotheses of
`UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiff_graph`, `u` is `H^{m+2}` on
`Ω ∩ V` for an open neighbourhood `V` of `Φ y₀`. -/
private theorem exists_value_eq_value_restrictL_of_isChangeOfVariables (m : ℕ)
    {U' U : Opens (EuclideanSpace ℝ ι)} {Φ Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L : ℝ}
    (hΦ : Wkp.IsChangeOfVariables (m + 2) U' U Φ L 1)
    (hΨ : Wkp.IsChangeOfVariables (m + 2) U U' Ψ L 1)
    (hΨΦ : ∀ x, Ψ (Φ x) = x) (hΦΨ : ∀ y, Φ (Ψ y) = y) (hΦc : Continuous Φ)
    (hΨc : Continuous Ψ) {ν : EuclideanSpace ℝ ι} (hν : ν ≠ 0) {c₀ : ℝ}
    (himage : Φ '' ({x | c₀ < ⟪x, ν⟫_ℝ} ∩ U') = (Omega : Set (EuclideanSpace ℝ ι)) ∩ U)
    {y₀ : EuclideanSpace ℝ ι} (hy₀ : y₀ ∈ (U' : Set (EuclideanSpace ℝ ι)))
    (hy₀H : y₀ ∈ closure {x | c₀ < ⟪x, ν⟫_ℝ}) (hy₀W : Φ y₀ ∈ W)
    (ha : UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) a lam Lam)
    (hdiff : ∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) {F : Wkp mu Omega 2 m}
    {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hu0 : ∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ W → ∃ v : W1p0 mu Omega 2,
        W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x => ψ x * W1p.value u x) :
    ∃ V : Opens (EuclideanSpace ℝ ι), Φ y₀ ∈ V ∧ ∃ w : Wkp mu (Omega ⊓ V) 2 (m + 2),
      Wkp.value (m + 2) w = W1p.value (W1p.restrictL inf_le_left u) := by
  -- Precomposition with `Ψ`, a change of variables of order `m + 2`, preserves `W^{m+2,2}`.
  refine exists_value_eq_value_restrictL_of_isChangeOfVariables_of_flat (hΦ.mono (by omega))
    (hΨ.mono (by omega))
    (fun _ _ hKU _ _ hAK hmaps w =>
      ⟨Wkp.compL (hΨ.mono_set (fun y hy => hKU (hAK hy)) hmaps) w, Wkp.value_compL_ae _ w⟩)
    hΨΦ hΦΨ hΦc hΨc hν himage hy₀ hy₀H hy₀W hu0
    fun H hH r hrB Ω' D hΩ'B hΩU hne hD hΦ' hΨ' hΦmaps hu0' V'' hV hVU => ?_
  have hBU' : ball y₀ r ⊆ (U' : Set (EuclideanSpace ℝ ι)) :=
    ball_subset_closedBall.trans (hrB.trans inter_subset_left)
  -- On `Ω' ⊆ B(y₀, r)`, `Φ` is a change of variables of order `m + 1` into `D`.
  have hΦm : Wkp.IsChangeOfVariables (m + 1) Ω' D Φ L 1 :=
    (hΦ.mono_set (fun x hx => hBU' (hΩ'B hx)) hΦ'.mapsTo).mono (by omega)
  -- The transformed coefficient is uniformly elliptic on `Ω'` and `C^{m+1}` on `B(y₀, r)`: it is
  -- built from `a ∘ Φ` and `DΨ ∘ Φ`, and `Φ`, `Ψ` are `C^{m+2}`.
  obtain ⟨lam', Lam', hellip⟩ := exists_uniformlyEllipticOn_pullbackPrincipal
    (hΦ.mono (by omega : 1 ≤ m + 2)) (hΨ.mono (by omega : 1 ≤ m + 2)) (fun x _ => hΨΦ x)
    (fun y _ => hΦΨ y) (s := (Ω' : Set (EuclideanSpace ℝ ι)) ∩ ball y₀ r) (fun x hx => hBU' hx.2)
    hne (fun x hx => hΦmaps hx.1) ha
  have hdiff' (i j : ι) :
      ContDiffOn ℝ (m + 1) (fun x => pullbackPrincipal Φ a x i j) (ball y₀ r) :=
    contDiffOn_pullbackPrincipal_apply (hΦ.mono (by omega : 1 ≤ m + 2))
      (hΨ.mono (by omega : 1 ≤ m + 2)) (fun x _ => hΨΦ x) (fun y _ => hΦΨ y) hBU'
      (fun x hx => (hrB (ball_subset_closedBall hx)).2)
      ((hΦ.contDiffOn.mono hBU').of_le (by norm_cast; omega)) hΨ.contDiffOn hdiff i j
  -- `H^{m+2}` regularity near the flat boundary, since `u ∘ Φ` solves
  -- `-∂ᵢ(a'ⁱʲ ∂ⱼ(u ∘ Φ)) = F ∘ Φ` with `F ∘ Φ ∈ W^{m,2}(Ω')`.
  exact UniformlyEllipticOn.exists_value_eq_value_restrictL_of_halfSpace (H := H)
    (U := ⟨ball y₀ r, isOpen_ball⟩) hν hH hΩU hellip m hdiff'
    (energyFormH1_w1pCompL_restrictL_eq_setIntegral hD hΦm (by omega) (by omega) hΨ'
      (fun x _ => hΨΦ x) (fun y _ => hΦΨ y) hu) hu0' hV hVU

/-- **Local `H^{m+2}` regularity near a `C^{m+2}` boundary portion.** Let `m ≥ 0` and let `Ω` be
open, and suppose that in rigid coordinates `e` centred at `x₀ = e⁻¹ 0`, inside the normal cylinder
of half-height `h₀` and radius `r₀`, `Ω` is the region above the graph of a `C^{m+2}` function `γ`
with `γ 0 = 0`. Let `W` be an open neighbourhood of `x₀`, let `a` be uniformly elliptic on `Ω ∩ W`
with entries of class `C^{m+1}` on `W`, up to the boundary, let `F ∈ W^{m,2}(Ω)`, and let
`u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) = F` in `Ω`

such that `ψ u ∈ H¹₀(Ω)` for every smooth `ψ` compactly supported in `W`: `u` vanishes on
`∂Ω ∩ W`. Then there is an open neighbourhood `V` of `x₀` such that the restriction of `u` to
`Ω ∩ V` is the value of an element of `W^{m+2,2}(Ω ∩ V)`. -/
theorem UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiff_graph (m : ℕ)
    {e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {h₀ r₀ : ℝ} (hh₀ : 0 < h₀)
    (hr₀ : 0 < r₀) (hγ0 : γ 0 = 0) (hγ : ContDiff ℝ (m + 2) γ)
    (hgraph : ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : e.symm 0 ∈ W)
    (ha : UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) a lam Lam)
    (hdiff : ∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) {F : Wkp mu Omega 2 m}
    {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hu0 : ∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ W → ∃ v : W1p0 mu Omega 2,
        W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x => ψ x * W1p.value u x) :
    ∃ V : Opens (EuclideanSpace ℝ ι), e.symm 0 ∈ V ∧ ∃ w : Wkp mu (Omega ⊓ V) 2 (m + 2),
      Wkp.value (m + 2) w = W1p.value (W1p.restrictL inf_le_left u) := by
  -- Flatten the boundary by changes of variables of order `m + 2`: `Φ` maps the flat side `U'`
  -- into `U`, inverse to `Ψ`, and fixes `x₀`.
  obtain ⟨U', U, L, ν, c₀, hΦ, hΨ, hν, himage, hx₀U', hx₀H, hΦx₀⟩ :=
    exists_isChangeOfVariables_halfSpace_of_contDiff_graph (by omega) hh₀ hr₀ hγ0
      (by exact_mod_cast hγ : ContDiff ℝ (m + 2 : ℕ) γ) hgraph
  have h := exists_value_eq_value_restrictL_of_isChangeOfVariables m hΦ hΨ
    (fun x => by simp [-graphFlattening_apply, -graphFlattening_symm_apply])
    (fun y => by simp [-graphFlattening_apply, -graphFlattening_symm_apply])
    (e.symm.continuous.comp ((graphFlattening γ _).symm.continuous.comp e.continuous))
    (e.symm.continuous.comp ((graphFlattening γ _).continuous.comp e.continuous)) hν himage
    hx₀U' hx₀H (by rwa [hΦx₀]) ha hdiff hu hu0
  rwa [hΦx₀] at h

/-- `H^{m+2}` regularity up to a `C^{m+2}` boundary for the principal equation `-∂ᵢ(aⁱʲ ∂ⱼu) = F`,
the case `b = c = 0` of `UniformlyEllipticOn.exists_value_eq_value_of_contDiff_graph`: interior and
boundary points of the compact closure have neighbourhoods on which `u` is `H^{m+2}`, and these
local pieces glue. -/
private theorem UniformlyEllipticOn.exists_value_eq_value_of_contDiff_graph_principal
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (m : ℕ) (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hW : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W)
    (hdiff : ∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) {F : Wkp mu Omega 2 m}
    {u : W1p mu Omega 2} (hu0 : u ∈ w1p0Submodule mu Omega 2)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) :
    ∃ w : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) w = W1p.value u := by
  have hΩW : (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W := subset_closure.trans hW
  -- Every point of `closure Ω` has a neighbourhood `V` with `u ∈ H^{m+2}(Ω ∩ V)`.
  have hloc (x : EuclideanSpace ℝ ι) (hx : x ∈ closure (Omega : Set (EuclideanSpace ℝ ι))) :
      ∃ V : Opens (EuclideanSpace ℝ ι), x ∈ V ∧ ∃ w : Wkp mu (Omega ⊓ V) 2 (m + 2),
        Wkp.value (m + 2) w = W1p.value (W1p.restrictL inf_le_left u) := by
    by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ ι))
    · -- Interior points, by interior `H^{m+2}` regularity on a small ball.
      obtain ⟨ρ, hρ, hρΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Omega.isOpen.mem_nhds hxΩ)
      have hcl : closure ((Omega ⊓ ⟨ball x ρ, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) :
          Set (EuclideanSpace ℝ ι)) ⊆ closedBall x ρ :=
        (closure_mono inter_subset_right).trans closure_ball_subset_closedBall
      exact ⟨⟨ball x ρ, isOpen_ball⟩, mem_ball_self hρ,
        ha.exists_value_eq_value_restrictL_of_contDiffOn m
          (fun i j => (hdiff i j).mono hΩW) (b := 0) (c := 0)
          contDiffOn_const contDiffOn_const hu
          ((isCompact_closedBall x ρ).of_isClosed_subset isClosed_closure hcl) (hcl.trans hρΩ)⟩
    · -- Boundary points, by flattening the boundary.
      obtain ⟨e, γ, h₀, r₀, hex, hh₀, hr₀, hγ0, hγ, hgraph⟩ :=
        hbdry x ⟨hx, by rwa [Omega.isOpen.interior_eq]⟩
      have hx₀ : e.symm 0 = x := by rw [← hex, e.symm_apply_apply]
      obtain ⟨V, hV, hw⟩ :=
        (ha.mono_set inter_subset_left).exists_value_eq_value_restrictL_of_contDiff_graph m
        hh₀ hr₀ hγ0 hγ hgraph (hx₀ ▸ hW hx) hdiff hu
        fun ψ hψ hψc _ => W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc hu0
      exact ⟨V, hx₀ ▸ hV, hw⟩
  -- Finitely many such neighbourhoods cover the compact set `closure Ω`; glue.
  obtain ⟨v, hv⟩ := Wkp.exists_value_ae_eq_of_isCompact hΩ.isCompact_closure subset_closure
    (m + 2) (u := W1p.value u) fun x hx => by
      obtain ⟨V, hxV, w, hw⟩ := hloc x hx
      exact ⟨V, hxV, w, hw ▸ W1p.value_restrictL_ae inf_le_left u⟩
  exact ⟨v, Lp.ext hv⟩

variable {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}

/-- **`H^{m+2}` regularity up to a `C^{m+2}` boundary** (Evans, §6.3.2, Theorem 5). Let `m ≥ 0`
and let `Ω` be a bounded open set with `C^{m+2}` boundary: at every boundary point `x`, in rigid
coordinates `e` with `e x = 0`, inside a normal cylinder, `Ω` is the region above the graph of a
`C^{m+2}` function `γ` with `γ 0 = 0`. Let `a` be uniformly elliptic on `Ω`, with entries of class
`C^{m+1}` on an open set `W` containing `closure Ω`, let the drift `b` and the mass `c` be `Cᵐ` on
`W`, let `F ∈ W^{m,2}(Ω)`, and let `u ∈ H¹₀(Ω)` be a weak solution of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = F` in `Ω`, `u = 0` on `∂Ω`.

Then `u ∈ H^{m+2}(Ω)`: it is the value of an element of `W^{m+2,2}(Ω)`. No sign condition on `c`
and no smallness of `b` is assumed. -/
theorem UniformlyEllipticOn.exists_value_eq_value_of_contDiff_graph
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (m : ℕ) (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hW : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W)
    (hdiff : ∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) (hb : ContDiffOn ℝ m b W)
    (hc : ContDiffOn ℝ m c W) {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2}
    (hu0 : u ∈ w1p0Submodule mu Omega 2)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) :
    ∃ w : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) w = W1p.value u := by
  have hΩc := hΩ.isCompact_closure
  induction m with
  | zero =>
    -- On the compact set `closure Ω` the principal coefficient is Lipschitz, and `b`, `c` are
    -- bounded, so global `H²` regularity applies.
    have hmΩ := Omega.isOpen.measurableSet
    obtain ⟨K, hK⟩ := ((locallyLipschitzOn_matrixBilinearForm_of_contDiffOn W.isOpen
      fun i j => (hdiff i j).of_le (by simp)).mono hW).exists_lipschitzOnWith_of_compact hΩc
    obtain ⟨w, hw⟩ := ha.exists_lowerOrder_eq_of_locallyLipschitz_fderiv_graph hΩ
      (fun x hx => by
        obtain ⟨e, γ, h₀, r₀, hex, hh₀, hr₀, hγ0, hγ, hgraph⟩ := hbdry x hx
        have hγ2 : ContDiff ℝ 2 γ := hγ.of_le (by simp)
        exact ⟨e, γ, h₀, r₀, hex, hh₀, hr₀, hγ0, hγ2.differentiable two_ne_zero,
          (hγ2.fderiv_right (m := 1) le_rfl).locallyLipschitz, hgraph⟩)
      (hK.mono subset_closure)
      ((hb.continuousOn.mono hW).memLp_top_restrict_of_subset_isCompact hΩc hmΩ subset_closure)
      ((hc.continuousOn.mono hW).memLp_top_restrict_of_subset_isCompact hΩc hmΩ subset_closure)
      hu0 hu
    exact ⟨w, by rw [← Wkp.value_lowerOrder_one, hw]⟩
  | succ m ih =>
    -- By induction `u ∈ H^{m+2}(Ω)`, so the lower-order terms move to a `W^{m+1,2}` forcing of
    -- the principal equation.
    obtain ⟨w, hw⟩ := ih
      (fun x hx => by
        obtain ⟨e, γ, h₀, r₀, hex, hh₀, hr₀, hγ0, hγ, hgraph⟩ := hbdry x hx
        exact ⟨e, γ, h₀, r₀, hex, hh₀, hr₀, hγ0, hγ.of_le (by norm_cast; omega), hgraph⟩)
      (fun i j => (hdiff i j).of_le (by norm_cast; omega)) (hb.of_le (by exact_mod_cast m.le_succ))
      (hc.of_le (by exact_mod_cast m.le_succ)) (F := Wkp.lowerOrder m F)
      fun v => by rw [hu v, Wkp.value_succ]
    obtain ⟨G, hG⟩ := exists_wkp_forcing_energyFormH1_principal_eq_of_contDiffOn W.isOpen
      (memLp_energyIntegrand_of_continuousOn hΩc
        (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (hdiff i j).continuousOn.mono hW)
        continuousOn_const continuousOn_const) hΩc hW (m + 1) hb hc ⟨w, hw⟩ hu
    exact ha.exists_value_eq_value_of_contDiff_graph_principal hΩ (m + 1) hbdry hW hdiff hu0 hG

/-- The global `H^{m+2}` estimate in terms of `‖u‖_{H¹(Ω)}`: the pairs
`(u, F) ∈ H¹(Ω) × W^{m,2}(Ω)` of a weak solution `u ∈ H¹₀(Ω)` and its forcing form a closed
subspace, the preimage of the graph of the Dirichlet problem, and `H^{m+2}` regularity factors the
value of `u` through `W^{m+2,2}(Ω)`, boundedly by the closed graph theorem. -/
private theorem UniformlyEllipticOn.exists_norm_le_of_value_eq_value_of_contDiff_graph
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (m : ℕ) (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hW : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W)
    (hdiff : ∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) (hb : ContDiffOn ℝ m b W)
    (hc : ContDiffOn ℝ m c W) :
    ∃ C, 0 ≤ C ∧ ∀ (F : Wkp mu Omega 2 m) (u : W1p mu Omega 2), u ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∀ w : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) w = W1p.value u →
        ‖w‖ ≤ C * (‖u‖ + ‖F‖) := by
  have hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega) :=
    memLp_energyIntegrand_of_continuousOn hΩ.isCompact_closure
      (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (hdiff i j).continuousOn.mono hW)
      (hb.continuousOn.mono hW) (hc.continuousOn.mono hW)
  -- The closed subspace of pairs `(u, F)` such that `u` and the value of `F` lie in the graph of
  -- the Dirichlet problem.
  let P : W1p mu Omega 2 × Wkp mu Omega 2 m →L[ℝ] W1p mu Omega 2 × Lp ℝ 2 (mu.restrict Omega) :=
    (ContinuousLinearMap.id ℝ _).prodMap (Wkp.valueL m)
  let S := (dirichletGraph hcoeff).comap P.toLinearMap
  have : CompleteSpace S :=
    ((isClosed_dirichletGraph hcoeff).preimage P.continuous).completeSpace_coe
  have hmem (p : W1p mu Omega 2 × Wkp mu Omega 2 m) : p ∈ S ↔
      p.1 ∈ w1p0Submodule mu Omega 2 ∧ ∀ v : W1p0 mu Omega 2,
        energyFormH1 a b c p.1 (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m p.2 x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
    simp [S, P, -dirichletForcing_apply, dirichletForcing_apply_eq_setIntegral, Wkp.valueL_apply]
  -- `H^{m+2}` regularity factors the value of the solution through `W^{m+2,2}(Ω)`.
  let f : S →L[ℝ] Lp ℝ 2 (mu.restrict Omega) :=
    W1p.valueL.comp ((ContinuousLinearMap.fst ℝ _ _).comp S.subtypeL)
  have hf (p : S) : f p = W1p.value (p : W1p mu Omega 2 × Wkp mu Omega 2 m).1 := by
    simp only [f, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      Submodule.subtypeL_apply, W1p.valueL_apply]
  obtain ⟨C, hC⟩ := Wkp.exists_norm_le_of_forall_exists_value_ae_eq (k := m + 2) f fun p => by
    obtain ⟨hp0, hp⟩ := (hmem p).1 p.property
    obtain ⟨w, hw⟩ := ha.exists_value_eq_value_of_contDiff_graph hΩ m hbdry hW hdiff hb hc hp0 hp
    exact ⟨w, by rw [hw, hf]⟩
  refine ⟨max C 0, le_max_right _ _, fun F u hu0 hu w hw => ?_⟩
  obtain ⟨v, hv, hvC⟩ := hC ⟨(u, F), (hmem _).2 ⟨hu0, hu⟩⟩
  obtain rfl : w = v := Wkp.ext (m + 2) (hw.trans ((Lp.ext hv).trans (hf _)).symm)
  refine hvC.trans (mul_le_mul (le_max_left _ _) ?_ (norm_nonneg _) (le_max_right _ _))
  rw [← Submodule.norm_coe, Prod.norm_def]
  exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)

/-- **The global `H^{m+2}` estimate up to a `C^{m+2}` boundary** (Evans, §6.3.2, Theorem 5). Under
the hypotheses of `UniformlyEllipticOn.exists_value_eq_value_of_contDiff_graph`, there is a
constant `C` such that for every weak solution `u ∈ H¹₀(Ω)` of the Dirichlet problem

`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = F` in `Ω`, `u = 0` on `∂Ω`, with `F ∈ W^{m,2}(Ω)`,

the element `w ∈ W^{m+2,2}(Ω)` with the value of `u` satisfies

`‖w‖_{W^{m+2,2}(Ω)} ≤ C (‖u‖_{L²(Ω)} + ‖F‖_{W^{m,2}(Ω)})`.

The constant depends on `Ω`, on the coefficients and on `m`, but not on `u` or `F`. No sign
condition on `c` and no smallness of `b` is assumed, so `u` need not be unique, and the `L²` norm
of `u` cannot be dropped from the right-hand side. -/
theorem UniformlyEllipticOn.exists_norm_le_norm_value_of_value_eq_value_of_contDiff_graph
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (m : ℕ) (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hW : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W)
    (hdiff : ∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) (hb : ContDiffOn ℝ m b W)
    (hc : ContDiffOn ℝ m c W) :
    ∃ C, 0 ≤ C ∧ ∀ (F : Wkp mu Omega 2 m) (u : W1p mu Omega 2), u ∈ w1p0Submodule mu Omega 2 →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
      ∀ w : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) w = W1p.value u →
        ‖w‖ ≤ C * (‖W1p.value u‖ + ‖F‖) := by
  obtain ⟨C, hC0, hC⟩ :=
    ha.exists_norm_le_of_value_eq_value_of_contDiff_graph (mu := mu) hΩ m hbdry hW hdiff hb hc
  -- Gårding's inequality and the equation tested against `u` itself bound `‖u‖_{H¹}`.
  have hΩc := hΩ.isCompact_closure
  have hmΩ := Omega.isOpen.measurableSet
  have hb' := (hb.continuousOn.mono hW).memLp_top_restrict_of_subset_isCompact (μ := mu) hΩc hmΩ
    subset_closure
  have hc' := (hc.continuousOn.mono hW).memLp_top_restrict_of_subset_isCompact (μ := mu) hΩc hmΩ
    subset_closure
  set beta := lpNorm b ⊤ (mu.restrict Omega)
  set gamma := lpNorm c ⊤ (mu.restrict Omega)
  have hlam : 0 < lam := ha.pos
  set κ := lam / 2 + |gamma| + beta ^ 2 / (2 * lam)
  refine ⟨C * (1 + 2 / lam + 2 * κ / lam), by positivity, fun F u hu0 hu w hw => ?_⟩
  have hu_le : ‖u‖ ≤ 2 / lam * (‖Wkp.value m F‖ + κ * ‖W1p.value u‖) :=
    ha.norm_le_of_isWeakSolutionDirichlet_of_norm_le (u := ⟨u, hu0⟩)
      ((continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
        (hdiff i j).continuousOn.mono (subset_closure.trans hW)).aestronglyMeasurable hmΩ)
      hb'.aestronglyMeasurable hc'.aestronglyMeasurable (ae_le_lpNorm_exponent_top hb')
      (ae_le_lpNorm_exponent_top hc') ((isWeakSolutionDirichlet_iff _ _).2 hu)
  exact le_mul_add_of_le_mul_add_of_le_div_mul hC0 hlam (by positivity) (norm_nonneg F)
    (norm_nonneg _) (hC F u hu0 hu w hw)
    (hu_le.trans (by gcongr; exact Wkp.norm_value_le m F))

end HigherOrder

end PDE

end TauCeti
