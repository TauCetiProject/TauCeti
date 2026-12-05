/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Basic
public import TauCeti.Geometry.Symplectic.Liouville.RadialHamiltonian
import TauCeti.Geometry.Manifold.Flow.ShortPeriod
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv

/-!
# The action of the periodic orbits of radial Hamiltonians

Let `M` be a completion of the Liouville domain `W ⊆ M` (`TauCeti.IsLiouvilleCompletion`) for the
form `ω = dα`, with Liouville field `Z` and radial coordinate `r = TauCeti.liouvilleRadialCoordinate
Z W` on the cylindrical end `M \ W`. On an exact symplectic manifold the Hamiltonian action of an
arbitrary loop `γ` is

`A_F(γ) = -∫_γ α - ∫₀¹ F(γ(t)) dt`,

the action for which the energy of a Floer cylinder is the drop of the action between its ends
(`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_sub_of_mextDeriv_eq`); for a
loop with a cap it is the action `TauCeti.contractibleLoopAction` of contractible loops.

This file computes it on the orbits of a Hamiltonian `F` that agrees with `φ ∘ r` on a region
`{r > R}`, `R ≥ 1`. Such an orbit stays on a level `r = c`
(`TauCeti.IsLiouvilleCompletion.liouvilleRadialCoordinate_eq_of_isMIntegralCurve`) and has velocity
`φ'(c) X_r` (`TauCeti.IsLiouvilleCompletion.hamiltonianVectorField_eq_smul_of_eventuallyEq`), and
`α(X_r) = -r` there, so `α(X_F) = -c φ'(c)`
(`TauCeti.IsLiouvilleCompletion.apply_hamiltonianVectorField_of_eventuallyEq`): `α` takes this
constant value on the velocity of the orbit
(`TauCeti.IsLiouvilleCompletion.apply_curveVelocity_of_isMIntegralCurve`). Hence

`A_F(γ) = c φ'(c) - φ(c)`

(`TauCeti.IsLiouvilleCompletion.neg_pathIntegral_sub_integral_of_isMIntegralCurve`), the value at
`c` of the Legendre-type function `c ↦ c φ'(c) - φ(c)`. For a `1`-periodic orbit with `φ'(c) ≠ 0`
the number `φ'(c)` is a period of the closed orbits of `X_r` on any level `c' > 1`
(`TauCeti.IsLiouvilleCompletion.exists_periodic_hamiltonianVectorField_iff`). Given a
parametrization `ι` of the boundary `frontier W`, these are the periods of the Reeb flow of the
boundary
(`TauCeti.IsLiouvilleCompletion.exists_periodic_hamiltonianVectorField_iff_reebVectorField`).

If `φ` is convex, the tangent line at `c` lies below `φ` at `R`, which bounds the action from below
by `R φ'(c) - φ(R)`
(`TauCeti.IsLiouvilleCompletion.mul_deriv_sub_le_neg_pathIntegral_sub_integral`). If moreover `φ`
is nondecreasing, `φ'(c) = 0` forces `φ(c) = φ(R)`. This separates the orbits on the end into two
**action windows**: an orbit with `φ'(c) = 0`, a constant orbit, has action `-φ(R)`, and every
other `1`-periodic orbit has action greater than `ε` as soon as `ε + φ(R) < R T` for every period
`T` of the closed orbits of `X_r`, that is, of the Reeb flow
(`TauCeti.IsLiouvilleCompletion.neg_pathIntegral_sub_integral_eq_or_gt`); the second case is
that of the levels with `φ'(c) > 0`
(`TauCeti.IsLiouvilleCompletion.lt_neg_pathIntegral_sub_integral_of_deriv_pos`). For `R = 1` and
`|φ(1)| < ε` the first value lies in the window `(-ε, ε)` and the others in `(ε, ∞)`.

The orbits that never reach `{r > R}` stay in the compact truncation `{r ≤ R}`. If `F` agrees
there with `ε f` for a fixed `C²` function `f`, then `X_F = ε X_f` along them, and for `ε` below a
bound depending only on `f` and `R` they are constant, by Yorke's theorem on short periodic orbits
(`TauCeti.exists_pos_forall_mem_periodicSolutions_smul_eq_const_of_isCompact`). On the end, the
orbits on a level with `φ'(c) = 0` are constant too, since `X_F` vanishes there. Together, for an
action threshold `ε'`, independent of the scaling `ε`, with `ε' + φ(R) < R T` for every Reeb
period `T`: every `1`-periodic orbit of such a Hamiltonian is either constant at a point `x`, with
action `-F(x)`, or has action greater than `ε'`
(`TauCeti.IsLiouvilleCompletion.exists_pos_forall_eq_const_or_neg_pathIntegral_sub_integral_gt`).
This is the splitting of the generators of the Floer complex of a Hamiltonian that is `C²`-small
on `W` and convex on the end into constant orbits, of action in `(-ε', ε')` when `|F| < ε'` at the
zeros of `X_F`, and nonconstant ones, of action greater than `ε'`, along which symplectic homology
splits into its zero-energy and positive parts.

## Main results

* `TauCeti.IsLiouvilleCompletion.pathIntegral_of_isMIntegralCurve`: along an orbit on the level
  `c`, the primitive integrates to `-(b - a) c φ'(c)` over `[a, b]`.
* `TauCeti.IsLiouvilleCompletion.neg_pathIntegral_sub_integral_of_isMIntegralCurve`: the action of
  an orbit on the level `c` is `c φ'(c) - φ(c)`.
* `TauCeti.IsLiouvilleCompletion.contractibleLoopAction_of_isMIntegralCurve`: the same for the
  action of a capped orbit.
* `TauCeti.IsLiouvilleCompletion.mul_deriv_sub_le_neg_pathIntegral_sub_integral`: for convex `φ`
  the action is at least `R φ'(c) - φ(R)`.
* `TauCeti.IsLiouvilleCompletion.lt_neg_pathIntegral_sub_integral_of_deriv_pos`: for convex `φ`, a
  `1`-periodic orbit on a level with `φ'(c) > 0` has action greater than `ε`.
* `TauCeti.IsLiouvilleCompletion.neg_pathIntegral_sub_integral_eq_or_gt`: for convex nondecreasing
  `φ`, a `1`-periodic orbit on the end has action `-φ(R)` or action greater than `ε`.
* `TauCeti.IsLiouvilleCompletion.exists_pos_forall_eq_const_or_neg_pathIntegral_sub_integral_gt`:
  for `F` a small multiple of a fixed function on `{r ≤ R}` and convex radial beyond, every
  `1`-periodic orbit is constant or has action greater than `ε'`.

## References

* J. A. Yorke, *Periods of periodic solutions and the Lipschitz constant*, Proc. Amer. Math. Soc.
  22 (1969), 509–512.
* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (Hamiltonians on the cylindrical end and the actions of their orbits).
* A. Oancea, *A survey of Floer homology for manifolds with contact type boundary or symplectic
  homology*, Ensaios Matemáticos 7 (2004), Section 3.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Propositions 3.44 and 3.45 (the
  zero-energy and positive parts of symplectic homology).
-/

public section

open Function Set
open scoped Manifold Topology

namespace TauCeti

namespace IsLiouvilleCompletion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M} {Z : (x : M) → TangentSpace I x}
  {F : M → ℝ} {φ : ℝ → ℝ} {R : ℝ} {γ : ℝ → M} {t₀ : ℝ}

/-- The region `{r > R}`, `R ≥ 1`, of a completion, with the radial coordinate `r` and a
Hamiltonian `F = φ ∘ r` there, satisfies the hypotheses of the results on radial functions of
`TauCeti.Geometry.Symplectic.Liouville.RadialFunction`, for an orbit meeting it at time `t₀`. -/
private theorem radialFunction_hypotheses (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 ≤ R)
    (hF : ∀ y, R < liouvilleRadialCoordinate Z W y → F y = φ (liouvilleRadialCoordinate Z W y))
    (hφ : DifferentiableOn ℝ φ (Ioi R)) (ht₀ : R < liouvilleRadialCoordinate Z W (γ t₀)) :
    IsOpen {y | R < liouvilleRadialCoordinate Z W y} ∧
      (∀ y ∈ {y | R < liouvilleRadialCoordinate Z W y},
        MDifferentiableAt I 𝓘(ℝ) (liouvilleRadialCoordinate Z W) y) ∧
      (∀ y ∈ {y | R < liouvilleRadialCoordinate Z W y},
        mvfderiv I (liouvilleRadialCoordinate Z W) y (Z y) = liouvilleRadialCoordinate Z W y) ∧
      EqOn F (φ ∘ liouvilleRadialCoordinate Z W) {y | R < liouvilleRadialCoordinate Z W y} ∧
      (∀ y ∈ {y | R < liouvilleRadialCoordinate Z W y},
        DifferentiableAt ℝ φ (liouvilleRadialCoordinate Z W y)) ∧
      IsClosed {y | y ∈ {y | R < liouvilleRadialCoordinate Z W y} ∧
        liouvilleRadialCoordinate Z W y = liouvilleRadialCoordinate Z W (γ t₀)} := by
  have hW : ∀ y, R < liouvilleRadialCoordinate Z W y → y ∉ W := fun _ hy ↦
    (h.one_lt_liouvilleRadialCoordinate_iff hZ).1 (hR.trans_lt hy)
  exact ⟨isOpen_lt continuous_const (h.continuous_liouvilleRadialCoordinate hZ),
    fun y hy ↦ (h.contMDiffAt_liouvilleRadialCoordinate hZ (hW y hy)).mdifferentiableAt (by simp),
    fun y hy ↦ h.mvfderiv_liouvilleRadialCoordinate_apply hZ (hW y hy), fun y hy ↦ hF y hy,
    fun _ hy ↦ hφ.differentiableAt (Ioi_mem_nhds hy),
    h.isClosed_setOf_lt_and_liouvilleRadialCoordinate_eq hZ ht₀⟩

/-- **The primitive along an orbit of a radial Hamiltonian.** On a completion, let `F` agree with
`φ ∘ r` on the region `{r > R}`, `R ≥ 1`, with `φ` differentiable on `(R, ∞)`. Along an integral
curve `γ` of `X_F` that meets this region on the level `c`, the primitive takes the constant value
`-c φ'(c)` on the velocity of `γ`. -/
theorem apply_curveVelocity_of_isMIntegralCurve (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 ≤ R)
    (hF : ∀ y, R < liouvilleRadialCoordinate Z W y → F y = φ (liouvilleRadialCoordinate Z W y))
    (hφ : DifferentiableOn ℝ φ (Ioi R)) (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F))
    (ht₀ : R < liouvilleRadialCoordinate Z W (γ t₀)) (t : ℝ) :
    α.val (γ t) (fun _ ↦ Manifold.curveVelocity I γ t) =
      -(liouvilleRadialCoordinate Z W (γ t₀) * deriv φ (liouvilleRadialCoordinate Z W (γ t₀))) := by
  obtain ⟨hU, hρ, hρZ, hF', hφ', hK⟩ := radialFunction_hypotheses h hZ hR hF hφ ht₀
  exact h.isNondegenerate.apply_curveVelocity_of_isMIntegralCurve hZ hU hρ hρZ hF' hφ' hγ ht₀ hK t

/-- **The line integral of the primitive along an orbit of a radial Hamiltonian.** Under the
hypotheses of `TauCeti.IsLiouvilleCompletion.apply_curveVelocity_of_isMIntegralCurve`, the
integral of the primitive along `γ` over `[a, b]` is `-(b - a) c φ'(c)`, where `c` is the level of
`γ`. -/
theorem pathIntegral_of_isMIntegralCurve (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 ≤ R)
    (hF : ∀ y, R < liouvilleRadialCoordinate Z W y → F y = φ (liouvilleRadialCoordinate Z W y))
    (hφ : DifferentiableOn ℝ φ (Ioi R)) (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F))
    (ht₀ : R < liouvilleRadialCoordinate Z W (γ t₀)) (a b : ℝ) :
    pathIntegral α.val γ a b =
      -((b - a) * (liouvilleRadialCoordinate Z W (γ t₀) *
        deriv φ (liouvilleRadialCoordinate Z W (γ t₀)))) := by
  obtain ⟨hU, hρ, hρZ, hF', hφ', hK⟩ := radialFunction_hypotheses h hZ hR hF hφ ht₀
  exact h.isNondegenerate.pathIntegral_of_isMIntegralCurve hZ hU hρ hρZ hF' hφ' hγ ht₀ hK a b

/-- **The action of an orbit of a radial Hamiltonian.** On a completion, let `F` agree with
`φ ∘ r` on the region `{r > R}`, `R ≥ 1`, with `φ` differentiable on `(R, ∞)`. An integral curve
`γ` of `X_F` that meets this region on the level `c` has action
`-∫_γ α - ∫₀¹ F(γ(t)) dt = c φ'(c) - φ(c)`. -/
theorem neg_pathIntegral_sub_integral_of_isMIntegralCurve (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 ≤ R)
    (hF : ∀ y, R < liouvilleRadialCoordinate Z W y → F y = φ (liouvilleRadialCoordinate Z W y))
    (hφ : DifferentiableOn ℝ φ (Ioi R)) (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F))
    (ht₀ : R < liouvilleRadialCoordinate Z W (γ t₀)) :
    -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) =
      liouvilleRadialCoordinate Z W (γ t₀) * deriv φ (liouvilleRadialCoordinate Z W (γ t₀)) -
        φ (liouvilleRadialCoordinate Z W (γ t₀)) := by
  obtain ⟨hU, hρ, hρZ, hF', hφ', hK⟩ := radialFunction_hypotheses h hZ hR hF hφ ht₀
  exact h.isNondegenerate.neg_pathIntegral_sub_integral_of_isMIntegralCurve hZ hU hρ hρZ hF' hφ'
    hγ ht₀ hK

/-- **The action of a capped orbit of a radial Hamiltonian.** Under the hypotheses of
`TauCeti.IsLiouvilleCompletion.neg_pathIntegral_sub_integral_of_isMIntegralCurve`, if the orbit
`γ` on the level `c` has a cap, its action as a contractible loop is `c φ'(c) - φ(c)`. -/
theorem contractibleLoopAction_of_isMIntegralCurve (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 ≤ R)
    (hF : ∀ y, R < liouvilleRadialCoordinate Z W y → F y = φ (liouvilleRadialCoordinate Z W y))
    (hφ : DifferentiableOn ℝ φ (Ioi R)) (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F))
    (ht₀ : R < liouvilleRadialCoordinate Z W (γ t₀)) {u : ℝ × ℝ → M} (hu : IsCap I u γ) :
    contractibleLoopAction ω.val (fun _ ↦ F) γ =
      liouvilleRadialCoordinate Z W (γ t₀) * deriv φ (liouvilleRadialCoordinate Z W (γ t₀)) -
        φ (liouvilleRadialCoordinate Z W (γ t₀)) := by
  obtain ⟨hU, hρ, hρZ, hF', hφ', hK⟩ := radialFunction_hypotheses h hZ hR hF hφ ht₀
  exact h.isNondegenerate.contractibleLoopAction_of_isMIntegralCurve hZ h.mextDeriv_eq hU hρ hρZ
    hF' hφ' hγ ht₀ hK hu

/-- **The action of an orbit of a convex radial Hamiltonian is bounded below.** If moreover `φ` is
convex on `[R, ∞)`, an integral curve `γ` of `X_F` meeting the region `{r > R}` on the level `c`
has action at least `R φ'(c) - φ(R)`: the tangent line of `φ` at `c` lies below `φ` at `R`. -/
theorem mul_deriv_sub_le_neg_pathIntegral_sub_integral (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 ≤ R)
    (hF : ∀ y, R < liouvilleRadialCoordinate Z W y → F y = φ (liouvilleRadialCoordinate Z W y))
    (hφ : DifferentiableOn ℝ φ (Ioi R)) (hφc : ConvexOn ℝ (Ici R) φ)
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F))
    (ht₀ : R < liouvilleRadialCoordinate Z W (γ t₀)) :
    R * deriv φ (liouvilleRadialCoordinate Z W (γ t₀)) - φ R ≤
      -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) := by
  obtain ⟨hU, hρ, hρZ, hF', hφ', hK⟩ := radialFunction_hypotheses h hZ hR hF hφ ht₀
  exact h.isNondegenerate.mul_deriv_sub_le_neg_pathIntegral_sub_integral hZ hU hρ hρZ hF' hφ' hγ
    ht₀ hK ht₀ (hφc.subset Icc_subset_Ici_self (convex_Icc _ _))

/-- **Nonconstant orbits of a convex radial Hamiltonian have large action.** On a completion, let
`F` agree with `φ ∘ r` on the region `{r > R}`, `R ≥ 1`, with `φ` convex on `[R, ∞)` and
differentiable on `(R, ∞)`. Suppose that `ε + φ(R) < R T` for every period `T > 0` of a closed
orbit of `X_r` on some level `c' > 1`. Then a `1`-periodic orbit of `X_F` on a level `c > R` with
`φ'(c) > 0` has action greater than `ε`. -/
theorem lt_neg_pathIntegral_sub_integral_of_deriv_pos (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 ≤ R)
    (hF : ∀ y, R < liouvilleRadialCoordinate Z W y → F y = φ (liouvilleRadialCoordinate Z W y))
    (hφ : DifferentiableOn ℝ φ (Ioi R)) (hφc : ConvexOn ℝ (Ici R) φ) {ε c' : ℝ} (hc' : 1 < c')
    (hper : ∀ T, 0 < T → (∃ δ : ℝ → M,
      IsMIntegralCurve δ (ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W)) ∧
        Periodic δ T ∧ ∀ t, liouvilleRadialCoordinate Z W (δ t) = c') → ε + φ R < R * T)
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F)) (hγ1 : Periodic γ 1)
    (ht₀ : R < liouvilleRadialCoordinate Z W (γ t₀))
    (hd : 0 < deriv φ (liouvilleRadialCoordinate Z W (γ t₀))) :
    ε < -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) := by
  have hT := hper _ hd ((h.exists_periodic_hamiltonianVectorField_iff hZ hR hF ht₀
    (hφ.differentiableAt (Ioi_mem_nhds ht₀)) hd.ne' hc').1
      ⟨γ, hγ, hγ1, h.liouvilleRadialCoordinate_eq_of_isMIntegralCurve hZ hR hF hφ hγ ht₀⟩)
  linarith [h.mul_deriv_sub_le_neg_pathIntegral_sub_integral hZ hR hF hφ hφc hγ ht₀]

/-- **Action windows of a convex radial Hamiltonian.** On a completion, let `F` agree with
`φ ∘ r` on the region `{r > R}`, `R ≥ 1`, with `φ` convex and nondecreasing on `[R, ∞)` and
differentiable on `(R, ∞)`. Suppose that `ε + φ(R) < R T` for every period `T > 0` of a closed
orbit of `X_r` on some level `c' > 1`; given a parametrization `ι` of the boundary `frontier W`,
these are the periods of the Reeb flow of the boundary
(`TauCeti.IsLiouvilleCompletion.exists_periodic_hamiltonianVectorField_iff_reebVectorField`).
Then every `1`-periodic orbit of `X_F` meeting the region `{r > R}` either has action `-φ(R)`
or has action greater than `ε`. The first case is that of the levels `c` with `φ'(c) = 0`, on
which `X_F` vanishes.

For `R = 1` and `|φ(1)| < ε`, the first window lies in `(-ε, ε)` and the second in `(ε, ∞)`. -/
theorem neg_pathIntegral_sub_integral_eq_or_gt (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 ≤ R)
    (hF : ∀ y, R < liouvilleRadialCoordinate Z W y → F y = φ (liouvilleRadialCoordinate Z W y))
    (hφ : DifferentiableOn ℝ φ (Ioi R)) (hφc : ConvexOn ℝ (Ici R) φ)
    (hφm : MonotoneOn φ (Ici R)) {ε c' : ℝ} (hc' : 1 < c')
    (hper : ∀ T, 0 < T → (∃ δ : ℝ → M,
      IsMIntegralCurve δ (ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W)) ∧
        Periodic δ T ∧ ∀ t, liouvilleRadialCoordinate Z W (δ t) = c') → ε + φ R < R * T)
    (hγ : IsMIntegralCurve γ (ω.hamiltonianVectorField F)) (hγ1 : Periodic γ 1)
    (ht₀ : R < liouvilleRadialCoordinate Z W (γ t₀)) :
    -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) = -φ R ∨
      ε < -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) := by
  set c := liouvilleRadialCoordinate Z W (γ t₀)
  -- `φ` is nondecreasing, so `φ'(c) ≥ 0`.
  have hd : 0 ≤ deriv φ c := by
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht₀)]
    exact hφm.derivWithin_nonneg
  rcases hd.eq_or_lt with hd | hd
  · -- If `φ'(c) = 0`, convexity and monotonicity give `φ(c) = φ(R)`.
    left
    have hlow := h.mul_deriv_sub_le_neg_pathIntegral_sub_integral hZ hR hF hφ hφc hγ ht₀
    rw [h.neg_pathIntegral_sub_integral_of_isMIntegralCurve hZ hR hF hφ hγ ht₀, ← hd] at hlow ⊢
    have hle : φ R ≤ φ c := hφm self_mem_Ici ht₀.le ht₀.le
    linarith
  · -- If `φ'(c) > 0`, it is a period of the closed orbits of `X_r`, and the lower bound applies.
    exact Or.inr (h.lt_neg_pathIntegral_sub_integral_of_deriv_pos hZ hR hF hφ hφc hc' hper hγ hγ1
      ht₀ hd)

/-- **The two action windows of a Hamiltonian small on a truncation and radial beyond it.** On a
completion of the Liouville domain `W`, fix a `C²` function `f` and a level `R ≥ 1` of the radial
coordinate `r`. There is `ε₀ > 0` with the following property for every `0 < ε ≤ ε₀`. Let `F` be a
Hamiltonian that agrees with `ε f` near every point of the compact truncation `{r ≤ R}`, and with
`φ ∘ r` on the region `{r > R}`, where `φ` is convex and nondecreasing on `[R, ∞)` and
differentiable on `(R, ∞)`. Suppose that `ε' + φ(R) < R T` for every period `T > 0` of a closed
orbit of `X_r` on some level `c' > 1`, that is, of the Reeb flow of the boundary
(`TauCeti.IsLiouvilleCompletion.exists_periodic_hamiltonianVectorField_iff_reebVectorField`).
Then every `1`-periodic orbit `γ` of `X_F` is either constant, with action `-F(γ 0)`, or has action
greater than `ε'`. The number `ε₀` depends only on `f` and `R`.

So when `|F| < ε'` at the zeros of `X_F`, the actions of the constant orbits lie in the window
`(-ε', ε')` and those of all other `1`-periodic orbits in `(ε', ∞)`. This is the splitting of the
generators of the Floer complex of such a Hamiltonian along which symplectic homology splits into
its zero-energy part, generated by the constant orbits, and its positive part. -/
theorem exists_pos_forall_eq_const_or_neg_pathIntegral_sub_integral_gt
    (h : IsLiouvilleCompletion ω α W) (hZ : RoughForm.interior Z ω.val = α.val) (hR : 1 ≤ R)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ (F : M → ℝ) (φ : ℝ → ℝ) (ε' c' : ℝ),
      (∀ y, liouvilleRadialCoordinate Z W y ≤ R → F =ᶠ[𝓝 y] ε • f) →
      (∀ y, R < liouvilleRadialCoordinate Z W y → F y = φ (liouvilleRadialCoordinate Z W y)) →
      DifferentiableOn ℝ φ (Ioi R) → ConvexOn ℝ (Ici R) φ → MonotoneOn φ (Ici R) → 1 < c' →
      (∀ T, 0 < T → (∃ δ : ℝ → M,
        IsMIntegralCurve δ (ω.hamiltonianVectorField (liouvilleRadialCoordinate Z W)) ∧
          Periodic δ T ∧ ∀ t, liouvilleRadialCoordinate Z W (δ t) = c') → ε' + φ R < R * T) →
      ∀ γ : ℝ → M, IsMIntegralCurve γ (ω.hamiltonianVectorField F) → Periodic γ 1 →
        (γ = (fun _ ↦ γ 0) ∧ -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) = -F (γ 0)) ∨
          ε' < -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) := by
  obtain ⟨ε₀, hε₀, hconst⟩ := exists_pos_forall_mem_periodicSolutions_smul_eq_const_of_isCompact
    (h.isNondegenerate.contMDiff_hamiltonianVectorField (n := 1) (by simp) (hf.of_le (by norm_num)))
    (h.isCompact_setOf_liouvilleRadialCoordinate_le hZ R)
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ F φ ε' c' hFf hF hφ hφc hφm hc' hper γ hγ hγ1 ↦ ?_⟩
  -- A constant orbit at `x` has action `-F(x)`.
  have hconstAction (hγc : γ = fun _ ↦ γ 0) :
      -pathIntegral α.val γ 0 1 - ∫ t in 0..1, F (γ t) = -F (γ 0) := by
    rw [hγc, pathIntegral_const_curve]
    simp
  by_cases hend : ∃ t₀, R < liouvilleRadialCoordinate Z W (γ t₀)
  · -- The orbit meets the region `{r > R}`, so it stays on a level `c > R`.
    obtain ⟨t₀, ht₀⟩ := hend
    have hd : 0 ≤ deriv φ (liouvilleRadialCoordinate Z W (γ t₀)) := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht₀)]
      exact hφm.derivWithin_nonneg
    rcases hd.eq_or_lt with hd | hd
    · -- If `φ'(c) = 0`, the field `X_F = φ'(c) X_r` vanishes along the orbit.
      have hγc : γ = fun _ ↦ γ 0 := funext fun t ↦ hγ.apply_eq_of_forall_eq_zero (fun t ↦ by
        have hlevel := h.liouvilleRadialCoordinate_eq_of_isMIntegralCurve hZ hR hF hφ hγ ht₀ t
        have hRt : R < liouvilleRadialCoordinate Z W (γ t) := hlevel ▸ ht₀
        rw [h.hamiltonianVectorField_eq_smul_of_lt hZ hR hF hRt
          (hφ.differentiableAt (Ioi_mem_nhds hRt)), hlevel, ← hd, zero_smul]) 0 t
      exact Or.inl ⟨hγc, hconstAction hγc⟩
    · exact Or.inr (h.lt_neg_pathIntegral_sub_integral_of_deriv_pos hZ hR hF hφ hφc hc' hper hγ
        hγ1 ht₀ hd)
  · -- The orbit stays in the compact truncation `{r ≤ R}`, where `X_F = ε X_f`.
    simp only [not_exists, not_lt] at hend
    have hmem : γ ∈ periodicSolutions (fun _ ↦ ε • ω.hamiltonianVectorField f) 1 :=
      mem_periodicSolutions_const_iff.2 ⟨(isMIntegralCurve_congr_vectorField fun t ↦ by
        rw [(hFf _ (hend t)).hamiltonianVectorField_eq,
          SmoothTwoForm.hamiltonianVectorField_const_smul, Pi.smul_apply]).1 hγ, hγ1⟩
    have hγc := hconst ε hε hεε₀ γ hmem (hend 0)
    exact Or.inl ⟨hγc, hconstAction hγc⟩

end IsLiouvilleCompletion

end TauCeti
