/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Examples.Circle
public import TauCeti.Geometry.Manifold.Morse.Gluing.Map
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Geometry.Manifold.IsManifold.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Morse.Boundary.OneDimensional
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Prod
import TauCeti.Geometry.Manifold.Morse.Stable.Pair.Prod
import TauCeti.Geometry.Manifold.TangentCone.Basic
import TauCeti.Geometry.Manifold.TangentCone.Prod
import TauCeti.Topology.Neighborhoods

/-!
# Gluing the broken configurations of a Morse–Smale homotopy

Let `f₀` be a Morse function on a compact boundaryless manifold `M`, `f₁` one on `M'`, `X₀` and
`X₁` Morse–Smale pseudo-gradients adapted to them, and `Ψ : ℝ → M → M'` a smooth family of maps,
read on the parameters `0 ≤ λ ≤ 1` as a homotopy from `Ψ 0` to `Ψ 1`. Suppose that the homotopy is
Morse–Smale (`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap`) and that its two ends
are Morse–Smale maps (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`). The parametrized
intersections

`{(λ, y) | 0 < λ < 1, y ∈ W^u_{X₀}(p), Ψ λ y ∈ W^s_{X₁}(r)}`

are the moduli spaces behind the chain homotopy between the continuation maps along `Ψ 0` and
`Ψ 1`. A limit of their points may break at the source, along trajectories of `X₀` leaving `p`, or
at the target, along trajectories of `X₁` arriving at `r`, and its parameter may reach an end
`λ = 0` or `λ = 1`. This file proves the converse, the gluing step: every configuration made of a
parameter `λ₀ ∈ [0, 1]`, a chain of trajectories of `X₀` from `p`, a point `y` with
`Ψ λ₀ y` on the stable manifold of the end of a chain of trajectories of `X₁` to `r`, is a limit of
points of the parametrized intersection from `p` to `r`, whose orbits pass near all the components
of the chains
(`IsParametrizedMorseSmaleMap.exists_mem_Ioo_prod_unstableSet_inter_preimage_stableSet_forall_flow_mem`
and its sequential form `IsParametrizedMorseSmaleMap.exists_seq_tendsto_broken`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`). There is no condition on the Morse indices.

The proof reduces to the gluing along a single Morse–Smale map
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap.exists_mem_unstableSet_inter_preimage_stableSet_forall_flow_mem`)
by trading the parameter for a point of the circle. On the circle `S¹ = ℝ ⧸ 2πℤ` take the height
function `cos`, with its maximum at `0` and its minimum at `π`, and a pseudo-gradient `Y` adapted to
it, Morse–Smale since the circle is one-dimensional. Its unstable manifold of `0` is the circle
minus `π`. For `ε = ±1` the map

`φ_ε : S¹ × M → M'`,  `(θ, y) ↦ Ψ ((1 + ε cos θ) / 2) y`

is Morse–Smale for the product field `(Y, X₀)`. Away from `0` and `π` the parameter
`(1 + ε cos θ) / 2` lies in `(0, 1)` and has nonzero derivative, so the transversality of `Ψ` in
the direction of the parameter is that of `φ_ε` in the direction of the circle; at `0` and `π` the
parameter is `0` or `1` and the tangent space of the unstable manifold of `(0, a)` or `(π, a)`
contains `T_y W^u_{X₀}(a)`, along which `φ_ε` is the end `Ψ 0` or `Ψ 1`.

* A configuration with parameter `λ₀ ∈ (0, 1)` is read at `θ₀ = arccos (2 λ₀ - 1)`, with the chains
  of `X₀` placed over the maximum `0` of the circle.
* A configuration at an end, `λ₀ = 0` or `λ₀ = 1`, is read at the minimum `θ₀ = π` for the sign `ε`
  with `(1 + ε cos π) / 2 = λ₀`. Its chain of `X₀` is preceded by a trajectory of `Y` from `0` to
  `π`, so that the glued points lie over the unstable manifold of `0`, away from `π`, and so have
  parameters in `(0, 1)`.

These give the density of the unbroken configurations in the spaces of continuation trajectories
along a homotopy (`TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Parametrized.Dense`), the
spaces of a parametrized chain system, whose parametrized cocycle is the chain homotopy between
the continuation maps of DG Morse complexes along `Ψ 0` and along `Ψ 1`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap`:

* `exists_mem_Ioo_prod_unstableSet_inter_preimage_stableSet_forall_flow_mem`: a configuration
  broken any number of times at the source and at the target, at any parameter in `[0, 1]`, is a
  limit of points of the parametrized intersection whose orbits pass near all its components.
* `exists_seq_tendsto_broken`: its sequential form.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the parametrized spaces
  of continuation trajectories and the chain homotopies between continuation maps).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (homotopies of continuations).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories) and Chapter 6 (invariance of Morse homology by
  continuation).
-/

public section

open Filter Function Set Topology Real
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

local instance morseGluingHomotopyTwoPiPos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-! ### The height function of the circle -/

section Circle

/-- The critical points of the height function of the circle are `0` and `π`. -/
private theorem eq_zero_or_eq_pi_of_mfderiv_eq_zero {x : AddCircle (2 * π)}
    (hx : mfderiv 𝓘(ℝ) 𝓘(ℝ) circleCos x = 0) : x = 0 ∨ x = (π : ℝ) :=
  mem_criticalPoints_circleCos_iff.1 (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx)

private theorem mfderiv_circleCos_zero : mfderiv 𝓘(ℝ) 𝓘(ℝ) circleCos 0 = 0 :=
  mem_criticalPoints_iff_mfderiv_eq_zero.1 (mem_criticalPoints_circleCos_iff.2 (.inl rfl))

private theorem mfderiv_circleCos_pi : mfderiv 𝓘(ℝ) 𝓘(ℝ) circleCos ((π : ℝ)) = 0 :=
  mem_criticalPoints_iff_mfderiv_eq_zero.1 (mem_criticalPoints_circleCos_iff.2 (.inr rfl))

variable {Y : (θ : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) θ}
  (hY : IsAdaptedPseudoGradient circleCos Y)
include hY

/-- The unstable manifold of the minimum `π` of the height function of the circle is `{π}`. -/
private theorem unstableSet_pi :
    hY.flow.unstableSet ((π : ℝ) : AddCircle (2 * π)) =
      ({((π : ℝ) : AddCircle (2 * π))} : Set (AddCircle (2 * π))) :=
  hY.unstableSet_eq_singleton_of_lt fun y hy ↦ by
    rw [circleCos_pi]
    exact (neg_one_le_circleCos y).lt_of_ne fun h ↦ hy (circleCos_eq_neg_one_iff.1 h.symm)

/-- The stable manifold of the maximum `0` of the height function of the circle is `{0}`. -/
private theorem stableSet_zero :
    hY.flow.stableSet (0 : AddCircle (2 * π)) =
      ({(0 : AddCircle (2 * π))} : Set (AddCircle (2 * π))) :=
  hY.stableSet_eq_singleton_of_lt fun y hy ↦ by
    rw [circleCos_zero]
    exact (circleCos_le_one y).lt_of_ne fun h ↦ hy (circleCos_eq_one_iff.1 h)

/-- Every point of the circle but the minimum `π` lies on the unstable manifold of the maximum. -/
private theorem unstableSet_zero :
    hY.flow.unstableSet (0 : AddCircle (2 * π)) =
      ({((π : ℝ) : AddCircle (2 * π))} : Set (AddCircle (2 * π)))ᶜ :=
  hY.unstableSet_eq_compl_of_critical_eq_or_eq (fun _ ↦ eq_zero_or_eq_pi_of_mfderiv_eq_zero)
    Real.Angle.pi_ne_zero.symm (unstableSet_pi hY)

/-- Every point of the circle but the maximum `0` lies on the stable manifold of the minimum. -/
private theorem stableSet_pi :
    hY.flow.stableSet ((π : ℝ) : AddCircle (2 * π)) =
      ({(0 : AddCircle (2 * π))} : Set (AddCircle (2 * π)))ᶜ :=
  hY.stableSet_eq_compl_of_critical_eq_or_eq (fun _ hy ↦ (eq_zero_or_eq_pi_of_mfderiv_eq_zero hy))
    Real.Angle.pi_ne_zero.symm (stableSet_zero hY)

/-- The point `π / 2` lies on the trajectory from the maximum `0` to the minimum `π`. -/
private theorem coe_pi_div_two_mem_unstableSet_inter_stableSet :
    ((π / 2 : ℝ) : AddCircle (2 * π)) ∈
      hY.flow.unstableSet 0 ∩ hY.flow.stableSet ((π : ℝ) : AddCircle (2 * π)) := by
  have hc : circleCos ((π / 2 : ℝ) : AddCircle (2 * π)) = 0 := by
    rw [circleCos_coe, cos_pi_div_two]
  rw [unstableSet_zero hY, stableSet_pi hY]
  refine ⟨fun hπ ↦ ?_, fun h0 ↦ ?_⟩
  · rw [mem_singleton_iff.1 hπ, circleCos_pi] at hc
    norm_num at hc
  · rw [mem_singleton_iff.1 h0, circleCos_zero] at hc
    norm_num at hc

/-- At a point of the circle which is not critical, the tangent space of its unstable manifold is
the whole tangent line: that unstable manifold is the open set `S¹ ∖ {π}`. -/
private theorem span_mtangentConeAt_unstableSet_eq_top {c θ : AddCircle (2 * π)}
    (hθ : θ ∈ hY.flow.unstableSet c) (hcrit : mfderiv 𝓘(ℝ) 𝓘(ℝ) circleCos θ ≠ 0) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ) (hY.flow.unstableSet c) θ) = ⊤ := by
  have hθπ : θ ≠ (π : ℝ) := by rintro rfl; exact hcrit mfderiv_circleCos_pi
  rcases eq_zero_or_eq_pi_of_mfderiv_eq_zero (hY.mfderiv_eq_zero_of_mem_unstableSet hθ)
    with rfl | rfl
  · exact span_mtangentConeAt_eq_top_of_mem_nhds
      (unstableSet_zero hY ▸ isOpen_compl_singleton.mem_nhds hθπ)
  · rw [unstableSet_pi hY] at hθ
    exact absurd hθ hθπ

end Circle

/-- The parameter `(1 + ε cos θ) / 2` read at a point `θ` of the circle. -/
private noncomputable def circleParam (ε : ℝ) (θ : AddCircle (2 * π)) : ℝ :=
  (1 + ε * circleCos θ) / 2

private theorem contMDiff_circleParam (ε : ℝ) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (circleParam ε) :=
  (show ContDiff ℝ ∞ fun x : ℝ ↦ (1 + ε * x) / 2 by fun_prop).contMDiff.comp contMDiff_circleCos

/-- The differential of the parameter is `ε / 2` times that of the cosine. -/
private theorem hasMFDerivAt_circleParam (ε : ℝ) (θ : AddCircle (2 * π)) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (circleParam ε) θ
      (((1 : ℝ →L[ℝ] ℝ).smulRight (ε / 2)).comp (mfderiv 𝓘(ℝ) 𝓘(ℝ) circleCos θ)) := by
  have hA : HasDerivAt (fun x : ℝ ↦ (1 + ε * x) / 2) (ε / 2) (circleCos θ) := by
    simpa using (((hasDerivAt_id (circleCos θ)).const_mul ε).const_add 1).div_const 2
  exact hA.hasFDerivAt.hasMFDerivAt.comp θ
    ((contMDiff_circleCos (n := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt

/-- Away from `0` and `π`, the parameter lies in `(0, 1)`. -/
private theorem circleParam_mem_Ioo {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {θ : AddCircle (2 * π)}
    (h0 : θ ≠ 0) (hπ : θ ≠ (π : ℝ)) : circleParam ε θ ∈ Ioo 0 1 := by
  have h₁ : circleCos θ < 1 := (circleCos_le_one θ).lt_of_ne fun h ↦ h0 (circleCos_eq_one_iff.1 h)
  have h₂ : -1 < circleCos θ :=
    (neg_one_le_circleCos θ).lt_of_ne fun h ↦ hπ (circleCos_eq_neg_one_iff.1 h.symm)
  rw [circleParam]
  rcases hε with rfl | rfl <;> constructor <;> linarith

/-- Off the critical points of the cosine, the differential `u ↦ d cos (u) • ε / 2` of the
parameter, for `ε ≠ 0`, is onto. -/
private theorem exists_smulRight_comp_mfderiv_circleCos_apply_eq {θ : AddCircle (2 * π)}
    (hcrit : mfderiv 𝓘(ℝ) 𝓘(ℝ) circleCos θ ≠ 0) {ε : ℝ} (hε : ε ≠ 0) (r : ℝ) :
    ∃ u : ℝ, (((1 : ℝ →L[ℝ] ℝ).smulRight (ε / 2)).comp (mfderiv 𝓘(ℝ) 𝓘(ℝ) circleCos θ)) u = r := by
  set dh : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ) 𝓘(ℝ) circleCos θ
  have hlin (u : ℝ) : dh u = u * dh 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hd1 : dh 1 ≠ 0 := fun h1 ↦ hcrit (ContinuousLinearMap.ext_ring (by rw [h1]; rfl))
  refine ⟨r / (dh 1 * (ε / 2)), ?_⟩
  -- The tangent line of the circle is `ℝ`, on which the differential is `u ↦ dh u * (ε / 2)`.
  change dh (r / (dh 1 * (ε / 2))) * (ε / 2) = r
  rw [hlin]
  field_simp

namespace IsAdaptedPseudoGradient

namespace IsParametrizedMorseSmaleMap

variable {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {Ψ : ℝ → M → M'} {y : M}
  {Y : (θ : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) θ}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M'] [CompactSpace M'] [T2Space M'] in
/-- The differential of `(θ, y) ↦ Ψ ((1 + ε cos θ) / 2) y` on a tangent vector `(u, v)` is that of
`(λ, y) ↦ Ψ λ y` on `(d cos (u) • ε / 2, v)`. -/
private theorem mfderiv_circleParam_apply
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') ∞ (uncurry Ψ)) (ε : ℝ)
    (θ : AddCircle (2 * π)) (y : M) (u : ℝ) (v : E) :
    mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E') (fun q : AddCircle (2 * π) × M ↦ Ψ (circleParam ε q.1) q.2)
        (θ, y) (u, v) =
      mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Ψ) (circleParam ε θ, y)
        ((((1 : ℝ →L[ℝ] ℝ).smulRight (ε / 2)).comp (mfderiv 𝓘(ℝ) 𝓘(ℝ) circleCos θ)) u, v) := by
  -- The chain rule for `uncurry Ψ ∘ (circleParam ε × id)`.
  have hG : HasMFDerivAt (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ).prod 𝓘(ℝ, E))
      (fun q : AddCircle (2 * π) × M ↦ (circleParam ε q.1, q.2)) (θ, y)
      (((((1 : ℝ →L[ℝ] ℝ).smulRight (ε / 2)).comp (mfderiv 𝓘(ℝ) 𝓘(ℝ) circleCos θ)).comp
        (ContinuousLinearMap.fst ℝ ℝ E)).prod (ContinuousLinearMap.snd ℝ ℝ E)) :=
    ((hasMFDerivAt_circleParam ε θ).comp (θ, y) (hasMFDerivAt_fst (θ, y))).prodMk
      (hasMFDerivAt_snd (θ, y))
  have hmf : mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E')
      (fun q : AddCircle (2 * π) × M ↦ Ψ (circleParam ε q.1) q.2) (θ, y) =
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Ψ) (circleParam ε θ, y)).comp
          (((((1 : ℝ →L[ℝ] ℝ).smulRight (ε / 2)).comp (mfderiv 𝓘(ℝ) 𝓘(ℝ) circleCos θ)).comp
            (ContinuousLinearMap.fst ℝ ℝ E)).prod (ContinuousLinearMap.snd ℝ ℝ E)) := by
    rw [mfderiv_chartedSpaceOfModelProd_left]
    exact ((hΨ.mdifferentiableAt (by simp)).hasMFDerivAt.comp (θ, y) hG).mfderiv
  rw [hmf]
  rfl

/-- **A Morse–Smale homotopy read over the circle is a Morse–Smale map.** For `ε = ±1`, the map
`(θ, y) ↦ Ψ ((1 + ε cos θ) / 2) y` from `S¹ × M` is Morse–Smale for the product of a
pseudo-gradient adapted to the height function of the circle with `X₀`, when `Ψ` is a Morse–Smale
homotopy whose ends are Morse–Smale maps. -/
private theorem isMorseSmaleMap_circleParam (h : IsParametrizedMorseSmaleMap hX₀ hX₁ Ψ)
    (h0 : IsMorseSmaleMap hX₀ hX₁ (Ψ 0)) (h1 : IsMorseSmaleMap hX₀ hX₁ (Ψ 1))
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') ∞ (uncurry Ψ))
    (hY : IsAdaptedPseudoGradient circleCos Y) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsMorseSmaleMap (E := ℝ × E) (hY.prod hX₀) hX₁
      fun q : AddCircle (2 * π) × M ↦ Ψ (circleParam ε q.1) q.2 := by
  refine isMorseSmaleMap_iff.2 ?_
  rintro ⟨c, a⟩ b ⟨θ, y⟩ ⟨hu, hs⟩
  rw [hY.unstableSet_prod hX₀] at hu ⊢
  obtain ⟨hθ, hy⟩ := mem_prod.1 hu
  set D := mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') (uncurry Ψ) (circleParam ε θ, y)
  set dg := ((1 : ℝ →L[ℝ] ℝ).smulRight (ε / 2)).comp (mfderiv 𝓘(ℝ) 𝓘(ℝ) circleCos θ)
  -- The tangent space of `W^u_Y(c) × W^u_{X₀}(a)` contains the product of the tangent spaces.
  have hP : (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ) (hY.flow.unstableSet c) θ)).prod
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y)) ≤
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, ℝ × E)
          (hY.flow.unstableSet c ×ˢ hX₀.flow.unstableSet a) (θ, y)) := by
    rw [modelWithCornersSelf_prod]
    exact prod_span_mtangentConeAt_le (p := (θ, y)) (subset_closure hθ) (subset_closure hy)
  -- It suffices to bound below the image of the tangent space by a subspace complementing the
  -- tangent space of `W^s_{X₁}(b)`.
  suffices ∃ Q : Submodule ℝ E', Q ⊔ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E')
        (hX₁.flow.stableSet b) (Ψ (circleParam ε θ) y)) = ⊤ ∧
      ∀ w ∈ Q, ∃ u ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ) (hY.flow.unstableSet c) θ),
        ∃ v ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet a) y),
          D (dg u, v) = w by
    obtain ⟨Q, hQ, hQle⟩ := this
    refine eq_top_iff.2 (hQ.ge.trans (sup_le_sup_right ?_ _))
    intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := hQle w hw
    exact ⟨(u, v), hP (Submodule.mem_prod.2 ⟨hu, hv⟩), mfderiv_circleParam_apply hΨ ε θ y u v⟩
  by_cases hcrit : mfderiv 𝓘(ℝ) 𝓘(ℝ) circleCos θ = 0
  · -- At `0` and `π` the parameter is an end, and `φ_ε` is the end along `W^u_{X₀}(a)`.
    have hend : IsMorseSmaleMap hX₀ hX₁ (Ψ (circleParam ε θ)) := by
      rcases eq_zero_or_eq_pi_of_mfderiv_eq_zero hcrit with rfl | rfl <;>
        rcases hε with rfl | rfl <;> norm_num [circleParam, circleCos_pi] <;> assumption
    refine ⟨_, isMorseSmaleMap_iff.1 hend ⟨hy, hs⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨0, zero_mem _, v, hv, ?_⟩
    exact (congrArg (fun t ↦ D (t, v)) (map_zero dg)).trans
      ((hΨ.mdifferentiableAt (by simp)).mfderiv_uncurry_apply_zero_mk v)
  · -- Elsewhere the parameter lies in `(0, 1)`, and the derivative of the parameter is onto.
    have hθ0 : θ ≠ 0 := by rintro rfl; exact hcrit mfderiv_circleCos_zero
    have hθπ : θ ≠ (π : ℝ) := by rintro rfl; exact hcrit mfderiv_circleCos_pi
    have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hpar := isParametrizedMorseSmaleMap_iff.1 h
      (show (circleParam ε θ, y) ∈ Ioo 0 1 ×ˢ hX₀.flow.unstableSet a ∩
        uncurry Ψ ⁻¹' hX₁.flow.stableSet b from ⟨⟨circleParam_mem_Ioo hε hθ0 hθπ, hy⟩, hs⟩)
    refine ⟨_, hpar, ?_⟩
    rintro _ ⟨⟨r, v⟩, hrv, rfl⟩
    obtain ⟨u, hu⟩ := exists_smulRight_comp_mfderiv_circleCos_apply_eq hcrit hεne r
    refine ⟨u, span_mtangentConeAt_unstableSet_eq_top hY hθ hcrit ▸ Submodule.mem_top, v,
      (Submodule.mem_prod.1 hrv).2, ?_⟩
    rw [hu]
    rfl

/-- A configuration read over the circle, with its point of the circle on the unstable manifold of
the maximum and off it, has a parameter in `(0, 1)`. -/
private theorem mem_Ioo_prod_of_mem_circle (hY : IsAdaptedPseudoGradient circleCos Y) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) {p : M} {r : M'} {θ : AddCircle (2 * π)} {w : M} (hθ0 : θ ≠ 0)
    (hw : (θ, w) ∈ (hY.prod hX₀).flow.unstableSet (0, p) ∩
      (fun q : AddCircle (2 * π) × M ↦ Ψ (circleParam ε q.1) q.2) ⁻¹' hX₁.flow.stableSet r) :
    (circleParam ε θ, w) ∈
      Ioo 0 1 ×ˢ hX₀.flow.unstableSet p ∩ uncurry Ψ ⁻¹' hX₁.flow.stableSet r := by
  rw [hY.unstableSet_prod hX₀, unstableSet_zero hY] at hw
  obtain ⟨⟨hθ, hwu⟩, hws⟩ := hw
  exact ⟨⟨circleParam_mem_Ioo hε hθ0 hθ, hwu⟩, hws⟩

omit [CompactSpace M] [T2Space M] in
/-- The neighbourhoods of the configurations read over the circle, off its maximum. -/
private theorem preimage_inter_mem_nhds {ε : ℝ} {U : Set (ℝ × M)} {θ₀ : AddCircle (2 * π)}
    (hθ₀ : θ₀ ≠ 0) (hU : U ∈ 𝓝 (circleParam ε θ₀, y)) :
    (fun q : AddCircle (2 * π) × M ↦ (circleParam ε q.1, q.2)) ⁻¹' U ∩ ({0}ᶜ ×ˢ univ) ∈
      𝓝 (θ₀, y) :=
  inter_mem ((((contMDiff_circleParam ε).continuous.comp continuous_fst).prodMk
    continuous_snd).continuousAt.preimage_mem_nhds hU)
    (prod_mem_nhds (isOpen_compl_singleton.mem_nhds hθ₀) univ_mem)

/-- The first point of a chain ending at a point of an unstable manifold is critical. -/
private theorem mfderiv_eq_zero_zero {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M}
    (hz : ∀ j : Fin k, z j ∈ hX₀.flow.unstableSet (x j.castSucc) ∩ hX₀.flow.stableSet (x j.succ))
    (hy : y ∈ hX₀.flow.unstableSet (x (Fin.last k))) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₀ (x 0) = 0 := by
  cases k with
  | zero => exact hX₀.mfderiv_eq_zero_of_mem_unstableSet hy
  | succ k => exact hX₀.mfderiv_eq_zero_of_mem_unstableSet (hz 0).1

variable (h : IsParametrizedMorseSmaleMap hX₀ hX₁ Ψ) (h0 : IsMorseSmaleMap hX₀ hX₁ (Ψ 0))
  (h1 : IsMorseSmaleMap hX₀ hX₁ (Ψ 1)) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
  (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') ∞ (uncurry Ψ))
  {k l : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M}
  (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
  (hz : ∀ j : Fin k, z j ∈ hX₀.flow.unstableSet (x j.castSucc) ∩ hX₀.flow.stableSet (x j.succ))
  {x' : Fin (l + 1) → M'} {z' : Fin l → M'} (hxne' : ∀ j : Fin l, x' j.succ ≠ x' j.castSucc)
  (hz' : ∀ j : Fin l, z' j ∈ hX₁.flow.unstableSet (x' j.succ) ∩ hX₁.flow.stableSet (x' j.castSucc))
  {N : Fin k → Set M} (hN : ∀ j, N j ∈ 𝓝 (z j)) {N' : Fin l → Set M'}
  (hN' : ∀ j, N' j ∈ 𝓝 (z' j)) {U : Set (ℝ × M)}
include h h0 h1 h₀ h₁ hf₀ hf₁ hΨ hxne hz hxne' hz' hN hN'

/-- The gluing along a homotopy at a parameter `t ∈ (0, 1)`, read over the circle at the angle
`arccos (2 t - 1)`, with the chains of `X₀` over the maximum of the circle. -/
private theorem exists_of_mem_Ioo (hY : IsAdaptedPseudoGradient circleCos Y)
    (hYs : hY.IsMorseSmale) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (hy : y ∈ hX₀.flow.unstableSet (x (Fin.last k)) ∩ Ψ t ⁻¹' hX₁.flow.stableSet (x' (Fin.last l)))
    (hU : U ∈ 𝓝 (t, y)) :
    ∃ q ∈ Ioo 0 1 ×ˢ hX₀.flow.unstableSet (x 0) ∩ uncurry Ψ ⁻¹' hX₁.flow.stableSet (x' 0),
      q ∈ U ∧ (∃ s : Fin k → ℝ, ∀ j, hX₀.flow (s j) q.2 ∈ N j) ∧
        ∃ s' : Fin l → ℝ, ∀ j, hX₁.flow (s' j) (Ψ q.1 q.2) ∈ N' j := by
  set θ₀ : AddCircle (2 * π) := ((arccos (2 * t - 1) : ℝ) : AddCircle (2 * π))
  have hcos : circleCos θ₀ = 2 * t - 1 := by
    rw [circleCos_coe, cos_arccos (by linarith [ht.1]) (by linarith [ht.2])]
  have hg : circleParam 1 θ₀ = t := by rw [circleParam, hcos]; ring
  have hθ0 : θ₀ ≠ 0 := fun h0 ↦ by
    have := congrArg circleCos h0
    rw [hcos, circleCos_zero] at this
    linarith [ht.2]
  have hθπ : θ₀ ≠ (π : ℝ) := fun hπ ↦ by
    have := congrArg circleCos hπ
    rw [hcos, circleCos_pi] at this
    linarith [ht.1]
  have h0c := hY.mem_unstableSet_inter_stableSet_self mfderiv_circleCos_zero
  obtain ⟨⟨θ, w⟩, hw, hwU, ⟨s, hs⟩, s', hs'⟩ :=
    IsMorseSmaleMap.exists_mem_unstableSet_inter_preimage_stableSet_forall_flow_mem
      (isMorseSmaleMap_circleParam h h0 h1 hΨ hY (.inl rfl))
      (hYs.prod h₀) h₁ (isMorse_circleCos.comp_fst_add_comp_snd_chartedSpaceProd hf₀) hf₁
      (by rw [modelWithCornersSelf_prod]
          exact hΨ.comp (((contMDiff_circleParam 1).comp contMDiff_fst).prodMk contMDiff_snd))
      (x := fun j ↦ ((0 : AddCircle (2 * π)), x j)) (z := fun j ↦ ((0 : AddCircle (2 * π)), z j))
      (fun j hj ↦ hxne j (congrArg Prod.snd hj))
      (fun j ↦ by
        rw [hY.unstableSet_prod hX₀, hY.stableSet_prod hX₀]
        exact ⟨⟨h0c.1, (hz j).1⟩, ⟨h0c.2, (hz j).2⟩⟩)
      hxne' hz' (y := (θ₀, y))
      ⟨by rw [hY.unstableSet_prod hX₀, unstableSet_zero hY]; exact ⟨hθπ, hy.1⟩,
        by simpa only [mem_preimage, hg] using hy.2⟩
      (N := fun j ↦ univ ×ˢ N j) (fun j ↦ prod_mem_nhds univ_mem (hN j)) hN'
      (preimage_inter_mem_nhds hθ0 (by rwa [hg]))
  refine ⟨_, mem_Ioo_prod_of_mem_circle hY (.inl rfl) hwU.2.1 hw, hwU.1, ⟨s, fun j ↦ ?_⟩, s', hs'⟩
  have hsj := hs j
  rw [hY.flow_prod_apply hX₀] at hsj
  exact hsj.2

/-- The gluing along a homotopy at an end `t = (1 + ε cos π) / 2` of the homotopy, read over the
circle at its minimum `π`, with a trajectory from the maximum of the circle to its minimum
prepended to the chain of `X₀`. -/
private theorem exists_of_end (hY : IsAdaptedPseudoGradient circleCos Y)
    (hYs : hY.IsMorseSmale) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hy : y ∈ hX₀.flow.unstableSet (x (Fin.last k)) ∩
      Ψ (circleParam ε (π : ℝ)) ⁻¹' hX₁.flow.stableSet (x' (Fin.last l)))
    (hU : U ∈ 𝓝 (circleParam ε (π : ℝ), y)) :
    ∃ q ∈ Ioo 0 1 ×ˢ hX₀.flow.unstableSet (x 0) ∩ uncurry Ψ ⁻¹' hX₁.flow.stableSet (x' 0),
      q ∈ U ∧ (∃ s : Fin k → ℝ, ∀ j, hX₀.flow (s j) q.2 ∈ N j) ∧
        ∃ s' : Fin l → ℝ, ∀ j, hX₁.flow (s' j) (Ψ q.1 q.2) ∈ N' j := by
  have ha₁ := coe_pi_div_two_mem_unstableSet_inter_stableSet hY
  have hπc := hY.mem_unstableSet_inter_stableSet_self mfderiv_circleCos_pi
  have hx0 := hX₀.mem_unstableSet_inter_stableSet_self (mfderiv_eq_zero_zero hz hy.1)
  obtain ⟨⟨θ, w⟩, hw, hwU, ⟨s, hs⟩, s', hs'⟩ :=
    IsMorseSmaleMap.exists_mem_unstableSet_inter_preimage_stableSet_forall_flow_mem
      (isMorseSmaleMap_circleParam h h0 h1 hΨ hY hε)
      (hYs.prod h₀) h₁ (isMorse_circleCos.comp_fst_add_comp_snd_chartedSpaceProd hf₀) hf₁
      (by rw [modelWithCornersSelf_prod]
          exact hΨ.comp (((contMDiff_circleParam ε).comp contMDiff_fst).prodMk contMDiff_snd))
      (x := Fin.cons ((0 : AddCircle (2 * π)), x 0) fun j ↦ (((π : ℝ) : AddCircle (2 * π)), x j))
      (z := Fin.cons (((π / 2 : ℝ) : AddCircle (2 * π)), x 0)
        fun j ↦ (((π : ℝ) : AddCircle (2 * π)), z j))
      (fun j ↦ by
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · simpa using fun h ↦ Real.Angle.pi_ne_zero h.symm
        · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
          exact fun h ↦ hxne i (congrArg Prod.snd h))
      (fun j ↦ by
        rw [hY.unstableSet_prod hX₀, hY.stableSet_prod hX₀]
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · exact ⟨⟨ha₁.1, hx0.1⟩, ⟨ha₁.2, hx0.2⟩⟩
        · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
          exact ⟨⟨hπc.1, (hz i).1⟩, ⟨hπc.2, (hz i).2⟩⟩)
      hxne' hz' (y := (((π : ℝ) : AddCircle (2 * π)), y))
      ⟨by
        rw [← Fin.succ_last, Fin.cons_succ, hY.unstableSet_prod hX₀]
        exact ⟨hπc.1, hy.1⟩, hy.2⟩
      (N := Fin.cons (univ : Set (AddCircle (2 * π) × M)) fun j ↦ univ ×ˢ N j)
      (fun j ↦ Fin.cases (by simp) (fun i ↦ by simpa using prod_mem_nhds univ_mem (hN i)) j)
      hN' (preimage_inter_mem_nhds Real.Angle.pi_ne_zero hU)
  refine ⟨_, mem_Ioo_prod_of_mem_circle hY hε hwU.2.1 hw, hwU.1, ⟨fun j ↦ s j.succ, fun j ↦ ?_⟩,
    s', hs'⟩
  have hsj := hs j.succ
  rw [Fin.cons_succ, hY.flow_prod_apply hX₀] at hsj
  exact hsj.2

/-- **Gluing along a Morse–Smale homotopy.** Let `X₀` and `X₁` be Morse–Smale pseudo-gradients
adapted to Morse functions, and `Ψ : ℝ → M → M'` a smooth family which is a Morse–Smale homotopy
whose ends `Ψ 0` and `Ψ 1` are Morse–Smale maps. Let `x 0, …, x k` be a chain of critical points of
`f₀` joined by trajectories of `X₀` through points `z j`, from `x j` to `x (j + 1)`, and
`x' 0, …, x' l` a chain of critical points of `f₁` joined by trajectories of `X₁` through points
`z' j`, from `x' (j + 1)` to `x' j`, consecutive points of each chain distinct. Let `t ∈ [0, 1]`
and `y ∈ W^u_{X₀}(x k)` with `Ψ t y ∈ W^s_{X₁}(x' l)`. For all neighbourhoods `U` of `(t, y)`,
`N j` of the `z j` and `N' j` of the `z' j`, some pair `(λ, w)` of the parametrized intersection
from `x 0` to `x' 0`, with `0 < λ < 1`, lies in `U`, the `X₀`-orbit of `w` passes through every
`N j`, and the `X₁`-orbit of `Ψ λ w` through every `N' j`. There is no condition on the Morse
indices, and `t` may be an end of the homotopy. -/
theorem exists_mem_Ioo_prod_unstableSet_inter_preimage_stableSet_forall_flow_mem {t : ℝ}
    (ht : t ∈ Icc 0 1)
    (hy : y ∈ hX₀.flow.unstableSet (x (Fin.last k)) ∩ Ψ t ⁻¹' hX₁.flow.stableSet (x' (Fin.last l)))
    (hU : U ∈ 𝓝 (t, y)) :
    ∃ q ∈ Ioo 0 1 ×ˢ hX₀.flow.unstableSet (x 0) ∩ uncurry Ψ ⁻¹' hX₁.flow.stableSet (x' 0),
      q ∈ U ∧ (∃ s : Fin k → ℝ, ∀ j, hX₀.flow (s j) q.2 ∈ N j) ∧
        ∃ s' : Fin l → ℝ, ∀ j, hX₁.flow (s' j) (Ψ q.1 q.2) ∈ N' j := by
  -- The circle with its height function and a Morse–Smale pseudo-gradient adapted to it.
  obtain ⟨Y, hY⟩ := isMorse_circleCos.exists_isAdaptedPseudoGradient
  have hYs : hY.IsMorseSmale :=
    hY.isMorseSmale_of_finrank_eq_one isMorse_circleCos (Module.finrank_self ℝ)
  rcases eq_or_lt_of_le ht.1 with rfl | ht₀
  · -- The end `t = 0 = (1 + cos π) / 2`.
    have hg : circleParam 1 (π : ℝ) = 0 := by norm_num [circleParam, circleCos_pi]
    exact h.exists_of_end h0 h1 h₀ h₁ hf₀ hf₁ hΨ hxne hz hxne' hz' hN hN' hY hYs (.inl rfl)
      (by rwa [hg]) (by rwa [hg])
  rcases eq_or_lt_of_le ht.2 with rfl | ht₁
  · -- The end `t = 1 = (1 - cos π) / 2`.
    have hg : circleParam (-1) (π : ℝ) = 1 := by norm_num [circleParam, circleCos_pi]
    exact h.exists_of_end h0 h1 h₀ h₁ hf₀ hf₁ hΨ hxne hz hxne' hz' hN hN' hY hYs (.inr rfl)
      (by rwa [hg]) (by rwa [hg])
  exact h.exists_of_mem_Ioo h0 h1 h₀ h₁ hf₀ hf₁ hΨ hxne hz hxne' hz' hN hN' hY hYs ⟨ht₀, ht₁⟩ hy hU

omit hN hN' in
/-- **Gluing along a Morse–Smale homotopy, sequentially.** Under the hypotheses of
`IsParametrizedMorseSmaleMap.exists_mem_Ioo_prod_unstableSet_inter_preimage_stableSet_forall_flow_mem`,
there are pairs `q n = (λ n, w n)` of the parametrized intersection from `x 0` to `x' 0`, with
`0 < λ n < 1`, tending to `(t, y)`, and times `s j n` and `s' j n`, such that
`flow_{X₀} (s j n) (w n)` tends to `z j` and `flow_{X₁} (s' j n) (Ψ (λ n) (w n))` tends to `z' j`
for each `j`. -/
theorem exists_seq_tendsto_broken {t : ℝ} (ht : t ∈ Icc 0 1)
    (hy : y ∈ hX₀.flow.unstableSet (x (Fin.last k)) ∩
      Ψ t ⁻¹' hX₁.flow.stableSet (x' (Fin.last l))) :
    ∃ (q : ℕ → ℝ × M) (s : Fin k → ℕ → ℝ) (s' : Fin l → ℕ → ℝ),
      (∀ n, q n ∈ Ioo 0 1 ×ˢ hX₀.flow.unstableSet (x 0) ∩
        uncurry Ψ ⁻¹' hX₁.flow.stableSet (x' 0)) ∧
      Tendsto q atTop (𝓝 (t, y)) ∧
      (∀ j, Tendsto (fun n ↦ hX₀.flow (s j n) (q n).2) atTop (𝓝 (z j))) ∧
      ∀ j, Tendsto (fun n ↦ hX₁.flow (s' j n) (Ψ (q n).1 (q n).2)) atTop (𝓝 (z' j)) := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  have := Manifold.metrizableSpace 𝓘(ℝ, E') M'
  choose B hB using fun j ↦ (𝓝 (z j)).exists_antitone_basis
  choose B' hB' using fun j ↦ (𝓝 (z' j)).exists_antitone_basis
  obtain ⟨C, hC⟩ := (𝓝 (t, y)).exists_antitone_basis
  choose q hq hqC hss using fun n ↦
    h.exists_mem_Ioo_prod_unstableSet_inter_preimage_stableSet_forall_flow_mem h0 h1 h₀ h₁ hf₀ hf₁
      hΨ hxne hz hxne' hz' (N := fun j ↦ B j n) (fun j ↦ (hB j).mem n) (N' := fun j ↦ B' j n)
      (fun j ↦ (hB' j).mem n) ht hy (hC.mem n)
  choose s hs using fun n ↦ (hss n).1
  choose s' hs' using fun n ↦ (hss n).2
  exact ⟨q, fun j n ↦ s n j, fun j n ↦ s' n j, hq, hC.tendsto hqC,
    fun j ↦ (hB j).tendsto fun n ↦ hs n j, fun j ↦ (hB' j).tendsto fun n ↦ hs' n j⟩

end IsParametrizedMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
