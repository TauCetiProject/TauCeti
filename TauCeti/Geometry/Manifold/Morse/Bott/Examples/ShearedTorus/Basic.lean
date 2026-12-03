/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Bundle.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Defs
import TauCeti.Data.ZMod.FinEquiv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The Bott complex of `cos θ` on the sheared torus and its change of basis

On the torus with angular coordinates `(θ, φ)`, the Morse–Bott function `f = cos θ` has two
critical circles: the minimum circle `C₀ = {θ = π}`, whose negative normal bundle has rank `0`, and
the maximum circle `C₁ = {θ = 0}`, of rank `1`; both negative lines are trivial. Identifying both
circles with the circle of the coordinate `φ`, the Bott complex has the same chains `N` on both, and
its only trajectory correspondence is a chain map `F : N → N` from `C₁` to `C₀`. For the sheared
metric `h(θ) dθ² + (dφ - a(θ) dθ)²`, with `a` supported in the upper semicircle and `∫₀^π a = A`,
the upper family of trajectories is rotated by `A` and the lower family is not
(`TauCeti.Analysis.Calculus.Morse.ShearedTorus`), so `F = (R_A)_* - id` for the rotation
`R_A φ = φ + A`. For `a = 0` the two families cancel already on chains, and `F = 0`.

**The Bott data.** `TauCeti.BottChainData.shearedTorus` is the Bott data with components
`C₀ = 0` and `C₁ = 1`, of ranks `0` and `1` and dimension `1`, chains `N` with boundary `∂` on both,
and pushforward `P_{C₁C₀} = -F`. Its signed correspondence is `F_{C₁C₀} = F`
(`TauCeti.BottChainData.correspondence_shearedTorus_one_zero`), and its Bott differential is

`D (x, y) = (∂ x + F y, -∂ y)`

(`TauCeti.BottChainData.differential_shearedTorus_apply_zero`,
`TauCeti.BottChainData.differential_shearedTorus_apply_one`). Up to sign conventions this is the
mapping cone of `F`, shifted by the rank `1` of `C₁`.

**The change of basis.** For a map `P : N → N`, the shear `Φ (x, y) = (x + P y, y)`, with inverse
`(x - P y, y)` (`TauCeti.BottChainData.shearedTorusShear`), intertwines the Bott differentials of
the correspondences `F` and `G` exactly when `∂ P + P ∂ = F - G`
(`TauCeti.BottChainData.differential_shearedTorusShear_iff`): the `C₀`-components of
`D_G (Φ (x, y))` and `Φ (D_F (x, y))` are `∂ x + ∂ P y + G y` and `∂ x + F y - P ∂ y`, and the
minus sign of the shifted boundary `-∂ y` on `C₁` is what turns the difference into `∂ P + P ∂`.
For `G = 0` this is the comparison of the sheared torus with the symmetric one,
`D₀ (x, y) = (∂ x, -∂ y)`, and a cycle `y` of `C₁` lifts to the cycle `Φ⁻¹ (0, y) = (-P y, y)`
of the sheared complex
(`TauCeti.BottChainData.differential_shearedTorus_vecCons_neg_eq_zero`).
If `N` is graded so that `∂` lowers the degree by one, `F` and `G` preserve it and `P` raises it by
one, `Φ` preserves the total degree, so it is an isomorphism of Bott chain complexes
(`TauCeti.BottChainData.shearedTorusComplexIso`).

**The cellular model.** On the cellular chains of the circle with `n` vertices `v_i` and `n` edges
`e_i` from `v_i` to `v_{i + 1}`, indexed by `ZMod n` (`TauCeti.circlePolygonBoundary`), the
rotation `R_A` by `A = 2πk/n` sends `v_i` to `v_{i + k}` and `e_i` to `e_{i + k}`
(`TauCeti.circlePolygonRotation`). The rotation homotopy `H (s, φ) = φ + s A`, `0 ≤ s ≤ 1`, carries
`[0, 1] × v_i` to the path `e_i + ⋯ + e_{i + k - 1}` from `v_i` to `v_{i + k}`, and `[0, 1] × e_i`
to a degenerate `2`-chain, which has no cellular image (`TauCeti.circlePolygonPrism`). The prism
identity `∂ P + P ∂ = (R_A)_* - id` holds on these cellular chains
(`TauCeti.circlePolygonBoundary_comp_circlePolygonPrism_add`), so the sheared torus model with
`F = (R_A)_* - id` is isomorphic, through `Φ`, to the symmetric model
(`TauCeti.BottChainData.shearedTorusPolygonComplexIso`), although `F ≠ 0` on chains as soon as
`k ≢ 0 (mod n)` (`TauCeti.circlePolygonRotation_eq_id_iff`). The cellular cycles are the chains
with constant edge coefficients (`TauCeti.circlePolygonBoundary_eq_zero_iff`), and for `n > 0` the
boundaries are the vertex chains whose coefficients sum to zero
(`TauCeti.mem_range_circlePolygonBoundary_iff`). So the cell coefficient
(`TauCeti.circlePolygonCellCoeff`), the sum of the vertex coefficients in degree `0` and the
coefficient of the edge `e₀` in degree `1`, vanishes on a cycle exactly when it is a boundary.

Only the algebraic models are constructed here: identifying them with the Bott complex of geometric
chains or currents of the sheared metric needs its trajectory spaces and endpoint pushforwards,
which this file does not use.

## Main definitions

* `TauCeti.BottChainData.shearedTorus`: the Bott data of `cos θ` on the torus with correspondence
  `F` from the maximum to the minimum circle.
* `TauCeti.BottChainData.shearedTorusShear`: the shear `Φ (x, y) = (x + P y, y)`.
* `TauCeti.BottChainData.shearedTorusComplex`, `TauCeti.BottChainData.shearedTorusComplexIso`:
  the Bott chain complex of a graded model and the isomorphism `Φ` between two of them.
* `TauCeti.circlePolygonBoundary`, `TauCeti.circlePolygonRotation`, `TauCeti.circlePolygonPrism`:
  the cellular boundary of the `n`-gon circle, the rotation by `k` steps and its prism operator.
* `TauCeti.circlePolygonCellCoeff`: the cell coefficient of a cellular chain of the `n`-gon
  circle.
* `TauCeti.BottChainData.shearedTorusPolygonComplex`,
  `TauCeti.BottChainData.symmetricTorusPolygonComplex`: the cellular Bott complexes of the sheared
  and of the symmetric torus.

## Main results

* `TauCeti.BottChainData.differential_shearedTorusShear_iff`: `Φ` intertwines the Bott
  differentials of `F` and `G` exactly when `∂ P + P ∂ = F - G`.
* `TauCeti.circlePolygonBoundary_comp_circlePolygonPrism_add`: the prism identity
  `∂ P + P ∂ = (R_A)_* - id` on the cellular chains.
* `TauCeti.BottChainData.shearedTorusPolygonComplexIso`: the cellular sheared torus model is
  isomorphic to the symmetric one.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2.4 (the Morse–Bott complex) and §6.2.5 (its invariance).
* A. Hatcher, *Algebraic Topology*, Theorem 2.10 (the prism operator of a homotopy).
-/

public section

open CategoryTheory

namespace TauCeti

namespace BottChainData

variable {R : Type*} [Ring R] {N : Type*} [AddCommGroup N] [Module R N]

/-! ### The Bott data and its differential -/

section Data

variable (boundary : N →ₗ[R] N) (hboundary : boundary ∘ₗ boundary = 0) (F : N →ₗ[R] N)
  (hF : boundary ∘ₗ F = F ∘ₗ boundary)

/-- **The Bott data of `cos θ` on the torus** with trajectory correspondence `F` from the maximum
circle to the minimum circle. The components are the minimum circle `C₀ = 0`, of negative-normal
rank `0`, and the maximum circle `C₁ = 1`, of rank `1`, both of dimension `1` and identified with
the circle of the coordinate `φ`, so that both carry the chains `N` with boundary `boundary`. The
only pushforward is `P_{C₁C₀} = -F`, a chain map; its sign `(-1)^g` with `g = 1` makes the signed
correspondence `F`. For the sheared metric `F = (R_A)_* - id`, and for the symmetric one `F = 0`.
The torus is the trivial circle bundle over the circle of `θ`, so these are the Bott data
`TauCeti.BottChainData.morseBundle` of `cos θ` pulled back to it, with the transport `-F` from
`C₁` to `C₀`. -/
def shearedTorus : BottChainData R (Fin 2) fun _ ↦ N :=
  morseBundle (fun C ↦ (C : ℕ)) 1 (fun _ ↦ boundary) (fun _ ↦ hboundary)
    (fun C D ↦ if C = 1 ∧ D = 0 then -F else 0)
    (fun C D h ↦ by fin_cases C <;> fin_cases D <;> simp_all)
    (fun C D ↦ by fin_cases C <;> fin_cases D <;> simp [hF])
    (fun C D ↦ by fin_cases C <;> fin_cases D <;> simp)

@[simp]
theorem shearedTorus_rank :
    (shearedTorus boundary hboundary F hF).rank = fun C : Fin 2 ↦ (C : ℕ) :=
  morseBundle_rank ..

@[simp]
theorem shearedTorus_dim : (shearedTorus boundary hboundary F hF).dim = fun _ ↦ 1 :=
  morseBundle_dim ..

@[simp]
theorem shearedTorus_boundary (C : Fin 2) :
    (shearedTorus boundary hboundary F hF).boundary C = boundary :=
  congrFun (morseBundle_boundary ..) C

@[simp]
theorem shearedTorus_pushforward (C D : Fin 2) :
    (shearedTorus boundary hboundary F hF).pushforward C D = if C = 1 ∧ D = 0 then -F else 0 :=
  congrFun₂ (morseBundle_pushforward ..) C D

/-- **The trajectory correspondence of the model**: the signed correspondence from the maximum
circle to the minimum circle is `F`. -/
@[simp]
theorem correspondence_shearedTorus_one_zero :
    (shearedTorus boundary hboundary F hF).correspondence 1 0 = F := by
  ext x
  simp [correspondence_apply, bottCorrespondenceExponent_def, bottTrajectoryDim_def]

/-- The model has no other trajectory correspondence. -/
theorem correspondence_shearedTorus_of_ne {C D : Fin 2} (h : ¬(C = 1 ∧ D = 0)) :
    (shearedTorus boundary hboundary F hF).correspondence C D = 0 := by
  ext x
  simp [correspondence_apply, h]

/-- **The Bott differential on the minimum circle** is `∂ x + F y`. -/
@[simp high]
theorem differential_shearedTorus_apply_zero (x : Fin 2 → N) :
    (shearedTorus boundary hboundary F hF).differential x 0 = boundary (x 0) + F (x 1) := by
  simp [differential_apply, correspondence_shearedTorus_of_ne]

/-- **The Bott differential on the maximum circle** is the shifted boundary `-∂ y`. -/
@[simp high]
theorem differential_shearedTorus_apply_one (x : Fin 2 → N) :
    (shearedTorus boundary hboundary F hF).differential x 1 = -boundary (x 1) := by
  simp [differential_apply, correspondence_shearedTorus_of_ne]

/-- With the correspondence `0` of the symmetric metric, the model has no trajectories. -/
theorem shearedTorus_zero :
    shearedTorus boundary hboundary 0 (by simp) =
      ofBoundary (fun C : Fin 2 ↦ (C : ℕ)) (fun _ ↦ 1) (fun _ ↦ boundary) fun _ ↦ hboundary := by
  ext <;> simp

end Data

/-! ### The shear -/

section Shear

variable (P : N →ₗ[R] N)

/-- **The shear** `Φ (x, y) = (x + P y, y)` of the chains `(x, y)` on the minimum and maximum
circles, with inverse `(x - P y, y)`. -/
def shearedTorusShear : (Fin 2 → N) ≃ₗ[R] (Fin 2 → N) where
  toFun x := ![x 0 + P (x 1), x 1]
  invFun x := ![x 0 - P (x 1), x 1]
  map_add' x y := by
    funext C
    fin_cases C <;> simp [add_add_add_comm]
  map_smul' r x := by
    funext C
    fin_cases C <;> simp
  left_inv x := by
    funext C
    fin_cases C <;> simp
  right_inv x := by
    funext C
    fin_cases C <;> simp

@[simp]
theorem shearedTorusShear_apply_zero (x : Fin 2 → N) :
    shearedTorusShear P x 0 = x 0 + P (x 1) :=
  (rfl)

@[simp]
theorem shearedTorusShear_apply_one (x : Fin 2 → N) : shearedTorusShear P x 1 = x 1 :=
  (rfl)

@[simp]
theorem shearedTorusShear_symm_apply_zero (x : Fin 2 → N) :
    (shearedTorusShear P).symm x 0 = x 0 - P (x 1) :=
  (rfl)

@[simp]
theorem shearedTorusShear_symm_apply_one (x : Fin 2 → N) :
    (shearedTorusShear P).symm x 1 = x 1 :=
  (rfl)

/-- The inverse shear of a chain `(0, y)` on the maximum circle is `(-P y, y)`. -/
theorem shearedTorusShear_symm_vecCons_zero (y : N) :
    (shearedTorusShear P).symm ![0, y] = ![-P y, y] := by
  funext C
  fin_cases C <;> simp

variable (boundary : N →ₗ[R] N) (hboundary : boundary ∘ₗ boundary = 0) (F G : N →ₗ[R] N)
  (hF : boundary ∘ₗ F = F ∘ₗ boundary) (hG : boundary ∘ₗ G = G ∘ₗ boundary)

/-- **The change of basis of the sheared torus**: the shear `Φ (x, y) = (x + P y, y)` intertwines
the Bott differentials `D_F (x, y) = (∂ x + F y, -∂ y)` and `D_G` exactly when
`∂ P + P ∂ = F - G`. For the rotation prism `P` of the sheared metric and `G = 0`, this is
`D₀ Φ = Φ D` for the symmetric differential `D₀ (x, y) = (∂ x, -∂ y)`. -/
theorem differential_shearedTorusShear_iff :
    (∀ x, (shearedTorus boundary hboundary G hG).differential (shearedTorusShear P x) =
        shearedTorusShear P ((shearedTorus boundary hboundary F hF).differential x)) ↔
      boundary ∘ₗ P + P ∘ₗ boundary = F - G := by
  constructor
  · intro h
    ext y
    -- the `C₀`-component of `D_G (Φ (0, y)) = Φ (D_F (0, y))` is `∂ P y + G y = F y - P ∂ y`
    have hy : boundary (P y) + G y = F y + -P (boundary y) := by
      simpa using congrFun (h ![0, y]) 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
    linear_combination (norm := module) hy
  · intro h x
    -- `(∂ P + P ∂) y = (F - G) y` for `y = x 1`, in the form `∂ P y + P ∂ y + G y = F y`
    have hy : boundary (P (x 1)) + P (boundary (x 1)) + G (x 1) = F (x 1) :=
      eq_sub_iff_add_eq.1 (LinearMap.congr_fun h (x 1))
    refine funext (Fin.forall_fin_two.2 ⟨?_, by simp⟩)
    simp only [differential_shearedTorus_apply_zero, shearedTorusShear_apply_zero,
      shearedTorusShear_apply_one, map_add, differential_shearedTorus_apply_one, map_neg, ← hy]
    abel

/-- **A cycle of the maximum circle lifts as `(-P y, y)`**: if `∂ y = 0` and `∂ P + P ∂ = F`, then
`(-P y, y)` is a cycle of the Bott differential `D (x, y) = (∂ x + F y, -∂ y)`. It is the inverse
shear of the cycle `(0, y)` of the symmetric differential
(`TauCeti.BottChainData.shearedTorusShear_symm_vecCons_zero`). -/
theorem differential_shearedTorus_vecCons_neg_eq_zero (hP : boundary ∘ₗ P + P ∘ₗ boundary = F)
    {y : N} (hy : boundary y = 0) :
    (shearedTorus boundary hboundary F hF).differential ![-P y, y] = 0 := by
  have h := LinearMap.congr_fun hP y
  simp only [LinearMap.add_apply, LinearMap.comp_apply, hy, map_zero, add_zero] at h
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp [h]
  · simp [hy]

end Shear

/-! ### The graded Bott complexes -/

section Complex

variable (boundary : N →ₗ[R] N) (hboundary : boundary ∘ₗ boundary = 0) (F G : N →ₗ[R] N)
  (hF : boundary ∘ₗ F = F ∘ₗ boundary) (hG : boundary ∘ₗ G = G ∘ₗ boundary)
  {S : ℤ → Submodule R N}

/-- A chain of the model has total degree `k` exactly when its component on the minimum circle has
chain degree `k` and its component on the maximum circle, shifted by the rank `1`, has chain
degree `k - 1`. -/
theorem mem_totalDegree_shearedTorus_iff {k : ℤ} {x : Fin 2 → N} :
    x ∈ (shearedTorus boundary hboundary F hF).totalDegree (fun _ ↦ S) k ↔
      x 0 ∈ S k ∧ x 1 ∈ S (k - 1) := by
  simp [mem_totalDegree_iff, Fin.forall_fin_two]

variable {boundary F} in
/-- The pushforwards of the model shift the chain degree by `d_CD`, as `chainComplex` requires,
when `F` preserves the degree. -/
theorem shearedTorus_pushforward_mem (hFS : ∀ j, ∀ x ∈ S j, F x ∈ S j) (C D : Fin 2) (j : ℤ)
    (x : N) (hx : x ∈ S j) :
    (shearedTorus boundary hboundary F hF).pushforward C D x ∈
      S (j + bottDegreeShift (shearedTorus boundary hboundary F hF).rank C D) := by
  fin_cases C <;> fin_cases D <;>
    simp [bottDegreeShift_def, (S j).neg_mem (hFS j x hx)]

variable {boundary} in
/-- The boundaries of the model lower the chain degree by one, as `chainComplex` requires, when
`boundary` does. -/
theorem shearedTorus_boundary_mem (hboundaryS : ∀ j, ∀ x ∈ S j, boundary x ∈ S (j - 1))
    (C : Fin 2) (j : ℤ) (x : N) (hx : x ∈ S j) :
    (shearedTorus boundary hboundary F hF).boundary C x ∈ S (j - 1) := by
  simpa only [shearedTorus_boundary] using hboundaryS j x hx

variable (S)
variable (hboundaryS : ∀ j, ∀ x ∈ S j, boundary x ∈ S (j - 1)) (hFS : ∀ j, ∀ x ∈ S j, F x ∈ S j)
  (hGS : ∀ j, ∀ x ∈ S j, G x ∈ S j)

/-- **The Bott chain complex of the model** for a grading `S` of the chains in which the boundary
lowers the degree by one and `F` preserves it. Its term of degree `k` is the module of chains of
total degree `k` (`TauCeti.BottChainData.shearedTorusComplex_X`). -/
@[expose] noncomputable def shearedTorusComplex : ChainComplex (ModuleCat R) ℤ :=
  (shearedTorus boundary hboundary F hF).chainComplex (S := fun _ ↦ S)
    (shearedTorus_boundary_mem hboundary F hF hboundaryS)
    (shearedTorus_pushforward_mem hboundary hF hFS)

/-- The term of degree `k` of the Bott complex of the model is the module of chains of total
degree `k`. -/
@[simp]
theorem shearedTorusComplex_X (k : ℤ) :
    (shearedTorusComplex boundary hboundary F hF S hboundaryS hFS).X k =
      ModuleCat.of R ((shearedTorus boundary hboundary F hF).totalDegree (fun _ ↦ S) k) :=
  (rfl)

/-- The differential of the Bott complex of the model is the Bott differential. -/
@[simp]
theorem shearedTorusComplex_d_apply (j : ℤ)
    (x : (shearedTorus boundary hboundary F hF).totalDegree (fun _ ↦ S) (j + 1)) :
    (((shearedTorusComplex boundary hboundary F hF S hboundaryS hFS).d (j + 1) j).hom x :
        (shearedTorus boundary hboundary F hF).totalDegree (fun _ ↦ S) j).val =
      (shearedTorus boundary hboundary F hF).differential x.val :=
  chainComplex_d_apply _ _ _ _ x

variable {P : N →ₗ[R] N} (hPS : ∀ j, ∀ x ∈ S j, P x ∈ S (j + 1))

/-- **The sheared torus is isomorphic to the symmetric one.** If `∂ P + P ∂ = F - G` and `P` raises
the degree by one, the shear `Φ (x, y) = (x + P y, y)` is an isomorphism from the Bott chain
complex of the correspondence `F` to that of `G`. -/
noncomputable def shearedTorusComplexIso (hP : boundary ∘ₗ P + P ∘ₗ boundary = F - G) :
    shearedTorusComplex boundary hboundary F hF S hboundaryS hFS ≅
      shearedTorusComplex boundary hboundary G hG S hboundaryS hGS :=
  chainComplexIsoOfLinearEquiv _ _ _ _ _ _ (shearedTorusShear P)
    (fun k ↦ by
      ext x
      have hP : x 1 ∈ S (k - 1) → P (x 1) ∈ S k := fun h ↦ by
        simpa using hPS _ _ h
      rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap,
        mem_totalDegree_shearedTorus_iff, mem_totalDegree_shearedTorus_iff]
      simp only [LinearEquiv.coe_toLinearMap, shearedTorusShear_symm_apply_zero,
        shearedTorusShear_symm_apply_one]
      constructor
      · rintro ⟨h0, h1⟩
        exact ⟨by simpa using (S k).add_mem h0 (hP h1), h1⟩
      · rintro ⟨h0, h1⟩
        exact ⟨(S k).sub_mem h0 (hP h1), h1⟩)
    ((differential_shearedTorusShear_iff P boundary hboundary F G hF hG).2 hP)

/-- The isomorphism `Φ` is the shear `(x, y) ↦ (x + P y, y)` on chains. -/
@[simp]
theorem shearedTorusComplexIso_hom_f_apply (hP : boundary ∘ₗ P + P ∘ₗ boundary = F - G) (k : ℤ)
    (x : (shearedTorus boundary hboundary F hF).totalDegree (fun _ ↦ S) k) :
    (((shearedTorusComplexIso boundary hboundary F G hF hG S hboundaryS hFS hGS hPS hP).hom.f
        k).hom x : (shearedTorus boundary hboundary G hG).totalDegree (fun _ ↦ S) k).val =
      shearedTorusShear P x.val :=
  chainComplexIsoOfLinearEquiv_hom_f_apply _ _ _ _ _ _ _ _ _ k x

/-- The inverse of `Φ` is the shear `(x, y) ↦ (x - P y, y)` on chains. -/
@[simp]
theorem shearedTorusComplexIso_inv_f_apply (hP : boundary ∘ₗ P + P ∘ₗ boundary = F - G) (k : ℤ)
    (x : (shearedTorus boundary hboundary G hG).totalDegree (fun _ ↦ S) k) :
    (((shearedTorusComplexIso boundary hboundary F G hF hG S hboundaryS hFS hGS hPS hP).inv.f
        k).hom x : (shearedTorus boundary hboundary F hF).totalDegree (fun _ ↦ S) k).val =
      (shearedTorusShear P).symm x.val :=
  chainComplexIsoOfLinearEquiv_inv_f_apply _ _ _ _ _ _ _ _ _ k x

end Complex

end BottChainData

/-! ### Cellular chains of the circle with `n` vertices -/

section CirclePolygon

variable (R : Type*) [Ring R] (n : ℕ)

/-- **The cellular boundary of the circle with `n` vertices.** The edge `e_i` runs from `v_i` to
`v_{i + 1}`, so `∂ e_i = v_{i + 1} - v_i` and `∂ v_i = 0`: the coefficient of `v_i` in the boundary
of a chain is `e_{i - 1} - e_i`. -/
def circlePolygonBoundary : (ZMod n → R) × (ZMod n → R) →ₗ[R] (ZMod n → R) × (ZMod n → R) :=
  LinearMap.inl R _ _ ∘ₗ (LinearMap.funLeft R R (· - 1) - LinearMap.id) ∘ₗ LinearMap.snd R _ _

/-- **The rotation of the circle by `k` of its `n` steps**, `R_A` for `A = 2πk/n`, on cellular
chains: it sends `v_i` to `v_{i + k}` and `e_i` to `e_{i + k}`. -/
def circlePolygonRotation (k : ℕ) :
    (ZMod n → R) × (ZMod n → R) →ₗ[R] (ZMod n → R) × (ZMod n → R) :=
  (LinearMap.funLeft R R (· - (k : ZMod n))).prodMap (LinearMap.funLeft R R (· - (k : ZMod n)))

/-- **The prism operator of the rotation homotopy** `H (s, φ) = φ + s A`, `0 ≤ s ≤ 1`, on cellular
chains: the image of `[0, 1] × v_i` is the path `e_i + ⋯ + e_{i + k - 1}` from `v_i` to `v_{i + k}`,
and that of `[0, 1] × e_i` is degenerate, with no cellular component. So the coefficient of `e_i` in
the prism of a chain is the sum of the coefficients of `v_{i - m}` for `m < k`. -/
def circlePolygonPrism (k : ℕ) :
    (ZMod n → R) × (ZMod n → R) →ₗ[R] (ZMod n → R) × (ZMod n → R) :=
  LinearMap.inr R _ _ ∘ₗ (∑ m ∈ Finset.range k, LinearMap.funLeft R R (· - (m : ZMod n))) ∘ₗ
    LinearMap.fst R _ _

variable {R n}

@[simp]
theorem circlePolygonBoundary_apply (x : (ZMod n → R) × (ZMod n → R)) :
    circlePolygonBoundary R n x = (fun i ↦ x.2 (i - 1) - x.2 i, 0) := by
  ext i <;> simp [circlePolygonBoundary, LinearMap.funLeft]

@[simp]
theorem circlePolygonRotation_apply (k : ℕ) (x : (ZMod n → R) × (ZMod n → R)) :
    circlePolygonRotation R n k x = (fun i ↦ x.1 (i - k), fun i ↦ x.2 (i - k)) := by
  simp [circlePolygonRotation, LinearMap.funLeft, Function.comp_def]

@[simp]
theorem circlePolygonPrism_apply (k : ℕ) (x : (ZMod n → R) × (ZMod n → R)) :
    circlePolygonPrism R n k x = (0, fun i ↦ ∑ m ∈ Finset.range k, x.1 (i - m)) := by
  ext i <;> simp [circlePolygonPrism, LinearMap.funLeft, Finset.sum_apply]

variable (R n)

/-- The cellular boundary of the circle squares to zero. -/
@[simp]
theorem circlePolygonBoundary_comp_circlePolygonBoundary :
    circlePolygonBoundary R n ∘ₗ circlePolygonBoundary R n = 0 :=
  LinearMap.ext fun x ↦ by ext <;> simp

/-- The rotation is a chain map. -/
theorem circlePolygonBoundary_comp_circlePolygonRotation (k : ℕ) :
    circlePolygonBoundary R n ∘ₗ circlePolygonRotation R n k =
      circlePolygonRotation R n k ∘ₗ circlePolygonBoundary R n :=
  LinearMap.ext fun x ↦ by ext i <;> simp [sub_right_comm]

/-- The correspondence `(R_A)_* - id` of the sheared torus on cellular chains is a chain map. -/
theorem circlePolygonBoundary_comp_circlePolygonRotation_sub_id (k : ℕ) :
    circlePolygonBoundary R n ∘ₗ (circlePolygonRotation R n k - LinearMap.id) =
      (circlePolygonRotation R n k - LinearMap.id) ∘ₗ circlePolygonBoundary R n := by
  rw [LinearMap.comp_sub, LinearMap.sub_comp, circlePolygonBoundary_comp_circlePolygonRotation,
    LinearMap.comp_id, LinearMap.id_comp]

/-- **The rotation is the identity only for a full turn**: over a nontrivial ring, the rotation by
`k` of the `n` steps is the identity on cellular chains exactly when `k ≡ 0 (mod n)`. -/
theorem circlePolygonRotation_eq_id_iff [Nontrivial R] (k : ℕ) :
    circlePolygonRotation R n k = LinearMap.id ↔ (k : ZMod n) = 0 := by
  refine ⟨fun h ↦ ?_, fun hk ↦ LinearMap.ext fun x ↦ by simp [hk]⟩
  have hx := congrFun (congrArg Prod.fst (LinearMap.congr_fun h (Pi.single 0 1, 0))) (k : ZMod n)
  by_contra hk
  simp [Pi.single_apply, hk] at hx

/-- The telescoping sum `∑_{m < k} v (i - m - 1) - ∑_{m < k} v (i - m) = v (i - k) - v i`. -/
private theorem sum_range_sub_sub_one (v : ZMod n → R) (i : ZMod n) (k : ℕ) :
    ∑ m ∈ Finset.range k, v (i - m - 1) - ∑ m ∈ Finset.range k, v (i - m) = v (i - k) - v i := by
  rw [← Finset.sum_sub_distrib]
  simpa [sub_sub] using Finset.sum_range_sub (fun m : ℕ ↦ v (i - m)) k

/-- **The prism identity** `∂ P + P ∂ = (R_A)_* - id` for the rotation homotopy on the cellular
chains of the circle. On a vertex, `∂ P v_i = v_{i + k} - v_i` and `P ∂ v_i = 0`; on an edge,
`∂ P e_i = 0` and `P ∂ e_i = P v_{i + 1} - P v_i = e_{i + k} - e_i`. -/
theorem circlePolygonBoundary_comp_circlePolygonPrism_add (k : ℕ) :
    circlePolygonBoundary R n ∘ₗ circlePolygonPrism R n k +
        circlePolygonPrism R n k ∘ₗ circlePolygonBoundary R n =
      circlePolygonRotation R n k - LinearMap.id := by
  refine LinearMap.ext fun x ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · -- on the vertices, `P ∂ x = 0` and `∂ P x` is the telescoping sum of the vertex coefficients
    simp [sub_right_comm _ (1 : ZMod n), sum_range_sub_sub_one]
  · -- on the edges, `∂ P x = 0` and `P ∂ x` is the telescoping sum of the edge coefficients
    simp [sum_range_sub_sub_one]

variable {R n}

/-- **The cellular cycles of the circle**: a cellular chain of the circle with `n` vertices is a
cycle exactly when all its edge coefficients are equal. -/
theorem circlePolygonBoundary_eq_zero_iff {x : (ZMod n → R) × (ZMod n → R)} :
    circlePolygonBoundary R n x = 0 ↔ ∀ i, x.2 i = x.2 0 := by
  simp only [circlePolygonBoundary_apply, Prod.mk_eq_zero, and_true, funext_iff, Pi.zero_apply,
    sub_eq_zero]
  refine ⟨fun h i ↦ ?_, fun h i ↦ by rw [h, h i]⟩
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
  induction z using Int.induction_on with
  | zero => simp
  | succ m ih => simpa [← ih] using (h ((m : ℤ) + 1 : ℤ)).symm
  | pred m ih => simpa [← ih] using h (-(m : ℤ) : ℤ)

/-- **The cellular boundaries of the circle**: for `n > 0`, a cellular chain of the circle with `n`
vertices is a boundary exactly when it has no edge coefficients and its vertex coefficients sum to
zero. -/
theorem mem_range_circlePolygonBoundary_iff [NeZero n] {x : (ZMod n → R) × (ZMod n → R)} :
    x ∈ LinearMap.range (circlePolygonBoundary R n) ↔ ∑ i, x.1 i = 0 ∧ x.2 = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    simpa [Finset.sum_sub_distrib, sub_eq_zero] using (Equiv.subRight (1 : ZMod n)).sum_comp y.2
  · rintro ⟨h1, h2⟩
    -- the edge chain `e_i = -(x₁ 0 + ⋯ + x₁ i)`, read on the representatives `0 ≤ i < n`
    refine ⟨(0, fun i ↦ -∑ m ∈ Finset.range (i.val + 1), x.1 m), Prod.ext (funext fun i ↦ ?_)
      (by simp [h2])⟩
    obtain ⟨j, hj, rfl⟩ : ∃ j < n, (j : ZMod n) = i :=
      ⟨i.val, ZMod.val_lt i, ZMod.natCast_zmod_val i⟩
    simp only [circlePolygonBoundary_apply, neg_sub_neg]
    rw [ZMod.val_natCast_of_lt hj, Finset.sum_range_succ]
    cases j with
    | zero =>
      -- `0 - 1 = n - 1`, and the sum over all the vertices vanishes
      have h : ((0 : ℕ) : ZMod n) - 1 = ((n - 1 : ℕ) : ZMod n) := by
        rw [Nat.cast_pred (NeZero.pos n), ZMod.natCast_self, Nat.cast_zero]
      have hsum : ∑ m ∈ Finset.range n, x.1 m = 0 := by
        rw [← h1, ← ZMod.sum_val_eq_sum_range fun m ↦ x.1 m]
        simp only [ZMod.natCast_zmod_val]
      rw [h, ZMod.val_natCast_of_lt (Nat.sub_lt (NeZero.pos n) one_pos),
        Nat.sub_add_cancel NeZero.one_le, hsum]
      simp
    | succ j =>
      have h : ((j + 1 : ℕ) : ZMod n) - 1 = (j : ZMod n) := by
        push_cast
        ring
      rw [h, ZMod.val_natCast_of_lt (by omega), add_sub_cancel_left]

variable (R n) in
/-- **The cell coefficient of a cellular chain of the circle with `n` vertices**: for `i = 0` the
sum of its vertex coefficients, and for `i = 1` the coefficient of the edge `e₀`. On the cycles of
degree `i` it vanishes exactly on the boundaries (`TauCeti.circlePolygonBoundary_eq_zero_iff`,
`TauCeti.mem_range_circlePolygonBoundary_iff`), so it identifies the cellular homology `Hᵢ = R` of
the circle (`TauCeti.BottChainData.shearedTorusPolygonComponentHomologyEquiv`). -/
def circlePolygonCellCoeff [NeZero n] (i : Fin 2) : (ZMod n → R) × (ZMod n → R) →ₗ[R] R :=
  ![(∑ v : ZMod n, LinearMap.proj (R := R) (φ := fun _ ↦ R) v) ∘ₗ
      LinearMap.fst R (ZMod n → R) (ZMod n → R),
    LinearMap.proj (R := R) (φ := fun _ : ZMod n ↦ R) 0 ∘ₗ
      LinearMap.snd R (ZMod n → R) (ZMod n → R)] i

/-- The vertex coefficient of a cellular chain of the circle is the sum of its vertex
coefficients. -/
@[simp]
theorem circlePolygonCellCoeff_zero [NeZero n] (x : (ZMod n → R) × (ZMod n → R)) :
    circlePolygonCellCoeff R n 0 x = ∑ v, x.1 v := by
  simp [circlePolygonCellCoeff]

/-- The edge coefficient of a cellular chain of the circle is the coefficient of the edge `e₀`. -/
@[simp]
theorem circlePolygonCellCoeff_one [NeZero n] (x : (ZMod n → R) × (ZMod n → R)) :
    circlePolygonCellCoeff R n 1 x = x.2 0 := by
  simp [circlePolygonCellCoeff]

/-- The cellular boundary lowers the degree by one. -/
theorem circlePolygonBoundary_mem_sphereCellGrading {j : ℤ} {x : (ZMod n → R) × (ZMod n → R)}
    (hx : x ∈ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 j) :
    circlePolygonBoundary R n x ∈ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 (j - 1) := by
  rw [mem_sphereCellGrading_iff] at hx ⊢
  refine ⟨fun h ↦ ?_, fun _ ↦ by simp⟩
  ext i
  simp [hx.2 (by omega)]

/-- The rotation preserves the degree. -/
theorem circlePolygonRotation_mem_sphereCellGrading (k : ℕ) {j : ℤ}
    {x : (ZMod n → R) × (ZMod n → R)} (hx : x ∈ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 j) :
    circlePolygonRotation R n k x ∈ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 j := by
  rw [mem_sphereCellGrading_iff] at hx ⊢
  exact ⟨fun h ↦ by ext; simp [hx.1 h], fun h ↦ by ext; simp [hx.2 h]⟩

/-- The prism operator raises the degree by one. -/
theorem circlePolygonPrism_mem_sphereCellGrading (k : ℕ) {j : ℤ}
    {x : (ZMod n → R) × (ZMod n → R)} (hx : x ∈ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 j) :
    circlePolygonPrism R n k x ∈ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 (j + 1) := by
  rw [mem_sphereCellGrading_iff] at hx ⊢
  refine ⟨fun _ ↦ by simp, fun h ↦ ?_⟩
  ext i
  simp [hx.1 (by omega)]

end CirclePolygon

/-! ### The cellular sheared torus -/

namespace BottChainData

variable (R : Type*) [Ring R] (n k : ℕ)

/-- **The cellular Bott complex of the sheared torus** for the rotation `R_A` by `A = 2πk/n`: the
Bott complex of `cos θ` on the torus with the cellular chains of the circle with `n` vertices on
both critical circles and the correspondence `(R_A)_* - id` from the maximum to the minimum
circle. -/
noncomputable abbrev shearedTorusPolygonComplex : ChainComplex (ModuleCat R) ℤ :=
  shearedTorusComplex (circlePolygonBoundary R n)
    (circlePolygonBoundary_comp_circlePolygonBoundary R n)
    (circlePolygonRotation R n k - LinearMap.id)
    (circlePolygonBoundary_comp_circlePolygonRotation_sub_id R n k)
    (sphereCellGrading R (ZMod n → R) (ZMod n → R) 1)
    (fun _ _ ↦ circlePolygonBoundary_mem_sphereCellGrading)
    (fun _ _ hx ↦ (sphereCellGrading R (ZMod n → R) (ZMod n → R) 1 _).sub_mem
      (circlePolygonRotation_mem_sphereCellGrading k hx) hx)

/-- **The cellular Bott complex of the symmetric torus**: the Bott complex of `cos θ` on the torus
with the cellular chains of the circle with `n` vertices on both critical circles and no
trajectory correspondence, as for the symmetric metric. -/
noncomputable abbrev symmetricTorusPolygonComplex : ChainComplex (ModuleCat R) ℤ :=
  shearedTorusComplex (circlePolygonBoundary R n)
    (circlePolygonBoundary_comp_circlePolygonBoundary R n) 0 (by simp)
    (sphereCellGrading R (ZMod n → R) (ZMod n → R) 1)
    (fun _ _ ↦ circlePolygonBoundary_mem_sphereCellGrading)
    (fun _ _ _ ↦ by simp)

/-- **The cellular sheared torus is isomorphic to the symmetric one**: the shear by the rotation
prism, `Φ (x, y) = (x + P y, y)`, is an isomorphism from the cellular Bott complex with
correspondence `(R_A)_* - id` to that with correspondence `0`, the symmetric metric. -/
noncomputable def shearedTorusPolygonComplexIso :
    shearedTorusPolygonComplex R n k ≅ symmetricTorusPolygonComplex R n :=
  shearedTorusComplexIso _ _ _ _ _ _ _ _ _ _
    (fun _ _ ↦ circlePolygonPrism_mem_sphereCellGrading k)
    (by rw [circlePolygonBoundary_comp_circlePolygonPrism_add, sub_zero])

/-- The isomorphism of the cellular models is the shear `(x, y) ↦ (x + P y, y)` by the rotation
prism on chains. -/
@[simp]
theorem shearedTorusPolygonComplexIso_hom_f_apply (j : ℤ)
    (x : (shearedTorusPolygonComplex R n k).X j) :
    (((shearedTorusPolygonComplexIso R n k).hom.f j).hom x :
        (shearedTorus (circlePolygonBoundary R n)
          (circlePolygonBoundary_comp_circlePolygonBoundary R n) 0 (by simp)).totalDegree
            (fun _ ↦ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1) j).val =
      shearedTorusShear (circlePolygonPrism R n k)
        (x : (shearedTorus (circlePolygonBoundary R n)
          (circlePolygonBoundary_comp_circlePolygonBoundary R n)
          (circlePolygonRotation R n k - LinearMap.id)
          (circlePolygonBoundary_comp_circlePolygonRotation_sub_id R n k)).totalDegree
            (fun _ ↦ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1) j).val :=
  shearedTorusComplexIso_hom_f_apply ..

/-- The inverse of the isomorphism of the cellular models is the shear `(x, y) ↦ (x - P y, y)` by
the rotation prism on chains. -/
@[simp]
theorem shearedTorusPolygonComplexIso_inv_f_apply (j : ℤ)
    (x : (shearedTorus (circlePolygonBoundary R n)
      (circlePolygonBoundary_comp_circlePolygonBoundary R n) 0 (by simp)).totalDegree
        (fun _ ↦ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1) j) :
    (((shearedTorusPolygonComplexIso R n k).inv.f j).hom x :
        (shearedTorus (circlePolygonBoundary R n)
          (circlePolygonBoundary_comp_circlePolygonBoundary R n)
          (circlePolygonRotation R n k - LinearMap.id)
          (circlePolygonBoundary_comp_circlePolygonRotation_sub_id R n k)).totalDegree
            (fun _ ↦ sphereCellGrading R (ZMod n → R) (ZMod n → R) 1) j).val =
      (shearedTorusShear (circlePolygonPrism R n k)).symm x.val :=
  shearedTorusComplexIso_inv_f_apply ..

end BottChainData

end TauCeti
