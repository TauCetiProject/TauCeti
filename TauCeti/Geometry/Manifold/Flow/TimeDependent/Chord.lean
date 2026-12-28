/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Linearized
import TauCeti.Geometry.Manifold.Flow.TimeDependent.LocalDiffeomorph
import TauCeti.Geometry.Manifold.MFDeriv.Coincidence

/-!
# Chords of a time-dependent vector field between two maps

Let `X` be a jointly `C¹` time-dependent vector field on a Hausdorff manifold `M`, with
time-dependent flow `φ_{s,t} = TauCeti.timeDependentFlowOf X s t`. A **chord** of `X` from a set
`A₀` to a set `A₁` is a solution `γ` of `γ' t = X t (γ t)`, defined for all time, which starts in
`A₀` at time `0` and lies in `A₁` at time `1` (`TauCeti.chords`). For a time-dependent Hamiltonian
vector field with complete suspension and two Lagrangian submanifolds `L₀`, `L₁`, their
restrictions to `[0, 1]` are the Hamiltonian chords from `L₀` to `L₁`. Two further descriptions of
these chords need more hypotheses:

* Let `M` be finite-dimensional and without boundary, let the symplectic form be exact, `ω = dα`,
  let `L₀` and `L₁` be exact, with `C¹` primitives `f₀` and `f₁` of the restrictions of `α`, and let
  the Hamiltonian be jointly `C¹`. Then the chords are the critical points of the action which
  `α`, `f₀` and `f₁` define on `C²` paths from `L₀` to `L₁`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.isLagrangianPathActionCritical_iff`).
* If `L₀` and `L₁` are compact, all chords are nondegenerate in the sense below, and the usual
  hypotheses under which the Floer complex of the pair is defined hold, such as the vanishing of
  the symplectic area on `π₂(M, L₀)` and `π₂(M, L₁)`, then the chords are its generators. The Floer
  complex is not constructed here.

For the zero field the chords from `A₀` to `A₁` are the constant paths at the points of `A₀ ∩ A₁`.

A solution is determined by its value at time `0`, so when the suspension of `X` is complete, the
chords from `A₀` to `A₁` correspond to the points `x ∈ A₀` with `φ_{0,1} x ∈ A₁`
(`TauCeti.chordsEquiv`), that is, to the points of `φ_{0,1}(A₀) ∩ A₁`.

For the differential results assume that `M` is boundaryless and modelled on a complete space.
Let `A₀` and `A₁` be the images of maps `i₀ : N₀ → M` and `i₁ : N₁ → M`, such as Lagrangian
immersions. A pair `(y₀, y₁)` with `φ_{0,1}` defined at `i₀ y₀` and `φ_{0,1}(i₀ y₀) = i₁ y₁`, which
for a complete suspension gives the chord through `i₀ y₀`, is **nondegenerate**
(`TauCeti.IsNondegenerateChord`) when the differential of `φ_{0,1}` carries the tangent space of
`i₀` at `y₀` to a complement of the tangent space of `i₁` at `y₁`, that is, when the ranges of the
differentials of `φ_{0,1} ∘ i₀` at `y₀` and of `i₁` at `y₁` are complementary
(`TauCeti.isNondegenerateChord_iff_isCompl_range_mfderiv_comp`). For immersions of complementary
dimensions, such as two Lagrangian immersions, this is the transversality of `φ_{0,1} ∘ i₀` and `i₁`
at `(y₀, y₁)`: the chords between two Lagrangians are nondegenerate exactly when the image of `L₀`
under the time-one map meets `L₁` transversally. Along a chord `γ` the differential of `φ_{0,1}` is
the linearized flow `TauCeti.linearizedFlowAlong` at time `1`
(`TauCeti.isNondegenerateChord_iff_linearizedFlowAlong`). As motivation only: in a trivialization
along `γ`, this linearized flow plays the role of the propagator in
`TauCeti.PathSobolev.isInvertible_boundaryValueOperator_iff`, whose action on the boundary
conditions decides the invertibility of a boundary value operator; no identification of the two is
proved here.

For immersions modelled on finite-dimensional spaces, nondegenerate chords are isolated
(`TauCeti.IsNondegenerateChord.eventually_timeDependentFlowOf_apply_ne_apply`), by the isolation of
coincidences with disjoint tangent ranges
(`TauCeti.eventually_apply_ne_apply_of_disjoint_range_mfderiv`). So if the
suspension of `X` is complete, `N₀` and `N₁` are compact and all chords are nondegenerate, there are
only finitely many chords (`TauCeti.finite_chords_range_of_isNondegenerateChord`). This applies to
the Hamiltonian chords between two compact Lagrangians.

## Main definitions

* `TauCeti.chords X A₀ A₁`: the chords of `X` from `A₀` to `A₁`.
* `TauCeti.IsNondegenerateChord I₀ I₁ X i₀ i₁ y₀ y₁`: `(y₀, y₁)` gives a nondegenerate chord of
  `X` from `i₀` to `i₁`.

## Main results

* `TauCeti.chordsEquiv`: for a complete suspension, chords are determined by their starting points,
  the points of `A₀` carried into `A₁` by the time-one map.
* `TauCeti.isNondegenerateChord_iff_isCompl_range_mfderiv_comp`: nondegeneracy is
  complementarity of the tangent ranges of `φ_{0,1} ∘ i₀` and `i₁`.
* `TauCeti.isNondegenerateChord_iff_linearizedFlowAlong`: nondegeneracy in terms of the linearized
  flow along the chord.
* `TauCeti.IsNondegenerateChord.eventually_timeDependentFlowOf_apply_ne_apply`: nondegenerate
  chords between immersions are isolated.
* `TauCeti.finite_setOf_timeDependentFlowOf_apply_eq_apply` and
  `TauCeti.finite_chords_range_of_isNondegenerateChord`: between compact immersed manifolds whose
  chords are all nondegenerate there are finitely many chords.

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547 (the chords between two Lagrangians, their nondegeneracy and their finiteness).
* D. Auroux, *A beginner's introduction to Fukaya categories*, arXiv:1301.7056, §1.2 (the
  hypotheses for the Floer complex of two Lagrangians) and §1.4 (its generators are the Hamiltonian
  chords from `L₀` to `L₁`, which correspond to the points of `L₀ ∩ (φ_H^1)⁻¹(L₁)`).
-/

public section

noncomputable section

open Function Set Filter
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E₀ H₀ N₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  {E₁ H₁ N₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {X : ℝ → (x : M) → TangentSpace I x}

/-! ### Chords -/

/-- The **chords** of a time-dependent vector field `X` from `A₀` to `A₁`: the curves `γ` defined
for all time, with `γ' t = X t (γ t)`, `γ 0 ∈ A₀` and `γ 1 ∈ A₁`. -/
def chords (X : ℝ → (x : M) → TangentSpace I x) (A₀ A₁ : Set M) : Set (ℝ → M) :=
  {γ | (∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t)))) ∧
    γ 0 ∈ A₀ ∧ γ 1 ∈ A₁}

/-- The defining characterization of a chord. -/
@[simp]
theorem mem_chords {A₀ A₁ : Set M} {γ : ℝ → M} :
    γ ∈ chords X A₀ A₁ ↔
      (∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t)))) ∧
        γ 0 ∈ A₀ ∧ γ 1 ∈ A₁ :=
  Iff.rfl

section Complete

variable [T2Space M] [IsManifold I 1 M]
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
  (hcomplete : IsCompleteVectorField (timeDependentSuspensionField X))

/-- **Chords are their starting points.** For a jointly `C¹` time-dependent field `X` with
complete suspension, evaluation at time `0` identifies the chords of `X` from `A₀` to `A₁` with
the points of `A₀` which the time-one map `φ_{0,1}` carries into `A₁`. The inverse sends such a
point to its trajectory under the flow from time `0`. -/
def chordsEquiv (A₀ A₁ : Set M) :
    chords X A₀ A₁ ≃ {x | x ∈ A₀ ∧ timeDependentFlowOf X 0 1 x ∈ A₁} where
  toFun γ := ⟨γ.val 0, γ.property.2.1,
    (timeDependentFlowOf_eq_of_forall_hasMFDerivAt
      (fun _ ↦ hX.contMDiffAt) γ.property.1 0 1).symm ▸ γ.property.2.2⟩
  invFun x := ⟨fun t ↦ timeDependentFlowOf X 0 t x, fun t ↦ hasMFDerivAt_timeDependentFlowOf hX
      (mem_timeDependentFlowDomain.2 (hcomplete.mem_flowDomain _ _)),
    by simpa only [timeDependentFlowOf_self] using x.property.1, x.property.2⟩
  left_inv γ := Subtype.ext <| funext <| timeDependentFlowOf_eq_of_forall_hasMFDerivAt
    (fun _ ↦ hX.contMDiffAt)
    γ.property.1 0
  right_inv x := Subtype.ext (timeDependentFlowOf_self X 0 x)

/-- The correspondence between chords and their starting points evaluates at time `0`. -/
@[simp]
theorem chordsEquiv_apply (A₀ A₁ : Set M) (γ : chords X A₀ A₁) :
    (chordsEquiv hX hcomplete A₀ A₁ γ : M) = γ.val 0 :=
  (rfl)

/-- The chord starting at a point is its trajectory under the flow from time `0`. -/
@[simp]
theorem chordsEquiv_symm_apply (A₀ A₁ : Set M)
    (x : {x | x ∈ A₀ ∧ timeDependentFlowOf X 0 1 x ∈ A₁}) (t : ℝ) :
    ((chordsEquiv hX hcomplete A₀ A₁).symm x : ℝ → M) t = timeDependentFlowOf X 0 t x :=
  (rfl)

end Complete

/-! ### Nondegenerate chords -/

/-- The pair `(y₀, y₁)` gives a **nondegenerate chord** of the time-dependent field `X` from
`i₀ : N₀ → M` to `i₁ : N₁ → M`: the time-dependent flow `φ_{0,1}` of `X` from time `0` to time `1`
is defined at `i₀ y₀` and carries it to `i₁ y₁`, and the differential of `φ_{0,1}` at `i₀ y₀`
carries the range of the differential of `i₀` at `y₀` to a complement of the range of the
differential of `i₁` at `y₁`. The solution through `i₀ y₀` at time `0` need only exist up to time
`1`; for a jointly `C¹` field `X` with complete suspension on a Hausdorff manifold it is an element
of `TauCeti.chords X (range i₀) (range i₁)`. -/
def IsNondegenerateChord (I₀ : ModelWithCorners ℝ E₀ H₀) (I₁ : ModelWithCorners ℝ E₁ H₁)
    (X : ℝ → (x : M) → TangentSpace I x) (i₀ : N₀ → M) (i₁ : N₁ → M)
    (y₀ : N₀) (y₁ : N₁) : Prop :=
  ((0, 1), i₀ y₀) ∈ timeDependentFlowDomain X ∧ timeDependentFlowOf X 0 1 (i₀ y₀) = i₁ y₁ ∧
    IsCompl ((LinearMap.range (mfderiv I₀ I i₀ y₀).toLinearMap).map
        (mfderiv I I (timeDependentFlowOf X 0 1) (i₀ y₀)).toLinearMap)
      (LinearMap.range (mfderiv I₁ I i₁ y₁).toLinearMap)

variable {i₀ : N₀ → M} {i₁ : N₁ → M} {y₀ : N₀} {y₁ : N₁}

/-- The defining characterization of a nondegenerate chord. -/
theorem isNondegenerateChord_iff :
    IsNondegenerateChord I₀ I₁ X i₀ i₁ y₀ y₁ ↔
      ((0, 1), i₀ y₀) ∈ timeDependentFlowDomain X ∧ timeDependentFlowOf X 0 1 (i₀ y₀) = i₁ y₁ ∧
        IsCompl ((LinearMap.range (mfderiv I₀ I i₀ y₀).toLinearMap).map
            (mfderiv I I (timeDependentFlowOf X 0 1) (i₀ y₀)).toLinearMap)
          (LinearMap.range (mfderiv I₁ I i₁ y₁).toLinearMap) :=
  Iff.rfl

namespace IsNondegenerateChord

variable (h : IsNondegenerateChord I₀ I₁ X i₀ i₁ y₀ y₁)
include h

/-- The flow from time `0` to time `1` is defined at the start of a nondegenerate chord. -/
theorem mem_timeDependentFlowDomain : ((0, 1), i₀ y₀) ∈ timeDependentFlowDomain X :=
  h.1

/-- A nondegenerate chord ends where it should: the time-one map carries `i₀ y₀` to `i₁ y₁`. -/
theorem timeDependentFlowOf_eq : timeDependentFlowOf X 0 1 (i₀ y₀) = i₁ y₁ :=
  h.2.1

/-- At a nondegenerate chord, the differential of the time-one map carries the range of the
differential of `i₀` to a complement of the range of the differential of `i₁`. -/
theorem isCompl :
    IsCompl ((LinearMap.range (mfderiv I₀ I i₀ y₀).toLinearMap).map
        (mfderiv I I (timeDependentFlowOf X 0 1) (i₀ y₀)).toLinearMap)
      (LinearMap.range (mfderiv I₁ I i₁ y₁).toLinearMap) :=
  h.2.2

end IsNondegenerateChord

section Flow

variable [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
include hX

/-- **Nondegenerate chords are coincidences with complementary tangent ranges.** If the flow of
`X` from time `0` to time `1` is defined at `i₀ y₀` and carries it to `i₁ y₁`, and `i₀` is
differentiable at `y₀`, then `(y₀, y₁)` gives a nondegenerate chord from `i₀` to `i₁` exactly when
the ranges of the differentials of `φ_{0,1} ∘ i₀` at `y₀` and of `i₁` at `y₁` are complementary.
For immersions of complementary dimensions, such as Lagrangian immersions, this says that
`φ_{0,1} ∘ i₀` and `i₁` meet transversally at `(y₀, y₁)`. -/
theorem isNondegenerateChord_iff_isCompl_range_mfderiv_comp
    (hdom : ((0, 1), i₀ y₀) ∈ timeDependentFlowDomain X)
    (hy : timeDependentFlowOf X 0 1 (i₀ y₀) = i₁ y₁) (hi₀ : MDifferentiableAt I₀ I i₀ y₀) :
    IsNondegenerateChord I₀ I₁ X i₀ i₁ y₀ y₁ ↔
      IsCompl (LinearMap.range (mfderiv I₀ I (timeDependentFlowOf X 0 1 ∘ i₀) y₀).toLinearMap)
        (LinearMap.range (mfderiv I₁ I i₁ y₁).toLinearMap) := by
  rw [range_mfderiv_comp (mdifferentiableAt_timeDependentFlowOf hX hdom) hi₀]
  exact ⟨IsNondegenerateChord.isCompl, fun h ↦ ⟨hdom, hy, h⟩⟩

/-- **Nondegeneracy along the linearized flow.** Let `γ` be a solution of `γ' = X(γ)` defined for
all time, starting at `γ 0 = i₀ y₀` and with `γ 1 = i₁ y₁`, a chord from the image of `i₀` to that
of `i₁`. Then `(y₀, y₁)` gives a nondegenerate chord exactly when the linearized flow along `γ` at
time `1`, `TauCeti.linearizedFlowAlong`, carries the range of the differential of `i₀` at `y₀` to
a complement of the range of the differential of `i₁` at `y₁`. -/
theorem isNondegenerateChord_iff_linearizedFlowAlong {γ : ℝ → M}
    (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u))))
    (h₀ : γ 0 = i₀ y₀) (h₁ : γ 1 = i₁ y₁) :
    IsNondegenerateChord I₀ I₁ X i₀ i₁ y₀ y₁ ↔
      IsCompl ((LinearMap.range (mfderiv I₀ I i₀ y₀).toLinearMap).map
          ((linearizedFlowAlong hX hγ 1 : TangentSpace I (γ 0) →L[ℝ] TangentSpace I (γ 1)) :
            TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 1)))
        (LinearMap.range (mfderiv I₁ I i₁ y₁).toLinearMap) := by
  have hdom : ((0, 1), i₀ y₀) ∈ timeDependentFlowDomain X :=
    h₀ ▸ mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 1
  have hy : timeDependentFlowOf X 0 1 (i₀ y₀) = i₁ y₁ :=
    h₀ ▸ (timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX.contMDiffAt) hγ 0 1).trans h₁
  -- The linearized flow along `γ` at time `1` is the differential of the time-one map at
  -- `γ 0 = i₀ y₀`. The tangent spaces at `γ 0`, `i₀ y₀`, `γ 1` and `φ_{0,1}(i₀ y₀)` are all `E`
  -- by definition, so this statement, the `rw [h₀]` below and `hlin` typecheck although their
  -- maps are stated between tangent spaces at different base points.
  have hΦ : ∀ v : TangentSpace I (γ 0), linearizedFlowAlong hX hγ 1 v =
      mfderiv I I (timeDependentFlowOf X 0 1) (i₀ y₀) v := by
    intro v
    rw [linearizedFlowAlong_apply, h₀]
  have hlin : ((linearizedFlowAlong hX hγ 1 : TangentSpace I (γ 0) →L[ℝ] TangentSpace I (γ 1)) :
      TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 1)) =
        (mfderiv I I (timeDependentFlowOf X 0 1) (i₀ y₀)).toLinearMap :=
    LinearMap.ext hΦ
  rw [hlin]
  exact ⟨IsNondegenerateChord.isCompl, fun h ↦ ⟨hdom, hy, h⟩⟩

namespace IsNondegenerateChord

variable (h : IsNondegenerateChord I₀ I₁ X i₀ i₁ y₀ y₁)
include h

/-- At a nondegenerate chord, if `i₀` has an injective differential at `y₀`, so has the moved map
`φ_{0,1} ∘ i₀`, since the differential of the time-one map is invertible. -/
theorem injective_mfderiv_comp (hi₀ : Injective (mfderiv I₀ I i₀ y₀)) :
    Injective (mfderiv I₀ I (timeDependentFlowOf X 0 1 ∘ i₀) y₀) :=
  TauCeti.injective_mfderiv_comp (injective_mfderiv_timeDependentFlowOf hX
    h.mem_timeDependentFlowDomain) hi₀

/-- At a nondegenerate chord, the ranges of the differentials of `φ_{0,1} ∘ i₀` at `y₀` and of `i₁`
at `y₁` meet only in `0`. -/
theorem disjoint_range_mfderiv_comp (hi₀ : MDifferentiableAt I₀ I i₀ y₀) :
    Disjoint (LinearMap.range (mfderiv I₀ I (timeDependentFlowOf X 0 1 ∘ i₀) y₀).toLinearMap)
      (LinearMap.range (mfderiv I₁ I i₁ y₁).toLinearMap) :=
  ((isNondegenerateChord_iff_isCompl_range_mfderiv_comp hX h.mem_timeDependentFlowDomain
    h.timeDependentFlowOf_eq hi₀).1 h).disjoint

variable [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E₁]

/-- **Nondegenerate chords are isolated.** Let `i₀ : N₀ → M` and `i₁ : N₁ → M` be maps from
manifolds modelled on finite-dimensional spaces, with injective differentials at `y₀` and `y₁`. If
`(y₀, y₁)` gives a nondegenerate chord of `X` from `i₀` to `i₁`, then no pair `(y₀', y₁')` other
than `(y₀, y₁)` and close to it has `φ_{0,1}(i₀ y₀') = i₁ y₁'`. -/
theorem eventually_timeDependentFlowOf_apply_ne_apply (hi₀ : Injective (mfderiv I₀ I i₀ y₀))
    (hi₁ : Injective (mfderiv I₁ I i₁ y₁)) :
    ∀ᶠ p in 𝓝[≠] (y₀, y₁), timeDependentFlowOf X 0 1 (i₀ p.1) ≠ i₁ p.2 :=
  eventually_apply_ne_apply_of_disjoint_range_mfderiv (f := timeDependentFlowOf X 0 1 ∘ i₀)
    h.timeDependentFlowOf_eq (h.injective_mfderiv_comp hX hi₀) hi₁
    (h.disjoint_range_mfderiv_comp hX (mdifferentiableAt_of_mfderiv_injective hi₀))

end IsNondegenerateChord

variable [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E₁]

/-- **Finiteness of nondegenerate chords.** Let `X` be a jointly `C¹` time-dependent field with
complete suspension, and let `i₀ : N₀ → M` and `i₁ : N₁ → M` be maps from compact manifolds,
modelled on finite-dimensional spaces, with injective differentials everywhere, such as two compact
Lagrangian immersions. If every pair `(y₀, y₁)` with `φ_{0,1}(i₀ y₀) = i₁ y₁` gives a nondegenerate
chord, there are only finitely many such pairs. -/
theorem finite_setOf_timeDependentFlowOf_apply_eq_apply [CompactSpace N₀] [CompactSpace N₁]
    (hcomplete : IsCompleteVectorField (timeDependentSuspensionField X))
    (hi₀ : ∀ y, Injective (mfderiv I₀ I i₀ y)) (hi₁ : ∀ y, Injective (mfderiv I₁ I i₁ y))
    (h : ∀ y₀ y₁, timeDependentFlowOf X 0 1 (i₀ y₀) = i₁ y₁ →
      IsNondegenerateChord I₀ I₁ X i₀ i₁ y₀ y₁) :
    {p : N₀ × N₁ | timeDependentFlowOf X 0 1 (i₀ p.1) = i₁ p.2}.Finite :=
  finite_setOf_apply_eq_apply_of_disjoint_range_mfderiv (f := timeDependentFlowOf X 0 1 ∘ i₀)
    ((continuous_timeDependentFlowOf hcomplete le_rfl hX 0 1).comp
      (MDifferentiable.continuous fun y ↦ mdifferentiableAt_of_mfderiv_injective (hi₀ y)))
    (MDifferentiable.continuous fun y ↦ mdifferentiableAt_of_mfderiv_injective (hi₁ y))
    (fun y₀ y₁ hy ↦ (h y₀ y₁ hy).injective_mfderiv_comp hX (hi₀ y₀))
    (fun _ y₁ _ ↦ hi₁ y₁)
    (fun y₀ y₁ hy ↦ (h y₀ y₁ hy).disjoint_range_mfderiv_comp hX
      (mdifferentiableAt_of_mfderiv_injective (hi₀ y₀)))

/-- **Finiteness of chords.** Let `X` be a jointly `C¹` time-dependent field with complete
suspension, and let `i₀ : N₀ → M` and `i₁ : N₁ → M` be maps from compact manifolds, modelled on
finite-dimensional spaces, with injective differentials everywhere, such as two compact Lagrangian
immersions. If all chords from `i₀` to `i₁` are nondegenerate, then `X` has only finitely
many chords from the image of `i₀` to the image of `i₁`. -/
theorem finite_chords_range_of_isNondegenerateChord [CompactSpace N₀] [CompactSpace N₁]
    (hcomplete : IsCompleteVectorField (timeDependentSuspensionField X))
    (hi₀ : ∀ y, Injective (mfderiv I₀ I i₀ y)) (hi₁ : ∀ y, Injective (mfderiv I₁ I i₁ y))
    (h : ∀ y₀ y₁, timeDependentFlowOf X 0 1 (i₀ y₀) = i₁ y₁ →
      IsNondegenerateChord I₀ I₁ X i₀ i₁ y₀ y₁) :
    (chords X (range i₀) (range i₁)).Finite := by
  -- The starting points of the chords are the images under `i₀` of the first components of the
  -- finitely many pairs, and a chord is determined by its starting point.
  have hS : {x | x ∈ range i₀ ∧ timeDependentFlowOf X 0 1 x ∈ range i₁}.Finite :=
    ((finite_setOf_timeDependentFlowOf_apply_eq_apply hX hcomplete hi₀ hi₁ h).image
      fun p ↦ i₀ p.1).subset <| by
        rintro _ ⟨⟨y₀, rfl⟩, y₁, hy₁⟩
        exact ⟨(y₀, y₁), hy₁.symm, rfl⟩
  have := hS.to_subtype
  exact finite_coe_iff.1 (Finite.of_equiv _ (chordsEquiv hX hcomplete _ _).symm)

end Flow

end TauCeti
