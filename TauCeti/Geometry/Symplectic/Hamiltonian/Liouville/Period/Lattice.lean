/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Fibration
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.Geometry.Manifold.ContMDiff.Pi
import TauCeti.Geometry.Symplectic.Hamiltonian.LiouvilleArnold.Torus
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The period lattice of a regular Lagrangian torus fibration

Let `σ` be a symplectic form on a Hausdorff manifold `M` with finite-dimensional boundaryless
model `I` and let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
onto a manifold `B` of dimension `n`. Since `π` is proper and surjective, Hausdorffness of `M`
implies Hausdorffness of `B` (`IsLagrangianTorusFibration.t2Space_base`). At any base point
the finite dimension of the total space implies finite dimension of the base model
(`IsLagrangianTorusFibration.finiteDimensional_base`).
This file constructs the action of the cotangent
space `T*_b B` on the fibre `π⁻¹(b)` and its stabilizer, the **period lattice** `Λ_b ⊆ T*_b B`.

Covectors at `b` are the elements of `F →L[ℝ] ℝ`, the dual of the model space `F = T_b B`. A
covector `α ∈ T*_b B` acts on the fibre over `b` by the time-one map of the Hamiltonian flow of
`g ∘ π`, for any `g` with `mvfderiv J g b = α`
(`IsLagrangianTorusFibration.fiberAction`,
`IsLagrangianTorusFibration.coe_fiberAction_eq_flowOf`). This does not depend on the choice of
`g`: the Hamiltonian vector field of `g ∘ π` is vertical, and along the fibre over `b` it is
determined by `d(g ∘ π) = dg_b ∘ dπ`
(`IsLagrangianFibration.flowOf_hamiltonianVectorField_comp_eq`). If `g` is not differentiable at
`b`, the differential is zero by convention and the flow fixes the fibre pointwise
(`IsLagrangianFibration.flowOf_hamiltonianVectorField_comp_eq_self_of_mvfderiv_eq_zero`).
The flows of pulled-back functions commute, since the fibres are Lagrangian, so this is an action of
the vector group `T*_b B` (`IsLagrangianTorusFibration.fiberAction_add`), and it is transitive
(`IsLagrangianTorusFibration.exists_fiberAction_eq`). It is packaged as an additive action
(`IsLagrangianTorusFibration.fiberAddAction`), so that Mathlib's orbit and stabilizer API applies.
More generally `t • dg_b` acts by the time-`t` map of the same flow
(`IsLagrangianTorusFibration.coe_fiberAction_smul_eq_flowOf`). The orbit maps `α ↦ α • x` are
smooth immersions of `T*_b B` into `M`, whose derivative sends `dg_b` to the Hamiltonian vector of
`g ∘ π` (`IsLagrangianTorusFibration.mfderiv_fiberAction_apply`,
`IsLagrangianTorusFibration.injective_mfderiv_fiberAction_apply`).

The period lattice `Λ_b` (`IsLagrangianTorusFibration.periodLattice`) is the subgroup of the
covectors acting trivially on the fibre. Viewed in the cotangent spaces, these subgroups form
`IsLagrangianTorusFibration.periodLatticeFamily`. Since the action is transitive and commutative,
a covector lies in `Λ_b` as soon as it fixes one point of the fibre
(`IsLagrangianTorusFibration.mem_periodLattice_iff_fiberAction_eq`,
`IsLagrangianTorusFibration.periodLattice_eq_stabilizer`), and two covectors act alike
on a point exactly when they differ by an element of `Λ_b`
(`IsLagrangianTorusFibration.fiberAction_eq_fiberAction_iff`). The period lattice is a discrete
subgroup (`IsLagrangianTorusFibration.discreteTopology_periodLattice`) spanning `T*_b B`
(`IsLagrangianTorusFibration.isZLattice_periodLattice`), hence a full lattice of rank `n`
(`IsLagrangianTorusFibration.finrank_periodLattice`), and the orbit map through any point of the
fibre descends to a homeomorphism `T*_b B / Λ_b ≃ₜ π⁻¹(b)`
(`IsLagrangianTorusFibration.quotientPeriodLatticeHomeomorph`).

The Hamiltonian flow action uses a boundaryless model `I`, which makes every point of `M`
interior. The base `B` is also boundaryless because `π` is a surjective submersion. Its model
`J` need not be boundaryless.

The proofs transport the corresponding facts for the Hamiltonian flow action of coordinates
`κ ∘ π` near the fibre (`IsLagrangianTorusFibration.exists_coordinates`), in which the vector `v`
acts by the time-one flow of `v ⬝ᵥ (κ ∘ π)`
(`TauCeti.SmoothTwoForm.IsSymplectic.flowOf_hamiltonianVectorField_dotProduct`), that is, as the
covector `d(v ⬝ᵥ κ)_b`.

These fibrewise lattices are the fibres of the period lattice `Λ ⊆ T*B` of the fibration, whose
quotient `T*B / Λ` is the torus bundle associated with the fibration. The period lattice is locally
spanned by closed one-forms
(`IsLagrangianTorusFibration.isClosedLatticeFamily_periodLatticeFamily`), and its torus bundle is
`IsLagrangianTorusFibration.periodTorusBundle`, in
`TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Quotient`.

## Main definitions

* `IsLagrangianTorusFibration.hamiltonianFlowActionComp`: the Hamiltonian flow action of `ℝ^ι`
  generated by the components of `κ ∘ π`, for a smooth map `κ : B → ℝ^ι`.
* `IsLagrangianTorusFibration.fiberAction`: the action of `T*_b B` on the fibre over `b`.
* `IsLagrangianTorusFibration.fiberAddAction`: the same action, as an `AddAction`.
* `IsLagrangianTorusFibration.periodLattice`: the period lattice `Λ_b ⊆ T*_b B`.
* `IsLagrangianTorusFibration.quotientPeriodLatticeHomeomorph`: the homeomorphism
  `T*_b B / Λ_b ≃ₜ π⁻¹(b)` given by the orbit map through a point of the fibre.

## Main results

* `IsLagrangianTorusFibration.coe_fiberAction_eq_flowOf`: a covector `dg_b` acts by the time-one
  map of the Hamiltonian flow of `g ∘ π`.
* `IsLagrangianTorusFibration.fiberAction_add`, `IsLagrangianTorusFibration.exists_fiberAction_eq`:
  the action is an action of the additive group `T*_b B`, and it is transitive.
* `IsLagrangianTorusFibration.contMDiff_fiberAction_apply`,
  `IsLagrangianTorusFibration.injective_mfderiv_fiberAction_apply`: the orbit maps are smooth
  immersions.
* `IsLagrangianTorusFibration.degreeOneEquiv_mem_periodLattice`: each member of a generating
  family of one-forms takes its values in the period lattice.
* `IsLagrangianTorusFibration.mem_periodLattice_iff_fiberAction_eq`,
  `IsLagrangianTorusFibration.mem_periodLattice_iff_flowOf_eq`: the period lattice is the
  stabilizer of any point of the fibre.
* `IsLagrangianTorusFibration.mem_periodLattice_iff_mem_hamiltonianFlowStabilizer`: for any smooth
  coordinates `κ` on `B`, the period lattice is the stabilizer of the Hamiltonian flow action of
  `κ ∘ π`, read through the covectors `d(v ⬝ᵥ κ)_b`.
* `IsLagrangianTorusFibration.discreteTopology_periodLattice`,
  `IsLagrangianTorusFibration.isZLattice_periodLattice`,
  `IsLagrangianTorusFibration.finrank_periodLattice`: the period lattice is a full lattice in
  `T*_b B`, of rank `dim B`. The first two are instances.
* `IsLagrangianTorusFibration.linearIndependent_of_periodLattice_le_closure`: at most `dim B`
  covectors whose integer span contains `Λ_b` are linearly independent.
  In particular, action coordinates have nonvanishing differentials
  (`IsLagrangianTorusFibration.mvfderiv_ne_zero_of_periodLattice_le_closure`).

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 1 (the action of `T*B` on the fibres and the period lattice).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 18.
-/

public section

noncomputable section

open Function Set Module
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}

/-! ### The Hamiltonian flow action of functions on the base -/

section FlowAction

variable [FiniteDimensional ℝ E] [T2Space M]
  {ι : Type*} [Fintype ι] {κ : B → ι → ℝ}

variable [I.Boundaryless] (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)

/-- **The Hamiltonian flow action of functions on the base.** For a smooth map `κ : B → ℝ^ι`, the
vector `v ∈ ℝ^ι` acts on `M` by the time-one map of the Hamiltonian flow of `v ⬝ᵥ (κ ∘ π)`
(`hamiltonianFlowActionComp_apply`). The components of `κ ∘ π` Poisson-commute and have complete
Hamiltonian vector fields, so this is `TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowAction`
for them. -/
def hamiltonianFlowActionComp (hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ κ) (v : ι → ℝ) : M → M :=
  ((⟨hσc, hσ⟩ : σ.IsSymplectic).hamiltonianFlowAction (hκ.comp h.contMDiff)
    (h.poissonBracket_comp_apply_eq_zero κ)
    (h.isCompleteVectorField_hamiltonianVectorField_comp_apply (hκ.of_le (by simp))) v).toMul

/-- The vector `v` acts by the time-one map of the Hamiltonian flow of `v ⬝ᵥ (κ ∘ π)`. -/
theorem hamiltonianFlowActionComp_apply (hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ κ) (v : ι → ℝ) (x : M) :
    h.hamiltonianFlowActionComp hσc hκ v x =
      flowOf (σ.hamiltonianVectorField fun y ↦ v ⬝ᵥ (κ ∘ π) y) 1 x := by
  rw [(⟨hσc, hσ⟩ : σ.IsSymplectic).flowOf_hamiltonianVectorField_dotProduct, one_smul,
    hamiltonianFlowActionComp]

/-- The zero vector acts as the identity. -/
@[simp]
theorem hamiltonianFlowActionComp_zero (hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ κ) (x : M) :
    h.hamiltonianFlowActionComp hσc hκ 0 x = x :=
  (⟨hσc, hσ⟩ : σ.IsSymplectic).hamiltonianFlowAction_zero_apply _ _ _ x

/-- The action of `v + w` is the action of `v` after that of `w`. -/
theorem hamiltonianFlowActionComp_add (hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ κ) (v w : ι → ℝ) (x : M) :
    h.hamiltonianFlowActionComp hσc hκ (v + w) x =
      h.hamiltonianFlowActionComp hσc hκ v (h.hamiltonianFlowActionComp hσc hκ w x) :=
  (⟨hσc, hσ⟩ : σ.IsSymplectic).hamiltonianFlowAction_add_apply _ _ _ v w x

/-- Two vectors act alike on `x` exactly when their difference fixes `x`. -/
theorem hamiltonianFlowActionComp_apply_eq_iff (hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ κ)
    {v w : ι → ℝ} {x : M} :
    h.hamiltonianFlowActionComp hσc hκ v x = h.hamiltonianFlowActionComp hσc hκ w x ↔
      h.hamiltonianFlowActionComp hσc hκ (-v + w) x = x :=
  ((⟨hσc, hσ⟩ : σ.IsSymplectic).hamiltonianFlowAction_apply_eq_iff _ _ _).trans
    (IsSymplectic.mem_hamiltonianFlowStabilizer _ _ _ _)

/-- The Hamiltonian flow action of `κ ∘ π` is smooth jointly in the vector and the point. -/
theorem contMDiff_hamiltonianFlowActionComp_uncurry (hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ κ) :
    ContMDiff (𝓘(ℝ, ι → ℝ).prod I) I ∞
      fun p : (ι → ℝ) × M ↦ h.hamiltonianFlowActionComp hσc hκ p.1 p.2 :=
  (⟨hσc, hσ⟩ : σ.IsSymplectic).contMDiff_hamiltonianFlowAction_uncurry _ _ _

/-- **Moving a map by the Hamiltonian flow action of `κ ∘ π`.** For maps `f : N → ℝ^ι` and
`g : N → M`, differentiable at `n`, the map `n ↦ f n • g n` pulls `σ` back to
`g^* σ + ∑ᵢ dfᵢ ∧ d(κᵢ ∘ π ∘ g)` at `n`. This is
`TauCeti.SmoothTwoForm.IsSymplectic.eval₂_mfderiv_hamiltonianFlowAction_comp` for the components
of `κ ∘ π`. -/
theorem eval₂_mfderiv_hamiltonianFlowActionComp_comp {E'' H'' N : Type*}
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {I' : ModelWithCorners ℝ E'' H''} [TopologicalSpace N] [ChartedSpace H'' N]
    (hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ κ) {f : N → ι → ℝ} {g : N → M} {n : N}
    (hf : MDifferentiableAt I' 𝓘(ℝ, ι → ℝ) f n) (hg : MDifferentiableAt I' I g n)
    (ξ ξ' : TangentSpace I' n) :
    SmoothBundleForm.eval₂ σ (h.hamiltonianFlowActionComp hσc hκ (f n) (g n))
        (mfderiv I' I (fun n ↦ h.hamiltonianFlowActionComp hσc hκ (f n) (g n)) n ξ)
        (mfderiv I' I (fun n ↦ h.hamiltonianFlowActionComp hσc hκ (f n) (g n)) n ξ') =
      SmoothBundleForm.eval₂ σ (g n) (mfderiv I' I g n ξ) (mfderiv I' I g n ξ') +
        (mfderiv I' 𝓘(ℝ, ι → ℝ) f n ξ ⬝ᵥ mfderiv I' 𝓘(ℝ, ι → ℝ) ((κ ∘ π) ∘ g) n ξ' -
          mfderiv I' 𝓘(ℝ, ι → ℝ) f n ξ' ⬝ᵥ mfderiv I' 𝓘(ℝ, ι → ℝ) ((κ ∘ π) ∘ g) n ξ) :=
  (⟨hσc, hσ⟩ : σ.IsSymplectic).eval₂_mfderiv_hamiltonianFlowAction_comp _ _ _ hf hg ξ ξ'

end FlowAction

/-! ### Coordinates around a fibre and their Hamiltonian flow action -/

/-- The number of coordinates is half the dimension of `M`. -/
private theorem two_mul_card_eq [FiniteDimensional ℝ E] (h : hσ.IsLagrangianTorusFibration J π)
    (x : M) : 2 * Fintype.card (Fin (finrank ℝ F)) = finrank ℝ E :=
  have : Nonempty M := ⟨x⟩
  h.two_mul_card_fin_finrank

section Coordinates

variable [FiniteDimensional ℝ E] [IsManifold J ∞ B] [T2Space M]
  (h : hσ.IsLagrangianTorusFibration J π) (b : B)

/-- The coordinates around the fibre over `b` chosen by `exists_coordinates`. -/
private def coord : B → Fin (finrank ℝ F) → ℝ :=
  have := h.t2Space_base
  have := h.finiteDimensional_base b
  (h.exists_coordinates b).choose

/-- The differential at `b` of the coordinates `coord`. -/
private def coordEquiv : F ≃L[ℝ] (Fin (finrank ℝ F) → ℝ) :=
  have := h.t2Space_base
  have := h.finiteDimensional_base b
  (h.exists_coordinates b).choose_spec.choose

private theorem coord_spec :
    ContMDiff J 𝓘(ℝ, Fin (finrank ℝ F) → ℝ) ∞ (h.coord b) ∧
      mfderiv J 𝓘(ℝ, Fin (finrank ℝ F) → ℝ) (h.coord b) b =
        (h.coordEquiv b : F →L[ℝ] Fin (finrank ℝ F) → ℝ) ∧
      (∀ y ∈ π ⁻¹' {b}, IsRegularPoint I 𝓘(ℝ, Fin (finrank ℝ F) → ℝ) (h.coord b ∘ π) y) ∧
      ∀ x ∈ π ⁻¹' {b},
        connectedComponentIn ((h.coord b ∘ π) ⁻¹' {h.coord b (π x)}) x = π ⁻¹' {b} :=
  have := h.t2Space_base
  have := h.finiteDimensional_base b
  (h.exists_coordinates b).choose_spec.choose_spec

/-- The fibre over `b` is the connected component of each of its points in its level of the
coordinates `coord ∘ π`. -/
private theorem connectedComponentIn_coord_comp (x : π ⁻¹' {b}) :
    connectedComponentIn ((h.coord b ∘ π) ⁻¹' {(h.coord b ∘ π) x}) x = π ⁻¹' {b} :=
  (h.coord_spec b).2.2.2 x x.property

/-- The coordinates `coord ∘ π` are regular along the fibre over `b`. -/
private theorem isRegularPoint_coord_comp {y : M} (hy : y ∈ π ⁻¹' {b}) :
    IsRegularPoint I 𝓘(ℝ, Fin (finrank ℝ F) → ℝ) (h.coord b ∘ π) y :=
  (h.coord_spec b).2.2.1 y hy

/-- The coordinates `coord ∘ π` are regular on the connected component of a point of the fibre
in its level. -/
private theorem isRegularPoint_coord_comp_of_mem_connectedComponentIn (x : π ⁻¹' {b}) :
    ∀ y ∈ connectedComponentIn ((h.coord b ∘ π) ⁻¹' {(h.coord b ∘ π) x}) x,
      IsRegularPoint I 𝓘(ℝ, Fin (finrank ℝ F) → ℝ) (h.coord b ∘ π) y := fun _ hy ↦
  h.isRegularPoint_coord_comp b ((h.connectedComponentIn_coord_comp b x).subset hy)

private theorem contMDiff_coord_comp :
    ContMDiff I 𝓘(ℝ, Fin (finrank ℝ F) → ℝ) ∞ (h.coord b ∘ π) :=
  (h.coord_spec b).1.comp h.contMDiff

/-- The coordinates of a covector at `b` in the basis dual to the coordinates `coord`. -/
private def dualCoord : (F →L[ℝ] ℝ) ≃L[ℝ] (Fin (finrank ℝ F) → ℝ) :=
  have := h.finiteDimensional_base b
  (((h.coordEquiv b).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)).toLinearEquiv.trans
    (LinearMap.toContinuousLinearMap.symm.trans
      (dotProductEquiv ℝ (Fin (finrank ℝ F))).symm)).toContinuousLinearEquiv

private theorem dualCoord_apply (α : F →L[ℝ] ℝ) (i : Fin (finrank ℝ F)) :
    h.dualCoord b α i = α ((h.coordEquiv b).symm (Pi.single i 1)) := by
  simp [dualCoord, dotProductEquiv]

/-- A covector `α` at `b` is the differential at `b` of the function `v ⬝ᵥ coord`, where `v` are the
dual coordinates of `α`. -/
private theorem mvfderiv_dualCoord_dotProduct_coord (α : F →L[ℝ] ℝ) :
    mvfderiv J (fun c ↦ h.dualCoord b α ⬝ᵥ h.coord b c) b = α := by
  let φ : (Fin (finrank ℝ F) → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (dotProductEquiv ℝ (Fin (finrank ℝ F)) (h.dualCoord b α))
  have h2 : φ.comp (h.coordEquiv b : F →L[ℝ] Fin (finrank ℝ F) → ℝ) = α :=
    (h.dualCoord b).injective (funext fun i ↦ by simp [φ, dualCoord_apply])
  -- The chain rule for the linear map `φ`, with `d(coord)_b = coordEquiv`.
  refine ContinuousLinearMap.ext fun w ↦
    (φ.mvfderiv_comp_apply (((h.coord_spec b).1 b).mdifferentiableAt (by simp)) w).trans ?_
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    (h.coord_spec b).2.1]
  exact (φ.comp_apply _ w).symm.trans (DFunLike.congr_fun h2 w)

variable [BoundarylessManifold I M]

private theorem isCompleteVectorField_coord_comp (i : Fin (finrank ℝ F)) :
    IsCompleteVectorField (σ.hamiltonianVectorField ((h.coord b ∘ π) · i)) :=
  h.isCompleteVectorField_hamiltonianVectorField_comp_apply ((h.coord_spec b).1.of_le (by simp)) i

end Coordinates

section FiberAction

variable [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  [IsManifold J ∞ B]
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed) (b : B)

/-- The stabilizer of `x` for the Hamiltonian flow action of the coordinates `coord ∘ π`. -/
private abbrev coordStabilizer (x : M) : AddSubgroup (Fin (finrank ℝ F) → ℝ) :=
  (⟨hσc, hσ⟩ : σ.IsSymplectic).hamiltonianFlowStabilizer (h.contMDiff_coord_comp b)
    (h.poissonBracket_comp_apply_eq_zero (h.coord b))
    (h.isCompleteVectorField_coord_comp b)
    x

/-! ### The action of the cotangent space on a fibre -/

/-- **The action of `T*_b B` on the fibre over `b`.** A covector `α` acts on the fibre `π⁻¹(b)` by
the time-one map of the Hamiltonian flow of `g ∘ π`, for any `g` with
`mvfderiv J g b = α` (`coe_fiberAction_eq_flowOf`). -/
def fiberAction (α : F →L[ℝ] ℝ) (x : π ⁻¹' {b}) : π ⁻¹' {b} :=
  ⟨h.hamiltonianFlowActionComp hσc (h.coord_spec b).1 (h.dualCoord b α) x,
    (h.connectedComponentIn_coord_comp b x).subset <|
    (⟨hσc, hσ⟩ : σ.IsSymplectic).hamiltonianFlowAction_apply_mem_connectedComponentIn _ _ _ x _⟩

private theorem coe_fiberAction (α : F →L[ℝ] ℝ) (x : π ⁻¹' {b}) :
    (h.fiberAction hσc b α x : M) =
      h.hamiltonianFlowActionComp hσc (h.coord_spec b).1 (h.dualCoord b α) x :=
  rfl

/-- The zero covector acts as the identity on the fibre. -/
@[simp]
theorem fiberAction_zero (x : π ⁻¹' {b}) : h.fiberAction hσc b 0 x = x :=
  Subtype.ext <| by
    rw [coe_fiberAction, map_zero, hamiltonianFlowActionComp_zero]

/-- **A line of covectors through `dg_b` acts by the Hamiltonian flow of `g ∘ π`.** For every
function `g` with `mvfderiv J g b = α`, the action of `t • α` moves each point `x` of the fibre
over `b` to its time-`t` image under the Hamiltonian flow of `g ∘ π`. If `g` is not differentiable
at `b`, then `α = 0` and the flow fixes `x`. -/
theorem coe_fiberAction_smul_eq_flowOf {α : F →L[ℝ] ℝ} {g : B → ℝ}
    (hgα : mvfderiv J g b = α) (t : ℝ) (x : π ⁻¹' {b}) :
    (h.fiberAction hσc b (t • α) x : M) = flowOf (σ.hamiltonianVectorField (g ∘ π)) t x := by
  have hx : π x = b := x.property
  by_cases hg : MDifferentiableAt J 𝓘(ℝ) g b
  case neg =>
    have hα : α = 0 := hgα.symm.trans (mvfderiv_zero_of_not_mdifferentiableAt hg)
    rw [hα, smul_zero, fiberAction_zero,
      h.flowOf_hamiltonianVectorField_comp_eq_self_of_mvfderiv_eq_zero
        (by rw [hx]; exact hgα.trans hα) t]
  have hφ := contMDiffAt_const (c := h.dualCoord b α) |>.dotProduct ((h.coord_spec b).1 (π x))
  rw [coe_fiberAction, map_smul, hamiltonianFlowActionComp,
    ← IsSymplectic.flowOf_hamiltonianVectorField_dotProduct]
  exact h.flowOf_hamiltonianVectorField_comp_eq (hφ.mdifferentiableAt (by simp))
    (by rw [hx]; exact hg)
    (by rw [hx, h.mvfderiv_dualCoord_dotProduct_coord b α, hgα]) t

/-- **A covector `dg_b` acts by the time-one map of the Hamiltonian flow of `g ∘ π`.** For every
function `g` with `mvfderiv J g b = α`, the action of `α` moves each point `x` of the fibre over
`b` to its time-one image under the Hamiltonian flow of `g ∘ π`. -/
theorem coe_fiberAction_eq_flowOf {α : F →L[ℝ] ℝ} {g : B → ℝ}
    (hgα : mvfderiv J g b = α) (x : π ⁻¹' {b}) :
    (h.fiberAction hσc b α x : M) = flowOf (σ.hamiltonianVectorField (g ∘ π)) 1 x := by
  simpa using h.coe_fiberAction_smul_eq_flowOf hσc b hgα 1 x

/-- **The action of `T*_b B` on the fibre is additive**: `α + β` acts as `α` after `β`. -/
theorem fiberAction_add (α β : F →L[ℝ] ℝ) (x : π ⁻¹' {b}) :
    h.fiberAction hσc b (α + β) x = h.fiberAction hσc b α (h.fiberAction hσc b β x) :=
  Subtype.ext <| by
    rw [coe_fiberAction, coe_fiberAction, coe_fiberAction, map_add, hamiltonianFlowActionComp_add]

/-- The actions of two covectors on the fibre commute. -/
theorem fiberAction_comm (α β : F →L[ℝ] ℝ) (x : π ⁻¹' {b}) :
    h.fiberAction hσc b α (h.fiberAction hσc b β x) =
      h.fiberAction hσc b β (h.fiberAction hσc b α x) := by
  rw [← fiberAction_add, add_comm, fiberAction_add]

/-- **The action of `T*_b B` on the fibre over `b` is transitive.** -/
theorem exists_fiberAction_eq (x y : π ⁻¹' {b}) : ∃ α, h.fiberAction hσc b α x = y := by
  obtain ⟨v, hv⟩ := (⟨hσc, hσ⟩ : σ.IsSymplectic).exists_hamiltonianFlowAction_apply_eq
    (h.contMDiff_coord_comp b)
    (h.poissonBracket_comp_apply_eq_zero (h.coord b))
    (h.isCompleteVectorField_coord_comp b)
    (h.two_mul_card_eq x)
    (h.isRegularPoint_coord_comp_of_mem_connectedComponentIn b x)
    ((h.connectedComponentIn_coord_comp b x).symm.subset y.property)
  refine ⟨(h.dualCoord b).symm v, Subtype.ext ?_⟩
  rw [coe_fiberAction, ContinuousLinearEquiv.apply_symm_apply]
  exact hv

/-- **The action of `T*_b B` on the fibre over `b` as an additive action.** The covector `α` acts
on `x` by `α +ᵥ x = fiberAction α x`. It depends on the hypotheses on `σ` and `π`, so it is not an
instance; it makes Mathlib's orbit and stabilizer API available for this action. -/
abbrev fiberAddAction : AddAction (F →L[ℝ] ℝ) (π ⁻¹' {b}) where
  vadd := h.fiberAction hσc b
  zero_vadd := h.fiberAction_zero hσc b
  add_vadd := h.fiberAction_add hσc b

/-- The covector `α` acts on `x` for `fiberAddAction` by `fiberAction α x`. -/
@[simp]
theorem fiberAddAction_vadd (α : F →L[ℝ] ℝ) (x : π ⁻¹' {b}) :
    (letI := h.fiberAddAction hσc b; α +ᵥ x) = h.fiberAction hσc b α x :=
  rfl

/-- The additive action of `T*_b B` on the fibre over `b` is transitive. -/
theorem isPretransitive_fiberAddAction :
    letI := h.fiberAddAction hσc b
    AddAction.IsPretransitive (F →L[ℝ] ℝ) (π ⁻¹' {b}) :=
  letI := h.fiberAddAction hσc b
  ⟨h.exists_fiberAction_eq hσc b⟩

/-! ### The orbit maps of the action -/

/-- The orbit map of a point of the fibre is the orbit map of the coordinate flow action, composed
with the dual coordinates. -/
private theorem fiberAction_apply_eq_comp (x : π ⁻¹' {b}) :
    (fun α ↦ (h.fiberAction hσc b α x : M)) =
      (fun v ↦ h.hamiltonianFlowActionComp hσc (h.coord_spec b).1 v x) ∘ h.dualCoord b :=
  rfl

/-- The orbit map of a point of the fibre is the orbit map of the coordinate flow action, read in
dual coordinates. -/
private theorem hasMFDerivAt_fiberAction_apply (x : π ⁻¹' {b}) (α : F →L[ℝ] ℝ) :
    HasMFDerivAt 𝓘(ℝ, F →L[ℝ] ℝ) I (fun α ↦ (h.fiberAction hσc b α x : M)) α
      ((mfderiv 𝓘(ℝ, Fin (finrank ℝ F) → ℝ) I
          (fun v ↦ h.hamiltonianFlowActionComp hσc (h.coord_spec b).1 v x)
          (h.dualCoord b α)).comp (h.dualCoord b : (F →L[ℝ] ℝ) →L[ℝ] Fin (finrank ℝ F) → ℝ)) := by
  rw [h.fiberAction_apply_eq_comp hσc b x]
  exact (((⟨hσc, hσ⟩ : σ.IsSymplectic).contMDiff_hamiltonianFlowAction_apply _ _ _
    x).mdifferentiableAt (by simp)).hasMFDerivAt.comp α
    (h.dualCoord b : (F →L[ℝ] ℝ) →L[ℝ] Fin (finrank ℝ F) → ℝ).hasMFDerivAt

/-- **The orbit maps of the action of `T*_b B` are smooth.** -/
theorem contMDiff_fiberAction_apply (x : π ⁻¹' {b}) :
    ContMDiff 𝓘(ℝ, F →L[ℝ] ℝ) I ∞ fun α ↦ (h.fiberAction hσc b α x : M) := by
  rw [h.fiberAction_apply_eq_comp hσc b x]
  exact ((⟨hσc, hσ⟩ : σ.IsSymplectic).contMDiff_hamiltonianFlowAction_apply _ _ _ x).comp
    (h.dualCoord b : (F →L[ℝ] ℝ) →L[ℝ] Fin (finrank ℝ F) → ℝ).contMDiff

/-- The orbit maps of the action of `T*_b B` are continuous. -/
theorem continuous_fiberAction_apply (x : π ⁻¹' {b}) :
    Continuous fun α ↦ h.fiberAction hσc b α x :=
  (h.contMDiff_fiberAction_apply hσc b x).continuous.subtype_mk _

/-- **The derivative of an orbit map of the action of `T*_b B`.** For any `g : B → ℝ` with
`dg_b = β`, the derivative at `α` of the orbit map `α ↦ fiberAction α x` sends `β` to the
Hamiltonian vector of `g ∘ π` at `fiberAction α x`. -/
theorem mfderiv_fiberAction_apply (x : π ⁻¹' {b}) (α : F →L[ℝ] ℝ) {β : F →L[ℝ] ℝ} {g : B → ℝ}
    (hgβ : mvfderiv J g b = β) :
    mfderiv 𝓘(ℝ, F →L[ℝ] ℝ) I (fun α ↦ (h.fiberAction hσc b α x : M)) α β =
      σ.hamiltonianVectorField (g ∘ π) (h.fiberAction hσc b α x) := by
  have hy : π (h.fiberAction hσc b α x) = b := (h.fiberAction hσc b α x).property
  by_cases hg : MDifferentiableAt J 𝓘(ℝ) g b
  · set w := h.dualCoord b β
    have hd : MDifferentiableAt J 𝓘(ℝ) (fun c ↦ w ⬝ᵥ h.coord b c) b :=
      (contMDiffAt_const.dotProduct ((h.coord_spec b).1 b)).mdifferentiableAt (by simp)
    rw [(h.hasMFDerivAt_fiberAction_apply hσc b x α).mfderiv]
    -- The velocity is the Hamiltonian vector of `w ⬝ᵥ (coord ∘ π)`, and `d(w ⬝ᵥ coord)_b = β`.
    refine ((⟨hσc, hσ⟩ : σ.IsSymplectic).mfderiv_hamiltonianFlowAction_apply _ _ _ x _ w).trans <|
      (hamiltonianVectorField_dotProduct (fun i ↦ (contMDiff_pi_module_iff.1
        (h.contMDiff_coord_comp b) i).mdifferentiableAt (by simp)) w).symm.trans ?_
    exact hamiltonianVectorField_comp_eq_of_mvfderiv_eq (g := fun c ↦ w ⬝ᵥ h.coord b c)
      (x := (h.fiberAction hσc b α x : M))
      (h.mdifferentiableAt _) (by rw [hy]; exact hd) (by rw [hy]; exact hg)
      (by rw [hy, h.mvfderiv_dualCoord_dotProduct_coord b β, hgβ])
  · -- If `g` is not differentiable at `b`, neither is `g ∘ π` at `fiberAction α x`, so both
    -- sides vanish.
    have hβ : β = 0 := by
      rw [← hgβ, mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hg]
      -- `TangentSpace J b` is a type synonym of `F`.
      rfl
    have hgπ : ¬ MDifferentiableAt I 𝓘(ℝ) (g ∘ π) (h.fiberAction hσc b α x) :=
      ((h.isSubmersion.isSubmersionAt _).mdifferentiableAt_comp_iff (by simp)).not.mpr
        (by rwa [hy])
    rw [hβ, σ.hamiltonianVectorField_eq_zero_of_not_mdifferentiableAt hgπ]
    exact map_zero _

/-- **The orbit maps of the action of `T*_b B` are immersions.** -/
theorem injective_mfderiv_fiberAction_apply (x : π ⁻¹' {b}) (α : F →L[ℝ] ℝ) :
    Injective (mfderiv 𝓘(ℝ, F →L[ℝ] ℝ) I (fun α ↦ (h.fiberAction hσc b α x : M)) α) := by
  rw [(h.hasMFDerivAt_fiberAction_apply hσc b x α).mfderiv]
  exact ((⟨hσc, hσ⟩ : σ.IsSymplectic).injective_mfderiv_hamiltonianFlowAction_apply _ _ _
    (h.isRegularPoint_coord_comp b (h.fiberAction hσc b α x).property)).comp
    (h.dualCoord b).injective

/-! ### The period lattice -/

/-- **The period lattice** `Λ_b ⊆ T*_b B` of the fibration at `b`: the subgroup of the covectors
acting trivially on the fibre over `b`, that is, the intersection of the stabilizers of the points
of the fibre. It is the stabilizer of any single point of the fibre (`periodLattice_eq_stabilizer`),
and it is a full lattice in `T*_b B` (`isZLattice_periodLattice`). -/
def periodLattice : AddSubgroup (F →L[ℝ] ℝ) :=
  letI := h.fiberAddAction hσc b
  ⨅ x : π ⁻¹' {b}, AddAction.stabilizer (F →L[ℝ] ℝ) x

/-- **The period lattice as a lattice family**: the period lattice `Λ_b ⊆ T*_b B`
(`IsLagrangianTorusFibration.periodLattice`), as a family of subgroups of the cotangent spaces
`TangentSpace J b →L[ℝ] ℝ` of `B`. This is the form in which lattice families of `T*B` are taken by
`TauCeti.CotangentBundle.IsClosedLatticeFamily` and `TauCeti.CotangentBundle.TorusBundle`. The
period lattice itself is a subgroup of `F →L[ℝ] ℝ`, definitionally the same type, but instance
search does not unfold `TangentSpace`, so it finds the instances of `TorusBundle` only for a family
declared with the cotangent spaces. -/
abbrev periodLatticeFamily : AddSubgroup (TangentSpace J b →L[ℝ] ℝ) :=
  h.periodLattice hσc b

/-- A covector lies in the period lattice exactly when it fixes every point of the fibre. -/
@[simp]
theorem mem_periodLattice {α : F →L[ℝ] ℝ} :
    α ∈ h.periodLattice hσc b ↔ ∀ x, h.fiberAction hσc b α x = x :=
  letI := h.fiberAddAction hσc b
  AddSubgroup.mem_iInf.trans (forall_congr' fun _ ↦ AddAction.mem_stabilizer_iff)

/-- If the covectors of a family of one-forms generate the period lattice at `b`, each covector
at `b` is a period. No generation condition is needed away from `b`. -/
theorem degreeOneEquiv_mem_periodLattice {ι : Type*} {α : ι → SmoothForm J B ℝ 1}
    {b : B} (hΛ : h.periodLattice hσc b =
      AddSubgroup.closure (range fun i ↦ (SmoothForm.degreeOneEquiv (α i) b : F →L[ℝ] ℝ)))
    (i : ι) :
    (SmoothForm.degreeOneEquiv (α i) b : F →L[ℝ] ℝ) ∈ h.periodLattice hσc b := by
  rw [hΛ]
  exact AddSubgroup.subset_closure ⟨i, rfl⟩

/-- **The period lattice is the stabilizer of any point of the fibre.** A covector acts trivially
on the fibre as soon as it fixes one of its points, since the action is transitive and
commutative. -/
theorem mem_periodLattice_iff_fiberAction_eq {α : F →L[ℝ] ℝ} (x : π ⁻¹' {b}) :
    α ∈ h.periodLattice hσc b ↔ h.fiberAction hσc b α x = x := by
  refine (h.mem_periodLattice hσc b).trans ⟨fun hα ↦ hα x, fun hα y ↦ ?_⟩
  obtain ⟨β, rfl⟩ := h.exists_fiberAction_eq hσc b x y
  rw [fiberAction_comm, hα]

/-- **The period lattice is the stabilizer of any point of the fibre**, for the additive action
`fiberAddAction`. -/
theorem periodLattice_eq_stabilizer (x : π ⁻¹' {b}) :
    h.periodLattice hσc b = (letI := h.fiberAddAction hσc b; AddAction.stabilizer _ x) :=
  letI := h.fiberAddAction hσc b
  AddSubgroup.ext fun α ↦ (h.mem_periodLattice_iff_fiberAction_eq hσc b x).trans
    ((AddAction.mem_stabilizer_iff (a := x) (g := α)).trans (by rw [fiberAddAction_vadd])).symm

/-- **The period lattice in terms of Hamiltonian flows.** For any `g`, the covector
`mvfderiv J g b` lies in the period lattice exactly when the time-one map of the Hamiltonian
flow of `g ∘ π` fixes some, equivalently every, point of the fibre over `b`. -/
theorem mem_periodLattice_iff_flowOf_eq {α : F →L[ℝ] ℝ} {g : B → ℝ}
    (hgα : mvfderiv J g b = α) (x : π ⁻¹' {b}) :
    α ∈ h.periodLattice hσc b ↔ flowOf (σ.hamiltonianVectorField (g ∘ π)) 1 x = x := by
  rw [h.mem_periodLattice_iff_fiberAction_eq hσc b x, Subtype.ext_iff,
    h.coe_fiberAction_eq_flowOf hσc b hgα]

/-- **The period lattice in terms of the Hamiltonian flow action of coordinates.** Let
`κ : B → ℝ^ι` be smooth, so that the components of `κ ∘ π` are Poisson-commuting functions with
complete Hamiltonian vector fields, and let `x` be a point of the fibre over `b`. Then the covector
`α = d(v ⬝ᵥ κ)_b` lies in the period lattice at `b` exactly when `v` lies in the stabilizer of `x`
for the Hamiltonian flow action of `κ ∘ π`. -/
theorem mem_periodLattice_iff_mem_hamiltonianFlowStabilizer {ι : Type*} [Fintype ι]
    {κ : B → ι → ℝ} (hκ : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ κ)
    (x : π ⁻¹' {b}) (v : ι → ℝ) {α : F →L[ℝ] ℝ} (hα : mvfderiv J (fun c ↦ v ⬝ᵥ κ c) b = α) :
    α ∈ h.periodLattice hσc b ↔
      v ∈ (⟨hσc, hσ⟩ : σ.IsSymplectic).hamiltonianFlowStabilizer (hκ.comp h.contMDiff)
        (h.poissonBracket_comp_apply_eq_zero κ)
        (h.isCompleteVectorField_hamiltonianVectorField_comp_apply (hκ.of_le (by simp))) x := by
  rw [h.mem_periodLattice_iff_flowOf_eq hσc b hα x,
    IsSymplectic.mem_hamiltonianFlowStabilizer]
  exact iff_of_eq (congrArg (· = (x : M)) (h.hamiltonianFlowActionComp_apply hσc hκ v x).symm)

/-- The period lattice is the stabilizer of the coordinate flow action, read in dual coordinates. -/
private theorem mem_periodLattice_iff_mem_coordStabilizer {α : F →L[ℝ] ℝ} (x : π ⁻¹' {b}) :
    α ∈ h.periodLattice hσc b ↔ h.dualCoord b α ∈ h.coordStabilizer hσc b x :=
  h.mem_periodLattice_iff_mem_hamiltonianFlowStabilizer hσc b (h.coord_spec b).1 x _
    (h.mvfderiv_dualCoord_dotProduct_coord b α)

/-- Two covectors act alike on a point of the fibre exactly when they differ by an element of the
period lattice. -/
theorem fiberAction_eq_fiberAction_iff {α β : F →L[ℝ] ℝ} (x : π ⁻¹' {b}) :
    h.fiberAction hσc b α x = h.fiberAction hσc b β x ↔ -α + β ∈ h.periodLattice hσc b := by
  let _ := h.fiberAddAction hσc b
  rw [h.periodLattice_eq_stabilizer hσc b x, AddAction.mem_stabilizer_iff, add_vadd,
    neg_vadd_eq_iff, eq_comm, fiberAddAction_vadd, fiberAddAction_vadd]

/-- The dual coordinates map the period lattice onto the stabilizer of a point of the fibre for the
coordinate flow action. -/
private theorem map_dualCoord_periodLattice (x : π ⁻¹' {b}) :
    (h.periodLattice hσc b).map (h.dualCoord b).toContinuousAddEquiv.toAddEquiv.toAddMonoidHom =
      h.coordStabilizer hσc b x := by
  ext v
  rw [AddSubgroup.mem_map_equiv, h.mem_periodLattice_iff_mem_coordStabilizer hσc b x]
  exact iff_of_eq (congrArg (· ∈ _) ((h.dualCoord b).apply_symm_apply v))

/-- The stabilizer of a point of the fibre for the coordinate flow action is discrete. -/
private theorem discreteTopology_coordStabilizer (x : π ⁻¹' {b}) :
    DiscreteTopology (h.coordStabilizer hσc b x) :=
  (⟨hσc, hσ⟩ : σ.IsSymplectic).discreteTopology_hamiltonianFlowStabilizer
    (h.contMDiff_coord_comp b)
    (h.poissonBracket_comp_apply_eq_zero (h.coord b))
    (h.isCompleteVectorField_coord_comp b)
    (h.isRegularPoint_coord_comp b x.property)

/-- **The period lattice is discrete.** -/
instance discreteTopology_periodLattice : DiscreteTopology (h.periodLattice hσc b) := by
  obtain ⟨x⟩ := (h.isConnected_preimage_singleton b).nonempty.to_subtype
  have := h.discreteTopology_coordStabilizer hσc b x
  -- The dual coordinates embed the period lattice into the discrete stabilizer of `x`.
  exact DiscreteTopology.of_continuous_injective
    (f := fun α : h.periodLattice hσc b ↦ (⟨h.dualCoord b α,
      (h.mem_periodLattice_iff_mem_coordStabilizer hσc b x).1 α.property⟩ : h.coordStabilizer hσc b
          x))
    (((h.dualCoord b).continuous.comp continuous_subtypeVal).subtype_mk _)
    fun _ _ hαβ ↦ Subtype.ext ((h.dualCoord b).injective (congrArg Subtype.val hαβ))

/-- **The period lattice is a full lattice.** The period lattice spans `T*_b B`, so with its
discreteness (`discreteTopology_periodLattice`) it is a `ℤ`-lattice in `T*_b B`. Hence the fibre
over `b`, which is homeomorphic to `T*_b B / Λ_b` (`quotientPeriodLatticeHomeomorph`), is a torus of
dimension `dim B`. -/
instance isZLattice_periodLattice : IsZLattice ℝ (h.periodLattice hσc b).toIntSubmodule := by
  obtain ⟨x⟩ := (h.isConnected_preimage_singleton b).nonempty.to_subtype
  have := h.discreteTopology_coordStabilizer hσc b x
  have : IsZLattice ℝ (h.coordStabilizer hσc b x).toIntSubmodule :=
    (⟨hσc, hσ⟩ : σ.IsSymplectic).isZLattice_hamiltonianFlowStabilizer
      (h.contMDiff_coord_comp b)
      (h.poissonBracket_comp_apply_eq_zero (h.coord b))
      (h.isCompleteVectorField_coord_comp b)
      (h.two_mul_card_eq x)
      (h.isRegularPoint_coord_comp_of_mem_connectedComponentIn b x)
      (by rw [h.connectedComponentIn_coord_comp b x]; exact h.isCompact_preimage_singleton b)
  -- The period lattice is the preimage of the stabilizer of `x` under the dual coordinates.
  have hcomap : (h.periodLattice hσc b).toIntSubmodule =
      ZLattice.comap ℝ (h.coordStabilizer hσc b x).toIntSubmodule (h.dualCoord b).toLinearMap :=
    Submodule.ext fun _ ↦ h.mem_periodLattice_iff_mem_coordStabilizer hσc b x
  refine ⟨?_⟩
  rw [hcomap]
  exact IsZLattice.span_top

/-- **The period lattice has rank `dim B`.** -/
theorem finrank_periodLattice :
    finrank ℤ (h.periodLattice hσc b).toIntSubmodule = finrank ℝ F := by
  have := h.finiteDimensional_base b
  rw [ZLattice.rank ℝ, (h.dualCoord b).toLinearEquiv.finrank_eq, finrank_fin_fun]

section Generators

variable {ι : Type*} [Fintype ι]

/-- **Covectors spanning the period lattice are independent.** If the period lattice `Λ_b` lies in
the integer span of at most `dim B` covectors `v i`, these covectors are linearly independent: they
span `T*_b B` over `ℝ`, because the full lattice `Λ_b` does, and there are at most as many of them
as its dimension. -/
theorem linearIndependent_of_periodLattice_le_closure {b : B} {v : ι → F →L[ℝ] ℝ}
    (hcard : Fintype.card ι ≤ finrank ℝ F)
    (hv : h.periodLattice hσc b ≤ AddSubgroup.closure (range v)) :
    LinearIndependent ℝ v :=
  have := h.finiteDimensional_base b
  IsZLattice.linearIndependent_of_le_span (L := (h.periodLattice hσc b).toIntSubmodule)
    (by rwa [ContinuousLinearMap.dual_finrank_eq])
    fun _ hα ↦ by
      rw [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure]
      exact hv hα

/-- **Action coordinates have no critical points.** If the period lattice `Λ_b` lies in the integer
span of the differentials at `b` of at most `dim B` functions `a i`, none of these differentials
vanishes at `b`. -/
theorem mvfderiv_ne_zero_of_periodLattice_le_closure {a : B → ι → ℝ} {b : B}
    (hcard : Fintype.card ι ≤ finrank ℝ F)
    (ha : h.periodLattice hσc b ≤
      AddSubgroup.closure (range fun i ↦ mvfderiv J (fun y ↦ a y i) b)) (i : ι) :
    mvfderiv J (fun y ↦ a y i) b ≠ 0 :=
  (h.linearIndependent_of_periodLattice_le_closure hσc hcard ha).ne_zero i

end Generators

/-! ### The fibre as the torus `T*_b B / Λ_b` -/

/-- **The fibre over `b` is the torus `T*_b B / Λ_b`.** For a point `x` of the fibre, the orbit
map `α ↦ fiberAction α x` of the action of `T*_b B` descends to a homeomorphism from the quotient of
`T*_b B` by the period lattice onto the fibre over `b`. It is the quotient of the dual coordinates,
followed by the identification of the quotient of `ℝⁿ` by the stabilizer of `x` for the coordinate
flow action with the connected component of `x` in its level, which is the fibre. -/
def quotientPeriodLatticeHomeomorph (x : π ⁻¹' {b}) :
    (F →L[ℝ] ℝ) ⧸ h.periodLattice hσc b ≃ₜ π ⁻¹' {b} :=
  (Homeomorph.ofClass ((h.dualCoord b).toContinuousAddEquiv.quotientCongr _ _
      (h.map_dualCoord_periodLattice hσc b x))).trans <|
    ((⟨hσc, hσ⟩ : σ.IsSymplectic).quotientHamiltonianFlowStabilizerHomeomorph
      (h.contMDiff_coord_comp b)
      (h.poissonBracket_comp_apply_eq_zero (h.coord b))
      (h.isCompleteVectorField_coord_comp b)
      (h.two_mul_card_eq x)
      (h.isRegularPoint_coord_comp_of_mem_connectedComponentIn b x)).trans <|
    Homeomorph.setCongr (h.connectedComponentIn_coord_comp b x)

/-- The homeomorphism `T*_b B / Λ_b ≃ₜ π⁻¹(b)` sends the class of `α` to `fiberAction α x`. -/
@[simp]
theorem quotientPeriodLatticeHomeomorph_mk (x : π ⁻¹' {b}) (α : F →L[ℝ] ℝ) :
    h.quotientPeriodLatticeHomeomorph hσc b x α = h.fiberAction hσc b α x :=
  Subtype.ext <| by
    rw [quotientPeriodLatticeHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply,
      Homeomorph.coe_ofClass, ContinuousAddEquiv.quotientCongr_mk,
      ContinuousLinearEquiv.toContinuousAddEquiv_coe, coe_fiberAction, hamiltonianFlowActionComp]
    -- `Homeomorph.setCongr` does not change the underlying point.
    exact IsSymplectic.coe_quotientHamiltonianFlowStabilizerHomeomorph_mk _ _ _ _ _ _ _

end FiberAction

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration
