/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Derivative
public import TauCeti.Geometry.Manifold.Boundary.Orientation
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.LinearAlgebra.Orientation.Basis
import TauCeti.Geometry.Manifold.Boundary.TangentSpace
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# The induced boundary orientation

The normal coordinate of a half-space transition has strictly positive derivative. Restricting
chart signs therefore constructs the actual boundary orientation. The model orientation uses
the outward-first convention, so the standard ambient orientation induces the negative standard
orientation on the coordinate-zero boundary, including a zero-dimensional boundary.

The outward-first rule can be read in another manifold of the same dimension: if a map `φ`
preserves orientations at a boundary point `x`, then an oriented boundary basis at `x`, carried by
`dφ` and preceded by the image of an outward vector, is oriented in the target
(`TauCeti.boundaryOrientation_spec_of_isOrientationPreservingAt`). This applies to the inclusion of
a regular domain into an oriented manifold, with the pulled-back orientation.

At a boundary point `x`, a basis `b` of the tangent space of the boundary gives the basis
`TauCeti.outwardBasis x b` of the tangent space at `x`: the outward vector `-e₀` of the preferred
chart, followed by the image of `b`. Then `b` is oriented for the induced boundary orientation
exactly when `TauCeti.outwardBasis x b` is oriented (`TauCeti.outwardBasis_orientation_iff`).

On the zero-dimensional boundary of a one-manifold, the induced orientation at a point is a sign
`Orientation.signBasis` against a basis indexed by `Fin 0`. That sign is `1` exactly when an
outward tangent vector is positively oriented, and `-1` exactly when it is negatively oriented
(`TauCeti.signBasis_orientationAt_boundaryOrientation_eq_one_iff`,
`TauCeti.signBasis_orientationAt_boundaryOrientation_eq_neg_one_iff`).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold



namespace TauCeti.Manifold.OrientationLift

open TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]

local instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1
    ((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M

/-- Restriction of the source signs to boundary charts, with the outward-first model orientation. -/
def boundary (l : OrientationLift (𝓡∂ (n + 1)) M (Fin (n + 1))) :
    OrientationLift 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ((𝓡∂ (n + 1)).boundary M) (Fin n) := by
  refine {
    modelOrientation := Orientation.halfSpaceBoundaryOrientation l.modelOrientation
    card_eq := by simp
    sign α x := l.sign (α : M) ⟨x.val.val, by
      simpa only [boundaryChartedSpace_chartAt_source, mem_preimage] using x.property⟩
    locallyConstant_sign := ?_
    compatible := ?_ }
  · intro α
    exact (l.locallyConstant_sign (α : M)).comp_continuous
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
  · intro α β x hα hβ
    have hα' : (x : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (α : M)).source := by
      simpa only [boundaryChartedSpace_chartAt_source, mem_preimage] using hα
    have hβ' : (x : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (β : M)).source := by
      simpa only [boundaryChartedSpace_chartAt_source, mem_preimage] using hβ
    have hd := l.compatible (α : M) (β : M) (x : M) hα' hβ'
    obtain ⟨a, ha, he⟩ := exists_pos_det_tangentCoordChange_boundary
      (by simpa only [extChartAt_source] using hα)
      (by simpa only [extChartAt_source] using hβ)
    rw [← tangentCoordChange_def, he] at hd
    rw [← tangentCoordChange_def]
    have he' : ((l.sign (α : M) ⟨(x : M), hα'⟩ : ℤ) : ℝ) *
        ((l.sign (β : M) ⟨(x : M), hβ'⟩ : ℤ) : ℝ) *
        (a * (tangentCoordChange 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) α β x).det) =
      a * (((l.sign (α : M) ⟨(x : M), hα'⟩ : ℤ) : ℝ) *
        ((l.sign (β : M) ⟨(x : M), hβ'⟩ : ℤ) : ℝ) *
        (tangentCoordChange 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) α β x).det) := by ring
    rw [he'] at hd
    exact (mul_pos_iff_of_pos_left ha).mp hd

/-- The boundary lift uses the outward-first model orientation. -/
@[simp]
theorem boundary_modelOrientation (l : OrientationLift (𝓡∂ (n + 1)) M (Fin (n + 1))) :
    l.boundary.modelOrientation =
      Orientation.halfSpaceBoundaryOrientation l.modelOrientation := (rfl)

/-- The boundary lift restricts the actual ambient source-indexed signs. -/
@[simp]
theorem boundary_sign (l : OrientationLift (𝓡∂ (n + 1)) M (Fin (n + 1)))
    (α : (𝓡∂ (n + 1)).boundary M)
    (x : (chartAt (EuclideanSpace ℝ (Fin n)) α).source) :
    l.boundary.sign α x = l.sign (α : M) ⟨x.val.val, by
      simpa only [boundaryChartedSpace_chartAt_source, mem_preimage] using x.property⟩ := (rfl)

/-- Diagonal reversal commutes with passage to the boundary lift. -/
@[simp]
theorem boundary_flip (l : OrientationLift (𝓡∂ (n + 1)) M (Fin (n + 1))) :
    l.flip.boundary = l.boundary.flip := by
  apply OrientationLift.ext
  · simp only [boundary, flip_modelOrientation]
    exact Orientation.halfSpaceBoundaryOrientation_neg l.modelOrientation
  · funext α x
    simp only [flip_sign, boundary]

end TauCeti.Manifold.OrientationLift

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]

local instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1
    ((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M

/-- The canonical boundary orientation, with the outward vector first. -/
def boundaryOrientation (o : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1))) :
    Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      ((𝓡∂ (n + 1)).boundary M) (Fin n) :=
  Manifold.Orientation.mk (Classical.choose o.exists_lift).boundary

/-- Passage to the boundary orientation is independent of the chosen representative lift. -/
@[simp]
theorem boundaryOrientation_mk (l : Manifold.OrientationLift (𝓡∂ (n + 1)) M (Fin (n + 1))) :
    boundaryOrientation (Manifold.Orientation.mk l) = Manifold.Orientation.mk l.boundary := by
  have h := Classical.choose_spec (Manifold.Orientation.mk l).exists_lift
  rw [boundaryOrientation]
  rcases (Manifold.Orientation.mk_eq_mk_iff _ _).mp h with h | h
  · rw [h]
  · rw [h, Manifold.OrientationLift.boundary_flip]
    exact (Manifold.Orientation.mk_eq_mk_iff _ _).mpr (.inr rfl)

private theorem orientationAt_boundaryOrientation_mk
    (l : Manifold.OrientationLift (𝓡∂ (n + 1)) M (Fin (n + 1)))
    (x : (𝓡∂ (n + 1)).boundary M) :
    Manifold.Orientation.orientationAt (boundaryOrientation (Manifold.Orientation.mk l)) x =
      Orientation.halfSpaceBoundaryOrientation
        (Manifold.Orientation.orientationAt (Manifold.Orientation.mk l) (x : M)) := by
  rw [boundaryOrientation_mk, Manifold.Orientation.orientationAt_mk,
    Manifold.OrientationLift.orientationAt_eq, Manifold.OrientationLift.chartOrientation_eq_ite,
    Manifold.Orientation.orientationAt_mk,
    Manifold.OrientationLift.orientationAt_eq, Manifold.OrientationLift.chartOrientation_eq_ite]
  -- Unfold the induced lift: its source subtype proof differs from the ambient lift,
  -- so a rewrite cannot identify the two dependent source arguments directly.
  change (if l.sign (x : M) ⟨(x : M), _⟩ = 1 then
      Orientation.halfSpaceBoundaryOrientation l.modelOrientation
      else -Orientation.halfSpaceBoundaryOrientation l.modelOrientation) = _
  split_ifs with h
  · rfl
  · exact (Orientation.halfSpaceBoundaryOrientation_neg l.modelOrientation).symm

/-- Outward-first: an oriented boundary basis preceded by any outward vector is oriented for
the ambient manifold. This characterization includes zero-dimensional boundaries. -/
theorem boundaryOrientation_spec
    (o : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1)))
    (x : (𝓡∂ (n + 1)).boundary M) {v : TangentSpace (𝓡∂ (n + 1)) (x : M)}
    (hv : IsOutwardPointing (x : M) v)
    (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))
    (b' : Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓡∂ (n + 1)) (x : M)))
    (hb' : ⇑b' = Fin.cons v (fun i ↦
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) x (b i))) :
    b.orientation = Manifold.Orientation.orientationAt (boundaryOrientation o) x ↔
      b'.orientation = Manifold.Orientation.orientationAt o (x : M) := by
  obtain ⟨l, rfl⟩ := o.exists_lift
  rw [orientationAt_boundaryOrientation_mk]
  have hv' : (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ w 0) v < 0 := by
    have h := hv.coordinate_deriv_neg
    rw [mfderiv_extChartAt_self] at h
    exact h
  apply Orientation.halfSpaceBoundaryOrientation_spec _ hv' b b'
  rw [mfderiv_subtypeVal_boundary] at hb'
  convert hb' using 1 <;> rfl

/-- The induced boundary orientation at each point is the outward-first half-space orientation. -/
theorem orientationAt_boundaryOrientation
    (o : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1)))
    (x : (𝓡∂ (n + 1)).boundary M) :
    Manifold.Orientation.orientationAt (boundaryOrientation o) x =
      Orientation.halfSpaceBoundaryOrientation (Manifold.Orientation.orientationAt o (x : M)) := by
  obtain ⟨l, rfl⟩ := o.exists_lift
  exact orientationAt_boundaryOrientation_mk l x

/-- Reversing the ambient orientation reverses the induced boundary orientation. -/
@[simp]
theorem boundaryOrientation_neg
    (o : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1))) :
    boundaryOrientation (-o) = -boundaryOrientation o := by
  apply Manifold.Orientation.ext
  intro x
  rw [Manifold.Orientation.orientationAt_neg, orientationAt_boundaryOrientation,
    orientationAt_boundaryOrientation, Manifold.Orientation.orientationAt_neg]
  exact Orientation.halfSpaceBoundaryOrientation_neg (Manifold.Orientation.orientationAt o (x : M))

/-- The standard half-space orientation induces the negative standard orientation on its
coordinate-zero boundary. The formula also applies to the zero-dimensional boundary of a ray. -/
theorem orientationAt_boundaryOrientation_model (n : ℕ)
    (x : (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1))) :
    Manifold.Orientation.orientationAt (boundaryOrientation
      (Manifold.Orientation.model (I := 𝓡∂ (n + 1))
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation (by simp))) x =
      -(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation := by
  rw [orientationAt_boundaryOrientation, Manifold.Orientation.orientationAt_model]
  exact Orientation.halfSpaceBoundaryOrientation_basisFun n

/-- Since the zeroth ambient chart vector points inward (`x₀ ≥ 0`), the standard boundary chart
basis has the opposite orientation to `Orientation.halfSpaceBoundaryOrientation` of the ambient
basis. -/
theorem orientation_boundary_basisAt_stdBasis_eq_neg
    (α q : (𝓡∂ (n + 1)).boundary M)
    (hq : q ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) α).source)
    (hq_base : q ∈ (trivializationAt (EuclideanSpace ℝ (Fin n))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) α).baseSet)
    (hq'_base : (q : M) ∈ (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡∂ (n + 1))) (α : M)).baseSet) :
    ((trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) α).basisAt
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis hq_base).orientation =
      -(Orientation.halfSpaceBoundaryOrientation
        ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
          (TangentSpace (𝓡∂ (n + 1))) (α : M)).basisAt
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis hq'_base).orientation) := by
  set e' := trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡∂ (n + 1))) (α : M)
  set B := (trivializationAt (EuclideanSpace ℝ (Fin n))
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) α).basisAt
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis hq_base
  set B' := e'.basisAt (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis hq'_base
  -- Flip the inward zeroth basis vector to an outward vector, reversing the ambient orientation.
  let w : Fin (n + 1) → ℝˣ := Function.update 1 0 (-1)
  let B_neg := B'.unitsSMul w
  have hB_neg0 : (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v 0) (B_neg 0) < 0 := by
    have hB0 : B_neg 0 = e'.symmL ℝ (q : M) (-EuclideanSpace.single 0 1) := by
      simp only [B_neg, w, Module.Basis.unitsSMul_apply, Function.update_self, Units.smul_def,
        Units.val_neg, Units.val_one, neg_one_smul, map_neg, B', Manifold.basisAt_apply,
        OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    have h := (hB0 ▸ isOutwardPointing_trivializationAt_symmL_neg_single_zero
      hq'_base).coordinate_deriv_neg
    rwa [mfderiv_extChartAt_self] at h
  have hB_neg_orient : B_neg.orientation = -B'.orientation := B'.orientation_neg_single 0
  have hspec := Orientation.halfSpaceBoundaryOrientation_spec
    (-B'.orientation) hB_neg0 B B_neg (funext fun k ↦ Fin.cases rfl (fun i ↦ by
      have h1 : B_neg i.succ = B' i.succ := by
        simp [B_neg, w, Module.Basis.unitsSMul_apply]
      have h2 := (mfderiv_subtypeVal_boundary_basisAt_stdBasis α q hq hq_base hq'_base i).symm
      rw [mfderiv_subtypeVal_boundary] at h2
      exact h1.trans h2) k)
  exact (hspec.2 hB_neg_orient).trans (Orientation.halfSpaceBoundaryOrientation_neg _)

/-! ### An outward-first basis -/

omit [IsManifold (𝓡∂ (n + 1)) 1 M] in
/-- At a boundary point `x`, the outward vector `-e₀` of the preferred chart followed by the image
of a basis `b` of the tangent space of the boundary: a basis of the tangent space at `x`. -/
def outwardBasis (x : (𝓡∂ (n + 1)).boundary M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x)) :
    Module.Basis (Fin (n + 1)) ℝ (TangentSpace (𝓡∂ (n + 1)) (x : M)) :=
  basisOfLinearIndependentOfCardEqFinrank
    (b := Fin.cons (-(EuclideanSpace.single 0 1 : TangentSpace (𝓡∂ (n + 1)) (x : M)))
      fun i ↦ mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) x (b i))
    (by
      refine LinearIndependent.finCons (b.linearIndependent.map'
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) x).toLinearMap
        (LinearMap.ker_eq_bot.2 (injective_mfderiv_subtypeVal_boundary x))) fun h ↦ ?_
      refine (isOutwardPointing_neg_single_zero x.property).notMem_boundaryTangentSpace
        (Submodule.span_le.2 ?_ h)
      rintro _ ⟨i, rfl⟩
      exact mfderiv_subtypeVal_mem_boundaryTangentSpace x (b i))
    (by simp)

omit [IsManifold (𝓡∂ (n + 1)) 1 M] in
/-- The outward-first basis is `-e₀` followed by the image of `b`. -/
@[simp]
theorem coe_outwardBasis (x : (𝓡∂ (n + 1)).boundary M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x)) :
    ⇑(outwardBasis x b) =
      Fin.cons (-(EuclideanSpace.single 0 1 : TangentSpace (𝓡∂ (n + 1)) (x : M)))
      fun i ↦ mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) x (b i) :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- A basis `b` of the tangent space of the boundary is oriented for the induced boundary
orientation exactly when the outward-first basis built from it is oriented. -/
theorem outwardBasis_orientation_iff
    (o : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1))) (x : (𝓡∂ (n + 1)).boundary M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) x)) :
    b.orientation = (boundaryOrientation o).orientationAt x ↔
      (outwardBasis x b).orientation = o.orientationAt (x : M) :=
  boundaryOrientation_spec o x (isOutwardPointing_neg_single_zero x.property) b _
    (coe_outwardBasis x b)

section Preserving

variable {E H M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [TopologicalSpace M'] [ChartedSpace H M']
  [IsManifold I 1 M']

/-- **Outward-first in an ambient manifold.** Let `φ` map a manifold with boundary `M` to a
manifold `M'` of the same dimension, preserving orientations at a boundary point `x`, for instance
the inclusion of a regular domain with the pulled-back orientation. Then an oriented basis of the
boundary at `x`, carried into `M'` and preceded by the image under `dφ` of an outward vector, is
oriented for `M'`. -/
theorem boundaryOrientation_spec_of_isOrientationPreservingAt
    {o : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1))}
    {o' : Manifold.Orientation I M' (Fin (n + 1))} {φ : M → M'} (x : (𝓡∂ (n + 1)).boundary M)
    (hφ : Manifold.Orientation.IsOrientationPreservingAt o o' φ x)
    {v : TangentSpace (𝓡∂ (n + 1)) (x : M)} (hv : IsOutwardPointing (x : M) v)
    (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x))
    (b' : Module.Basis (Fin (n + 1)) ℝ (TangentSpace I (φ x)))
    (hb' : ⇑b' = Fin.cons (mfderiv (𝓡∂ (n + 1)) I φ x v) (fun i ↦
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (fun y : (𝓡∂ (n + 1)).boundary M ↦ φ y) x
        (b i))) :
    b.orientation = Manifold.Orientation.orientationAt (boundaryOrientation o) x ↔
      b'.orientation = Manifold.Orientation.orientationAt o' (φ x) := by
  obtain ⟨D, hD, -⟩ :=
    (Manifold.Orientation.isOrientationPreservingAt_iff o o' φ x).mp hφ
  -- Pull the basis `b'` back to the tangent space of `M` by the derivative of `φ`.
  have hval : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) x :=
    ((isImmersion_subtypeVal_boundary (k := 1) M).contMDiff x).mdifferentiableAt one_ne_zero
  have hφx : MDifferentiableAt (𝓡∂ (n + 1)) I φ x :=
    mdifferentiableAt_of_isInvertible_mfderiv ⟨D, hD⟩
  have hb'' : ⇑(b'.map D.symm.toLinearEquiv) = Fin.cons v (fun i ↦
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) x (b i)) := by
    have hcomp : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
        (fun y : (𝓡∂ (n + 1)).boundary M ↦ φ y) x =
          (mfderiv (𝓡∂ (n + 1)) I φ x).comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) x) :=
      mfderiv_comp x hφx hval
    funext i
    rw [Module.Basis.map_apply, hb']
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero, ← hD]
      exact D.symm_apply_apply v
    · simp only [Fin.cons_succ, hcomp, ContinuousLinearMap.comp_apply, ← hD]
      exact D.symm_apply_apply _
  have hB : ∀ i, mfderiv (𝓡∂ (n + 1)) I φ x (b'.map D.symm.toLinearEquiv i) = b' i := by
    intro i
    rw [Module.Basis.map_apply, ← hD]
    exact D.apply_symm_apply (b' i)
  exact (boundaryOrientation_spec o x hv b _ hb'').trans
    ((Manifold.Orientation.isOrientationPreservingAt_iff_of_basis _ b' hB).mp hφ)

end Preserving

end TauCeti

namespace TauCeti

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M]
  [IsManifold (𝓡∂ (0 + 1)) 1 M]

local instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) 1 ((𝓡∂ (0 + 1)).boundary M) :=
  isManifold_boundary M

/-- The boundary sign at `x`, read against any basis `e` of the zero-dimensional tangent space,
is `1` exactly when an outward tangent vector at `x`, taken as a basis of the tangent line, is
positively oriented. -/
theorem signBasis_orientationAt_boundaryOrientation_eq_one_iff
    (o : Manifold.Orientation (𝓡∂ (0 + 1)) M (Fin 1)) (x : (𝓡∂ (0 + 1)).boundary M)
    {v : TangentSpace (𝓡∂ (0 + 1)) (x : M)} (hv : IsOutwardPointing (x : M) v)
    (b : Module.Basis (Fin 1) ℝ (TangentSpace (𝓡∂ (0 + 1)) (x : M))) (hb : b 0 = v)
    (e : Module.Basis (Fin 0) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) x)) :
    Orientation.signBasis ((boundaryOrientation o).orientationAt x) e = 1 ↔
      b.orientation = o.orientationAt (x : M) := by
  rw [← boundaryOrientation_spec o x hv e b (by funext i; rw [Fin.fin_one_eq_zero i, hb]; rfl)]
  rcases e.orientation_eq_or_eq_neg ((boundaryOrientation o).orientationAt x) with h | h <;>
    rw [h]
  · exact ⟨fun _ ↦ rfl, fun _ ↦ Orientation.signBasis_orientation e⟩
  · rw [Orientation.signBasis_neg, Orientation.signBasis_orientation]
    exact ⟨fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (Module.Ray.ne_neg_self _)⟩

/-- The boundary sign at `x`, read against any basis `e` of the zero-dimensional tangent space,
is `-1` exactly when an outward tangent vector at `x`, taken as a basis of the tangent line, is
negatively oriented. -/
theorem signBasis_orientationAt_boundaryOrientation_eq_neg_one_iff
    (o : Manifold.Orientation (𝓡∂ (0 + 1)) M (Fin 1)) (x : (𝓡∂ (0 + 1)).boundary M)
    {v : TangentSpace (𝓡∂ (0 + 1)) (x : M)} (hv : IsOutwardPointing (x : M) v)
    (b : Module.Basis (Fin 1) ℝ (TangentSpace (𝓡∂ (0 + 1)) (x : M))) (hb : b 0 = v)
    (e : Module.Basis (Fin 0) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) x)) :
    Orientation.signBasis ((boundaryOrientation o).orientationAt x) e = -1 ↔
      b.orientation = -o.orientationAt (x : M) := by
  have key := signBasis_orientationAt_boundaryOrientation_eq_one_iff o x hv b hb e
  rcases Int.units_eq_one_or (Orientation.signBasis ((boundaryOrientation o).orientationAt x) e)
    with h | h
  · refine ⟨fun h' ↦ absurd (h.symm.trans h') (by decide), fun h' ↦ ?_⟩
    exact absurd ((key.mp h).symm.trans h') (Module.Ray.ne_neg_self _)
  · refine ⟨fun _ ↦ ?_, fun _ ↦ h⟩
    have hne : o.orientationAt (x : M) ≠ b.orientation :=
      fun he ↦ absurd (h.symm.trans (key.mpr he.symm)) (by decide)
    rw [(b.orientation_ne_iff_eq_neg _).mp hne]
    exact (neg_neg b.orientation).symm

end TauCeti
