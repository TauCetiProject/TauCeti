/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Perfect
public import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Manifold.ModelWithCorners.Perfect

/-!
# The boundary model of a Euclidean half-space

This file identifies the frontier of Mathlib's `(n + 1)`-dimensional manifold-with-boundary
model `𝓡∂ (n + 1)` with the boundaryless model `𝓡 n`.  Concretely, the frontier is the
coordinate hyperplane where the zeroth coordinate vanishes; deleting that coordinate gives a
continuous linear equivalence with `EuclideanSpace ℝ (Fin n)`.

The construction is the standard-model prerequisite for putting a manifold structure on the
boundary of a manifold modeled on a Euclidean half-space.  The parametrization and projection API
below is intended to let boundary charts use this identification without unfolding its coordinate
construction.  The file also splits the ambient Euclidean space into boundary and normal
coordinates; the boundary inclusion and the standard product collar both use this one coordinate
equivalence, and `TauCeti.euclideanFinConsEquiv` is the same equivalence with the boundary
coordinates given as a function on `Fin k`, reindexed along `k = n`.  Finally,
`ContinuousLinearMap.exists_pos_eq_mul_apply_zero_of_eventually_pos` recognises a linear functional
that is positive off the hyperplane near a boundary point within the half-space as a positive
multiple of the boundary coordinate. Multiplication by a positive scalar is a diffeomorphism of the
half-space model, `TauCeti.EuclideanHalfSpace.smulDiffeomorph`, and so are translation by a vector
parallel to the boundary, `TauCeti.EuclideanHalfSpace.translateDiffeomorph`, and reindexing along an
equality of dimensions, `EuclideanHalfSpace.congrDiffeomorph`. The model is not
boundaryless (`TauCeti.not_boundaryless_modelWithCornersEuclideanHalfSpace`), so results stated
for boundaryless models, such as the transport `TauCeti.BoundarylessModel` to the model vector
space, do not apply to it. The half-space is Hausdorff (`EuclideanHalfSpace.instT2Space`), and in
positive dimension it has no isolated points (`EuclideanHalfSpace.instPerfectSpace`).
-/

public section

open Function Set

open scoped Manifold

namespace TauCeti

/-- Identify `EuclideanSpace ℝ (Fin n) × ℝ` with `EuclideanSpace ℝ (Fin (n + 1))` by
placing the real factor in the zeroth coordinate.  The first factor parametrizes the boundary
hyperplane and the second is its normal coordinate. -/
noncomputable def euclideanHalfSpaceBoundaryNormalEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin n)) ℝ).trans <|
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv (Fin n) ℝ)).trans <|
      (Fin.consEquivL ℝ (fun _ : Fin (n + 1) ↦ ℝ)).trans
        (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm

/-- The boundary-normal equivalence places the normal coordinate in coordinate zero. -/
@[simp]
theorem euclideanHalfSpaceBoundaryNormalEquiv_apply_zero (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    euclideanHalfSpaceBoundaryNormalEquiv n (x, r) 0 = r := by
  simp [euclideanHalfSpaceBoundaryNormalEquiv]

/-- The boundary-normal equivalence places the boundary coordinates after coordinate zero. -/
@[simp]
theorem euclideanHalfSpaceBoundaryNormalEquiv_apply_succ (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (i : Fin n) :
    euclideanHalfSpaceBoundaryNormalEquiv n (x, r) i.succ = x i := by
  simp [euclideanHalfSpaceBoundaryNormalEquiv]

/-- The continuous linear equivalence `(t, v) ↦ (t, v ∘ Fin.cast hk.symm)` of `ℝ × (Fin k → ℝ)`
with `ℝⁿ⁺¹`, for `k = n`: the scalar `t` is the normal coordinate in slot `0`, and `v`, reindexed
along `k = n` by `LinearEquiv.funCongrLeft`, gives the coordinates in slots `1, …, n`. It is the
boundary-normal identification `TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n` after this
reindexing. -/
noncomputable def euclideanFinConsEquiv {k n : ℕ} (hk : k = n) :
    (ℝ × (Fin k → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ (Fin k → ℝ)).trans <|
    (((LinearEquiv.funCongrLeft ℝ ℝ (finCongr hk.symm)).toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
    (euclideanHalfSpaceBoundaryNormalEquiv n)

/-- The zeroth coordinate of `TauCeti.euclideanFinConsEquiv` is the normal coordinate. -/
@[simp]
theorem euclideanFinConsEquiv_apply_zero {k n : ℕ} (hk : k = n) (p : ℝ × (Fin k → ℝ)) :
    euclideanFinConsEquiv hk p 0 = p.1 := by
  simp [euclideanFinConsEquiv]

/-- The coordinates of `TauCeti.euclideanFinConsEquiv` in slots `1, …, n` are the tangential
coordinates, reindexed along `k = n`. -/
@[simp]
theorem euclideanFinConsEquiv_apply_succ {k n : ℕ} (hk : k = n) (p : ℝ × (Fin k → ℝ))
    (i : Fin n) : euclideanFinConsEquiv hk p i.succ = p.2 (Fin.cast hk.symm i) := by
  simp [euclideanFinConsEquiv]

/-- The inverse of `TauCeti.euclideanFinConsEquiv` reads the normal coordinate from slot `0`. -/
@[simp]
theorem euclideanFinConsEquiv_symm_apply_fst {k n : ℕ} (hk : k = n)
    (v : EuclideanSpace ℝ (Fin (n + 1))) : ((euclideanFinConsEquiv hk).symm v).1 = v 0 := by
  simpa using (euclideanFinConsEquiv_apply_zero hk ((euclideanFinConsEquiv hk).symm v)).symm

/-- The inverse of `TauCeti.euclideanFinConsEquiv` reads the tangential coordinates from slots
`1, …, n`, reindexed along `k = n`. -/
@[simp]
theorem euclideanFinConsEquiv_symm_apply_snd {k n : ℕ} (hk : k = n)
    (v : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin k) :
    ((euclideanFinConsEquiv hk).symm v).2 j = v (Fin.cast hk j).succ := by
  simpa using
    (euclideanFinConsEquiv_apply_succ hk ((euclideanFinConsEquiv hk).symm v) (Fin.cast hk j)).symm

/-- The coordinate hyperplane which is the boundary of the `(n + 1)`-dimensional Euclidean
half-space. -/
def euclideanHalfSpaceBoundary (n : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) where
  carrier := {x | x 0 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp [hx, hy]
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    simp [hx]

@[simp]
theorem mem_euclideanHalfSpaceBoundary {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ euclideanHalfSpaceBoundary n ↔ x 0 = 0 :=
  Iff.rfl

/-- Insert a zero as the zeroth coordinate, parametrizing the boundary of a Euclidean
half-space by a Euclidean space of dimension one less. -/
noncomputable def euclideanHalfSpaceBoundaryParam (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (euclideanHalfSpaceBoundaryNormalEquiv n).toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)

@[simp]
theorem euclideanHalfSpaceBoundaryParam_apply_zero {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanHalfSpaceBoundaryParam n x 0 = 0 :=
  by simp [euclideanHalfSpaceBoundaryParam]

@[simp]
theorem euclideanHalfSpaceBoundaryParam_apply_succ {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    euclideanHalfSpaceBoundaryParam n x i.succ = x i :=
  by simp [euclideanHalfSpaceBoundaryParam]

/-- The boundary-normal equivalence at normal coordinate zero is the boundary parametrization. -/
@[simp]
theorem euclideanHalfSpaceBoundaryNormalEquiv_apply_zero_eq_boundaryParam (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanHalfSpaceBoundaryNormalEquiv n (x, 0) =
      euclideanHalfSpaceBoundaryParam n x := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- Delete the zeroth coordinate of a point in `(n + 1)`-dimensional Euclidean space. -/
noncomputable def euclideanHalfSpaceBoundaryProj (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
    (euclideanHalfSpaceBoundaryNormalEquiv n).symm.toContinuousLinearMap

@[simp]
theorem euclideanHalfSpaceBoundaryProj_apply {n : ℕ}
    (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    euclideanHalfSpaceBoundaryProj n x i = x i.succ :=
  by
    rw [euclideanHalfSpaceBoundaryProj, ContinuousLinearMap.comp_apply]
    -- `comp_apply` leaves the bundled first projection; expose its product application.
    change ((euclideanHalfSpaceBoundaryNormalEquiv n).symm x).1 i = x i.succ
    rw [← euclideanHalfSpaceBoundaryNormalEquiv_apply_succ n
      ((euclideanHalfSpaceBoundaryNormalEquiv n).symm x).1
      ((euclideanHalfSpaceBoundaryNormalEquiv n).symm x).2 i]
    exact congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z i.succ)
      ((euclideanHalfSpaceBoundaryNormalEquiv n).apply_symm_apply x)

/-- The boundary component of the inverse boundary-normal equivalence deletes coordinate zero. -/
@[simp]
theorem euclideanHalfSpaceBoundaryNormalEquiv_symm_apply_fst (n : ℕ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ((euclideanHalfSpaceBoundaryNormalEquiv n).symm y).1 =
      euclideanHalfSpaceBoundaryProj n y := by
  ext i
  rw [euclideanHalfSpaceBoundaryProj_apply]
  symm
  calc
    y i.succ = euclideanHalfSpaceBoundaryNormalEquiv n
        ((euclideanHalfSpaceBoundaryNormalEquiv n).symm y) i.succ :=
      congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z i.succ)
        ((euclideanHalfSpaceBoundaryNormalEquiv n).apply_symm_apply y).symm
    _ = ((euclideanHalfSpaceBoundaryNormalEquiv n).symm y).1 i :=
      euclideanHalfSpaceBoundaryNormalEquiv_apply_succ ..

/-- The normal component of the inverse boundary-normal equivalence is coordinate zero. -/
@[simp]
theorem euclideanHalfSpaceBoundaryNormalEquiv_symm_apply_snd (n : ℕ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ((euclideanHalfSpaceBoundaryNormalEquiv n).symm y).2 = y 0 := by
  symm
  calc
    y 0 = euclideanHalfSpaceBoundaryNormalEquiv n
        ((euclideanHalfSpaceBoundaryNormalEquiv n).symm y) 0 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z 0)
        ((euclideanHalfSpaceBoundaryNormalEquiv n).apply_symm_apply y).symm
    _ = ((euclideanHalfSpaceBoundaryNormalEquiv n).symm y).2 :=
      euclideanHalfSpaceBoundaryNormalEquiv_apply_zero ..

/-- The boundary coordinates of `euclideanHalfSpaceBoundaryNormalEquiv n (x, t)` are `x`. -/
@[simp]
theorem euclideanHalfSpaceBoundaryProj_euclideanHalfSpaceBoundaryNormalEquiv (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    euclideanHalfSpaceBoundaryProj n (euclideanHalfSpaceBoundaryNormalEquiv n (x, t)) = x := by
  rw [← euclideanHalfSpaceBoundaryNormalEquiv_symm_apply_fst,
    ContinuousLinearEquiv.symm_apply_apply]

/-- A point is recovered from its boundary coordinates and its normal coordinate. -/
@[simp]
theorem euclideanHalfSpaceBoundaryNormalEquiv_euclideanHalfSpaceBoundaryProj (n : ℕ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    euclideanHalfSpaceBoundaryNormalEquiv n (euclideanHalfSpaceBoundaryProj n y, y 0) = y := by
  rw [← euclideanHalfSpaceBoundaryNormalEquiv_symm_apply_fst,
    ← euclideanHalfSpaceBoundaryNormalEquiv_symm_apply_snd, Prod.mk.eta,
    ContinuousLinearEquiv.apply_symm_apply]

@[simp]
theorem euclideanHalfSpaceBoundaryProj_param {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanHalfSpaceBoundaryProj n (euclideanHalfSpaceBoundaryParam n x) = x := by
  ext i
  simp

@[simp]
theorem euclideanHalfSpaceBoundaryParam_proj {n : ℕ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ euclideanHalfSpaceBoundary n) :
    euclideanHalfSpaceBoundaryParam n (euclideanHalfSpaceBoundaryProj n x) = x := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa using hx.symm
  · simp

@[simp]
theorem euclideanHalfSpaceBoundaryParam_proj_eq_iff {n : ℕ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    euclideanHalfSpaceBoundaryParam n (euclideanHalfSpaceBoundaryProj n x) = x ↔
      x ∈ euclideanHalfSpaceBoundary n := by
  constructor
  · intro h
    rw [← h]
    simp
  · exact euclideanHalfSpaceBoundaryParam_proj

theorem euclideanHalfSpaceBoundaryParam_injective (n : ℕ) :
    Function.Injective (euclideanHalfSpaceBoundaryParam n) :=
  fun _ _ h ↦ by simpa using congrArg (euclideanHalfSpaceBoundaryProj n) h

@[simp]
theorem range_euclideanHalfSpaceBoundaryParam (n : ℕ) :
    range (euclideanHalfSpaceBoundaryParam n) = euclideanHalfSpaceBoundary n := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    simp
  · intro hx
    exact ⟨euclideanHalfSpaceBoundaryProj n x,
      euclideanHalfSpaceBoundaryParam_proj hx⟩

/-- The coordinate hyperplane is the frontier of Mathlib's Euclidean half-space model. -/
theorem euclideanHalfSpaceBoundary_eq_frontier (n : ℕ) :
    (euclideanHalfSpaceBoundary n : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      frontier (range (modelWithCornersEuclideanHalfSpace (n + 1))) := by
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  ext x
  simp [eq_comm]

/-- Inserting `0` at coordinate `0` of `Fin n → ℝ` corresponds under
`(EuclideanSpace.equiv _ ℝ).symm` to `euclideanHalfSpaceBoundaryParam n`. -/
theorem euclideanSpace_equiv_symm_finCons_zero (n : ℕ) (y : Fin n → ℝ) :
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (Fin.cons 0 y) =
      euclideanHalfSpaceBoundaryParam n ((EuclideanSpace.equiv (Fin n) ℝ).symm y) := by
  ext k
  refine Fin.cases ?_ (fun j ↦ ?_) k <;>
    simp [euclideanHalfSpaceBoundaryParam_apply_zero, euclideanHalfSpaceBoundaryParam_apply_succ]

/-- The preimage of `range (𝓡∂ (n + 1))` under `(EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm` is
the coordinate half-space `{x | 0 ≤ x 0}`. -/
theorem preimage_euclideanSpace_equiv_symm_range_modelWithCornersEuclideanHalfSpace (n : ℕ) :
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm ⁻¹' range (𝓡∂ (n + 1)) =
      {x : Fin (n + 1) → ℝ | 0 ≤ x 0} := by
  ext x
  simp [range_modelWithCornersEuclideanHalfSpace]

/-- The half-space model `𝓡∂ (n + 1)` sends a point to the frontier of its range exactly when the
zeroth coordinate of the point vanishes. -/
theorem modelWithCornersEuclideanHalfSpace_mem_frontier_range_iff {n : ℕ}
    (z : EuclideanHalfSpace (n + 1)) :
    (𝓡∂ (n + 1)) z ∈ frontier (range (𝓡∂ (n + 1))) ↔ z.val 0 = 0 := by
  rw [frontier_range_modelWithCornersEuclideanHalfSpace, modelWithCornersEuclideanHalfSpace_toFun]
  exact eq_comm

/-- The product of two half-space models sends a pair of half-space points to the pair of their
coordinates. -/
theorem modelWithCornersEuclideanHalfSpace_prod_apply {m n : ℕ} [NeZero m] [NeZero n]
    (z : ModelProd (EuclideanHalfSpace m) (EuclideanHalfSpace n)) :
    ((𝓡∂ m).prod (𝓡∂ n)) z = (z.1.val, z.2.val) := by
  rw [modelWithCorners_prod_coe]
  exact Prod.ext (by rw [Prod.map_fst, modelWithCornersEuclideanHalfSpace_apply])
    (by rw [Prod.map_snd, modelWithCornersEuclideanHalfSpace_apply])

/-- **The half-space model is not boundaryless.** The range of `𝓡∂ n`, `n ≠ 0`, is the closed
half-space `{y | 0 ≤ y 0}`, which misses the points with negative zeroth coordinate; for `n = 1` it
is the half-line `[0, ∞)` of `ℝ¹`. -/
theorem not_boundaryless_modelWithCornersEuclideanHalfSpace (n : ℕ) [NeZero n] :
    ¬(𝓡∂ n).Boundaryless := by
  intro h
  have hmem : EuclideanSpace.single (0 : Fin n) (-1 : ℝ) ∈ range (𝓡∂ n) := by
    rw [h.range_eq_univ]
    exact mem_univ _
  rw [range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq] at hmem
  norm_num at hmem

namespace EuclideanHalfSpace

variable {n : ℕ}

/-- Parametrize the boundary of the `(n + 1)`-dimensional Euclidean half-space by inserting a
zero as the zeroth coordinate. -/
noncomputable def boundaryParam (n : ℕ) :
    EuclideanSpace ℝ (Fin n) → EuclideanHalfSpace (n + 1) :=
  fun x ↦ ⟨euclideanHalfSpaceBoundaryParam n x, by simp⟩

/-- Delete the zeroth coordinate of a point of the `(n + 1)`-dimensional Euclidean half-space. -/
noncomputable def boundaryProj (n : ℕ) :
    EuclideanHalfSpace (n + 1) → EuclideanSpace ℝ (Fin n) :=
  fun y ↦ euclideanHalfSpaceBoundaryProj n y.val

/-- The parametrized boundary point, read in the ambient Euclidean space. -/
@[simp]
theorem boundaryParam_coe (x : EuclideanSpace ℝ (Fin n)) :
    (boundaryParam n x).val = euclideanHalfSpaceBoundaryParam n x := (rfl)

/-- The boundary projection agrees with the ambient linear projection. -/
@[simp]
theorem boundaryProj_coe (y : EuclideanHalfSpace (n + 1)) :
    boundaryProj n y = euclideanHalfSpaceBoundaryProj n y.val := (rfl)

/-- The coordinates of the boundary projection are the positive-index coordinates. -/
theorem boundaryProj_apply (y : EuclideanHalfSpace (n + 1)) (i : Fin n) :
    boundaryProj n y i = y.val i.succ := by
  rw [boundaryProj_coe, euclideanHalfSpaceBoundaryProj_apply]

/-- Deleting the zeroth coordinate undoes the boundary parametrization. -/
theorem boundaryProj_boundaryParam (x : EuclideanSpace ℝ (Fin n)) :
    boundaryProj n (boundaryParam n x) = x := by
  rw [boundaryProj_coe, boundaryParam_coe, euclideanHalfSpaceBoundaryProj_param]

/-- On the boundary of the half-space, deleting and reinserting the zeroth coordinate is the
identity. -/
@[simp]
theorem boundaryParam_boundaryProj {y : EuclideanHalfSpace (n + 1)} (hy : y.val 0 = 0) :
    boundaryParam n (euclideanHalfSpaceBoundaryProj n y.val) = y :=
  Subtype.ext (euclideanHalfSpaceBoundaryParam_proj (mem_euclideanHalfSpaceBoundary.2 hy))

/-- The boundary parametrization is continuous. -/
theorem continuous_boundaryParam : Continuous (boundaryParam n) :=
  (euclideanHalfSpaceBoundaryParam n).continuous.subtype_mk _

/-- The boundary projection is continuous. -/
theorem continuous_boundaryProj : Continuous (boundaryProj n) :=
  (euclideanHalfSpaceBoundaryProj n).continuous.comp continuous_subtypeVal

/-- The inverse of the model map `𝓡∂ (n + 1)` sends the parametrized coordinate hyperplane to the
boundary parametrization. -/
@[simp]
theorem modelWithCornersEuclideanHalfSpace_symm_boundaryParam
    (x : EuclideanSpace ℝ (Fin n)) :
    (𝓡∂ (n + 1)).symm (euclideanHalfSpaceBoundaryParam n x) = boundaryParam n x := by
  refine Subtype.ext ?_
  rw [modelWithCornersEuclideanHalfSpace_symm_apply]
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- The coordinate hyperplane lies in the range of the half-space model. -/
theorem boundaryParam_mem_range (x : EuclideanSpace ℝ (Fin n)) :
    euclideanHalfSpaceBoundaryParam n x ∈ range (𝓡∂ (n + 1)) := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  simp

section SelfMap

variable {m : ℕ} [NeZero m] {k : WithTop ℕ∞}

/-- A self-map of the half-space is `C^k` when it is `C^k` as a map into the ambient space. -/
private theorem contMDiff_of_contMDiff_val {f : EuclideanHalfSpace m → EuclideanHalfSpace m}
    (hf : ContMDiff (𝓡∂ m) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) k fun x ↦ (𝓡∂ m) (f x)) :
    ContMDiff (𝓡∂ m) (𝓡∂ m) k f :=
  ((𝓡∂ m).contMDiffOn_symm.comp_contMDiff hf fun x ↦ mem_range_self (f x)).congr fun x ↦
    ((𝓡∂ m).left_inv (f x)).symm

end SelfMap

section Scaling

variable {m : ℕ} [NeZero m] {k : WithTop ℕ∞} {ε : ℝ}

/-- The half-space is closed under multiplication by a positive scalar. -/
private theorem smul_val_zero_nonneg (hε : 0 < ε) (x : EuclideanHalfSpace m) :
    0 ≤ (ε • x.val) 0 := by
  simpa using mul_nonneg hε.le x.property

/-- Multiplication by `ε` on the half-space model, the map underlying `smulDiffeomorph`. -/
private noncomputable def smulMap (hε : 0 < ε) (x : EuclideanHalfSpace m) :
    EuclideanHalfSpace m :=
  ⟨ε • x.val, smul_val_zero_nonneg hε x⟩

private theorem smulMap_val (hε : 0 < ε) (x : EuclideanHalfSpace m) :
    (smulMap hε x).val = ε • x.val := rfl

private theorem contMDiff_smulMap (hε : 0 < ε) :
    ContMDiff (𝓡∂ m) (𝓡∂ m) k (smulMap (m := m) hε) :=
  contMDiff_of_contMDiff_val <|
    ((contDiff_const_smul ε).contMDiff.comp (𝓡∂ m).contMDiff).congr fun x ↦ by
      simp only [comp_apply, modelWithCornersEuclideanHalfSpace_apply, smulMap_val]

variable (m k) in
/-- **Scaling the half-space model.** Multiplication by a positive scalar `ε` is a `C^k`
diffeomorphism of the Euclidean half-space, with inverse multiplication by `ε⁻¹`. -/
noncomputable def smulDiffeomorph (hε : 0 < ε) :
    EuclideanHalfSpace m ≃ₘ^k⟮𝓡∂ m, 𝓡∂ m⟯ EuclideanHalfSpace m where
  toFun := smulMap hε
  invFun := smulMap (inv_pos.2 hε)
  left_inv x := Subtype.ext (inv_smul_smul₀ hε.ne' x.val)
  right_inv x := Subtype.ext (smul_inv_smul₀ hε.ne' x.val)
  contMDiff_toFun := contMDiff_smulMap hε
  contMDiff_invFun := contMDiff_smulMap (inv_pos.2 hε)

/-- The scaling diffeomorphism multiplies the underlying vector by `ε`. -/
@[simp]
theorem coe_smulDiffeomorph_apply (hε : 0 < ε) (x : EuclideanHalfSpace m) :
    (smulDiffeomorph m k hε x).val = ε • x.val := (rfl)

/-- The inverse of the scaling diffeomorphism multiplies the underlying vector by `ε⁻¹`. -/
theorem coe_smulDiffeomorph_symm_apply (hε : 0 < ε) (x : EuclideanHalfSpace m) :
    ((smulDiffeomorph m k hε).symm x).val = ε⁻¹ • x.val := (rfl)

/-- The inverse of scaling by `ε` is scaling by `ε⁻¹`. -/
@[simp]
theorem smulDiffeomorph_symm (hε : 0 < ε) :
    (smulDiffeomorph m k hε).symm = smulDiffeomorph m k (inv_pos.2 hε) :=
  Diffeomorph.ext fun _ ↦ rfl

variable (m k) in
/-- Scaling by `1` is the identity. -/
@[simp]
theorem smulDiffeomorph_one : smulDiffeomorph m k one_pos = Diffeomorph.refl (𝓡∂ m) _ k :=
  Diffeomorph.ext fun x ↦ Subtype.ext (one_smul ℝ x.val)

/-- Scaling by `δ` and then by `ε` is scaling by `ε * δ`. -/
@[simp]
theorem smulDiffeomorph_trans {δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (smulDiffeomorph m k hδ).trans (smulDiffeomorph m k hε) =
      smulDiffeomorph m k (mul_pos hε hδ) :=
  Diffeomorph.ext fun x ↦ Subtype.ext (smul_smul ε δ x.val)

end Scaling

section Translation

variable {m : ℕ} [NeZero m] {k : WithTop ℕ∞} {v w : EuclideanSpace ℝ (Fin m)}

/-- Translation by `w` on the half-space model, the map underlying `translateDiffeomorph`. -/
private noncomputable def translateMap (hw : w 0 = 0) (x : EuclideanHalfSpace m) :
    EuclideanHalfSpace m :=
  ⟨x.val + w, by simpa [hw] using x.property⟩

private theorem translateMap_val (hw : w 0 = 0) (x : EuclideanHalfSpace m) :
    (translateMap hw x).val = x.val + w := rfl

private theorem contMDiff_translateMap (hw : w 0 = 0) :
    ContMDiff (𝓡∂ m) (𝓡∂ m) k (translateMap hw) :=
  contMDiff_of_contMDiff_val <|
    ((contDiff_id.add (contDiff_const (c := w))).contMDiff.comp (𝓡∂ m).contMDiff).congr fun x ↦ by
      simp only [comp_apply, modelWithCornersEuclideanHalfSpace_apply, translateMap_val, id_eq]

private theorem neg_apply_zero (hw : w 0 = 0) : (-w) 0 = 0 := by simp [hw]

variable (k) in
/-- **Translating the half-space model parallel to its boundary.** Translation by a vector `w` whose
zeroth coordinate vanishes is a `C^k` diffeomorphism of the Euclidean half-space, with inverse
translation by `-w`. -/
noncomputable def translateDiffeomorph (hw : w 0 = 0) :
    EuclideanHalfSpace m ≃ₘ^k⟮𝓡∂ m, 𝓡∂ m⟯ EuclideanHalfSpace m where
  toFun := translateMap hw
  invFun := translateMap (neg_apply_zero hw)
  left_inv x := Subtype.ext (add_neg_cancel_right x.val w)
  right_inv x := Subtype.ext (neg_add_cancel_right x.val w)
  contMDiff_toFun := contMDiff_translateMap hw
  contMDiff_invFun := contMDiff_translateMap (neg_apply_zero hw)

/-- The translation diffeomorphism adds `w` to the underlying vector. -/
@[simp]
theorem coe_translateDiffeomorph_apply (hw : w 0 = 0) (x : EuclideanHalfSpace m) :
    (translateDiffeomorph k hw x).val = x.val + w := (rfl)

/-- The inverse of translation by `w` is translation by `-w`. -/
@[simp]
theorem translateDiffeomorph_symm (hw : w 0 = 0) :
    (translateDiffeomorph k hw).symm =
      translateDiffeomorph k (w := -w) (by rw [PiLp.neg_apply, hw, neg_zero]) :=
  Diffeomorph.ext fun _ ↦ rfl

variable (m k) in
/-- Translation by `0` is the identity. -/
@[simp]
theorem translateDiffeomorph_zero :
    translateDiffeomorph k (w := (0 : EuclideanSpace ℝ (Fin m))) (by rw [PiLp.zero_apply]) =
      Diffeomorph.refl (𝓡∂ m) _ k :=
  Diffeomorph.ext fun x ↦ Subtype.ext (add_zero x.val)

/-- Translation by `v` and then by `w` is translation by `v + w`. -/
@[simp]
theorem translateDiffeomorph_trans (hv : v 0 = 0) (hw : w 0 = 0) :
    (translateDiffeomorph k hv).trans (translateDiffeomorph k hw) =
      translateDiffeomorph k (w := v + w) (by rw [PiLp.add_apply, hv, hw, add_zero]) :=
  Diffeomorph.ext fun x ↦ Subtype.ext (add_assoc x.val v w)

end Translation

end EuclideanHalfSpace

/-- The boundary of the Euclidean half-space, viewed as a manifold over itself, is the coordinate
hyperplane where the zeroth coordinate vanishes. -/
@[simp]
theorem boundary_euclideanHalfSpace (n : ℕ) :
    (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1)) = {y | y.val 0 = 0} := by
  ext y
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [extChartAt, chartAt_self_eq, eq_comm]

namespace EuclideanHalfSpace

/-- A boundary point of the half-space has vanishing zeroth coordinate. -/
@[simp]
theorem coe_boundary_apply_zero {n : ℕ}
    (q : (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1))) : q.val.val 0 = 0 :=
  (boundary_euclideanHalfSpace n).subset q.property

/-- The boundary parametrization takes values in the boundary of the half-space. -/
theorem boundaryParam_mem_boundary (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    boundaryParam n y ∈ (𝓡∂ (n + 1)).boundary (EuclideanHalfSpace (n + 1)) := by
  simp

end EuclideanHalfSpace

end TauCeti

namespace EuclideanHalfSpace

section Reindexing

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Reindexing a Euclidean half-space along an equality of dimensions, as a homeomorphism. -/
noncomputable def congrHomeomorph (h : m = n) : EuclideanHalfSpace m ≃ₜ EuclideanHalfSpace n :=
  h ▸ Homeomorph.refl _

/-- Reindexing along an equality of dimensions moves the coordinates along `Fin.cast`. -/
@[simp]
theorem congrHomeomorph_apply_val (h : m = n) (x : EuclideanHalfSpace m) (i : Fin n) :
    (congrHomeomorph h x).val i = x.val (Fin.cast h.symm i) := by
  subst h
  rfl

/-- Reindexing along `rfl` is the identity. -/
@[simp]
theorem congrHomeomorph_rfl : congrHomeomorph (rfl : m = m) = Homeomorph.refl _ := by
  ext x i
  simp

/-- The inverse of reindexing along `h` is reindexing along `h.symm`. -/
@[simp]
theorem congrHomeomorph_symm (h : m = n) : (congrHomeomorph h).symm = congrHomeomorph h.symm := by
  subst h
  simp

variable (k : WithTop ℕ∞)

/-- Reindexing a Euclidean half-space along an equality of dimensions, as a `C^k`
diffeomorphism.

The body is exposed so that its underlying homeomorphism is `congrHomeomorph h` by definition:
charted spaces transported along `congrHomeomorph h` and their `IsManifold` instances, transported
along `congrDiffeomorph k h`, then agree as instances. -/
@[expose] noncomputable def congrDiffeomorph (h : m = n) :
    EuclideanHalfSpace m ≃ₘ^k⟮𝓡∂ m, 𝓡∂ n⟯ EuclideanHalfSpace n where
  toEquiv := (congrHomeomorph h).toEquiv
  -- Along `rfl`, reindexing is the identity (`congrHomeomorph_rfl`).
  contMDiff_toFun := by
    subst h
    simpa using contMDiff_id
  contMDiff_invFun := by
    subst h
    simpa using contMDiff_id

/-- The reindexing diffeomorphism is the reindexing homeomorphism. -/
@[simp]
theorem toHomeomorph_congrDiffeomorph (h : m = n) :
    (congrDiffeomorph k h).toHomeomorph = congrHomeomorph h :=
  Homeomorph.ext fun _ ↦ rfl

/-- The reindexing diffeomorphism is the reindexing homeomorphism, as a function. -/
@[simp]
theorem coe_congrDiffeomorph (h : m = n) : ⇑(congrDiffeomorph k h) = congrHomeomorph h :=
  (rfl)

/-- Reindexing along `rfl` is the identity diffeomorphism. -/
@[simp]
theorem congrDiffeomorph_rfl : congrDiffeomorph k (rfl : m = m) = Diffeomorph.refl (𝓡∂ m) _ k :=
  Diffeomorph.ext fun x ↦ by simp

/-- The inverse of reindexing along `h` is reindexing along `h.symm`. -/
@[simp]
theorem congrDiffeomorph_symm (h : m = n) :
    (congrDiffeomorph k h).symm = congrDiffeomorph k h.symm := by
  subst h
  exact Diffeomorph.ext fun x ↦ by simp [← Diffeomorph.coe_toHomeomorph]

end Reindexing

end EuclideanHalfSpace

namespace ContinuousLinearMap

open Filter Topology in
/-- A continuous linear functional on `ℝᵏ` which vanishes at a point `p` of the boundary hyperplane
of the half-space `{y | y 0 ≥ 0}`, and which near `p` within the half-space is positive off the
hyperplane, is a positive multiple of the boundary coordinate `u ↦ u 0`. -/
theorem exists_pos_eq_mul_apply_zero_of_eventually_pos {k : ℕ} [NeZero k]
    (ν : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) {p : EuclideanSpace ℝ (Fin k)} (hp : p 0 = 0)
    (hνp : ν p = 0) (hpos : ∀ᶠ u in 𝓝[{y | 0 ≤ y 0}] p, 0 < u 0 → 0 < ν u) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, ν u = c * u 0 := by
  -- Every direction into the half-space is followed for a short positive time where the
  -- hypothesis holds.
  have key : ∀ v : EuclideanSpace ℝ (Fin k), 0 ≤ v 0 →
      ∃ t : ℝ, 0 < t ∧ (0 < (p + t • v) 0 → 0 < ν (p + t • v)) := by
    intro v hv
    have hlim : Tendsto (fun t : ℝ => p + t • v) (𝓝[>] 0) (𝓝[{y | 0 ≤ y 0}] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous fun t : ℝ => p + t • v := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp only [PiLp.add_apply, PiLp.smul_apply, hp, smul_eq_mul, zero_add]
        positivity
    obtain ⟨t, ht, ht'⟩ := ((hlim.eventually hpos).and self_mem_nhdsWithin).exists
    exact ⟨t, ht', ht⟩
  have hshift : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin k)), ν (p + t • v) = t * ν v := by
    intro t v
    rw [map_add, map_smul, hνp, zero_add, smul_eq_mul]
  -- The functional is positive on the open half-space.
  have hν_pos : ∀ v : EuclideanSpace ℝ (Fin k), 0 < v 0 → 0 < ν v := by
    intro v hv
    obtain ⟨t, ht, htp⟩ := key v hv.le
    have := htp (by simp [hp, hv, ht])
    rw [hshift] at this
    exact pos_of_mul_pos_right this ht.le
  set e₀ : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single 0 1
  have he₀ : e₀ 0 = 1 := by simp [e₀]
  have hc : 0 < ν e₀ := hν_pos e₀ (by rw [he₀]; exact zero_lt_one)
  have hν_nonneg : ∀ v : EuclideanSpace ℝ (Fin k), 0 ≤ v 0 → 0 ≤ ν v := by
    intro v hv
    rcases hv.lt_or_eq with hv | hv
    · exact (hν_pos v hv).le
    · by_contra hneg
      push Not at hneg
      -- Move `v` slightly into the open half-space, to where `ν` would vanish.
      have hδ : 0 < -ν v / ν e₀ := div_pos (neg_pos.2 hneg) hc
      have := hν_pos (v + (-ν v / ν e₀) • e₀) (by simp [he₀, ← hv, hδ])
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hc.ne'] at this
      simp at this
  exact ⟨ν e₀, hc, Module.Dual.apply_eq_mul_apply_of_nonneg
    (EuclideanSpace.projₗ (𝕜 := ℝ) 0) (ν : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ) he₀ hν_nonneg⟩

end ContinuousLinearMap

/-- The half-space is Hausdorff, as a subspace of `EuclideanSpace ℝ (Fin n)`. -/
instance EuclideanHalfSpace.instT2Space {n : ℕ} [NeZero n] : T2Space (EuclideanHalfSpace n) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})

/-- A half-space of positive dimension has no isolated points, as a manifold modelled on itself
(`ModelWithCorners.perfectSpace`). -/
instance EuclideanHalfSpace.instPerfectSpace {n : ℕ} [NeZero n] :
    PerfectSpace (EuclideanHalfSpace n) :=
  ModelWithCorners.perfectSpace (𝓡∂ n) (EuclideanHalfSpace n)
