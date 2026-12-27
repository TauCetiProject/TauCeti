/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import TauCeti.Algebra.Group.Pi.Sum
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Ball
public import TauCeti.Data.Fin.Sum
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Form
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.Basic
public import TauCeti.Topology.Algebra.Projectivization
import TauCeti.Analysis.Normed.Lp.PiLp.Topology
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulVec

/-!
# The projective model of the complex ball

Let `⟨z, w⟩ = star z ⬝ᵥ J *ᵥ w`, with `J = diag(1, -1, …, -1)`, be the form of signature `(1, q)` on
`V = Fin 1 ⊕ q → 𝕜`, over `𝕜 = ℝ` or `ℂ`. The **projective ball** is the set of positive lines
`{[z] | ⟨z, z⟩ > 0}` in the projective space `ℙ 𝕜 V`. It is the projective model of (real or
complex) hyperbolic space, on which the unitary group `U(1, q)` acts by projective transformations.

A nonnegative line is not contained in the hyperplane `z₀ = 0`, on which the form is negative
definite. So it is spanned by a unique vector `(1, w)`, and `⟨(1, w), (1, w)⟩ = 1 - ‖w‖²`. The map
`w ↦ [1 : w]` therefore identifies the open unit ball `B` of `EuclideanSpace 𝕜 q` with the
projective ball, the closed ball with the set of nonnegative lines, and the unit sphere with the set
of null lines. It is the inverse of the affine chart `z₀ ≠ 0` of projective space, hence an open
embedding, and it carries the fractional linear map `Matrix.GeneralLinearGroup.ballMap g` to the
projective transformation `[z] ↦ [g z]`.

For `q = Fin n`, the coordinates `Fin 1 ⊕ Fin n` of `V` are listed as `Fin (n + 1)` with the
positive coordinate first, and `w ↦ [1 : w]` becomes the inverse of the standard affine chart of
index `0` of `ℙ 𝕜 (Fin (n + 1) → 𝕜)`. So the smooth structure (for `𝕜 = ℂ`, the complex structure)
that the projective ball inherits from `B` is that of an open subset of projective space.

## Main definitions

* `TauCeti.projectiveBall`, `TauCeti.projectiveClosedBall`, `TauCeti.projectiveSphere`: the sets of
  positive, nonnegative and null lines.
* `TauCeti.euclideanToProjective`: the map `w ↦ [1 : w]`, as an open partial homeomorphism from
  `EuclideanSpace 𝕜 q` onto the affine open `z₀ ≠ 0` of `ℙ 𝕜 (Fin 1 ⊕ q → 𝕜)`.
* `TauCeti.ballHomeomorphProjectiveBall` and
  `TauCeti.closedBallHomeomorphProjectiveClosedBall`: its restrictions to the open and closed unit
  balls.
* `TauCeti.ballOfPositive`: the point `z' / z₀` of the ball given by a positive vector
  `z = (z₀, z')`.

## Main results

* `TauCeti.smul_sumElim_one_ballOfPositive` and `TauCeti.exists_ball_smul_sumElim_one_eq`: a
  positive vector is a multiple of the lift `(1, w)` of a point `w` of the ball.
* `TauCeti.ballHomeomorphProjectiveBall_ballOfPositive` and `TauCeti.ballOfPositive_eq_iff`: the
  point of the ball given by `z` corresponds to the line `[z]`, and it is the only point `w` such
  that `z` is a nonzero multiple of `(1, w)`.
* `TauCeti.ballOfPositive_mulVec`: the point of the ball given by `g z` is the image under the class
  of `g` in `PU(1, q)` of the point given by `z`.
* `TauCeti.re_indefiniteForm_self_neg_of_apply_eq_zero`: a nonzero vector orthogonal to a positive
  vector is negative.
* `TauCeti.isOpenEmbedding_euclideanToProjective`: `w ↦ [1 : w]` is an open embedding.
* `TauCeti.euclideanToProjective_image_ball`, `TauCeti.euclideanToProjective_image_closedBall` and
  `TauCeti.euclideanToProjective_image_sphere`: the images of the balls and of the sphere.
* `TauCeti.closure_projectiveBall` and `TauCeti.frontier_projectiveBall`: the closure and the
  boundary of the projective ball are the sets of nonnegative and of null lines.
* `TauCeti.toLin_smul_euclideanToProjective`: `g • [1 : w] = [1 : ballMap g w]`.
* `TauCeti.toLin_smul_mem_projectiveBall_iff`: `U(1, q)` preserves the projective ball (likewise its
  closure and its boundary).
* `TauCeti.toLin_smul_ballHomeomorphProjectiveBall` and
  `TauCeti.toLin_smul_closedBallHomeomorphProjectiveClosedBall`: the homeomorphisms with the
  projective models are `U(1, q)`-equivariant.
* `TauCeti.reindex_euclideanToProjective`: for `q = Fin n`, the map `w ↦ [1 : w]` is the inverse of
  the standard affine chart of index `0`.
* `TauCeti.contMDiff_reindex_euclideanToProjective` and
  `TauCeti.contMDiffOn_euclideanToProjective_symm_reindex_symm`: it and its inverse are analytic for
  the standard atlas of projective space.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
* G. Baldi and E. Ullmo, *Special subvarieties of non-arithmetic ball quotients and Hodge theory*,
  Ann. of Math. 197 (2023), Section 2.
-/

public section

open LieAlgebra.Orthogonal Matrix Metric Projectivization Set
open scoped LinearAlgebra.Projectivization Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*}

/-! ### Positive, nonnegative and null lines -/

section Sets

variable [Fintype q] [DecidableEq q]

variable (𝕜 q) in
/-- The **projective ball**: the lines `[z]` in `Fin 1 ⊕ q → 𝕜` which are positive for the form of
signature `(1, q)`, that is `⟨z, z⟩ > 0`. -/
def projectiveBall : Set (ℙ 𝕜 (Fin 1 ⊕ q → 𝕜)) :=
  {x | 0 < RCLike.re (star x.rep ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ x.rep)}

variable (𝕜 q) in
/-- The closed projective ball: the lines `[z]` in `Fin 1 ⊕ q → 𝕜` with `⟨z, z⟩ ≥ 0` for the form of
signature `(1, q)`. -/
def projectiveClosedBall : Set (ℙ 𝕜 (Fin 1 ⊕ q → 𝕜)) :=
  {x | 0 ≤ RCLike.re (star x.rep ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ x.rep)}

variable (𝕜 q) in
/-- The boundary of the projective ball: the null lines `[z]` in `Fin 1 ⊕ q → 𝕜`, with
`⟨z, z⟩ = 0`, for the form of signature `(1, q)`. These are the isotropic points of the form. -/
def projectiveSphere : Set (ℙ 𝕜 (Fin 1 ⊕ q → 𝕜)) :=
  (indefiniteDiagonal (Fin 1) q 𝕜).isotropicPoints (starRingEnd 𝕜)

variable (𝕜 q) in
/-- The boundary of the projective ball is the set of isotropic points of the form of signature
`(1, q)`. -/
theorem projectiveSphere_eq_isotropicPoints :
    projectiveSphere 𝕜 q = (indefiniteDiagonal (Fin 1) q 𝕜).isotropicPoints (starRingEnd 𝕜) :=
  (rfl)

/-- A line is in the projective ball exactly when its representative is positive. For the line
spanned by a given vector, see `TauCeti.mk_mem_projectiveBall_iff`. -/
theorem mem_projectiveBall_iff {x : ℙ 𝕜 (Fin 1 ⊕ q → 𝕜)} :
    x ∈ projectiveBall 𝕜 q ↔
      0 < RCLike.re (star x.rep ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ x.rep) :=
  Iff.rfl

/-- A line is in the closed projective ball exactly when its representative is nonnegative. For the
line spanned by a given vector, see `TauCeti.mk_mem_projectiveClosedBall_iff`. -/
theorem mem_projectiveClosedBall_iff {x : ℙ 𝕜 (Fin 1 ⊕ q → 𝕜)} :
    x ∈ projectiveClosedBall 𝕜 q ↔
      0 ≤ RCLike.re (star x.rep ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ x.rep) :=
  Iff.rfl

/-- The values of the form on the representatives of a line differ by positive factors. -/
private theorem exists_pos_re_rep_eq {z : Fin 1 ⊕ q → 𝕜} (hz : z ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ RCLike.re (star (mk 𝕜 z hz).rep ⬝ᵥ
        indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ (mk 𝕜 z hz).rep) =
      c * RCLike.re (star z ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ z) := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep 𝕜 z hz
  refine ⟨‖(a : 𝕜)‖ ^ 2, by simp, ?_⟩
  simp only [← ha, star_dotProduct_indefiniteDiagonal_mulVec_self, RCLike.ofReal_re,
    Units.smul_def, Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum]
  ring

/-- A line is in the projective ball exactly when a spanning vector is positive. -/
@[simp]
theorem mk_mem_projectiveBall_iff {z : Fin 1 ⊕ q → 𝕜} (hz : z ≠ 0) :
    mk 𝕜 z hz ∈ projectiveBall 𝕜 q ↔
      0 < RCLike.re (star z ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ z) := by
  obtain ⟨c, hc, h⟩ := exists_pos_re_rep_eq hz
  rw [projectiveBall, mem_ofPred_eq, h, mul_pos_iff_of_pos_left hc]

/-- A line is in the closed projective ball exactly when a spanning vector is nonnegative. -/
@[simp]
theorem mk_mem_projectiveClosedBall_iff {z : Fin 1 ⊕ q → 𝕜} (hz : z ≠ 0) :
    mk 𝕜 z hz ∈ projectiveClosedBall 𝕜 q ↔
      0 ≤ RCLike.re (star z ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ z) := by
  obtain ⟨c, hc, h⟩ := exists_pos_re_rep_eq hz
  rw [projectiveClosedBall, mem_ofPred_eq, h, mul_nonneg_iff_of_pos_left hc]

/-- A line is in the boundary of the projective ball exactly when a spanning vector is null. -/
@[simp]
theorem mk_mem_projectiveSphere_iff {z : Fin 1 ⊕ q → 𝕜} (hz : z ≠ 0) :
    mk 𝕜 z hz ∈ projectiveSphere 𝕜 q ↔
      RCLike.re (star z ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ z) = 0 := by
  have h : ⇑(starRingEnd 𝕜) ∘ z = star z := funext fun i ↦ starRingEnd_apply (z i)
  rw [projectiveSphere_eq_isotropicPoints, SetLike.mem_coe, mk_mem_isotropicPoints_iff, h,
    star_dotProduct_indefiniteDiagonal_mulVec_self, RCLike.ofReal_re, RCLike.ofReal_eq_zero]

/-- A line is in the boundary of the projective ball exactly when its representative is null. For
the line spanned by a given vector, see `TauCeti.mk_mem_projectiveSphere_iff`. -/
theorem mem_projectiveSphere_iff {x : ℙ 𝕜 (Fin 1 ⊕ q → 𝕜)} :
    x ∈ projectiveSphere 𝕜 q ↔
      RCLike.re (star x.rep ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ x.rep) = 0 := by
  rw [← mk_mem_projectiveSphere_iff x.rep_ne_zero, mk_rep]

/-- **A nonnegative line lies in the affine chart** `z₀ ≠ 0`: the form is negative definite on the
hyperplane `z₀ = 0`. -/
theorem projectiveClosedBall_subset_affineOpen :
    projectiveClosedBall 𝕜 q ⊆ affineOpen (Sum.inl 0) := by
  intro x hx
  induction x using Projectivization.ind with | h z hz =>
  rw [mk_mem_projectiveClosedBall_iff] at hx
  rw [mk_mem_affineOpen_iff]
  exact fun h0 ↦ hz (eq_zero_of_re_indefiniteDiagonal_nonneg_of_forall_inl_eq_zero hx
    fun i ↦ by rwa [Fin.fin_one_eq_zero i])

theorem projectiveBall_subset_projectiveClosedBall :
    projectiveBall 𝕜 q ⊆ projectiveClosedBall 𝕜 q :=
  fun _ hx ↦ le_of_lt (α := ℝ) hx

theorem projectiveSphere_subset_projectiveClosedBall :
    projectiveSphere 𝕜 q ⊆ projectiveClosedBall 𝕜 q := by
  intro x hx
  induction x using Projectivization.ind with | h z hz =>
  rw [mk_mem_projectiveSphere_iff] at hx
  rw [mk_mem_projectiveClosedBall_iff, hx]

/-- The nonnegative lines that are not positive are the null lines. -/
theorem projectiveClosedBall_sdiff_projectiveBall :
    projectiveClosedBall 𝕜 q \ projectiveBall 𝕜 q = projectiveSphere 𝕜 q := by
  ext x
  induction x using Projectivization.ind with | h z hz =>
  rw [mem_sdiff, mk_mem_projectiveClosedBall_iff, mk_mem_projectiveBall_iff,
    mk_mem_projectiveSphere_iff, not_lt, and_comm, ← le_antisymm_iff]

end Sets

/-! ### The map `w ↦ [1 : w]` -/

variable (𝕜 q) in
/-- The map `w ↦ [1 : w]` from `EuclideanSpace 𝕜 q` to `ℙ 𝕜 (Fin 1 ⊕ q → 𝕜)`, as an open partial
homeomorphism defined everywhere, with target the affine open `z₀ ≠ 0` and inverse
`[z] ↦ (zᵢ / z₀)ᵢ`. It maps the open unit ball onto the projective ball
(`TauCeti.euclideanToProjective_image_ball`). -/
noncomputable def euclideanToProjective :
    OpenPartialHomeomorph (EuclideanSpace 𝕜 q) (ℙ 𝕜 (Fin 1 ⊕ q → 𝕜)) where
  toFun w := mk 𝕜 (Sum.elim 1 w.ofLp) (Sum.elim_one_ne_zero _)
  invFun x := WithLp.toLp 2 fun i ↦ normalizedRep (LinearMap.proj (Sum.inl 0)) x (Sum.inr i)
  source := univ
  target := affineOpen (Sum.inl 0)
  map_source' w _ := by simp
  map_target' _ _ := mem_univ _
  left_inv' w _ := by
    ext i
    simp
  right_inv' x hx := by
    induction x using Projectivization.ind with | h z hz =>
    rw [mk_mem_affineOpen_iff] at hx
    refine (mk_eq_mk_iff' 𝕜 _ _ _ hz).2 ⟨(z (Sum.inl 0))⁻¹, funext fun i ↦ ?_⟩
    rcases i with i | i
    · simp [Fin.fin_one_eq_zero i, hx]
    · simp
  open_source := isOpen_univ
  open_target := isOpen_affineOpen _
  continuousOn_toFun :=
    (continuous_mk (PiLp.continuous_sumElim_ofLp 1) _).continuousOn
  continuousOn_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i ↦ ?_)
    have h : affineOpen (Sum.inl 0) = linearProjectionDomain
        (LinearMap.proj (Sum.inl 0) : (Fin 1 ⊕ q → 𝕜) →ₗ[𝕜] 𝕜) := by
      ext x
      rw [mem_affineOpen_iff, mem_linearProjectionDomain_iff, LinearMap.proj_apply]
    rw [h]
    exact (continuous_apply _).comp_continuousOn (continuousOn_normalizedRep (continuous_apply _))

/-- `euclideanToProjective` sends `w` to the line `[1 : w]`. This is not a simp lemma, so that
`simp` can use the lemmas on `euclideanToProjective` such as
`euclideanToProjective_mem_projectiveBall_iff`. -/
theorem euclideanToProjective_apply (w : EuclideanSpace 𝕜 q) :
    euclideanToProjective 𝕜 q w = mk 𝕜 (Sum.elim (1 : Fin 1 → 𝕜) w.ofLp) (Sum.elim_one_ne_zero _) :=
  (rfl)

/-- The inverse of `euclideanToProjective` reads the coordinates `i ∈ q` of the representative with
`z₀ = 1`. -/
theorem euclideanToProjective_symm_apply (x : ℙ 𝕜 (Fin 1 ⊕ q → 𝕜)) :
    (euclideanToProjective 𝕜 q).symm x =
      WithLp.toLp 2 fun i ↦ normalizedRep (LinearMap.proj (Sum.inl 0)) x (Sum.inr i) :=
  (rfl)

/-- The inverse of `euclideanToProjective` sends `[z]` to the ratios `zᵢ / z₀`. Outside the affine
open `z₀ ≠ 0` both sides are `0`. -/
@[simp]
theorem euclideanToProjective_symm_mk {z : Fin 1 ⊕ q → 𝕜} (hz : z ≠ 0) :
    (euclideanToProjective 𝕜 q).symm (mk 𝕜 z hz) =
      WithLp.toLp 2 fun i ↦ z (Sum.inr i) / z (Sum.inl 0) := by
  rw [euclideanToProjective_symm_apply]
  ext i
  simp [div_eq_inv_mul]

@[simp]
theorem euclideanToProjective_source : (euclideanToProjective 𝕜 q).source = univ :=
  (rfl)

@[simp]
theorem euclideanToProjective_target :
    (euclideanToProjective 𝕜 q).target = affineOpen (Sum.inl 0) :=
  (rfl)

/-- **The map `w ↦ [1 : w]` is an open embedding** of `EuclideanSpace 𝕜 q` in projective space. -/
theorem isOpenEmbedding_euclideanToProjective :
    Topology.IsOpenEmbedding (euclideanToProjective 𝕜 q) :=
  (euclideanToProjective 𝕜 q).isOpenEmbedding euclideanToProjective_source

/-- Points `w` and `w'` are equal when a nonzero multiple of the lift `(1, w)` is a multiple of
`(1, w')`: the lines `[1 : w]` and `[1 : w']` are then equal. -/
theorem eq_of_smul_sumElim_one_eq {w w' : EuclideanSpace 𝕜 q} {a b : 𝕜} (ha : a ≠ 0)
    (h : a • Sum.elim (1 : Fin 1 → 𝕜) w.ofLp = b • Sum.elim (1 : Fin 1 → 𝕜) w'.ofLp) : w = w' := by
  refine isOpenEmbedding_euclideanToProjective.injective ?_
  rw [euclideanToProjective_apply, euclideanToProjective_apply, mk_eq_mk_iff']
  exact ⟨a⁻¹ * b, by rw [mul_smul, ← h, inv_smul_smul₀ ha]⟩

section Ball

variable [Fintype q] [DecidableEq q]

/-- The line `[1 : w]` is positive exactly when `‖w‖ < 1`. -/
@[simp]
theorem euclideanToProjective_mem_projectiveBall_iff {w : EuclideanSpace 𝕜 q} :
    euclideanToProjective 𝕜 q w ∈ projectiveBall 𝕜 q ↔ ‖w‖ < 1 := by
  rw [euclideanToProjective_apply, mk_mem_projectiveBall_iff,
    re_star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_self, sub_pos,
    sq_lt_one_iff₀ (norm_nonneg w)]

/-- The line `[1 : w]` is nonnegative exactly when `‖w‖ ≤ 1`. -/
@[simp]
theorem euclideanToProjective_mem_projectiveClosedBall_iff {w : EuclideanSpace 𝕜 q} :
    euclideanToProjective 𝕜 q w ∈ projectiveClosedBall 𝕜 q ↔ ‖w‖ ≤ 1 := by
  rw [euclideanToProjective_apply, mk_mem_projectiveClosedBall_iff,
    re_star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_self, sub_nonneg,
    sq_le_one_iff₀ (norm_nonneg w)]

/-- The line `[1 : w]` is null exactly when `‖w‖ = 1`. -/
@[simp]
theorem euclideanToProjective_mem_projectiveSphere_iff {w : EuclideanSpace 𝕜 q} :
    euclideanToProjective 𝕜 q w ∈ projectiveSphere 𝕜 q ↔ ‖w‖ = 1 := by
  rw [euclideanToProjective_apply, mk_mem_projectiveSphere_iff,
    re_star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_self, sub_eq_zero, eq_comm,
    pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero]

/-- A set of nonnegative lines is the image of its preimage under `w ↦ [1 : w]`. -/
private theorem image_euclideanToProjective_eq {s : Set (EuclideanSpace 𝕜 q)}
    {t : Set (ℙ 𝕜 (Fin 1 ⊕ q → 𝕜))} (ht : t ⊆ projectiveClosedBall 𝕜 q)
    (h : ∀ w, euclideanToProjective 𝕜 q w ∈ t ↔ w ∈ s) : euclideanToProjective 𝕜 q '' s = t := by
  refine Subset.antisymm (image_subset_iff.2 fun w hw ↦ (h w).2 hw) fun x hx ↦ ?_
  have hx' := (euclideanToProjective 𝕜 q).right_inv (x := x)
    (projectiveClosedBall_subset_affineOpen (ht hx))
  exact ⟨_, (h _).1 (by rwa [hx']), hx'⟩

/-- **The projective ball is the image of the open unit ball** under `w ↦ [1 : w]`. -/
theorem euclideanToProjective_image_ball :
    euclideanToProjective 𝕜 q '' ball 0 1 = projectiveBall 𝕜 q :=
  image_euclideanToProjective_eq projectiveBall_subset_projectiveClosedBall fun _ ↦ by
    rw [euclideanToProjective_mem_projectiveBall_iff, mem_ball_zero_iff]

/-- The set of nonnegative lines is the image of the closed unit ball under `w ↦ [1 : w]`. -/
theorem euclideanToProjective_image_closedBall :
    euclideanToProjective 𝕜 q '' closedBall 0 1 = projectiveClosedBall 𝕜 q :=
  image_euclideanToProjective_eq subset_rfl fun _ ↦ by
    rw [euclideanToProjective_mem_projectiveClosedBall_iff, mem_closedBall_zero_iff]

/-- The set of null lines is the image of the unit sphere under `w ↦ [1 : w]`. -/
theorem euclideanToProjective_image_sphere :
    euclideanToProjective 𝕜 q '' sphere 0 1 = projectiveSphere 𝕜 q :=
  image_euclideanToProjective_eq projectiveSphere_subset_projectiveClosedBall fun _ ↦ by
    rw [euclideanToProjective_mem_projectiveSphere_iff, mem_sphere_zero_iff_norm]

/-- The projective ball is open in projective space. -/
theorem isOpen_projectiveBall : IsOpen (projectiveBall 𝕜 q) :=
  euclideanToProjective_image_ball (𝕜 := 𝕜) (q := q) ▸
    isOpenEmbedding_euclideanToProjective.isOpenMap _ isOpen_ball

/-- The closed projective ball is compact. -/
theorem isCompact_projectiveClosedBall : IsCompact (projectiveClosedBall 𝕜 q) :=
  euclideanToProjective_image_closedBall (𝕜 := 𝕜) (q := q) ▸
    (isCompact_closedBall 0 1).image isOpenEmbedding_euclideanToProjective.continuous

/-- The closure of the projective ball is the set of nonnegative lines. -/
theorem closure_projectiveBall : closure (projectiveBall 𝕜 q) = projectiveClosedBall 𝕜 q := by
  refine (closure_minimal projectiveBall_subset_projectiveClosedBall
    isCompact_projectiveClosedBall.isClosed).antisymm ?_
  rw [← euclideanToProjective_image_closedBall, ← euclideanToProjective_image_ball,
    ← closure_ball _ one_ne_zero]
  exact image_closure_subset_closure_image isOpenEmbedding_euclideanToProjective.continuous

/-- The boundary of the projective ball is the set of null lines. -/
theorem frontier_projectiveBall : frontier (projectiveBall 𝕜 q) = projectiveSphere 𝕜 q := by
  rw [isOpen_projectiveBall.frontier_eq, closure_projectiveBall,
    projectiveClosedBall_sdiff_projectiveBall]

variable (𝕜 q) in
/-- The homeomorphism `w ↦ [1 : w]` from the open unit ball onto the projective ball. -/
noncomputable def ballHomeomorphProjectiveBall :
    ball (0 : EuclideanSpace 𝕜 q) 1 ≃ₜ projectiveBall 𝕜 q :=
  (euclideanToProjective 𝕜 q).homeomorphOfImageSubsetSource (subset_univ _)
    euclideanToProjective_image_ball

@[simp]
theorem coe_ballHomeomorphProjectiveBall_apply (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    (ballHomeomorphProjectiveBall 𝕜 q w : ℙ 𝕜 (Fin 1 ⊕ q → 𝕜)) = euclideanToProjective 𝕜 q w :=
  (rfl)

@[simp]
theorem coe_ballHomeomorphProjectiveBall_symm_apply (x : projectiveBall 𝕜 q) :
    ((ballHomeomorphProjectiveBall 𝕜 q).symm x : EuclideanSpace 𝕜 q) =
      (euclideanToProjective 𝕜 q).symm x :=
  (rfl)

variable (𝕜 q) in
/-- The homeomorphism `w ↦ [1 : w]` from the closed unit ball onto the closed projective ball. -/
noncomputable def closedBallHomeomorphProjectiveClosedBall :
    closedBall (0 : EuclideanSpace 𝕜 q) 1 ≃ₜ projectiveClosedBall 𝕜 q :=
  (euclideanToProjective 𝕜 q).homeomorphOfImageSubsetSource (subset_univ _)
    euclideanToProjective_image_closedBall

@[simp]
theorem coe_closedBallHomeomorphProjectiveClosedBall_apply
    (w : closedBall (0 : EuclideanSpace 𝕜 q) 1) :
    (closedBallHomeomorphProjectiveClosedBall 𝕜 q w : ℙ 𝕜 (Fin 1 ⊕ q → 𝕜)) =
      euclideanToProjective 𝕜 q w :=
  (rfl)

@[simp]
theorem coe_closedBallHomeomorphProjectiveClosedBall_symm_apply (x : projectiveClosedBall 𝕜 q) :
    ((closedBallHomeomorphProjectiveClosedBall 𝕜 q).symm x : EuclideanSpace 𝕜 q) =
      (euclideanToProjective 𝕜 q).symm x :=
  (rfl)

/-! ### The action of `U(1, q)` -/

/-- Elements of `U(1, q)` preserve the value of the form of signature `(1, q)`. -/
private theorem form_toLin_smul (g : TauCeti.Matrix.indefiniteUnitaryGroup (Fin 1) q 𝕜)
    (z : Fin 1 ⊕ q → 𝕜) :
    star (GeneralLinearGroup.toLin (g : GL (Fin 1 ⊕ q) 𝕜) • z) ⬝ᵥ
        indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ (GeneralLinearGroup.toLin (g : GL (Fin 1 ⊕ q) 𝕜) • z) =
      star z ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ z := by
  rw [GeneralLinearGroup.toLin_smul_eq_mulVec,
    mem_unitaryGroupOf_iff_forall_dotProduct.1 g.property z z]

/-- **The fractional linear map is the projective transformation** read through `w ↦ [1 : w]`:
`g • [1 : w] = [1 : ballMap g w]` where the denominator of `ballMap g` does not vanish. -/
theorem toLin_smul_euclideanToProjective {g : GL (Fin 1 ⊕ q) 𝕜} {w : EuclideanSpace 𝕜 q}
    (hw : GeneralLinearGroup.ballMapDenom g w ≠ 0) :
    GeneralLinearGroup.toLin g • euclideanToProjective 𝕜 q w =
      euclideanToProjective 𝕜 q (GeneralLinearGroup.ballMap g w) := by
  rw [euclideanToProjective_apply, euclideanToProjective_apply, smul_mk, mk_eq_mk_iff']
  refine ⟨GeneralLinearGroup.ballMapDenom g w, ?_⟩
  rw [GeneralLinearGroup.sumElim_one_ballMap hw, smul_inv_smul₀ hw,
    GeneralLinearGroup.toLin_smul_eq_mulVec]

/-- Elements of `U(1, q)` preserve the projective ball. -/
@[simp]
theorem toLin_smul_mem_projectiveBall_iff
    (g : TauCeti.Matrix.indefiniteUnitaryGroup (Fin 1) q 𝕜) {x : ℙ 𝕜 (Fin 1 ⊕ q → 𝕜)} :
    GeneralLinearGroup.toLin (g : GL (Fin 1 ⊕ q) 𝕜) • x ∈ projectiveBall 𝕜 q ↔
      x ∈ projectiveBall 𝕜 q := by
  induction x using Projectivization.ind with | h z hz =>
  rw [smul_mk, mk_mem_projectiveBall_iff, mk_mem_projectiveBall_iff, form_toLin_smul]

/-- Elements of `U(1, q)` preserve the closed projective ball. -/
@[simp]
theorem toLin_smul_mem_projectiveClosedBall_iff
    (g : TauCeti.Matrix.indefiniteUnitaryGroup (Fin 1) q 𝕜) {x : ℙ 𝕜 (Fin 1 ⊕ q → 𝕜)} :
    GeneralLinearGroup.toLin (g : GL (Fin 1 ⊕ q) 𝕜) • x ∈ projectiveClosedBall 𝕜 q ↔
      x ∈ projectiveClosedBall 𝕜 q := by
  induction x using Projectivization.ind with | h z hz =>
  rw [smul_mk, mk_mem_projectiveClosedBall_iff, mk_mem_projectiveClosedBall_iff, form_toLin_smul]

/-- Elements of `U(1, q)` preserve the boundary of the projective ball. -/
@[simp]
theorem toLin_smul_mem_projectiveSphere_iff
    (g : TauCeti.Matrix.indefiniteUnitaryGroup (Fin 1) q 𝕜) {x : ℙ 𝕜 (Fin 1 ⊕ q → 𝕜)} :
    GeneralLinearGroup.toLin (g : GL (Fin 1 ⊕ q) 𝕜) • x ∈ projectiveSphere 𝕜 q ↔
      x ∈ projectiveSphere 𝕜 q := by
  induction x using Projectivization.ind with | h z hz =>
  rw [smul_mk, mk_mem_projectiveSphere_iff, mk_mem_projectiveSphere_iff, form_toLin_smul]

/-- **The homeomorphism `w ↦ [1 : w]` is `U(1, q)`-equivariant** on the open ball. -/
theorem toLin_smul_ballHomeomorphProjectiveBall
    (g : TauCeti.Matrix.indefiniteUnitaryGroup (Fin 1) q 𝕜)
    (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    GeneralLinearGroup.toLin (g : GL (Fin 1 ⊕ q) 𝕜) •
        (ballHomeomorphProjectiveBall 𝕜 q w : ℙ 𝕜 (Fin 1 ⊕ q → 𝕜)) =
      ballHomeomorphProjectiveBall 𝕜 q
        (TauCeti.Matrix.indefiniteUnitaryGroup.ballHomeomorph 𝕜 q g w) := by
  simp only [coe_ballHomeomorphProjectiveBall_apply,
    TauCeti.Matrix.indefiniteUnitaryGroup.coe_ballHomeomorph_apply]
  exact toLin_smul_euclideanToProjective (GeneralLinearGroup.ballMapDenom_ne_zero g.property
    (mem_ball_zero_iff.1 w.property).le)

/-- **The homeomorphism `w ↦ [1 : w]` is `U(1, q)`-equivariant** on the closed ball. -/
theorem toLin_smul_closedBallHomeomorphProjectiveClosedBall
    (g : TauCeti.Matrix.indefiniteUnitaryGroup (Fin 1) q 𝕜)
    (w : closedBall (0 : EuclideanSpace 𝕜 q) 1) :
    GeneralLinearGroup.toLin (g : GL (Fin 1 ⊕ q) 𝕜) •
        (closedBallHomeomorphProjectiveClosedBall 𝕜 q w : ℙ 𝕜 (Fin 1 ⊕ q → 𝕜)) =
      closedBallHomeomorphProjectiveClosedBall 𝕜 q
        (TauCeti.Matrix.indefiniteUnitaryGroup.closedBallHomeomorph 𝕜 q g w) := by
  simp only [coe_closedBallHomeomorphProjectiveClosedBall_apply,
    TauCeti.Matrix.indefiniteUnitaryGroup.coe_closedBallHomeomorph_apply]
  exact toLin_smul_euclideanToProjective (GeneralLinearGroup.ballMapDenom_ne_zero g.property
    (mem_closedBall_zero_iff.1 w.property))

end Ball

/-! ### Positive vectors -/

section PositiveVectors

open TauCeti.Matrix

variable [Fintype q] [DecidableEq q]

/-- The coordinate `z₀` of a positive vector `z` does not vanish. -/
theorem apply_inl_ne_zero_of_re_indefiniteForm_self_pos {z : Fin 1 ⊕ q → 𝕜}
    (hz : 0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜 z z)) : z (Sum.inl 0) ≠ 0 := by
  have h : z ≠ 0 := by
    rintro rfl
    simp at hz
  rw [indefiniteForm_apply, ← mk_mem_projectiveBall_iff h] at hz
  exact (mk_mem_affineOpen_iff _ _ h).1
    (projectiveClosedBall_subset_affineOpen (projectiveBall_subset_projectiveClosedBall hz))

/-- **The point of the ball given by a positive vector** `z = (z₀, z')`: the point `z' / z₀`, which
corresponds to the positive line `[z]` under `TauCeti.ballHomeomorphProjectiveBall`. -/
noncomputable def ballOfPositive (z : Fin 1 ⊕ q → 𝕜)
    (hz : 0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜 z z)) : ball (0 : EuclideanSpace 𝕜 q) 1 :=
  (ballHomeomorphProjectiveBall 𝕜 q).symm
    ⟨mk 𝕜 z fun h ↦ apply_inl_ne_zero_of_re_indefiniteForm_self_pos hz (congrFun h _),
      (mk_mem_projectiveBall_iff _).2 (by rwa [← indefiniteForm_apply])⟩

/-- The point of the ball given by a positive vector `z` corresponds to the line `[z]`. -/
@[simp]
theorem ballHomeomorphProjectiveBall_ballOfPositive (z : Fin 1 ⊕ q → 𝕜)
    (hz : 0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜 z z)) :
    ballHomeomorphProjectiveBall 𝕜 q (ballOfPositive z hz) =
      ⟨mk 𝕜 z fun h ↦ apply_inl_ne_zero_of_re_indefiniteForm_self_pos hz (congrFun h _),
        (mk_mem_projectiveBall_iff _).2 (by rwa [← indefiniteForm_apply])⟩ := by
  rw [ballOfPositive, Homeomorph.apply_symm_apply]

/-- The coordinates of the point of the ball given by `z` are the ratios `zᵢ / z₀`. -/
@[simp]
theorem coe_ballOfPositive (z : Fin 1 ⊕ q → 𝕜)
    (hz : 0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜 z z)) :
    (ballOfPositive z hz : EuclideanSpace 𝕜 q) =
      WithLp.toLp 2 fun i ↦ z (Sum.inr i) / z (Sum.inl 0) := by
  rw [ballOfPositive, coe_ballHomeomorphProjectiveBall_symm_apply, euclideanToProjective_symm_mk]

/-- A positive vector `z` is the multiple `z₀ • (1, w)` of the lift of the point `w` of the ball
that it gives. -/
theorem smul_sumElim_one_ballOfPositive (z : Fin 1 ⊕ q → 𝕜)
    (hz : 0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜 z z)) :
    z (Sum.inl 0) • Sum.elim (1 : Fin 1 → 𝕜) (ballOfPositive z hz : EuclideanSpace 𝕜 q).ofLp =
      z := by
  have h0 := apply_inl_ne_zero_of_re_indefiniteForm_self_pos hz
  rw [coe_ballOfPositive, EuclideanSpace.sumElim_one_toLp_div h0, smul_inv_smul₀ h0]

/-- **The characterization of `ballOfPositive`**: the point of the ball given by a positive vector
`z` is `w` exactly when `z` is a nonzero multiple of the lift `(1, w)`. -/
theorem ballOfPositive_eq_iff {z : Fin 1 ⊕ q → 𝕜}
    {hz : 0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜 z z)} {w : ball (0 : EuclideanSpace 𝕜 q) 1} :
    ballOfPositive z hz = w ↔
      ∃ c : 𝕜, c ≠ 0 ∧ z = c • Sum.elim (1 : Fin 1 → 𝕜) (w : EuclideanSpace 𝕜 q).ofLp := by
  have h0 := apply_inl_ne_zero_of_re_indefiniteForm_self_pos hz
  have h := smul_sumElim_one_ballOfPositive z hz
  constructor
  · rintro rfl
    exact ⟨_, h0, h.symm⟩
  · rintro ⟨c, -, hc⟩
    exact Subtype.ext (eq_of_smul_sumElim_one_eq h0 (h.trans hc))

/-- The point of the ball given by the lift `(1, w)` of `w` is `w`. -/
@[simp]
theorem ballOfPositive_sumElim_one (w : ball (0 : EuclideanSpace 𝕜 q) 1)
    (hw : 0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜
      (Sum.elim (1 : Fin 1 → 𝕜) (w : EuclideanSpace 𝕜 q).ofLp)
      (Sum.elim (1 : Fin 1 → 𝕜) (w : EuclideanSpace 𝕜 q).ofLp))) :
    ballOfPositive _ hw = w :=
  ballOfPositive_eq_iff.2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩

/-- Proportional positive vectors give the same point of the ball. The scalar `c` is nonzero because
`c • z` is positive. -/
theorem ballOfPositive_smul {c : 𝕜} {z : Fin 1 ⊕ q → 𝕜}
    (hcz : 0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜 (c • z) (c • z)))
    (hz : 0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜 z z)) :
    ballOfPositive (c • z) hcz = ballOfPositive z hz := by
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hcz
  obtain ⟨a, ha, h⟩ := ballOfPositive_eq_iff.1 (rfl : ballOfPositive z hz = _)
  exact ballOfPositive_eq_iff.2 ⟨c * a, mul_ne_zero hc ha, by rw [mul_smul, ← h]⟩

/-- **Equivariance of `ballOfPositive`**: for `g ∈ U(1, q)`, the point of the ball given by `g z` is
the image under the class of `g` in `PU(1, q)` of the point given by `z`. -/
theorem ballOfPositive_mulVec (g : indefiniteUnitaryGroup (Fin 1) q 𝕜) {z : Fin 1 ⊕ q → 𝕜}
    (hgz : 0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜 ((g : GL (Fin 1 ⊕ q) 𝕜).val *ᵥ z)
      ((g : GL (Fin 1 ⊕ q) 𝕜).val *ᵥ z)))
    (hz : 0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜 z z)) :
    ballOfPositive ((g : GL (Fin 1 ⊕ q) 𝕜).val *ᵥ z) hgz =
      (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) • ballOfPositive z hz := by
  obtain ⟨c, hc, h⟩ := ballOfPositive_eq_iff.1 (rfl : ballOfPositive z hz = _)
  have hd := GeneralLinearGroup.ballMapDenom_ne_zero g.property
    (mem_ball_zero_iff.1 (ballOfPositive z hz).property).le
  refine ballOfPositive_eq_iff.2 ⟨_, mul_ne_zero hc hd, ?_⟩
  rw [ProjectiveIndefiniteUnitaryGroup.coe_mk_smul_ball, GeneralLinearGroup.sumElim_one_ballMap hd,
    mul_smul, smul_inv_smul₀ hd, ← mulVec_smul, ← h]

/-- The point of the ball given by a positive vector depends continuously on the vector. -/
theorem continuous_ballOfPositive :
    Continuous fun z : {z : Fin 1 ⊕ q → 𝕜 // 0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜 z z)} ↦
      ballOfPositive z.val z.property :=
  (ballHomeomorphProjectiveBall 𝕜 q).symm.continuous.comp
    ((continuous_mk continuous_subtypeVal _).subtype_mk _)

/-- A positive vector `z` is the multiple `z₀ • (1, w)` of the lift of a point `w` of the ball. -/
theorem exists_ball_smul_sumElim_one_eq {z : Fin 1 ⊕ q → 𝕜}
    (hz : 0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜 z z)) :
    z (Sum.inl 0) ≠ 0 ∧ ∃ w : ball (0 : EuclideanSpace 𝕜 q) 1,
      z (Sum.inl 0) • Sum.elim (1 : Fin 1 → 𝕜) (w : EuclideanSpace 𝕜 q).ofLp = z :=
  ⟨apply_inl_ne_zero_of_re_indefiniteForm_self_pos hz, _, smul_sumElim_one_ballOfPositive z hz⟩

/-- The lift `(1, w)` of a point of the ball is positive. -/
theorem re_indefiniteForm_sumElim_one_self_pos (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜
      (Sum.elim (1 : Fin 1 → 𝕜) (w : EuclideanSpace 𝕜 q).ofLp)
      (Sum.elim (1 : Fin 1 → 𝕜) (w : EuclideanSpace 𝕜 q).ofLp)) := by
  rw [re_indefiniteForm_self]
  simpa [← EuclideanSpace.norm_sq_eq, sq_lt_one_iff₀] using mem_ball_zero_iff.1 w.property

/-- **A nonzero vector orthogonal to a positive vector is negative**, for the form of signature
`(1, q)`. -/
theorem re_indefiniteForm_self_neg_of_apply_eq_zero {p z : Fin 1 ⊕ q → 𝕜}
    (hp : 0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜 p p)) (h : indefiniteForm (Fin 1) q 𝕜 p z = 0)
    (hz : z ≠ 0) : RCLike.re (indefiniteForm (Fin 1) q 𝕜 z z) < 0 := by
  obtain ⟨h0, w, hw⟩ := exists_ball_smul_sumElim_one_eq hp
  let z' : EuclideanSpace 𝕜 q := WithLp.toLp 2 fun i ↦ z (Sum.inr i)
  -- Up to scaling `p = (1, w)`, so that `z₀ = ⟪w, z'⟫` with `‖w‖ < 1`.
  have hz0 : z (Sum.inl 0) = inner 𝕜 (w : EuclideanSpace 𝕜 q) z' := by
    rw [← hw, LinearMap.map_smulₛₗ₂, smul_eq_mul, mul_eq_zero, map_eq_zero, or_iff_right h0,
      indefiniteForm_apply_eq_sum, sub_eq_zero] at h
    simpa [z', PiLp.inner_apply, mul_comm] using h
  have hz' : 0 < ‖z'‖ := by
    refine norm_pos_iff.2 fun h' ↦ hz (funext fun i ↦ ?_)
    rcases i with i | i
    · rw [Fin.fin_one_eq_zero i, hz0, h', inner_zero_right, Pi.zero_apply]
    · exact congrArg (fun x : EuclideanSpace 𝕜 q ↦ x i) h'
  have hlt : ‖z (Sum.inl 0)‖ < ‖z'‖ := by
    rw [hz0]
    calc _ ≤ ‖(w : EuclideanSpace 𝕜 q)‖ * ‖z'‖ := norm_inner_le_norm _ _
      _ < 1 * ‖z'‖ := by
        gcongr
        exact mem_ball_zero_iff.1 w.property
      _ = ‖z'‖ := one_mul _
  rw [re_indefiniteForm_self, Fin.sum_univ_one, sub_neg]
  calc ‖z (Sum.inl 0)‖ ^ 2 < ‖z'‖ ^ 2 := by gcongr
    _ = _ := EuclideanSpace.norm_sq_eq z'

end PositiveVectors

/-! ### Comparison with the standard affine chart -/

section Fin

variable {n : ℕ}

/-- **The map `w ↦ [1 : w]` is the inverse of the standard affine chart of index `0`** of
`ℙ 𝕜 (Fin (n + 1) → 𝕜)`, once the coordinates `Fin 1 ⊕ Fin n` are listed as `Fin (n + 1)`. -/
theorem reindex_euclideanToProjective (w : EuclideanSpace 𝕜 (Fin n)) :
    Projectivization.reindex 𝕜 (finOneSumEquivFinSucc n) (euclideanToProjective 𝕜 (Fin n) w) =
      (affineChart 0).symm w.ofLp := by
  rw [euclideanToProjective_apply, Projectivization.reindex_mk, affineChart_symm_apply]
  congr 1
  rw [Equiv.comp_symm_eq]
  funext i
  rcases i with i | i <;> simp

/-- The inverse of `w ↦ [1 : w]` is the standard affine chart of index `0`. -/
theorem euclideanToProjective_symm_reindex_symm (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    (euclideanToProjective 𝕜 (Fin n)).symm
        ((Projectivization.reindex 𝕜 (finOneSumEquivFinSucc n)).symm x) =
      WithLp.toLp 2 (affineChart 0 x) := by
  induction x using Projectivization.ind with | h z hz =>
  rw [Projectivization.reindex_symm, Projectivization.reindex_mk]
  ext i
  simp

/-- **The map `w ↦ [1 : w]` is analytic** (and `C^r` for every `r`) for the standard atlas of
projective space. -/
theorem contMDiff_reindex_euclideanToProjective (r : ℕ∞ω) :
    ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, Fin n → 𝕜) r fun w ↦
      Projectivization.reindex 𝕜 (finOneSumEquivFinSucc n) (euclideanToProjective 𝕜 (Fin n) w) := by
  simp only [reindex_euclideanToProjective]
  exact (contMDiff_affineChart_symm 0 r).comp
    (EuclideanSpace.equiv (Fin n) 𝕜).contDiff.contMDiff

/-- The inverse of `w ↦ [1 : w]` is analytic (and `C^r` for every `r`) on the affine open of index
`0`, for the standard atlas of projective space. Together with
`contMDiff_reindex_euclideanToProjective`, this says that `w ↦ [1 : w]`, followed by the
relabelling `Projectivization.reindex` of the coordinates `Fin 1 ⊕ Fin n` as `Fin (n + 1)`,
identifies the unit ball analytically with the image of the projective ball in
`ℙ 𝕜 (Fin (n + 1) → 𝕜)`. -/
theorem contMDiffOn_euclideanToProjective_symm_reindex_symm (r : ℕ∞ω) :
    ContMDiffOn 𝓘(𝕜, Fin n → 𝕜) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) r
      (fun x ↦ (euclideanToProjective 𝕜 (Fin n)).symm
        ((Projectivization.reindex 𝕜 (finOneSumEquivFinSucc n)).symm x)) (affineOpen 0) := by
  simp only [euclideanToProjective_symm_reindex_symm]
  exact (EuclideanSpace.equiv (Fin n) 𝕜).symm.contDiff.contMDiff.comp_contMDiffOn
    (contMDiffOn_affineChart 0 r)

end Fin

end TauCeti
