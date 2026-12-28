/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.ProjectiveBall
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Form
public import TauCeti.LinearAlgebra.SesquilinearForm.Signature
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Extension
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.ExtendByZero
import TauCeti.LinearAlgebra.GeneralLinearGroup.SubmoduleOrbit
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulVec
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubspaceOrbit

/-!
# Sub-balls of the unit ball

Let `B` be the open unit ball of `EuclideanSpace 𝕜 q`, over `𝕜 = ℝ` or `ℂ`: the bounded model of
complex hyperbolic space, or the Klein model of real hyperbolic space. A point `w` of `B` is the
positive line spanned by `(1, w)` in `V = Fin 1 ⊕ q → 𝕜`, for the form
`⟨z, w⟩ = star z ⬝ᵥ J *ᵥ w` of signature `(1, q)`
(`TauCeti.Matrix.indefiniteForm (Fin 1) q 𝕜`). For a subspace `W` of `V`, the set `subBall W` of the
points `w` with `(1, w) ∈ W` is empty unless `W` contains a positive vector, which happens exactly
when the form has signature `(1, m)` on `W`, with `m + 1 = dim W`. The sets obtained from the
subspaces of signature `(1, m)` are the **sub-balls** of dimension `m`. For `m = 0` they are the
points of `B`.

A subspace of signature `(1, m)` is determined by its sub-ball. The sub-balls are also the nonempty
intersections of `B` with affine subspaces of `EuclideanSpace 𝕜 q`, so nonempty intersections of
sub-balls are sub-balls. They need not be centred at the origin. The group `PU(1, q)` permutes the
sub-balls of each dimension transitively: one moves a point of the sub-ball to the centre, and then
applies a unitary transformation of the last `q` coordinates to reach a coordinate subspace.

## Main definitions

* `TauCeti.subBall`: the set of points `w` of the ball with `(1, w) ∈ W`.
* `TauCeti.IsSubBall`: a set is a sub-ball of dimension `m`.
* `TauCeti.affineSectionSubspace`: the subspace spanned by the vectors `(1, w)` with `w ∈ p + D`,
  for a point `p` and a subspace `D` of `EuclideanSpace 𝕜 q`.
* `TauCeti.euclideanInrₗ`: the inclusion `d ↦ (0, d)` of `EuclideanSpace 𝕜 q` in `Fin 1 ⊕ q → 𝕜`.
* `TauCeti.inrCoordinateSubspace`: the subspace of the vectors whose coordinates in `q`
  vanish outside a finite set `s`. Its sub-ball is the standard one, `{w | ∀ i ∉ s, w i = 0}`.

## Main results

* `TauCeti.mem_subBall_iff_submodule_le`: the comparison with the projective model: `w ∈ subBall W`
  exactly when the line `[1 : w]` is contained in `W`.
* `TauCeti.hasSignature_domRestrict₁₂_indefiniteForm_one_iff`: the form has signature `(1, m)`
  on `W` exactly when `subBall W` is nonempty and `W` has dimension `m + 1`.
* `TauCeti.subBall_subset_subBall_iff` and `TauCeti.bijOn_subBall`: `W ↦ subBall W` is a bijection
  from the subspaces of signature `(1, m)` onto the sub-balls of dimension `m`.
* `TauCeti.affineSectionSubspace_eq_sup`: `affineSectionSubspace p D` is spanned by `(1, p)` and the
  image `{0} × D` of `D` under `TauCeti.euclideanInrₗ`.
* `TauCeti.subBall_affineSectionSubspace`: the sub-ball of `affineSectionSubspace p D` is the
  intersection of the ball with the affine subspace `p + D`.
* `TauCeti.isSubBall_iff_exists_affineSubspace`: the sub-balls of dimension `m` are the nonempty
  intersections of the ball with affine subspaces of dimension `m`.
* `TauCeti.IsSubBall.exists_le_isSubBall_inter`: a nonempty intersection of sub-balls is
  a sub-ball, of smaller dimension if the sub-balls have the same dimension and are distinct
  (`TauCeti.IsSubBall.exists_lt_isSubBall_inter`).
* `TauCeti.isSubBall_zero_iff` and `TauCeti.isSubBall_card_iff`: the sub-balls of dimension `0` are
  the points, and the only one of full dimension is the ball.
* `TauCeti.mk_smul_subBall`: `[g] • subBall W = subBall (g W)`.
* `TauCeti.exists_smul_submodule_eq` and `TauCeti.IsSubBall.exists_smul_eq`: `U(1, q)` is transitive
  on the subspaces of signature `(1, m)`, and `PU(1, q)` on the sub-balls of dimension `m`.

## References

* G. Baldi and E. Ullmo, *Special subvarieties of non-arithmetic ball quotients and Hodge theory*,
  arXiv:2005.03524.
-/

public section

open LieAlgebra.Orthogonal Matrix Metric Module Set
open Matrix.GeneralLinearGroup TauCeti.Matrix
open scoped Pointwise

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q]

/-! ### The points of the ball in a subspace -/

/-- The points `w` of the open unit ball with `(1, w) ∈ W`, that is, the positive lines contained in
`W`, in the affine chart `z₀ = 1`. If the form of signature `(1, q)` has signature `(1, m)` on `W`,
this is a sub-ball of dimension `m` (`TauCeti.IsSubBall`); otherwise it is empty. -/
def subBall (W : Submodule 𝕜 (Fin 1 ⊕ q → 𝕜)) : Set (ball (0 : EuclideanSpace 𝕜 q) 1) :=
  {w | Sum.elim (1 : Fin 1 → 𝕜) (w : EuclideanSpace 𝕜 q).ofLp ∈ W}

variable {W W' : Submodule 𝕜 (Fin 1 ⊕ q → 𝕜)}

@[simp]
theorem mem_subBall_iff {w : ball (0 : EuclideanSpace 𝕜 q) 1} :
    w ∈ subBall W ↔ Sum.elim (1 : Fin 1 → 𝕜) (w : EuclideanSpace 𝕜 q).ofLp ∈ W :=
  Iff.rfl

/-- **Comparison with the projective model**: `w` lies in the sub-ball of `W` exactly when the line
`[1 : w]` is contained in `W`. -/
theorem mem_subBall_iff_submodule_le {w : ball (0 : EuclideanSpace 𝕜 q) 1} :
    w ∈ subBall W ↔ (euclideanToProjective 𝕜 q w).submodule ≤ W := by
  rw [mem_subBall_iff, euclideanToProjective_apply, Projectivization.submodule_mk,
    Submodule.span_singleton_le_iff_mem]

@[gcongr]
theorem subBall_mono (h : W ≤ W') : subBall W ⊆ subBall W' :=
  fun _ hw ↦ h hw

/-- The sub-ball of an intersection is the intersection of the sub-balls. -/
@[simp]
theorem subBall_inf (W W' : Submodule 𝕜 (Fin 1 ⊕ q → 𝕜)) :
    subBall (W ⊓ W') = subBall W ∩ subBall W' :=
  (rfl)

@[simp]
theorem subBall_top : subBall (⊤ : Submodule 𝕜 (Fin 1 ⊕ q → 𝕜)) = univ :=
  (rfl)

@[simp]
theorem subBall_bot : subBall (⊥ : Submodule 𝕜 (Fin 1 ⊕ q → 𝕜)) = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦ Sum.elim_one_ne_zero _ ((Submodule.mem_bot 𝕜).1 h)

variable [DecidableEq q]

/-- The sub-ball of `W` is nonempty exactly when `W` contains a positive vector. -/
theorem subBall_nonempty_iff :
    (subBall W).Nonempty ↔ ∃ z ∈ W, 0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜 z z) := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨_, hw, re_indefiniteForm_sumElim_one_self_pos w⟩, fun ⟨z, hz, h⟩ ↦ ?_⟩
  exact ⟨ballOfPositive z h, (W.smul_mem_iff
    (apply_inl_ne_zero_of_re_indefiniteForm_self_pos h)).1
      (by rwa [smul_sumElim_one_ballOfPositive])⟩

/-- The sub-ball of `W` is empty exactly when the form is negative semidefinite on `W`. This
includes the negative definite subspaces, and degenerate ones such as the span of `(1, w)` with
`‖w‖ = 1`. -/
theorem subBall_eq_empty_iff :
    subBall W = ∅ ↔ ∀ z ∈ W, RCLike.re (indefiniteForm (Fin 1) q 𝕜 z z) ≤ 0 := by
  rw [← not_nonempty_iff_eq_empty, subBall_nonempty_iff]
  push Not
  rfl

omit [DecidableEq q] in
/-- **A subspace is determined by its sub-ball**: if `W` contains a positive vector, then
`subBall W ⊆ subBall W'` exactly when `W ≤ W'`. -/
theorem subBall_subset_subBall_iff (hW : (subBall W).Nonempty) :
    subBall W ⊆ subBall W' ↔ W ≤ W' := by
  classical
  refine ⟨fun h z hz ↦ ?_, subBall_mono⟩
  obtain ⟨w₀, hw₀⟩ := hW
  let p : Fin 1 ⊕ q → 𝕜 := Sum.elim (1 : Fin 1 → 𝕜) (w₀ : EuclideanSpace 𝕜 q).ofLp
  -- For small `t ≠ 0` the vector `p + t • z` is positive, so it is a multiple of some `(1, w)`.
  have hcont : Continuous fun t : 𝕜 ↦
      RCLike.re (indefiniteForm (Fin 1) q 𝕜 (p + t • z) (p + t • z)) := by
    simp only [re_indefiniteForm_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hpos : ∀ᶠ t in nhds (0 : 𝕜),
      0 < RCLike.re (indefiniteForm (Fin 1) q 𝕜 (p + t • z) (p + t • z)) :=
    hcont.continuousAt.eventually_const_lt
      (by simpa using re_indefiniteForm_sumElim_one_self_pos w₀)
  obtain ⟨t, ht, ht0⟩ :=
    ((hpos.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : 𝕜)}ᶜ))).exists
  have hw := smul_sumElim_one_ballOfPositive _ ht
  have hwW : ballOfPositive _ ht ∈ subBall W :=
    (W.smul_mem_iff (apply_inl_ne_zero_of_re_indefiniteForm_self_pos ht)).1
      (by rw [hw]; exact W.add_mem hw₀ (W.smul_mem t hz))
  have hsum : p + t • z ∈ W' := hw ▸ W'.smul_mem _ (h hwW)
  exact (W'.smul_mem_iff ht0).1 ((W'.add_mem_iff_right (h hw₀)).1 hsum)

omit [DecidableEq q] in
/-- If `W` contains a positive vector, then `W'` has the same sub-ball only if `W' = W`. -/
theorem subBall_inj (hW : (subBall W).Nonempty) : subBall W = subBall W' ↔ W = W' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  exact le_antisymm ((subBall_subset_subBall_iff hW).1 h.subset)
    ((subBall_subset_subBall_iff (h ▸ hW)).1 h.symm.subset)

/-! ### The action of the unitary group -/

/-- **The action on sub-balls**: the class of `g ∈ U(1, q)` maps the sub-ball of `W` onto the
sub-ball of `g W`. -/
theorem mk_smul_subBall (g : indefiniteUnitaryGroup (Fin 1) q 𝕜)
    (W : Submodule 𝕜 (Fin 1 ⊕ q → 𝕜)) :
    (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) • subBall W =
      subBall ((g : GL (Fin 1 ⊕ q) 𝕜) • W) := by
  ext w
  have hd := ballMapDenom_ne_zero (g⁻¹).property (mem_ball_zero_iff.1 w.property).le
  have hW (z : Fin 1 ⊕ q → 𝕜) : z ∈ (g : GL (Fin 1 ⊕ q) 𝕜) • W ↔
      (g : GL (Fin 1 ⊕ q) 𝕜)⁻¹.val *ᵥ z ∈ W := by
    rw [← GeneralLinearGroup.smul_eq_mulVec]
    -- The action of the units of the matrix ring on submodules is by definition the pointwise one.
    exact Submodule.mem_pointwise_smul_iff_inv_smul_mem
  rw [mem_smul_set_iff_inv_smul_mem, ← QuotientGroup.mk_inv, mem_subBall_iff, mem_subBall_iff,
    ProjectiveIndefiniteUnitaryGroup.coe_mk_smul_ball, sumElim_one_ballMap hd,
    W.smul_mem_iff (inv_ne_zero hd), hW, Subgroup.coe_inv]

/-- The sub-ball of `g W` is nonempty exactly when the sub-ball of `W` is, that is, `g W` contains a
positive vector exactly when `W` does. -/
@[simp]
theorem subBall_smul_nonempty_iff (g : indefiniteUnitaryGroup (Fin 1) q 𝕜) :
    (subBall ((g : GL (Fin 1 ⊕ q) 𝕜) • W)).Nonempty ↔ (subBall W).Nonempty := by
  rw [← mk_smul_subBall, smul_set_nonempty]

/-! ### Sub-balls as affine sections

For a point `p`, the linear map `z ↦ z' - z₀ • p`, with `z = (z₀, z')`, has kernel spanned by
`(1, p)` and sends `(1, w)` to `w - p`. So it pulls a subspace `D` of `EuclideanSpace 𝕜 q` back to
the subspace of `V` spanned by the points `(1, w)` with `w ∈ p + D`. -/

omit [DecidableEq q] in
/-- The linear map `(z₀, z') ↦ z' - z₀ • p`. -/
private def subSMul (p : EuclideanSpace 𝕜 q) : (Fin 1 ⊕ q → 𝕜) →ₗ[𝕜] EuclideanSpace 𝕜 q where
  toFun z := WithLp.toLp 2 (fun i ↦ z (Sum.inr i)) - z (Sum.inl 0) • p
  map_add' x y := by ext i; simp; ring
  map_smul' c x := by ext i; simp; ring

omit [Fintype q] [DecidableEq q] in
private theorem subSMul_apply (p : EuclideanSpace 𝕜 q) (z : Fin 1 ⊕ q → 𝕜) (i : q) :
    subSMul p z i = z (Sum.inr i) - z (Sum.inl 0) * p i :=
  rfl

omit [Fintype q] [DecidableEq q] in
private theorem subSMul_sumElim_one (p w : EuclideanSpace 𝕜 q) :
    subSMul p (Sum.elim (1 : Fin 1 → 𝕜) w.ofLp) = w - p := by
  ext i
  simp [subSMul_apply]

omit [Fintype q] [DecidableEq q] in
private theorem subSMul_surjective (p : EuclideanSpace 𝕜 q) : Function.Surjective (subSMul p) :=
  fun d ↦ ⟨Sum.elim 0 d.ofLp, by ext i; simp [subSMul_apply]⟩

omit [Fintype q] [DecidableEq q] in
private theorem ker_subSMul (p : EuclideanSpace 𝕜 q) :
    LinearMap.ker (subSMul p) = 𝕜 ∙ Sum.elim (1 : Fin 1 → 𝕜) p.ofLp := by
  refine le_antisymm (fun z hz ↦ Submodule.mem_span_singleton.2 ⟨z (Sum.inl 0), ?_⟩) ?_
  · ext (i | i)
    · simp [Fin.fin_one_eq_zero i]
    · have h : z (Sum.inr i) = z (Sum.inl 0) * p i := by
        simpa [subSMul_apply, sub_eq_zero] using
          congrArg (fun x : EuclideanSpace 𝕜 q ↦ x i) (LinearMap.mem_ker.1 hz)
      simp [h]
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, subSMul_sumElim_one, sub_self]

omit [DecidableEq q] in
/-- The subspace of `Fin 1 ⊕ q → 𝕜` attached to a point `p` and a subspace `D` of
`EuclideanSpace 𝕜 q`: the vectors `z = (z₀, z')` with `z' - z₀ • p ∈ D`. It is spanned by the
vectors `(1, w)` with `w ∈ p + D` (`TauCeti.affineSectionSubspace_eq_span`), and its sub-ball is the
intersection of the ball with `p + D` (`TauCeti.subBall_affineSectionSubspace`). -/
def affineSectionSubspace (p : EuclideanSpace 𝕜 q) (D : Submodule 𝕜 (EuclideanSpace 𝕜 q)) :
    Submodule 𝕜 (Fin 1 ⊕ q → 𝕜) :=
  D.comap (subSMul p)

omit [Fintype q] [DecidableEq q] in
@[simp]
theorem mem_affineSectionSubspace_iff {p : EuclideanSpace 𝕜 q}
    {D : Submodule 𝕜 (EuclideanSpace 𝕜 q)} {z : Fin 1 ⊕ q → 𝕜} :
    z ∈ affineSectionSubspace p D ↔
      WithLp.toLp 2 (fun i ↦ z (Sum.inr i)) - z (Sum.inl 0) • p ∈ D :=
  Iff.rfl

omit [Fintype q] [DecidableEq q] in
/-- The subspace attached to `p` and `D` has dimension `dim D + 1`. -/
@[simp]
theorem finrank_affineSectionSubspace [Finite q] (p : EuclideanSpace 𝕜 q)
    (D : Submodule 𝕜 (EuclideanSpace 𝕜 q)) :
    finrank 𝕜 (affineSectionSubspace p D) = finrank 𝕜 D + 1 := by
  rw [affineSectionSubspace, LinearMap.finrank_comap_of_surjective (subSMul_surjective p),
    ker_subSMul, finrank_span_singleton (Sum.elim_one_ne_zero _)]

omit [Fintype q] [DecidableEq q] in
/-- The subspaces attached to the same point `p` are ordered as the subspaces `D`. In particular
`D` is determined by `p` and `affineSectionSubspace p D`. -/
@[simp]
theorem affineSectionSubspace_le_affineSectionSubspace_iff {p : EuclideanSpace 𝕜 q}
    {D D' : Submodule 𝕜 (EuclideanSpace 𝕜 q)} :
    affineSectionSubspace p D ≤ affineSectionSubspace p D' ↔ D ≤ D' :=
  Submodule.comap_le_comap_iff_of_surjective (subSMul_surjective p)

variable (𝕜 q) in
omit [Fintype q] [DecidableEq q] in
/-- The inclusion `d ↦ (0, d)` of `EuclideanSpace 𝕜 q` in `Fin 1 ⊕ q → 𝕜`, as a linear map. Its
range is the hyperplane `z₀ = 0`. -/
def euclideanInrₗ : EuclideanSpace 𝕜 q →ₗ[𝕜] Fin 1 ⊕ q → 𝕜 :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin 1) q 𝕜 𝕜).symm.toLinearMap ∘ₗ
    LinearMap.inr 𝕜 _ _ ∘ₗ (WithLp.linearEquiv 2 𝕜 (q → 𝕜)).toLinearMap

omit [Fintype q] [DecidableEq q] in
@[simp]
theorem euclideanInrₗ_apply (d : EuclideanSpace 𝕜 q) :
    euclideanInrₗ 𝕜 q d = Sum.elim (0 : Fin 1 → 𝕜) d.ofLp := by
  ext (i | i) <;> simp [euclideanInrₗ]

omit [Fintype q] [DecidableEq q] in
/-- A vector lies in the image `{0} × D` of `D` when its first coordinate vanishes and the others
form a vector of `D`. -/
theorem mem_map_euclideanInrₗ_iff {D : Submodule 𝕜 (EuclideanSpace 𝕜 q)} {z : Fin 1 ⊕ q → 𝕜} :
    z ∈ D.map (euclideanInrₗ 𝕜 q) ↔
      z (Sum.inl 0) = 0 ∧ WithLp.toLp 2 (fun i ↦ z (Sum.inr i)) ∈ D := by
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    simpa using hd
  · rintro ⟨h0, hz⟩
    refine ⟨_, hz, ?_⟩
    ext (i | i)
    · simp [Fin.fin_one_eq_zero i, h0]
    · simp

omit [Fintype q] [DecidableEq q] in
/-- The subspace attached to `p` and `D` is spanned by `(1, p)` and the vectors `(0, d)` with
`d ∈ D`, which form the image of `D` under `TauCeti.euclideanInrₗ`. -/
theorem affineSectionSubspace_eq_sup (p : EuclideanSpace 𝕜 q)
    (D : Submodule 𝕜 (EuclideanSpace 𝕜 q)) :
    affineSectionSubspace p D = (𝕜 ∙ Sum.elim (1 : Fin 1 → 𝕜) p.ofLp) ⊔
      D.map (euclideanInrₗ 𝕜 q) := by
  have h : subSMul p ∘ₗ euclideanInrₗ 𝕜 q = LinearMap.id := by ext d i; simp [subSMul_apply]
  rw [← ker_subSMul, sup_comm, ← Submodule.comap_map_eq, ← Submodule.map_comp, h, Submodule.map_id,
    affineSectionSubspace]

omit [DecidableEq q] in
/-- The subspace attached to `p` and `D` is spanned by the vectors `(1, w)` with `w ∈ p + D`. -/
theorem affineSectionSubspace_eq_span (p : EuclideanSpace 𝕜 q)
    (D : Submodule 𝕜 (EuclideanSpace 𝕜 q)) :
    affineSectionSubspace p D = Submodule.span 𝕜
      ((fun w : EuclideanSpace 𝕜 q ↦ Sum.elim (1 : Fin 1 → 𝕜) w.ofLp) ''
        (AffineSubspace.mk' p D : Set (EuclideanSpace 𝕜 q))) := by
  have hmem {w : EuclideanSpace 𝕜 q} (hw : w ∈ AffineSubspace.mk' p D) :=
    Submodule.subset_span (R := 𝕜) (mem_image_of_mem
      (fun w : EuclideanSpace 𝕜 q ↦ Sum.elim (1 : Fin 1 → 𝕜) w.ofLp) (SetLike.mem_coe.2 hw))
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [affineSectionSubspace_eq_sup, sup_le_iff, Submodule.span_singleton_le_iff_mem,
      Submodule.map_le_iff_le_comap]
    refine ⟨hmem (AffineSubspace.self_mem_mk' p D), fun d hd ↦ ?_⟩
    -- `(0, d) = (1, d + p) - (1, p)`
    rw [Submodule.mem_comap]
    convert Submodule.sub_mem _ (hmem (AffineSubspace.vadd_mem_mk' p hd))
      (hmem (AffineSubspace.self_mem_mk' p D)) using 1
    ext (i | i) <;> simp
  · rintro _ ⟨w, hw, rfl⟩
    rwa [SetLike.mem_coe, affineSectionSubspace, Submodule.mem_comap, subSMul_sumElim_one,
      ← vsub_eq_sub, ← AffineSubspace.mem_mk']

omit [Fintype q] [DecidableEq q] in
/-- A subspace containing `(1, p)` is the subspace attached to `p` and some subspace `D` of
`EuclideanSpace 𝕜 q`. -/
theorem exists_affineSectionSubspace_eq {p : EuclideanSpace 𝕜 q}
    (hp : Sum.elim (1 : Fin 1 → 𝕜) p.ofLp ∈ W) :
    ∃ D : Submodule 𝕜 (EuclideanSpace 𝕜 q), affineSectionSubspace p D = W := by
  refine ⟨W.map (subSMul p), ?_⟩
  rwa [affineSectionSubspace, Submodule.comap_map_eq, ker_subSMul, sup_eq_left,
    Submodule.span_singleton_le_iff_mem]

omit [DecidableEq q] in
/-- **The sub-ball of an affine section**: the sub-ball of the subspace attached to `p` and `D` is
the intersection of the ball with the affine subspace `p + D`. -/
theorem subBall_affineSectionSubspace (p : EuclideanSpace 𝕜 q)
    (D : Submodule 𝕜 (EuclideanSpace 𝕜 q)) :
    subBall (affineSectionSubspace p D) =
      (↑) ⁻¹' (AffineSubspace.mk' p D : Set (EuclideanSpace 𝕜 q)) := by
  ext w
  rw [mem_preimage, SetLike.mem_coe, mem_subBall_iff, affineSectionSubspace, Submodule.mem_comap,
    subSMul_sumElim_one, AffineSubspace.mem_mk', vsub_eq_sub]

/-! ### Coordinate subspaces -/

omit [Fintype q] [DecidableEq q] in
variable (𝕜) in
/-- The subspace of the vectors `z` in `Fin 1 ⊕ q → 𝕜` whose coordinates `zᵢ` with `i ∈ q` vanish
for `i ∉ s`. -/
noncomputable def inrCoordinateSubspace [Finite q] (s : Finset q) : Submodule 𝕜 (Fin 1 ⊕ q → 𝕜) :=
  Pi.spanSubset 𝕜 (insert (Sum.inl 0) (Sum.inr '' (s : Set q)))

omit [Fintype q] [DecidableEq q] in
@[simp]
theorem mem_inrCoordinateSubspace_iff [Finite q] {s : Finset q} {z : Fin 1 ⊕ q → 𝕜} :
    z ∈ inrCoordinateSubspace 𝕜 s ↔ ∀ i ∉ s, z (Sum.inr i) = 0 := by
  simp [inrCoordinateSubspace, Pi.mem_spanSubset_iff]

omit [DecidableEq q] in
/-- The standard sub-ball: the points whose coordinates outside `s` vanish. -/
theorem mem_subBall_inrCoordinateSubspace_iff {s : Finset q}
    {w : ball (0 : EuclideanSpace 𝕜 q) 1} :
    w ∈ subBall (inrCoordinateSubspace 𝕜 s) ↔ ∀ i ∉ s, (w : EuclideanSpace 𝕜 q) i = 0 := by
  simp only [mem_subBall_iff, mem_inrCoordinateSubspace_iff, Sum.elim_inr]

omit [Fintype q] [DecidableEq q] in
private theorem injective_sumMap_coe {s : Finset q} {m : ℕ} (e : Fin m ≃ s) :
    Function.Injective (Sum.map id (fun k ↦ (e k : q)) : Fin 1 ⊕ Fin m → Fin 1 ⊕ q) :=
  Function.injective_id.sumMap (Subtype.val_injective.comp e.injective)

omit [Fintype q] [DecidableEq q] in
private theorem range_linearMap_sumMap [Finite q] {s : Finset q} {m : ℕ} (e : Fin m ≃ s) :
    LinearMap.range (Function.ExtendByZero.linearMap 𝕜 𝕜
      (Sum.map id (fun k ↦ (e k : q)) : Fin 1 ⊕ Fin m → Fin 1 ⊕ q)) =
      inrCoordinateSubspace 𝕜 s := by
  ext z
  rw [Function.ExtendByZero.mem_range_linearMap_iff, mem_inrCoordinateSubspace_iff]
  simp [e.forall_congr_left]

/-- The coordinates `z₀` and `zᵢ`, `i ∈ s`, of the vectors of a coordinate subspace. -/
private noncomputable def inrCoordinateSubspaceEquiv {s : Finset q} {m : ℕ} (e : Fin m ≃ s) :
    (Fin 1 ⊕ Fin m → 𝕜) ≃ₗ[𝕜] inrCoordinateSubspace 𝕜 s :=
  (Function.ExtendByZero.linearEquivRange 𝕜 (injective_sumMap_coe e)).trans
    (LinearEquiv.ofEq _ _ (range_linearMap_sumMap e))

omit [DecidableEq q] in
/-- `inrCoordinateSubspaceEquiv` keeps the coordinate `z₀` and puts the coordinate of index `k` in
place `e k`. -/
private theorem inrCoordinateSubspaceEquiv_apply {s : Finset q} {m : ℕ} (e : Fin m ≃ s)
    (y : Fin 1 ⊕ Fin m → 𝕜) (i : Fin 1 ⊕ Fin m) :
    (inrCoordinateSubspaceEquiv e y : Fin 1 ⊕ q → 𝕜) (Sum.map id (fun k ↦ (e k : q)) i) = y i := by
  rw [inrCoordinateSubspaceEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    Function.ExtendByZero.linearEquivRange_apply,
    Function.ExtendByZero.linearMap_apply_of_injective 𝕜 (injective_sumMap_coe e)]

omit [Fintype q] [DecidableEq q] in
/-- The coordinate subspace of the coordinates in `s` has dimension `s.card + 1`. -/
@[simp]
theorem finrank_inrCoordinateSubspace [Finite q] (s : Finset q) :
    finrank 𝕜 (inrCoordinateSubspace 𝕜 s) = s.card + 1 := by
  rw [inrCoordinateSubspace, Pi.dim_spanSubset, ncard_insert_of_notMem (by simp),
    ncard_image_of_injective _ Sum.inr_injective, ncard_coe_finset]

/-- The form has signature `(1, m)` on the coordinate subspace of `m` coordinates. -/
theorem hasSignature_inrCoordinateSubspace {s : Finset q} {m : ℕ} (hs : s.card = m) :
    ((indefiniteForm (Fin 1) q 𝕜).domRestrict₁₂ (inrCoordinateSubspace 𝕜 s)
      (inrCoordinateSubspace 𝕜 s)).HasSignature 1 m := by
  let e : Fin m ≃ s := (s.equivFinOfCardEq hs).symm
  let E := inrCoordinateSubspaceEquiv (𝕜 := 𝕜) e
  have hl (y : Fin 1 ⊕ Fin m → 𝕜) (i : Fin 1) :
      (E y : Fin 1 ⊕ q → 𝕜) (Sum.inl i) = y (Sum.inl i) :=
    inrCoordinateSubspaceEquiv_apply e y (Sum.inl i)
  have hr (y : Fin 1 ⊕ Fin m → 𝕜) (k : Fin m) :
      (E y : Fin 1 ⊕ q → 𝕜) (Sum.inr (e k)) = y (Sum.inr k) :=
    inrCoordinateSubspaceEquiv_apply e y (Sum.inr k)
  refine (hasSignature_indefiniteForm 𝕜 1 m).congr E fun x y ↦ ?_
  have hsum : ∑ i, star ((E x : Fin 1 ⊕ q → 𝕜) (Sum.inr i)) * (E y : Fin 1 ⊕ q → 𝕜) (Sum.inr i) =
      ∑ k, star (x (Sum.inr k)) * y (Sum.inr k) := by
    rw [← Finset.sum_subset s.subset_univ fun i _ hi ↦ by
      rw [mem_inrCoordinateSubspace_iff.1 (E y).property i hi, mul_zero],
      ← Finset.sum_coe_sort s, ← e.sum_comp]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hr, hr]
  rw [LinearMap.domRestrict₁₂_apply, indefiniteForm_apply_eq_sum, indefiniteForm_apply_eq_sum, hsum]
  simp only [hl]

/-- A subspace of dimension `s.card + 1` containing the lift `(1, 0)` of the centre is carried by an
element of `U(1, q)` to the coordinate subspace of `s`. -/
private theorem exists_smul_eq_of_zero_mem
    (h0 : Sum.elim (1 : Fin 1 → 𝕜) (0 : EuclideanSpace 𝕜 q).ofLp ∈ W) {s : Finset q}
    (hs : finrank 𝕜 W = s.card + 1) :
    ∃ g : indefiniteUnitaryGroup (Fin 1) q 𝕜,
      (g : GL (Fin 1 ⊕ q) 𝕜) • W = inrCoordinateSubspace 𝕜 s := by
  -- Use the unitary transformation of the last coordinates given by an orthonormal basis of
  -- `EuclideanSpace 𝕜 q` adapted to the linear part `L` of the subspace.
  obtain ⟨L, rfl⟩ := exists_affineSectionSubspace_eq h0
  rw [finrank_affineSectionSubspace, Nat.add_right_cancel_iff] at hs
  obtain ⟨b, hb⟩ := L.exists_orthonormalBasis_spanIndices_eq (by simp) hs.symm
  let k : indefiniteUnitaryGroup (Fin 1) q 𝕜 :=
    indefiniteUnitaryGroup.fromBlocksHom (Fin 1) q 𝕜
      (1, UnitaryGroup.toLinearIsometryEquiv.symm b.repr)
  have hk (z : Fin 1 ⊕ q → 𝕜) (i : q) : ((k : GL (Fin 1 ⊕ q) 𝕜).val *ᵥ z) (Sum.inr i) =
      b.repr (WithLp.toLp 2 fun i ↦ z (Sum.inr i)) i := by
    have h := UnitaryGroup.toLinearIsometryEquiv_apply
      (UnitaryGroup.toLinearIsometryEquiv.symm b.repr) (WithLp.toLp 2 fun i ↦ z (Sum.inr i))
    rw [MulEquiv.apply_symm_apply] at h
    rw [h, indefiniteUnitaryGroup.val_fromBlocksHom, fromBlocks_mulVec]
    simp [Function.comp_def]
  refine ⟨k, ?_⟩
  rw [← toLin_smul_submodule]
  refine Submodule.units_smul_eq_of_forall_mem _ (fun z hz ↦ ?_) ?_
  · rw [GeneralLinearGroup.toLin_apply, mulVecLin_apply, mem_inrCoordinateSubspace_iff]
    intro i hi
    rw [mem_affineSectionSubspace_iff, smul_zero, sub_zero, ← hb] at hz
    rw [hk, b.repr_eq_zero_of_mem_spanIndices hz (by simpa using hi)]
  · rw [finrank_inrCoordinateSubspace, finrank_affineSectionSubspace, hs]

/-- **Normal form of subspaces under `U(1, q)`**: a subspace containing a positive vector is carried
by an element of `U(1, q)` to the coordinate subspace of any `s` with `s.card + 1 = dim W`. -/
theorem exists_smul_eq_inrCoordinateSubspace (hW : (subBall W).Nonempty) {s : Finset q}
    (hs : finrank 𝕜 W = s.card + 1) :
    ∃ g : indefiniteUnitaryGroup (Fin 1) q 𝕜,
      (g : GL (Fin 1 ⊕ q) 𝕜) • W = inrCoordinateSubspace 𝕜 s := by
  -- Move a point of the sub-ball to the centre.
  obtain ⟨w, hw⟩ := hW
  obtain ⟨u, hu⟩ := indefiniteUnitaryGroup.exists_ballMap_zero_eq (mem_ball_zero_iff.1 w.property)
  have h0 : (⟨0, mem_ball_self one_pos⟩ : ball (0 : EuclideanSpace 𝕜 q) 1) ∈
      subBall (((u⁻¹ : indefiniteUnitaryGroup (Fin 1) q 𝕜) : GL (Fin 1 ⊕ q) 𝕜) • W) := by
    rw [← mk_smul_subBall, mem_smul_set_iff_inv_smul_mem, QuotientGroup.mk_inv, inv_inv]
    convert hw
    exact Subtype.ext ((ProjectiveIndefiniteUnitaryGroup.coe_mk_smul_ball _ _).trans hu)
  obtain ⟨k, hk⟩ := exists_smul_eq_of_zero_mem h0 ((finrank_smul_submodule _ W).trans hs)
  exact ⟨k * u⁻¹, by rw [Subgroup.coe_mul, mul_smul, hk]⟩

omit [Fintype q] [DecidableEq q] in
private theorem exists_finset_card_eq [Finite q] {m : ℕ} (hm : finrank 𝕜 W = m + 1) :
    ∃ s : Finset q, s.card = m := by
  have := Fintype.ofFinite q
  have h := W.finrank_le
  rw [hm, finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, add_comm 1,
    Nat.add_le_add_iff_right] at h
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset q)) h
  exact ⟨s, hs⟩

omit [DecidableEq q] in
/-- A subspace whose sub-ball is nonempty has positive dimension. -/
theorem exists_finrank_eq_add_one_of_subBall_nonempty (hW : (subBall W).Nonempty) :
    ∃ m, finrank 𝕜 W = m + 1 := by
  obtain ⟨w, hw⟩ := hW
  have : Nontrivial W := ⟨⟨_, hw⟩, 0, fun h ↦ Sum.elim_one_ne_zero _ (congrArg Subtype.val h)⟩
  exact Nat.exists_eq_succ_of_ne_zero finrank_pos.ne'

/-- **`U(1, q)` acts transitively on the subspaces of each dimension which contain a positive
vector.** -/
theorem exists_smul_submodule_eq (hW : (subBall W).Nonempty) (hW' : (subBall W').Nonempty)
    (h : finrank 𝕜 W = finrank 𝕜 W') :
    ∃ g : indefiniteUnitaryGroup (Fin 1) q 𝕜,
      (g : GL (Fin 1 ⊕ q) 𝕜) • W = W' := by
  obtain ⟨m, hm⟩ := exists_finrank_eq_add_one_of_subBall_nonempty hW
  obtain ⟨s, rfl⟩ := exists_finset_card_eq hm
  obtain ⟨g, hg⟩ := exists_smul_eq_inrCoordinateSubspace hW hm
  obtain ⟨g', hg'⟩ := exists_smul_eq_inrCoordinateSubspace hW' (h ▸ hm)
  refine ⟨g'⁻¹ * g, ?_⟩
  rw [Subgroup.coe_mul, mul_smul, hg, Subgroup.coe_inv, inv_smul_eq_iff, hg']

/-! ### Signature `(1, m)` and sub-balls -/

/-- **The subspaces of signature `(1, m)`** are the subspaces of dimension `m + 1` which contain a
positive vector, that is, whose sub-ball is nonempty. -/
theorem hasSignature_domRestrict₁₂_indefiniteForm_one_iff {m : ℕ} :
    ((indefiniteForm (Fin 1) q 𝕜).domRestrict₁₂ W W).HasSignature 1 m ↔
      (subBall W).Nonempty ∧ finrank 𝕜 W = m + 1 := by
  constructor
  · intro h
    refine ⟨subBall_nonempty_iff.2 ?_, h.finrank_eq.trans (add_comm _ _)⟩
    obtain ⟨b, hb⟩ := LinearMap.hasSignature_iff.1 h
    refine ⟨b (Sum.inl 0), Submodule.coe_mem _, ?_⟩
    rw [← LinearMap.domRestrict₁₂_apply, hb]
    simp [indefiniteDiagonal]
  · rintro ⟨hW, hm⟩
    obtain ⟨s, rfl⟩ := exists_finset_card_eq hm
    obtain ⟨g, hg⟩ := exists_smul_eq_inrCoordinateSubspace hW hm
    -- Transport the orthonormal basis of the coordinate subspace by `g⁻¹`.
    let e : W ≃ₗ[𝕜] inrCoordinateSubspace 𝕜 s :=
      LinearEquiv.ofSubmodules (GeneralLinearGroup.toLin (g : GL (Fin 1 ⊕ q) 𝕜)).toLinearEquiv
        W _ (by rw [← Submodule.units_smul_eq_map_toLinearEquiv, toLin_smul_submodule, hg])
    have he (x : W) : (e x : Fin 1 ⊕ q → 𝕜) = (g : GL (Fin 1 ⊕ q) 𝕜).val *ᵥ x := by
      rw [LinearEquiv.ofSubmodules_apply, GeneralLinearGroup.toLinearEquiv_toLin_apply]
    refine (hasSignature_inrCoordinateSubspace rfl).congr e.symm fun x y ↦ ?_
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [e.symm_apply_apply, e.symm_apply_apply, LinearMap.domRestrict₁₂_apply,
      LinearMap.domRestrict₁₂_apply, he, he, indefiniteUnitaryGroup.indefiniteForm_mulVec_mulVec]

/-- A set of points of the open unit ball is a **sub-ball of dimension `m`** if it is the set of
positive lines contained in a subspace `W` on which the form of signature `(1, q)` has signature
`(1, m)`. -/
def IsSubBall (m : ℕ) (S : Set (ball (0 : EuclideanSpace 𝕜 q) 1)) : Prop :=
  ∃ W : Submodule 𝕜 (Fin 1 ⊕ q → 𝕜),
    ((indefiniteForm (Fin 1) q 𝕜).domRestrict₁₂ W W).HasSignature 1 m ∧ subBall W = S

variable {m : ℕ} {S S' : Set (ball (0 : EuclideanSpace 𝕜 q) 1)}

/-- A sub-ball of dimension `m` is a nonempty set of the form `subBall W` with
`dim W = m + 1`. -/
theorem isSubBall_iff :
    IsSubBall m S ↔ S.Nonempty ∧ ∃ W : Submodule 𝕜 (Fin 1 ⊕ q → 𝕜),
      finrank 𝕜 W = m + 1 ∧ subBall W = S := by
  simp only [IsSubBall, hasSignature_domRestrict₁₂_indefiniteForm_one_iff]
  constructor
  · rintro ⟨W, ⟨h, hm⟩, rfl⟩
    exact ⟨h, W, hm, rfl⟩
  · rintro ⟨h, W, hm, rfl⟩
    exact ⟨W, ⟨h, hm⟩, rfl⟩

/-- The set `subBall W` is a sub-ball of dimension `m` exactly when the form has signature `(1, m)`
on `W`. -/
@[simp]
theorem isSubBall_subBall_iff :
    IsSubBall m (subBall W) ↔
      ((indefiniteForm (Fin 1) q 𝕜).domRestrict₁₂ W W).HasSignature 1 m := by
  refine ⟨fun ⟨W', hW', h⟩ ↦ ?_, fun h ↦ ⟨W, h, rfl⟩⟩
  have hne := (hasSignature_domRestrict₁₂_indefiniteForm_one_iff.1 hW').1
  rwa [← (subBall_inj hne).1 h]

/-- **`W ↦ subBall W` is a bijection** from the subspaces of signature `(1, m)` onto the sub-balls
of dimension `m`. -/
theorem bijOn_subBall (m : ℕ) :
    BijOn (subBall : Submodule 𝕜 (Fin 1 ⊕ q → 𝕜) → _)
      {W | ((indefiniteForm (Fin 1) q 𝕜).domRestrict₁₂ W W).HasSignature 1 m}
      {S | IsSubBall m S} :=
  ⟨fun W hW ↦ ⟨W, hW, rfl⟩, fun _ hW _ _ h ↦
    (subBall_inj (hasSignature_domRestrict₁₂_indefiniteForm_one_iff.1 hW).1).1 h, fun _ h ↦ h⟩

theorem IsSubBall.nonempty (h : IsSubBall m S) : S.Nonempty :=
  (isSubBall_iff.1 h).1

/-- The dimension of a sub-ball is well defined. -/
theorem IsSubBall.eq_of_isSubBall {m' : ℕ} (h : IsSubBall m S) (h' : IsSubBall m' S) : m = m' := by
  obtain ⟨W, hW, rfl⟩ := h
  have h₁ := (hasSignature_domRestrict₁₂_indefiniteForm_one_iff.1 hW).2
  have h₂ := (hasSignature_domRestrict₁₂_indefiniteForm_one_iff.1 (isSubBall_subBall_iff.1 h')).2
  omega

/-- The dimension of a sub-ball is at most the dimension of the ball. -/
theorem IsSubBall.le_card (h : IsSubBall m S) : m ≤ Fintype.card q := by
  obtain ⟨-, W, hW, -⟩ := isSubBall_iff.1 h
  obtain ⟨s, rfl⟩ := exists_finset_card_eq hW
  exact s.card_le_univ

/-- The points of the ball whose coordinates outside `s` vanish form a sub-ball of dimension
`s.card`. -/
theorem isSubBall_subBall_inrCoordinateSubspace (s : Finset q) :
    IsSubBall s.card (subBall (inrCoordinateSubspace 𝕜 s)) :=
  ⟨_, hasSignature_inrCoordinateSubspace rfl, rfl⟩

/-- **Sub-balls are affine sections**: the sub-balls of dimension `m` are the nonempty intersections
of the ball with affine subspaces of dimension `m`. -/
theorem isSubBall_iff_exists_affineSubspace :
    IsSubBall m S ↔ S.Nonempty ∧ ∃ A : AffineSubspace 𝕜 (EuclideanSpace 𝕜 q),
      finrank 𝕜 A.direction = m ∧ (↑) ⁻¹' (A : Set (EuclideanSpace 𝕜 q)) = S := by
  rw [isSubBall_iff]
  refine and_congr_right fun ⟨p, hp⟩ ↦ ⟨?_, ?_⟩
  · rintro ⟨W, hm, rfl⟩
    obtain ⟨D, rfl⟩ := exists_affineSectionSubspace_eq hp
    rw [finrank_affineSectionSubspace, Nat.add_right_cancel_iff] at hm
    exact ⟨AffineSubspace.mk' p D, by rwa [AffineSubspace.direction_mk'],
      (subBall_affineSectionSubspace _ D).symm⟩
  · rintro ⟨A, rfl, rfl⟩
    exact ⟨affineSectionSubspace p A.direction, finrank_affineSectionSubspace _ _, by
      rw [subBall_affineSectionSubspace, AffineSubspace.mk'_eq hp]⟩

/-- Every nonempty intersection of the ball with an affine subspace is a sub-ball, of the dimension
of the affine subspace. -/
theorem isSubBall_preimage_affineSubspace {A : AffineSubspace 𝕜 (EuclideanSpace 𝕜 q)}
    (h : ((↑) ⁻¹' (A : Set (EuclideanSpace 𝕜 q)) :
      Set (ball (0 : EuclideanSpace 𝕜 q) 1)).Nonempty) :
    IsSubBall (finrank 𝕜 A.direction)
      ((↑) ⁻¹' (A : Set (EuclideanSpace 𝕜 q)) : Set (ball (0 : EuclideanSpace 𝕜 q) 1)) :=
  isSubBall_iff_exists_affineSubspace.2 ⟨h, A, rfl, rfl⟩

/-- The sub-balls of dimension `0` are the points. -/
theorem isSubBall_zero_iff : IsSubBall 0 S ↔ ∃ w, S = {w} := by
  rw [isSubBall_iff_exists_affineSubspace]
  constructor
  · rintro ⟨⟨w, hw⟩, A, hA, rfl⟩
    refine ⟨w, eq_singleton_iff_unique_mem.2 ⟨hw, fun w' hw' ↦ Subtype.ext ?_⟩⟩
    have h := AffineSubspace.vsub_mem_direction hw' hw
    rwa [Submodule.finrank_eq_zero.1 hA, Submodule.mem_bot, vsub_eq_zero_iff_eq] at h
  · rintro ⟨w, rfl⟩
    refine ⟨singleton_nonempty w, AffineSubspace.mk' (w : EuclideanSpace 𝕜 q) ⊥, by simp, ?_⟩
    ext w'
    simp [AffineSubspace.mem_mk', sub_eq_zero, Subtype.ext_iff]

/-- The only sub-ball of full dimension is the ball. -/
theorem isSubBall_card_iff : IsSubBall (Fintype.card q) S ↔ S = univ := by
  rw [isSubBall_iff]
  have hcard : finrank 𝕜 (Fin 1 ⊕ q → 𝕜) = Fintype.card q + 1 := by simp [add_comm]
  constructor
  · rintro ⟨-, W, hW, rfl⟩
    rw [Submodule.eq_top_of_finrank_eq (hW.trans hcard.symm), subBall_top]
  · rintro rfl
    exact ⟨⟨⟨0, mem_ball_self one_pos⟩, mem_univ _⟩, ⊤, (finrank_top _ _).trans hcard, subBall_top⟩

/-- A sub-ball of dimension less than the dimension of the ball is the intersection of the ball with
a proper affine subspace. -/
theorem IsSubBall.exists_affineSubspace_ne_top (h : IsSubBall m S) (hm : m < Fintype.card q) :
    ∃ A : AffineSubspace 𝕜 (EuclideanSpace 𝕜 q), A ≠ ⊤ ∧
      (↑) ⁻¹' (A : Set (EuclideanSpace 𝕜 q)) = S := by
  obtain ⟨-, A, hA, hS⟩ := isSubBall_iff_exists_affineSubspace.1 h
  refine ⟨A, ?_, hS⟩
  rintro rfl
  rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace] at hA
  exact hm.ne' hA

/-- **A nonempty intersection of sub-balls is a sub-ball.** -/
theorem IsSubBall.exists_le_isSubBall_inter {m' : ℕ} (h : IsSubBall m S) (h' : IsSubBall m' S')
    (hne : (S ∩ S').Nonempty) : ∃ k ≤ min m m', IsSubBall k (S ∩ S') := by
  obtain ⟨-, W, hW, rfl⟩ := isSubBall_iff.1 h
  obtain ⟨-, W', hW', rfl⟩ := isSubBall_iff.1 h'
  rw [← subBall_inf] at hne ⊢
  obtain ⟨k, hk⟩ := exists_finrank_eq_add_one_of_subBall_nonempty hne
  have h₁ := Submodule.finrank_mono (inf_le_left : W ⊓ W' ≤ W)
  have h₂ := Submodule.finrank_mono (inf_le_right : W ⊓ W' ≤ W')
  exact ⟨k, by omega, isSubBall_iff.2 ⟨hne, W ⊓ W', hk, rfl⟩⟩

/-- A sub-ball contained in a sub-ball of the same dimension is equal to it. -/
theorem IsSubBall.eq_of_subset (h : IsSubBall m S) (h' : IsSubBall m S') (hS : S ⊆ S') :
    S = S' := by
  obtain ⟨hne, W, hW, rfl⟩ := isSubBall_iff.1 h
  obtain ⟨-, W', hW', rfl⟩ := isSubBall_iff.1 h'
  rw [Submodule.eq_of_le_of_finrank_eq ((subBall_subset_subBall_iff hne).1 hS)
    (hW.trans hW'.symm)]

/-- Two distinct sub-balls of the same dimension which meet do so in a sub-ball of smaller
dimension. -/
theorem IsSubBall.exists_lt_isSubBall_inter (h : IsSubBall m S) (h' : IsSubBall m S')
    (hne : (S ∩ S').Nonempty) (hS : S ≠ S') : ∃ k < m, IsSubBall k (S ∩ S') := by
  obtain ⟨k, hk, hS'⟩ := h.exists_le_isSubBall_inter h' hne
  rw [min_self] at hk
  refine ⟨k, hk.lt_of_ne ?_, hS'⟩
  rintro rfl
  exact hS (inter_eq_left.1 (hS'.eq_of_subset h inter_subset_left) |>.antisymm
    (inter_eq_right.1 (hS'.eq_of_subset h' inter_subset_right)))

/-- The action of `PU(1, q)` preserves the sub-balls of each dimension. -/
@[simp]
theorem isSubBall_smul_iff {γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜} :
    IsSubBall m (γ • S) ↔ IsSubBall m S := by
  suffices H : ∀ (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) {S}, IsSubBall m S →
      IsSubBall m (γ • S) from
    ⟨fun h ↦ by simpa using H γ⁻¹ h, H γ⟩
  intro γ S h
  obtain ⟨hne, W, hW, rfl⟩ := isSubBall_iff.1 h
  induction γ using QuotientGroup.induction_on with
  | H g =>
    exact isSubBall_iff.2 ⟨hne.smul_set, _, (finrank_smul_submodule _ W).trans hW,
      (mk_smul_subBall g W).symm⟩

/-- **`PU(1, q)` acts transitively on the sub-balls of each dimension.** -/
theorem IsSubBall.exists_smul_eq (h : IsSubBall m S) (h' : IsSubBall m S') :
    ∃ γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜, γ • S = S' := by
  obtain ⟨hne, W, hW, rfl⟩ := isSubBall_iff.1 h
  obtain ⟨hne', W', hW', rfl⟩ := isSubBall_iff.1 h'
  obtain ⟨g, hg⟩ := exists_smul_submodule_eq hne hne' (hW.trans hW'.symm)
  exact ⟨g, by rw [mk_smul_subBall, hg]⟩

/-- Every sub-ball of dimension `s.card` is carried by an element of `PU(1, q)` to the standard one,
the set of points whose coordinates outside `s` vanish. -/
theorem IsSubBall.exists_smul_eq_subBall_inrCoordinateSubspace {s : Finset q}
    (h : IsSubBall s.card S) :
    ∃ γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜,
      γ • S = subBall (inrCoordinateSubspace 𝕜 s) :=
  h.exists_smul_eq (isSubBall_subBall_inrCoordinateSubspace s)

end TauCeti
