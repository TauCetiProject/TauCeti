/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.FiniteModel
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Topology.Algebra.Group.Subgroup.MaximalCompact

/-!
# Conjugacy of the maximal compact subgroups of a closed self-adjoint matrix group

Let `H` be a closed subgroup of `GL n 𝕜`, for `𝕜 = ℝ` or `ℂ`, stable under the conjugate transpose
and with finitely many connected components. Every compact subgroup of `H` is conjugate in `H` into
the subgroup `H ∩ U(n)` of unitary elements. So the maximal compact subgroups of `H` are the
conjugates of `H ∩ U(n)`. The first statement passes to the finite central covers of `H`, that is to
the topological groups with a global matrix-cover model.

## Main results

* `Subgroup.exists_mem_conj_smul_le_unitarySubgroup_of_isClosed`,
  `Subgroup.exists_conj_smul_le_unitarySubgroup_subgroupOf_of_isClosed`: every compact subgroup of
  `H` is conjugate in `H` into the unitary elements of `H`.
* `Subgroup.maximal_isCompact_iff_of_isClosed`: the maximal compact subgroups of `H` are the
  conjugates of its subgroup of unitary elements.
* `TauCeti.FiniteCartanMatrixModel.exists_conj_smul_le_compactSubgroup`: every compact subgroup of a
  group with a global matrix-cover model is conjugate into the compact subgroup `π⁻¹(H ∩ O(N))`.

## Proof

This is the minimal-vector argument of Kempf and Ness, in its form for real groups due to Richardson
and Slodowy, applied to the action of `H` on the pairs `(x, x⁻¹)`. The theory of minimal vectors of
a linear group on a real inner product space is in
`TauCeti.Analysis.InnerProductSpace.KempfNess.Basic`; the direct argument below does not use it.

Let `L ≤ H` be compact. In `GL n 𝕜` there is a `b` with `b L b⁻¹` unitary
(`Matrix.GeneralLinearGroup.exists_conj_smul_le_unitarySubgroup`). For the Frobenius norm, the
function `F x = ‖x‖ ^ 2 + ‖x⁻¹‖ ^ 2` has compact sublevel sets, so it has a minimum on the closed
set `H b⁻¹`, at `x` say. For `l ∈ L` the element `g = (x b) l (x b)⁻¹` of `H` satisfies
`g x = x (b l b⁻¹)`, hence `F (g x) = F x`. Write `g = k p²` with `k` unitary and `p ∈ H` Hermitian,
by the polar decomposition of `H`. Then `F (p² x) = F x ≤ F (p x)`. But `F` is strictly convex along
`x`, `p x`, `p² x`, in the sense that
`‖p² x - x‖ ^ 2 = ‖p² x‖ ^ 2 + ‖x‖ ^ 2 - 2 ‖p x‖ ^ 2`, and likewise for the inverses. So `p² = 1`
and `g = k` is unitary.

## References

* R. W. Richardson and P. J. Slodowy, *Minimum vectors for real reductive algebraic groups*, Journal
  of the London Mathematical Society (2) 42 (1990), 409–429, for the method of the proof.
* G. Kempf and L. Ness, *The length of vectors in representation spaces*, in: Algebraic Geometry
  (Copenhagen 1978), Lecture Notes in Mathematics 732, Springer, 1979, 233–243, for the original
  form of the method, over `ℂ`.
* G. D. Mostow, *Self-adjoint groups*, Annals of Mathematics (2) 62 (1955), 44–55, for the polar
  decomposition of a self-adjoint group.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Academic Press, 1978,
  Chapter VI, §2, for the statement of the theorem in the semisimple case. The proof there is
  different: it uses a fixed point of the compact group in the symmetric space.
-/

public section

open Matrix Matrix.GeneralLinearGroup TauCeti

open scoped Pointwise Matrix.Norms.Frobenius InnerProductSpace

namespace Subgroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- A nonempty closed set of invertible matrices contains a matrix `x` for which
`‖x‖ ^ 2 + ‖x⁻¹‖ ^ 2` is least. -/
private theorem exists_forall_frobenius_norm_sq_add_le {S : Set (GL n 𝕜)} (hS : IsClosed S)
    (hne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ‖x.val‖ ^ 2 + ‖(x⁻¹).val‖ ^ 2 ≤ ‖y.val‖ ^ 2 + ‖(y⁻¹).val‖ ^ 2 := by
  have : ProperSpace (Matrix n n 𝕜) := FiniteDimensional.proper_rclike 𝕜 _
  let f : GL n 𝕜 → ℝ := fun x ↦ ‖x.val‖ ^ 2 + ‖(x⁻¹).val‖ ^ 2
  have hf : Continuous f := (Units.continuous_val.norm.pow 2).add
    ((Units.continuous_val.comp continuous_inv).norm.pow 2)
  obtain ⟨x₀, hx₀⟩ := hne
  -- the matrices with `f x ≤ f x₀` form a compact set, since `x` and `x⁻¹` are bounded there
  have hB := isCompact_closedBall (0 : Matrix n n 𝕜) √(f x₀)
  have hK : IsCompact {x | f x ≤ f x₀} := by
    refine ((Units.isClosedEmbedding_embedProduct (α := Matrix n n 𝕜)).isCompact_preimage
      (hB.prod (hB.image MulOpposite.continuous_op))).of_isClosed_subset
      (isClosed_le hf continuous_const) fun x hx ↦ ?_
    rw [Set.mem_preimage, Units.embedProduct_apply]
    refine Set.mk_mem_prod ?_ (Set.mem_image_of_mem _ ?_)
    · exact mem_closedBall_zero_iff.2
        (Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans hx))
    · exact mem_closedBall_zero_iff.2
        (Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans hx))
  obtain ⟨x, ⟨hx, hxS⟩, hmin⟩ := (hK.inter_right hS).exists_isMinOn ⟨x₀, le_refl (f x₀), hx₀⟩
    hf.continuousOn
  refine ⟨x, hxS, fun y hy ↦ ?_⟩
  rcases le_total (f y) (f x₀) with h | h
  exacts [hmin ⟨h, hy⟩, hx.trans h]

/-- Multiplication by unitary matrices on both sides preserves `‖x‖ ^ 2 + ‖x⁻¹‖ ^ 2`. -/
private theorem frobenius_norm_sq_add_unitary_mul_mul {u v : GL n 𝕜}
    (hu : u ∈ unitarySubgroup (GL n 𝕜)) (hv : v ∈ unitarySubgroup (GL n 𝕜)) (x : GL n 𝕜) :
    ‖(u * (x * v)).val‖ ^ 2 + ‖((u * (x * v))⁻¹).val‖ ^ 2 = ‖x.val‖ ^ 2 + ‖(x⁻¹).val‖ ^ 2 := by
  have hl {w : GL n 𝕜} (hw : w ∈ unitarySubgroup (GL n 𝕜)) (y : Matrix n n 𝕜) :
      ‖w.val * y‖ = ‖y‖ :=
    UnitaryGroup.frobenius_norm_mul_left ⟨w.val, mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hw⟩ y
  have hr {w : GL n 𝕜} (hw : w ∈ unitarySubgroup (GL n 𝕜)) (y : Matrix n n 𝕜) :
      ‖y * w.val‖ = ‖y‖ :=
    UnitaryGroup.frobenius_norm_mul_right
      ⟨w.val, mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hw⟩ y
  simp only [_root_.mul_inv_rev, Units.val_mul, hl hu, hr hv, hl (inv_mem hv), hr (inv_mem hu)]

/-- Let `p` be Hermitian and write `F x = ‖x‖ ^ 2 + ‖x⁻¹‖ ^ 2`. If `F x ≤ F (p x)` and
`F (p² x) ≤ F x`, then `p² = 1`. -/
private theorem mul_self_eq_one_of_frobenius_norm_sq_add_le {p x : GL n 𝕜}
    (hp : p.val.IsHermitian)
    (h₁ : ‖x.val‖ ^ 2 + ‖(x⁻¹).val‖ ^ 2 ≤ ‖(p * x).val‖ ^ 2 + ‖((p * x)⁻¹).val‖ ^ 2)
    (h₂ : ‖(p * p * x).val‖ ^ 2 + ‖((p * p * x)⁻¹).val‖ ^ 2 ≤ ‖x.val‖ ^ 2 + ‖(x⁻¹).val‖ ^ 2) :
    p * p = 1 := by
  have hp' : (p⁻¹).val.IsHermitian := by
    rw [coe_units_inv]
    exact hp.inv
  have hinv (y : GL n 𝕜) (q : GL n 𝕜) (hq : (q⁻¹).val.IsHermitian) :
      ‖((q * y)⁻¹).val‖ = ‖(q⁻¹).val * (y⁻¹).valᴴ‖ := by
    rw [← frobenius_norm_conjTranspose, _root_.mul_inv_rev, Units.val_mul, conjTranspose_mul, hq.eq]
  have e₁ := hp.frobenius_norm_mul_mul_sub_sq x.val
  have e₂ := hp'.frobenius_norm_mul_mul_sub_sq (x⁻¹).valᴴ
  have e₃ : ‖((p * p * x)⁻¹).val‖ = ‖(p⁻¹).val * ((p⁻¹).val * (x⁻¹).valᴴ)‖ := by
    rw [mul_assoc, hinv _ _ hp', _root_.mul_inv_rev, Units.val_mul, conjTranspose_mul, hp'.eq]
  rw [hinv x p hp'] at h₁
  rw [e₃] at h₂
  rw [← frobenius_norm_conjTranspose (x⁻¹).val] at h₁ h₂
  rw [Units.val_mul] at h₁
  rw [mul_assoc, Units.val_mul, Units.val_mul] at h₂
  have h0 : ‖p.val * (p.val * x.val) - x.val‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖p.val * (p.val * x.val) - x.val‖,
      sq_nonneg ‖(p⁻¹).val * ((p⁻¹).val * (x⁻¹).valᴴ) - (x⁻¹).valᴴ‖]
  have h := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0))
  refine mul_right_cancel (b := x) (Units.ext ?_)
  rw [mul_assoc, Units.val_mul, Units.val_mul, h, one_mul]

variable {H : Subgroup (GL n 𝕜)}

/-- **Every compact subgroup of `H` is conjugate by an element of `H` to a group of unitary
matrices**, for a closed subgroup `H` of `GL n 𝕜` stable under the conjugate transpose, with
finitely many connected components. Here the compact group is a subgroup of `GL n 𝕜`. -/
theorem exists_mem_conj_smul_le_unitarySubgroup_of_isClosed (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) {L : Subgroup (GL n 𝕜)}
    (hLH : L ≤ H) (hL : IsCompact (L : Set (GL n 𝕜))) :
    ∃ g ∈ H, MulAut.conj g • L ≤ unitarySubgroup (GL n 𝕜) := by
  obtain ⟨b, hb⟩ := exists_conj_smul_le_unitarySubgroup hL
  -- a point `x` of the coset `H b⁻¹` minimizing `‖x‖ ^ 2 + ‖x⁻¹‖ ^ 2`
  obtain ⟨x, hx, hmin⟩ := exists_forall_frobenius_norm_sq_add_le
    (hH.preimage (continuous_id.mul continuous_const : Continuous (· * b)))
    ⟨b⁻¹, by simp⟩
  refine ⟨x * b, hx, ?_⟩
  intro g hg
  rw [mem_conj_smul] at hg
  have hu : x⁻¹ * g * x ∈ unitarySubgroup (GL n 𝕜) :=
    hb ((mem_conj_smul _ _ _).2 (by simpa [mul_assoc] using hg))
  have hgH : g ∈ H := by
    simpa [mul_assoc] using H.mul_mem (H.mul_mem hx (hLH hg)) (H.inv_mem hx)
  have hgx : g * x = x * (x⁻¹ * g * x) := by simp [mul_assoc]
  -- the polar decomposition `g = k p²` in `H`
  obtain ⟨⟨k, X⟩, hkX, -⟩ := H.existsUnique_unitary_mul_exp_of_isClosed hH hstar hfin hgH
  obtain ⟨hXh, hXe⟩ := mem_hermitianLieSubmodule_iff.1 X.property
  obtain ⟨p, hpH, hp⟩ := hXe (1 / 2)
  have hpp : (p * p).val = NormedSpace.exp X.val := by
    rw [Units.val_mul, hp, ← Matrix.exp_add_of_commute _ _ (.refl _), ← add_smul]
    norm_num
  have hg' : g = Unitary.toUnits k.val * (p * p) :=
    Units.ext (hkX.trans (by rw [Units.val_mul, hpp, Unitary.val_toUnits_apply]))
  have hk : Unitary.toUnits k.val ∈ unitarySubgroup (GL n 𝕜) :=
    mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 k.val.property
  have hph : p.val.IsHermitian := by
    rw [hp]
    exact (hXh.smul (IsSelfAdjoint.all _)).exp
  have hpp1 : p * p = 1 := by
    refine mul_self_eq_one_of_frobenius_norm_sq_add_le (x := x) hph
      (hmin _ (by simpa [mul_assoc] using H.mul_mem hpH hx)) (le_of_eq ?_)
    rw [← frobenius_norm_sq_add_unitary_mul_mul (inv_mem hk) hu x, ← hgx, hg',
      mul_assoc _ (p * p), inv_mul_cancel_left]
  rwa [hg', hpp1, mul_one]

/-- **Every compact subgroup of `H` is conjugate in `H` into the unitary elements of `H`**, for a
closed subgroup `H` of `GL n 𝕜` stable under the conjugate transpose, with finitely many connected
components. -/
theorem exists_conj_smul_le_unitarySubgroup_subgroupOf_of_isClosed
    (hH : IsClosed (H : Set (GL n 𝕜))) (hstar : ∀ g ∈ H, star g ∈ H)
    (hfin : Finite (ConnectedComponents H)) {L : Subgroup H} (hL : IsCompact (L : Set H)) :
    ∃ g : H, MulAut.conj g • L ≤ (unitarySubgroup (GL n 𝕜)).subgroupOf H := by
  obtain ⟨g, hg, h⟩ := exists_mem_conj_smul_le_unitarySubgroup_of_isClosed hH hstar hfin
    (map_subtype_le L) (isCompact_map hL H.subtype continuous_subtypeVal)
  refine ⟨⟨g, hg⟩, ?_⟩
  rwa [← comap_subtype, ← map_le_iff_le_comap, map_conj_smul, subtype_apply]

/-- **The maximal compact subgroups of `H` are the conjugates of its unitary part**, for a closed
subgroup `H` of `GL n 𝕜` stable under the conjugate transpose, with finitely many connected
components. -/
theorem maximal_isCompact_iff_of_isClosed (hH : IsClosed (H : Set (GL n 𝕜)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) {K : Subgroup H} :
    Maximal (fun L : Subgroup H ↦ IsCompact (L : Set H)) K ↔
      ∃ g : H, K = MulAut.conj g • (unitarySubgroup (GL n 𝕜)).subgroupOf H :=
  maximal_isCompact_iff_exists_eq_conj_smul
    (maximal_isCompact_unitarySubgroup_subgroupOf_of_isClosed hH hstar hfin)
    fun _ ↦ exists_conj_smul_le_unitarySubgroup_subgroupOf_of_isClosed hH hstar hfin

end Subgroup

namespace TauCeti.FiniteCartanMatrixModel

variable {G : Type*} [Group G] [TopologicalSpace G] (M : FiniteCartanMatrixModel G)

/-- **Every compact subgroup of `G` is conjugate into the compact subgroup `K = π⁻¹(H ∩ O(N))`** of
a global matrix-cover model of `G`. -/
theorem exists_conj_smul_le_compactSubgroup {L : Subgroup G} (hL : IsCompact (L : Set G)) :
    ∃ g : G, MulAut.conj g • L ≤ M.compactSubgroup := by
  obtain ⟨h, hh⟩ := Subgroup.exists_conj_smul_le_unitarySubgroup_subgroupOf_of_isClosed M.isClosed
    M.star_mem M.finite_connectedComponents (Subgroup.isCompact_map hL M.π M.continuous_π)
  obtain ⟨g, rfl⟩ := M.surjective h
  have hK : M.compactSubgroup =
      ((unitarySubgroup (GL (Fin M.N) ℝ)).subgroupOf M.H).comap M.π := by
    ext x
    rw [M.mem_compactSubgroup_iff, Subgroup.mem_comap, Subgroup.mem_subgroupOf]
  refine ⟨g, ?_⟩
  rwa [hK, ← Subgroup.map_le_iff_le_comap, Subgroup.map_conj_smul]

end TauCeti.FiniteCartanMatrixModel
