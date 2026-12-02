/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Basic
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.IdentityComponent
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MaximalCompact
public import TauCeti.LinearAlgebra.Matrix.Realify
import TauCeti.Topology.Algebra.OrthogonalGroup
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# The connected components of the general linear group

For `𝕜 = ℝ` or `ℂ` the general linear group `GL(n, 𝕜)` has finitely many connected components
(`Matrix.GeneralLinearGroup.instFiniteConnectedComponents`). Indeed it is locally path connected,
so its connected components are open and form a discrete space, and every `g = k * exp X` of the
Cartan decomposition is joined to its unitary factor `k` by the path `t ↦ k * exp (t X)`
(`Matrix.GeneralLinearGroup.unitaryCartanHomeomorph_mem_connectedComponent`); so the components
are the images of the points of the compact unitary group, and there are finitely many.

Over `ℝ` there are exactly two of them when `n` is nonempty. The unitary factor is then an
orthogonal matrix, of determinant `1` or `-1`, and two orthogonal matrices with the same
determinant are joined by a path of orthogonal matrices
(`TauCeti.Matrix.joined_orthogonalGroup_iff_det_eq`). Conversely the determinant is continuous
and never vanishes on `GL(n, ℝ)`, so it cannot change sign on a connected set. Hence two invertible
real matrices lie in the same component exactly when their determinants have the same sign
(`Matrix.GeneralLinearGroup.mem_connectedComponent_iff_det_mul_pos`), the identity component is
`GL⁺(n, ℝ)`, the subgroup `Matrix.GLPos` of matrices of positive determinant, and it is path
connected. The realified complex general linear group `GL(n, ℂ) ⊆ GL(2n, ℝ)`, the invertible real
matrices commuting with `J`, is path connected (`TauCeti.instPathConnectedSpaceRangeRealify`) and
lies in `GL⁺(2n, ℝ)`. For instance the realified `GL(1, ℂ) ≅ ℂ*`, the matrices
`[[x, -y], [y, x]]` with `(x, y) ≠ (0, 0)`, is connected, whereas `GL(2, ℝ)`, which contains it,
has two components.

## Main results

* `Matrix.GeneralLinearGroup.instFiniteConnectedComponents`: `GL(n, 𝕜)` has finitely many
  connected components.
* `Matrix.GeneralLinearGroup.mem_connectedComponent_iff_det_mul_pos`: two invertible real matrices
  lie in the same connected component exactly when their determinants have the same sign.
* `Matrix.GeneralLinearGroup.connectedComponent_one_eq_GLPos`,
  `Matrix.GeneralLinearGroup.isPathConnected_GLPos`: the identity component of `GL(n, ℝ)` is
  `GL⁺(n, ℝ)`, and it is path connected.
* `Matrix.GeneralLinearGroup.natCard_connectedComponents_real`: for nonempty `n`, `GL(n, ℝ)` has
  exactly two connected components.
* `Matrix.GeneralLinearGroup.range_realify_le_GLPos`: the realified `GL(n, 𝕜)` lies in
  `GL⁺(2n, ℝ)`.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI (the Cartan decomposition on the group level).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace Matrix.GeneralLinearGroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- An invertible matrix lies in the connected component of its unitary polar factor: the Cartan
decomposition `k * exp X` is joined to `k` by the path `t ↦ k * exp (t X)`. -/
theorem unitaryCartanHomeomorph_mem_connectedComponent
    (p : unitarySubgroup (GL n 𝕜) × selfAdjoint (Matrix n n 𝕜)) :
    unitaryCartanHomeomorph n 𝕜 p ∈ connectedComponent (p.1 : GL n 𝕜) := by
  have hc : Continuous fun t : ℝ ↦ unitaryCartanHomeomorph n 𝕜 (p.1, t • p.2) :=
    (unitaryCartanHomeomorph n 𝕜).continuous.comp
      (continuous_const.prodMk (continuous_induced_rng.2
        (continuous_id.smul continuous_const : Continuous fun t : ℝ ↦ t • (p.2 : Matrix n n 𝕜))))
  have h₀ : unitaryCartanHomeomorph n 𝕜 (p.1, (0 : ℝ) • p.2) = p.1 := by
    ext : 1
    simp [val_unitaryCartanHomeomorph_apply]
  have h₁ : unitaryCartanHomeomorph n 𝕜 (p.1, (1 : ℝ) • p.2) = unitaryCartanHomeomorph n 𝕜 p := by
    rw [one_smul]
  rw [← h₁, ← h₀]
  exact (isPreconnected_range hc).subset_connectedComponent (Set.mem_range_self 0)
    (Set.mem_range_self 1)

/-- **`GL(n, 𝕜)` has finitely many connected components**, for `𝕜 = ℝ` or `ℂ`: its components are
open, and each one contains a point of the compact unitary group. -/
instance instFiniteConnectedComponents : Finite (ConnectedComponents (GL n 𝕜)) := by
  have hK : IsCompact (unitarySubgroup (GL n 𝕜) : Set (GL n 𝕜)) :=
    maximal_isCompact_unitarySubgroup.prop
  have himage : ConnectedComponents.mk '' (unitarySubgroup (GL n 𝕜) : Set (GL n 𝕜)) =
      Set.univ := by
    refine Set.eq_univ_of_forall fun c ↦ ?_
    obtain ⟨g, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨p, rfl⟩ := (unitaryCartanHomeomorph n 𝕜).surjective g
    exact ⟨p.1, p.1.property, (ConnectedComponents.coe_eq_coe'.mpr
      (unitaryCartanHomeomorph_mem_connectedComponent p)).symm⟩
  exact Set.finite_univ_iff.mp
    (himage ▸ (hK.image ConnectedComponents.continuous_coe).finite_of_discrete)

/-! ### The two components of the real general linear group -/

section Real

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The invertible real matrices whose determinant has the sign of that of `g` form a clopen set:
the determinant is continuous and never vanishes. -/
private theorem isClopen_setOf_det_mul_pos (g : GL n ℝ) :
    IsClopen {h : GL n ℝ | 0 < (det g : ℝ) * (det h : ℝ)} := by
  have hc : Continuous fun h : GL n ℝ ↦ (det g : ℝ) * (det h : ℝ) :=
    continuous_const.mul (Units.continuous_val.comp GeneralLinearGroup.continuous_det)
  refine ⟨?_, isOpen_lt continuous_const hc⟩
  -- The complement is the open set where the product is negative.
  have hcompl : {h : GL n ℝ | 0 < (det g : ℝ) * (det h : ℝ)}ᶜ =
      {h | (det g : ℝ) * (det h : ℝ) < 0} := by
    ext h
    simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] using
      (mul_ne_zero (det g).ne_zero (det h).ne_zero).le_iff_lt
  rw [← isOpen_compl_iff, hcompl]
  exact isOpen_lt hc continuous_const

/-- Two invertible real matrices in the same connected component have determinants of the same
sign. -/
private theorem det_mul_det_pos_of_mem_connectedComponent {g h : GL n ℝ}
    (hh : h ∈ connectedComponent g) : 0 < (det g : ℝ) * (det h : ℝ) :=
  (isClopen_setOf_det_mul_pos g).connectedComponent_subset (mul_self_pos.2 (det g).ne_zero) hh

/-- **The connected components of `GL(n, ℝ)`**: two invertible real matrices lie in the same
connected component exactly when their determinants have the same sign. -/
theorem mem_connectedComponent_iff_det_mul_pos {g h : GL n ℝ} :
    h ∈ connectedComponent g ↔ 0 < (det g : ℝ) * (det h : ℝ) := by
  refine ⟨det_mul_det_pos_of_mem_connectedComponent, fun hgh ↦ ?_⟩
  -- Each matrix lies in the component of its orthogonal polar factor, whose determinant `±1` has
  -- the same sign as its own; so the two orthogonal factors have the same determinant.
  obtain ⟨p, rfl⟩ := (unitaryCartanHomeomorph n ℝ).surjective g
  obtain ⟨q, rfl⟩ := (unitaryCartanHomeomorph n ℝ).surjective h
  have hp := unitaryCartanHomeomorph_mem_connectedComponent p
  have hq := unitaryCartanHomeomorph_mem_connectedComponent q
  have hpq : (p.1 : GL n ℝ) ∈ connectedComponent (q.1 : GL n ℝ) := by
    have hp₁ := mem_unitarySubgroup_iff_mem_orthogonalGroup.1 p.1.property
    have hq₁ := mem_unitarySubgroup_iff_mem_orthogonalGroup.1 q.1.property
    have hdet : ((q.1 : GL n ℝ) : Matrix n n ℝ).det = ((p.1 : GL n ℝ) : Matrix n n ℝ).det := by
      have h₁ := det_mul_det_pos_of_mem_connectedComponent hp
      have h₂ := det_mul_det_pos_of_mem_connectedComponent hq
      simp only [val_det_apply] at h₁ h₂ hgh
      have hpos : 0 < ((q.1 : GL n ℝ) : Matrix n n ℝ).det * ((p.1 : GL n ℝ) : Matrix n n ℝ).det :=
        (mul_pos_iff_of_pos_right (pow_pos hgh 2)).1
          (by linear_combination mul_pos (mul_pos h₁ h₂) hgh)
      rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hq₁ with hq' | hq' <;>
        rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hp₁ with hp' | hp' <;>
        rw [hp', hq'] at hpos ⊢ <;> norm_num at hpos
    -- Orthogonal matrices of the same determinant are joined by a path of orthogonal matrices,
    -- which is a path in `GL(n, ℝ)`.
    have hJ := (TauCeti.Matrix.joined_orthogonalGroup_iff_det_eq (A := ⟨_, hq₁⟩)
      (B := ⟨_, hp₁⟩)).2 hdet |>.map Unitary.continuous_toUnits
    rw [show Unitary.toUnits ⟨_, hq₁⟩ = q.1 from Units.ext (Unitary.val_toUnits_apply _),
      show Unitary.toUnits ⟨_, hp₁⟩ = p.1 from Units.ext (Unitary.val_toUnits_apply _)] at hJ
    exact pathComponent_subset_component _ (mem_pathComponent_iff.2 hJ)
  rw [← connectedComponent_eq hp, ← connectedComponent_eq hpq]
  exact hq

/-- **The identity component of `GL(n, ℝ)` is `GL⁺(n, ℝ)`**, the subgroup of invertible matrices
of positive determinant. -/
theorem connectedComponent_one_eq_GLPos :
    connectedComponent (1 : GL n ℝ) = (GLPos n ℝ : Set (GL n ℝ)) := by
  ext g
  simp [mem_connectedComponent_iff_det_mul_pos, mem_glpos]

/-- `GL⁺(n, ℝ)` is path connected. -/
theorem isPathConnected_GLPos : IsPathConnected (GLPos n ℝ : Set (GL n ℝ)) := by
  rw [← connectedComponent_one_eq_GLPos, ← pathComponent_eq_connectedComponent]
  exact isPathConnected_pathComponent

/-- `GL⁺(n, ℝ)` is path connected, as a topological group in its own right. -/
instance instPathConnectedSpaceGLPos : PathConnectedSpace (GLPos n ℝ) :=
  isPathConnected_iff_pathConnectedSpace.1 isPathConnected_GLPos

/-- **`GL(n, ℝ)` has exactly two connected components** for nonempty `n`: the matrices of positive
and those of negative determinant. -/
theorem natCard_connectedComponents_real [Nonempty n] :
    Nat.card (ConnectedComponents (GL n ℝ)) = 2 := by
  obtain ⟨r, hr⟩ := det_surjective (n := n) (R := ℝ) (-1)
  refine Nat.card_eq_two_iff.2 ⟨(1 : GL n ℝ), r, ?_, Set.eq_univ_of_forall fun c ↦ ?_⟩
  · rw [Ne, ConnectedComponents.coe_eq_coe', mem_connectedComponent_iff_det_mul_pos, hr]
    norm_num
  obtain ⟨g, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, ConnectedComponents.coe_eq_coe',
    ConnectedComponents.coe_eq_coe', mem_connectedComponent_iff_det_mul_pos,
    mem_connectedComponent_iff_det_mul_pos, map_one, hr]
  rcases (det g).ne_zero.lt_or_gt with hg | hg
  · exact Or.inr (by simpa using hg)
  · exact Or.inl (by simpa using hg)

end Real

/-- **The realified `GL(n, 𝕜)` lies in `GL⁺(2n, ℝ)`**: the realification of an invertible matrix
has positive determinant. For `𝕜 = ℂ` the realified group is the subgroup of invertible real
matrices commuting with `J`, which therefore lies in the identity component of `GL(2n, ℝ)`. -/
theorem range_realify_le_GLPos : (realify n 𝕜).range ≤ GLPos (n ⊕ n) ℝ := by
  rintro _ ⟨A, rfl⟩
  rw [mem_glpos, val_det_apply, coe_realify, det_realify]
  exact RCLike.normSq_pos.2 A.det_ne_zero

end Matrix.GeneralLinearGroup
