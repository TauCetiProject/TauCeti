/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Basic
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.IdentityComponent
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MaximalCompact

/-!
# The connected components of the general linear group

For `𝕜 = ℝ` or `ℂ` the general linear group `GL(n, 𝕜)` has finitely many connected components
(`Matrix.GeneralLinearGroup.instFiniteConnectedComponents`). Indeed it is locally path connected,
so its connected components are open and form a discrete space, and every `g = k * exp X` of the
Cartan decomposition is joined to its unitary factor `k` by the path `t ↦ k * exp (t X)`
(`Matrix.GeneralLinearGroup.unitaryCartanHomeomorph_mem_connectedComponent`); so the components
are the images of the points of the compact unitary group, and there are finitely many.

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

end Matrix.GeneralLinearGroup
