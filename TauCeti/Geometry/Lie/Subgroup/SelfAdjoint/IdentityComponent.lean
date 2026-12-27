/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Geometry.Lie.Exponential.Units.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Analysis.Matrix.Cartan.Basic
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Basic

/-!
# The identity component of a self-adjoint linear group

Let `G` be a transpose-stable subgroup of `GL m ℝ` that contains `exp (t x)` for every real `t`
whenever it contains `exp x` with `x` symmetric. Every `g ∈ G` is `k * exp X` with `k ∈ G`
orthogonal and `X` symmetric in the Lie algebra of `G`, and `k` depends continuously on `g`. So the
orthogonal elements of the identity component `G⁰` form the identity component of the orthogonal
part of `G`: with `K = G ⊓ unitarySubgroup (GL m ℝ)`, `G⁰ ∩ K = K⁰`.

## Main results

* `Subgroup.ambientConnectedComponentOfOne_inf_unitarySubgroup`: `G⁰ ∩ K = K⁰`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VII §2.
-/

public section

open Matrix Matrix.GeneralLinearGroup

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {m : Type*} [Fintype m] [DecidableEq m] {G : Subgroup (GL m ℝ)}

/-- **The orthogonal part of the identity component is connected**: let `G` be a transpose-stable
subgroup of `GL m ℝ` that contains `exp (t x)` for every real `t` whenever it contains `exp x` with
`x` symmetric. The orthogonal elements of the identity component of `G` are the elements of the
identity component of `G ⊓ unitarySubgroup (GL m ℝ)`. -/
theorem ambientConnectedComponentOfOne_inf_unitarySubgroup (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G) :
    G.ambientConnectedComponentOfOne ⊓ unitarySubgroup (GL m ℝ) =
      (G ⊓ unitarySubgroup (GL m ℝ)).ambientConnectedComponentOfOne := by
  refine le_antisymm (fun k hk ↦ ?_) (le_inf
    (le_ambientConnectedComponentOfOne ((ambientConnectedComponentOfOne_le _).trans inf_le_left))
    ((ambientConnectedComponentOfOne_le _).trans inf_le_right))
  -- `f` takes the orthogonal factor of the polar decomposition.
  let f : GL m ℝ → GL m ℝ := fun g ↦ ((unitaryCartanHomeomorph m ℝ).symm g).1
  have hf : Continuous f := continuous_subtypeVal.comp
    (continuous_fst.comp (unitaryCartanHomeomorph m ℝ).symm.continuous)
  have hfk {k : GL m ℝ} (hk : k ∈ unitarySubgroup (GL m ℝ)) {X : Matrix m m ℝ}
      (hX : IsSelfAdjoint X) : f (k * TauCeti.expUnit X) = k := by
    have h : unitaryCartanHomeomorph m ℝ (⟨k, hk⟩, ⟨X, hX⟩) = k * TauCeti.expUnit X :=
      Units.ext (by rw [val_unitaryCartanHomeomorph_apply, Units.val_mul, TauCeti.expUnit_coe])
    rw [← h]
    simp only [f, Homeomorph.symm_apply_apply]
  have hf1 {k : GL m ℝ} (hk : k ∈ unitarySubgroup (GL m ℝ)) : f k = k := by
    simpa using hfk hk (X := 0) (.zero _)
  have hfG : Set.MapsTo f G (G ⊓ unitarySubgroup (GL m ℝ) : Subgroup (GL m ℝ)) := by
    intro g hg
    obtain ⟨⟨k, X⟩, ⟨hk, -, hX, rfl⟩, -⟩ := existsUnique_mul_expUnit_of_star_mem hstar hexp hg
    rwa [hfk (mem_inf.1 hk).2 (by
      rwa [isSelfAdjoint_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial])]
  have h := (hf.continuousOn.mapsTo_connectedComponentIn G.one_mem).mono_right
    (connectedComponentIn_mono _ (Set.mapsTo_iff_image_subset.1 hfG))
  rw [hf1 (one_mem _), ← coe_ambientConnectedComponentOfOne,
    ← coe_ambientConnectedComponentOfOne] at h
  simpa only [hf1 (mem_inf.1 hk).2, SetLike.mem_coe] using h (mem_inf.1 hk).1

end Subgroup
