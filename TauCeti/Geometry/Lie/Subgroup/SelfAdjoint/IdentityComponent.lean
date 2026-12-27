/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Geometry.Lie.Exponential.Units.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Analysis.Matrix.Cartan.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# The identity component of a self-adjoint linear group

Let `𝕜` be `ℝ` or `ℂ`, and `G` a subgroup of `GL m 𝕜` that is stable under the conjugate transpose
and contains `exp (t x)` for every real `t` whenever it contains `exp x` with `x` Hermitian. Every
`g ∈ G` is `k * exp X` with `k ∈ G` unitary and `X` Hermitian in the Lie algebra of `G`, and `k`
depends continuously on `g`. So the unitary elements of the identity component `G⁰` form the
identity component of the unitary part of `G`: with `K = G ⊓ unitarySubgroup (GL m 𝕜)`,
`G⁰ ∩ K = K⁰`.

## Main results

* `Subgroup.ambientConnectedComponentOfOne_inf_unitarySubgroup`: `G⁰ ∩ K = K⁰`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VII §2.
-/

public section

open Matrix Matrix.GeneralLinearGroup

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [RCLike 𝕜] {G : Subgroup (GL m 𝕜)}

/-- **The unitary part of the identity component is connected**: let `G` be a subgroup of `GL m 𝕜`,
for `𝕜 = ℝ` or `ℂ`, that is stable under the conjugate transpose and contains `exp (t x)` for every
real `t` whenever it contains `exp x` with `x` Hermitian. The unitary elements of the identity
component of `G` are the elements of the identity component of `G ⊓ unitarySubgroup (GL m 𝕜)`. -/
theorem ambientConnectedComponentOfOne_inf_unitarySubgroup (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m 𝕜, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G) :
    G.ambientConnectedComponentOfOne ⊓ unitarySubgroup (GL m 𝕜) =
      (G ⊓ unitarySubgroup (GL m 𝕜)).ambientConnectedComponentOfOne := by
  refine le_antisymm (fun k hk ↦ ?_) (le_inf
    (le_ambientConnectedComponentOfOne ((ambientConnectedComponentOfOne_le _).trans inf_le_left))
    ((ambientConnectedComponentOfOne_le _).trans inf_le_right))
  -- `f` takes the unitary factor of the polar decomposition.
  let f : GL m 𝕜 → GL m 𝕜 := fun g ↦ ((unitaryCartanHomeomorph m 𝕜).symm g).1
  have hf : Continuous f := continuous_subtypeVal.comp
    (continuous_fst.comp (unitaryCartanHomeomorph m 𝕜).symm.continuous)
  have hfk {k : GL m 𝕜} (hk : k ∈ unitarySubgroup (GL m 𝕜)) {X : Matrix m m 𝕜}
      (hX : IsSelfAdjoint X) : f (k * TauCeti.expUnit X) = k := by
    have h : unitaryCartanHomeomorph m 𝕜 (⟨k, hk⟩, ⟨X, hX⟩) = k * TauCeti.expUnit X :=
      Units.ext (by rw [val_unitaryCartanHomeomorph_apply, Units.val_mul, TauCeti.expUnit_coe])
    rw [← h]
    simp only [f, Homeomorph.symm_apply_apply]
  have hf1 {k : GL m 𝕜} (hk : k ∈ unitarySubgroup (GL m 𝕜)) : f k = k := by
    simpa using hfk hk (X := 0) (.zero _)
  have hfG : Set.MapsTo f G (G ⊓ unitarySubgroup (GL m 𝕜) : Subgroup (GL m 𝕜)) := by
    intro g hg
    obtain ⟨⟨u, X⟩, hg', -⟩ := G.existsUnique_unitary_mul_exp hstar hexp hg
    have hu : Unitary.toUnits (u : unitary (Matrix m m 𝕜)) ∈ unitarySubgroup (GL m 𝕜) :=
      TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 u.val.property
    have h : g =
        Unitary.toUnits (u : unitary (Matrix m m 𝕜)) * TauCeti.expUnit (X : Matrix m m 𝕜) :=
      Units.ext (by simpa [TauCeti.expUnit_coe] using hg')
    rw [h, hfk hu X.val.property]
    exact mem_inf.2 ⟨u.property, hu⟩
  have h := (hf.continuousOn.mapsTo_connectedComponentIn G.one_mem).mono_right
    (connectedComponentIn_mono _ (Set.mapsTo_iff_image_subset.1 hfG))
  rw [hf1 (one_mem _), ← coe_ambientConnectedComponentOfOne,
    ← coe_ambientConnectedComponentOfOne] at h
  simpa only [hf1 (mem_inf.1 hk).2, SetLike.mem_coe] using h (mem_inf.1 hk).1

end Subgroup
