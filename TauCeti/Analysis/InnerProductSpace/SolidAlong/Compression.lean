/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Analysis.InnerProductSpace.SolidAlong
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.CoordinateMap
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Compression

/-!
# Compression of a solid set in one direction

In a finite-dimensional inner product space, let `Y` be a set which is solid along the unit vector
`e`, with respect to the point `c` (`TauCeti.IsSolidAlong`), and on which `t = ⟪e, x - c⟫` is
bounded above. In the other directions and for `t → -∞` the set may be unbounded. For
`0 ≤ a ≤ b < b'`, there is a smooth injective map, with invertible derivatives, which fixes the
points with `t ≤ b` and maps the part `{a < t}` of `Y` into its part `{a < t < b'}`, however long
`Y` is in the direction `e`.

## Main results

* `TauCeti.IsSolidAlong.exists_contDiff_mapsTo`: the existence of such a compression.
-/

public section

open Module Set
open scoped ContDiff RealInnerProductSpace

namespace TauCeti

/-- **Compression of a solid set.** In a finite-dimensional inner product space, let `Y` be a set,
solid along the unit vector `e`, on which `t = ⟪e, x - c⟫` is bounded above, and let
`0 ≤ a ≤ b < b'`. There is a smooth injective map `Φ`, with invertible derivatives, which fixes the
points with `t ≤ b` and maps the part `{a < t}` of `Y` into its part `{a < t < b'}`. For a bounded
set the hypothesis `hYb` is `Bornology.IsBounded.exists_forall_inner_sub_le`. -/
theorem IsSolidAlong.exists_contDiff_mapsTo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {c e : E} {Y : Set E}
    (hY : IsSolidAlong c e Y) (hYb : ∃ q : ℝ, ∀ x ∈ Y, ⟪e, x - c⟫ ≤ q) (he : ‖e‖ = 1)
    {a b b' : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < b') :
    ∃ Φ : E → E, ContDiff ℝ ∞ Φ ∧ (∀ x, (fderiv ℝ Φ x).det ≠ 0) ∧ Function.Injective Φ ∧
      (∀ x, ⟪e, x - c⟫ ≤ b → Φ x = x) ∧
      MapsTo Φ (Y ∩ {x | a < ⟪e, x - c⟫}) (Y ∩ {x | ⟪e, x - c⟫ ∈ Ioo a b'}) := by
  classical
  obtain ⟨q, hq⟩ := hYb
  obtain ⟨φ, hφ, hφ', hφle, hid, hmaps⟩ := exists_contDiff_deriv_pos_eqOn_Iic_mapsTo_Iio hb q
  have hmono := strictMono_of_deriv_pos hφ'
  -- `Φ` applies `φ` to the coordinate along `e`, in an orthonormal basis which contains `e`.
  obtain ⟨u, B, hu, hB⟩ := Orthonormal.exists_orthonormalBasis_extension (𝕜 := ℝ) (v := {e})
    (orthonormal_subsingleton_iff.2 (by simp [he]))
  let j : u := ⟨e, hu rfl⟩
  have hj : B j = e := by rw [hB]
  let χ := (B.toBasis.centeredCoords c).toOpenPartialHomeomorph
  let ψ : u → ℝ → ℝ := Function.update (fun _ => id) j φ
  have hΦ (x : E) : χ.coordMap ψ x = x + (φ ⟪e, x - c⟫ - ⟪e, x - c⟫) • e := by
    rw [B.toBasis.coordMap_centeredCoords_update c j φ x, B.coe_toBasis_repr_apply,
      B.repr_apply_apply, B.coe_toBasis, hj]
  have hinner (x : E) : ⟪e, χ.coordMap ψ x - c⟫ = φ ⟪e, x - c⟫ := by
    rw [hΦ, add_sub_right_comm, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  have hs : χ.source = univ := Homeomorph.toOpenPartialHomeomorph_source _
  have ht (y : u → ℝ) : y ∈ χ.target := by
    rw [Homeomorph.toOpenPartialHomeomorph_target]
    exact mem_univ y
  have hχ : ContDiffOn ℝ ∞ χ χ.source := (B.toBasis.contDiff_centeredCoords c).contDiffOn
  have hχ' : ContDiffOn ℝ ∞ χ.symm χ.target :=
    (B.toBasis.contDiff_centeredCoords_symm c).contDiffOn
  -- Each property of `ψ` holds for `φ` and for the identity.
  have hψ {P : (ℝ → ℝ) → Prop} (h : P φ) (hid : P id) (i : u) : P (ψ i) := by
    rcases eq_or_ne i j with rfl | hi
    · simpa [ψ] using h
    · simpa [ψ, hi] using hid
  refine ⟨χ.coordMap ψ,
    contDiffOn_univ.1 (hs ▸ χ.contDiffOn_coordMap hχ hχ' (fun _ _ => ht _) (hψ hφ contDiff_id)),
    fun x => χ.det_fderiv_coordMap_ne_zero (by simp) hχ hχ' (hs ▸ mem_univ x) (ht _)
      fun i => hψ (P := fun φ => ∀ t, deriv φ t ≠ 0) (fun t => (hφ' t).ne') (by simp) i _,
    injOn_univ.1 (hs ▸ χ.injOn_coordMap (fun _ _ => ht _)
      (hψ hmono.injective Function.injective_id)),
    fun x hx => by rw [hΦ, hid _ hx, sub_self, zero_smul, add_zero], fun x ⟨hxY, hax⟩ => ?_⟩
  rw [mem_ofPred_eq] at hax
  have haφ : a < φ ⟪e, x - c⟫ := (hid a hab).symm.trans_lt (hmono hax)
  refine ⟨hΦ x ▸ hY.add_smul_mem hxY (ha.trans haφ.le) (hφle _), ?_⟩
  rw [mem_ofPred_eq, hinner]
  exact ⟨haφ, hmaps (hq x hxY)⟩

end TauCeti
