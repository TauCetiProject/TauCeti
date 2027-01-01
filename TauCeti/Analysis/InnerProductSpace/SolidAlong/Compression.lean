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

Let `Y` be a bounded set which is solid along the unit vector `e`, with respect to the point `c`
(`TauCeti.IsSolidAlong`), and let `t = ⟪e, x - c⟫`. For `0 ≤ a ≤ b < b'`, there is a smooth
injective map, with invertible derivatives, which fixes the points with `t ≤ b` and maps the part
`{a < t}` of `Y` into its part `{a < t < b'}`, however long `Y` is in the direction `e`.

## Main results

* `TauCeti.IsSolidAlong.exists_contDiff_mapsTo`: the existence of such a compression.
-/

public section

open Bornology Metric Module Set
open scoped ContDiff RealInnerProductSpace

namespace TauCeti

/-- **Compression of a solid set.** A bounded set `Y`, solid along the unit vector `e`, has a smooth
injective compression `Φ` along `e`, with invertible derivatives, which fixes the points with
`t ≤ b`, where `t = ⟪e, x - c⟫`, and maps the part `{a < t}` of `Y` into its part
`{a < t < b'}`. -/
theorem IsSolidAlong.exists_contDiff_mapsTo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {c e : E} {Y : Set E}
    (hY : IsSolidAlong c e Y) (hYb : IsBounded Y) (he : ‖e‖ = 1) {a b b' : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b < b') :
    ∃ Φ : E → E, ContDiff ℝ ∞ Φ ∧ (∀ x, (fderiv ℝ Φ x).det ≠ 0) ∧ Function.Injective Φ ∧
      (∀ x, ⟪e, x - c⟫ ≤ b → Φ x = x) ∧
      MapsTo Φ (Y ∩ {x | a < ⟪e, x - c⟫}) (Y ∩ {x | ⟪e, x - c⟫ ∈ Ioo a b'}) := by
  classical
  obtain ⟨q, hq⟩ := hYb.subset_closedBall c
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
  have hχ : ContDiffOn ℝ ∞ χ χ.source := (B.toBasis.contDiff_centeredCoords c).contDiffOn
  have hχ' : ContDiff ℝ ∞ χ.symm := B.toBasis.contDiff_centeredCoords_symm c
  -- Each property of `ψ` holds for `φ` and for the identity.
  have hψ {P : (ℝ → ℝ) → Prop} (h : P φ) (hid : P id) (i : u) : P (ψ i) := by
    rcases eq_or_ne i j with rfl | hi
    · simpa [ψ] using h
    · simpa [ψ, hi] using hid
  refine ⟨χ.coordMap ψ,
    contDiffOn_univ.1 (χ.contDiffOn_coordMap hχ hχ' (hψ hφ contDiff_id)),
    fun x => χ.det_fderiv_coordMap_ne_zero (by simp) rfl hχ hχ'
      (fun i => hψ (P := fun φ => ∀ t, deriv φ t ≠ 0) (fun t => (hφ' t).ne') (by simp) i _)
      (mem_univ x),
    injOn_univ.1 (χ.injOn_coordMap rfl (hψ hmono.injective Function.injective_id)),
    fun x hx => by rw [hΦ, hid _ hx, sub_self, zero_smul, add_zero], fun x ⟨hxY, hax⟩ => ?_⟩
  rw [mem_ofPred_eq] at hax
  have hxq : ⟪e, x - c⟫ ≤ q := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [he, one_mul, ← dist_eq_norm]
    exact hq hxY
  have haφ : a < φ ⟪e, x - c⟫ := (hid a hab).symm.trans_lt (hmono hax)
  refine ⟨hΦ x ▸ hY.add_smul_mem hxY (ha.trans haφ.le) (hφle _), ?_⟩
  rw [mem_ofPred_eq, hinner]
  exact ⟨haφ, hmaps hxq⟩

end TauCeti
