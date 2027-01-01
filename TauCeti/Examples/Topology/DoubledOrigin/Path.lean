/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Path.Double
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Topology.Circle.Loop

/-!
# The line with two origins is not arcwise connected

A path-connected Hausdorff space is arcwise connected: any two distinct points are joined by an
injective path (`PathConnectedSpace.exists_injective_path`). The line with two origins shows that
the separation hypothesis is needed. It is T₁, path-connected and locally path-connected, but no
injective path joins its two origins.

The proof that a path contains an arc deletes loops, and uses that a path `f` into a Hausdorff space
takes the same value at `s` and `t` as soon as it takes equal values at parameters arbitrarily close
to `s` and `t` inside `[s, t]` (`Continuous.eq_of_frequently_nhdsGE_prod_nhdsLE`). This is the step
that fails here: the path that runs from one origin to `1 / 2` and back to the other origin takes
equal values at `t` and `1 - t` for all `0 < t < 1`, but its ends are distinct.

By contrast, an arc joins the two origins of the plane with two origins, which is not Hausdorff
either: it runs once around a circle through the origin. Loop deletion still fails there, for the
path that runs out and back along the real axis.

## Main results

* `TauCeti.LineWithTwoOrigins`, `TauCeti.LineWithTwoOrigins.origin`: the space and its two origins.
* `Path.not_injective_lineWithTwoOrigins`: no arc joins the two origins.
* `TauCeti.LineWithTwoOrigins.exists_path_frequently_eq`: loop deletion fails for a path between the
  two origins.
* `TauCeti.exists_injective_path_doubleGlueData_complex`: an arc joins the two origins of the plane
  with two origins.

## References

* J. Brazas, *Constructing arcs from paths using Zorn's Lemma*, arXiv:2207.07242.
-/

public section

open Filter Function Set Topology unitInterval

namespace TauCeti

/-- The line with two origins: two copies of `ℝ` glued along the complement of `0`. -/
abbrev LineWithTwoOrigins : Type :=
  (doubleGlueData ℝ ⟨{0}ᶜ, isOpen_compl_singleton⟩).toGlueData.glued

namespace LineWithTwoOrigins

/-- The two origins of the line with two origins. -/
noncomputable abbrev origin (b : Bool) : LineWithTwoOrigins :=
  (doubleGlueData ℝ ⟨{0}ᶜ, isOpen_compl_singleton⟩).toGlueData.ι ⟨b⟩ (0 : ℝ)

/-- The two origins are distinct. -/
theorem origin_false_ne_origin_true : origin false ≠ origin true := fun h ↦
  doubleGlueData_false_ne_true ((doubleGlueData_ι_eq_iff.1 h).2.resolve_right (by simp))

/-- The line with two origins is a T₁ space. -/
instance : T1Space LineWithTwoOrigins :=
  have : ∀ i, T1Space ((doubleGlueData ℝ ⟨{0}ᶜ, isOpen_compl_singleton⟩).U i) :=
    fun _ ↦ by rw [doubleGlueData_U]; infer_instance
  inferInstance

/-- The line with two origins is locally path-connected. -/
instance : LocallyPathConnectedSpace LineWithTwoOrigins :=
  have : ∀ i, LocallyPathConnectedSpace
      ((doubleGlueData ℝ ⟨{0}ᶜ, isOpen_compl_singleton⟩).U i) :=
    fun _ ↦ by rw [doubleGlueData_U]; infer_instance
  inferInstance

/-- The line with two origins is path-connected. -/
instance : PathConnectedSpace LineWithTwoOrigins :=
  pathConnectedSpace_doubleGlueData_iff.2 ⟨inferInstance, 1, one_ne_zero⟩

/-- **The line with two origins is not arcwise connected**: a path from one origin to the other is
never injective. -/
theorem _root_.Path.not_injective_lineWithTwoOrigins (δ : Path (origin false) (origin true)) :
    ¬ Injective δ :=
  δ.not_injective_doubleGlueData

/-- **Loop deletion fails in the line with two origins.** There is a path from one origin to the
other that takes equal values at parameters arbitrarily close to `0` and to `1`, although its values
at `0` and `1` are distinct. -/
theorem exists_path_frequently_eq :
    ∃ δ : Path (origin false) (origin true), ∃ᶠ p in 𝓝[≥] 0 ×ˢ 𝓝[≤] 1, δ p.1 = δ p.2 := by
  -- Lift the path of the line that runs from `0` to `1 / 2` and back.
  let γ : Path (0 : ℝ) 0 := ⟨⟨fun t ↦ min (t : ℝ) (1 - t), by fun_prop⟩, by simp, by simp⟩
  have hγt (t : I) : γ t = min (t : ℝ) (1 - t) := rfl
  have hγ {t : I} (ht : t ∈ Ioo (0 : I) 1) : γ t ≠ 0 := hγt t ▸
    (lt_min (unitInterval.coe_pos.2 ht.1) (sub_pos.2 (unitInterval.coe_lt_one.2 ht.2))).ne'
  obtain ⟨m, hm⟩ := exists_between (zero_lt_one (α := I))
  obtain ⟨δ, hδ⟩ := γ.exists_path_doubleGlueData (U := ⟨{0}ᶜ, isOpen_compl_singleton⟩)
    ⟨γ m, mem_range_self m, hγ hm⟩ ⟨false⟩ ⟨true⟩
  refine ⟨δ, ?_⟩
  have hlim : Tendsto (fun t : I ↦ (t, σ t)) (𝓝[>] 0) (𝓝[≥] 0 ×ˢ 𝓝[≤] 1) := by
    refine (tendsto_id.mono_right (nhdsWithin_mono _ Ioi_subset_Ici_self)).prodMk ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun _ ↦ le_one'⟩
    exact (continuous_symm.tendsto' 0 1 symm_zero).mono_left nhdsWithin_le_nhds
  have : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  refine hlim.frequently (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := I))] with t ht
  have hsymm : γ (σ t) = γ t := by
    rw [hγt, hγt, coe_symm_eq, sub_sub_cancel, min_comm]
  exact injOn_doubleFold (by simpa [hδ] using hγ ht) (by simpa [hδ, hsymm] using hγ ht)
    (by rw [hδ, hδ, hsymm])

end LineWithTwoOrigins

/-- In the plane with two origins an arc joins the two origins, because the origin of the plane lies
on a circle. So a space can fail to be Hausdorff at two points and still contain an arc between
them. -/
theorem exists_injective_path_doubleGlueData_complex :
    ∃ δ : Path
        ((doubleGlueData ℂ ⟨{0}ᶜ, isOpen_compl_singleton⟩).toGlueData.ι ⟨false⟩ (0 : ℂ))
        ((doubleGlueData ℂ ⟨{0}ᶜ, isOpen_compl_singleton⟩).toGlueData.ι ⟨true⟩ (0 : ℂ)),
      Injective δ := by
  -- The loop runs once around the unit circle, translated so that it starts at `0`.
  let f : C(Circle, ℂ) := ⟨fun z ↦ (z : ℂ) - 1, by fun_prop⟩
  have hf : 0 = f 1 := by simp [f]
  have hinj : Injective f := (sub_left_injective (b := (1 : ℂ))).comp Circle.coe_injective
  refine (exists_injective_path_doubleGlueData_iff rfl doubleGlueData_false_ne_true).2
    ⟨f.toBasedLoop.cast hf hf, fun s hs t ht hst ↦ ?_⟩
  rw [Path.cast_coe, ContinuousMap.toBasedLoop_apply, ContinuousMap.toBasedLoop_apply] at hst
  rcases eq_or_of_unitToCircle_eq (hinj hst) with h | ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h ht.2.ne
  · exact absurd h hs.2.ne

end TauCeti
