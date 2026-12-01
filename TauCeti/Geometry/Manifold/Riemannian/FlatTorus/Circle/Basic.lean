/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Topology.Covering.Convex
import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Distance

/-!
# The flat circle

The flat circle `S¹ = ℝ / ℤ` is the flat torus `TauCeti.FlatTorus 1`. This file reads it through
the projection `π : ℝ → S¹` (`TauCeti.FlatTorus.circleMk`), the projection of the flat torus
composed with the identification of `ℝ` with `ℝ¹`. Two reals have the same image exactly when they
differ by an integer (`TauCeti.FlatTorus.circleMk_eq_circleMk_iff`), and the distance of `S¹` is
the distance of `ℝ` up to translations by integers: `π` does not increase distances
(`TauCeti.FlatTorus.dist_circleMk_circleMk_le`), and every point `b` of `S¹` lifts to a real at
distance `d(π t, b)` from any given real `t`
(`TauCeti.FlatTorus.exists_circleMk_eq_and_abs_sub_eq`).

## Main definitions

* `TauCeti.FlatTorus.circleMk`: the projection `ℝ → ℝ / ℤ` onto the flat circle.

## Main results

* `TauCeti.FlatTorus.circleMk_eq_circleMk_iff`: two reals have the same image exactly when they
  differ by an integer.
* `TauCeti.FlatTorus.dist_circleMk_circleMk_le`: the projection does not increase distances.
* `TauCeti.FlatTorus.dist_circleMk_circleMk_of_abs_sub_le`: it is isometric on pairs at distance
  at most `1 / 2`.
* `TauCeti.FlatTorus.eq_of_circleMk_eq_of_abs_sub_lt_one`: it is injective on pairs at distance
  less than `1`.
* `TauCeti.FlatTorus.exists_circleMk_eq_and_abs_sub_eq`: the distance of the flat circle is
  attained by lifts.
* `TauCeti.FlatTorus.isCoveringMap_circleMk`: the projection is a covering map.
* `TauCeti.FlatTorus.exists_circleMk_comp_eq`: continuous maps from `ℝ≥0`, such as Moore paths,
  lift through the projection.
* `TauCeti.FlatTorus.sub_eq_sub_of_circleMk_comp_eq_circleMk_comp`: two lifts of the same path
  have the same displacements.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (Riemannian coverings) and Chapter 6 (lengths and distances).
-/

public section

noncomputable section

open Function Set
open scoped NNReal

namespace TauCeti.FlatTorus

/-- The projection `ℝ → ℝ / ℤ` onto the flat circle. -/
def circleMk (t : ℝ) : FlatTorus 1 :=
  mk (EuclideanSpace.single 0 t)

theorem circleMk_def (t : ℝ) : circleMk t = mk (EuclideanSpace.single 0 t) :=
  (rfl)

@[fun_prop]
theorem continuous_circleMk : Continuous circleMk :=
  continuous_mk.comp (Isometry.of_dist_eq fun s t ↦
    PiLp.dist_single_same 2 (fun _ : Fin 1 ↦ ℝ) 0 s t).continuous

theorem circleMk_surjective : Surjective circleMk := fun b ↦ by
  obtain ⟨x, rfl⟩ := mk_surjective b
  exact ⟨x 0, congrArg mk (PiLp.unique_single x).symm⟩

/-- Two reals have the same image in the flat circle exactly when they differ by an integer. -/
theorem circleMk_eq_circleMk_iff {s t : ℝ} : circleMk s = circleMk t ↔ ∃ k : ℤ, s = t + k := by
  rw [circleMk, circleMk, mk_eq_mk_iff, ← PiLp.single_sub, mem_lattice_iff]
  constructor
  · rintro h
    obtain ⟨k, hk⟩ := h 0
    exact ⟨k, by simpa [sub_eq_iff_eq_add'] using hk⟩
  · rintro ⟨k, rfl⟩ i
    exact ⟨k, by rw [Subsingleton.elim i 0]; simp⟩

@[simp]
theorem circleMk_add_intCast (t : ℝ) (k : ℤ) : circleMk (t + k) = circleMk t :=
  circleMk_eq_circleMk_iff.2 ⟨k, rfl⟩

@[simp]
theorem circleMk_sub_intCast (t : ℝ) (k : ℤ) : circleMk (t - k) = circleMk t := by
  rw [sub_eq_add_neg, ← Int.cast_neg, circleMk_add_intCast]

/-- The projection onto the flat circle does not increase distances. -/
theorem dist_circleMk_circleMk_le (s t : ℝ) : dist (circleMk s) (circleMk t) ≤ |s - t| := by
  simpa [circleMk, Real.dist_eq] using dist_mk_mk_le (EuclideanSpace.single (0 : Fin 1) s)
    (EuclideanSpace.single (0 : Fin 1) t)

/-- Two reals at distance less than `1` with the same image in the flat circle are equal. -/
theorem eq_of_circleMk_eq_of_abs_sub_lt_one {s t : ℝ} (h : circleMk s = circleMk t)
    (hst : |s - t| < 1) : s = t := by
  obtain ⟨k, rfl⟩ := circleMk_eq_circleMk_iff.1 h
  rw [add_sub_cancel_left] at hst
  have hk : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hst)
  rw [hk, Int.cast_zero, add_zero]

/-- **The projection onto the flat circle is isometric on pairs at distance at most `1 / 2`.** -/
theorem dist_circleMk_circleMk_of_abs_sub_le {s t : ℝ} (h : |s - t| ≤ 1 / 2) :
    dist (circleMk s) (circleMk t) = |s - t| := by
  have hd : dist (EuclideanSpace.single (0 : Fin 1) s) (EuclideanSpace.single (0 : Fin 1) t) =
      |s - t| := by
    rw [PiLp.dist_single_same, Real.dist_eq]
  rw [circleMk, circleMk, dist_mk_mk_of_dist_le (hd ▸ h), hd]

/-- **The distance of the flat circle is attained by lifts.** Every point `b` of the flat circle
lifts to a real `s` at distance `d(π t, b)` from `t`. -/
theorem exists_circleMk_eq_and_abs_sub_eq (t : ℝ) (b : FlatTorus 1) :
    ∃ s : ℝ, circleMk s = b ∧ |s - t| = dist (circleMk t) b := by
  obtain ⟨u, rfl⟩ := circleMk_surjective b
  obtain ⟨z, hz, htz⟩ := exists_mk_eq_and_dist_eq (EuclideanSpace.single (0 : Fin 1) t)
    (EuclideanSpace.single (0 : Fin 1) u)
  have hz0 : z = EuclideanSpace.single 0 (z 0) := PiLp.unique_single z
  refine ⟨z 0, ?_, ?_⟩
  · rw [circleMk_def, ← hz0]
    exact hz
  · have hz' : dist (EuclideanSpace.single (0 : Fin 1) t) z = |z 0 - t| := by
      conv_lhs => rw [hz0]
      rw [PiLp.dist_single_same, Real.dist_eq, abs_sub_comm]
    exact hz'.symm.trans htz

/-- **The projection `ℝ → S¹` is a covering map**: it is the projection of the flat torus
`ℝ¹ → ℝ¹ / ℤ¹` composed with the identification of `ℝ` with `ℝ¹`. -/
theorem isCoveringMap_circleMk : IsCoveringMap circleMk := by
  set e : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    ((PiLp.homeomorph 2 fun _ : Fin 1 ↦ ℝ).trans (Homeomorph.funUnique (Fin 1) ℝ)).symm
  have he : circleMk = mk ∘ e := funext fun t ↦ by
    rw [circleMk_def, Function.comp_apply]
    congr 1
    ext i
    rw [Subsingleton.elim i 0, PiLp.single_apply, ite_eq_left rfl]
    -- The inverse of `PiLp.homeomorph` is `WithLp.toLp`, inverse to `ofLp` by definition.
    rfl
  rw [he]
  exact isCoveringMap_mk.comp_homeomorph e

/-- **Paths of the flat circle lift to `ℝ`**: every continuous map `f` from the times `ℝ≥0` to the
flat circle, such as a Moore path, lifts through the covering `ℝ → S¹`, from any lift of its
starting point. -/
theorem exists_circleMk_comp_eq (f : C(ℝ≥0, FlatTorus 1)) {s : ℝ} (hs : circleMk s = f 0) :
    ∃ Γ : C(ℝ≥0, ℝ), Γ 0 = s ∧ circleMk ∘ Γ = f := by
  obtain ⟨F, hF, hF0, hFf⟩ := isCoveringMap_circleMk.exists_continuousOn_lift_of_convex
    (convex_Ici 0) (f.continuous.comp continuous_real_toNNReal).continuousOn (mem_Ici.2 le_rfl)
    (e := s) (by rw [hs, Function.comp_apply, Real.toNNReal_zero])
  refine ⟨⟨fun t ↦ F t, hF.comp_continuous NNReal.continuous_coe fun t ↦ t.property⟩, hF0,
    funext fun t ↦ ?_⟩
  simpa using hFf (show (t : ℝ) ∈ Ici 0 from t.property)

/-- **Two lifts to `ℝ` of the same path of the flat circle have the same displacements**: they
differ by an integer, which is constant along the connected `ℝ≥0`. -/
theorem sub_eq_sub_of_circleMk_comp_eq_circleMk_comp {Γ Γ' : C(ℝ≥0, ℝ)}
    (h : circleMk ∘ Γ = circleMk ∘ Γ') (s t : ℝ≥0) : Γ t - Γ s = Γ' t - Γ' s := by
  choose n hn using fun t ↦ circleMk_eq_circleMk_iff.1 (congrFun h t)
  have hn' : Continuous n := by
    refine Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 ?_
    have hdiff : ((↑) : ℤ → ℝ) ∘ n = fun t ↦ Γ t - Γ' t :=
      funext fun t ↦ by rw [Function.comp_apply, hn t, add_sub_cancel_left]
    rw [hdiff]
    fun_prop
  have hst : n s = n t :=
    Set.ordConnected_univ.isPreconnected.constant hn'.continuousOn trivial trivial
  rw [hn s, hn t, hst]
  ring

end TauCeti.FlatTorus
