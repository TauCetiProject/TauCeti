/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Inversion
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Reparam
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Diffeomorphism.Topology
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Homotopy.Path
import TauCeti.Topology.Homotopy.Path

/-!
# The path traced by a diffeotopy

A diffeotopy of `M` is a `C^n` motion through self-diffeomorphisms, so its time slices are a
jointly `C^n` family of diffeomorphisms; `Diffeomorph.ofSmoothFamily` therefore makes them a
continuous curve in `TauCeti.Diff` for the weak Whitney topology. Since a diffeotopy starts at
the identity, that curve is a path from `1` to the final diffeomorphism: a self-diffeomorphism
diffeotopic to the identity lies in the path component of `1`.

This application is kept apart from `TauCeti.Geometry.Diffeomorphism.Topology` so that the
topology itself does not drag in diffeotopy theory and the real-manifold structure of the unit
interval.

## Main definitions

* `TauCeti.Diffeotopy.toPath`: the path traced in `TauCeti.Diff` by a diffeotopy.

## Main results

* `TauCeti.Diffeotopy.continuous_timeSlice`: the time slices of a diffeotopy move continuously.
* `TauCeti.Diffeotopy.joined_one_final`: the identity is joined to the final diffeomorphism.
* `TauCeti.Diffeotopy.exists_path_concat_homotopic`: in a subgroup `S` of the diffeomorphisms, the
  path traced by the concatenation of two diffeotopies through `S` is homotopic in `S` to the
  concatenation of their paths, the second one translated by the end of the first.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 8, §8.1, for smooth
  isotopies and diffeotopies.
-/

public section

namespace TauCeti.Diffeotopy

open unitInterval
open scoped _root_.Manifold ContDiff TauCeti.DiffeomorphWeakWhitney

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  (Φ : Diffeotopy J n M)

variable [CompactSpace M] [IsManifold J n M]

/-- The time slices of a diffeotopy move continuously in the weak Whitney topology. -/
theorem continuous_timeSlice : Continuous Φ.timeSlice := by
  apply ContMDiff.continuous_diffeomorphWeakWhitney (I' := 𝓡∂ 1)
  simpa only [timeSlice_apply, Prod.mk.eta] using Φ.contMDiff

/-- A diffeotopy is a path in `TauCeti.Diff` from the identity to its final diffeomorphism; in
particular a self-diffeomorphism diffeotopic to the identity lies in the path component of
`1`. -/
noncomputable def toPath : Path (1 : Diff J M n) Φ.final where
  toFun := Φ.timeSlice
  continuous_toFun := Φ.continuous_timeSlice
  source' := (Φ.timeSlice_zero).trans _root_.Diffeomorph.one_def.symm
  target' := Φ.final_def.symm

/-- The path traced by a diffeotopy is its family of time slices. -/
@[simp]
theorem toPath_apply (t : I) : Φ.toPath t = Φ.timeSlice t := (rfl)

/-- The identity diffeomorphism is joined to the final diffeomorphism of a diffeotopy. -/
theorem joined_one_final : Joined (1 : Diff J M n) Φ.final :=
  ⟨Φ.toPath⟩

/-- The time change of `TauCeti.Diffeotopy.concat` read on `Path.trans`: the concatenation runs
at time `t` through the point of the concatenated path at time
`(a t + b t) / 2`, for the two collared time maps `a t = c (2 t)` and `b t = c (2 t - 1)`. -/
private noncomputable def concatTime (t : I) : I :=
  ⟨((collaredSmoothTransitionUnit (2 * t) : ℝ) + collaredSmoothTransitionUnit (2 * t - 1)) / 2,
    by constructor <;> linarith [(collaredSmoothTransitionUnit (2 * t)).property.1,
      (collaredSmoothTransitionUnit (2 * t)).property.2,
      (collaredSmoothTransitionUnit (2 * t - 1)).property.1,
      (collaredSmoothTransitionUnit (2 * t - 1)).property.2]⟩

private theorem continuous_concatTime : Continuous concatTime :=
  Continuous.subtype_mk (by
    have := continuous_collaredSmoothTransitionUnit
    fun_prop) _

private theorem concatTime_zero : concatTime 0 = 0 := by
  ext
  simp only [concatTime, Set.Icc.coe_zero]
  rw [collaredSmoothTransitionUnit_eq_zero_of_le (by norm_num),
    collaredSmoothTransitionUnit_eq_zero_of_le (by norm_num)]
  norm_num

private theorem concatTime_one : concatTime 1 = 1 := by
  ext
  simp only [concatTime, Set.Icc.coe_one]
  rw [collaredSmoothTransitionUnit_eq_one_of_ge (by norm_num),
    collaredSmoothTransitionUnit_eq_one_of_ge (by norm_num)]
  norm_num

variable [LocallyCompactSpace E] [T2Space M]

/-- **The path traced by a concatenation.** Let `S` be a subgroup of the diffeomorphisms of `M`,
and let `p` and `q` be paths in `S`, from the identity to `g` and to `k`, tracing the time slices
of the diffeotopies `Φ` and `Ψ`. Then the concatenation `Φ.concat Ψ`, which runs through `Φ` and
then through `Ψ` after `φ₁`, traces a path in `S` from the identity to `k * g`, and this path is
homotopic in `S`, with fixed ends, to `p` followed by the right translate `t ↦ q t * g` of `q`. -/
theorem exists_path_concat_homotopic (hn : n ≤ ∞) {S : Subgroup (M ≃ₘ^n⟮J, J⟯ M)}
    {Φ Ψ : Diffeotopy J n M} {g k g' : S} {p : Path (1 : S) g} {q : Path (1 : S) k}
    (hp : ∀ t, (p t : M ≃ₘ^n⟮J, J⟯ M) = Φ.timeSlice t)
    (hq : ∀ t, (q t : M ≃ₘ^n⟮J, J⟯ M) = Ψ.timeSlice t) (h : k * g = g') :
    ∃ r : Path (1 : S) g', (∀ t, (r t : M ≃ₘ^n⟮J, J⟯ M) = (Φ.concat Ψ hn).timeSlice t) ∧
      r.Homotopic (p.trans ((q.map (continuous_mul_const g)).cast (one_mul g).symm h.symm)) := by
  set γ := p.trans ((q.map (continuous_mul_const g)).cast (one_mul g).symm h.symm)
  refine ⟨γ.reparam concatTime continuous_concatTime concatTime_zero concatTime_one,
    fun t ↦ ?_, ⟨(Path.Homotopy.reparam γ _ _ _ _).symm⟩⟩
  have hg : (g : M ≃ₘ^n⟮J, J⟯ M) = Φ.final := by rw [← p.target, hp, final_def]
  rw [Path.coe_reparam, Function.comp_apply]
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · -- On the first half, both run through `Φ` at the time `a t = c (2 t)`.
    have hb : collaredSmoothTransitionUnit (2 * t - 1) = 0 :=
      collaredSmoothTransitionUnit_eq_zero_of_le (by linarith)
    rw [Path.trans_apply_of_eq_two_mul _ _ (collaredSmoothTransitionUnit (2 * t))
      (by simp only [concatTime, hb, Set.Icc.coe_zero]; ring), hp]
    ext x
    rw [timeSlice_apply, timeSlice_apply, concat_apply_of_le _ _ _ ht]
  · -- On the second half, both run through `Ψ` at the time `b t = c (2 t - 1)`, after `φ₁`.
    have ha : collaredSmoothTransitionUnit (2 * t) = 1 :=
      collaredSmoothTransitionUnit_eq_one_of_ge (by linarith)
    rw [Path.trans_apply_of_eq_two_mul_sub_one _ _ (collaredSmoothTransitionUnit (2 * t - 1))
      (by simp only [concatTime, ha, Set.Icc.coe_one]; ring), Path.cast_coe, Path.map_coe,
      Function.comp_apply, Subgroup.coe_mul, hq, hg]
    ext x
    rw [timeSlice_apply, concat_apply_of_ge _ _ _ ht, _root_.Diffeomorph.mul_apply,
      timeSlice_apply]

end TauCeti.Diffeotopy
