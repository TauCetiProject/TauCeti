/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import TauCeti.Geometry.Diffeomorphism.Topology
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Path
import TauCeti.Topology.Algebra.Group.PathInduction
import TauCeti.Topology.Homotopy.Path

/-!
# Smoothing paths from local isotopies

Suppose every element of a neighbourhood of the identity in a subgroup of the weak Whitney
diffeomorphism group is reached by a diffeotopy. Assume that the time slices form a continuous
family in the subgroup and that the diffeotopy chosen for the identity is constant. Then any
continuous path in the subgroup is homotopic, with fixed endpoints, to the path of a diffeotopy
translated to its starting point.

For a short path, interpolate each of its points from the identity. Multiplication by a
correction from the interpolation of its endpoint keeps that endpoint fixed during the homotopy.
Path induction then glues these short replacements using collared concatenation of diffeotopies.

## Main declarations

* `TauCeti.Diffeotopy.HasLocalIsotopy` expresses that a subgroup has a continuous local family
  of diffeotopies.
* `TauCeti.Diffeotopy.HasLocalIsotopy.exists_path_homotopic_one` smooths paths from the identity.
* `TauCeti.Diffeotopy.HasLocalIsotopy.exists_path_homotopic` smooths paths between arbitrary
  endpoints.

## References

* The path induction adapts the [symplectic path-smoothing proof in Tau Ceti][symplectic]
  (Apache 2.0).

[symplectic]: https://github.com/TauCetiProject/TauCeti/blob/6b499472c3d0a85cfd01265ba898e62e04b82f77/TauCeti/Geometry/Symplectic/Flux/DiagonalChart/PathSmoothing.lean#L188-L212
-/

public section

open Topology unitInterval
open scoped Manifold ContDiff TauCeti.DiffeomorphWeakWhitney

namespace TauCeti.Diffeotopy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold J ∞ M]

/-- A subgroup in the weak Whitney topology has local isotopies if a neighbourhood of its identity
admits a continuous family of paths from the identity to each of its points, traced by diffeotopies
in the subgroup, and the path assigned to the identity is constant. -/
@[expose] def HasLocalIsotopy (S : Subgroup (M ≃ₘ⟮J, J⟯ M)) : Prop :=
  ∃ W ∈ 𝓝 (1 : S), ∃ F : I × W → S, Continuous F ∧ (∀ g, F (0, g) = 1) ∧
    (∀ g, F (1, g) = g.val) ∧ (∀ t g, g.val = 1 → F (t, g) = 1) ∧
    ∀ g, ∃ Φ : Diffeotopy J ∞ M, ∀ t, (F (t, g) : Diff J M ∞) = Φ.timeSlice t

/-- A path in the neighbourhood is homotopic relative to its endpoints to the chosen
interpolation of its endpoint. The interpolating family may take values in the whole group. -/
private theorem homotopic_interpolation {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {W : Set G} {F : I × W → G} (hF : Continuous F)
    (h₀ : ∀ g, F (0, g) = 1) (h₁ : ∀ g, F (1, g) = g.val)
    (hid : ∀ t g, g.val = 1 → F (t, g) = 1)
    {g : G} (q : Path (1 : G) g) (hq : ∀ t, q t ∈ W) :
    ∃ p : Path (1 : G) g, (∀ t, p t = F (t, ⟨q 1, hq 1⟩)) ∧ q.Homotopic p := by
  let lift (t : I) : W := ⟨q t, hq t⟩
  have hlift : Continuous lift := q.continuous.subtype_mk hq
  let p : Path (1 : G) g :=
    { toFun := fun t ↦ F (t, lift 1)
      continuous_toFun := hF.comp (continuous_id.prodMk continuous_const)
      source' := h₀ _
      target' := (h₁ _).trans q.target }
  refine ⟨p, fun _ ↦ rfl, Path.Homotopic.symm (Path.homotopic_of_continuous_square (p := p)
    (fun x : I × I ↦ F (x.1, lift x.2) * (F (x.1 * x.2, lift 1))⁻¹ * p x.2)
    ?_ ?_ ?_ ?_ ?_)⟩
  · have hmul : Continuous (fun x : I × I ↦ x.1 * x.2) := by fun_prop
    exact ((hF.comp (continuous_fst.prodMk (hlift.comp continuous_snd))).mul
      (hF.comp (hmul.prodMk continuous_const)).inv).mul (p.continuous.comp continuous_snd)
  · intro t
    simp [h₀]
  · intro t
    simp [h₁, lift, p]
  · intro s
    simp [p, h₀, hid s (lift 0) q.source]
  · intro s
    simp [p, lift]

variable [LocallyCompactSpace E] [T2Space M] {S : Subgroup (M ≃ₘ⟮J, J⟯ M)}

namespace HasLocalIsotopy

/-- Every continuous path in a subgroup with local isotopies, from the identity to `g`, is
homotopic in the subgroup with fixed endpoints to a path traced by a diffeotopy. -/
theorem exists_path_homotopic_one (h : HasLocalIsotopy S) {g : S} (γ : Path 1 g) :
    ∃ (Φ : Diffeotopy J ∞ M) (p : Path 1 g), (∀ t, (p t : Diff J M ∞) = Φ.timeSlice t) ∧
      γ.Homotopic p := by
  obtain ⟨W, hW, F, hF, h₀, h₁, hid, htrace⟩ := h
  refine path_induction_of_trans
    (fun {g} γ ↦ ∃ (Φ : Diffeotopy J ∞ M) (p : Path (1 : S) g),
      (∀ t, (p t : Diff J M ∞) = Φ.timeSlice t) ∧ γ.Homotopic p)
    (fun hpq ⟨Φ, p, hp, h⟩ ↦ ⟨Φ, p, hp, hpq.symm.trans h⟩)
    (fun p hp ↦ ⟨Diffeotopy.refl J ∞ M, p, fun t ↦ by
      rw [hp, timeSlice_refl, Subgroup.coe_one, Diffeomorph.one_def], .refl p⟩)
    hW (fun {g g'} p q ⟨Φ, p', hp', hpp'⟩ hq ↦ ?_) γ
  -- Translate the short extension to start at the identity.
  let q₀ : Path (1 : S) (g' * g⁻¹) :=
    (q.map (continuous_mul_const g⁻¹)).cast (mul_inv_cancel g).symm rfl
  have hq₀ (t : I) : q₀ t ∈ W := hq t
  obtain ⟨q', hq', hq₀q'⟩ := homotopic_interpolation hF h₀ h₁ hid q₀ hq₀
  obtain ⟨Ψ, hΨ⟩ := htrace ⟨q₀ 1, hq₀ 1⟩
  have hq'Ψ (t : I) : (q' t : Diff J M ∞) = Ψ.timeSlice t := by rw [hq' t, hΨ t]
  have hk : g' * g⁻¹ * g = g' := inv_mul_cancel_right g' g
  obtain ⟨r, hr, hrh⟩ := exists_path_concat_homotopic le_rfl S.subtype hp' hq'Ψ hk
  refine ⟨Φ.concat Ψ le_rfl, r, hr, (Path.Homotopic.hcomp hpp' ?_).trans hrh.symm⟩
  have hq_back : ((q₀.map (continuous_mul_const g)).cast (one_mul g).symm hk.symm) = q := by
    ext t
    simp [q₀]
  rw [← hq_back]
  exact (hq₀q'.map ⟨(· * g), continuous_mul_const g⟩).pathCast _ _

/-- Every continuous path from `f` to `g` in a subgroup with local isotopies is homotopic in the
subgroup with fixed endpoints to the left translate by `f` of a path traced by a diffeotopy.
The diffeotopy ends at the underlying diffeomorphism of `f⁻¹ * g`. -/
theorem exists_path_homotopic (h : HasLocalIsotopy S) {f g : S} (γ : Path f g) :
    ∃ (Φ : Diffeotopy J ∞ M) (p : Path f g), Φ.final = (f⁻¹ * g : S).val ∧
      (∀ t, (p t : Diff J M ∞) = f.val * Φ.timeSlice t) ∧ γ.Homotopic p := by
  let γ₁ : Path (1 : S) (f⁻¹ * g) :=
    (γ.map (continuous_const_mul f⁻¹)).cast (inv_mul_cancel f).symm rfl
  obtain ⟨Φ, p, hp, hh⟩ := h.exists_path_homotopic_one γ₁
  have hfg : f * (f⁻¹ * g) = g := mul_inv_cancel_left f g
  refine ⟨Φ, (p.map (continuous_const_mul f)).cast (mul_one f).symm hfg.symm, ?_, ?_, ?_⟩
  · rw [final_def, ← hp 1, p.target]
  · intro t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Subgroup.coe_mul, hp]
  · have hγ : ((γ₁.map (continuous_const_mul f)).cast (mul_one f).symm hfg.symm) = γ := by
      ext t
      simp [γ₁]
    rw [← hγ]
    exact (hh.map ⟨(f * ·), continuous_const_mul f⟩).pathCast _ _

end HasLocalIsotopy

end TauCeti.Diffeotopy
