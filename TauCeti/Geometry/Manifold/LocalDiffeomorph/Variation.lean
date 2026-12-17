/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Fields along a map as variation fields through a partial diffeomorphism

Let `φ` be a `C^m` partial diffeomorphism, `m ≠ 0`, from a manifold `M` onto an open subset of a
normed space `V`, let `u` be a map of a normed space `W` into `M`, `C^n` at `z` for some `n ≤ m`
with `u z` in the source of `φ`, and let `ξ` be a vector field along `u` whose reading `Ξ = dφ ξ`
in `φ` near `z` is `C^n` at `z`. Then
`ξ` is the variation field at `a = 0` of the family `a ↦ φ⁻¹ (φ ∘ u + a Ξ)`: pushing the
coordinate map along the straight lines in the direction `Ξ` realizes the field. This reduces
statements about arbitrary vector fields along `u` to statements about variation fields of jointly
smooth families.

## Main results

* `PartialDiffeomorph.exists_family_curveVelocity_eq`: a vector field along a `C^n` map whose
  reading `Ξ` in a `C^m` partial diffeomorphism `φ` is `C^n`, with `n ≤ m` and `m ≠ 0`, is the
  variation field of a jointly `C^n` family, equal to `φ⁻¹ (φ ∘ u + a Ξ)` near the base point.
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace PartialDiffeomorph

open Function TauCeti.Manifold

variable {E H M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A vector field `ξ` along a `C^n` map `u`, read in a `C^m` partial diffeomorphism `φ`
(`m ≠ 0`, `n ≤ m`) near `z` as a `C^n` map `Ξ`, is the variation field at `a = 0` of a jointly
`C^n` family `u_a` with `u_0 = u`, equal to `φ⁻¹ (φ ∘ u + a Ξ)` near `z`, whose reading in `φ` has
variation field `Ξ` near `z`. -/
theorem exists_family_curveVelocity_eq {m n : WithTop ℕ∞}
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V m) (hm : m ≠ 0) (hnm : n ≤ m)
    {u : W → M} {z : W} (hu : ContMDiffAt 𝓘(ℝ, W) I n u z) (hsrc : u z ∈ φ.source)
    {ξ : ∀ w, TangentSpace I (u w)} {Ξ : W → V} (hΞ : ContDiffAt ℝ n Ξ z)
    (hξ : ∀ᶠ w in 𝓝 z, mvfderiv I φ (u w) (ξ w) = Ξ w) :
    ∃ v : ℝ → W → M, v 0 = u ∧ ContMDiffAt 𝓘(ℝ, ℝ × W) I n (uncurry v) (0, z) ∧
      (∀ᶠ w in 𝓝 z, curveVelocity I (fun a ↦ v a w) 0 = ξ w) ∧
      ∀ᶠ w in 𝓝 z, deriv (fun a ↦ φ (v a w)) 0 = Ξ w := by
  classical
  have hsrcn : ∀ᶠ w in 𝓝 z, u w ∈ φ.source :=
    hu.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hsrc)
  -- The straight line through `φ (u w)` in the direction `Ξ w`, and its velocity.
  have hline (w : W) : HasDerivAt (fun a : ℝ ↦ φ (u w) + a • Ξ w) (Ξ w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Ξ w)).const_add (φ (u w))
  -- Near `z`, the curve `a ↦ u_a w` is `φ⁻¹` of that line.
  have hfun (w : W) (hw : u w ∈ φ.source) :
      (fun a : ℝ ↦ if u w ∈ φ.source then φ.symm (φ (u w) + a • Ξ w) else u w) =
        φ.symm ∘ fun a : ℝ ↦ φ (u w) + a • Ξ w :=
    funext fun _ ↦ by simp [hw]
  refine ⟨fun a w ↦ if u w ∈ φ.source then φ.symm (φ (u w) + a • Ξ w) else u w, ?_, ?_, ?_, ?_⟩
  · funext w
    dsimp only
    split_ifs with h
    · simpa using φ.left_inv h
    · rfl
  · have hφ : ContMDiffAt I 𝓘(ℝ, V) n φ (u z) :=
      ((φ.contMDiffOn (u z) hsrc).contMDiffAt (φ.open_source.mem_nhds hsrc)).of_le hnm
    have hφs : ContMDiffAt 𝓘(ℝ, V) I n φ.symm (φ (u z)) :=
      ((φ.symm.contMDiffOn (φ (u z)) (φ.map_source hsrc)).contMDiffAt
        (φ.symm.open_source.mem_nhds (φ.map_source hsrc))).of_le hnm
    have hL : ContDiffAt ℝ n (fun p : ℝ × W ↦ φ (u p.2) + p.1 • Ξ p.2) (0, z) :=
      ((contMDiffAt_iff_contDiffAt.1 (hφ.comp z hu)).comp (0, z) contDiffAt_snd).add
        (contDiffAt_fst.smul (hΞ.comp (0, z) contDiffAt_snd))
    refine (hφs.comp_of_eq (contMDiffAt_iff_contDiffAt.2 hL) (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds hsrcn] with p hp
    have hp' : u p.2 ∈ φ.source := hp
    simp [uncurry, hp']
  · filter_upwards [hsrcn, hξ] with w hw hξw
    have hmem : φ (u w) + (0 : ℝ) • Ξ w ∈ φ.symm.source := by simpa using φ.map_source hw
    -- The velocity is computed for a curve `γ` equal to `φ⁻¹` of the line, since its fibre
    -- `T_(γ 0) M` depends on the curve; all tangent spaces of `M` are the model space `E`.
    have key : ∀ γ : ℝ → M, γ = φ.symm ∘ (fun a : ℝ ↦ φ (u w) + a • Ξ w) →
        (curveVelocity I γ 0 : E) = ξ w := by
      rintro γ rfl
      rw [(φ.symm.mdifferentiableAt hm hmem).curveVelocity_comp_mfderiv (hline w)]
      have h0 : φ (u w) + (0 : ℝ) • Ξ w = φ (u w) := by simp
      rw [h0, ← hξw, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
        NormedSpace.fromTangentSpace_apply]
      exact φ.mfderiv_symm_apply_mfderiv_apply hm hw (ξ w)
    exact key _ (hfun w hw)
  · filter_upwards [hsrcn] with w hw
    have htgt : ∀ᶠ a in 𝓝 (0 : ℝ), φ (u w) + a • Ξ w ∈ φ.target :=
      (hline w).continuousAt.preimage_mem_nhds
        (φ.open_target.mem_nhds (by simpa using φ.map_source hw))
    refine ((hline w).congr_of_eventuallyEq ?_).deriv
    filter_upwards [htgt] with a ha
    simpa [hw] using φ.right_inv ha

end PartialDiffeomorph

end
