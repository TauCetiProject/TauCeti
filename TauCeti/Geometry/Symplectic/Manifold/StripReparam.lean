/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.StripReparam
public import TauCeti.Geometry.Symplectic.Manifold.Prod

/-!
# The strip reparametrization keeps a product form positive on the coordinate planes

Let `σ` be a two-form on a surface `M` and `ω = pr₁*σ + pr₂*σ` the product form on `M × M`
(`TauCeti.SmoothTwoForm.prod`). Let `F` be a self-map of `M × M` and `U ⊆ M` open. On the
horizontal strip `M × U` the strip reparametrization `F' = TauCeti.stripReparam U ρ F` is
`F' (z, w) = (φ (z, ρ w), w)` for the first component `φ` of `F`, and on the vertical strip
`U × M`, when `F` preserves the strip leaves, it is `F' (z, w) = (z, θ (ρ z, w))` for the second
component `θ` of `F`. This file computes the pullback `F'^* ω` on the two coordinate planes
`T_z M × 0` and `0 × T_w M` of a point `(z, w)` of a strip, and shows that it stays positive there
under the hypotheses of the recognition argument.

On the horizontal strip the derivative of `F'` is
`(v, b) ↦ (∂₁φ v + ∂₂φ (dρ b), b)` (`TauCeti.mfderiv_stripReparam_of_mem_right`), so

* on the first plane `F'^* ω (v, v') = σ(∂₁φ v, ∂₁φ v')`
  (`TauCeti.SmoothTwoForm.eval₂_prod_mfderiv_stripReparam_inl_of_mem_right`), which is positive
  when the leaf map `φ (·, ρ w)` preserves the orientation of `σ`;
* on the second plane `F'^* ω (b, b') = σ(∂₂φ (dρ b), ∂₂φ (dρ b')) + σ(b, b')`
  (`TauCeti.SmoothTwoForm.eval₂_prod_mfderiv_stripReparam_inr_of_mem_right`). In dimension two,
  if `σ` tames an almost complex structure `J` for which `φ (z, ·)` is holomorphic at `ρ w`, its
  derivative pulls `σ` back to a nonnegative multiple of `σ`
  (`TauCeti.SmoothTwoForm.Tames.exists_nonneg_eval₂_map_eq_mul`). If moreover `ρ` has
  nonnegative Jacobian for the orientation of `σ`, the first term is nonnegative and the sum is
  positive.

Together these give positivity on both planes
(`TauCeti.SmoothTwoForm.eval₂_mpullback_prod_stripReparam_pos_of_mem_right`). The vertical strip
is symmetric, with the roles of the two planes exchanged
(`TauCeti.SmoothTwoForm.eval₂_prod_mfderiv_stripReparam_inl_of_mem_left`,
`TauCeti.SmoothTwoForm.eval₂_prod_mfderiv_stripReparam_inr_of_mem_left` and
`TauCeti.SmoothTwoForm.eval₂_mpullback_prod_stripReparam_pos_of_mem_left`). On `U × U` both
descriptions apply.

This is the positivity step of the relative adjustment in Gromov's recognition of the standard
symplectic `ℝ⁴` among symplectic four-manifolds standard at infinity: `M = S²`, `F` is the
diffeomorphism of `S² × S²` built from the two families of holomorphic spheres, `ρ` is a radial
map collapsing a small disc about `∞` (`TauCeti.radialRescale`), and the positivity of `F'^* ω` on
both coordinate planes is the input of the mixed-wedge lemma
(`ContinuousAlternatingMap.pairedWedge_mul_apply_pos_of_cross_eq_zero`), which makes the linear
interpolation from `ω` to `F'^* ω` a path of symplectic forms.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, proof of Theorem 9.4.7 (ii).
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {U : Set M} {F : M × M → M × M} {ρ : M → M} {z w : M}

/-! ### The horizontal strip -/

section Right

variable (hU : IsOpen U) (hw : w ∈ U) (hF : MDifferentiableAt (I.prod I) (I.prod I) F (z, ρ w))
  (hρ : MDifferentiableAt I I ρ w)
include hU hw hF hρ

/-- On the horizontal strip, the reparametrization pulls the product form back on the first
coordinate plane to the pullback of `σ` along the horizontal leaf map `φ (·, ρ w)`. -/
theorem eval₂_prod_mfderiv_stripReparam_inl_of_mem_right (v v' : TangentSpace I z) :
    (σ.prod σ).eval₂ (stripReparam U ρ F (z, w))
        (mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (v, 0))
        (mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (v', 0)) =
      σ.eval₂ (F (z, ρ w)).1 (mfderiv I I (fun z' ↦ (F (z', ρ w)).1) z v)
        (mfderiv I I (fun z' ↦ (F (z', ρ w)).1) z v') := by
  -- The tangent vectors of `M × M` are pairs in `E × E`, but `0` and `map_zero` are stated for the
  -- tangent spaces, whose instances agree with those of `E` only up to unfolding; hence `erw`.
  have h₁ : mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (v, 0) =
      ((mfderiv I I (fun z' ↦ (F (z', ρ w)).1) z v, 0) : E × E) := by
    erw [mfderiv_stripReparam_of_mem_right hU hw hF hρ, map_zero, map_zero, add_zero]
    rfl
  have h₂ : mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (v', 0) =
      ((mfderiv I I (fun z' ↦ (F (z', ρ w)).1) z v', 0) : E × E) := by
    erw [mfderiv_stripReparam_of_mem_right hU hw hF hρ, map_zero, map_zero, add_zero]
    rfl
  rw [eval₂_prod, Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply]
  erw [h₁, h₂, SmoothBundleForm.eval₂_self, add_zero]
  rw [stripReparam_of_mem_right hw]

/-- On the horizontal strip, the reparametrization pulls the product form back on the second
coordinate plane to `σ` plus the pullback of `σ` along the derivative of `φ (z, ·) ∘ ρ`. -/
theorem eval₂_prod_mfderiv_stripReparam_inr_of_mem_right (b b' : TangentSpace I w) :
    (σ.prod σ).eval₂ (stripReparam U ρ F (z, w))
        (mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (0, b))
        (mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (0, b')) =
      σ.eval₂ (F (z, ρ w)).1
          (mfderiv I I (fun w' ↦ (F (z, w')).1) (ρ w) (mfderiv I I ρ w b))
          (mfderiv I I (fun w' ↦ (F (z, w')).1) (ρ w) (mfderiv I I ρ w b')) +
        σ.eval₂ w b b' := by
  have h₁ : mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (0, b) =
      ((mfderiv I I (fun w' ↦ (F (z, w')).1) (ρ w) (mfderiv I I ρ w b), b) : E × E) := by
    erw [mfderiv_stripReparam_of_mem_right hU hw hF hρ, map_zero, zero_add]
    rfl
  have h₂ : mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (0, b') =
      ((mfderiv I I (fun w' ↦ (F (z, w')).1) (ρ w) (mfderiv I I ρ w b'), b') : E × E) := by
    erw [mfderiv_stripReparam_of_mem_right hU hw hF hρ, map_zero, zero_add]
    rfl
  rw [eval₂_prod, Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply]
  erw [h₁, h₂]
  rw [stripReparam_of_mem_right hw]

omit hU hw hF hρ in
/-- **Positivity on the horizontal strip.** Let `F'` be the reparametrization of `F` by `ρ`, and
`(z, w)` a point with `w` in the open set `U`. Suppose that the horizontal leaf map `φ (·, ρ w)`
preserves the orientation of `σ` at `z`, that `σ` tames an almost complex structure `J` on the
surface `M` for which `φ (z, ·)` is holomorphic at `ρ w`, and that `ρ` has nonnegative Jacobian at
`w` for the orientation of `σ`. Then `F'^* ω`, for the product form `ω = σ ⊕ σ`, is positive on
both coordinate planes at `(z, w)`: on pairs `(v, 0), (v', 0)` and `(0, b), (0, b')` whose
components are positively oriented for `σ`. -/
theorem eval₂_mpullback_prod_stripReparam_pos_of_mem_right
    {J : SmoothAlmostComplexStructure I M} (hσ : σ.Tames J) (hE : Module.finrank ℝ E = 2)
    (hU : IsOpen U) (hw : w ∈ U) (hF : MDifferentiableAt (I.prod I) (I.prod I) F (z, ρ w))
    (hρ : MDifferentiableAt I I ρ w)
    (hF' : ContMDiff (I.prod I) (I.prod I) ∞ (stripReparam U ρ F))
    (hφ₁ : ∀ v v', 0 < σ.eval₂ z v v' → 0 < σ.eval₂ (F (z, ρ w)).1
      (mfderiv I I (fun z' ↦ (F (z', ρ w)).1) z v) (mfderiv I I (fun z' ↦ (F (z', ρ w)).1) z v'))
    (hφ₂ : ∀ u, mfderiv I I (fun w' ↦ (F (z, w')).1) (ρ w) (J (ρ w) u) =
      J (F (z, ρ w)).1 (mfderiv I I (fun w' ↦ (F (z, w')).1) (ρ w) u))
    (hρσ : ∀ b b', 0 < σ.eval₂ w b b' →
      0 ≤ σ.eval₂ (ρ w) (mfderiv I I ρ w b) (mfderiv I I ρ w b')) :
    (∀ v v' : TangentSpace I z, 0 < σ.eval₂ z v v' →
      0 < (SmoothForm.mpullback _ hF' (σ.prod σ)).eval₂ (z, w) (v, 0) (v', 0)) ∧
    ∀ b b' : TangentSpace I w, 0 < σ.eval₂ w b b' →
      0 < (SmoothForm.mpullback _ hF' (σ.prod σ)).eval₂ (z, w) (0, b) (0, b') := by
  refine ⟨fun v v' hv ↦ ?_, fun b b' hb ↦ ?_⟩
  -- `erw`: the vectors `(v, 0)` are elaborated in `E × E` rather than in the tangent space.
  · erw [SmoothForm.eval₂_mpullback, eval₂_prod_mfderiv_stripReparam_inl_of_mem_right hU hw hF hρ]
    exact hφ₁ v v' hv
  · erw [SmoothForm.eval₂_mpullback, eval₂_prod_mfderiv_stripReparam_inr_of_mem_right hU hw hF hρ]
    -- The holomorphic derivative pulls `σ` back to a nonnegative multiple of `σ`.
    obtain ⟨c, hc, hcσ⟩ := hσ.exists_nonneg_eval₂_map_eq_mul hE _ hφ₂
    rw [hcσ]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hc (hρσ b b' hb)) hb

end Right

/-! ### The vertical strip -/

section Left

variable (hFU : PreservesStripLeaves U F) (hU : IsOpen U) (hz : z ∈ U)
  (hF : MDifferentiableAt (I.prod I) (I.prod I) F (ρ z, w)) (hρ : MDifferentiableAt I I ρ z)
include hFU hU hz hF hρ

/-- On the vertical strip, the reparametrization pulls the product form back on the first
coordinate plane to `σ` plus the pullback of `σ` along the derivative of `θ (·, w) ∘ ρ`. -/
theorem eval₂_prod_mfderiv_stripReparam_inl_of_mem_left (v v' : TangentSpace I z) :
    (σ.prod σ).eval₂ (stripReparam U ρ F (z, w))
        (mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (v, 0))
        (mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (v', 0)) =
      σ.eval₂ z v v' +
        σ.eval₂ (F (ρ z, w)).2
          (mfderiv I I (fun z' ↦ (F (z', w)).2) (ρ z) (mfderiv I I ρ z v))
          (mfderiv I I (fun z' ↦ (F (z', w)).2) (ρ z) (mfderiv I I ρ z v')) := by
  have h₁ : mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (v, 0) =
      ((v, mfderiv I I (fun z' ↦ (F (z', w)).2) (ρ z) (mfderiv I I ρ z v)) : E × E) := by
    erw [mfderiv_stripReparam_of_mem_left hFU hU hz hF hρ, map_zero, add_zero]
    rfl
  have h₂ : mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (v', 0) =
      ((v', mfderiv I I (fun z' ↦ (F (z', w)).2) (ρ z) (mfderiv I I ρ z v')) : E × E) := by
    erw [mfderiv_stripReparam_of_mem_left hFU hU hz hF hρ, map_zero, add_zero]
    rfl
  rw [eval₂_prod, Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply]
  erw [h₁, h₂]
  rw [stripReparam_of_mem_left hFU hz]

/-- On the vertical strip, the reparametrization pulls the product form back on the second
coordinate plane to the pullback of `σ` along the vertical leaf map `θ (ρ z, ·)`. -/
theorem eval₂_prod_mfderiv_stripReparam_inr_of_mem_left (b b' : TangentSpace I w) :
    (σ.prod σ).eval₂ (stripReparam U ρ F (z, w))
        (mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (0, b))
        (mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (0, b')) =
      σ.eval₂ (F (ρ z, w)).2 (mfderiv I I (fun w' ↦ (F (ρ z, w')).2) w b)
        (mfderiv I I (fun w' ↦ (F (ρ z, w')).2) w b') := by
  have h₁ : mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (0, b) =
      ((0, mfderiv I I (fun w' ↦ (F (ρ z, w')).2) w b) : E × E) := by
    erw [mfderiv_stripReparam_of_mem_left hFU hU hz hF hρ, map_zero, map_zero, zero_add]
    rfl
  have h₂ : mfderiv (I.prod I) (I.prod I) (stripReparam U ρ F) (z, w) (0, b') =
      ((0, mfderiv I I (fun w' ↦ (F (ρ z, w')).2) w b') : E × E) := by
    erw [mfderiv_stripReparam_of_mem_left hFU hU hz hF hρ, map_zero, map_zero, zero_add]
    rfl
  rw [eval₂_prod, Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply]
  erw [h₁, h₂, SmoothBundleForm.eval₂_self, zero_add]
  rw [stripReparam_of_mem_left hFU hz]

omit hFU hU hz hF hρ in
/-- **Positivity on the vertical strip.** Let `F` preserve the strip leaves over the open set `U`,
let `F'` be its reparametrization by `ρ`, and `(z, w)` a point with `z ∈ U`. Suppose that the
vertical leaf map `θ (ρ z, ·)` preserves the orientation of `σ` at `w`, that `σ` tames an almost
complex structure `J` on the surface `M` for which `θ (·, w)` is holomorphic at `ρ z`, and that
`ρ` has nonnegative Jacobian at `z` for the orientation of `σ`. Then `F'^* ω`, for the product
form `ω = σ ⊕ σ`, is positive on both coordinate planes at `(z, w)`. -/
theorem eval₂_mpullback_prod_stripReparam_pos_of_mem_left
    {J : SmoothAlmostComplexStructure I M} (hσ : σ.Tames J) (hE : Module.finrank ℝ E = 2)
    (hFU : PreservesStripLeaves U F) (hU : IsOpen U) (hz : z ∈ U)
    (hF : MDifferentiableAt (I.prod I) (I.prod I) F (ρ z, w)) (hρ : MDifferentiableAt I I ρ z)
    (hF' : ContMDiff (I.prod I) (I.prod I) ∞ (stripReparam U ρ F))
    (hθ₁ : ∀ u, mfderiv I I (fun z' ↦ (F (z', w)).2) (ρ z) (J (ρ z) u) =
      J (F (ρ z, w)).2 (mfderiv I I (fun z' ↦ (F (z', w)).2) (ρ z) u))
    (hθ₂ : ∀ b b', 0 < σ.eval₂ w b b' → 0 < σ.eval₂ (F (ρ z, w)).2
      (mfderiv I I (fun w' ↦ (F (ρ z, w')).2) w b) (mfderiv I I (fun w' ↦ (F (ρ z, w')).2) w b'))
    (hρσ : ∀ v v', 0 < σ.eval₂ z v v' →
      0 ≤ σ.eval₂ (ρ z) (mfderiv I I ρ z v) (mfderiv I I ρ z v')) :
    (∀ v v' : TangentSpace I z, 0 < σ.eval₂ z v v' →
      0 < (SmoothForm.mpullback _ hF' (σ.prod σ)).eval₂ (z, w) (v, 0) (v', 0)) ∧
    ∀ b b' : TangentSpace I w, 0 < σ.eval₂ w b b' →
      0 < (SmoothForm.mpullback _ hF' (σ.prod σ)).eval₂ (z, w) (0, b) (0, b') := by
  refine ⟨fun v v' hv ↦ ?_, fun b b' hb ↦ ?_⟩
  · erw [SmoothForm.eval₂_mpullback,
      eval₂_prod_mfderiv_stripReparam_inl_of_mem_left hFU hU hz hF hρ]
    -- The holomorphic derivative pulls `σ` back to a nonnegative multiple of `σ`.
    obtain ⟨c, hc, hcσ⟩ := hσ.exists_nonneg_eval₂_map_eq_mul hE _ hθ₁
    rw [hcσ]
    exact add_pos_of_pos_of_nonneg hv (mul_nonneg hc (hρσ v v' hv))
  · erw [SmoothForm.eval₂_mpullback,
      eval₂_prod_mfderiv_stripReparam_inr_of_mem_left hFU hU hz hF hρ]
    exact hθ₂ b b' hb

end Left

end TauCeti.SmoothTwoForm
