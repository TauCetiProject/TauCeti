/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Symplectic.Manifold.Prod

/-!
# Diffeomorphisms preserving a product form

On a product `M × N` of manifolds carrying two-forms `σ` and `τ`, this file describes two kinds of
diffeomorphisms preserving the product form `pr₁*σ + pr₂*τ` (`TauCeti.SmoothTwoForm.prod`).

* **Product maps.** The determination of the factors of a product form by the form
  (`TauCeti.SmoothTwoForm.prod_inj`, for nonempty factors) shows that a product `f × g` of
  diffeomorphisms preserves `pr₁*σ + pr₂*τ` exactly when `f` preserves `σ` and `g` preserves `τ`
  (`TauCeti.SmoothTwoForm.prodCongr_mem_diffeomorphStabilizer_prod_iff`): pulling back along
  `f × g` gives the product form of the pullbacks.
* **The factor swap.** Exchanging the factors pulls `pr₁*τ + pr₂*σ` on `N × M` back to
  `pr₁*σ + pr₂*τ` on `M × N` (`TauCeti.SmoothTwoForm.mpullback_prodComm_prod`). So on `M × M` the
  swap `(x, y) ↦ (y, x)` preserves `pr₁*σ + pr₂*σ`
  (`TauCeti.SmoothTwoForm.prodComm_mem_diffeomorphStabilizer_prod_self`): for two area forms of
  equal area on `S² × S²`, the swap is a symplectomorphism exchanging the two rulings.

## Main results

* `TauCeti.SmoothTwoForm.prod_inj`: the product form determines its two factors.
* `TauCeti.SmoothTwoForm.prodCongr_mem_diffeomorphStabilizer_prod_iff`: a product of
  diffeomorphisms preserves the product form exactly when each factor preserves its form.
* `TauCeti.SmoothTwoForm.mpullback_prodComm_prod`,
  `TauCeti.SmoothTwoForm.prodComm_mem_diffeomorphStabilizer_prod_self`: the factor swap exchanges
  the two factors of a product form, and preserves the product of a form with itself.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52** (2012), §9.5 (the symplectomorphisms of `S² × S²`).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- The product form `pr₁*σ + pr₂*τ` evaluated on two tangent vectors of the first factor at
`(x, y)` is `σ` evaluated on them. -/
private theorem eval₂_prod_inl (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) (x : M) (y : N)
    (v w : TangentSpace I x) :
    (prod σ τ).eval₂ (x, y) ((Manifold.tangentSpaceProdEquiv (x, y)).symm (v, 0))
        ((Manifold.tangentSpaceProdEquiv (x, y)).symm (w, 0)) =
      σ.eval₂ x v w := by
  rw [eval₂_prod, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    SmoothBundleForm.eval₂_self, add_zero]

/-- The product form `pr₁*σ + pr₂*τ` evaluated on two tangent vectors of the second factor at
`(x, y)` is `τ` evaluated on them. -/
private theorem eval₂_prod_inr (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) (x : M) (y : N)
    (v w : TangentSpace J y) :
    (prod σ τ).eval₂ (x, y) ((Manifold.tangentSpaceProdEquiv (x, y)).symm (0, v))
        ((Manifold.tangentSpaceProdEquiv (x, y)).symm (0, w)) =
      τ.eval₂ y v w := by
  rw [eval₂_prod, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    SmoothBundleForm.eval₂_self, zero_add]

/-- **The product form determines its factors.** On a product of nonempty manifolds,
`pr₁*σ + pr₂*τ = pr₁*σ' + pr₂*τ'` exactly when `σ = σ'` and `τ = τ'`: restricted to the tangent
vectors of one factor, the product form is the form of that factor. -/
theorem prod_inj [Nonempty M] [Nonempty N] {σ σ' : SmoothTwoForm I M}
    {τ τ' : SmoothTwoForm J N} : prod σ τ = prod σ' τ' ↔ σ = σ' ∧ τ = τ' := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ h.1 ▸ h.2 ▸ rfl⟩
  · obtain ⟨y⟩ := ‹Nonempty N›
    refine SmoothBundleForm.ext fun x v ↦ ?_
    rw [SmoothBundleForm.apply_eq_of_eval₂_eq fun v w ↦ ?_]
    rw [← eval₂_prod_inl σ τ x y, ← eval₂_prod_inl σ' τ' x y, h]
  · obtain ⟨x⟩ := ‹Nonempty M›
    refine SmoothBundleForm.ext fun y v ↦ ?_
    rw [SmoothBundleForm.apply_eq_of_eval₂_eq fun v w ↦ ?_]
    rw [← eval₂_prod_inr σ τ x y, ← eval₂_prod_inr σ' τ' x y, h]

/-- **Product maps preserving a product form.** On a product of nonempty manifolds, the product
`f × g` of diffeomorphisms preserves `pr₁*σ + pr₂*τ` exactly when `f` preserves `σ` and `g`
preserves `τ`. -/
theorem prodCongr_mem_diffeomorphStabilizer_prod_iff [Nonempty M] [Nonempty N]
    {σ : SmoothTwoForm I M} {τ : SmoothTwoForm J N} {f : M ≃ₘ⟮I, I⟯ M} {g : N ≃ₘ⟮J, J⟯ N} :
    f.prodCongr g ∈ SmoothForm.diffeomorphStabilizer (prod σ τ) ↔
      f ∈ SmoothForm.diffeomorphStabilizer σ ∧ g ∈ SmoothForm.diffeomorphStabilizer τ := by
  -- Pulling back along `f × g` gives the product form of the pullbacks.
  have h : SmoothForm.mpullback (f.prodCongr g) (f.prodCongr g).contMDiff (prod σ τ) =
      prod (SmoothForm.mpullback f f.contMDiff σ) (SmoothForm.mpullback g g.contMDiff τ) :=
    mpullback_prodMap_prod f.contMDiff g.contMDiff σ τ
  rw [SmoothForm.mem_diffeomorphStabilizer, h, prod_inj, SmoothForm.mem_diffeomorphStabilizer,
    SmoothForm.mem_diffeomorphStabilizer]

/-- **Exchanging the factors of a product form.** The swap `M × N → N × M` pulls the product form
`pr₁*τ + pr₂*σ` on `N × M` back to the product form `pr₁*σ + pr₂*τ` on `M × N`. -/
theorem mpullback_prodComm_prod (σ : SmoothTwoForm I M) (τ : SmoothTwoForm J N) :
    SmoothForm.mpullback (Diffeomorph.prodComm I J M N ∞)
        (Diffeomorph.prodComm I J M N ∞).contMDiff (prod τ σ) =
      prod σ τ := by
  simp only [prod_def, map_add, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp,
    Diffeomorph.coe_prodComm, Function.comp_def, Prod.fst_swap, Prod.snd_swap]
  exact add_comm _ _

/-- **The factor swap preserves the square of a form.** On `M × M`, the swap `(x, y) ↦ (y, x)`
preserves the product form `pr₁*σ + pr₂*σ`. -/
theorem prodComm_mem_diffeomorphStabilizer_prod_self (σ : SmoothTwoForm I M) :
    Diffeomorph.prodComm I I M M ∞ ∈ SmoothForm.diffeomorphStabilizer (prod σ σ) :=
  SmoothForm.mem_diffeomorphStabilizer.mpr (mpullback_prodComm_prod σ σ)

end TauCeti.SmoothTwoForm
