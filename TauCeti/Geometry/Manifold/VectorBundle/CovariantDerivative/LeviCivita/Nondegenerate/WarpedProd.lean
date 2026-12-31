/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Gradient
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.WarpedProd
public import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.Riemannian.WarpedProd.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Koszul.WarpedProd

/-!
# The Levi-Civita connection of a semi-Riemannian warped product

Let `g₁` and `g₂` be nondegenerate metrics of class `C^k`, `k ≠ 0`, and of any signatures on `M`
and `N`, and let `f : M → ℝ` be a nowhere vanishing function of class `C^k`. Let `D₁`, `D₂` and `∇`
be Levi-Civita connections of `g₁`, of `g₂` and of the warped product `g₁ + f² g₂` on `M × N`. On a
product vector field `(Y₁, Y₂)`, in the direction `(u₁, u₂)` at `(x, y)`,

`∇_(u₁, u₂) (Y₁, Y₂) =`
`  (D₁_u₁ Y₁ - f g₂(u₂, Y₂) grad f, D₂_u₂ Y₂ + (df(u₁) / f) Y₂ + (df(Y₁) / f) u₂)`,

where `grad f` is the gradient for `g₁` (`TauCeti.Manifold.ContMDiffNondegenerateMetric.gradient`).
For metrics installed as Riemannian bundle instances this is
`TauCeti.Manifold.IsWarpedProduct.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField`, where
the metrics need only be `C¹` and `f` may vanish. Both use the Koszul expression of a warped sum of
bilinear forms (`TauCeti.Manifold.koszulBilinear_warpedProdTangentSpaceBilinear_prodVectorField`).

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `koszul_warpedProdTangentSpace_prodVectorField`: the Koszul expression of a warped product on
  product fields.
* `IsLeviCivitaConnection.tangentSpaceProdEquiv_cov_warpedProdTangentSpace_prodVectorField`: the
  Levi-Civita connection of a warped product on product fields.

In the namespace `TauCeti.Manifold.IsWarpedProduct`:

* `isLeviCivitaConnection_warpedProdTangentSpace`: the Levi-Civita connection of a Riemannian warped
  product is one of the warped product of the associated nondegenerate metrics.
* `exists_isLeviCivitaConnection_warpedProdTangentSpace`: the same without assumptions on the
  warping function and the metrics of the factors, for a suitable smooth warping function.

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `isLeviCivitaConnection_prodTangentSpace_leviCivitaConnection`: the Levi-Civita connection of a
  Riemannian product is one of the orthogonal product of the associated nondegenerate metrics.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press (1983), Chapter 7, Proposition 35.
-/

public section

noncomputable section

open Bundle FiberBundle Manifold VectorField
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] {k : ℕ∞ω}
  {g₁ : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {g₂ : ContMDiffNondegenerateMetric (I := J) (M := N) k}
  {f : M → ℝ} {hf : ContMDiff I 𝓘(ℝ) k f} {hf₀ : ∀ x, f x ≠ 0}
  {X₁ Y₁ Z₁ : Π x : M, TangentSpace I x} {X₂ Y₂ Z₂ : Π y : N, TangentSpace J y}
  {p : M × N}

/-- On product fields, the Koszul expression of the warped product `g₁ + f² g₂` is
`K₁ + f² K₂ + 2 f (df(X₁) g₂(Y₂, Z₂) + df(Y₁) g₂(Z₂, X₂) - df(Z₁) g₂(X₂, Y₂))`, where `K₁` and `K₂`
are the Koszul expressions of the factors. -/
theorem koszul_warpedProdTangentSpace_prodVectorField [CompleteSpace E] [CompleteSpace F]
    (hk : k ≠ 0) (hX₁ : MDiffAt (T% X₁) p.1) (hY₁ : MDiffAt (T% Y₁) p.1)
    (hZ₁ : MDiffAt (T% Z₁) p.1) (hX₂ : MDiffAt (T% X₂) p.2) (hY₂ : MDiffAt (T% Y₂) p.2)
    (hZ₂ : MDiffAt (T% Z₂) p.2) :
    (g₁.warpedProdTangentSpace f hf hf₀ g₂).koszul (prodVectorField X₁ X₂)
        (prodVectorField Y₁ Y₂) (prodVectorField Z₁ Z₂) p =
      g₁.koszul X₁ Y₁ Z₁ p.1 + f p.1 ^ 2 * g₂.koszul X₂ Y₂ Z₂ p.2 +
        2 * f p.1 * (mvfderiv I f p.1 (X₁ p.1) * g₂ p.2 (Y₂ p.2) (Z₂ p.2) +
          mvfderiv I f p.1 (Y₁ p.1) * g₂ p.2 (Z₂ p.2) (X₂ p.2) -
          mvfderiv I f p.1 (Z₁ p.1) * g₂ p.2 (X₂ p.2) (Y₂ p.2)) := by
  have hK := koszulBilinear_warpedProdTangentSpaceBilinear_prodVectorField
    (fun _ _ ↦ g₁.mdifferentiableAt_apply hk) (fun _ _ ↦ g₂.mdifferentiableAt_apply hk)
    (hf.mdifferentiableAt hk) hX₁ hY₁ hZ₁ hX₂ hY₂ hZ₂
  simpa only [koszul_apply, koszulBilinear_apply,
    warpedProdTangentSpace_apply_eq_warpedProdTangentSpaceBilinear] using hK

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {D₁ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {D₂ : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
  {cov : CovariantDerivative (I.prod J) (E × F) (fun p : M × N ↦ TangentSpace (I.prod J) p)}

/-- **The Levi-Civita connection of a semi-Riemannian warped product** `g₁ + f² g₂`, on a product
field `(Y₁, Y₂)` in the direction `v = (u₁, u₂)` at `p = (x, y)`:

`∇_v (Y₁, Y₂) = (D₁_u₁ Y₁ - f(x) g₂(u₂, Y₂ y) grad f(x),`
`  D₂_u₂ Y₂ + (df_x(u₁) / f(x)) Y₂ y + (df_x(Y₁ x) / f(x)) u₂)`. -/
theorem IsLeviCivitaConnection.tangentSpaceProdEquiv_cov_warpedProdTangentSpace_prodVectorField
    (h : (g₁.warpedProdTangentSpace f hf hf₀ g₂).IsLeviCivitaConnection cov)
    (h₁ : g₁.IsLeviCivitaConnection D₁) (h₂ : g₂.IsLeviCivitaConnection D₂) (hk : k ≠ 0)
    (hY₁ : MDiffAt (T% Y₁) p.1) (hY₂ : MDiffAt (T% Y₂) p.2) (v : TangentSpace (I.prod J) p) :
    tangentSpaceProdEquiv p (cov (prodVectorField Y₁ Y₂) p v) =
      (D₁ Y₁ p.1 (tangentSpaceProdEquiv p v).1 -
          (f p.1 * g₂ p.2 (tangentSpaceProdEquiv p v).2 (Y₂ p.2)) • g₁.gradient f p.1,
        D₂ Y₂ p.2 (tangentSpaceProdEquiv p v).2 +
          (mvfderiv I f p.1 (tangentSpaceProdEquiv p v).1 / f p.1) • Y₂ p.2 +
          (mvfderiv I f p.1 (Y₁ p.1) / f p.1) • (tangentSpaceProdEquiv p v).2) := by
  set e := tangentSpaceProdEquiv (I := I) (J := J) p
  -- Realise a tangent vector as the value at `p` of a differentiable product field.
  have hd₁ (w : TangentSpace (I.prod J) p) :=
    mdifferentiableAt_extend I E (V := TangentSpace I) (e w).1
  have hd₂ (w : TangentSpace (I.prod J) p) :=
    mdifferentiableAt_extend J F (V := TangentSpace J) (e w).2
  have hval (w : TangentSpace (I.prod J) p) :
      prodVectorField (extend E (e w).1 : Π x : M, TangentSpace I x)
        (extend F (e w).2 : Π y : N, TangentSpace J y) p = w := by
    apply e.injective
    rw [tangentSpaceProdEquiv_prodVectorField, extend_apply_self, extend_apply_self]
  apply e.symm.injective
  refine sub_eq_zero.mp (((g₁.warpedProdTangentSpace f hf hf₀ g₂).nondegenerate p).1 _ fun w ↦ ?_)
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply, sub_eq_zero]
  -- The Koszul formula determines the connection, and on these product fields the Koszul
  -- expression of the warped product is that of the factors plus the derivatives of `f`.
  have hkoszul := h.two_apply_eq_koszul (mdifferentiableAt_prodVectorField (hd₁ v) (hd₂ v))
    (mdifferentiableAt_prodVectorField hY₁ hY₂) (mdifferentiableAt_prodVectorField (hd₁ w) (hd₂ w))
  rw [koszul_warpedProdTangentSpace_prodVectorField hk (hd₁ v) hY₁ (hd₁ w) (hd₂ v) hY₂ (hd₂ w),
    ← h₁.two_apply_eq_koszul (hd₁ v) hY₁ (hd₁ w), ← h₂.two_apply_eq_koszul (hd₂ v) hY₂ (hd₂ w),
    hval, hval, extend_apply_self, extend_apply_self, extend_apply_self,
    extend_apply_self] at hkoszul
  rw [e.symm_apply_apply, warpedProdTangentSpace_apply (p := p) (v := e.symm _),
    e.apply_symm_apply]
  have hf' := hf₀ p.1
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
    apply_gradient_left] at hkoszul ⊢
  rw [g₂.apply_comm p.2 (e w).2 (e v).2] at hkoszul
  field_simp
  linear_combination hkoszul / 2

/-! ### Warped products of Riemannian bundle instances -/

/-- If the Riemannian metric of `M × N` is the warped product of those of `M` and `N`, with a smooth
nowhere vanishing warping function, then its Levi-Civita connection is a Levi-Civita connection of
the warped product of the metrics of `M` and `N` viewed as nondegenerate metrics. -/
theorem _root_.TauCeti.Manifold.IsWarpedProduct.isLeviCivitaConnection_warpedProdTangentSpace
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
    [IsContMDiffRiemannianBundle (I.prod J) 1 (E × F) (fun p : M × N ↦ TangentSpace (I.prod J) p)]
    (h : IsWarpedProduct I J N f) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0) :
    ((ofRiemannianBundle I M).warpedProdTangentSpace f hf hf₀
      (ofRiemannianBundle J N)).IsLeviCivitaConnection
        (CovariantDerivative.leviCivitaConnection (I.prod J) (M × N)) :=
  (isLeviCivitaConnection_iff_of_apply_eq_inner fun p v w ↦ by
    rw [warpedProdTangentSpace_apply, ofRiemannianBundle_apply, ofRiemannianBundle_apply,
      h.inner_eq]).mpr (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I.prod J))

/-- Let the smooth Riemannian metric of a nonempty product `M × N` be the warped product of those
of `M` and `N`. Then the metrics of `M` and `N` are smooth, and the Levi-Civita connection of
`M × N` is a Levi-Civita connection of the warped product of the associated nondegenerate metrics
for a smooth nowhere vanishing warping function `f'`. If the original warping function `f` is
continuous, `f'` can be `f` itself, unless the fibre has dimension zero. This reduces statements on
Riemannian warped products to those on nondegenerate metrics. -/
theorem _root_.TauCeti.Manifold.IsWarpedProduct.exists_isLeviCivitaConnection_warpedProdTangentSpace
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [RiemannianBundle (fun p : M × N ↦ TangentSpace (I.prod J) p)]
    [IsContMDiffRiemannianBundle (I.prod J) ∞ (E × F) (fun p : M × N ↦ TangentSpace (I.prod J) p)]
    (h : IsWarpedProduct I J N f) (p : M × N) :
    ∃ (f' : M → ℝ) (hf' : ContMDiff I 𝓘(ℝ) ∞ f') (hf'₀ : ∀ x, f' x ≠ 0)
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x))
      (_ : IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)),
      (Continuous f → Subsingleton F ∨ f' = f) ∧
        ((ofRiemannianBundle I M).warpedProdTangentSpace f' hf' hf'₀
          (ofRiemannianBundle J N)).IsLeviCivitaConnection
            (CovariantDerivative.leviCivitaConnection (I.prod J) (M × N)) := by
  obtain ⟨f', hf', hf'₀, h', hff'⟩ := h.exists_contMDiff_ne_zero p.2
  have := h'.isContMDiffRiemannianBundle_base (n := ∞) p.2
  have := h'.isContMDiffRiemannianBundle_fiber (n := ∞) (hf'₀ p.1)
  exact ⟨f', hf', hf'₀, ‹_›, ‹_›, hff', h'.isLeviCivitaConnection_warpedProdTangentSpace hf' hf'₀⟩

variable (I M J N) in
open scoped TauCeti in
/-- The Levi-Civita connection of the Riemannian product `M × N` is a Levi-Civita connection of the
orthogonal product of the metrics of `M` and `N` viewed as nondegenerate metrics. This reduces
statements on Riemannian products to those on nondegenerate metrics. -/
theorem isLeviCivitaConnection_prodTangentSpace_leviCivitaConnection
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] :
    ((ofRiemannianBundle I M).prodTangentSpace (ofRiemannianBundle J N)).IsLeviCivitaConnection
      (CovariantDerivative.leviCivitaConnection (I.prod J) (M × N)) := by
  rw [prodTangentSpace_ofRiemannianBundle]
  exact isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection (I.prod J) (M × N)

end TauCeti.Manifold.ContMDiffNondegenerateMetric
