/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.DegreeOne

/-!
# Hodge duality of the Witten Laplacian

Let `M` be an oriented Riemannian manifold of dimension `m` and `f` a smooth function on `M`. The
Witten differential `d_t = e^{-t f} d e^{t f}` and codifferential `d_t^* = e^{t f} d^* e^{-t f}`
are conjugate to `d` and `d^*` by multiplication by positive functions, which commutes with the
Hodge star `⋆`. So the identities `⋆d^* = ± d⋆` and `⋆d = ± d^*⋆` give
`⋆d_t^* = (-1) ^ (k + 1) d_{-t}⋆` and `⋆d_t = (-1) ^ (k + 1) d_{-t}^*⋆` on forms of degree
`k + 1` and `k` (`TauCeti.hodgeStar_wittenCodifferential`, `TauCeti.hodgeStar_wittenExtDerivₗ`),
with the sign of `t` reversed. The signs cancel in the Laplacian, so the Hodge star carries the
Witten Laplacian `Δ_t` on `k`-forms to `Δ_{-t}` on `(m - k)`-forms:

`⋆Δ_t α = Δ_{-t} ⋆α`

(`TauCeti.hodgeStar_wittenLaplacian`). Since `d_{-t}` is the Witten differential of `-f` at `t`,
this is Witten's form of Poincaré duality, which exchanges the critical points of index `k` of `f`
with those of index `m - k` of `-f`.

In the expansion `Δ_t = Δ + t K_f + t² |df|²` the Hodge Laplacian and the potential commute with
`⋆` and are even in `t`, so the Hessian term, the coefficient of `t`, anticommutes with `⋆`:
`⋆K_f α = -K_f ⋆α` (`TauCeti.hodgeStar_wittenHessianTerm`), and at each point
`K_f(x) ∘ ⋆ = -⋆ ∘ K_f(x)` on the alternating forms of `TₓM`
(`TauCeti.wittenHessianEnd_formHodgeStarCLM`).

The operators `∑_{i,j} cᵢⱼ [ε_{eᵢ}, ι_{eⱼ}]`, where `ε_{eᵢ} = ⟪eᵢ, ·⟫ ∧ ·`, with a symmetric
matrix `c` and any family of vectors `e` anticommute with `⋆` as well
(`Orientation.formHodgeStar_sum_sum_smul_wedgeCovector_curryLeft_sub`). Hence Witten's frame
formula `K_f(x) = ∑_{i,j} Hess f(eᵢ, eⱼ) [ε_{eᵢ}, ι_{eⱼ}]` holds in degree `m - j` as soon as it
holds in degree `j`, for `0 < j < m` (`TauCeti.wittenHessianEnd_apply_of_forall`). From the
formula on one-forms (`TauCeti.wittenHessianEnd_one_apply`) this gives it on forms of degree
`m - 1` (`TauCeti.wittenHessianEnd_codegree_one_apply`). Together with degree `0` and the top
degree, where `K_f(x)` is multiplication by `±Δf(x)` (`TauCeti.wittenHessianEnd_zero`,
`TauCeti.wittenHessianEnd_top`), this computes `K_f(x)` from the Hessian of `f` in degrees `0`,
`1`, `m - 1` and `m`, hence in every degree when `m ≤ 3`.

## Main results

* `TauCeti.hodgeStar_wittenCodifferential`, `TauCeti.hodgeStar_wittenExtDerivₗ`:
  `⋆d_t^* = (-1) ^ (k + 1) d_{-t}⋆` and `⋆d_t = (-1) ^ (k + 1) d_{-t}^*⋆`.
* `TauCeti.hodgeStar_wittenLaplacian`: `⋆Δ_t α = Δ_{-t} ⋆α`.
* `TauCeti.hodgeStar_wittenHessianTerm`: `⋆K_f α = -K_f ⋆α`.
* `TauCeti.wittenHessianEnd_formHodgeStarCLM`: `K_f(x) (⋆a) = -⋆(K_f(x) a)` at each point.
* `TauCeti.wittenHessianEnd_apply_of_forall`: the frame formula passes from degree `k + 1` to
  degree `m - k - 1`.
* `TauCeti.wittenHessianEnd_codegree_one_apply`: **Witten's frame formula** on forms of degree
  `m - 1`.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2
  (the Witten Laplacian, its expansion in an orthonormal frame, and the duality between `f` and
  `-f`).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ}

/-- **The Hodge star of the Witten codifferential**: `⋆d_t^* β = (-1) ^ (k + 1) d_{-t} ⋆β` for a
`(k + 1)`-form `β`, the conjugate by `e^{t f}` of `⋆d^* β = (-1) ^ (k + 1) d⋆β`. -/
theorem hodgeStar_wittenCodifferential (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m) (β : SmoothForm I M ℝ (k + 1)) :
    SmoothForm.hodgeStar o hkl' (wittenCodifferential o f t hkl β) =
      (-1 : ℝ) ^ (k + 1) • wittenExtDerivₗ f (-t) l (SmoothForm.hodgeStar o hkl β) := by
  rw [wittenCodifferential_def, hodgeStar_expSMulEquiv,
    SmoothForm.hodgeStar_codifferential o hkl hkl', hodgeStar_expSMulEquiv, map_smul,
    wittenExtDerivₗ_def, neg_neg]

/-- **The Hodge star of the Witten differential**: `⋆d_t α = (-1) ^ (k + 1) d_{-t}^* ⋆α` for a
`k`-form `α`, the conjugate by `e^{-t f}` of `⋆dα = (-1) ^ (k + 1) d^*⋆α`. -/
theorem hodgeStar_wittenExtDerivₗ (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) (hkl : k + (l + 1) = m) (hlk : l + 1 + k = m) (hkl' : k + 1 + l = m)
    (α : SmoothForm I M ℝ k) :
    SmoothForm.hodgeStar o hkl' (wittenExtDerivₗ f t k α) =
      (-1 : ℝ) ^ (k + 1) • wittenCodifferential o f (-t) hlk (SmoothForm.hodgeStar o hkl α) := by
  rw [wittenExtDerivₗ_def, hodgeStar_expSMulEquiv, SmoothForm.hodgeStar_mextDeriv o hkl hlk hkl',
    hodgeStar_expSMulEquiv, map_smul, wittenCodifferential_def, neg_neg]

/-- **Hodge duality of the Witten Laplacian**: `⋆Δ_t α = Δ_{-t} ⋆α`. The Hodge star carries the
Witten Laplacian of `f` on `k`-forms to the Witten Laplacian with the opposite parameter, that is
the Witten Laplacian of `-f`, on `(m - k)`-forms. -/
theorem hodgeStar_wittenLaplacian (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (t : ℝ) (hkl : k + l = m) (hlk : l + k = m) (α : SmoothForm I M ℝ k) :
    SmoothForm.hodgeStar o hkl (wittenLaplacian o f t hkl α) =
      wittenLaplacian o f (-t) hlk (SmoothForm.hodgeStar o hkl α) := by
  -- The signs `(-1) ^ (k + 1)` of `⋆d_t` and `⋆d_t^*` cancel in `d_t^* d_t` and `d_t d_t^*`.
  rw [wittenLaplacian_def, wittenLaplacian_def]
  refine SmoothForm.hodgeStar_laplacian o _ _ _ _ (fun hkl hkl' hlk α ↦ ?_)
    (fun hkl hlk α ↦ ?_) hkl hlk α
  · rw [hodgeStar_wittenCodifferential o f t hkl hkl', hodgeStar_wittenExtDerivₗ o f t hkl' hlk hkl,
      map_smul, smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul]
  · rw [hodgeStar_wittenExtDerivₗ o f t (by omega) hlk hkl,
      hodgeStar_wittenCodifferential o f t hkl (by omega), map_smul, smul_smul, ← pow_add,
      Even.neg_one_pow ⟨_, rfl⟩, one_smul]

/-- **The Hessian term anticommutes with the Hodge star**: `⋆K_f α = -K_f ⋆α`. In
`Δ_t = Δ + t K_f + t² |df|²` only the Hessian term is odd in `t`, so it is half the difference
of `Δ_1` and `Δ_{-1}`, which `⋆` exchanges (`TauCeti.hodgeStar_wittenLaplacian`). -/
theorem hodgeStar_wittenHessianTerm (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯)
    (hkl : k + l = m) (hlk : l + k = m) (α : SmoothForm I M ℝ k) :
    SmoothForm.hodgeStar o hkl (wittenHessianTerm o f hkl α) =
      -wittenHessianTerm o f hlk (SmoothForm.hodgeStar o hkl α) := by
  have h₁ := hodgeStar_wittenLaplacian o f 1 hkl hlk α
  have h₂ := hodgeStar_wittenLaplacian o f (-1) hkl hlk α
  simp only [wittenLaplacian_eq_add_smul_add_smul, neg_neg, LinearMap.add_apply,
    LinearMap.smul_apply, map_add, map_neg, one_smul, neg_one_sq, neg_smul, one_pow] at h₁ h₂
  linear_combination (norm := module) (2⁻¹ : ℝ) • h₁ - (2⁻¹ : ℝ) • h₂

section Pointwise

variable [T2Space M]

/-- **The Hessian term at a point anticommutes with the Hodge star**: for an alternating `k`-form
`a` on `TₓM`, `K_f(x) (⋆a) = -⋆(K_f(x) a)`. -/
theorem wittenHessianEnd_formHodgeStarCLM (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (hkl : k + l = m) (hlk : l + k = m) (x : M)
    (a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    wittenHessianEnd o f hlk x (formHodgeStarCLM o hkl x a) =
      -formHodgeStarCLM o hkl x (wittenHessianEnd o f hkl x a) := by
  obtain ⟨α, rfl⟩ := SmoothForm.exists_val_eq x a
  have hstar (β : SmoothForm I M ℝ k) :
      formHodgeStarCLM o hkl x (β.val x) = (SmoothForm.hodgeStar o hkl β).val x := by
    rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_eq_formHodgeStarCLM]
  rw [hstar, ← wittenHessianTerm_apply_eq_wittenHessianEnd,
    ← wittenHessianTerm_apply_eq_wittenHessianEnd, hstar, hodgeStar_wittenHessianTerm o f hkl hlk,
    Submodule.coe_neg, Pi.neg_apply, neg_neg]

/-- **Witten's frame formula passes to the complementary degree**: if at `x` the Hessian term on
`(k + 1)`-forms is `K_f(x) = ∑_{i,j} Hess f(bᵢ, bⱼ) [ε_{bᵢ}, ι_{bⱼ}]` for a family of tangent
vectors `b`, then the same formula holds on forms of the complementary degree `l + 1`, where
`k + 1 + l + 1 = m`. Here `[ε_{bᵢ}, ι_{bⱼ}] a = ε_{bᵢ} ι_{bⱼ} a - ι_{bⱼ} ε_{bᵢ} a`, with
`ε_{bᵢ} = ⟪bᵢ, ·⟫ ∧ ·` (`TauCeti.wedgeCovector`) and `ι_{bⱼ} a = a.curryLeft bⱼ`. Both sides
anticommute with the Hodge star (`TauCeti.wittenHessianEnd_formHodgeStarCLM` and
`Orientation.formHodgeStar_sum_sum_smul_wedgeCovector_curryLeft_sub`, by the symmetry of the
Hessian), which is onto. -/
theorem wittenHessianEnd_apply_of_forall (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (hkl : k + 1 + (l + 1) = m) (hlk : l + 1 + (k + 1) = m) (x : M)
    {ι : Type*} [Fintype ι] (b : ι → TangentSpace I x)
    (h : ∀ a : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ, wittenHessianEnd o f hkl x a =
      ∑ i, ∑ j, Manifold.hessian I f x (b i) (b j) •
        (wedgeCovector (b i) k (a.curryLeft (b j)) -
          (wedgeCovector (b i) (k + 1) a).curryLeft (b j)))
    (a : TangentSpace I x [⋀^Fin (l + 1)]→L[ℝ] ℝ) :
    wittenHessianEnd o f hlk x a =
      ∑ i, ∑ j, Manifold.hessian I f x (b i) (b j) •
        (wedgeCovector (b i) l (a.curryLeft (b j)) -
          (wedgeCovector (b i) (l + 1) a).curryLeft (b j)) := by
  obtain ⟨c, rfl⟩ := (formHodgeStarCLE o hkl x).surjective a
  have hc : formHodgeStarCLE o hkl x c = formHodgeStarCLM o hkl x c := by
    rw [formHodgeStarCLE_apply, formHodgeStarCLM_apply]
  let := o.fact_finrank_tangentSpace x
  have hsymm (i j : ι) :
      Manifold.hessian I f x (b i) (b j) = Manifold.hessian I f x (b j) (b i) :=
    Manifold.hessian_symm x (f.contMDiff.contMDiffAt.of_le (by simp)) _ _
  rw [hc, wittenHessianEnd_formHodgeStarCLM o f hkl hlk x c, h c, formHodgeStarCLM_apply,
    formHodgeStarCLM_apply,
    (o.orientationAt x).formHodgeStar_sum_sum_smul_wedgeCovector_curryLeft_sub b _ hsymm,
    neg_neg]

/-- **Witten's frame formula on forms of degree `m - 1`**: on an oriented Riemannian manifold of
dimension `m = l + 2`, in every orthonormal basis `(eᵢ)` of the tangent space at `x`, the Hessian
term acts on `(l + 1)`-forms by

`K_f(x) a = ∑_{i,j} Hess f(eᵢ, eⱼ) [eⁱ ∧ ·, ι_{eⱼ}] a`,

where `[eⁱ ∧ ·, ι_{eⱼ}] a = eⁱ ∧ ι_{eⱼ} a - ι_{eⱼ} (eⁱ ∧ a)`. This is the Hodge dual of the formula
on one-forms, `TauCeti.wittenHessianEnd_one_apply`. -/
theorem wittenHessianEnd_codegree_one_apply (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (hlk : l + 1 + 1 = m) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (a : TangentSpace I x [⋀^Fin (l + 1)]→L[ℝ] ℝ) :
    wittenHessianEnd o f hlk x a =
      ∑ i, ∑ j, Manifold.hessian I f x (b i) (b j) •
        (wedgeCovector (b i) l (a.curryLeft (b j)) -
          (wedgeCovector (b i) (l + 1) a).curryLeft (b j)) :=
  wittenHessianEnd_apply_of_forall o f (k := 0) (by omega) hlk x b
    (wittenHessianEnd_one_apply o f (by omega) x b) a

end Pointwise

end TauCeti
