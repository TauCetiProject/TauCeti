/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion
public import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Normed.Lp.ProdLp.Topology
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# The completed tensor product of two Hilbert sums and its even and odd parts

Let `V₀`, `V₁`, `W₀` and `W₁` be inner product spaces over `𝕜`, and write `V ⊗̂ W` for the
completed Hilbert tensor product `UniformSpace.Completion (V ⊗[𝕜] W)`. The completed tensor
product of the Hilbert sums `V₀ ⊕ V₁` and `W₀ ⊕ W₁` (the `L²` products `WithLp 2 (V₀ × V₁)` and
`WithLp 2 (W₀ × W₁)`) splits into the four completed tensor products of the summands. This file
arranges them as

`(V₀ ⊕ V₁) ⊗̂ (W₀ ⊕ W₁) ≃ ((V₀ ⊗̂ W₀) ⊕ (V₁ ⊗̂ W₁)) ⊕ ((V₁ ⊗̂ W₀) ⊕ (V₀ ⊗̂ W₁))`,

a linear isometric equivalence (`TensorProduct.evenOddIsometryCompletion`) sending
`(x₀, x₁) ⊗ (y₀, y₁)` to `((x₀ ⊗ y₀, x₁ ⊗ y₁), (x₁ ⊗ y₀, x₀ ⊗ y₁))`
(`TensorProduct.evenOddIsometryCompletion_coe_tmul`). Already on the algebraic tensor product, the
square of the norm of a finite sum `∑ₐ (x₀ₐ, x₁ₐ) ⊗ (y₀ₐ, y₁ₐ)` is the sum of the squares of the
norms of its four components `∑ₐ x₀ₐ ⊗ y₀ₐ`, `∑ₐ x₁ₐ ⊗ y₁ₐ`, `∑ₐ x₁ₐ ⊗ y₀ₐ` and `∑ₐ x₀ₐ ⊗ y₁ₐ`
(`TensorProduct.norm_sum_toLp_tmul_toLp_sq`).

The arrangement is the one of the grading. Grade `V₀ ⊕ V₁` and `W₀ ⊕ W₁` by `Γ = 1 ⊕ -1` and
`Γ' = 1 ⊕ -1`. The total grading `Γ ⊗ Γ'` acts by `1` on `V₀ ⊗̂ W₀` and `V₁ ⊗̂ W₁` and by `-1` on
`V₁ ⊗̂ W₀` and `V₀ ⊗̂ W₁`, so the equivalence carries it to `1 ⊕ -1`
(`TensorProduct.evenOddIsometryCompletion_mapLCompletion_withLpProdMap_id_neg`). Its first summand
is the even part, the `+1`-eigenspace of `Γ ⊗ Γ'`
(`TensorProduct.mapLCompletion_withLpProdMap_id_neg_apply_eq_self_iff`), and its second summand
the odd part, the `-1`-eigenspace
(`TensorProduct.mapLCompletion_withLpProdMap_id_neg_apply_eq_neg_iff`). More generally, a tensor
product `(f₀ ⊕ f₁) ⊗ (g₀ ⊕ g₁)` of block diagonal operators becomes the block diagonal operator
`((f₀ ⊗ g₀) ⊕ (f₁ ⊗ g₁)) ⊕ ((f₁ ⊗ g₀) ⊕ (f₀ ⊗ g₁))`
(`TensorProduct.evenOddIsometryCompletion_mapLCompletion_withLpProdMap`).

Atiyah and Singer grade the product of two elliptic operators in this way: for
`V₀ = L²(E₀)`, `V₁ = L²(E₁)`, `W₀ = L²(F₀)` and `W₁ = L²(F₁)`, the even part
`(E₀ ⊠ F₀) ⊕ (E₁ ⊠ F₁)` and the odd part `(E₁ ⊠ F₀) ⊕ (E₀ ⊠ F₁)` are the source and target of the
product operator.

## Main declarations

* `TensorProduct.evenOddIsometryCompletion`: the splitting into the even and odd parts.
* `TensorProduct.evenOddIsometryCompletion_coe_tmul`: its values on pure tensors, and
  `TensorProduct.evenOddIsometryCompletion_symm_toLp_toLp_coe_tmul_zero` and its three siblings:
  the values of its inverse on pure tensors in each of the four summands.
* `TensorProduct.norm_sum_toLp_tmul_toLp_sq`: the norm of a sum of tensor products of pairs.
* `TensorProduct.evenOddIsometryCompletion_mapLCompletion_withLpProdMap`: tensor products of block
  diagonal operators become block diagonal.
* `TensorProduct.evenOddIsometryCompletion_mapLCompletion_withLpProdMap_id_neg`: the total grading
  becomes `1 ⊕ -1`, with the eigenspaces
  `TensorProduct.mapLCompletion_withLpProdMap_id_neg_apply_eq_self_iff` and
  `TensorProduct.mapLCompletion_withLpProdMap_id_neg_apply_eq_neg_iff`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530 (the graded product of two elliptic operators).
* R. V. Kadison, J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras*, Vol. I,
  Academic Press, 1983, §2.6 (tensor products of Hilbert spaces).
-/

public section

noncomputable section

open UniformSpace TensorProduct
open scoped InnerProductSpace

namespace TensorProduct

variable {𝕜 V₀ V₁ W₀ W₁ V₀' V₁' W₀' W₁' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀] [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁]
  [NormedAddCommGroup V₀'] [InnerProductSpace 𝕜 V₀'] [NormedAddCommGroup V₁']
  [InnerProductSpace 𝕜 V₁'] [NormedAddCommGroup W₀'] [InnerProductSpace 𝕜 W₀']
  [NormedAddCommGroup W₁'] [InnerProductSpace 𝕜 W₁']

variable (𝕜 V₀ V₁ W₀ W₁) in
/-- The algebraic splitting
`(V₀ ⊕ V₁) ⊗ (W₀ ⊕ W₁) ≃ ((V₀ ⊗ W₀) ⊕ (V₁ ⊗ W₁)) ⊕ ((V₁ ⊗ W₀) ⊕ (V₀ ⊗ W₁))`: distribute the tensor
product over both sums, then group the four summands into the even and odd parts. -/
private def evenOddLinearEquiv :
    WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁) ≃ₗ[𝕜]
      WithLp 2 (WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁)) ×
        WithLp 2 ((V₁ ⊗[𝕜] W₀) × (V₀ ⊗[𝕜] W₁))) :=
  (TensorProduct.congr (WithLp.linearEquiv 2 𝕜 (V₀ × V₁)) (WithLp.linearEquiv 2 𝕜 (W₀ × W₁))) ≪≫ₗ
    prodLeft 𝕜 𝕜 V₀ V₁ (W₀ × W₁) ≪≫ₗ
    (prodRight 𝕜 𝕜 V₀ W₀ W₁).prodCongr (prodRight 𝕜 𝕜 V₁ W₀ W₁) ≪≫ₗ
    { toFun := fun p ↦ ((p.1.1, p.2.2), (p.2.1, p.1.2))
      invFun := fun p ↦ ((p.1.1, p.2.2), (p.2.1, p.1.2))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } ≪≫ₗ
    ((WithLp.linearEquiv 2 𝕜 _).symm.prodCongr (WithLp.linearEquiv 2 𝕜 _).symm) ≪≫ₗ
    (WithLp.linearEquiv 2 𝕜 _).symm

private theorem evenOddLinearEquiv_tmul (x : WithLp 2 (V₀ × V₁)) (y : WithLp 2 (W₀ × W₁)) :
    evenOddLinearEquiv 𝕜 V₀ V₁ W₀ W₁ (x ⊗ₜ[𝕜] y) =
      WithLp.toLp 2 (WithLp.toLp 2 (x.fst ⊗ₜ[𝕜] y.fst, x.snd ⊗ₜ[𝕜] y.snd),
        WithLp.toLp 2 (x.snd ⊗ₜ[𝕜] y.fst, x.fst ⊗ₜ[𝕜] y.snd)) := by
  obtain ⟨⟨x₀, x₁⟩⟩ := x
  simp [evenOddLinearEquiv]

/-- The algebraic splitting preserves inner products: on pure tensors both sides expand to
`(⟪x₀, x₀'⟫ + ⟪x₁, x₁'⟫) (⟪y₀, y₀'⟫ + ⟪y₁, y₁'⟫)`. -/
private theorem inner_evenOddLinearEquiv (u v : WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)) :
    ⟪evenOddLinearEquiv 𝕜 V₀ V₁ W₀ W₁ u, evenOddLinearEquiv 𝕜 V₀ V₁ W₀ W₁ v⟫_𝕜 = ⟪u, v⟫_𝕜 := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ => rw [map_add, inner_add_left, inner_add_left, h₁, h₂]
  | tmul x y =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ => rw [map_add, inner_add_right, inner_add_right, h₁, h₂]
    | tmul x' y' =>
      simp only [evenOddLinearEquiv_tmul, WithLp.prod_inner_apply, inner_tmul, WithLp.ofLp_fst,
        WithLp.ofLp_snd]
      ring

private theorem norm_evenOddLinearEquiv (u : WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)) :
    ‖evenOddLinearEquiv 𝕜 V₀ V₁ W₀ W₁ u‖ = ‖u‖ :=
  ((evenOddLinearEquiv 𝕜 V₀ V₁ W₀ W₁).isometryOfInner inner_evenOddLinearEquiv).norm_map u

/-- **The norm of a sum of tensor products of pairs.** In `(V₀ ⊕ V₁) ⊗ (W₀ ⊕ W₁)`, the square of the
norm of `∑ₐ (x₀ₐ, x₁ₐ) ⊗ (y₀ₐ, y₁ₐ)` is the sum of the squares of the norms of its four components
`∑ₐ x₀ₐ ⊗ y₀ₐ`, `∑ₐ x₁ₐ ⊗ y₁ₐ`, `∑ₐ x₁ₐ ⊗ y₀ₐ` and `∑ₐ x₀ₐ ⊗ y₁ₐ`. -/
theorem norm_sum_toLp_tmul_toLp_sq {α : Type*} (s : Finset α) (x₀ : α → V₀) (x₁ : α → V₁)
    (y₀ : α → W₀) (y₁ : α → W₁) :
    ‖∑ a ∈ s, WithLp.toLp 2 (x₀ a, x₁ a) ⊗ₜ[𝕜] WithLp.toLp 2 (y₀ a, y₁ a)‖ ^ 2 =
      ‖∑ a ∈ s, x₀ a ⊗ₜ[𝕜] y₀ a‖ ^ 2 + ‖∑ a ∈ s, x₁ a ⊗ₜ[𝕜] y₁ a‖ ^ 2 +
        (‖∑ a ∈ s, x₁ a ⊗ₜ[𝕜] y₀ a‖ ^ 2 + ‖∑ a ∈ s, x₀ a ⊗ₜ[𝕜] y₁ a‖ ^ 2) := by
  rw [← norm_evenOddLinearEquiv, map_sum]
  simp only [evenOddLinearEquiv_tmul, WithLp.toLp_fst, WithLp.toLp_snd, ← WithLp.toLp_sum,
    WithLp.prod_norm_sq_eq_of_L2, Prod.fst_sum, Prod.snd_sum]

variable (𝕜 V₀ V₁ W₀ W₁) in
/-- The inclusion of the algebraic even and odd parts in the completed ones. -/
private def evenOddInclusion :
    WithLp 2 (WithLp 2 ((V₀ ⊗[𝕜] W₀) × (V₁ ⊗[𝕜] W₁)) ×
        WithLp 2 ((V₁ ⊗[𝕜] W₀) × (V₀ ⊗[𝕜] W₁))) →ₗᵢ[𝕜]
      WithLp 2 (WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁)) ×
        WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁))) :=
  LinearIsometry.withLpProdMap 2
    (LinearIsometry.withLpProdMap 2 Completion.toComplₗᵢ Completion.toComplₗᵢ)
    (LinearIsometry.withLpProdMap 2 Completion.toComplₗᵢ Completion.toComplₗᵢ)

private theorem denseRange_evenOddInclusion : DenseRange (evenOddInclusion 𝕜 V₀ V₁ W₀ W₁) := by
  have h := DenseRange.withLpMap_prodMap (p := 2)
    ((Completion.denseRange_coe (X := V₀ ⊗[𝕜] W₀)).withLpMap_prodMap (p := 2)
      (Completion.denseRange_coe (X := V₁ ⊗[𝕜] W₁)))
    ((Completion.denseRange_coe (X := V₁ ⊗[𝕜] W₀)).withLpMap_prodMap (p := 2)
      (Completion.denseRange_coe (X := V₀ ⊗[𝕜] W₁)))
  convert h using 1
  funext x
  simp [evenOddInclusion, LinearIsometry.withLpProdMap_apply, WithLp.map, Prod.ext_iff]

variable (𝕜 V₀ V₁ W₀ W₁) in
/-- The completed tensor product of the Hilbert sums `V₀ ⊕ V₁` and `W₀ ⊕ W₁` splits into its even
part `(V₀ ⊗̂ W₀) ⊕ (V₁ ⊗̂ W₁)` and its odd part `(V₁ ⊗̂ W₀) ⊕ (V₀ ⊗̂ W₁)` for the grading
`(1 ⊕ -1) ⊗ (1 ⊕ -1)`: the linear isometric equivalence sending `(x₀, x₁) ⊗ (y₀, y₁)` to
`((x₀ ⊗ y₀, x₁ ⊗ y₁), (x₁ ⊗ y₀, x₀ ⊗ y₁))`. -/
def evenOddIsometryCompletion :
    Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)) ≃ₗᵢ[𝕜]
      WithLp 2 (WithLp 2 (Completion (V₀ ⊗[𝕜] W₀) × Completion (V₁ ⊗[𝕜] W₁)) ×
        WithLp 2 (Completion (V₁ ⊗[𝕜] W₀) × Completion (V₀ ⊗[𝕜] W₁))) :=
  (evenOddLinearEquiv 𝕜 V₀ V₁ W₀ W₁).extendOfIsometry Completion.toComplₗᵢ.toLinearMap
    (evenOddInclusion 𝕜 V₀ V₁ W₀ W₁).toLinearMap Completion.denseRange_coe
    denseRange_evenOddInclusion fun u ↦ by
      rw [LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map, norm_evenOddLinearEquiv]
      exact (Completion.norm_coe u).symm

/-- The splitting sends `(x₀, x₁) ⊗ (y₀, y₁)` to `((x₀ ⊗ y₀, x₁ ⊗ y₁), (x₁ ⊗ y₀, x₀ ⊗ y₁))`. -/
@[simp]
theorem evenOddIsometryCompletion_coe_tmul (x : WithLp 2 (V₀ × V₁)) (y : WithLp 2 (W₀ × W₁)) :
    evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁
        (x ⊗ₜ[𝕜] y : WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)) =
      WithLp.toLp 2
        (WithLp.toLp 2 (((x.fst ⊗ₜ[𝕜] y.fst : V₀ ⊗[𝕜] W₀) : Completion (V₀ ⊗[𝕜] W₀)),
          ((x.snd ⊗ₜ[𝕜] y.snd : V₁ ⊗[𝕜] W₁) : Completion (V₁ ⊗[𝕜] W₁))),
        WithLp.toLp 2 (((x.snd ⊗ₜ[𝕜] y.fst : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)),
          ((x.fst ⊗ₜ[𝕜] y.snd : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁)))) :=
  calc _ = evenOddInclusion 𝕜 V₀ V₁ W₀ W₁ (evenOddLinearEquiv 𝕜 V₀ V₁ W₀ W₁ (x ⊗ₜ[𝕜] y)) :=
        LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ (x ⊗ₜ[𝕜] y)
    _ = _ := by
        rw [evenOddLinearEquiv_tmul]
        simp [evenOddInclusion]

/-- The inverse of the splitting sends `x ⊗ y` in `V₀ ⊗̂ W₀` to `(x, 0) ⊗ (y, 0)`. -/
@[simp]
theorem evenOddIsometryCompletion_symm_toLp_toLp_coe_tmul_zero_zero (x : V₀) (y : W₀) :
    (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).symm
        (WithLp.toLp 2 (WithLp.toLp 2
          (((x ⊗ₜ[𝕜] y : V₀ ⊗[𝕜] W₀) : Completion (V₀ ⊗[𝕜] W₀)), 0), 0)) =
      ((WithLp.toLp 2 (x, (0 : V₁)) ⊗ₜ[𝕜] WithLp.toLp 2 (y, (0 : W₁)) :
        WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)) :
          Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) := by
  rw [LinearIsometryEquiv.symm_apply_eq, evenOddIsometryCompletion_coe_tmul]
  simp [WithLp.ext_iff, Prod.ext_iff]

/-- The inverse of the splitting sends `x ⊗ y` in `V₁ ⊗̂ W₁` to `(0, x) ⊗ (0, y)`. -/
@[simp]
theorem evenOddIsometryCompletion_symm_toLp_toLp_zero_coe_tmul_zero (x : V₁) (y : W₁) :
    (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).symm
        (WithLp.toLp 2 (WithLp.toLp 2
          (0, ((x ⊗ₜ[𝕜] y : V₁ ⊗[𝕜] W₁) : Completion (V₁ ⊗[𝕜] W₁))), 0)) =
      ((WithLp.toLp 2 ((0 : V₀), x) ⊗ₜ[𝕜] WithLp.toLp 2 ((0 : W₀), y) :
        WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)) :
          Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) := by
  rw [LinearIsometryEquiv.symm_apply_eq, evenOddIsometryCompletion_coe_tmul]
  simp [WithLp.ext_iff, Prod.ext_iff]

/-- The inverse of the splitting sends `x ⊗ y` in `V₁ ⊗̂ W₀` to `(0, x) ⊗ (y, 0)`. -/
@[simp]
theorem evenOddIsometryCompletion_symm_toLp_zero_toLp_coe_tmul_zero (x : V₁) (y : W₀) :
    (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).symm
        (WithLp.toLp 2 (0, WithLp.toLp 2
          (((x ⊗ₜ[𝕜] y : V₁ ⊗[𝕜] W₀) : Completion (V₁ ⊗[𝕜] W₀)), 0))) =
      ((WithLp.toLp 2 ((0 : V₀), x) ⊗ₜ[𝕜] WithLp.toLp 2 (y, (0 : W₁)) :
        WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)) :
          Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) := by
  rw [LinearIsometryEquiv.symm_apply_eq, evenOddIsometryCompletion_coe_tmul]
  simp [WithLp.ext_iff, Prod.ext_iff]

/-- The inverse of the splitting sends `x ⊗ y` in `V₀ ⊗̂ W₁` to `(x, 0) ⊗ (0, y)`. -/
@[simp]
theorem evenOddIsometryCompletion_symm_toLp_zero_toLp_zero_coe_tmul (x : V₀) (y : W₁) :
    (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).symm
        (WithLp.toLp 2 (0, WithLp.toLp 2
          (0, ((x ⊗ₜ[𝕜] y : V₀ ⊗[𝕜] W₁) : Completion (V₀ ⊗[𝕜] W₁))))) =
      ((WithLp.toLp 2 (x, (0 : V₁)) ⊗ₜ[𝕜] WithLp.toLp 2 ((0 : W₀), y) :
        WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)) :
          Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) := by
  rw [LinearIsometryEquiv.symm_apply_eq, evenOddIsometryCompletion_coe_tmul]
  simp [WithLp.ext_iff, Prod.ext_iff]

/-- **Block diagonal operators.** The splitting carries the tensor product `(f₀ ⊕ f₁) ⊗ (g₀ ⊕ g₁)`
of two block diagonal operators to the block diagonal operator
`((f₀ ⊗ g₀) ⊕ (f₁ ⊗ g₁)) ⊕ ((f₁ ⊗ g₀) ⊕ (f₀ ⊗ g₁))`. -/
theorem evenOddIsometryCompletion_mapLCompletion_withLpProdMap (f₀ : V₀ →L[𝕜] V₀')
    (f₁ : V₁ →L[𝕜] V₁') (g₀ : W₀ →L[𝕜] W₀') (g₁ : W₁ →L[𝕜] W₁')
    (w : Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) :
    evenOddIsometryCompletion 𝕜 V₀' V₁' W₀' W₁'
        (mapLCompletion (f₀.withLpProdMap 2 f₁) (g₀.withLpProdMap 2 g₁) w) =
      ((mapLCompletion f₀ g₀).withLpProdMap 2 (mapLCompletion f₁ g₁)).withLpProdMap 2
        ((mapLCompletion f₁ g₀).withLpProdMap 2 (mapLCompletion f₀ g₁))
        (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁ w) := by
  have h := completion_ext
    (l := ((evenOddIsometryCompletion 𝕜 V₀' V₁' W₀' W₁').toContinuousLinearEquiv :
        _ →L[𝕜] _) ∘L mapLCompletion (f₀.withLpProdMap 2 f₁) (g₀.withLpProdMap 2 g₁))
    (l' := ((mapLCompletion f₀ g₀).withLpProdMap 2 (mapLCompletion f₁ g₁)).withLpProdMap 2
        ((mapLCompletion f₁ g₀).withLpProdMap 2 (mapLCompletion f₀ g₁)) ∘L
      ((evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).toContinuousLinearEquiv : _ →L[𝕜] _))
    fun x y ↦ by
      simp [ContinuousLinearMap.withLpProdMap_apply]
  exact congr($h w)

/-- **The grading.** The splitting carries the total grading `Γ ⊗ Γ'`, for `Γ = 1 ⊕ -1` on
`V₀ ⊕ V₁` and `Γ' = 1 ⊕ -1` on `W₀ ⊕ W₁`, to `1 ⊕ -1`: it fixes the even part and negates the odd
part. -/
theorem evenOddIsometryCompletion_mapLCompletion_withLpProdMap_id_neg
    (w : Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))) :
    evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁
        (mapLCompletion
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
          ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) w) =
      WithLp.toLp 2 ((evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁ w).fst,
        -(evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁ w).snd) := by
  rw [evenOddIsometryCompletion_mapLCompletion_withLpProdMap]
  simp only [mapLCompletion_neg_left, mapLCompletion_neg_right, neg_neg, mapLCompletion_id,
    ContinuousLinearMap.withLpProdMap_apply, FunLike.coe_neg, Pi.neg_apply,
    ContinuousLinearMap.id_apply]
  simp [WithLp.ext_iff, Prod.ext_iff]

/-- **The even part.** A vector of `(V₀ ⊕ V₁) ⊗̂ (W₀ ⊕ W₁)` is fixed by the total grading
`(1 ⊕ -1) ⊗ (1 ⊕ -1)` exactly when its components in `V₁ ⊗̂ W₀` and `V₀ ⊗̂ W₁` vanish. -/
theorem mapLCompletion_withLpProdMap_id_neg_apply_eq_self_iff
    {w : Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))} :
    mapLCompletion ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
        ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) w = w ↔
      (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁ w).snd = 0 := by
  rw [← (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).injective.eq_iff,
    evenOddIsometryCompletion_mapLCompletion_withLpProdMap_id_neg, WithLp.ext_iff]
  simp only [Prod.ext_iff, WithLp.ofLp_fst, WithLp.ofLp_snd, true_and]
  rw [neg_eq_iff_add_eq_zero, ← two_smul 𝕜, smul_eq_zero]
  simp

/-- **The odd part.** A vector of `(V₀ ⊕ V₁) ⊗̂ (W₀ ⊕ W₁)` is negated by the total grading
`(1 ⊕ -1) ⊗ (1 ⊕ -1)` exactly when its components in `V₀ ⊗̂ W₀` and `V₁ ⊗̂ W₁` vanish. -/
theorem mapLCompletion_withLpProdMap_id_neg_apply_eq_neg_iff
    {w : Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))} :
    mapLCompletion ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
        ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) w = -w ↔
      (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁ w).fst = 0 := by
  rw [← (evenOddIsometryCompletion 𝕜 V₀ V₁ W₀ W₁).injective.eq_iff,
    evenOddIsometryCompletion_mapLCompletion_withLpProdMap_id_neg, map_neg,
    WithLp.ext_iff]
  simp only [Prod.ext_iff, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.ofLp_neg,
    Prod.fst_neg, Prod.snd_neg, and_true]
  rw [eq_neg_iff_add_eq_zero, ← two_smul 𝕜, smul_eq_zero]
  simp

end TensorProduct
