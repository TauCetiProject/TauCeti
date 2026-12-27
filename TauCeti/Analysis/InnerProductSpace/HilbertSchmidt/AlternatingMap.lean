/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.VectorValued
import TauCeti.Order.Hom.PowersetCard

/-!
# The inner product of continuous forms with values in an inner product space

Let `E` be a finite-dimensional real inner product space and `G` a real inner product space. The
continuous alternating maps `E [⋀^Fin k]→L[ℝ] G`, the `G`-valued `k`-forms on `E`, carry the
bilinear form

`⟨φ, ψ⟩ = ∑_{i₁ < ⋯ < iₖ} ⟪φ (e_{i₁}, …, e_{iₖ}), ψ (e_{i₁}, …, e_{iₖ})⟫`,

for any orthonormal basis `(eᵢ)` of `E` (`TauCeti.valuedFormInner`). It is the pairing
`LinearMap.BilinForm.vectorFormInner` of `G`-valued forms, there read as linear maps on `⋀ᵏ E`, for
the inner product of `G`. This file records it on continuous alternating maps, where the fibres of
bundles of forms live, with its symmetry and definiteness, and computes it on two-forms as half the
sum over all ordered pairs of basis vectors (`TauCeti.two_mul_valuedFormInner_two_eq_sum`). The
topology of `E [⋀^Fin k]→L[ℝ] G` comes from the operator norm, so this is a bilinear form and not an
inner product space structure.

## Main definitions

* `TauCeti.valuedFormInner`: the inner product of `G`-valued `k`-forms, as a bilinear form.

## Main results

* `TauCeti.valuedFormInner_comm`, `TauCeti.valuedFormInner_self_nonneg`,
  `TauCeti.valuedFormInner_self_eq_zero_iff`: it is symmetric and positive definite.
* `TauCeti.two_mul_valuedFormInner_two_eq_sum`: `2 ⟨φ, ψ⟩ = ∑ᵢ ∑ⱼ ⟪φ (eᵢ, eⱼ), ψ (eᵢ, eⱼ)⟫` for
  two-forms.
-/

public section

noncomputable section

open Module exteriorPower Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] {k : ℕ}

variable (E G k) in
/-- The inner product `⟨φ, ψ⟩ = ∑_{i₁ < ⋯ < iₖ} ⟪φ (e_{i₁}, …, e_{iₖ}), ψ (e_{i₁}, …, e_{iₖ})⟫` of
continuous `G`-valued `k`-forms on `E`, for any orthonormal basis `(eᵢ)` of `E`, as a bilinear form:
the pairing `LinearMap.BilinForm.vectorFormInner` for the inner product of `G`. -/
def valuedFormInner : LinearMap.BilinForm ℝ (E [⋀^Fin k]→L[ℝ] G) :=
  (LinearMap.BilinForm.vectorFormInner (innerₗ G) k).compl₁₂
    (continuousAlternatingMapLinearEquiv ℝ E k G).toLinearMap
    (continuousAlternatingMapLinearEquiv ℝ E k G).toLinearMap

/-- `TauCeti.valuedFormInner` is the pairing `LinearMap.BilinForm.vectorFormInner` of the linear
maps on `⋀ᵏ E` corresponding to the two forms. -/
theorem valuedFormInner_apply (φ ψ : E [⋀^Fin k]→L[ℝ] G) :
    valuedFormInner E G k φ ψ = LinearMap.BilinForm.vectorFormInner (innerₗ G) k
      (continuousAlternatingMapLinearEquiv ℝ E k G φ)
      (continuousAlternatingMapLinearEquiv ℝ E k G ψ) :=
  (rfl)

/-- The inner product of `G`-valued forms is symmetric. -/
theorem valuedFormInner_comm (φ ψ : E [⋀^Fin k]→L[ℝ] G) :
    valuedFormInner E G k φ ψ = valuedFormInner E G k ψ φ :=
  (LinearMap.BilinForm.isSymm_vectorFormInner
    ⟨fun x y ↦ by simp [real_inner_comm x y]⟩).eq _ _

/-- The inner product of `G`-valued forms is nonnegative on the diagonal. -/
theorem valuedFormInner_self_nonneg (φ : E [⋀^Fin k]→L[ℝ] G) : 0 ≤ valuedFormInner E G k φ φ :=
  (LinearMap.BilinForm.isNonneg_vectorFormInner ⟨fun x ↦ by simp⟩).nonneg _

/-- The inner product of `G`-valued forms is definite. -/
@[simp]
theorem valuedFormInner_self_eq_zero_iff {φ : E [⋀^Fin k]→L[ℝ] G} :
    valuedFormInner E G k φ φ = 0 ↔ φ = 0 := by
  rw [valuedFormInner_apply, LinearMap.BilinForm.vectorFormInner_self_eq_zero,
    EmbeddingLike.map_eq_zero_iff]
  exact fun x hx ↦ by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, innerₗ_apply_apply]
    exact real_inner_self_pos.2 hx

/-- **The inner product of two-forms** is half the sum over all ordered pairs of vectors of an
orthonormal basis: `2 ⟨φ, ψ⟩ = ∑ᵢ ∑ⱼ ⟪φ (eᵢ, eⱼ), ψ (eᵢ, eⱼ)⟫`. -/
theorem two_mul_valuedFormInner_two_eq_sum {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ E) (φ ψ : E [⋀^Fin 2]→L[ℝ] G) :
    2 * valuedFormInner E G 2 φ ψ = ∑ i, ∑ j, ⟪φ ![b i, b j], ψ ![b i, b j]⟫ := by
  have hswap (χ : E [⋀^Fin 2]→L[ℝ] G) (u v : E) : χ ![u, v] = -χ ![v, u] := by
    simpa using χ.toAlternatingMap.map_swap ![v, u] (i := 0) (j := 1) (by decide)
  have hdiag (χ : E [⋀^Fin 2]→L[ℝ] G) (u : E) : χ ![u, u] = 0 :=
    χ.map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)
  have hsum := powersetCard.sum_sum_eq_two_nsmul_sum_of_symm_of_diag_eq_zero
    (fun i j ↦ ⟪φ ![b i, b j], ψ ![b i, b j]⟫)
    (fun i j ↦ by rw [hswap φ, hswap ψ, inner_neg_neg]) (fun i ↦ by simp [hdiag])
  rw [hsum, valuedFormInner_apply, LinearMap.BilinForm.vectorFormInner_eq_sum_powersetCard b,
    nsmul_eq_mul, Nat.cast_ofNat]
  refine congrArg _ (Finset.sum_congr rfl fun s _ ↦ ?_)
  have hb (e : Fin 2 → ι) : b ∘ e = ![b (e 0), b (e 1)] := (FinVec.etaExpand_eq _).symm
  simp [hb]

end TauCeti
