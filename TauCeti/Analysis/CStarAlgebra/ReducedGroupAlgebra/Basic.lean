/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
public import TauCeti.Analysis.InnerProductSpace.Operator.VectorFunctional
public import TauCeti.Analysis.Normed.Lp.LeftTranslation

/-!
# The left-regular unitaries of a discrete group

For a group `Γ`, left translation `(λ_g ξ)(h) = ξ(g⁻¹ h)` is a unitary operator on `ℓ²(Γ, 𝕜)`, and
`g ↦ λ_g` is a group homomorphism into the unitary group. The reduced group C⋆-algebra of `Γ` is
the C⋆-algebra these unitaries generate, and its canonical trace is the vector state
`τ(x) = ⟪δ_1, x δ_1⟫` of the point mass `δ_1` at the identity.

This file records how the left-regular unitaries interact with the canonical trace and with the
coordinate projections `P_S = (default : HilbertBasis Γ 𝕜 ℓ²(Γ, 𝕜)).projection S` onto the
sequences supported in a set `S ⊆ Γ`: `τ(λ_g)` is `1` for `g = 1` and `0` otherwise, so every
finite combination `y` of the `λ_g` differs from `τ(y) 1` by a combination of the `λ_f` with
`f ≠ 1`; and conjugating `P_S` by `λ_g` gives the projection onto the translate `g S`, so
`P_T λ_g P_S = 0` whenever `g S` and `T` are disjoint. These are the identities behind Powers's
averaging argument for the reduced C⋆-algebras of free groups.

## Main definitions

* `lp.leftRegular 𝕜 Γ`: the left-regular unitary representation of `Γ` on `ℓ²(Γ, 𝕜)`.
* `lp.canonicalTrace 𝕜 Γ`: the continuous linear functional `τ(x) = ⟪δ_1, x δ_1⟫` on the bounded
  operators of `ℓ²(Γ, 𝕜)`.

## Main statements

* `lp.leftRegular_apply_apply`, `lp.leftRegular_single`: `(λ_g ξ)(h) = ξ(g⁻¹ h)` and
  `λ_g δ_h = δ_{g h}`.
* `lp.canonicalTrace_leftRegular`: `τ(λ_g)` is `1` for `g = 1` and `0` otherwise.
* `lp.norm_canonicalTrace_apply_le`: `‖τ(x)‖ ≤ ‖x‖`.
* `lp.exists_sub_canonicalTrace_smul_one_mem_span`: for `y` in the span of the `λ_g`, the
  operator `y - τ(y) 1` is a combination of `λ_f` with `f` in a finite set of nontrivial elements.
* `lp.leftRegular_mul_projection`: `λ_g P_S = P_{g S} λ_g`.
* `lp.projection_mul_leftRegular_mul_projection_eq_zero_of_disjoint`: `P_T λ_g P_S = 0` when `g S`
  and `T` are disjoint.

## References

* P. de la Harpe, *On simplicity of reduced C*-algebras of groups*, Bull. Lond. Math. Soc. 39
  (2007), 1–26, §2 and the proof of Theorem 14.
-/
public section

noncomputable section

open scoped lp ENNReal InnerProductSpace

namespace lp

variable (𝕜 Γ : Type*) [RCLike 𝕜] [Group Γ]

/-- The **left-regular unitary representation** of a group `Γ` on `ℓ²(Γ, 𝕜)`: the element `g` acts
by the unitary `(λ_g ξ)(h) = ξ(g⁻¹ h)`. It is left translation `lp.leftTranslation`, read as a
unitary element of the C⋆-algebra of bounded operators. -/
def leftRegular : Γ →* unitary (ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜)) :=
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp (leftTranslation 2 𝕜)

variable {𝕜 Γ}

/-- The left-regular unitary `λ_g` is left translation by `g`. -/
theorem coe_leftRegular (g : Γ) :
    (leftRegular 𝕜 Γ g : ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜)) =
      ((leftTranslation 2 𝕜 g : ℓ²(Γ, 𝕜) ≃ₗᵢ[𝕜] ℓ²(Γ, 𝕜)) : ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜)) :=
  (rfl)

/-- The coordinates of `λ_g ξ` are `(λ_g ξ)(h) = ξ(g⁻¹ h)`. -/
@[simp]
theorem leftRegular_apply_apply (g : Γ) (ξ : ℓ²(Γ, 𝕜)) (h : Γ) :
    (leftRegular 𝕜 Γ g : ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜)) ξ h = ξ (g⁻¹ * h) := by
  rw [coe_leftRegular]
  simp [leftTranslation_apply]

/-- The left-regular unitary `λ_g` sends the point mass at `h` to the point mass at `g h`. -/
@[simp]
theorem leftRegular_single [DecidableEq Γ] (g h : Γ) (c : 𝕜) :
    (leftRegular 𝕜 Γ g : ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜)) (lp.single 2 h c) = lp.single 2 (g * h) c := by
  rw [coe_leftRegular]
  simp [leftTranslation_single]

/-- The inverse of the left-regular unitary `λ_g` acts by `(λ_g⁻¹ ξ)(h) = ξ(g h)`. -/
@[simp]
theorem inv_leftRegular_apply_apply (g : Γ) (ξ : ℓ²(Γ, 𝕜)) (h : Γ) :
    (((leftRegular 𝕜 Γ g)⁻¹ : unitary (ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜))) : ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜)) ξ h =
      ξ (g * h) := by
  rw [← map_inv, leftRegular_apply_apply, inv_inv]

/-- The inverse of the left-regular unitary `λ_g` sends the point mass at `h` to the point mass at
`g⁻¹ h`. -/
@[simp]
theorem inv_leftRegular_single [DecidableEq Γ] (g h : Γ) (c : 𝕜) :
    (((leftRegular 𝕜 Γ g)⁻¹ : unitary (ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜))) : ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜))
      (lp.single 2 h c) = lp.single 2 (g⁻¹ * h) c := by
  rw [← map_inv, leftRegular_single]

/-- The adjoint of the left-regular unitary `λ_g` is its inverse `λ_g⁻¹ = λ_{g⁻¹}`. -/
@[simp]
theorem star_leftRegular (g : Γ) :
    star (leftRegular 𝕜 Γ g : ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜)) =
      (((leftRegular 𝕜 Γ g)⁻¹ : unitary (ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜))) :
        ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜)) := by
  rw [← Unitary.coe_star, Unitary.star_eq_inv]

section CanonicalTrace

variable (𝕜 Γ) [DecidableEq Γ]

/-- The **canonical trace** `τ(x) = ⟪δ_1, x δ_1⟫` on the bounded operators of `ℓ²(Γ, 𝕜)`: the vector
functional `TauCeti.vectorFunctional` of the point mass `δ_1` at the identity. On the reduced group
C⋆-algebra it is the canonical tracial state. -/
def canonicalTrace : (ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜)) →L[𝕜] 𝕜 :=
  TauCeti.vectorFunctional (lp.single 2 (1 : Γ) (1 : 𝕜)) (lp.single 2 (1 : Γ) (1 : 𝕜))

variable {𝕜 Γ}

/-- The canonical trace is the vector functional `τ(x) = ⟪δ_1, x δ_1⟫`. -/
theorem canonicalTrace_apply (x : ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜)) :
    canonicalTrace 𝕜 Γ x = ⟪lp.single 2 (1 : Γ) (1 : 𝕜), x (lp.single 2 (1 : Γ) (1 : 𝕜))⟫_𝕜 := by
  rw [canonicalTrace, TauCeti.vectorFunctional_apply]

/-- The canonical trace of the left-regular unitary `λ_g` is `1` for `g = 1` and `0` otherwise. -/
@[simp]
theorem canonicalTrace_leftRegular (g : Γ) :
    canonicalTrace 𝕜 Γ (leftRegular 𝕜 Γ g : ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜)) = if g = 1 then 1 else 0 := by
  rw [canonicalTrace_apply, leftRegular_single, mul_one, lp.inner_single_left]
  simp [lp.single_apply, Pi.single_apply, eq_comm]

/-- The canonical trace takes the value `1` at the unit. -/
@[simp]
theorem canonicalTrace_one : canonicalTrace 𝕜 Γ 1 = 1 := by
  simpa using canonicalTrace_leftRegular (𝕜 := 𝕜) (1 : Γ)

/-- The canonical trace is bounded by the operator norm. -/
theorem norm_canonicalTrace_apply_le (x : ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜)) :
    ‖canonicalTrace 𝕜 Γ x‖ ≤ ‖x‖ := by
  set δ : ℓ²(Γ, 𝕜) := lp.single 2 1 1
  have hδ : ‖δ‖ = 1 := by rw [lp.norm_single (by norm_num), norm_one]
  calc ‖canonicalTrace 𝕜 Γ x‖ = ‖⟪δ, x δ⟫_𝕜‖ := by rw [canonicalTrace_apply]
    _ ≤ ‖δ‖ * ‖x δ‖ := norm_inner_le_norm _ _
    _ ≤ ‖δ‖ * (‖x‖ * ‖δ‖) := mul_le_mul_of_nonneg_left (x.le_opNorm _) (norm_nonneg _)
    _ = ‖x‖ := by rw [hδ, one_mul, mul_one]

/-- **Centering a finite combination of left-regular unitaries.** Every element `y` of the linear
span of the `λ_g` differs from `τ(y) 1` by a combination of the `λ_f` with `f` in a finite set of
nontrivial elements. -/
theorem exists_sub_canonicalTrace_smul_one_mem_span {y : ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜)}
    (hy : y ∈ Submodule.span 𝕜
      (Set.range fun g ↦ (leftRegular 𝕜 Γ g : ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜)))) :
    ∃ F : Finset Γ, (∀ f ∈ F, f ≠ 1) ∧
      y - canonicalTrace 𝕜 Γ y • 1 ∈
        Submodule.span 𝕜
          ((fun g ↦ (leftRegular 𝕜 Γ g : ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜))) '' (F : Set Γ)) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  set L := fun g ↦ (leftRegular 𝕜 Γ g : ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜))
  refine ⟨c.support.erase 1, fun f hf ↦ Finset.ne_of_mem_erase hf, ?_⟩
  -- The finite sum splits as `c 1 • 1` plus the terms over the nontrivial support.
  have hsplit : (c.sum fun g a ↦ a • L g) = c 1 • 1 + ∑ g ∈ c.support.erase 1, c g • L g := by
    by_cases h1 : 1 ∈ c.support
    · rw [Finsupp.sum, ← Finset.add_sum_erase _ _ h1]
      simp only [L, map_one, OneMemClass.coe_one]
    · rw [Finsupp.notMem_support_iff.1 h1, Finset.erase_eq_of_notMem h1, Finsupp.sum,
        zero_smul 𝕜 (1 : ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜)), zero_add]
  have htrace : canonicalTrace 𝕜 Γ (∑ g ∈ c.support.erase 1, c g • L g) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    simp only [map_smul, L, canonicalTrace_leftRegular, Finset.ne_of_mem_erase hg, ite_false,
      smul_zero]
  rw [hsplit, map_add, htrace, add_zero, map_smul, canonicalTrace_one, smul_eq_mul, mul_one,
    add_sub_cancel_left]
  exact Submodule.sum_mem _ fun g hg ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, Finset.mem_coe.2 hg, rfl⟩)

end CanonicalTrace

/-- Conjugation by the left-regular unitary `λ_g` carries the coordinate projection onto `S` to the
coordinate projection onto the translate `g S`: `λ_g P_S = P_{g S} λ_g`. -/
theorem leftRegular_mul_projection (g : Γ) (S : Set Γ) :
    (leftRegular 𝕜 Γ g : ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜)) *
        (default : HilbertBasis Γ 𝕜 ℓ²(Γ, 𝕜)).projection S =
      (default : HilbertBasis Γ 𝕜 ℓ²(Γ, 𝕜)).projection ((g * ·) '' S) *
        (leftRegular 𝕜 Γ g : ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜)) := by
  ext ξ h
  simp only [mul_apply_eq_comp, leftRegular_apply_apply, HilbertBasis.default_projection_apply,
    Set.image_mul_left]
  by_cases hh : g⁻¹ * h ∈ S
  · rw [Set.indicator_of_mem hh, Set.indicator_of_mem (Set.mem_preimage.2 hh),
      leftRegular_apply_apply]
  · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem (fun h' ↦ hh (Set.mem_preimage.1 h'))]

/-- The compression `P_T λ_g P_S` vanishes when the translate `g S` is disjoint from `T`: the
operator `λ_g` maps the sequences supported in `S` to sequences supported in `g S`. -/
theorem projection_mul_leftRegular_mul_projection_eq_zero_of_disjoint {g : Γ} {S T : Set Γ}
    (h : Disjoint ((g * ·) '' S) T) :
    (default : HilbertBasis Γ 𝕜 ℓ²(Γ, 𝕜)).projection T *
        (leftRegular 𝕜 Γ g : ℓ²(Γ, 𝕜) →L[𝕜] ℓ²(Γ, 𝕜)) *
        (default : HilbertBasis Γ 𝕜 ℓ²(Γ, 𝕜)).projection S = 0 := by
  rw [mul_assoc, leftRegular_mul_projection, ← mul_assoc, HilbertBasis.projection_mul_projection,
    Set.inter_comm, h.inter_eq, HilbertBasis.projection_empty, zero_mul]

end lp
