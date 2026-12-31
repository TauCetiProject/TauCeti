/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups
import Mathlib.Tactic.Group

/-!
# Identifying algebraic closures compatibly with the Galois embedding

An embedding σ of L into a separable closure of K gives a chosen
identification of separable closures. Its extension to algebraic closures is
`algebraicClosureRingEquiv`.

For finite extensions L/K, this identification intertwines the two Galois actions.
Pure inseparability lets us check this on the separable closure even in positive
characteristic.

For K = ℚₚ and L a completion of a number field, this permits the same
choice of label in the diagram of embeddings and the action on periods.

In a tower K ⊆ L ⊆ M, the composite of the embeddings of absolute Galois groups for L/K and M/L is
the embedding for M/K up to a conjugation.
-/

public section

noncomputable section

namespace TauCeti

open Field.absoluteGaloisGroup

variable (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K)

/-- The Galois embedding acts through the same identification on the full algebraic closure. -/
theorem absoluteGaloisGroupExtend_apply_algebraicClosureRingEquiv [FiniteDimensional K L]
    (τ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure L) :
    toAlgEquiv (absoluteGaloisGroupExtend K L σ τ) (algebraicClosureRingEquiv K L σ x) =
      algebraicClosureRingEquiv K L σ (toAlgEquiv τ x) := by
  let e := (algebraicClosureRingEquiv K L σ).toRingHom
  let f := (toAlgEquiv (absoluteGaloisGroupExtend K L σ τ)).toRingEquiv.toRingHom
  let g := (toAlgEquiv τ).toRingEquiv.toRingHom
  -- Agreement on the separable closure suffices by pure inseparability.
  suffices f.comp e = e.comp g from DFunLike.congr_fun this x
  refine IsPurelyInseparable.injective_comp_algebraMap (SeparableClosure L)
    (AlgebraicClosure L) (AlgebraicClosure K) (RingHom.ext fun y ↦ ?_)
  simp only [e, f, g, RingHom.comp_apply, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
    IntermediateField.algebraMap_apply]
  rw [algebraicClosureRingEquiv_coe,
    ← coe_absoluteGaloisGroupRestrictEquiv_apply L (toAlgEquiv τ) y, algebraicClosureRingEquiv_coe]
  -- The transport formula views both Galois automorphisms as algebra automorphisms directly.
  exact absoluteGaloisGroupExtend_apply_coe_separableClosureRingEquiv K L σ τ y

/-- Compatibility of the inverse identification with the Galois embedding. -/
theorem algebraicClosureRingEquiv_symm_absoluteGaloisGroupExtend_apply [FiniteDimensional K L]
    (τ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    (algebraicClosureRingEquiv K L σ).symm
        (toAlgEquiv (absoluteGaloisGroupExtend K L σ τ) x) =
      toAlgEquiv τ ((algebraicClosureRingEquiv K L σ).symm x) := by
  apply (algebraicClosureRingEquiv K L σ).injective
  rw [RingEquiv.apply_symm_apply,
    ← absoluteGaloisGroupExtend_apply_algebraicClosureRingEquiv, RingEquiv.apply_symm_apply]

/-- **Transitivity of the Galois embeddings, up to conjugation.** In a tower `K ⊆ L ⊆ M` of finite
extensions, let `σ : L → Kˢ` and `j : M → Lˢ` be embeddings, and let `ρ : M → Kˢ` be the composite
of `j` with the identification `Lˢ ≃ Kˢ` that extends `σ`. Then the composite `G_M → G_L → G_K` of
the embeddings of `σ` and `j` is the embedding of `ρ` followed by the conjugation by an element of
the image of `G_M`. -/
theorem exists_absoluteGaloisGroupExtend_absoluteGaloisGroupExtend_eq_conj [FiniteDimensional K L]
    (M : Type*) [Field M] [Algebra K M] [Algebra L M] [FiniteDimensional K M]
    [FiniteDimensional L M] (j : M →ₐ[L] SeparableClosure L) (ρ : M →ₐ[K] SeparableClosure K)
    (hρ : ∀ x, separableClosureRingEquiv K L σ (j x) = ρ x) :
    ∃ γ ∈ (absoluteGaloisGroupExtend K M ρ).range, ∀ τ : Field.absoluteGaloisGroup M,
      absoluteGaloisGroupExtend K L σ (absoluteGaloisGroupExtend L M j τ) =
        γ * absoluteGaloisGroupExtend K M ρ τ * γ⁻¹ := by
  obtain ⟨γ, hγ, h⟩ := exists_absoluteGaloisGroupExtend_eq_conj K M ρ
    ((algebraicClosureRingEquiv L M j).trans (algebraicClosureRingEquiv K L σ)) fun x ↦ by
      rw [RingEquiv.trans_apply, algebraicClosureRingEquiv_algebraMap,
        algebraicClosureRingEquiv_coe, hρ]
  refine ⟨γ⁻¹, inv_mem hγ, fun τ ↦ ?_⟩
  have hτ := h τ (absoluteGaloisGroupExtend K L σ (absoluteGaloisGroupExtend L M j τ)) fun y ↦ by
    rw [toRingEquiv_apply, toRingEquiv_apply, RingEquiv.trans_apply, RingEquiv.trans_apply,
      absoluteGaloisGroupExtend_apply_algebraicClosureRingEquiv,
      absoluteGaloisGroupExtend_apply_algebraicClosureRingEquiv]
  rw [hτ]
  group

end TauCeti
