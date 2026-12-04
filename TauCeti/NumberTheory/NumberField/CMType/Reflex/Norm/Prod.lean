/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.SMul.ProdRing
public import TauCeti.NumberTheory.NumberField.CMType.Prod
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Basic
public import TauCeti.RingTheory.Etale.Field
public import TauCeti.RingTheory.Etale.Idempotent

/-!
# The reflex norm of a product of CM types

Let `Φ₁` and `Φ₂` be CM types on number fields `E₁` and `E₂`, and `k ⊆ ℂ` a subfield of finite
degree containing both reflex fields, so that it contains the reflex field `E₁* ⊔ E₂*` of the
product type `Φ = Φ₁ × Φ₂` on the CM algebra `E₁ × E₂` (`TauCeti.CMType.reflexField_prod`). The
reflex norm of `Φ` is the pair of the reflex norms of its components
(`TauCeti.CMType.reflexNorm_prod`):

`N_{k,Φ}(a) = (N_{k,Φ₁}(a), N_{k,Φ₂}(a))`, for `a ∈ k`,

as Milne states for `E = ∏ E_j` (*Complex Multiplication*, p.16).

If `V_j` is the representation of `E_j` over `k` with the type trace of `Φ_j`, then `V₁ × V₂`, with
`E₁ × E₂` acting componentwise, has the type trace of `Φ`. Both `V_j` have dimension `[k : ℚ] / 2`
over `E_j`: `V_j` has dimension `|Φ_j|` over `k` and `2 |Φ_j| = [E_j : ℚ]`
(`TauCeti.CMType.finrank_mul_two_eq_finrank`). So `V₁ × V₂` is free over `E₁ × E₂` and its
determinant is computed componentwise (`TauCeti.smulDet_prodModule`).

## Main results

* `TauCeti.CMType.reflexNorm_prod`: the reflex norm of a product type is the pair of the reflex
  norms of its components.

## References

* J. S. Milne, *Complex Multiplication*, §1, p.16.
-/

public section

namespace TauCeti.CMType

-- Number fields are étale over `ℚ`, hence so is `E₁ × E₂` (`TauCeti.Algebra.Etale.prod`), and the
-- reflex norms below are defined.
attribute [local instance] Algebra.Etale.of_isSeparable Algebra.FormallyUnramified.of_isSeparable

/-- **The reflex norm of a product of CM types** is the pair of the reflex norms of the
components: for CM types `Φ₁`, `Φ₂` on number fields and a subfield `k ⊆ ℂ` of finite degree
containing the reflex field of `Φ₁ × Φ₂`, `N_{k,Φ₁×Φ₂}(a) = (N_{k,Φ₁}(a), N_{k,Φ₂}(a))`. -/
theorem reflexNorm_prod {E₁ E₂ : Type*} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    (Φ₁ : CMType E₁) (Φ₂ : CMType E₂) {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    (hk : (prod Φ₁ Φ₂).reflexField ≤ k) (a : k) :
    (prod Φ₁ Φ₂).reflexNorm hk a =
      (Φ₁.reflexNorm (le_sup_left.trans ((reflexField_prod Φ₁ Φ₂).symm.trans_le hk)) a,
        Φ₂.reflexNorm (le_sup_right.trans ((reflexField_prod Φ₁ Φ₂).symm.trans_le hk)) a) := by
  have h₁ : Φ₁.reflexField ≤ k := le_sup_left.trans ((reflexField_prod Φ₁ Φ₂).symm.trans_le hk)
  have h₂ : Φ₂.reflexField ≤ k := le_sup_right.trans ((reflexField_prod Φ₁ Φ₂).symm.trans_le hk)
  -- Representations `V₁`, `V₂` of `E₁`, `E₂` over `k` with the type traces of `Φ₁`, `Φ₂`, on which
  -- the reflex norms are the determinants.
  obtain ⟨V₁, _, _, _, _, _, _, _, hV₁, hfin₁, hN₁⟩ := Φ₁.exists_reflexNorm_eq_smulDet h₁
  obtain ⟨V₂, _, _, _, _, _, _, _, hV₂, hfin₂, hN₂⟩ := Φ₂.exists_reflexNorm_eq_smulDet h₂
  have := hfin₁.2 ‹_›
  have := hfin₂.2 ‹_›
  -- `V₁ × V₂`, with `E₁ × E₂` acting componentwise, has the type trace of `Φ₁ × Φ₂`.
  let := prodModule E₁ E₂ V₁ V₂
  have := smulCommClass_prodModule (E₁ := E₁) (E₂ := E₂) (V₁ := V₁) (V₂ := V₂) (k := k)
  have hV (c : E₁ × E₂) : (LinearMap.trace k (V₁ × V₂)
      (DistribSMul.toLinearMap k (V₁ × V₂) c) : ℂ) = (prod Φ₁ Φ₂).typeTrace c := by
    obtain ⟨c₁, c₂⟩ := c
    have h : DistribSMul.toLinearMap k (V₁ × V₂) (c₁, c₂) =
        (DistribSMul.toLinearMap k V₁ c₁).prodMap (DistribSMul.toLinearMap k V₂ c₂) :=
      LinearMap.ext fun v ↦ prodModule_smul (c₁, c₂) v
    simp [h, LinearMap.trace_prodMap', typeTrace_prod, hV₁, hV₂]
  have hrank : Module.finrank E₁ V₁ = Module.finrank E₂ V₂ := by
    have := Φ₁.finrank_mul_two_eq_finrank hV₁
    have := Φ₂.finrank_mul_two_eq_finrank hV₂
    omega
  rw [reflexNorm_eq_smulDet _ hk (V₁ × V₂) hV, smulDet_prodModule hrank, hN₁, hN₂]

end TauCeti.CMType
