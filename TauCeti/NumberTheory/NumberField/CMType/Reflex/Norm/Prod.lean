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
import TauCeti.Algebra.Algebra.Tower

/-!
# The reflex norm of a product of CM types

Let `Φ₁` and `Φ₂` be CM types on number fields `E₁` and `E₂`, and `k ⊆ ℂ` a subfield of finite
degree containing both reflex fields, so that it contains the reflex field `E₁* ⊔ E₂*` of the
product type `Φ = Φ₁ × Φ₂` on the CM algebra `E₁ × E₂` (`TauCeti.CMType.reflexField_prod`). The
reflex norm of `Φ` is the pair of the reflex norms of its components
(`TauCeti.CMType.reflexNorm_prod`):

`N_{k,Φ}(a) = (N_{k,Φ₁}(a), N_{k,Φ₂}(a))`, for `a ∈ k`,

as Milne states for `E = ∏ E_j` (*Complex Multiplication*, p.16; ShimuraVarieties roadmap §5.1:
"the resulting tuple is `N_{k,Φ}`").

If `V_j` is the representation of `E_j` over `k` with the type trace of `Φ_j`, then `V₁ × V₂`, with
`E₁ × E₂` acting componentwise, has the type trace of `Φ`. Both `V_j` have dimension `[k : ℚ] / 2`
over `E_j`: `V_j` has dimension `|Φ_j|` over `k` and `2 |Φ_j| = [E_j : ℚ]`
(`TauCeti.CMType.finrank_mul_two_eq_finrank`). So `V₁ × V₂` is free over `E₁ × E₂` and its
determinant is computed componentwise (`TauCeti.smulDet_prodModule`).

## Main results

* `TauCeti.CMType.typeTrace_one`: `typeTrace_Φ(1) = |Φ|`.
* `TauCeti.CMType.finrank_mul_two_eq_finrank`: a representation of a number field `E` over `k`
  with the type trace has dimension `[k : ℚ] / 2` over `E`.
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

/-- `typeTrace_Φ(1) = |Φ|`. -/
@[simp]
theorem typeTrace_one {E : Type*} [CommRing E] [Finite (E →+* ℂ)] (Φ : CMType E) :
    Φ.typeTrace 1 = Nat.card Φ := by
  classical
  have := Fintype.ofFinite (E →+* ℂ)
  rw [typeTrace_eq_sum]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Dimension of the representation with the type trace.** For a CM type `Φ` on a number field
`E` and a subfield `k ⊆ ℂ` of finite degree, a representation `V` of `E` over `k` with the type
trace has dimension `[k : ℚ] / 2` over `E`: it has dimension `|Φ|` over `k`, and
`2 |Φ| = [E : ℚ]`. -/
theorem finrank_mul_two_eq_finrank {E : Type*} [Field E] [NumberField E] (Φ : CMType E)
    {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k] {V : Type*} [AddCommGroup V] [Module E V]
    [Module k V] [SMulCommClass E k V] [FiniteDimensional k V] [Module ℚ V] [IsScalarTower ℚ E V]
    [IsScalarTower ℚ k V]
    (hV : ∀ c : E, (LinearMap.trace k V (DistribSMul.toLinearMap k V c) : ℂ) = Φ.typeTrace c) :
    Module.finrank E V * 2 = Module.finrank ℚ k := by
  -- `dim_k V = |Φ|`: the trace of `1` is the dimension.
  have hk : Module.finrank k V = Nat.card Φ := by
    have h := hV 1
    rw [typeTrace_one, show DistribSMul.toLinearMap k V (1 : E) = LinearMap.id from
      LinearMap.ext fun v ↦ one_smul E v, LinearMap.trace_id] at h
    exact_mod_cast h
  have hE := Module.finrank_mul_finrank ℚ E V
  have hK := Module.finrank_mul_finrank ℚ k V
  have h2 := Φ.two_mul_card_eq_finrank
  have hpos : 0 < Nat.card Φ := by
    have := Module.finrank_pos (R := ℚ) (M := E)
    omega
  rw [← hK, hk, ← h2] at hE
  -- `2 |Φ| dim_E V = [k : ℚ] |Φ|`.
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  linarith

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
  -- The representations `V₁`, `V₂` of `E₁`, `E₂` over `k` with the type traces of `Φ₁`, `Φ₂`.
  obtain ⟨n₁, ρ₁, hρ₁⟩ := Φ₁.exists_trace_eq_typeTrace h₁
  obtain ⟨n₂, ρ₂, hρ₂⟩ := Φ₂.exists_trace_eq_typeTrace h₂
  let V₁ := Fin n₁ → k
  let V₂ := Fin n₂ → k
  let := Module.compHom V₁ ρ₁
  let := Module.compHom V₂ ρ₂
  have := SMul.comp.smulCommClass (α := V₁) (β := k) ρ₁
  have := SMul.comp.smulCommClass (α := V₂) (β := k) ρ₂
  have : IsScalarTower ℚ E₁ V₁ := ρ₁.toRatAlgHom.isScalarTower_compHom
  have : IsScalarTower ℚ E₂ V₂ := ρ₂.toRatAlgHom.isScalarTower_compHom
  have : Module.Finite E₁ V₁ := .of_restrictScalars_finite ℚ E₁ V₁
  have : Module.Finite E₂ V₂ := .of_restrictScalars_finite ℚ E₂ V₂
  have hV₁ (c : E₁) :
      (LinearMap.trace k V₁ (DistribSMul.toLinearMap k V₁ c) : ℂ) = Φ₁.typeTrace c := by
    rw [DistribSMul.toLinearMap_compHom]
    exact hρ₁ c
  have hV₂ (c : E₂) :
      (LinearMap.trace k V₂ (DistribSMul.toLinearMap k V₂ c) : ℂ) = Φ₂.typeTrace c := by
    rw [DistribSMul.toLinearMap_compHom]
    exact hρ₂ c
  -- `V₁ × V₂`, with `E₁ × E₂` acting componentwise, has the type trace of `Φ₁ × Φ₂`.
  let := prodModule E₁ E₂ V₁ V₂
  have := smulCommClass_prodModule (E₁ := E₁) (E₂ := E₂) (V₁ := V₁) (V₂ := V₂) (k := k)
  have hV (c : E₁ × E₂) : (LinearMap.trace k (V₁ × V₂)
      (DistribSMul.toLinearMap k (V₁ × V₂) c) : ℂ) = (prod Φ₁ Φ₂).typeTrace c := by
    have h : DistribSMul.toLinearMap k (V₁ × V₂) c =
        (DistribSMul.toLinearMap k V₁ c.1).prodMap (DistribSMul.toLinearMap k V₂ c.2) :=
      LinearMap.ext fun v ↦ prodModule_smul c v
    rw [h, LinearMap.trace_prodMap', ← Prod.mk.eta (p := c), typeTrace_prod, ← hV₁, ← hV₂]
    simp
  have hrank : Module.finrank E₁ V₁ = Module.finrank E₂ V₂ := by
    have := Φ₁.finrank_mul_two_eq_finrank hV₁
    have := Φ₂.finrank_mul_two_eq_finrank hV₂
    omega
  rw [reflexNorm_eq_smulDet _ hk (V₁ × V₂) hV, smulDet_prodModule hrank,
    reflexNorm_eq_smulDet Φ₁ h₁ V₁ hV₁, reflexNorm_eq_smulDet Φ₂ h₂ V₂ hV₂]

end TauCeti.CMType
