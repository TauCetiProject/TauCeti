/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

/-!
# The Galois action on idele classes is faithful

Let `L/K` be an extension of fields with `L` a number field. This file proves that an automorphism
of `L/K` that fixes every idele class of `L` is the identity. For `a ∈ Lˣ`, consider the idele with
finite part `a` and infinite part `1`. If `σ` fixes its class, then `σ a / a` in the finite part and
`1` in the infinite part is a principal idele, so `σ a = a`.

## Main results

* `TauCeti.GlobalNumberFields.faithfulSMul_ideleClassGroup`: `Aut(L/K)` acts faithfully on the
  idele class group of `L`.
-/

public section

open NumberField IsDedekindDomain
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]

/-- **The Galois action on idele classes is faithful**: the identity is the only automorphism of
`L/K` that fixes all idele classes of `L`. -/
instance faithfulSMul_ideleClassGroup : FaithfulSMul (L ≃ₐ[K] L) (IdeleClassGroup (𝓞 L) L) := by
  refine ⟨fun {σ τ} h ↦ AlgEquiv.ext fun a ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero, map_zero]
  -- the idele with finite part `a` and infinite part `1`
  let x (b : Lˣ) :=
    IdeleGroup.ofFiniteIdele (𝓞 L) L (FiniteAdeleRing.unitEmbedding (𝓞 L) L b)
  have hx (ρ : L ≃ₐ[K] L) (b : Lˣ) : ρ • x b = x (ρ • b) := by
    rw [← ofFiniteIdele_map_finiteAdeleGaloisAction]
    refine congrArg _ (Units.ext ?_)
    simp [AlgEquiv.smul_units_def]
  have hστ := h (x (.mk0 a ha) : IdeleClassGroup (𝓞 L) L)
  rw [ideleClass_smul_mk, ideleClass_smul_mk, hx, hx, QuotientGroup.eq] at hστ
  obtain ⟨b, hb⟩ := hστ
  rw [← map_inv, ← map_mul, ← map_inv, ← map_mul] at hb
  have hb' := congrArg Units.val hb
  rw [IdeleGroup.coe_ofFiniteIdele] at hb'
  -- the infinite part shows that `b = 1`, and then the finite part shows that `σ a = τ a`
  -- (the final `rfl` computes the finite part of the idele `1`)
  have hb₁ : b = 1 := Units.ext <| (algebraMap L (InfiniteAdeleRing L)).injective <|
    (congrArg Prod.fst hb').trans (map_one _).symm
  have h₂ : (σ • Units.mk0 a ha)⁻¹ * τ • Units.mk0 a ha = 1 :=
    Units.ext <| FiniteAdeleRing.algebraMap_injective L (RingOfIntegers.not_isField L) <|
      (congrArg Prod.snd hb').symm.trans <| by rw [hb₁]; rfl
  exact congrArg Units.val (inv_mul_eq_one.1 h₂)

end TauCeti.GlobalNumberFields
