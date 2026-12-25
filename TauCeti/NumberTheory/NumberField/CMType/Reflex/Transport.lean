/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Closure
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield.Transport
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding

/-!
# Transport of reflexive closures

The intersection of the reflex fields of all CM types shrinks on extending a number field,
so isomorphic fields have the same intersection in ℂ. For CM fields this intersection is
stable under every automorphism of ℂ. Thus an isomorphism of CM fields lifts to their
reflexive closures for *any* pair of complex embeddings. The lift need not be unique.

Restricting the lift to maximal real subfields identifies the two extensions in which
one tests complete splitting for very special inert primes, in the sense of Liu, Tian,
Xiao, Zhang and Zhu, *On the Beilinson–Bloch–Kato conjecture for Rankin–Selberg motives*,
Invent. Math. 228 (2022), Definitions 3.3.2–3.3.4.
-/

public section

open NumberField TauCeti.NumberField TauCeti.CMType

variable {F F' : Type*} [Field F] [NumberField F] [Field F'] [NumberField F']

/-- Every reflex field of the smaller number field also occurs among those of the larger
field, so the intersection for the larger field is contained in that for the smaller. -/
theorem RingHom.reflexIntersection_le (f : F →+* F') :
    reflexIntersection F' ≤ reflexIntersection F := by
  let := f.toAlgebra
  refine le_reflexIntersection_iff.mpr fun Φ ↦ ?_
  simpa only [reflexField_induced] using
    reflexIntersection_le_reflexField (Φ.induced (algebraMap F F'))

/-- Isomorphic number fields have the same intersection of reflex fields in ℂ. -/
theorem RingEquiv.reflexIntersection_eq (e : F ≃+* F') :
    reflexIntersection F = reflexIntersection F' :=
  le_antisymm e.symm.toRingHom.reflexIntersection_le e.toRingHom.reflexIntersection_le

variable [StarCompCommute F] {τ : F →+* ℂ} {τ' : F' →+* ℂ}

/-- An automorphism of ℂ inducing an isomorphism of embedded fields carries one
reflexive closure onto the other. -/
theorem RingEquiv.map_reflexiveClosure (e : F ≃+* F') (σ : RingAut ℂ)
    (h : ∀ x, σ (τ x) = τ' (e x)) :
    (reflexiveClosure F τ).map (σ.toRatAlgEquiv : ℂ →ₐ[ℚ] ℂ) = reflexiveClosure F' τ' := by
  rw [reflexiveClosure_def, reflexiveClosure_def, IntermediateField.map_sup,
    ← e.reflexIntersection_eq]
  congr 1
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, (h x).symm⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨τ x, ⟨x, rfl⟩, h x⟩
  · refine le_antisymm ?_ fun x hx ↦
      ⟨σ.symm x, apply_mem_reflexIntersection σ.symm hx, σ.apply_symm_apply x⟩
    rintro _ ⟨x, hx, rfl⟩
    exact apply_mem_reflexIntersection σ hx

/-- The lift to reflexive closures determined by an ambient automorphism of ℂ. -/
noncomputable def RingEquiv.reflexiveClosureCongr (e : F ≃+* F') (σ : RingAut ℂ)
    (h : ∀ x, σ (τ x) = τ' (e x)) : reflexiveClosure F τ ≃+* reflexiveClosure F' τ' :=
  (((reflexiveClosure F τ).equivMap (σ.toRatAlgEquiv : ℂ →ₐ[ℚ] ℂ)).trans
    (IntermediateField.equivOfEq (e.map_reflexiveClosure σ h))).toRingEquiv

@[simp]
theorem RingEquiv.coe_reflexiveClosureCongr_apply (e : F ≃+* F') (σ : RingAut ℂ)
    (h : ∀ x, σ (τ x) = τ' (e x)) (z : reflexiveClosure F τ) :
    (e.reflexiveClosureCongr σ h z : ℂ) = σ z :=
  (rfl)

@[simp]
theorem RingEquiv.coe_reflexiveClosureCongr_symm_apply (e : F ≃+* F') (σ : RingAut ℂ)
    (h : ∀ x, σ (τ x) = τ' (e x)) (z : reflexiveClosure F' τ') :
    ((e.reflexiveClosureCongr σ h).symm z : ℂ) = σ.symm z := by
  rw [σ.eq_symm_apply, ← e.coe_reflexiveClosureCongr_apply σ h, RingEquiv.apply_symm_apply]

/-- For any complex embeddings, the induced isomorphism of maximal real subfields
extends to the maximal real subfields of the two reflexive closures. -/
theorem RingEquiv.exists_maximalRealSubfield_reflexiveClosure_equiv (e : F ≃+* F')
    (τ : F →+* ℂ) (τ' : F' →+* ℂ) :
    ∃ f : maximalRealSubfield (reflexiveClosure F τ) ≃+*
        maximalRealSubfield (reflexiveClosure F' τ'),
      ∀ x : maximalRealSubfield F,
        f (algebraMap _ _ x) = algebraMap _ _ (e.maximalRealSubfieldCongr x) := by
  obtain ⟨σ, hσ⟩ := τ.exists_ringEquiv_comp_eq_of_isAlgebraic (τ'.comp e.toRingHom)
  have h : ∀ x, σ (τ x) = τ' (e x) := RingHom.congr_fun hσ
  refine ⟨(e.reflexiveClosureCongr σ h).maximalRealSubfieldCongr, fun x ↦
    Subtype.ext (Subtype.ext ?_)⟩
  simp only [coe_maximalRealSubfieldCongr_apply, coe_reflexiveClosureCongr_apply,
    coe_algebraMap_maximalRealSubfield_reflexiveClosure, h]
