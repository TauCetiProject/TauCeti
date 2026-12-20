/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Operations

/-!
# Ambient values of isomorphisms of submonoids

The equivalence induced by equality of submonoids preserves the ambient value in both
directions. More generally, an isomorphism of submonoids (or subgroups) that agrees with an
ambient isomorphism `φ` has inverse agreeing with `φ.symm`. The additive statements apply to
additive submonoids and subgroups.
-/

public section

namespace MulEquiv

variable {M : Type*} [Monoid M] {S T : Submonoid M}

/-- The equivalence induced by equality of submonoids preserves ambient values. -/
@[to_additive (attr := simp)
  /-- The equivalence induced by equality of additive submonoids preserves ambient values. -/]
theorem submonoidCongr_apply (h : S = T) (x : S) :
    ((submonoidCongr h) x : M) = x := by
  subst h
  rfl

/-- The inverse equivalence induced by equality of submonoids preserves ambient values. -/
@[to_additive (attr := simp)
  /-- The inverse equivalence induced by equality of additive submonoids preserves ambient
  values. -/]
theorem submonoidCongr_symm_apply (h : S = T) (x : T) :
    ((submonoidCongr h).symm x : M) = x := by
  subst h
  rfl

/-- An isomorphism `φS : ↥A ≃* ↥B` of multiplicatively closed subsets that agrees with an ambient
isomorphism `φ` has inverse agreeing with `φ.symm`. -/
@[to_additive
  /-- An isomorphism `φS : ↥A ≃+ ↥B` of additively closed subsets that agrees with an ambient
  isomorphism `φ` has inverse agreeing with `φ.symm`. -/]
theorem coe_symm_apply_of_coe_apply {G H σ τ : Type*} [Mul G] [Mul H] [SetLike σ G]
    [SetLike τ H] [MulMemClass σ G] [MulMemClass τ H] (φ : G ≃* H) {A : σ} {B : τ}
    {φS : A ≃* B} (hφS : ∀ a : A, (φS a : H) = φ a) (b : B) : (φS.symm b : G) = φ.symm b := by
  apply φ.injective
  simpa using (hφS (φS.symm b)).symm

end MulEquiv

namespace MulEquiv

variable {Γ Γ' Λ Λ' : Type*} [MulOneClass Γ] [MulOneClass Γ']
  {P : Submonoid Γ} {Q : Submonoid Γ'}

/-- An equivalence identifies two submonoids exactly when its inverse identifies them
in reverse order. -/
@[to_additive]
theorem _root_.Submonoid.map_symm_eq_iff_map_eq {T : Γ ≃* Γ'} :
    Q.map T.symm = P ↔ P.map T = Q := by
  constructor <;> rintro rfl
  · change (Q.map (T.symm : Γ' →* Γ)).map (T : Γ →* Γ') = Q
    rw [Submonoid.map_map, ← MulEquiv.toMonoidHom_trans, MulEquiv.symm_trans_self,
      MulEquiv.toMonoidHom_refl, Submonoid.map_id]
  · change (P.map (T : Γ →* Γ')).map (T.symm : Γ' →* Γ) = P
    rw [Submonoid.map_map, ← MulEquiv.toMonoidHom_trans, MulEquiv.self_trans_symm,
      MulEquiv.toMonoidHom_refl, Submonoid.map_id]

/-- An intertwining identity on a submonoid reverses on its image. -/
@[to_additive]
theorem apply_symm_eq_symm_apply_of_le_map (T : Γ ≃* Γ') (S : Λ ≃ Λ')
    {ρ : Γ → Λ} {ρ' : Γ' → Λ'} (hP : Q ≤ P.map T)
    (hρ : ∀ n ∈ P, ρ' (T n) = S (ρ n)) :
    ∀ n' ∈ Q, ρ (T.symm n') = S.symm (ρ' n') := by
  intro n' hn'
  obtain ⟨n, hn, rfl⟩ := hP hn'
  rw [T.symm_apply_apply, hρ n hn, S.symm_apply_apply]

end MulEquiv
