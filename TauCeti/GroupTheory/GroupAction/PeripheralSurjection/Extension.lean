/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.PeripheralSurjection.Basic

/-!
# Extending the source action on peripheral surjections

Let `p : Γ →* N` be a surjection onto a normal subgroup of `Δ`. Suppose conjugation by
`Δ` preserves the image of the peripheral set `c`. For a centre-free target `G`, if the
source action on peripheral surjections kills the kernel of `p`, there is a unique
action of `Δ` extending the source action and commuting with changes of marking.

* `overgroupPerm` acts on surjections out of `N` by inverse conjugation on arguments.
* `extension` transports this action back to surjections out of `Γ` along pullback.
* `eq_extension_iff` characterizes the resulting permutation representation.

For a family of branched covers, the fibre fundamental group maps onto a normal subgroup
of the fundamental group of the configuration space. Uniqueness identifies the action of
the latter group from its restriction to the fibre.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  Invent. Math. 221 (2020), §7.3, proof of Lemma 7.4.
-/

public section

namespace TauCeti.PeripheralSurjection

open ConjAct MulOpposite

variable {Γ Δ G : Type*} [Group Γ] [Group Δ] [Group G] {N : Subgroup Δ} [N.Normal]

section Normal

variable {d : Set N} (hd : ∀ δ : Δ, Set.MapsTo (MulAut.conjNormal δ) d d)

/-- The overgroup acts by precomposition with inverse conjugation on the normal subgroup.
This action is defined even if the target has nontrivial centre. -/
def overgroupPerm : Δ →* Equiv.Perm (PeripheralSurjection d G) :=
  MonoidHom.toHomPerm
    { toFun := fun δ φ ↦
        { hom := (MulAut.conjNormal δ : MulAut N) • φ.hom
          surjective := φ.surjective.comp (MulAut.conjNormal δ).symm.surjective
          map_ne_one := fun x hx ↦ by
            rw [MonoidHom.mulAut_smul_apply, ← MulAut.inv_apply, ← map_inv]
            exact φ.map_ne_one _ (hd δ⁻¹ hx) }
      map_one' := by
        funext φ
        apply PeripheralSurjection.ext
        -- The identity endofunction evaluates to its argument.
        change (MulAut.conjNormal (1 : Δ) : MulAut N) • φ.hom = φ.hom
        simp
      map_mul' := by
        intro δ ε
        funext φ
        apply PeripheralSurjection.ext
        -- Multiplication of endofunctions is composition.
        change (MulAut.conjNormal (δ * ε) : MulAut N) • φ.hom =
          (MulAut.conjNormal δ : MulAut N) • (MulAut.conjNormal ε : MulAut N) • φ.hom
        rw [map_mul, mul_smul] }

/-- The underlying homomorphism transforms by the source automorphism action. -/
@[simp]
theorem hom_overgroupPerm (δ : Δ) (φ : PeripheralSurjection d G) :
    (overgroupPerm hd δ φ).hom = (MulAut.conjNormal δ : MulAut N) • φ.hom := (rfl)

/-- Evaluation of the translated surjection at a subgroup element. -/
@[simp↓]
theorem hom_overgroupPerm_apply (δ : Δ) (φ : PeripheralSurjection d G) (n : N) :
    (overgroupPerm hd δ φ).hom n = φ.hom (MulAut.conjNormal δ⁻¹ n) := by
  rw [hom_overgroupPerm, MonoidHom.mulAut_smul_apply, map_inv, MulAut.inv_apply]

/-- On the normal subgroup the action is the original change of base path. -/
@[simp]
theorem overgroupPerm_coe (n : N) (φ : PeripheralSurjection d G) :
    overgroupPerm hd n φ = toConjAct n • φ := by
  apply PeripheralSurjection.ext
  rw [hom_overgroupPerm, MulAut.conjNormal_val, hom_conjAct_smul, ofConjAct_toConjAct]

/-- The overgroup acts independently of the choice of marking. -/
theorem overgroupPerm_op_smul (δ : Δ) (g : Gᵐᵒᵖ) (φ : PeripheralSurjection d G) :
    overgroupPerm hd δ (g • φ) = g • overgroupPerm hd δ φ := by
  apply PeripheralSurjection.ext
  rw [hom_overgroupPerm, hom_op_smul, hom_op_smul, hom_overgroupPerm, smul_comm]

end Normal

variable {c : Set Γ} (p : Γ →* N) (hp : Function.Surjective p) (hG : Subgroup.center G = ⊥)

include hp hG in
/-- An extension commuting with changes of marking is determined on any marking-stable
family of peripheral surjections, including the continuous ones. Two such actions agree
as soon as they both induce the source action along the surjection `p`. -/
theorem eq_of_extends {X : Type*} [SMul Gᵐᵒᵖ X]
    (ι : X →[Gᵐᵒᵖ] PeripheralSurjection c G) (hι : Function.Injective ι)
    {A B : Δ →* Equiv.Perm X}
    (hA : ∀ γ x, ι (A (p γ) x) = toConjAct γ • ι x)
    (hAc : ∀ δ (g : Gᵐᵒᵖ) x, A δ (g • x) = g • A δ x)
    (hB : ∀ γ x, ι (B (p γ) x) = toConjAct γ • ι x)
    (hBc : ∀ δ (g : Gᵐᵒᵖ) x, B δ (g • x) = g • B δ x) :
    A = B := by
  have : IsCancelSMul Gᵐᵒᵖ (PeripheralSurjection c G) := isCancelSMul hG
  ext δ x
  apply hι
  apply PeripheralSurjection.ext
  ext γ
  obtain ⟨η, hη⟩ := hp (MulAut.conjNormal δ⁻¹ (p γ))
  have he : (p γ : Δ) * δ = δ * (p η : Δ) := by
    simp [hη, ← mul_assoc]
  -- Moving the base path by γ after δ changes the marking by the value at η.
  have value (C : Δ →* Equiv.Perm X)
      (hr : ∀ γ x, ι (C (p γ) x) = toConjAct γ • ι x)
      (hc : ∀ δ (g : Gᵐᵒᵖ) x, C δ (g • x) = g • C δ x) :
      (ι (C δ x)).hom γ = (ι x).hom η := by
    apply op_injective
    apply IsCancelSMul.right_cancel _ _ (ι (C δ x))
    have hx : C (p η) x = op ((ι x).hom η) • x := by
      apply hι
      rw [hr, toConjAct_smul, map_smul]
    have hmove := congrArg (fun a ↦ C a x) he
    simp only [map_mul, Equiv.Perm.mul_apply, hx, hc] at hmove
    rw [← toConjAct_smul, ← hr, hmove, map_smul]
  exact (value A hA hAc).trans (value B hB hBc).symm

section Extension

variable (hk : ∀ γ ∈ p.ker, ∀ φ : PeripheralSurjection c G, toConjAct γ • φ = φ)
  (hc : ∀ δ : Δ, Set.MapsTo (MulAut.conjNormal δ) (p '' c) (p '' c))

/-- The permutation representation on peripheral surjections obtained by descending
along `p`, acting on the normal subgroup and pulling back. -/
noncomputable def extension : Δ →* Equiv.Perm (PeripheralSurjection c G) :=
  (Equiv.ofBijective _ ((pullback_bijective_iff p hp hG).mpr hk)).permCongrHom.toMonoidHom.comp
    (overgroupPerm hc)

/-- Pullback intertwines the extended action with inverse conjugation on the quotient. -/
@[simp]
theorem extension_pullback (δ : Δ) (ψ : PeripheralSurjection (p '' c) G) :
    extension p hp hG hk hc δ (pullback p hp ψ) =
      pullback p hp (overgroupPerm hc δ ψ) := by
  simp [extension, Equiv.permCongrHom_coe, Equiv.ofBijective_symm_apply_apply]

/-- Restriction along the source map recovers the action by change of base path. -/
@[simp]
theorem extension_apply_map (γ : Γ) (φ : PeripheralSurjection c G) :
    extension p hp hG hk hc (p γ) φ = toConjAct γ • φ := by
  obtain ⟨ψ, rfl⟩ := ((pullback_bijective_iff p hp hG).mpr hk).surjective φ
  rw [extension_pullback, overgroupPerm_coe, pullback_toConjAct_smul]

/-- Change of marking commutes with the extended action. -/
theorem extension_op_smul (δ : Δ) (g : Gᵐᵒᵖ) (φ : PeripheralSurjection c G) :
    extension p hp hG hk hc δ (g • φ) = g • extension p hp hG hk hc δ φ := by
  obtain ⟨ψ, rfl⟩ := ((pullback_bijective_iff p hp hG).mpr hk).surjective φ
  rw [← map_smul, extension_pullback, overgroupPerm_op_smul, map_smul, extension_pullback]

/-- The extension is the unique action inducing the original source action along `p`
and commuting with the marking action. -/
theorem eq_extension_iff (A : Δ →* Equiv.Perm (PeripheralSurjection c G)) :
    A = extension p hp hG hk hc ↔
      (∀ γ φ, A (p γ) φ = toConjAct γ • φ) ∧
      ∀ δ (g : Gᵐᵒᵖ) φ, A δ (g • φ) = g • A δ φ := by
  constructor
  · rintro rfl
    exact ⟨extension_apply_map p hp hG hk hc, extension_op_smul p hp hG hk hc⟩
  · rintro ⟨hr, hm⟩
    exact eq_of_extends p hp hG (MulActionHom.id _) Function.injective_id hr hm
      (extension_apply_map p hp hG hk hc) (extension_op_smul p hp hG hk hc)

end Extension

end TauCeti.PeripheralSurjection
