/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.GroupTheory.Automorphism.Outer

/-!
# The based action of automorphisms on homomorphisms and non-descent

Source automorphisms act on homomorphisms `ρ : G →* K` on the left by precomposition with the
inverse, `φ • ρ = ρ ∘ φ⁻¹`. This action commutes with conjugation in `K`, so the quotient map to
`MonoidHom.ConjugacyClass G K` is equivariant, and on classes the inner automorphisms act
trivially (`MonoidHom.ConjugacyClass.conj_smul`). On homomorphisms themselves an inner
automorphism acts by conjugation in the target, `MulAut.conj g • ρ = conj (ρ g)⁻¹ ∘ ρ`, so it
fixes `ρ` exactly when `ρ g` commutes with the image of `ρ`.

This gives the **non-descent theorem**: the action of `MulAut G` on `G →* K` factors through the
outer automorphism group `TauCeti.OuterAut G` exactly when every homomorphism `G → K` has
commutative image. In particular, for commutative `K` the outer automorphism group acts on
`G →* K` (the action on `H¹` with constant coefficients), while for the free group on two
generators and `K = S₃` the based action does not descend.

## Main definitions

* `MonoidHom.instMulActionMulAut`: the left action `φ • ρ = ρ ∘ φ⁻¹` of `MulAut G` on `G →* K`.
* `MonoidHom.outerAutMulActionOfIsMulCommutative`: for commutative `K`, the induced action of
  `TauCeti.OuterAut G` on `G →* K`.

## Main results

* `MonoidHom.conjugacyClass_mulAut_smul`: the quotient map to conjugacy classes is equivariant.
* `MonoidHom.conj_smul`: an inner automorphism acts by conjugation in the target.
* `MonoidHom.forall_conj_smul_eq_self_iff`: all inner automorphisms fix `ρ` exactly when `ρ`
  has commutative image.
* `MonoidHom.exists_outAction_iff_commute`: **non-descent**; the action descends to
  `TauCeti.OuterAut G` exactly when every homomorphism `G → K` has commutative image.
* `MonoidHom.freeGroupSymThree_conj_smul_of_one`: the check on `F₂ → S₃`, where conjugation by
  the first generator moves the homomorphism sending the generators to `(1 2)` and `(2 3)`.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), §1.1, Definition 1.1.1 and the paragraph after it.
-/

public section

namespace MonoidHom

section Action

variable {G K : Type*} [Monoid G] [Monoid K]

/-- The **based action** of source automorphisms on homomorphisms, `φ • ρ = ρ ∘ φ⁻¹`. -/
instance instMulActionMulAut : MulAction (MulAut G) (G →* K) where
  smul φ ρ := ρ.comp φ.symm.toMonoidHom
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The based action is precomposition with the inverse automorphism. -/
theorem mulAut_smul_def (φ : MulAut G) (ρ : G →* K) : φ • ρ = ρ.comp φ.symm.toMonoidHom :=
  rfl

/-- The based action on values. -/
@[simp]
theorem mulAut_smul_apply (φ : MulAut G) (ρ : G →* K) (x : G) : (φ • ρ) x = ρ (φ.symm x) :=
  rfl

end Action

section Group

variable {G K : Type*} [Group G] [Group K]

/-- The based action of source automorphisms commutes with conjugation in the target. -/
instance instSMulCommClassMulAutConjAct : SMulCommClass (MulAut G) (ConjAct K) (G →* K) where
  smul_comm _ _ _ := rfl

/-- The based action is precomposition with the group inverse of the automorphism. -/
theorem mulAut_smul_eq_comp_inv (φ : MulAut G) (ρ : G →* K) : φ • ρ = ρ.comp φ⁻¹.toMonoidHom :=
  rfl

/-- The quotient map from homomorphisms to conjugacy classes is equivariant for source
automorphisms. -/
@[simp]
theorem conjugacyClass_mulAut_smul (φ : MulAut G) (ρ : G →* K) :
    (φ • ρ).conjugacyClass = φ • ρ.conjugacyClass :=
  (ConjugacyClass.smul_conjugacyClass φ ρ).symm

/-- An inner automorphism acts on homomorphisms by conjugation in the target:
`MulAut.conj g • ρ = conj (ρ g)⁻¹ ∘ ρ`. -/
theorem conj_smul (g : G) (ρ : G →* K) :
    MulAut.conj g • ρ = (MulAut.conj (ρ g)⁻¹).toMonoidHom.comp ρ := by
  ext x
  simp [mul_assoc]

/-- An inner automorphism fixes a homomorphism exactly when the image of the conjugating element
commutes with the whole image. -/
theorem conj_smul_eq_self_iff (g : G) (ρ : G →* K) :
    MulAut.conj g • ρ = ρ ↔ ∀ x : G, Commute (ρ g) (ρ x) := by
  rw [conj_smul, MonoidHom.ext_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [MulEquiv.toMonoidHom_eq_coe, coe_comp, Function.comp_apply, MonoidHom.coe_ofClass,
    MulAut.conj_apply, inv_inv]
  rw [Commute, SemiconjBy, mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm]

/-- All inner automorphisms fix a homomorphism exactly when its values commute pairwise. -/
theorem forall_conj_smul_eq_self_iff (ρ : G →* K) :
    (∀ g : G, MulAut.conj g • ρ = ρ) ↔ ∀ a b : G, Commute (ρ a) (ρ b) := by
  simp only [conj_smul_eq_self_iff]

/-- The values of a homomorphism commute pairwise exactly when its image is commutative. -/
theorem forall_commute_iff_isMulCommutative_range (ρ : G →* K) :
    (∀ a b : G, Commute (ρ a) (ρ b)) ↔ IsMulCommutative ρ.range := by
  rw [isMulCommutative_iff_of_setLike]
  constructor
  · rintro h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact h a b
  · intro h a b
    exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩

/-- **Non-descent.** The based action `φ • ρ = ρ ∘ φ⁻¹` of `MulAut G` on `G →* K` factors
through the outer automorphism group exactly when every homomorphism `G → K` has commutative
image. -/
theorem exists_outAction_iff_commute :
    (∃ a : TauCeti.OuterAut G →* Equiv.Perm (G →* K), ∀ (φ : MulAut G) (ρ : G →* K),
        a (TauCeti.OuterAut.mk φ) ρ = ρ.comp φ⁻¹.toMonoidHom) ↔
      ∀ (ρ : G →* K) (a b : G), Commute (ρ a) (ρ b) := by
  constructor
  · rintro ⟨a, ha⟩ ρ
    rw [← forall_conj_smul_eq_self_iff]
    intro g
    have h := ha (MulAut.conj g) ρ
    have hg : TauCeti.OuterAut.mk (MulAut.conj g) = 1 := TauCeti.OuterAut.mk_conj g
    rw [hg, map_one, Equiv.Perm.coe_one, id_eq] at h
    rw [mulAut_smul_eq_comp_inv, ← h]
  · intro h
    refine ⟨QuotientGroup.lift _ (MulAction.toPermHom (MulAut G) (G →* K)) ?_, fun φ ρ ↦ rfl⟩
    rintro _ ⟨g, rfl⟩
    ext ρ : 1
    exact (forall_conj_smul_eq_self_iff ρ).mpr (h ρ) g

/-- If some homomorphism `G → K` has noncommuting values, the based action of `MulAut G` on
`G →* K` does not factor through the outer automorphism group. -/
theorem not_exists_outAction_of_not_commute {ρ : G →* K} {a b : G}
    (hab : ¬Commute (ρ a) (ρ b)) :
    ¬∃ f : TauCeti.OuterAut G →* Equiv.Perm (G →* K), ∀ (φ : MulAut G) (σ : G →* K),
        f (TauCeti.OuterAut.mk φ) σ = σ.comp φ⁻¹.toMonoidHom :=
  fun h ↦ hab (exists_outAction_iff_commute.mp h ρ a b)

end Group

section Commutative

variable {G K : Type*} [Group G] [CommGroup K]

/-- For a commutative target, inner automorphisms act trivially on homomorphisms. -/
@[simp]
theorem conj_smul_of_commGroup (g : G) (ρ : G →* K) : MulAut.conj g • ρ = ρ :=
  (conj_smul_eq_self_iff g ρ).mpr fun _ ↦ Commute.all _ _

/-- For a commutative target, the based action descends to an action of the outer automorphism
group on homomorphisms. -/
instance outerAutMulActionOfIsMulCommutative : MulAction (TauCeti.OuterAut G) (G →* K) :=
  MulAction.ofEndHom <| QuotientGroup.lift _
    (MulAction.toEndHom (M := MulAut G) (α := G →* K)) <| by
      rintro _ ⟨g, rfl⟩
      exact funext (conj_smul_of_commGroup g)

/-- For a commutative target, the outer class of an automorphism acts as the automorphism. -/
@[simp]
theorem outerAut_coe_smul (φ : MulAut G) (ρ : G →* K) :
    (φ : TauCeti.OuterAut G) • ρ = φ • ρ :=
  rfl

end Commutative

section Checks

/-- The homomorphism `F₂ → S₃` sending the two generators to `(1 2)` and `(2 3)`, written as
`Equiv.swap 0 1` and `Equiv.swap 1 2` on `Fin 3`. -/
def freeGroupSymThree : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
  FreeGroup.lift ![Equiv.swap 0 1, Equiv.swap 1 2]

/-- Conjugation by the first generator sends the image `(2 3)` of the second generator to
`(1 2)(2 3)(1 2) = (1 3)`. -/
theorem freeGroupSymThree_conj_smul_of_one :
    (MulAut.conj (FreeGroup.of (0 : Fin 2)) • freeGroupSymThree) (FreeGroup.of 1) =
      Equiv.swap 0 2 := by
  rw [conj_smul]
  simp only [freeGroupSymThree, MulEquiv.toMonoidHom_eq_coe, coe_comp, MonoidHom.coe_ofClass,
    Function.comp_apply, FreeGroup.lift_apply_of, MulAut.conj_apply, inv_inv]
  decide

/-- The based action of `MulAut F₂` on `F₂ →* S₃` does not descend to the outer automorphism
group. -/
theorem not_exists_outAction_freeGroup_symThree :
    ¬∃ f : TauCeti.OuterAut (FreeGroup (Fin 2)) →* Equiv.Perm
        (FreeGroup (Fin 2) →* Equiv.Perm (Fin 3)), ∀ φ σ,
        f (TauCeti.OuterAut.mk φ) σ = σ.comp φ⁻¹.toMonoidHom :=
  not_exists_outAction_of_not_commute (ρ := freeGroupSymThree) (a := FreeGroup.of (0 : Fin 2))
    (b := FreeGroup.of 1) <| by
    simp only [freeGroupSymThree, FreeGroup.lift_apply_of, Commute, SemiconjBy]
    decide

end Checks

end MonoidHom
