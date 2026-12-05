/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.GroupScheme
public import TauCeti.FieldTheory.Finite.Card

/-!
# Frobenius of abelian schemes over finite fields

We lift the group-scheme endomorphism `AlgebraicGeometry.Scheme.qPowerFrobeniusGrpHom` to
`AbelianScheme.frobenius`. Its underlying scheme morphism is given by
`AbelianScheme.frobenius_toOverHom_left`, and `AbelianScheme.frobenius_natural` shows it
commutes with homomorphisms.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {k : Type*} [Field k] [Finite k] (A B : AbelianScheme (Spec (CommRingCat.of k)))

/-- The arithmetic Frobenius of an abelian scheme over a finite field `k`, induced by the
`Nat.card k`-power Frobenius on the underlying scheme. -/
noncomputable def frobenius : A ⟶ A :=
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  InducedCategory.homMk
    (Scheme.qPowerFrobeniusGrpHom k _ (FiniteField.natCard_eq_ringChar_pow_log k) (Grp.mk A.toOver))

/-- The image of `frobenius` under `toGrpFunctor` is the group-scheme Frobenius. -/
@[simp]
lemma toGrpFunctor_map_frobenius :
    toGrpFunctor.map A.frobenius = (letI : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
      Scheme.qPowerFrobeniusGrpHom k _ (FiniteField.natCard_eq_ringChar_pow_log k)
        (Grp.mk A.toOver)) := by
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  rfl

/-- The scheme morphism underlying `frobenius` is the `Nat.card k`-power Frobenius. -/
@[simp]
lemma frobenius_toOverHom_left :
    (toOverHom A.frobenius).left =
      @Scheme.qPowerFrobenius _ ⟨CharP.prime_ringChar k⟩ k _ _ _ A.toOver.hom _
        (FiniteField.natCard_eq_ringChar_pow_log k) := by
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  rw [← toGrpFunctor_map_hom_hom, toGrpFunctor_map_frobenius,
    Scheme.qPowerFrobeniusGrpHom_hom_hom,
    Scheme.qPowerFrobeniusOver_left]
variable {A B}

/-- Every homomorphism of abelian schemes over a finite field commutes with their arithmetic
Frobenius endomorphisms. -/
@[reassoc]
lemma frobenius_natural (f : A ⟶ B) : A.frobenius ≫ f = f ≫ B.frobenius := by
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  apply hom_ext
  simpa only [toOverHom_comp, Over.comp_left, frobenius_toOverHom_left] using
    Scheme.qPowerFrobenius_naturality k A.toOver.hom B.toOver.hom (toOverHom f).left _
      (FiniteField.natCard_eq_ringChar_pow_log k)

end TauCeti.AlgebraicGeometry.AbelianScheme
