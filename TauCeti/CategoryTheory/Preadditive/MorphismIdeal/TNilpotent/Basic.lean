/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Functor.OfSequence
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.OneSided
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Mul

/-!
# T-nilpotent left morphism ideals

A left morphism ideal is T-nilpotent if every sequence of its arrows has a zero
initial composite. Nilpotent two-sided ideals satisfy this condition, and the
endomorphisms in any T-nilpotent left ideal are nilpotent. See D. Simson,
*On pure global dimension of locally finitely presented Grothendieck categories*,
Fund. Math. 96 (1977), the definition preceding Lemma 5.3, with arrows reversed.
-/

public section

open CategoryTheory

namespace TauCeti.LeftMorphismIdeal

variable {C : Type*} [Category* C] [Preadditive C]

/-- A left morphism ideal is T-nilpotent if every sequence of its arrows
`c₀ ⟶ c₁ ⟶ ⋯` has a zero initial composite. -/
def IsTNilpotent (I : LeftMorphismIdeal C) : Prop :=
  ∀ (c : ℕ → C) (f : ∀ i, c i ⟶ c (i + 1)), (∀ i, f i ∈ I.hom (c i) (c (i + 1))) →
    ∃ n : ℕ, (Functor.ofSequence f).map (homOfLE (Nat.zero_le n)) = 0

/-- The sequence criterion for T-nilpotence of a left morphism ideal. -/
theorem isTNilpotent_iff {I : LeftMorphismIdeal C} :
    I.IsTNilpotent ↔
      ∀ (c : ℕ → C) (f : ∀ i, c i ⟶ c (i + 1)), (∀ i, f i ∈ I.hom (c i) (c (i + 1))) →
        ∃ n : ℕ, (Functor.ofSequence f).map (homOfLE (Nat.zero_le n)) = 0 :=
  (Iff.rfl)

/-- A left ideal contained in a T-nilpotent left ideal is T-nilpotent. -/
theorem IsTNilpotent.mono {I J : LeftMorphismIdeal C} (hJ : J.IsTNilpotent) (hIJ : I ≤ J) :
    I.IsTNilpotent :=
  fun c f hf ↦ hJ c f fun i ↦ le_def.mp hIJ _ _ (hf i)

/-- The zero left morphism ideal is T-nilpotent. -/
@[simp]
theorem isTNilpotent_bot : (⊥ : LeftMorphismIdeal C).IsTNilpotent := by
  intro c f hf
  exact ⟨1, by simpa using hf 0⟩

/-- A nilpotent two-sided morphism ideal is T-nilpotent as a left ideal. -/
theorem isTNilpotent_of_pow_eq_bot {I : MorphismIdeal C} {n : ℕ} (hI : I ^ n = ⊥) :
    I.toLeftMorphismIdeal.IsTNilpotent := by
  intro c f hf
  have hmem (k : ℕ) :
      (Functor.ofSequence f).map (homOfLE (Nat.zero_le k)) ∈ (I ^ k).hom (c 0) (c k) := by
    induction k with
    | zero => simp [MorphismIdeal.one_eq_top]
    | succ k ih =>
      rw [Functor.ofSequence_map_homOfLE_le_succ f (Nat.zero_le k), pow_succ']
      exact MorphismIdeal.comp_mem_mul ih (by simpa using hf k)
  exact ⟨n, by simpa [hI] using hmem n⟩

/-- An endomorphism belonging to a T-nilpotent left ideal is nilpotent. -/
theorem IsTNilpotent.isNilpotent {I : LeftMorphismIdeal C} (hI : I.IsTNilpotent) {X : C}
    {f : End X} (hf : f.asHom ∈ I.hom X X) : IsNilpotent f := by
  let F := Functor.ofSequence (X := fun _ ↦ X) fun _ ↦ f.asHom
  have hpow (n : ℕ) : F.map (homOfLE (Nat.zero_le n)) = (f ^ n).asHom := by
    induction n with
    | zero => simp [F]
    | succ n ih =>
      rw [Functor.ofSequence_map_homOfLE_le_succ _ (Nat.zero_le n), ih, pow_succ', End.mul_asHom]
  obtain ⟨n, hn⟩ := hI (fun _ ↦ X) (fun _ ↦ f.asHom) fun _ ↦ hf
  refine ⟨n, End.addEquiv.injective ?_⟩
  rw [map_zero, End.addEquiv_apply]
  exact (hpow n).symm.trans hn

end TauCeti.LeftMorphismIdeal
