/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

/-!
# Mapping spaces represented after subdivision

Suppose maps from a subdivision of a variable simplicial set into a Kan complex
are represented by a simplicial set. If the subdivision has a natural weak
equivalence to the identity, the comparison from the Kan complex to this
representative is a weak homotopy equivalence. We do not assume that subdivision
commutes with products, or that the representative is fibrant.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {F : SSet.{u} ⥤ SSet.{u}} (q : F ⟶ 𝟭 _)
  {Z Y : SSet.{u}} (e : ∀ X : SSet.{u}, (X ⟶ Y) ≃ (F.obj X ⟶ Z))
  (he : ∀ {X X' : SSet.{u}} (i : X' ⟶ X) (f : X ⟶ Y), e X' (i ≫ f) = F.map i ≫ e X f)

include he in
/-- The comparison with a space representing maps out of subdivided domains. -/
theorem isWeakHomotopyEquivalence_of_represents_subdivision [KanComplex Z]
    [∀ X, IsWeakHomotopyEquivalence (q.app X)] :
    IsWeakHomotopyEquivalence ((e Z).symm (q.app Z)) := by
  let p := (e Z).symm (q.app Z)
  have hp {X : SSet.{u}} (f : X ⟶ Z) : e X (f ≫ p) = q.app X ≫ f := by
    rw [he, show e Z p = q.app Z from Equiv.apply_symm_apply _ _, q.naturality]
    rfl
  apply isWeakHomotopyEquivalence_of_postcomp_homotopy
  · intro K k
    obtain ⟨g, ⟨H⟩⟩ := IsWeakHomotopyEquivalence.exists_homotopy (q.app K) (e K k)
    let a : F.obj (K ⊗ Δ[1]) ⟶ F.obj K ⊗ Δ[1] :=
      lift (F.map (fst K Δ[1])) (q.app _ ≫ snd K Δ[1])
    refine ⟨g, ⟨Homotopy.mk' ((e _).symm (a ≫ H.h)) ((e K).injective ?_) ((e K).injective ?_)⟩⟩
    · rw [he, Equiv.apply_symm_apply, hp]
      unfold a
      erw [comp_lift_assoc, ← F.map_comp, ι₀_fst, F.map_id, q.naturality_assoc,
        Functor.id_map, ι₀_snd, lift_const_zero_eq_comp_ι₀, Category.id_comp, H.h₀]
    · rw [he, Equiv.apply_symm_apply]
      unfold a
      erw [comp_lift_assoc, ← F.map_comp, ι₁_fst, F.map_id, q.naturality_assoc,
        Functor.id_map, ι₁_snd, lift_const_one_eq_comp_ι₁, Category.id_comp, H.h₁]
  · intro K g h H
    obtain ⟨t, ⟨T⟩⟩ := IsWeakHomotopyEquivalence.exists_homotopy (q.app _) (e _ H.h)
    have aux (i : K ⟶ K ⊗ Δ[1]) (f : K ⟶ Z) (hi : i ≫ H.h = f ≫ p) :
        Nonempty (Homotopy (i ≫ t) f) := by
      apply IsWeakHomotopyEquivalence.nonempty_homotopy (q.app K)
      have U := T.precomp (F.map i)
      rw [q.naturality_assoc, Functor.id_map, ← he, hi, hp] at U
      exact ⟨U⟩
    obtain ⟨U⟩ := aux ι₀ g H.h₀
    obtain ⟨V⟩ := aux ι₁ h H.h₁
    obtain ⟨U'⟩ := U.nonempty_symm
    obtain ⟨W⟩ := U'.nonempty_trans (.mk' t rfl rfl)
    exact W.nonempty_trans V

end SSet
