/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic

/-!
# Splitting off a summand under principal décalage

If the cohomology of a direct summand is killed by the parameter, projection away
from it and inclusion of its complement induce mutually inverse maps on cohomology
after décalage. The splitting may be given on any model, without choosing a
categorical biproduct.
-/

public section

open CategoryTheory Limits HomologicalComplex

universe v u

namespace CochainComplex

variable {R : Type u} [CommRing R] {C D K : CochainComplex (ModuleCat.{v} R) ℤ}
  {f : R} (hC : ∀ n, IsSMulRegular (C.X n) f) (hD : ∀ n, IsSMulRegular (D.X n) f)

lemma principalDecalageMap_add (φ ψ : C ⟶ D) :
    principalDecalageMap hC hD (φ + ψ) =
      principalDecalageMap hC hD φ + principalDecalageMap hC hD ψ := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ConcreteCategory.ext_apply fun x ↦ ?_
  rw [add_f_apply]
  apply Subtype.ext
  rw [principalDecalageMap_f_apply, add_f_apply]
  exact (congrArg₂ (· + ·) (principalDecalageMap_f_apply hC hD φ n x)
    (principalDecalageMap_f_apply hC hD ψ n x)).symm

variable (i : C ⟶ K) (p : K ⟶ C) (j : D ⟶ K) (q : K ⟶ D)
  (ht : p ≫ i + q ≫ j = 𝟙 K)

include ht hC hD in
lemma isSMulRegular_X_of_split (n : ℤ) : IsSMulRegular (K.X n) f := by
  intro x y e
  change f • x = f • y at e
  have h₁ : p.f n x = p.f n y := hC n (by simpa using congrArg (p.f n) e)
  have h₂ : q.f n x = q.f n y := hD n (by simpa using congrArg (q.f n) e)
  have aux (z : K.X n) : i.f n (p.f n z) + j.f n (q.f n z) = z :=
    ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f n) ht) z
  exact (aux x).symm.trans (by rw [h₁, h₂, aux])

/-- After décalage, inclusion and projection give inverse maps on cohomology. -/
@[expose, simps]
noncomputable def homologyPrincipalDecalageSplitIso
    (hi : i ≫ p = 𝟙 C) (n : ℤ) (hd : (D.principalDecalage f hD).ExactAt n) :
    (C.principalDecalage f hC).homology n ≅
      (K.principalDecalage f (isSMulRegular_X_of_split hC hD i p j q ht)).homology n where
  hom := homologyMap (principalDecalageMap hC _ i) n
  inv := homologyMap (principalDecalageMap _ hC p) n
  hom_inv_id := by
    rw [← homologyMap_comp, ← principalDecalageMap_comp, hi, principalDecalageMap_id,
      homologyMap_id]
  inv_hom_id := by
    let hK := isSMulRegular_X_of_split hC hD i p j q ht
    have h := congrArg (fun φ ↦ homologyMap (principalDecalageMap hK hK φ) n) ht
    rw [principalDecalageMap_add, homologyMap_add, principalDecalageMap_comp hK hC hK,
      principalDecalageMap_comp hK hD hK, homologyMap_comp, homologyMap_comp,
      principalDecalageMap_id, homologyMap_id] at h
    have hz := (exactAt_iff_isZero_homology _ _).mp hd
    rw [hz.eq_of_src (homologyMap (principalDecalageMap hD hK j) n) 0, comp_zero,
      add_zero] at h
    exact h

/-- Both maps of the retract are quasi-isomorphisms after décalage when its
complement becomes acyclic. -/
lemma quasiIso_principalDecalageMap_of_split (hi : i ≫ p = 𝟙 C)
    (hd : ∀ n, (D.principalDecalage f hD).ExactAt n) :
    QuasiIso (principalDecalageMap hC (isSMulRegular_X_of_split hC hD i p j q ht) i) ∧
    QuasiIso (principalDecalageMap (isSMulRegular_X_of_split hC hD i p j q ht) hC p) := by
  let e (n : ℤ) := homologyPrincipalDecalageSplitIso hC hD i p j q ht hi n (hd n)
  constructor
  · refine ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).mpr ?_⟩
    exact (e n).isIso_hom
  · refine ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).mpr ?_⟩
    exact (e n).isIso_inv

end CochainComplex
