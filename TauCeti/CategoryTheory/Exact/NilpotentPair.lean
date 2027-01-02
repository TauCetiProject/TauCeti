/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Endofunctor.NilpotentPair
public import TauCeti.CategoryTheory.Exact.Created
public import TauCeti.CategoryTheory.Exact.ExtensionClosed

/-!
# The exact category of nilpotent pairs

Let `E` be an exact structure on an additive category `C`. The functor forgetting the endomorphism
creates an exact structure on the category of pairs `(x, θ)` of an object of `C` and an endomorphism
of it. In a conflation of pairs whose outer terms have nilpotent endomorphisms, the middle term has
a nilpotent endomorphism as well, so the nilpotent pairs `TauCeti.NilpotentPair C` inherit an exact
structure `E.nilpotentPair`. Its conflations are the short complexes of nilpotent pairs whose
underlying short complex is a conflation of `E`. Even if `E` is the split exact structure, they need
not split, since a splitting in `C` need not commute with the endomorphisms.

For the finitely generated projective modules over a ring `R` this is the Nil category of `R`.

## Main definitions

* `TauCeti.ExactStructure.nilpotentPair`: the exact structure on nilpotent pairs.

## Main results

* `TauCeti.ExactStructure.isExtensionClosed_isNilpotentEndomorphism`: an extension of nilpotent
  pairs is nilpotent.
* `TauCeti.ExactStructure.nilpotentPair_conflation_iff`,
  `TauCeti.ExactStructure.nilpotentPair_isInflation_iff` and
  `TauCeti.ExactStructure.nilpotentPair_isDeflation_iff`: conflations, inflations and deflations of
  nilpotent pairs are detected on the underlying objects.
* `TauCeti.ExactStructure.isConflationExact_nilpotentPairForget`,
  `TauCeti.ExactStructure.isConflationExact_nilpotentPairZeroSection` and
  `TauCeti.ExactStructure.IsConflationExact.nilpotentPairMap`: the functors `(x, θ) ↦ x` and
  `x ↦ (x, 0)` are exact, and so is the functor on nilpotent pairs induced by an exact functor.

## References

* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter II, §7.4.4.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v v' u u'

namespace ExactStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C)

/-- **An extension of nilpotent pairs is nilpotent**: in a conflation of the exact structure that
the functor forgetting the endomorphism creates on pairs, the endomorphism of the middle term is
nilpotent if those of the outer terms are. -/
theorem isExtensionClosed_isNilpotentEndomorphism :
    (E.created (Endofunctor.Algebra.forget (𝟭 C))).IsExtensionClosed
      (isNilpotentEndomorphism C) where
  prop_X₂ {S} hS h₁ h₃ := by
    -- If `θ ^ n` vanishes on the quotient, it factors through the subobject, where `θ ^ m`
    -- vanishes, so that `θ ^ (m + n) = 0`.
    obtain ⟨m, hm⟩ := (isNilpotentEndomorphism_iff _).1 h₁
    obtain ⟨n, hn⟩ := (isNilpotentEndomorphism_iff _).1 h₃
    have hK := E.isKernelCokernelPair _ ((created_conflation_iff _).1 hS)
    have hgn : (End.of S.X₂.str ^ n).asHom ≫ S.g.f = 0 := by
      rw [← Endofunctor.Algebra.f_comp_endOf_str_pow_asHom, hn]
      simp
    have hfm : S.f.f ≫ (End.of S.X₂.str ^ m).asHom = 0 := by
      rw [Endofunctor.Algebra.f_comp_endOf_str_pow_asHom, hm]
      simp
    obtain ⟨l, hl⟩ : ∃ l, l ≫ S.f.f = (End.of S.X₂.str ^ n).asHom :=
      ⟨hK.lift _ hgn, hK.lift_f _ hgn⟩
    refine (isNilpotentEndomorphism_iff _).2 ⟨m + n, End.ext ?_⟩
    rw [pow_add, End.mul_asHom, ← hl, Category.assoc, hfm]
    simp

/-- **The exact structure on nilpotent pairs**: a short complex of nilpotent pairs is a conflation
when its underlying short complex is a conflation of `E`. -/
noncomputable def nilpotentPair : ExactStructure (NilpotentPair C) :=
  (E.created (Endofunctor.Algebra.forget (𝟭 C))).fullSubcategory _
    E.isExtensionClosed_isNilpotentEndomorphism

variable {E}

/-- A short complex of nilpotent pairs is a conflation exactly when its underlying short complex
is. -/
@[simp]
theorem nilpotentPair_conflation_iff (S : ShortComplex (NilpotentPair C)) :
    E.nilpotentPair.Conflation S ↔ E.Conflation (S.map (NilpotentPair.forget C)) := by
  rw [nilpotentPair, fullSubcategory_conflation_iff, created_conflation_iff,
    ← ShortComplex.map_comp]
  -- `NilpotentPair.forget C` is this composite functor by definition.
  rfl

variable (E) in
/-- The functor forgetting the endomorphism is conflation-exact. -/
theorem isConflationExact_nilpotentPairForget :
    E.nilpotentPair.IsConflationExact E (NilpotentPair.forget C) where
  map_conflation hS := (nilpotentPair_conflation_iff _).1 hS

variable (E) in
/-- The functor forgetting the endomorphism reflects conflations. -/
theorem reflectsConflations_nilpotentPairForget :
    E.nilpotentPair.ReflectsConflations E (NilpotentPair.forget C) where
  reflects_conflation hS := (nilpotentPair_conflation_iff _).2 hS

/-- A morphism of nilpotent pairs is an inflation exactly when its underlying morphism is: the
endomorphism induced on the cokernel is nilpotent. -/
@[simp]
theorem nilpotentPair_isInflation_iff {A B : NilpotentPair C} (i : A ⟶ B) :
    E.nilpotentPair.IsInflation i ↔ E.IsInflation i.hom.f := by
  -- The functors `NilpotentPair.forget C` and `Endofunctor.Algebra.forget (𝟭 C)` send `i` and
  -- `i.hom` to `i.hom.f` by definition.
  refine ⟨E.isConflationExact_nilpotentPairForget.map_isInflation, fun h ↦ ?_⟩
  refine (reflectsConflations_ι E.isExtensionClosed_isNilpotentEndomorphism)
    |>.isInflation_of_isInflation_map ((created_isInflation_iff _).2 h) fun {Z p} _ hS ↦ ?_
  have : Epi p.f := (E.isKernelCokernelPair _ ((created_conflation_iff _).1 hS)).epi_g
  exact (isNilpotentEndomorphism C).ι.obj_mem_essImage
    ⟨Z, isNilpotentEndomorphism_of_epi p B.property⟩

/-- A morphism of nilpotent pairs is a deflation exactly when its underlying morphism is: the
endomorphism induced on the kernel is nilpotent. -/
@[simp]
theorem nilpotentPair_isDeflation_iff {A B : NilpotentPair C} (p : A ⟶ B) :
    E.nilpotentPair.IsDeflation p ↔ E.IsDeflation p.hom.f := by
  -- The functors `NilpotentPair.forget C` and `Endofunctor.Algebra.forget (𝟭 C)` send `p` and
  -- `p.hom` to `p.hom.f` by definition.
  refine ⟨E.isConflationExact_nilpotentPairForget.map_isDeflation, fun h ↦ ?_⟩
  refine (reflectsConflations_ι E.isExtensionClosed_isNilpotentEndomorphism)
    |>.isDeflation_of_isDeflation_map ((created_isDeflation_iff _).2 h) fun {Z i} _ hS ↦ ?_
  have : Mono i.f := (E.isKernelCokernelPair _ ((created_conflation_iff _).1 hS)).mono_f
  exact (isNilpotentEndomorphism C).ι.obj_mem_essImage
    ⟨Z, isNilpotentEndomorphism_of_mono i A.property⟩

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  {E' : ExactStructure D}

/-- A functor into nilpotent pairs is conflation-exact exactly when its composite with the functor
forgetting the endomorphism is. -/
theorem isConflationExact_nilpotentPair_iff (G : D ⥤ NilpotentPair C) [G.Additive] :
    E'.IsConflationExact E.nilpotentPair G ↔
      E'.IsConflationExact E (G ⋙ NilpotentPair.forget C) :=
  (isConflationExact_comp_iff E.isConflationExact_nilpotentPairForget
    E.reflectsConflations_nilpotentPairForget).symm

variable (E) in
/-- The functor `x ↦ (x, 0)` is conflation-exact. -/
theorem isConflationExact_nilpotentPairZeroSection :
    E.IsConflationExact E.nilpotentPair (NilpotentPair.zeroSection C) :=
  (isConflationExact_nilpotentPair_iff _).2
    (.of_iso .id (eqToIso NilpotentPair.zeroSection_comp_forget.symm))

/-- **The functor on nilpotent pairs induced by a conflation-exact functor is conflation-exact.** -/
theorem IsConflationExact.nilpotentPairMap {F : C ⥤ D} [F.Additive]
    (hF : E.IsConflationExact E' F) :
    E.nilpotentPair.IsConflationExact E'.nilpotentPair (NilpotentPair.map F) :=
  (isConflationExact_nilpotentPair_iff _).2
    ((E.isConflationExact_nilpotentPairForget.comp hF).of_iso
      (eqToIso (NilpotentPair.map_comp_forget F).symm))

end ExactStructure

end TauCeti
