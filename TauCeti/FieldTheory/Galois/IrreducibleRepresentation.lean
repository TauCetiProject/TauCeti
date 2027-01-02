/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RepresentationTheory.Irreducible
import TauCeti.FieldTheory.Galois.FiniteLevel
import TauCeti.FieldTheory.Galois.OpenSubgroup
import TauCeti.RepresentationTheory.Induction.Restriction
import TauCeti.RepresentationTheory.Irreducible.Separation
import TauCeti.RepresentationTheory.Quotient
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Galois extensions detected by irreducible representations

Chenevier, *On number fields with given ramification*, Lemma 4(iii)
(arXiv:math/0409141v2), reduces generation of a local algebraic closure to finite Galois
extensions admitting a faithful irreducible complex representation. The argument works
in any Galois extension with any characteristic-zero coefficient field.

* `IntermediateField.exists_le_faithful_isIrreducible_of_notMem_fixingSubgroup` detects
  an automorphism moving a finite Galois subextension already on a subfield of it.
* `IntermediateField.eq_top_of_forall_faithful_isIrreducible` gives the generation criterion.
  The intermediate field being tested need not be normal.
-/

public section

namespace IntermediateField

open AlgEquiv Representation

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]

/-- If an automorphism acts nontrivially on a finite Galois subextension `E`, it acts
nontrivially on some Galois subextension of `E` whose group admits a faithful irreducible
representation over `k`. It suffices that the order of the Galois group of `E` is nonzero
in `k`. -/
theorem exists_le_faithful_isIrreducible_of_notMem_fixingSubgroup
    (E : IntermediateField F Ω) [IsGalois F E]
    (k : Type*) [Field k] [NeZero (Nat.card Gal(E/F) : k)]
    {σ : Gal(Ω/F)} (hσ : σ ∉ E.fixingSubgroup) :
    ∃ K : IntermediateField F Ω, K ≤ E ∧ FiniteDimensional F K ∧ IsGalois F K ∧
      σ ∉ K.fixingSubgroup ∧ ∃ (n : ℕ) (ρ : Representation k Gal(K/F) (Fin n → k)),
        Function.Injective ρ ∧ ρ.IsIrreducible := by
  have : Finite Gal(E/F) :=
    TauCeti.finite_of_natCast_card_ne_zero (NeZero.ne (Nat.card Gal(E/F) : k))
  have : FiniteDimensional F E := IsGalois.finiteDimensional_of_finite F E
  rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker] at hσ
  obtain ⟨n, π, hπ, hne⟩ := TauCeti.exists_isIrreducible_apply_ne_one k hσ
  let ρ : Representation k Gal(Ω/F) (Fin n → k) := π.comp (restrictNormalHom E)
  have hρ : IsIrreducible ρ :=
    ((restrictNormalHom E).isIrreducible_comp_surjective_iff
      (restrictNormalHom_surjective Ω) π).mpr hπ
  have hle : E.fixingSubgroup ≤ ρ.ker := by
    rw [← E.restrictNormalHom_ker, ← MonoidHom.comap_ker]
    exact MonoidHom.ker_le_comap _ _
  have ho := Subgroup.isOpen_mono hle (fixingSubgroup_isOpen E)
  obtain ⟨hGal, hfin, -⟩ := exists_isGalois_fixedField_of_isOpen (MonoidHom.normal_ker ρ) ho
  refine ⟨fixedField ρ.ker, (fixedField_le_iff_fixingSubgroup_le_of_isOpen ho).mpr hle,
    hfin, hGal, ?_, ?_⟩
  · rw [fixingSubgroup_fixedField_of_isOpen ho, MonoidHom.mem_ker]
    simpa only [ρ, MonoidHom.comp_apply] using hne
  · let e := InfiniteGalois.quotientOpenNormalSubgroupEquiv
      ⟨⟨ρ.ker, ho⟩, MonoidHom.normal_ker ρ⟩
    refine ⟨n, (ρ.ofQuotient ρ.ker).comp e.symm.toMonoidHom,
      ((ρ.injective_ofQuotient_iff _).mpr rfl).comp e.symm.injective, ?_⟩
    exact (e.symm.isIrreducible_comp_equiv_iff _).mpr
      ((ρ.isIrreducible_ofQuotient_iff _).mpr hρ)

/-- **Chenevier's generation criterion.** An intermediate field containing every finite
Galois subextension whose group admits a faithful irreducible representation over a
characteristic-zero field `k` is the whole extension. -/
theorem eq_top_of_forall_faithful_isIrreducible (L : IntermediateField F Ω)
    (k : Type*) [Field k] [CharZero k]
    (h : ∀ (K : IntermediateField F Ω) [FiniteDimensional F K] [IsGalois F K]
      (n : ℕ) (ρ : Representation k Gal(K/F) (Fin n → k)),
      Function.Injective ρ → ρ.IsIrreducible → K ≤ L) :
    L = ⊤ := by
  apply fixingSubgroup_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun σ hσ ↦ Subgroup.mem_bot.mpr ?_
  refine TauCeti.eq_one_of_forall_restrictNormalHom_eq_one fun E ↦ ?_
  rw [← MonoidHom.mem_ker, E.toIntermediateField.restrictNormalHom_ker]
  by_contra hmove
  obtain ⟨K, -, hfin, hGal, hne, n, ρ, hinj, hirr⟩ :=
    E.toIntermediateField.exists_le_faithful_isIrreducible_of_notMem_fixingSubgroup k hmove
  exact hne (fixingSubgroup_antitone (h K n ρ hinj hirr) hσ)

end IntermediateField
