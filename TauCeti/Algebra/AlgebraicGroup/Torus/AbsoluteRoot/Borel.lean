/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange

/-!
# The absolute Galois group preserves the positive roots of a Borel subgroup

Let `G` be a reductive group over a field `k` of characteristic zero, `B` a Borel subgroup of `G`
defined over `k`, and `T` a torus in `B` which is a maximal torus over the algebraic closure. The
positive absolute roots are the nonzero characters of `T` over the algebraic closure which are
weights of `T` on the Lie algebra of `B`. This file proves that they are cut out by a linear form on
the character lattice which vanishes on no absolute root, and that the absolute Galois group
permutes them (`TauCeti.HopfIdeal.IsBorel.exists_forall_pos_smul_iff`).

For the first claim, `B` over the algebraic closure is the dynamic parabolic subgroup `P(ψ)` of a
regular cocharacter `ψ` of `T`, so its roots are those with `⟨α, ψ⟩ > 0`. The second holds
because the weights of `T` on the Lie algebra of `B` are defined by the homomorphism `T → B`, which
is defined over `k`.

Hopf ideals reverse inclusion: `B ≤ T` says that the Borel subgroup contains the torus.

## Main results

* `TauCeti.HopfIdeal.IsBorel.exists_forall_pos_smul_iff`: a linear form on the characters, nonzero
  on the absolute roots, whose set of positive absolute roots is stable under the Galois group.

## References

* F. Bruhat and J. Tits, *Groupes réductifs sur un corps local II*, 4.1.2.
* J. S. Milne, *Algebraic Groups* (2017), §21.d.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {B T : HopfIdeal k H.obj}
  {hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H T)}

/-- The restriction of functions on `B` to `T` over the algebraic closure, in terms of characters,
computed on the quotient of the coordinate algebra of `G` over the algebraic closure. -/
private theorem liftBialgHom_characterRestriction_mkQuotient (hBT : B ≤ T)
    {I : HopfIdeal (AlgebraicClosure k) (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)}
    (hI : CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) B = I)
    (hspan : Submodule.span (AlgebraicClosure k) (Set.range (GroupLike.val (R := AlgebraicClosure k)
      (A := AlgebraicClosure k ⊗[k] CommHopfAlgCat.quotient H.obj T))) = ⊤)
    (hle : I.toIdeal ≤ RingHom.ker ((CommHopfAlgCat.mkQuotient H.obj T).hom.characterRestriction
      hspan).toAlgHom.toRingHom) :
    ∃ e : (_ ⧸ I.toIdeal) ≃ₐc[AlgebraicClosure k]
        AlgebraicClosure k ⊗[k] CommHopfAlgCat.quotient H.obj B,
      Bialgebra.Quotient.liftBialgHom I.toIdeal
        ((CommHopfAlgCat.mkQuotient H.obj T).hom.characterRestriction hspan) hle =
      ((CommHopfAlgCat.quotientMapOfLe H.obj hBT).hom.characterRestriction hspan).comp
        e.toBialgHom := by
  subst hI
  refine ⟨CommHopfAlgCat.ofIso (CommHopfAlgCat.quotientBaseChangeIso B), BialgHom.ext fun x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hcomp : (CommHopfAlgCat.mkQuotient H.obj T).hom =
      (CommHopfAlgCat.quotientMapOfLe H.obj hBT).hom.comp
        (CommHopfAlgCat.mkQuotient H.obj B).hom := by
    rw [CommHopfAlgCat.hom_mkQuotient, CommHopfAlgCat.hom_mkQuotient, CommHopfAlgCat.hom_ofHom,
      Bialgebra.Quotient.factorBialgHom_comp_mkBialgHom]
  rw [Bialgebra.Quotient.liftBialgHom_mk, hcomp, BialgHom.characterRestriction_comp,
    BialgHom.comp_apply, BialgHom.comp_apply, BialgEquiv.coe_toBialgHom]
  refine congrArg _ ?_
  have h := CommHopfAlgCat.quotientBaseChangeIso_hom_apply (K := AlgebraicClosure k) B x
  rw [CommHopfAlgCat.hom_baseChangeMap] at h
  exact h.symm

/-- Over the algebraic closure, the absolute roots which are weights of `T` on the Lie algebra of
`B` are those on which some linear form, vanishing on no absolute root, is positive. -/
private theorem exists_forall_mem_weights_iff [CharZero k] (hH : reductiveCommHopfAlgProperty k H)
    (hB : IsBorel k H.obj B) (hBT : B ≤ T)
    (hTmax : IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T)) :
    ∃ ψ : CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj T) →+ ℤ,
      (∀ χ ∈ T.absoluteRoots hT, ψ χ ≠ 0) ∧ ∀ χ ∈ T.absoluteRoots hT,
        χ.toMul ∈ Derivation.nontrivialAdjointWeights
          ((CommHopfAlgCat.quotientMapOfLe H.obj hBT).hom.characterRestriction
            (K := AlgebraicClosure k)
            (hT.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top) ↔ 0 < ψ χ := by
  let hspan := (hT.multiplicativeType k _).span_groupLike_algebraicClosure_eq_top
  have hπ := BialgHom.characterRestriction_surjective hspan
    (CommHopfAlgCat.mkQuotient_surjective H.obj T)
  obtain ⟨ψ, hψ, hP⟩ :=
    ((isBorel_iff_isBorelOverAlgClosed_baseChange k H.obj B).mp
      hB).exists_eq_parabolicDefiningHopfIdeal_of_surjective
        (hH.baseChange (K := AlgebraicClosure k)) hπ hTmax (by
          ext x
          rw [mem_kerOfSurjective, CommHopfAlgCat.mem_baseChangeHopfIdeal_iff,
            CommHopfAlgCat.hom_baseChangeMap, BialgHom.characterRestriction_eq_iff, map_zero])
        (CommHopfAlgCat.baseChangeHopfIdeal_mono hBT)
  have hweight (χ) : χ ∈ Derivation.nontrivialAdjointWeights
      ((CommHopfAlgCat.quotientMapOfLe H.obj hBT).hom.characterRestriction hspan) ↔
      χ ∈ Derivation.nontrivialAdjointWeights
        ((CommHopfAlgCat.mkQuotient H.obj T).hom.characterRestriction hspan) ∧
          0 ≤ DiagonalizableGroup.pairing χ ψ := by
    obtain ⟨e, he⟩ := liftBialgHom_characterRestriction_mkQuotient hBT hP hspan
      (BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_ker _ ψ)
    rw [← BialgHom.mem_nontrivialAdjointWeights_liftBialgHom_parabolicDefiningHopfIdeal_iff, he,
      Derivation.nontrivialAdjointWeights_comp_bialgEquiv]
  refine ⟨MonoidHom.toAdditiveLeft ψ, fun χ hχ ↦ ?_, fun χ hχ ↦ ?_⟩
  · have := hψ _ ((T.mem_absoluteRoots_iff hT).mp hχ)
    rwa [DiagonalizableGroup.pairing_def] at this
  · have hχ := (T.mem_absoluteRoots_iff hT).mp hχ
    have := hψ _ hχ
    rw [hweight, and_iff_right hχ]
    rw [DiagonalizableGroup.pairing_def] at this ⊢
    exact ⟨fun h ↦ lt_of_le_of_ne h this.symm, le_of_lt⟩

/-- **The absolute Galois group preserves the positive roots of a Borel subgroup over `k`.** Let `B`
be a Borel subgroup over `k` of a reductive group in characteristic zero, containing the torus `T`,
which is maximal over the algebraic closure. Then there is a linear form `ψ` on the characters of
`T` over the algebraic closure which vanishes on no absolute root, and such that the Galois group
permutes the absolute roots `α` with `ψ α > 0`. The form constructed in the proof is positive
exactly on the roots of `T` in `B`. -/
theorem IsBorel.exists_forall_pos_smul_iff [CharZero k] (hB : IsBorel k H.obj B)
    (hH : reductiveCommHopfAlgProperty k H) (hBT : B ≤ T)
    (hTmax : IsMaximalTorus (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) T)) :
    ∃ ψ : CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj T) →+ ℤ,
      (∀ χ ∈ T.absoluteRoots hT, ψ χ ≠ 0) ∧ ∀ (σ : Field.absoluteGaloisGroup k),
        ∀ χ ∈ T.absoluteRoots hT, 0 < ψ (σ • χ) ↔ 0 < ψ χ := by
  obtain ⟨ψ, hψ, h⟩ := exists_forall_mem_weights_iff (hT := hT) hH hB hBT hTmax
  refine ⟨ψ, hψ, fun σ χ hχ ↦ ?_⟩
  rw [← h _ hχ, ← h _ ((T.smul_mem_absoluteRoots_iff hT σ).mpr hχ), CommHopfAlgCat.toMul_smul,
    ← Field.absoluteGaloisGroup.toAlgEquiv.symm_apply_apply σ,
    AlgEquiv.absoluteGaloisGroup_toAlgEquiv_symm_smul_groupLike]
  exact BialgHom.smul_mem_nontrivialAdjointWeights_iff _ _ _ _

end TauCeti.HopfIdeal
