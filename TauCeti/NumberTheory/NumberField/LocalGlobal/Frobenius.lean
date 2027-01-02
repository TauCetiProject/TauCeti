/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.ResidueCorrespondence
public import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup

/-!
# Frobenius under the decomposition-group equivalence

Let `L/K` be a Galois extension of number fields, and let `w` be a finite place of `L` above a
finite place `v` of `K`. The decomposition-group equivalence identifies the stabilizer of `w`
with the Galois group of the completed extension `L_w/K_v`. This file proves that the
identification respects reduction to residue fields. Consequently it carries an arithmetic
Frobenius at `w` to the Frobenius automorphism of an unramified local extension.

The residue compatibility is stated pointwise through the canonical equivalences
`R ⧸ v ≃ 𝓀[K_v]` and `S ⧸ w ≃ 𝓀[L_w]`. This avoids choosing a second algebra structure on either
residue extension.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.residueFieldEquivAdicCompletion_stabilizerHom`: reduction
  intertwines the global decomposition action with the action on the completed residue field.
* `IsDedekindDomain.HeightOneSpectrum.isArithFrobAt_iff_decompositionHom_smul_residueField_eq_pow`:
  the arithmetic Frobenius elements at `w`, which may be ramified, are the elements of the
  decomposition group that act on the residue field of `L_w` as Frobenius.
* `IsDedekindDomain.HeightOneSpectrum.decompositionHom_eq_frobeniusAlgEquiv`: a global
  arithmetic Frobenius maps to the local Frobenius.

## References

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Chapter II, §9.
-/

public section
noncomputable section

open IsDedekindDomain Module NumberField
open scoped NumberField Pointwise AdicCompletionExtension ValuativeRel

namespace IsDedekindDomain.HeightOneSpectrum

local notation "𝒪" => _root_.NumberField.RingOfIntegers

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

/-- **The global and local residue actions agree.** Under the canonical identification of the
residue field of `w` with the residue field of `L_w`, the action of an element of the global
decomposition group is the residue action of its continuous extension to `L_w`. -/
theorem residueFieldEquivAdicCompletion_stabilizerHom
    (v : HeightOneSpectrum (𝒪 K)) (w : HeightOneSpectrum (𝒪 L))
    [w.asIdeal.LiesOver v.asIdeal]
    (σ : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal) (x : (𝒪 L) ⧸ w.asIdeal) :
    w.residueFieldEquivAdicCompletion (K := L)
        (Ideal.Quotient.stabilizerHom w.asIdeal (w.asIdeal.under (𝒪 K)) (L ≃ₐ[K] L) σ x) =
      MulSemiringAction.toAlgAut
          (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L)
          𝓀[v.adicCompletion K] 𝓀[w.adicCompletion L] (decompositionHom v w σ)
        (w.residueFieldEquivAdicCompletion (K := L) x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.stabilizerHom_apply,
    residueFieldEquivAdicCompletion_apply_mk,
    TauCeti.residueField_toAlgAut_apply,
    AlgEquiv.residueFieldEquiv_apply,
    residueFieldEquivAdicCompletion_apply_mk]
  rw [← IsLocalRing.ResidueField.residue_smul]
  apply congrArg (IsLocalRing.residue _)
  apply Subtype.ext
  -- The residue construction hides the completed field map under two integer-ring subtypes;
  -- expose that map before using the defining property of `decompositionHom`.
  change algebraMap (𝒪 L) (w.adicCompletion L) (σ • x) =
    decompositionHom v w σ (algebraMap (𝒪 L) (w.adicCompletion L) x)
  rw [IsScalarTower.algebraMap_apply (𝒪 L) L (w.adicCompletion L)]
  rw [IsScalarTower.algebraMap_apply (𝒪 L) L (w.adicCompletion L)]
  rw [decompositionHom_algebraMap]
  exact congrArg (algebraMap L (w.adicCompletion L))
    (NumberField.algebraMap_smul_eq_apply (σ : L ≃ₐ[K] L) x)

/-- **Frobenius elements in terms of the completion.** Let `w` be a place of `L` above `v`, possibly
ramified. An element of the decomposition group of `w` is an arithmetic Frobenius at `w` exactly if
its continuous extension to `L_w` acts on the residue field of `L_w` by `x ↦ x ^ q`, where `q` is
the cardinality of the residue field of `K_v`. -/
theorem isArithFrobAt_iff_decompositionHom_smul_residueField_eq_pow
    (v : HeightOneSpectrum (𝒪 K)) (w : HeightOneSpectrum (𝒪 L))
    [w.asIdeal.LiesOver v.asIdeal] (σ : MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal) :
    IsArithFrobAt (𝒪 K) (σ : L ≃ₐ[K] L) w.asIdeal ↔
      ∀ x : 𝓀[w.adicCompletion L],
        decompositionHom v w σ • x = x ^ Nat.card 𝓀[v.adicCompletion K] := by
  have hq : Nat.card 𝓀[v.adicCompletion K] = Nat.card (𝒪 K ⧸ w.asIdeal.under (𝒪 K)) :=
    Nat.card_congr (((Ideal.quotEquivOfEq Ideal.LiesOver.over.symm).trans
      (v.residueFieldEquivAdicCompletion (K := K))).toEquiv).symm
  rw [hq, (w.residueFieldEquivAdicCompletion (K := L)).surjective.forall,
    Ideal.Quotient.mk_surjective.forall]
  refine forall_congr' fun x ↦ ?_
  have h := residueFieldEquivAdicCompletion_stabilizerHom v w σ (Ideal.Quotient.mk _ x)
  rw [MulSemiringAction.toAlgAut_apply, MulSemiringAction.toAlgEquiv_apply] at h
  rw [← h, ← map_pow, EmbeddingLike.apply_eq_iff_eq, Ideal.Quotient.stabilizerHom_apply, ← map_pow,
    Ideal.Quotient.eq]
  -- `IsArithFrobAt` is this congruence by definition; Mathlib has no lemma that unfolds it.
  rfl

/-- **The decomposition-group map carries global arithmetic Frobenius to local Frobenius.**
If the completed extension `L_w/K_v` is Galois and unramified, the continuous extension to `L_w`
of an arithmetic Frobenius at `w` is its canonical Frobenius automorphism. -/
theorem decompositionHom_eq_frobeniusAlgEquiv
    (v : HeightOneSpectrum (𝒪 K)) (w : HeightOneSpectrum (𝒪 L))
    [w.asIdeal.LiesOver v.asIdeal]
    [IsGalois (v.adicCompletion K) (w.adicCompletion L)]
    [TauCeti.IsUnramified (v.adicCompletion K) (w.adicCompletion L)] {σ : L ≃ₐ[K] L}
    (hσ : IsArithFrobAt (𝒪 K) σ w.asIdeal) :
    decompositionHom v w ⟨σ, hσ.mem_stabilizer⟩ =
      TauCeti.frobeniusAlgEquiv (K := v.adicCompletion K) (L := w.adicCompletion L) := by
  refine (TauCeti.residueFieldAutEquiv
    (K := v.adicCompletion K) (L := w.adicCompletion L)).injective (AlgEquiv.ext fun x ↦ ?_)
  simp only [TauCeti.residueFieldAutEquiv_apply, MulSemiringAction.toAlgAut_apply,
    MulSemiringAction.toAlgEquiv_apply, TauCeti.frobeniusAlgEquiv_smul_residueField,
    (isArithFrobAt_iff_decompositionHom_smul_residueField_eq_pow v w
      ⟨σ, hσ.mem_stabilizer⟩).1 hσ]

end IsDedekindDomain.HeightOneSpectrum
