/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Algebra.Azumaya.Matrix
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import TauCeti.Algebra.Azumaya.BaseChange
import TauCeti.RingTheory.Finiteness.Descent
import TauCeti.RingTheory.Flat.Descent

/-!
# Descent of the Azumaya property

An algebra `A` over a commutative ring `R` is Azumaya as soon as its base changes along a finite
family of flat `R`-algebras `Bᵢ` whose spectra jointly cover `Spec R` are Azumaya: finite
presentation, flatness, faithfulness and bijectivity of `A ⊗[R] Aᵐᵒᵖ → End_R(A)` all descend. Since
étale maps are open and `Spec R` is quasi-compact, it follows that an algebra which is a matrix
algebra of positive size étale-locally on `Spec R` is Azumaya. This is the converse of the étale
splitting `IsAzumaya.exists_etale_algEquiv_matrix_of_rankAtStalk_eq`.

## Main results

* `IsAzumaya.of_baseChange_pi`: descent along a finite family with faithfully flat product.
* `IsAzumaya.of_baseChange`: descent along one faithfully flat algebra, and
  `TauCeti.Brauer.isAzumaya_baseChange_iff`.
* `IsAzumaya.of_forall_exists_etale`: the Azumaya property is étale-local on the base.

## References

* A. Grothendieck, *Le groupe de Brauer I : algèbres d'Azumaya et interprétations diverses*,
  Séminaire Bourbaki 290, 1964/65, Théorème 5.1, p. 210.
-/

public section

open scoped TensorProduct

universe u v w

namespace IsAzumaya

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- **The Azumaya property descends along an fpqc covering family.** If `R → ∏ Bᵢ` is faithfully
flat for a finite family of commutative `R`-algebras `Bᵢ`, and each `Bᵢ ⊗[R] A` is Azumaya over
`Bᵢ`, then `A` is Azumaya over `R`. -/
theorem of_baseChange_pi {ι : Type*} [Finite ι] (B : ι → Type w) [∀ i, CommRing (B i)]
    [∀ i, Algebra R (B i)] [Module.FaithfullyFlat R (∀ i, B i)]
    [h : ∀ i, IsAzumaya (B i) (B i ⊗[R] A)] : IsAzumaya R A := by
  have : Module.FinitePresentation R A :=
    .of_finitePresentation_tensorProduct_of_faithfullyFlat_pi (B := B) fun i ↦
      Module.finitePresentation_of_projective _ _
  have : Module.Flat R A := .of_flat_tensorProduct_of_faithfullyFlat_pi (B := B) fun i ↦
    inferInstance
  have : Module.Projective R A := Module.Flat.projective_of_finitePresentation
  refine { eq_of_smul_eq_smul := fun {r s} hrs ↦ ?_, bij := ?_ }
  · -- The scalar `r` is determined by its action on each `Bᵢ ⊗ A`.
    refine FaithfulSMul.algebraMap_injective R (∀ i, B i) (funext fun i ↦ ?_)
    refine FaithfulSMul.eq_of_smul_eq_smul (α := B i ⊗[R] A) fun x ↦ ?_
    induction x with
    | tmul b a =>
      simp only [Pi.algebraMap_apply, algebraMap_smul]
      rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, hrs a]
    | add x y hx hy => rw [smul_add, smul_add, hx, hy]
  · refine LinearMap.bijective_of_lTensor_of_faithfullyFlat_pi (B := B)
      (AlgHom.mulLeftRight R A).toLinearMap fun i ↦ ?_
    have hb : Function.Bijective ((LinearMap.isBaseChange_baseChangeHom R (B i) A A).equiv ∘
        (AlgHom.mulLeftRight R A).toLinearMap.baseChange (B i)) := by
      rw [← LinearEquiv.coe_toLinearMap, ← LinearMap.coe_comp,
        ← TauCeti.Brauer.mulLeftRight_comp_mulLeftRightBaseChangeEquiv]
      exact (h i).bij.comp (TauCeti.Brauer.mulLeftRightBaseChangeEquiv R A (B i)).bijective
    exact ((LinearEquiv.bijective _).of_comp_iff' _).mp hb

/-- **The Azumaya property descends along faithfully flat maps.** -/
theorem of_baseChange (B : Type w) [CommRing B] [Algebra R B] [Module.FaithfullyFlat R B]
    [IsAzumaya B (B ⊗[R] A)] : IsAzumaya R A :=
  have : Module.FaithfullyFlat R (Unit → B) :=
    .of_linearEquiv R B (LinearEquiv.funUnique Unit R B)
  of_baseChange_pi fun _ : Unit ↦ B

/-- **The Azumaya property is étale-local on the base.** If every prime of `R` lies in the image of
`Spec B` for some étale `R`-algebra `B` such that `B ⊗[R] A` is Azumaya over `B`, then `A` is
Azumaya over `R`. -/
theorem of_forall_exists_etale
    (h : ∀ p : PrimeSpectrum R, ∃ (B : Type w) (_ : CommRing B) (_ : Algebra R B),
      Algebra.Etale R B ∧ p ∈ Set.range (PrimeSpectrum.comap (algebraMap R B)) ∧
        IsAzumaya B (B ⊗[R] A)) : IsAzumaya R A := by
  choose B _ _ _ hp _ using h
  have hopen (p : PrimeSpectrum R) :
      IsOpen (Set.range (PrimeSpectrum.comap (algebraMap R (B p)))) :=
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen
    fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hp p⟩
  have : Module.FaithfullyFlat R (∀ p : t, B p) := .of_comap_surjective fun p ↦ by
    obtain ⟨q, hq, x, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
    exact ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun p : t ↦ B p) ⟨q, hq⟩) x, hx⟩
  exact of_baseChange_pi fun p : t ↦ B p

end IsAzumaya

namespace TauCeti.Brauer

/-- The Azumaya property may be checked after a faithfully flat base change. -/
theorem isAzumaya_baseChange_iff (R : Type u) (A : Type v) (S : Type w) [CommRing R] [Ring A]
    [Algebra R A] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] :
    IsAzumaya S (S ⊗[R] A) ↔ IsAzumaya R A :=
  ⟨fun _ ↦ .of_baseChange S, fun _ ↦ inferInstance⟩

end TauCeti.Brauer
