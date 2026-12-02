/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial

import TauCeti.LinearAlgebra.Eigenspace.Eventual
import TauCeti.NumberTheory.NumberField.CMField.ResidueField

/-!
# Split Hecke isotypic spaces for the finite adelic unitary group

For a CM field `E` and a representation `ρ` of `G_f = U(1_n)(𝔸_f)` on an `A`-module `W`,
`Representation.splitEigenformsAt ρ w t` collects vectors spherical at `w` with split Hecke
eigenvalues `t` when `w` is split, and `Representation.splitIsotypicSpace ρ t` collects vectors
lying in `ρ.splitEigenformsAt w (t w)` at cofinitely many finite places `w`.

## Main definitions and results
* `Representation.splitEigenformsAt`, `Representation.mem_splitEigenformsAt_iff`,
  `Representation.splitIsotypicSpace`, `Representation.mem_splitIsotypicSpace_iff`,
  `Representation.splitIsotypicSpace_congr`: local split eigenspaces and eventual isotypic spaces.
* `Representation.apply_mem_splitIsotypicSpace_of_mem_supportedOn`,
  `Representation.apply_mem_splitIsotypicSpace_of_mem_adjoin`,
  `Representation.isSplitHeckeEigenform_of_mem_splitIsotypicSpace`,
  `Representation.exists_splitIsotypicSpace_of_isSphericalOff`,
  `Representation.iSupIndep_splitIsotypicSpace`: local stability, eigenforms, and independence.

## Attribution
Adapted from `New.Patching.eigenformsAt`, `New.Patching.Isotypic`, and their API in
`src/Lib/GaloisRep/Main/AllRanks.lean` of https://github.com/lsernau/grh-lean
(commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Polynomial Filter TauCeti
  TauCeti.finiteAdelicUnitaryGroup
namespace Representation
section CommRing
variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {A W : Type*} [CommRing A] [AddCommMonoid W] [Module A W]
  {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}

/-- Vectors that, if `w` is split, are spherical at `w` with split Hecke eigenvalues `t`. -/
def splitEigenformsAt (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (w : HeightOneSpectrum (𝓞 E)) (t : Fin (n + 1) → A) : Submodule A W :=
  ⨅ hw : w.conjPlace ≠ w, ρ.splitSphericalVectors w hw ⊓
    ⨅ j : Fin (n + 1), (ρ.splitHeckeOperator w hw j).eqLocus (t j • LinearMap.id)
/-- Membership in `splitEigenformsAt`. -/
@[grind =]
theorem mem_splitEigenformsAt_iff {w : HeightOneSpectrum (𝓞 E)} {t : Fin (n + 1) → A} {v : W} :
    v ∈ ρ.splitEigenformsAt w t ↔ ∀ hw : w.conjPlace ≠ w, v ∈ ρ.splitSphericalVectors w hw ∧
      ∀ j : Fin (n + 1), ρ.splitHeckeOperator w hw j v = t j • v := by
  simp only [splitEigenformsAt, Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_eqLocus,
    LinearMap.smul_apply, LinearMap.id_apply]
/-- Vectors lying in `ρ.splitEigenformsAt w (t w)` at cofinitely many finite places `w`. -/
def splitIsotypicSpace (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W)
    (t : HeightOneSpectrum (𝓞 E) → Fin (n + 1) → A) : Submodule A W where
  carrier := {v | ∀ᶠ w : HeightOneSpectrum (𝓞 E) in cofinite, v ∈ ρ.splitEigenformsAt w (t w)}
  zero_mem' := by simp
  add_mem' hu hv := by
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    exact (hu.and hv).mono fun w h ↦ (ρ.splitEigenformsAt w (t w)).add_mem h.left h.right
  smul_mem' c _ hv := by
    simp only [Set.mem_ofPred_eq] at hv ⊢
    exact hv.mono fun w h ↦ (ρ.splitEigenformsAt w (t w)).smul_mem c h
/-- Membership in `splitIsotypicSpace`. -/
@[grind =]
theorem mem_splitIsotypicSpace_iff {t : HeightOneSpectrum (𝓞 E) → Fin (n + 1) → A} {v : W} :
    v ∈ ρ.splitIsotypicSpace t ↔ ∀ᶠ w : HeightOneSpectrum (𝓞 E) in cofinite,
      v ∈ ρ.splitEigenformsAt w (t w) := by simp [splitIsotypicSpace]

/-- Systems agreeing at cofinitely many split places define the same split isotypic space. -/
theorem splitIsotypicSpace_congr {t t' : HeightOneSpectrum (𝓞 E) → Fin (n + 1) → A}
    (ht : ∀ᶠ w : HeightOneSpectrum (𝓞 E) in cofinite, w.conjPlace ≠ w → t w = t' w) :
    ρ.splitIsotypicSpace t = ρ.splitIsotypicSpace t' :=
  Submodule.ext fun _ ↦ eventually_congr (ht.mono fun _ hw ↦ by
    simp only [mem_splitEigenformsAt_iff]; exact forall_congr' fun h ↦ by rw [hw h])

/-- Elements of `G_f` supported on a finite set of places preserve every split isotypic space. -/
theorem apply_mem_splitIsotypicSpace_of_mem_supportedOn
    {t : HeightOneSpectrum (𝓞 E) → Fin (n + 1) → A} {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : S.Finite) {g : finiteAdelicUnitaryGroup E (Fin n)} (hg : g ∈ supportedOn E (Fin n) S)
    {v : W} (hv : v ∈ ρ.splitIsotypicSpace t) : ρ g v ∈ ρ.splitIsotypicSpace t := by
  have hfin := hS.union (hS.preimage
    (Function.Involutive.injective HeightOneSpectrum.conjPlace_conjPlace).injOn)
  refine mem_splitIsotypicSpace_iff.mpr ?_
  filter_upwards [hfin.compl_mem_cofinite, mem_splitIsotypicSpace_iff.mp hv] with w hw hvw
  have hg' : g ∈ supportedOn E (Fin n) ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))ᶜ :=
    supportedOn_mono (by rintro u hu (rfl | rfl) <;> exact hw (by simp [hu])) hg
  refine mem_splitEigenformsAt_iff.mpr fun hsplit ↦ ?_
  obtain ⟨h_sph, h_eig⟩ := mem_splitEigenformsAt_iff.mp hvw hsplit
  refine ⟨?_, fun j ↦ by rw [← splitHeckeOperator_apply_comm hsplit hg' j v, h_eig j, map_smul]⟩
  rw [mem_splitSphericalVectors_iff_mem_weightSpace, mem_weightSpace] at h_sph ⊢
  exact fun k ↦ by simpa [MonoidHom.comp_apply] using
    (apply_ofSplitPlace_comm hsplit hg' k.val v).symm.trans (congrArg (ρ g) (h_sph k))

/-- Operators generated by finitely supported translations preserve every split isotypic space. -/
theorem apply_mem_splitIsotypicSpace_of_mem_adjoin {R : Type*} [CommSemiring R] [Algebra R A]
    [Module R W] [IsScalarTower R A W] {t : HeightOneSpectrum (𝓞 E) → Fin (n + 1) → A}
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite) {a : Module.End A W}
    (ha : a ∈ Algebra.adjoin R (ρ '' (supportedOn E (Fin n) S : Set _))) {v : W}
    (hv : v ∈ ρ.splitIsotypicSpace t) : a v ∈ ρ.splitIsotypicSpace t := by
  induction ha using Algebra.adjoin_induction generalizing v with
  | mem _ hx => rcases hx with ⟨g, hg, rfl⟩
                exact apply_mem_splitIsotypicSpace_of_mem_supportedOn hS hg hv
  | algebraMap r => simpa [Algebra.algebraMap_eq_smul_one, algebraMap_smul] using
                      (ρ.splitIsotypicSpace t).smul_mem (algebraMap R A r) hv
  | add _ _ _ _ hx hy => exact (ρ.splitIsotypicSpace t).add_mem (hx hv) (hy hv)
  | mul _ _ _ _ hx hy => exact hx (hy hv)

/-- Every nonzero vector in `splitIsotypicSpace ρ t` is a split Hecke eigenform. -/
theorem isSplitHeckeEigenform_of_mem_splitIsotypicSpace
    {t : HeightOneSpectrum (𝓞 E) → Fin (n + 1) → A} {v : W} (hv : v ∈ ρ.splitIsotypicSpace t)
    (hv0 : v ≠ 0) :
    ρ.IsSplitHeckeEigenform v
      (fun w ↦ glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : A) (t w)) := by
  obtain ⟨y, hy⟩ := IsCMField.exists_ringOfIntegersComplexConj_ne (K := E)
  let d := IsCMField.ringOfIntegersComplexConj E y - y
  have hfin : {w : HeightOneSpectrum (𝓞 E) | d ∈ w.asIdeal}.Finite := by
    simpa only [← Ideal.dvd_span_singleton] using
      Ideal.finite_factors (by simpa [d, sub_eq_zero] using hy : Ideal.span {d} ≠ 0)
  refine isSplitHeckeEigenform_iff.mpr ⟨hv0, ?_⟩
  filter_upwards [mem_splitIsotypicSpace_iff.mp hv, hfin.compl_mem_cofinite] with w hvw hw hq
  have hsplit : w.conjPlace ≠ w := fun heq ↦ by
    have hsq := IsCMField.natCard_quotient_eq_sq w.asIdeal
      (HeightOneSpectrum.map_asIdeal_of_conjPlace_eq heq) ⟨y, hw⟩
    exact (Nat.prime_mul_iff.mp (by rwa [hsq, sq] at hq)).elim
      (fun h ↦ h.left.ne_one h.right) (fun h ↦ h.left.ne_one h.right)
  exact ⟨hsplit, let ⟨h₁, h₂⟩ := mem_splitEigenformsAt_iff.mp hvw hsplit;
    hasSplitHeckePolynomialAt_glnHeckePolynomial h₁ h₂⟩

/-- A vector spherical off a finite set `S` lies in a split isotypic space matching `P` outside
`S ∪ conj(S)`. -/
theorem exists_splitIsotypicSpace_of_isSphericalOff {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : S.Finite) {v : W} {P : HeightOneSpectrum (𝓞 E) → A[X]} (hv : ρ.IsSphericalOff S v P) :
    ∃ t : HeightOneSpectrum (𝓞 E) → Fin (n + 1) → A, v ∈ ρ.splitIsotypicSpace t ∧
      ∀ w : HeightOneSpectrum (𝓞 E), w.conjPlace ≠ w → w ∉ S → w.conjPlace ∉ S →
        P w = glnHeckePolynomial n (Nat.card (𝓞 E ⧸ w.asIdeal) : A) (t w) := by
  classical
  let t (w : HeightOneSpectrum (𝓞 E)) : Fin (n + 1) → A :=
    if h : w.conjPlace ≠ w ∧ w ∉ S ∧ w.conjPlace ∉ S then
      (hv.hasSplitHeckePolynomialAt h.left h.right.left h.right.right).exists_eigenvalues.choose
    else 0
  refine ⟨t, mem_splitIsotypicSpace_iff.mpr ?_, fun w hw hwS hwcS ↦ by simpa [t, hw, hwS, hwcS]
    using (hv.hasSplitHeckePolynomialAt hw hwS hwcS).exists_eigenvalues.choose_spec.left⟩
  filter_upwards [(hS.union (hS.preimage
    (Function.Involutive.injective conjPlace_conjPlace).injOn)).compl_mem_cofinite] with w hw
  obtain ⟨hwS, hwcS⟩ : w ∉ S ∧ w.conjPlace ∉ S := ⟨fun h ↦ hw (.inl h), fun h ↦ hw (.inr h)⟩
  exact mem_splitEigenformsAt_iff.mpr fun hsplit ↦
    ⟨(hv.hasSplitHeckePolynomialAt hsplit hwS hwcS).mem_splitSphericalVectors, fun j ↦ by
      simpa [t, hsplit, hwS, hwcS] using
        (hv.hasSplitHeckePolynomialAt hsplit hwS hwcS).exists_eigenvalues.choose_spec.right j⟩

end CommRing
section Domain
variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {A W κ : Type*} [CommRing A] [IsDomain A] [AddCommGroup W] [Module A W]
  [Module.IsTorsionFree A W] {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}

/-- Over a domain acting torsion-freely, distinct split Hecke isotypic spaces are independent. -/
theorem iSupIndep_splitIsotypicSpace {t : κ → HeightOneSpectrum (𝓞 E) → Fin (n + 1) → A}
    (ht : Function.Injective fun a ↦ ρ.splitIsotypicSpace (t a)) :
    iSupIndep fun a ↦ ρ.splitIsotypicSpace (t a) := by
  have hind : iSupIndep fun a ↦ Filter.eventualEigenspace cofinite
      (fun (w : {w : HeightOneSpectrum (𝓞 E) // w.conjPlace ≠ w}) (j : Fin (n + 1)) ↦
        ρ.splitHeckeOperator w.val w.property j) (fun w ↦ t a w.val) := by
    refine Filter.iSupIndep_eventualEigenspace fun a b hab hnot ↦ hab (ht (splitIsotypicSpace_congr
      ((hnot.image Subtype.val).subset fun w hw ↦ ?_)))
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_imp] at hw
    exact ⟨⟨w, hw.left⟩, fun h ↦ hw.right (funext fun j ↦ by by_contra hj; exact h ⟨j, hj⟩), rfl⟩
  refine hind.mono fun a v hv ↦ Filter.mem_eventualEigenspace.mpr
    (Filter.Eventually.mono (Subtype.val_injective.tendsto_cofinite
      (mem_splitIsotypicSpace_iff.mp hv)) fun _ h ↦ (mem_splitEigenformsAt_iff.mp h _).right)
end Domain
end Representation
