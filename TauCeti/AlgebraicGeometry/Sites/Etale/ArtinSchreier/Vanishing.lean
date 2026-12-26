/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import TauCeti.AlgebraicGeometry.Frobenius.Basic
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
public import TauCeti.AlgebraicGeometry.Sites.Etale.ArtinSchreier.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence

/-!
# Artin–Schreier vanishing on affine schemes

Let `p` be prime. On an affine scheme where `p` vanishes in global sections, étale
cohomology with constant `ℤ/pℤ` coefficients vanishes in degrees at least two.

Whenever `p` vanishes in global sections, the Artin–Schreier boundary has kernel
the image of `x ↦ x ^ p - x`, even without affineness.
On an affine scheme this boundary is surjective and identifies the additive quotient
by that image with the first cohomology group.

See The Stacks Project Authors, *The Stacks Project, Étale Cohomology*,
Theorem 59.22.4 (03P2) and Lemma 59.63.1 (0A3K), p. 97 of the chapter.
-/

public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

/-- Artin–Schreier vanishing for constant prime-field coefficients on an affine scheme
in degrees at least two, provided the prime vanishes in the ring of global sections. -/
theorem Etale.artinSchreier_vanishing_of_natCast_eq_zero (p : ℕ) [Fact p.Prime]
    (X : Scheme.{u}) [IsAffine X]
    (hp : (p : Γ(X, ⊤)) = 0) (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton ((artinSchreierConstant X p).H q) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [← artinSchreierComplex_X₁ X p hp]
  apply Sheaf.H.subsingleton_X₁ (artinSchreier_sequence X p hp)
    (n + 1) (n + 2) rfl
  · rw [artinSchreierComplex_X₃]
    infer_instance
  · rw [artinSchreierComplex_X₂]
    infer_instance

/-- On an affine scheme whose global sections have prime characteristic `p`,
étale cohomology with constant `ℤ/pℤ` coefficients vanishes in degrees at least two. -/
theorem Etale.artinSchreier_vanishing (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) [IsAffine X]
    [CharP Γ(X, ⊤) p] (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton ((artinSchreierConstant X p).H q) :=
  Etale.artinSchreier_vanishing_of_natCast_eq_zero p X (CharP.cast_eq_zero _ _) q hq

open Sheaf

variable (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) (hp : (p : Γ(X, ⊤)) = 0)

/-- In degree zero the second map of the Artin–Schreier complex acts on global
functions by `a ↦ a ^ p - a`. -/
@[simp]
lemma gaEtaleHZeroEquiv_map_artinSchreierHom (x : (GaEtale X).H 0) :
    gaEtaleHZeroEquiv X (H.map (artinSchreierHom X p hp) 0 x) =
      gaEtaleHZeroEquiv X x ^ p - gaEtaleHZeroEquiv X x := by
  rw [gaEtaleHZeroEquiv_def]
  -- Naturality is stated in the sheaf fibre, identified here with global functions.
  exact (H.equiv₀_naturality (Etale.mkIdTerminal X) (artinSchreierHom X p hp) x).symm.trans
    (artinSchreierHom_app_apply X p hp _ _)

variable {R : Type*} [CommRing R] (e : Γ(X, ⊤) ≃+* R)

/-- The Artin–Schreier connecting homomorphism in coordinates identifying the global
sections with `R`, for a prime `p` vanishing on `X`. -/
def Etale.artinSchreierBoundary : R →+ (artinSchreierConstant X p).H 1 :=
  (H.δ (artinSchreier_sequence X p hp) 0 1 rfl).comp
    ((gaEtaleHZeroEquiv X).trans e.toAddEquiv).symm.toAddMonoidHom

@[simp]
lemma Etale.artinSchreierBoundary_apply (r : R) :
    Etale.artinSchreierBoundary p X hp e r =
      H.δ (artinSchreier_sequence X p hp) 0 1 rfl ((gaEtaleHZeroEquiv X).symm (e.symm r)) := by
  simp [Etale.artinSchreierBoundary]

/-- When the prime `p` vanishes on `X`, the kernel of the Artin–Schreier boundary
is the image of `r ↦ r ^ p - r` in the chosen coordinates. -/
lemma Etale.exact_artinSchreierBoundary :
    Function.Exact ((TauCeti.powRingHom R p (by simpa using congr(e $hp)) : R →+ R) -
      AddMonoidHom.id R) (Etale.artinSchreierBoundary p X hp e) := by
  let b := (gaEtaleHZeroEquiv X).trans e.toAddEquiv
  refine Function.Exact.of_ladder_addEquiv_of_exact b b (AddEquiv.refl _)
    (f₁₂ := H.map (artinSchreierComplex X p hp).g 0) ?_ ?_
    (H.exact_map_δ (artinSchreier_sequence X p hp) 0 1 rfl)
  all_goals
    ext x
    simp [b]

variable [IsAffine X]

/-- On an affine scheme where the prime `p` vanishes, every degree-one class
comes from the Artin–Schreier boundary. -/
lemma Etale.artinSchreierBoundary_surjective :
    Function.Surjective (Etale.artinSchreierBoundary p X hp e) :=
  (H.δ_surjective _ 0 1 rfl (subsingleton_H_gaEtale_succ_of_isAffine X 0)).comp
    ((gaEtaleHZeroEquiv X).trans e.toAddEquiv).symm.surjective

/-- For an affine scheme where the prime `p` vanishes, degree one is the additive
quotient of its coordinate ring by the image of `r ↦ r ^ p - r`. -/
def Etale.artinSchreierH1Equiv :
    (artinSchreierConstant X p).H 1 ≃+
      R ⧸ ((TauCeti.powRingHom R p (by simpa using congr(e $hp)) : R →+ R) -
        AddMonoidHom.id R).range :=
  (QuotientAddGroup.liftEquiv _ (Etale.artinSchreierBoundary_surjective p X hp e)
    (Etale.exact_artinSchreierBoundary p X hp e).addMonoidHom_ker_eq.symm).symm

/-- A representative gives the connecting class of the corresponding global section. -/
@[simp]
lemma Etale.artinSchreierH1Equiv_symm_mk (r : R) :
    (Etale.artinSchreierH1Equiv p X hp e).symm (QuotientAddGroup.mk r) =
      H.δ (artinSchreier_sequence X p hp) 0 1 rfl ((gaEtaleHZeroEquiv X).symm (e.symm r)) := by
  rw [Etale.artinSchreierH1Equiv, AddEquiv.symm_symm, QuotientAddGroup.liftEquiv_mk,
    Etale.artinSchreierBoundary_apply]

/-- The connecting class of any degree-zero section maps to its additive residue class. -/
@[simp↓]
lemma Etale.artinSchreierH1Equiv_apply_δ (x : (GaEtale X).H 0) :
    Etale.artinSchreierH1Equiv p X hp e (H.δ (artinSchreier_sequence X p hp) 0 1 rfl x) =
      QuotientAddGroup.mk (e (gaEtaleHZeroEquiv X x)) := by
  rw [← AddEquiv.eq_symm_apply, Etale.artinSchreierH1Equiv_symm_mk,
    RingEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

-- Simplify before boundary evaluation expands the argument, since the rule for δ
-- also needs to run before simp descends into the connecting class.
@[simp↓]
lemma Etale.artinSchreierH1Equiv_apply_artinSchreierBoundary (r : R) :
    Etale.artinSchreierH1Equiv p X hp e (Etale.artinSchreierBoundary p X hp e r) =
      QuotientAddGroup.mk r := by
  rw [Etale.artinSchreierBoundary_apply, Etale.artinSchreierH1Equiv_apply_δ,
    AddEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

variable (K : Type u) [CommRing K] [CharP K p]

/-- The Artin–Schreier quotient computes degree one on spectra of rings of characteristic `p`. -/
def Etale.artinSchreierH1EquivSpec :
    (artinSchreierConstant (Spec (.of K)) p).H 1 ≃+
      K ⧸ ((_root_.frobenius K p : K →+ K) - AddMonoidHom.id K).range :=
  (Etale.artinSchreierH1Equiv p _ (natCast_spec_eq_zero (.of K)) (ΓSpecRingEquiv K)).trans
    (QuotientAddGroup.quotientAddEquivOfEq (by rw [TauCeti.powRingHom_eq_frobenius]))

/-- The spectrum equivalence uses the canonical coordinates on global sections
and identifies the power map there with Frobenius. -/
lemma Etale.artinSchreierH1EquivSpec_def :
    Etale.artinSchreierH1EquivSpec p K =
      (Etale.artinSchreierH1Equiv p _ (natCast_spec_eq_zero (.of K)) (ΓSpecRingEquiv K)).trans
        (QuotientAddGroup.quotientAddEquivOfEq (by rw [TauCeti.powRingHom_eq_frobenius])) :=
  (rfl)

/-- On a spectrum, the connecting class of a degree-zero section maps to the class
of the corresponding ring element. -/
@[simp↓]
lemma Etale.artinSchreierH1EquivSpec_apply_δ (x : (GaEtale (Spec (.of K))).H 0) :
    Etale.artinSchreierH1EquivSpec p K
      (H.δ (artinSchreier_sequence (Spec (.of K)) p (natCast_spec_eq_zero (.of K))) 0 1 rfl x) =
      QuotientAddGroup.mk ((ΓSpecIso (.of K)).hom (gaEtaleHZeroEquiv (Spec (.of K)) x)) := by
  rw [Etale.artinSchreierH1EquivSpec_def, AddEquiv.trans_apply,
    Etale.artinSchreierH1Equiv_apply_δ, QuotientAddGroup.quotientAddEquivOfEq_mk,
    ΓSpecRingEquiv_apply]

/-- On a spectrum, the inverse sends a ring element modulo Frobenius minus the identity
to its Artin–Schreier connecting class. -/
@[simp]
lemma Etale.artinSchreierH1EquivSpec_symm_mk (r : K) :
    (Etale.artinSchreierH1EquivSpec p K).symm (QuotientAddGroup.mk r) =
      H.δ (artinSchreier_sequence (Spec (.of K)) p (natCast_spec_eq_zero (.of K))) 0 1 rfl
        ((gaEtaleHZeroEquiv (Spec (.of K))).symm ((ΓSpecIso (.of K)).inv r)) := by
  rw [AddEquiv.symm_apply_eq, Etale.artinSchreierH1EquivSpec_apply_δ,
    AddEquiv.apply_symm_apply, Iso.inv_hom_id_apply]

end AlgebraicGeometry.Scheme
