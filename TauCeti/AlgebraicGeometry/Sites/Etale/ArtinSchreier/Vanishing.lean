/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import TauCeti.Algebra.CharP.Basic
public import TauCeti.AlgebraicGeometry.Sites.Etale.Affine.AdditiveGroup
public import TauCeti.AlgebraicGeometry.Sites.Etale.ArtinSchreier.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence

/-!
# Artin–Schreier vanishing on affine schemes

On any scheme in characteristic `p` with `p` prime, the Artin–Schreier boundary
has kernel the image of Frobenius minus the identity. For an affine scheme in
characteristic `p`, cohomology with constant prime-field coefficients
vanishes in degrees at least two. In degree one the Artin–Schreier boundary identifies
the quotient by Frobenius minus the identity with the cohomology group.
See Stacks Project, Theorem 59.22.4 (03P2) and Lemma 59.63.1 (0A3K).
-/

public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

/-- Artin–Schreier vanishing for constant prime-field coefficients on an affine scheme
where the prime vanishes in the ring of global sections. -/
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

/-- On an affine scheme of characteristic `p`, étale cohomology with constant
`ℤ/pℤ` coefficients vanishes in degrees at least two. -/
theorem Etale.artinSchreier_vanishing (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) [IsAffine X]
    [CharP Γ(X, ⊤) p] (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton ((artinSchreierConstant X p).H q) :=
  Etale.artinSchreier_vanishing_of_natCast_eq_zero p X (CharP.cast_eq_zero _ _) q hq

variable (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) [IsAffine X]
  {R : Type*} [CommRing R] [CharP R p] (e : Γ(X, ⊤) ≃+* R)

open Sheaf

omit [IsAffine X] in
/-- In global-section coordinates, the kernel of the Artin–Schreier boundary
is the image of Frobenius minus the identity. -/
lemma Etale.exact_artinSchreier_boundary :
    Function.Exact ((frobenius R p : R →+ R) - AddMonoidHom.id R)
      ((H.δ (artinSchreier_sequence X p
        (e.toRingHom.natCast_eq_zero_of_injective e.injective p)) 0 1 rfl).comp
        ((H.equiv₀ (GaEtale X) (Etale.mkIdTerminal X)).trans
          e.toAddEquiv).symm.toAddMonoidHom) := by
  have hp := e.toRingHom.natCast_eq_zero_of_injective e.injective p
  let a : (GaEtale X).H 0 ≃+ Γ(X, ⊤) := H.equiv₀ _ (Etale.mkIdTerminal X)
  let b := a.trans e.toAddEquiv
  have hex := H.exact_map_δ (artinSchreier_sequence X p hp) 0 1 rfl
  rw [artinSchreierComplex_g] at hex
  refine Function.Exact.of_ladder_addEquiv_of_exact b b (AddEquiv.refl _)
    (f₁₂ := H.map (artinSchreierHom X p hp) 0) ?_ ?_ hex
  · ext x
    have h : a (H.map (artinSchreierHom X p hp) 0 x) = (a x) ^ p - a x :=
      (H.equiv₀_naturality (Etale.mkIdTerminal X) (artinSchreierHom X p hp) x).symm.trans
        (artinSchreierHom_app_apply X p hp _ _)
    simp [b, h, frobenius_def]
  · ext x
    exact congrArg (H.δ (artinSchreier_sequence X p hp) 0 1 rfl) (b.symm_apply_apply x)

/-- Over an affine scheme in characteristic `p`, degree one is the additive quotient
of the coordinate ring by the image of Frobenius minus the identity. -/
def Etale.artinSchreierH1Equiv :
    (artinSchreierConstant X p).H 1 ≃+
      R ⧸ ((frobenius R p : R →+ R) - AddMonoidHom.id R).range :=
  let hp := e.toRingHom.natCast_eq_zero_of_injective e.injective p
  let b := (H.equiv₀ (GaEtale X) (Etale.mkIdTerminal X)).trans e.toAddEquiv
  -- Give the boundary its constant-sheaf target here, so taking the inverse below
  -- uses the same cohomology group on both sides of the quotient equivalence.
  let d : R →+ (artinSchreierConstant X p).H 1 :=
    (H.δ (artinSchreier_sequence X p hp) 0 1 rfl).comp b.symm.toAddMonoidHom
  (QuotientAddGroup.liftEquiv _ (φ := d)
    ((H.δ_surjective (artinSchreier_sequence X p hp) 0 1 rfl
      (by rw [artinSchreierComplex_X₂]; exact subsingleton_gaEtale_H X 0)).comp b.symm.surjective)
    (Etale.exact_artinSchreier_boundary p X e).addMonoidHom_ker_eq.symm).symm

/-- The connecting class of a global section maps to its Artin–Schreier residue class. -/
@[simp]
lemma Etale.artinSchreierH1Equiv_apply_δ (r : R) :
    Etale.artinSchreierH1Equiv p X e
      (H.δ (artinSchreier_sequence X p
        (e.toRingHom.natCast_eq_zero_of_injective e.injective p)) 0 1 rfl
        ((H.equiv₀ (GaEtale X) (Etale.mkIdTerminal X)).symm (e.symm r))) =
      QuotientAddGroup.mk r := by
  dsimp only [Etale.artinSchreierH1Equiv]
  refine (AddEquiv.symm_apply_eq _).mpr ?_
  symm
  refine (QuotientAddGroup.liftEquiv_mk _ _ _ r).trans ?_
  -- The lift applies the boundary after the inverse change of coordinates on H⁰.
  exact congrArg (H.δ (artinSchreier_sequence X p
      (e.toRingHom.natCast_eq_zero_of_injective e.injective p)) 0 1 rfl)
    (AddEquiv.symm_trans_apply
      (H.equiv₀ (GaEtale X) (Etale.mkIdTerminal X) : _ ≃+ Γ(X, ⊤)) e.toAddEquiv r)

/-- A representative gives the connecting class of the corresponding global section. -/
@[simp]
lemma Etale.artinSchreierH1Equiv_symm_mk (r : R) :
    (Etale.artinSchreierH1Equiv p X e).symm (QuotientAddGroup.mk r) =
      H.δ (artinSchreier_sequence X p
        (e.toRingHom.natCast_eq_zero_of_injective e.injective p)) 0 1 rfl
        ((H.equiv₀ (GaEtale X) (Etale.mkIdTerminal X)).symm (e.symm r)) :=
  (AddEquiv.symm_apply_eq _).mpr (Etale.artinSchreierH1Equiv_apply_δ p X e r).symm

variable (K : Type u) [CommRing K] [CharP K p]

/-- The Artin–Schreier quotient computes degree one on spectra of rings of characteristic `p`. -/
def Etale.artinSchreierH1EquivSpec :
    (artinSchreierConstant (Spec (.of K)) p).H 1 ≃+
      K ⧸ ((frobenius K p : K →+ K) - AddMonoidHom.id K).range :=
  Etale.artinSchreierH1Equiv p _ (ΓSpecIso (.of K)).commRingCatIsoToRingEquiv

/-- On a spectrum, a connecting class maps to the residue class of the ring element. -/
@[simp↓]
lemma Etale.artinSchreierH1EquivSpec_apply_δ (r : K) :
    Etale.artinSchreierH1EquivSpec p K
      (H.δ (artinSchreier_sequence (Spec (.of K)) p
        ((ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toRingHom.natCast_eq_zero_of_injective
          (ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.injective p)) 0 1 rfl
        ((H.equiv₀ (GaEtale (Spec (.of K))) (Etale.mkIdTerminal _)).symm
          ((ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm r))) =
      QuotientAddGroup.mk r :=
  Etale.artinSchreierH1Equiv_apply_δ p _ _ r

/-- On a spectrum, the inverse sends a ring element modulo Frobenius minus the identity
to its Artin–Schreier connecting class. -/
@[simp]
lemma Etale.artinSchreierH1EquivSpec_symm_mk (r : K) :
    (Etale.artinSchreierH1EquivSpec p K).symm (QuotientAddGroup.mk r) =
      H.δ (artinSchreier_sequence (Spec (.of K)) p
        ((ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toRingHom.natCast_eq_zero_of_injective
          (ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.injective p)) 0 1 rfl
        ((H.equiv₀ (GaEtale (Spec (.of K))) (Etale.mkIdTerminal _)).symm
          ((ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm r)) :=
  Etale.artinSchreierH1Equiv_symm_mk p _ _ r

end AlgebraicGeometry.Scheme
