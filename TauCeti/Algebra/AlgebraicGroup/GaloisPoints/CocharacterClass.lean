/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Galois
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Galois points and bundled conjugacy classes of cocharacters

Let `G` be an affine group over `k` and let `L` be a commutative `k`-algebra. The group `G(L)` of
`TauCeti.GaloisPoints` acts on the cocharacters of `G_L` by conjugation. This file compares the
quotient with the bundled set `TauCeti.CocharacterClass` of conjugacy classes, which is defined with
the `L`-valued points of `G_L`. The comparison respects the actions of `Gal(L/k)`.

## Main definitions

* `TauCeti.GaloisPoints.cocharacterClassEquiv`: the comparison of the two sets of classes.

## Main results

* `TauCeti.GaloisPoints.cocharacterClassEquiv_smul`: the comparison is Galois-equivariant.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.GaloisPoints

universe u

open TauCeti.CommHopfAlgCat CocharacterClass

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L] {H : _root_.CommHopfAlgCat.{u} k}

/-- The Galois conjugate of the cocharacter `Ad(g) ∘ ν` is `Ad(σ g) ∘ σ(ν)`. -/
theorem scalarConjCocharacter_conjIso_hom_comp (σ : L ≃ₐ[k] L) (g : GaloisPoints k H L)
    (ν : baseChange (K := L) H ⟶ _root_.CommHopfAlgCat.of L (LaurentPolynomial L)) :
    scalarConjCocharacter σ ((conjIso g).hom ≫ ν) =
      (conjIso (σ • g)).hom ≫ scalarConjCocharacter σ ν := by
  rw [conjIso_def, conjIso_def, scalarConjCocharacter_innerConjugation,
    toPointsAut_standard_baseChangeEquiv]

/-- The cocharacter `Ad(g) ∘ ν` has the conjugacy class of `ν`. -/
@[simp]
theorem ofHom_conjIso_hom_comp (g : GaloisPoints k H L)
    (ν : baseChange (K := L) H ⟶ _root_.CommHopfAlgCat.of L (LaurentPolynomial L)) :
    ofHom ((conjIso g).hom ≫ ν) = ofHom ν := by
  rw [conjIso_def, ofHom_innerConjugation]

/-- The action of `G(L)` on cocharacters is composition with `Ad(g)`. -/
theorem ofHom_smul_cocharacter (g : GaloisPoints k H L)
    (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) :
    (_root_.CommHopfAlgCat.ofHom (g • ν) :
        baseChange (K := L) H ⟶ _root_.CommHopfAlgCat.of L (LaurentPolynomial L)) =
      (conjIso g).hom ≫ _root_.CommHopfAlgCat.ofHom ν := by
  apply _root_.CommHopfAlgCat.hom_ext
  rw [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom,
    _root_.CommHopfAlgCat.hom_ofHom, conjIso_def,
    _root_.CommHopfAlgCat.innerConjugationIso_hom_hom, smul_cocharacter_def,
    BialgHom.conjCocharacter_def]

variable (k L H) in
/-- The classes of cocharacters of `G_L` up to conjugation by `G(L)` are the bundled conjugacy
classes `TauCeti.CocharacterClass` of cocharacters of `G_L`. -/
noncomputable def cocharacterClassEquiv :
    MulAction.orbitRel.Quotient (GaloisPoints k H L) (L ⊗[k] H →ₐc[L] LaurentPolynomial L) ≃
      CocharacterClass (baseChange (K := L) H) :=
  Equiv.ofBijective
    (MulAction.orbitRelQuotientLift (fun ν ↦ ofHom (_root_.CommHopfAlgCat.ofHom ν)) fun g ν ↦ by
      rw [ofHom_smul_cocharacter, ofHom_conjIso_hom_comp]) <| by
    refine ⟨Quotient.ind₂ fun ν ν' h ↦ ?_, fun C ↦ CocharacterClass.induction_on C fun μ ↦
      ⟨Quotient.mk _ μ.hom, MulAction.orbitRelQuotientLift_mk _⟩⟩
    rw [MulAction.orbitRelQuotientLift_mk, MulAction.orbitRelQuotientLift_mk] at h
    obtain ⟨g, hg⟩ := ofHom_eq_ofHom_iff.mp h
    obtain ⟨g, rfl⟩ := (baseChangeEquiv k L H).surjective g
    have h' := ofHom_smul_cocharacter g ν
    rw [conjIso_def, ← _root_.CommHopfAlgCat.smul_hom_def, hg] at h'
    exact MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.mpr
      ⟨g, congrArg _root_.CommHopfAlgCat.Hom.hom h'⟩

@[simp]
theorem cocharacterClassEquiv_mk (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L) :
    cocharacterClassEquiv k L H (Quotient.mk _ ν) = ofHom (_root_.CommHopfAlgCat.ofHom ν) :=
  MulAction.orbitRelQuotientLift_mk ν

@[simp]
theorem cocharacterClassEquiv_symm_ofHom
    (ν : baseChange (K := L) H ⟶ _root_.CommHopfAlgCat.of L (LaurentPolynomial L)) :
    (cocharacterClassEquiv k L H).symm (ofHom ν) = Quotient.mk _ ν.hom := by
  rw [Equiv.symm_apply_eq, cocharacterClassEquiv_mk, _root_.CommHopfAlgCat.ofHom_hom]

/-- The comparison of the two sets of classes respects the actions of `Gal(L/k)`. -/
@[simp]
theorem cocharacterClassEquiv_smul (σ : L ≃ₐ[k] L)
    (q : MulAction.orbitRel.Quotient (GaloisPoints k H L)
      (L ⊗[k] H →ₐc[L] LaurentPolynomial L)) :
    cocharacterClassEquiv k L H (σ • q) = σ • cocharacterClassEquiv k L H q := by
  induction q using Quotient.inductionOn with
  | h ν =>
    rw [smul_quotientMk_cocharacter, cocharacterClassEquiv_mk, cocharacterClassEquiv_mk,
      smul_ofHom]
    exact congrArg _ (_root_.CommHopfAlgCat.hom_ext (scalarConjCocharacter_hom σ _).symm)

end TauCeti.GaloisPoints
