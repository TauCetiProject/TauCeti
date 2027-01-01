/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.BaseChange
public import TauCeti.RepresentationTheory.PeriodRing.FixedBasis
public import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Action

/-!
# The de Rham condition over the completed algebraic closure of ℚₚ

For a finite extension K of ℚₚ, a ℚₚ-embedding of K in the algebraic closure
of ℚₚ, extended to algebraic closures, induces a homomorphism
j : Gal(AlgebraicClosure K / K) → Gal(PadicAlgCl p / ℚₚ). Pull back the canonical Galois
action on Fontaine's period field through j.

We use surjectivity of the comparison map over ℚₚ. This means exactly
that the fixed vectors of the diagonal action span over the period field,
or equivalently that there is a fixed basis. In particular there is no
need to identify the full field of constants of the action of j.

For coefficients in a commutative ℚₚ-algebra E, first restrict scalars to ℚₚ.
A nontrivial free extension of E preserves and reflects the test.

For a representation of Gal(PadicAlgCl p / K), pulled back along the restriction to
Gal(PadicAlgCl p / ℚₚ), the test is surjectivity of the comparison map for the Galois action of
Gal(PadicAlgCl p / K) on B_dR (`Representation.isDeRham_restrictScalarsHom_iff`).

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994).
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations
  and Galois representations*, §2.4 (arXiv:1009.0785).
-/

public section

noncomputable section

open TauCeti Module
open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime] {Γ : Type*} [Monoid Γ]
  (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))

local notation "B" => BDeRham 𝓞_ℂ_[p] p

namespace Representation

variable {V W : Type*} [AddCommGroup V] [Module ℚ_[p] V] [AddCommGroup W] [Module ℚ_[p] W]
  (ρ : Representation ℚ_[p] Γ V)

/-- A representation is de Rham relative to `j` if the comparison map
B_dR ⊗[ℚₚ] (B_dR ⊗[ℚₚ] V)^Γ → B_dR ⊗[ℚₚ] V is surjective. The monoid Γ
acts on B_dR through `j`. Neither continuity nor finite dimension is assumed. -/
def IsDeRham : Prop :=
  letI := MulSemiringAction.compHom B j
  letI : SMulCommClass Γ ℚ_[p] B := SMul.comp.smulCommClass j
  Function.Surjective (ρ.periodComparison B ℚ_[p])

/-- For the Galois action pulled back along `j`, the de Rham condition is
surjectivity of the period comparison map over ℚₚ. -/
theorem isDeRham_def :
    letI := MulSemiringAction.compHom B j
    letI : SMulCommClass Γ ℚ_[p] B := SMul.comp.smulCommClass j
    ρ.IsDeRham p j ↔ Function.Surjective (ρ.periodComparison B ℚ_[p]) :=
  Iff.rfl

/-- A representation is de Rham iff the fixed vectors of the diagonal action
span B_dR ⊗[ℚₚ] V over B_dR. -/
theorem isDeRham_iff_span_eq_top :
    letI := MulSemiringAction.compHom B j
    letI : SMulCommClass Γ ℚ_[p] B := SMul.comp.smulCommClass j
    ρ.IsDeRham p j ↔
      Submodule.span B {x : B ⊗[ℚ_[p]] V | ∀ g, ρ.periodAction B g x = x} = ⊤ := by
  let := MulSemiringAction.compHom B j
  have : SMulCommClass Γ ℚ_[p] B := SMul.comp.smulCommClass j
  have h : (ρ.periodInvariants B ℚ_[p] : Set (B ⊗[ℚ_[p]] V)) =
      {x | ∀ g, ρ.periodAction B g x = x} := by
    ext x
    exact ρ.mem_periodInvariants_iff
  rw [IsDeRham, periodComparison_surjective_iff_span_eq_top, h]

/-- A representation is de Rham if and only if it admits a basis over B_dR
of vectors fixed by the diagonal action. -/
theorem isDeRham_iff_exists_basis :
    letI := MulSemiringAction.compHom B j
    letI : SMulCommClass Γ ℚ_[p] B := SMul.comp.smulCommClass j
    ρ.IsDeRham p j ↔ ∃ (s : Set (B ⊗[ℚ_[p]] V)) (b : Basis s B (B ⊗[ℚ_[p]] V)),
      ∀ i g, ρ.periodAction B g (b i) = b i := by
  let := MulSemiringAction.compHom B j
  have : SMulCommClass Γ ℚ_[p] B := SMul.comp.smulCommClass j
  rw [IsDeRham, periodComparison_surjective_iff_exists_basis_of_isField ρ
    (bDeRham_isField p ℂ_[p] 𝓞_ℂ_[p])]
  simp only [mem_periodInvariants_iff]

/-- The trivial representation on any ℚₚ-vector space is de Rham. -/
@[simp]
theorem isDeRham_trivial : (trivial ℚ_[p] Γ V).IsDeRham p j := by
  let := MulSemiringAction.compHom B j
  have : SMulCommClass Γ ℚ_[p] B := SMul.comp.smulCommClass j
  exact periodComparison_surjective_trivial _ _

variable {ρ} {σ : Representation ℚ_[p] Γ W}

variable {p} in
/-- Passing to an isomorphic representation preserves the de Rham condition. -/
theorem Equiv.isDeRham_iff (e : ρ.Equiv σ) (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) :
    ρ.IsDeRham p j ↔ σ.IsDeRham p j := by
  let := MulSemiringAction.compHom B j
  have : SMulCommClass Γ ℚ_[p] B := SMul.comp.smulCommClass j
  exact periodComparison_surjective_iff_of_equiv B ℚ_[p] e

/-- A nontrivial free extension of coefficients, in particular a field extension,
preserves and reflects the de Rham condition. -/
@[simp]
theorem isDeRham_baseChange_iff {E : Type*} [CommRing E] [Algebra ℚ_[p] E]
    [Module E V] [IsScalarTower ℚ_[p] E V] (E' : Type*) [Ring E'] [Nontrivial E']
    [Algebra ℚ_[p] E'] [Algebra E E'] [Module.Free E E'] [IsScalarTower ℚ_[p] E E']
    (τ : Representation E Γ V) :
    ((τ.baseChange E').restrictScalars ℚ_[p]).IsDeRham p j ↔
      (τ.restrictScalars ℚ_[p]).IsDeRham p j := by
  let := MulSemiringAction.compHom B j
  have : SMulCommClass Γ ℚ_[p] B := SMul.comp.smulCommClass j
  exact periodComparison_baseChange_surjective_iff (F := ℚ_[p]) (S := E') B ℚ_[p] τ

/-- **The de Rham condition for representations of `G_K`.** A representation of
`Gal(PadicAlgCl p / K)` is de Rham through the restriction to `Gal(PadicAlgCl p / ℚ_p)` if and only
if its comparison map over `ℚ_p` is surjective for the Galois action of `Gal(PadicAlgCl p / K)`
on `B_dR`: restricting scalars does not change the action. -/
theorem isDeRham_restrictScalarsHom_iff {K : Type*} [Field K] [Algebra ℚ_[p] K]
    [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
    (τ : Representation ℚ_[p] (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) V) :
    τ.IsDeRham p (AlgEquiv.restrictScalarsHom ℚ_[p]) ↔
      Function.Surjective (τ.periodComparison B ℚ_[p]) := by
  let j : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
    AlgEquiv.restrictScalarsHom ℚ_[p]
  -- The action pulled back along `j` is the action of `Gal(PadicAlgCl p / K)` on `B_dR`.
  have h (g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (x : B ⊗[ℚ_[p]] V) :
      (letI := MulSemiringAction.compHom B j
       letI : SMulCommClass _ ℚ_[p] B := SMul.comp.smulCommClass j
       τ.periodAction B g x) = τ.periodAction B g x := by
    have hA : (letI := MulSemiringAction.compHom B j
        letI : SMulCommClass _ ℚ_[p] B := SMul.comp.smulCommClass j
        MulSemiringAction.toAlgHom ℚ_[p] B g) = MulSemiringAction.toAlgHom ℚ_[p] B g :=
      AlgHom.ext fun b ↦ PadicComplexInt.restrictScalars_smul_bDeRham g b
    refine Eq.trans ?_ (hA ▸ (periodAction_apply τ g x).symm)
    let := MulSemiringAction.compHom B j
    have : SMulCommClass _ ℚ_[p] B := SMul.comp.smulCommClass j
    exact periodAction_apply τ g x
  rw [isDeRham_iff_span_eq_top, periodComparison_surjective_iff_span_eq_top]
  refine Eq.congr_left (congrArg (Submodule.span B) (Set.ext fun x ↦ ?_))
  rw [SetLike.mem_coe, mem_periodInvariants_iff, Set.mem_ofPred_eq]
  exact forall_congr' fun g ↦ by rw [h]

end Representation
