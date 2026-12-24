/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.BaseChange
public import TauCeti.RingTheory.Perfectoid.BDeRham.AlgebraicClosure
import TauCeti.RepresentationTheory.PeriodRing.Filter.Basis

/-!
# The de Rham condition over the completed algebraic closure of ℚₚ

For a finite extension of ℚₚ, use a label to realize its absolute Galois
group in the absolute Galois group of ℚₚ. Pull back the canonical action
on Fontaine's period field through this map j. The definition makes sense
for any such homomorphism, and imposes no continuity condition by itself.

We use surjectivity of the comparison map over ℚₚ. This means exactly
that the fixed vectors of the diagonal action span over the period field,
or equivalently that there is a fixed basis. In particular there is no
need to identify the full field of constants of the action of j.

For a representation over a coefficient field E first restrict scalars
to ℚₚ. Enlarging E preserves and reflects the test.

See GaloisParametersForLAlgebraicRepresentations §5.1.
-/

public section

noncomputable section

open TauCeti Module
open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime] {Γ : Type*} [Monoid Γ]
  (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))

local notation "B" => BDeRham 𝓞_ℂ_[p] p
local notation "B₀" => BDeRhamPlus 𝓞_ℂ_[p] p

namespace PadicAlgCl

/-- The scalar structure from ℚₚ through its algebraic closure and B_dR⁺. -/
abbrev deRhamAlgebra : Algebra ℚ_[p] B :=
  ((algebraMap B₀ B).comp ((toBDeRhamPlus p).comp (algebraMap ℚ_[p] (PadicAlgCl p)))).toAlgebra

attribute [local instance] deRhamAlgebra

theorem algebraMap_bDeRham_apply (x : ℚ_[p]) :
    algebraMap ℚ_[p] B x =
      algebraMap B₀ B (toBDeRhamPlus p (algebraMap ℚ_[p] (PadicAlgCl p) x)) := rfl

/-- The canonical Galois action on the period field fixes the rational scalars. -/
@[simp]
theorem smul_algebraMap_bDeRham (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : ℚ_[p]) :
    σ • algebraMap ℚ_[p] B x = algebraMap ℚ_[p] B x := by
  rw [algebraMap_bDeRham_apply, BDeRham.smul_algebraMap_eq_algebraMap_smul,
    smul_toBDeRhamPlus, AlgEquiv.commutes]

/-- The action on B_dR pulled back through j is ℚₚ-linear. -/
theorem smulCommClass_bDeRham :
    letI := MulSemiringAction.compHom B j
    SMulCommClass Γ ℚ_[p] B := by
  let := MulSemiringAction.compHom B j
  constructor
  intro g a x
  change j g • (a • x) = a • (j g • x)
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul', smul_algebraMap_bDeRham]

end PadicAlgCl

namespace Representation

attribute [local instance] PadicAlgCl.deRhamAlgebra

variable {V W : Type*} [AddCommGroup V] [Module ℚ_[p] V] [AddCommGroup W] [Module ℚ_[p] W]
  (ρ : Representation ℚ_[p] Γ V)

/-- The de Rham condition for the action of Γ on B_dR through j. For
coefficients in a finite extension of ℚₚ use the restriction of scalars
to ℚₚ. -/
def IsDeRham : Prop :=
  letI := MulSemiringAction.compHom B j
  letI := PadicAlgCl.smulCommClass_bDeRham p j
  Function.Surjective (ρ.periodComparison B ℚ_[p])

theorem isDeRham_iff_span :
    letI := MulSemiringAction.compHom B j
    letI := PadicAlgCl.smulCommClass_bDeRham p j
    ρ.IsDeRham p j ↔
      Submodule.span B {x : B ⊗[ℚ_[p]] V | ∀ g, ρ.periodAction B g x = x} = ⊤ := by
  let := MulSemiringAction.compHom B j
  have := PadicAlgCl.smulCommClass_bDeRham p j
  have h : (ρ.periodInvariants B ℚ_[p] : Set (B ⊗[ℚ_[p]] V)) =
      {x | ∀ g, ρ.periodAction B g x = x} := by
    ext x
    exact ρ.mem_periodInvariants_iff
  rw [IsDeRham, periodComparison_surjective_iff_span_eq_top, h]

/-- A representation is de Rham if and only if it admits a basis over B_dR
of vectors fixed by the diagonal action. -/
theorem isDeRham_iff_exists_basis :
    letI := MulSemiringAction.compHom B j
    letI := PadicAlgCl.smulCommClass_bDeRham p j
    ρ.IsDeRham p j ↔ ∃ (s : Set (B ⊗[ℚ_[p]] V)) (b : Basis s B (B ⊗[ℚ_[p]] V)),
      ∀ i g, ρ.periodAction B g (b i) = b i := by
  let := MulSemiringAction.compHom B j
  have := PadicAlgCl.smulCommClass_bDeRham p j
  let := (bDeRham_isField p ℂ_[p] 𝓞_ℂ_[p]).toField
  rw [IsDeRham, ← periodComparisonFilter_surjective_top_iff,
    periodComparisonFilter_surjective_iff_exists_basis ρ ⊤
      (fun _ _ hc _ ↦ (isUnit_iff_ne_zero.mpr hc).dvd)]
  simp only [periodInvariantsFilter_top, mem_periodInvariants_iff]

theorem isDeRham_trivial : (trivial ℚ_[p] Γ V).IsDeRham p j := by
  let := MulSemiringAction.compHom B j
  have := PadicAlgCl.smulCommClass_bDeRham p j
  exact periodComparison_surjective_trivial _ _

variable {ρ} {σ : Representation ℚ_[p] Γ W}

/-- Passing to an isomorphic representation preserves the de Rham condition. -/
theorem isDeRham_equiv_iff (e : ρ.Equiv σ) : ρ.IsDeRham p j ↔ σ.IsDeRham p j := by
  let := MulSemiringAction.compHom B j
  have := PadicAlgCl.smulCommClass_bDeRham p j
  exact ⟨periodComparison_surjective_of_surjective B ℚ_[p] e.toLinearEquiv.toLinearMap
      e.toIntertwiningMap.isIntertwining e.toLinearEquiv.surjective,
    periodComparison_surjective_of_surjective B ℚ_[p] e.symm.toLinearEquiv.toLinearMap
      e.symm.toIntertwiningMap.isIntertwining e.symm.toLinearEquiv.surjective⟩

/-- Extending the coefficient field preserves and reflects the condition. -/
theorem isDeRham_baseChange_iff {E : Type*} [Field E] [Algebra ℚ_[p] E]
    [Module E V] [IsScalarTower ℚ_[p] E V] (E' : Type*) [Field E'] [Algebra ℚ_[p] E']
    [Algebra E E'] [IsScalarTower ℚ_[p] E E'] (τ : Representation E Γ V) :
    ((τ.baseChange E').restrictScalars ℚ_[p]).IsDeRham p j ↔
      (τ.restrictScalars ℚ_[p]).IsDeRham p j := by
  let := MulSemiringAction.compHom B j
  have := PadicAlgCl.smulCommClass_bDeRham p j
  exact periodComparison_baseChange_surjective_iff (F := ℚ_[p]) (S := E') B ℚ_[p] τ

end Representation
