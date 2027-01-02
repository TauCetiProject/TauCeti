/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Weight.Period
public import TauCeti.RepresentationTheory.OfGL
public import TauCeti.RepresentationTheory.PeriodRing.Labelled.Basic
import TauCeti.LinearAlgebra.Matrix.BaseChange
import TauCeti.RepresentationTheory.BaseChange.OfGL
import TauCeti.RepresentationTheory.PeriodRing.Labelled.BaseChange

/-!
# Labelled Hodge–Tate spaces over the completed algebraic closure of ℚₚ

The embedding of a local Galois group into the absolute Galois group of
ℚₚ supplies its action on ℂₚ. The E-algebra structure on ℂₚ specifies
the coefficient label. A Galois element may move the label. Take the
eigenspace in the tensor product over ℚₚ, project to the chosen factor,
then take the ℂₚ-span.

For a matrix representation, use the given basis to regard the resulting
subspaces as subspaces of the same coordinate space as the weights of a
cocharacter. A single change of basis transports all these subspaces.

We give the cyclotomic character Hodge–Tate weight +1, as in Buzzard–Gee, §2.4.
Thus a vector of weight m becomes invariant after twisting by −m. In the de Rham
filtration this corresponds to degree −m.
-/

public section

noncomputable section

open TauCeti TauCeti.GaloisRep TensorProduct
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Monoid Γ]

namespace Representation

variable {E : Type*} [CommSemiring E] [Algebra ℚ_[p] E] [Algebra E ℂ_[p]]
  [IsScalarTower ℚ_[p] E ℂ_[p]] {V : Type*} [AddCommMonoid V] [Module ℚ_[p] V]
  [Module E V] [IsScalarTower ℚ_[p] E V] (ρ : Representation E Γ V)
  (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))

/-- The labelled Hodge–Tate subspace of weight m. We use HT(χ_cyc) = +1.
Take χ_cyc^m eigenvectors before projection, equivalently invariants after
twisting by −m. The filtration index is −m. -/
def labeledHodgeTateSpace (m : ℤ) : Submodule ℂ_[p] (ℂ_[p] ⊗[E] V) :=
  letI := MulSemiringAction.compHom ℂ_[p] j
  letI := SMul.comp.smulCommClass (α := ℂ_[p]) (β := ℚ_[p]) j
  ρ.labeledPeriodSpace ℂ_[p] ((Units.coeHom ℚ_[p]).comp
    ((padicIntUnitsInclusion p).toMonoidHom.comp (cyclotomicCharacterComp j) ^ m))

/-- Project the common eigenspace for the full group before taking the span.
A condition only near the identity would give a different source space. -/
theorem labeledHodgeTateSpace_eq_span_image (m : ℤ) :
    ρ.labeledHodgeTateSpace j m = Submodule.span ℂ_[p]
      (mapOfCompatibleSMul E ℚ_[p] ℂ_[p] ℂ_[p] V ''
        (j.cyclotomicWeightSpace (ρ.restrictScalars ℚ_[p]) m :
          Set (ℂ_[p] ⊗[ℚ_[p]] V))) := by
  rw [labeledHodgeTateSpace, labeledPeriodSpace_def, j.cyclotomicWeightSpace_def]

/-- The invariant description uses the opposite twist, even at a nontrivial label. -/
theorem labeledHodgeTateSpace_eq_span_periodInvariants (m : ℤ) :
    letI := MulSemiringAction.compHom ℂ_[p] j
    letI := SMul.comp.smulCommClass (α := ℂ_[p]) (β := ℚ_[p]) j
    ρ.labeledHodgeTateSpace j m = Submodule.span ℂ_[p]
      (mapOfCompatibleSMul E ℚ_[p] ℂ_[p] ℂ_[p] V ''
        (((ρ.restrictScalars ℚ_[p]).charTwist
          ((padicIntUnitsInclusion p).toMonoidHom.comp (cyclotomicCharacterComp j) ^
            (-m))).periodInvariants ℂ_[p] ℚ_[p] :
            Set (ℂ_[p] ⊗[ℚ_[p]] V))) := by
  let χ := (padicIntUnitsInclusion p).toMonoidHom.comp (cyclotomicCharacterComp j)
  rw [labeledHodgeTateSpace, labeledPeriodSpace_eq_span_periodInvariants_charTwist_inv,
    zpow_neg χ m]

/-- A scalar action through χ_cyc^m contributes the whole space at weight m. -/
theorem labeledHodgeTateSpace_eq_top_of_scalar (m : ℤ)
    (h : ∀ g v, ρ g v =
      ((padicIntUnitsInclusion p (cyclotomicCharacterComp j g) ^ m : ℚ_[p]ˣ) : ℚ_[p]) • v) :
    ρ.labeledHodgeTateSpace j m = ⊤ := by
  let := MulSemiringAction.compHom ℂ_[p] j
  have := SMul.comp.smulCommClass (α := ℂ_[p]) (β := ℚ_[p]) j
  exact ρ.labeledPeriodSpace_eq_top_of_scalar ℂ_[p]
    ((Units.coeHom ℚ_[p]).comp
      ((padicIntUnitsInclusion p).toMonoidHom.comp (cyclotomicCharacterComp j) ^ m)) h

end Representation

namespace MonoidHom

open Representation

variable {E : Type*} [CommSemiring E] [Algebra ℚ_[p] E] [Algebra E ℂ_[p]]
  [IsScalarTower ℚ_[p] E ℂ_[p]]
  (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (r : Γ →* GL ι E)

/-- The labelled subspace in matrix coordinates. For HT(χ_cyc) = +1,
weight m uses the χ_cyc^m eigencondition, or the invariants of the twist
by −m, and has filtration index −m. -/
def framedHodgeTateSpace (m : ℤ) : Submodule ℂ_[p] (ι → ℂ_[p]) :=
  ((ofGL r).labeledHodgeTateSpace j m).map (piScalarRight E ℂ_[p] ℂ_[p] ι).toLinearMap

/-- Identify the labelled subspace with its image under the coordinate isomorphism. -/
theorem framedHodgeTateSpace_eq_map (m : ℤ) :
    j.framedHodgeTateSpace r m =
      ((ofGL r).labeledHodgeTateSpace j m).map (piScalarRight E ℂ_[p] ℂ_[p] ι).toLinearMap :=
  (rfl)

/-- Containment can be tested on the images of individual simultaneous eigenvectors. -/
theorem framedHodgeTateSpace_le_iff (m : ℤ) (U : Submodule ℂ_[p] (ι → ℂ_[p])) :
    letI := MulSemiringAction.compHom ℂ_[p] j
    letI := SMul.comp.smulCommClass (α := ℂ_[p]) (β := ℚ_[p]) j
    j.framedHodgeTateSpace r m ≤ U ↔ ∀ x : ℂ_[p] ⊗[ℚ_[p]] (ι → E),
      (∀ g, ((ofGL r).restrictScalars ℚ_[p]).periodAction ℂ_[p] g x =
        ((padicIntUnitsInclusion p (cyclotomicCharacterComp j g) ^ m : ℚ_[p]ˣ) : ℚ_[p]) • x) →
      piScalarRight E ℂ_[p] ℂ_[p] ι (mapOfCompatibleSMul E ℚ_[p] ℂ_[p] ℂ_[p] (ι → E) x) ∈ U := by
  rw [framedHodgeTateSpace_eq_map, Submodule.map_le_iff_le_comap, labeledHodgeTateSpace,
    labeledPeriodSpace_le_iff]
  simp only [comp_apply, pow_apply, Units.coeHom_apply, ContinuousMonoidHom.coe_toMonoidHom,
    MonoidHom.coe_ofClass, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]

variable {r} {r' : Γ →* GL ι E}

/-- A change of basis acts by the same matrix, evaluated at the coefficient label,
on every Hodge–Tate space. No Galois stability of the label is assumed.
We use HT(χ_cyc) = +1, eigenvalue χ_cyc^m before projection, or invariants after
twisting by −m. Weight m lies at filtration index −m. -/
theorem map_framedHodgeTateSpace (a : GL ι E) (ha : ∀ g, a * r g = r' g * a) (m : ℤ) :
    (j.framedHodgeTateSpace r m).map (a.val.map (algebraMap E ℂ_[p])).mulVecLin =
      j.framedHodgeTateSpace r' m := by
  let := MulSemiringAction.compHom ℂ_[p] j
  have := SMul.comp.smulCommClass (α := ℂ_[p]) (β := ℚ_[p]) j
  rw [framedHodgeTateSpace_eq_map, framedHodgeTateSpace_eq_map, ← Submodule.map_comp,
    ← Matrix.piScalarRight_comp_baseChange_mulVecLin, Submodule.map_comp]
  have h := (a.ofGLIntertwiner ha).map_labeledPeriodSpace ℂ_[p]
    ((Units.coeHom ℚ_[p]).comp
      ((padicIntUnitsInclusion p).toMonoidHom.comp (cyclotomicCharacterComp j) ^ m))
  rw [Equiv.toLinearEquiv_toLinearMap, Matrix.GeneralLinearGroup.ofGLIntertwiner_toLinearMap] at h
  exact congrArg (Submodule.map _) h

section Extension

open TensorProduct.AlgebraTensorModule

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ_[p] R] [Algebra ℚ_[p] S]
  [Algebra R S] [IsScalarTower ℚ_[p] R S] [Algebra R ℂ_[p]] [Algebra S ℂ_[p]]
  [IsScalarTower ℚ_[p] R ℂ_[p]] [IsScalarTower ℚ_[p] S ℂ_[p]] [IsScalarTower R S ℂ_[p]]

variable (S) [Module.Projective R S] in
/-- Extending the label to a projective algebra preserves each framed space. In the convention
HT(χ_cyc) = +1, weight m uses eigenvalue χ_cyc^m before projection, equivalently
the invariant twist −m. Its filtration index is −m. -/
theorem framedHodgeTateSpace_baseChange (u : Γ →* GL ι R) (m : ℤ) :
    j.framedHodgeTateSpace ((Matrix.GeneralLinearGroup.map (algebraMap R S)).comp u) m =
      j.framedHodgeTateSpace u m := by
  let e := baseChangeOfGLEquiv (A := S) u
  have h : (piScalarRight S ℂ_[p] ℂ_[p] ι).toLinearMap.comp
      (e.toLinearEquiv.toLinearMap.baseChange ℂ_[p]) =
      (piScalarRight R ℂ_[p] ℂ_[p] ι).toLinearMap.comp
        (cancelBaseChange R S ℂ_[p] ℂ_[p] (ι → R)).toLinearMap := by
    apply AlgebraTensorModule.ext
    intro c x
    induction x using TensorProduct.inductionOn with
    | tmul y v =>
      ext i
      simp [e, piScalarRight_apply, piScalarRightHom_tmul, Algebra.smul_def,
        ← IsScalarTower.algebraMap_apply R S ℂ_[p], mul_assoc]
    | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]
  let := MulSemiringAction.compHom ℂ_[p] j
  have := SMul.comp.smulCommClass (α := ℂ_[p]) (β := ℚ_[p]) j
  rw [framedHodgeTateSpace_eq_map, framedHodgeTateSpace_eq_map, labeledHodgeTateSpace,
    labeledHodgeTateSpace, ← e.map_labeledPeriodSpace ℂ_[p]
      ((Units.coeHom ℚ_[p]).comp
        ((padicIntUnitsInclusion p).toMonoidHom.comp (cyclotomicCharacterComp j) ^ m)),
    ← Submodule.map_comp, h, Submodule.map_comp, map_labeledPeriodSpace_baseChange]

end Extension

end MonoidHom
