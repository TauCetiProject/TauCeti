/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.RealForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.RealReductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.LinearlyReductive
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
public import TauCeti.Algebra.Bialgebra.BaseChange
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Examples of real reductive data and real forms

* `GLₙ(ℝ)` and `PGLₙ(ℝ)`, and their identity components, are real reductive data.
* The additive group is excluded: `𝔾ₐ` is not reductive over `ℝ`, so it underlies no real reductive
  datum, although `𝔾ₐ(ℝ) = ℝ` is a connected Lie group.
* The real multiplicative group has the two automorphisms `z ↦ z` and `z ↦ z⁻¹`, and it gives two
  different real forms of the complex one. They have the same conjugation `z ↦ conj z`, and the only
  isomorphism between them over the identity is inversion. So uniqueness of real forms with a given
  conjugation holds over the identity of the complex group, not for the real group alone.
-/

public section

open CategoryTheory TensorProduct WithConv
open scoped TauCeti.PointTopology ComplexConjugate

namespace TauCeti.Examples

/-- `GLₙ(ℝ)` as a real reductive datum. -/
noncomputable def realGL (n : ℕ) : RealReductiveDatum where
  coordinateRing := GeneralLinear.finiteTypeCoordinateHopfAlgebra ℝ n
  reductive := GeneralLinear.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra ℝ n
  points := ⊤

/-- `PGLₙ(ℝ)` as a real reductive datum. -/
noncomputable def realPGL (n : ℕ) : RealReductiveDatum where
  coordinateRing :=
    FiniteTypeCommHopfAlgCat.of ℝ (ProjectiveGeneralLinear.coordinateHopfAlgebra n ℝ)
  reductive := ProjectiveGeneralLinear.reductiveCommHopfAlgProperty_coordinateHopfAlgebra n ℝ
  points := ⊤

/-- The identity component of `PGLₙ(ℝ)` is a datum with the same algebraic group, and it has finite
index in `PGLₙ(ℝ)`. -/
example (n : ℕ) :
    (realPGL n).identityComponent.points.toSubgroup.FiniteIndex :=
  inferInstance

/-- No real reductive datum has the additive group as its algebraic group. -/
example (D : RealReductiveDatum) :
    IsEmpty (D.coordinateRing.obj ≅ AdditiveGroup.coordinateHopfAlgebra ℝ) :=
  ⟨fun e ↦ AdditiveGroup.not_linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra ℝ <|
    (linearlyReductiveCommHopfAlgProperty ℝ).prop_of_iso e D.reductive.linearlyReductive⟩

section MultiplicativeGroup

/-- The coordinate Hopf algebra of the real multiplicative group. -/
noncomputable abbrev Gm : CommHopfAlgCat ℝ :=
  CommHopfAlgCat.of ℝ (MonoidAlgebra ℝ (Multiplicative ℤ))

/-- The standard real form of the complex multiplicative group. -/
noncomputable abbrev standardForm : RealForm (ℂ ⊗[ℝ] Gm) := .complexification Gm

/-- Inversion of the real multiplicative group, on coordinate rings. -/
noncomputable def inversion : Gm ≃ₐc[ℝ] Gm :=
  MonoidAlgebra.domCongrBialgEquiv ℝ ℝ (MulEquiv.inv (Multiplicative ℤ))

/-- The real form of the complex multiplicative group with the same real group, identified through
inversion. -/
@[expose, simps]
noncomputable def invertedForm : RealForm (ℂ ⊗[ℝ] Gm) where
  coordinateRing := Gm
  equiv := inversion.baseChange ℂ

/-- The conjugation of the standard real form of `𝔾ₘ` conjugates the coordinate of a point. -/
example (x : WithConv (ℂ ⊗[ℝ] Gm →ₐ[ℂ] ℂ)) (n : Multiplicative ℤ) :
    (standardForm.conjugation x).ofConv (1 ⊗ₜ MonoidAlgebra.of ℝ _ n) =
      conj (x.ofConv (1 ⊗ₜ MonoidAlgebra.of ℝ _ n)) := by
  simpa only [RealForm.complexification_equiv, BialgEquiv.refl_apply] using
    standardForm.conjugation_apply_equiv_one_tmul x (MonoidAlgebra.of ℝ _ n)

/-- The two real forms have the same conjugation. -/
theorem conjugation_invertedForm : invertedForm.conjugation = standardForm.conjugation :=
  RealForm.conjugation_eq_of_equiv_one_tmul_eq inversion fun a ↦ by
    rw [RealForm.complexification_equiv, BialgEquiv.refl_apply, invertedForm_equiv,
      BialgEquiv.baseChange_tmul]

/-- The only isomorphism between the two real forms over the identity of the complex group is
inversion. -/
example (α : Gm ≃ₐc[ℝ] Gm)
    (hα : ∀ a, standardForm.equiv (1 ⊗ₜ α a) = invertedForm.equiv (1 ⊗ₜ a)) : α = inversion := by
  refine BialgEquiv.ext fun a ↦ standardForm.equiv_one_tmul_injective ?_
  refine (hα a).trans ?_
  rw [invertedForm_equiv, BialgEquiv.baseChange_tmul, RealForm.complexification_equiv,
    BialgEquiv.refl_apply]

/-- Inversion is not the identity, so the two real forms are isomorphic as real groups by two
different isomorphisms, and only one of them lies over the identity of the complex group. -/
example : inversion ≠ BialgEquiv.refl ℝ Gm := fun h ↦ by
  have := congrArg (fun e : Gm ≃ₐc[ℝ] Gm ↦
    (e (MonoidAlgebra.of ℝ _ (Multiplicative.ofAdd 1))).coeff (Multiplicative.ofAdd (-1))) h
  simp [inversion, MonoidAlgebra.coeff_domCongrBialgEquiv_apply, ← ofAdd_neg] at this

end MultiplicativeGroup

end TauCeti.Examples
