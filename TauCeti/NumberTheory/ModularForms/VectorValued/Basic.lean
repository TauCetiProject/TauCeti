/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.PrincipalParts.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.NumberTheory.ModularForms.SlashActions

/-!
# Actual integral-weight vector-valued modular forms

`IsVectorValuedForm rho k F` is the vector-valued form condition of Calegari–Dimitrov–Tang,
Definition 7.3.1 (pp. 688–689): the two representation conditions `rho (-1) = 1` and
semisimplicity of `rho T`, together with componentwise holomorphy, the full representation law
and strip-local exponential growth, with constants depending on the strip.  The growth bound is
deliberately not uniform in `Re τ`: a component with a non-unitary `rho T` eigenvalue grows in
the real direction at fixed imaginary part.  `vectorComponent F j` is the `j`-th coordinate
function, with its zero, addition, scalar-multiplication and constant rewrite lemmas.

The vector-valued Sturm comparison in
`TauCeti.NumberTheory.ModularForms.VectorValued.SturmBound` takes holomorphy, covariance for a
representation of a subgroup `Γ` and exponential growth as hypotheses, without the `rho (-1) = 1`
and semisimplicity conditions; this module supplies the full predicate and its zero, addition
and scalar-multiplication closure by extending the existing `IsVectorWeakForm` predicate.

## Main declarations

* `TauCeti.IsVectorValuedForm`: the CDT Definition 7.3.1 condition on `F : ℍ → ι → ℂ`.
* `TauCeti.isVectorValuedForm_zero`, `TauCeti.IsVectorValuedForm.add` and
  `TauCeti.IsVectorValuedForm.smul`: the zero form and closure under addition and scalars.
* `TauCeti.vectorComponent`: the `j`-th coordinate of a vector-valued function, with its
  rewrite lemmas, including `TauCeti.vectorComponent_const` for a constant carrier.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), 627–702, doi:10.1090/jams/1053, arXiv:2109.09040.
-/

public noncomputable section

open Complex Function Matrix ModularGroup Set Topology UpperHalfPlane
open scoped MatrixGroups ModularForm Manifold

namespace TauCeti

/-! ## Actual integral-weight vector-valued modular forms -/

/-- A function `F : ℍ → ι → ℂ` is an actual integral-weight vector-valued modular form for
`rho`, following Calegari–Dimitrov–Tang, Definition 7.3.1 (pp. 688–689). Besides the analytic
conditions, the representation is trivial on `-I` and its translation matrix has an eigenbasis,
i.e. is semisimple over `ℂ`. -/
structure IsVectorValuedForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rho : SL(2, ℤ) →* Matrix ι ι ℂ) (k : ℤ) (F : ℍ → ι → ℂ) : Prop
    extends PrincipalPartsOfVectorValuedModularForms.IsVectorWeakForm k rho.toHomUnits F where
  /-- The representation factors through `PSL₂(ℤ)`. -/
  neg_one : rho (-1) = 1
  /-- The translation matrix is semisimple over `ℂ`, expressed by an eigenbasis. -/
  semisimple_T : ∃ b : Module.Basis ι ℂ (ι → ℂ),
    ∀ i, ∃ mu : ℂ, rho ModularGroup.T *ᵥ b i = mu • b i

/-- The zero function is an actual vector-valued modular form for every admissible carrier. -/
theorem isVectorValuedForm_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rho : SL(2, ℤ) →* Matrix (ι) (ι) ℂ) (k : ℤ)
    (hneg : rho (-1) = 1)
    (hsemi : ∃ b : Module.Basis (ι) ℂ (ι → ℂ),
      ∀ i, ∃ mu : ℂ, rho ModularGroup.T *ᵥ b i = mu • b i) :
    IsVectorValuedForm rho k (fun _ _ ↦ 0) where
  neg_one := hneg
  semisimple_T := hsemi
  toIsVectorWeakForm := PrincipalPartsOfVectorValuedModularForms.IsVectorWeakForm.zero

/-- Addition preserves every defining condition of an actual vector-valued modular form. -/
theorem IsVectorValuedForm.add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rho : SL(2, ℤ) →* Matrix (ι) (ι) ℂ} {k : ℤ}
    {F G : ℍ → ι → ℂ} (hF : IsVectorValuedForm rho k F)
    (hG : IsVectorValuedForm rho k G) :
    IsVectorValuedForm rho k (fun tau j ↦ F tau j + G tau j) where
  neg_one := hF.neg_one
  semisimple_T := hF.semisimple_T
  toIsVectorWeakForm := hF.toIsVectorWeakForm.add hG.toIsVectorWeakForm

/-- Scalar multiplication preserves every defining condition of an actual vector-valued modular
form. -/
theorem IsVectorValuedForm.smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rho : SL(2, ℤ) →* Matrix (ι) (ι) ℂ} {k : ℤ} {F : ℍ → ι → ℂ}
    (hF : IsVectorValuedForm rho k F) (c : ℂ) :
    IsVectorValuedForm rho k (fun tau j ↦ c • F tau j) where
  neg_one := hF.neg_one
  semisimple_T := hF.semisimple_T
  toIsVectorWeakForm := hF.toIsVectorWeakForm.smul c

/-- The `j`-th scalar component of a vector-valued function. -/
abbrev vectorComponent {ι : Type*} (F : ℍ → ι → ℂ) (j : ι) : ℍ → ℂ :=
  fun tau ↦ F tau j

/-- Every component of the zero vector-valued function is the zero function. -/
theorem vectorComponent_zero {ι : Type*} (j : ι) :
    vectorComponent (0 : ℍ → ι → ℂ) j = 0 := rfl

/-- Components of a pointwise sum are the sums of the components. -/
theorem vectorComponent_add {ι : Type*} (F G : ℍ → ι → ℂ) (j : ι) :
    vectorComponent (fun tau i ↦ F tau i + G tau i) j =
      vectorComponent F j + vectorComponent G j := rfl

/-- Components of a pointwise scalar multiple are the scalar multiples of the components. -/
theorem vectorComponent_smul {ι : Type*} (c : ℂ) (F : ℍ → ι → ℂ) (j : ι) :
    vectorComponent (fun tau i ↦ c • F tau i) j = c • vectorComponent F j := rfl

/-- Every component of a carrier built from a single scalar function is that scalar function. -/
theorem vectorComponent_const {ι : Type*} (f : ℍ → ℂ) (j : ι) :
    vectorComponent (fun tau (_ : ι) ↦ f tau) j = f := rfl

end TauCeti

end
