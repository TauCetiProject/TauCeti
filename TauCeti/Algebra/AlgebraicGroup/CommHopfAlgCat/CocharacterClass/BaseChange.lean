/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange

/-!
# Extending the scalars of a cocharacter

Let `H` be the coordinate algebra of an affine group over `k`, and `k → K → Ω` a tower of rings. A
cocharacter of the base change of the group to `K` extends to a cocharacter of its base change to
`Ω`. On `H`, extension of scalars maps the coefficients of Laurent polynomials along `K → Ω`.

## Main declarations

* `TauCeti.CocharacterClass.extendScalarsCocharacter`: the extended cocharacter.
* `TauCeti.CocharacterClass.coeff_extendScalarsCocharacter_hom_one_tmul`: its coefficients.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti.CocharacterClass

universe u

variable {k K : Type u} (Ω : Type u) [CommRing k] [CommRing K] [CommRing Ω] [Algebra k K]
  [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω] {H : CommHopfAlgCat.{u} k}

/-- Extend a cocharacter over `K` of an affine group over `k` to a `K`-algebra `Ω`, as a cocharacter
of the direct base change of the group from `k` to `Ω`. -/
noncomputable def extendScalarsCocharacter
    (μ : baseChange (K := K) H ⟶ CommHopfAlgCat.of K (LaurentPolynomial K)) :
    baseChange (K := Ω) H ⟶ CommHopfAlgCat.of Ω (LaurentPolynomial Ω) :=
  (baseChangeTowerIso (E := K) k Ω H).inv ≫
    CommHopfAlgCat.ofHom (μ.hom.baseChangeCocharacter Ω)

/-- The extended cocharacter on a pure tensor. -/
-- Not a simp lemma: `simp` does not see through the bundled carrier of `baseChange`, so it would
-- never fire. Use `rw`.
theorem extendScalarsCocharacter_hom_tmul
    (μ : baseChange (K := K) H ⟶ CommHopfAlgCat.of K (LaurentPolynomial K)) (s : Ω) (h : H) :
    (extendScalarsCocharacter Ω μ).hom (s ⊗ₜ h) =
      s • AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId K Ω) (μ.hom (1 ⊗ₜ h)) :=
  (congrArg (μ.hom.baseChangeCocharacter Ω) (baseChangeTowerIso_inv_apply k Ω H s h)).trans
    (μ.hom.baseChangeCocharacter_tmul Ω s (1 ⊗ₜ h))

/-- Extending the scalars of a cocharacter from `K` to `Ω` maps the coefficients of its values on
`H` along `K → Ω`. -/
theorem coeff_extendScalarsCocharacter_hom_one_tmul
    (μ : baseChange (K := K) H ⟶ CommHopfAlgCat.of K (LaurentPolynomial K)) (h : H) (n : ℤ) :
    ((extendScalarsCocharacter Ω μ).hom (1 ⊗ₜ h)).coeff n =
      algebraMap K Ω ((μ.hom (1 ⊗ₜ h)).coeff n) := by
  rw [extendScalarsCocharacter_hom_tmul]
  simp

end TauCeti.CocharacterClass
