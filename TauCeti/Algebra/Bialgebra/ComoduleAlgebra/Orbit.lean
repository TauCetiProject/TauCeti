/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.NaturalAction
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Morphism

/-!
# The orbit map of a point of a comodule algebra

Let `H` be a commutative bialgebra over `R`, and let `A` be a right `H`-comodule algebra. A point
`q : A → R` has an orbit map `A → H`, `a ↦ ∑ q (a₀) • a₁`. It is the translate of `q` by the
universal point of `H` for the action `AlgHom.pointAct`, and it is a matrix coefficient of the
comodule `A`.

## Main definitions

* `TauCeti.ComoduleAlgebra.orbitAlgHom`: the orbit map `A → H` of a point `A → R`.

## Main results

* `TauCeti.ComoduleAlgebra.comp_orbitAlgHom`: the value of the orbit map at a point of `G`.
* `TauCeti.ComoduleAlgebra.orbitAlgHom_apply`: the orbit map is a matrix coefficient.
* `TauCeti.ComoduleAlgebra.counitAlgHom_comp_orbitAlgHom`: the value of the orbit map at the unit
  point is the given point.
* `TauCeti.ComoduleAlgebra.coact_orbitAlgHom`: the orbit map is equivariant.
-/

public section

open WithConv

namespace TauCeti.ComoduleAlgebra

open Comodule (coact)

variable {R A : Type*} (H : Type*) [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The **orbit map** of a point `q : A → R` of a comodule algebra: the algebra map `A → H` with
`a ↦ ∑ q (a₀) • a₁`. It is the translate of `q`, as a point with values in `H`, by the universal
point `id : H → H`. For commutative `A` and `H`, it is the morphism `g ↦ q · g` from `G = Spec H` to
`X = Spec A` on functions. -/
noncomputable def orbitAlgHom (q : A →ₐ[R] R) : A →ₐ[R] H :=
  ((Algebra.ofId R H).comp q).pointAct (toConv (.id R H))

variable {H}

theorem orbitAlgHom_def (q : A →ₐ[R] R) :
    orbitAlgHom H q = ((Algebra.ofId R H).comp q).pointAct (toConv (.id R H)) :=
  (rfl)

/-- **The value of the orbit map at a point** `φ` of `G` with values in `S` is the translate of `q`
by `φ`. -/
theorem comp_orbitAlgHom {S : Type*} [CommSemiring S] [Algebra R S] (φ : H →ₐ[R] S)
    (q : A →ₐ[R] R) :
    φ.comp (orbitAlgHom H q) = ((Algebra.ofId R S).comp q).pointAct (toConv φ) := by
  rw [orbitAlgHom_def, AlgHom.comp_pointAct, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id,
    ← AlgHom.comp_assoc, Algebra.comp_ofId]

/-- The orbit map is the matrix coefficient of the linear form `q`. -/
theorem orbitAlgHom_apply (q : A →ₐ[R] R) (a : A) :
    orbitAlgHom H q a = Comodule.matrixCoefficient (R := R) (C := H) q.toLinearMap a := by
  rw [orbitAlgHom_def, AlgHom.pointAct_apply, Comodule.matrixCoefficient_def]
  induction coact (R := R) (C := H) a with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a h => simp [Algebra.ofId_apply, Algebra.smul_def]

/-- The value of the orbit map of `q` at the unit point of `G` is `q`. -/
@[simp]
theorem counitAlgHom_comp_orbitAlgHom (q : A →ₐ[R] R) :
    (Bialgebra.counitAlgHom R H).comp (orbitAlgHom H q) = q := by
  ext a
  rw [AlgHom.comp_apply, orbitAlgHom_apply, Bialgebra.counitAlgHom_apply,
    Comodule.counit_matrixCoefficient, AlgHom.toLinearMap_apply]

/-- **The orbit map is equivariant** for right translation on `H`. -/
theorem coact_orbitAlgHom (q : A →ₐ[R] R) (a : A) :
    coact (R := R) (C := H) (orbitAlgHom H q a) =
      Algebra.TensorProduct.map (orbitAlgHom H q) (.id R H) (coact (R := R) (C := H) a) :=
  AlgHom.coact_apply_of_toLinearMap_eq _ (f := Comodule.matrixCoefficientHom (C := H) q.toLinearMap)
    (LinearMap.ext fun b ↦
      (Comodule.matrixCoefficientHom_apply _ b).trans (orbitAlgHom_apply q b).symm) a

end TauCeti.ComoduleAlgebra
