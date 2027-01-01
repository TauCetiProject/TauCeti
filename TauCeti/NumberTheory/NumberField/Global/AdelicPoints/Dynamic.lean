/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ProductLevel
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability

/-!
# Finite adelic points of dynamic subgroups

Let `K` be the fraction field of a Dedekind domain, let `G = Spec H` be an affine group over `K` and
let `l` be a cocharacter of `G`. The dynamic subgroups `P(l)`, `U(l)` and `Z(l)` are closed subgroup
schemes of `G`. So a finite adelic point of `G` lies in one of them exactly when all its local
components do: each of the groups `P(l)(𝔸_{K,f})`, `U(l)(𝔸_{K,f})` and `Z(l)(𝔸_{K,f})` is the
product level `TauCeti.AdelicPoints.productLevel` of its local points. Statements about single
points follow by `TauCeti.AdelicPoints.mem_productLevel`.

## Main results

* `TauCeti.AdelicPoints.parabolic_finiteAdeleRing_eq_productLevel`,
  `TauCeti.AdelicPoints.unipotent_finiteAdeleRing_eq_productLevel`,
  `TauCeti.AdelicPoints.levi_finiteAdeleRing_eq_productLevel`: the finite adelic points of `P(l)`,
  `U(l)` and `Z(l)` in terms of their local points.
-/

public section

open IsDedekindDomain TauCeti.Cocharacter

universe u

namespace TauCeti.AdelicPoints

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]
  (l : H →ₐc[K] LaurentPolynomial K)

/-- A finite adelic point lies in the dynamic parabolic subgroup `P(l)` exactly when all its local
components do. -/
theorem parabolic_finiteAdeleRing_eq_productLevel :
    parabolic (FiniteAdeleRing R K) l =
      productLevel fun v : HeightOneSpectrum R ↦ parabolic (v.adicCompletion K) l := by
  simp only [← quotientPointsSubgroup_parabolicDefiningHopfIdeal]
  exact quotientPointsSubgroup_finiteAdeleRing_eq_productLevel (H := .of K H) _

/-- A finite adelic point lies in the dynamic unipotent subgroup `U(l)` exactly when all its local
components do. -/
theorem unipotent_finiteAdeleRing_eq_productLevel :
    unipotent (FiniteAdeleRing R K) l =
      productLevel fun v : HeightOneSpectrum R ↦ unipotent (v.adicCompletion K) l := by
  simp only [← BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal]
  exact quotientPointsSubgroup_finiteAdeleRing_eq_productLevel (H := .of K H) _

/-- A finite adelic point lies in the dynamic Levi subgroup `Z(l)` exactly when all its local
components do. -/
theorem levi_finiteAdeleRing_eq_productLevel :
    levi (FiniteAdeleRing R K) l =
      productLevel fun v : HeightOneSpectrum R ↦ levi (v.adicCompletion K) l := by
  ext x
  simp only [← parabolic_inf_oppositeCocharacter, Subgroup.mem_inf,
    parabolic_finiteAdeleRing_eq_productLevel, mem_productLevel, forall_and]

end TauCeti.AdelicPoints
