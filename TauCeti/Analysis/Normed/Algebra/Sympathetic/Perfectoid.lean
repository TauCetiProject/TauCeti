/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Analysis.Normed.Algebra.Sympathetic.Basic
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Huber.OpenIdeal
public import TauCeti.RingTheory.Perfectoid.Pair

import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Normed.Unbundled.RingSeminorm
import TauCeti.RingTheory.Perfectoid.PrincipalUnits
import TauCeti.Topology.Algebra.Ring.Subring

/-!
# Sympathetic algebras are perfectoid

Let `Λ` be a sympathetic algebra over a nontrivially normed ultrametric field `C`. The norm of `Λ`
is power-multiplicative and at most `1` on the integers, so it is ultrametric, `Λ` is a uniform Tate
ring, and its subring `Λ°` of power-bounded elements is the closed unit ball. A morphism of
sympathetic algebras restricts to the subrings `Λ°`.

These results apply to every normed extension `C` of `ℚ_p`, over which `p` is a pseudouniformiser of
`Λ`. Since every element of `Λ` at distance less than `1` from `1` is a `p`-th power, `Λ` is then a
perfectoid Tate ring at `p` (`TauCeti.Perfectoid.isPerfectoidTateRing_of_isPowMul`), and hence `Λ°`
is an integral perfectoid ring with `Λ°[1/p] = Λ`. The restriction to `Λ°` is stated for algebras
which are ultrametric Tate rings, and so covers both kinds of base field.

## Main definitions

* `TauCeti.SympatheticAlgebra.integersMap`: the ring homomorphism `Λ° →+* Λ'°` induced by a morphism
  `Λ ⟶ Λ'` of sympathetic algebras.
* `TauCeti.SympatheticAlgebra.integersAlgebraMap`: the structure map `C° →+* Λ°`.

## Main results

* `TauCeti.SympatheticAlgebra.isUltrametricDist`: a sympathetic algebra over an ultrametric field is
  ultrametric.
* `TauCeti.SympatheticAlgebra.isTateRing`: a sympathetic algebra over a nontrivially normed
  ultrametric field is a Tate ring.
* `TauCeti.SympatheticAlgebra.isPowerBounded_iff_norm_le_one`: `Λ°` is the closed unit ball.
* `TauCeti.SympatheticAlgebra.isPerfectoidTateRing`: a sympathetic algebra over a normed
  extension of `ℚ_p` is a perfectoid Tate ring.
* `TauCeti.SympatheticAlgebra.isLocalization_away_natCast`: `Λ = Λ°[1/p]`.

## References

* P. Colmez, *Espaces de Banach de dimension finie*, J. Inst. Math. Jussieu 1 (2002), 331–439, §4.
* P. Colmez and W. Nizioł, *On the cohomology of `p`-adic analytic spaces, II: The
  `C_st`-conjecture* (2025), §3.1.1.
* P. Scholze, *Étale cohomology of diamonds*, Definition 3.1.
-/

public section

universe u v

open CategoryTheory TauCeti.Huber TauCeti.Perfectoid

namespace TauCeti.SympatheticAlgebra

variable {p : ℕ}

section NormedField

variable {C : Type u} [NormedField C]

/-- **Sympathetic algebras over an ultrametric field are ultrametric**: their norm is
power-multiplicative and extends the norm of `C`, so it is at most `1` on the integers. -/
instance isUltrametricDist [IsUltrametricDist C] (Λ : SympatheticAlgebra.{u, v} p C) :
    IsUltrametricDist Λ :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm <|
    (normRingSeminorm Λ).isNonarchimedean_of_isPowMul Λ.isSympathetic.isPowMul_norm fun n ↦ by
      rw [normRingSeminorm_apply, ← map_natCast (algebraMap C Λ), norm_algebraMap']
      exact IsUltrametricDist.norm_natCast_le_one C n

/-- The power-bounded elements of a sympathetic algebra which is a Tate ring form its closed unit
ball. -/
theorem isPowerBounded_iff_norm_le_one {Λ : SympatheticAlgebra.{u, v} p C} [IsTateRing Λ] {x : Λ} :
    IsPowerBounded x ↔ ‖x‖ ≤ 1 :=
  let ⟨_, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := Λ)
  hϖ.isPowerBounded_iff_norm_le_one Λ.isSympathetic.isPowMul_norm

section Map

variable {Λ Λ' Λ'' : SympatheticAlgebra.{u, v} p C} [IsUltrametricDist Λ] [IsTateRing Λ]
  [IsUltrametricDist Λ']

/-- The ring homomorphism `Λ° →+* Λ'°` between the closed unit balls induced by a morphism
`Λ ⟶ Λ'` of sympathetic algebras. -/
noncomputable def integersMap (f : Λ ⟶ Λ') :
    powerBoundedSubring Λ →+* powerBoundedSubring Λ' :=
  (f.hom : Λ →+* Λ').powerBoundedSubringMap f.hom.continuous

@[simp]
theorem coe_integersMap (f : Λ ⟶ Λ') (x : powerBoundedSubring Λ) :
    (integersMap f x : Λ') = f.hom x :=
  RingHom.coe_powerBoundedSubringMap _ _ x

@[simp]
theorem integersMap_id : integersMap (𝟙 Λ) = RingHom.id (powerBoundedSubring Λ) :=
  RingHom.ext fun x ↦ Subtype.ext (by simp)

/-- `integersMap` respects composition. -/
theorem integersMap_comp [IsTateRing Λ'] [IsUltrametricDist Λ''] (f : Λ ⟶ Λ') (g : Λ' ⟶ Λ'') :
    integersMap (f ≫ g) = (integersMap g).comp (integersMap f) :=
  RingHom.ext fun x ↦ Subtype.ext (by simp)

end Map

end NormedField

section NontriviallyNormedField

variable {C : Type u} [NontriviallyNormedField C] [IsUltrametricDist C]
  (Λ : SympatheticAlgebra.{u, v} p C) {Λ' : SympatheticAlgebra.{u, v} p C}

/-- Sympathetic algebras over a nontrivially normed ultrametric field are Tate rings. -/
instance isTateRing : IsTateRing Λ := .of_normedAlgebra C Λ

/-- The structure map `C° →+* Λ°` from the ring of integers of `C` to the closed unit ball of a
sympathetic algebra. -/
noncomputable def integersAlgebraMap : powerBoundedSubring C →+* powerBoundedSubring Λ :=
  (algebraMap C Λ).powerBoundedSubringMap (continuous_algebraMap C Λ)

@[simp]
theorem coe_integersAlgebraMap (x : powerBoundedSubring C) :
    (integersAlgebraMap Λ x : Λ) = algebraMap C Λ x :=
  RingHom.coe_powerBoundedSubringMap _ _ x

variable {Λ} in
/-- Morphisms of sympathetic algebras are compatible with the structure maps `C° →+* Λ°`. -/
@[simp]
theorem integersMap_comp_integersAlgebraMap (f : Λ ⟶ Λ') :
    (integersMap f).comp (integersAlgebraMap Λ) = integersAlgebraMap Λ' :=
  RingHom.ext fun x ↦ Subtype.ext (by simpa using AlgHomClass.commutes f.hom (x : C))

end NontriviallyNormedField

section Padic

variable [Fact p.Prime] {C : Type u} [NormedField C] [NormedAlgebra ℚ_[p] C]
  (Λ : SympatheticAlgebra.{u, v} p C)

/-- Sympathetic algebras over a normed extension of `ℚ_p` are ultrametric, since such an extension
is. -/
instance isUltrametricDist_of_normedAlgebra_padic : IsUltrametricDist Λ :=
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  isUltrametricDist Λ

/-- `‖p‖ < 1` in a sympathetic algebra over a normed extension of `ℚ_p`. -/
theorem norm_natCast_prime_lt_one : ‖(p : Λ)‖ < 1 := by
  rw [← map_natCast (algebraMap C Λ), ← map_natCast (algebraMap ℚ_[p] C), norm_algebraMap',
    norm_algebraMap']
  exact Padic.norm_p_lt_one

/-- `p` is a unit of a sympathetic algebra over a normed extension of `ℚ_p`. -/
theorem isUnit_natCast_prime : IsUnit (p : Λ) := by
  rw [← map_natCast (algebraMap C Λ), ← map_natCast (algebraMap ℚ_[p] C)]
  exact ((isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne p))).map _).map _

/-- `p` is a pseudouniformiser of a sympathetic algebra over a normed extension of `ℚ_p`. -/
theorem isPseudoUniformizer_natCast : IsPseudoUniformizer (p : Λ) :=
  .of_norm_lt_one (isUnit_natCast_prime Λ) (norm_natCast_prime_lt_one Λ)

/-- Sympathetic algebras over a normed extension of `ℚ_p` are Tate rings, with pseudouniformiser
`p`. -/
instance isTateRing_of_normedAlgebra_padic : IsTateRing Λ :=
  .of_isUnit_norm_lt_one (isUnit_natCast_prime Λ) (norm_natCast_prime_lt_one Λ)

/-- A sympathetic algebra is recovered from its closed unit ball `Λ°` by inverting `p`. -/
instance isLocalization_away_natCast : IsLocalization.Away (p : powerBoundedSubring Λ) Λ :=
  (powerBoundedSubring Λ).isLocalizationAway_of_isOpen (isOpen_powerBoundedSubring _) _
    (by simpa using (isPseudoUniformizer_natCast Λ).isTopologicallyNilpotent)
    (by simpa using isUnit_natCast_prime Λ)

/-- **Sympathetic algebras are perfectoid**: the elements at distance less than `1` from `1` have
`p`-th roots. -/
instance isPerfectoidTateRing : IsPerfectoidTateRing p Λ :=
  isPerfectoidTateRing_of_isPowMul Λ.isSympathetic.isPowMul_norm (norm_natCast_prime_lt_one Λ)
    Λ.isSympathetic.exists_pow_eq

end Padic

end TauCeti.SympatheticAlgebra
