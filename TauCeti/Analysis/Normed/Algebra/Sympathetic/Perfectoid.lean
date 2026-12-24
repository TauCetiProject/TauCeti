/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Analysis.Normed.Algebra.Sympathetic.Basic
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Huber.Pair.PowerBounded
public import TauCeti.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Perfectoid.Pair

import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Normed.Unbundled.RingSeminorm
import TauCeti.RingTheory.Perfectoid.PrincipalUnits
import TauCeti.Topology.Algebra.Ring.Subring

/-!
# Sympathetic algebras are perfectoid

Let `C` be a normed extension of `ℚ_p` and let `Λ` be a sympathetic algebra
over `C`. The norm of `Λ` is power-multiplicative and at most `1` on the integers, so it is
ultrametric, `Λ` is a uniform Tate ring with pseudouniformiser `p`, and its subring `Λ°` of
power-bounded elements is the closed unit ball. Since every element of `Λ` at distance less than `1`
from `1` is a `p`-th power, `Λ` is a perfectoid Tate ring at `p`
(`TauCeti.Perfectoid.isPerfectoidTateRing_of_isPowMul`), and hence `Λ°` is an integral perfectoid
ring with `Λ°[1/p] = Λ`. A morphism of sympathetic algebras restricts to the subrings `Λ°`.

## Main definitions

* `TauCeti.SympatheticAlgebra.integersMap`: the ring homomorphism `Λ° →+* Λ'°` induced by a morphism
  `Λ ⟶ Λ'` of sympathetic algebras.
* `TauCeti.SympatheticAlgebra.integersAlgebraMap`: the structure map `C° →+* Λ°`.
* `TauCeti.SympatheticAlgebra.integersAwayEquiv`: the natural identification `Λ°[1/p] ≃ Λ`.

## Main results

* `TauCeti.SympatheticAlgebra.isUltrametricDist`: a sympathetic algebra over a normed extension of
  `ℚ_p` is ultrametric.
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

section Perfectoid

variable {p : ℕ} {C : Type u} [NormedField C] (Λ : SympatheticAlgebra.{u, v} p C)

instance : Nontrivial Λ := Λ.isSympathetic.nontrivial

instance : NormOneClass Λ := Λ.isSympathetic.isPowMul_norm.normOneClass

variable [Fact p.Prime] [NormedAlgebra ℚ_[p] C]

/-- **Sympathetic algebras are ultrametric**: their norm is power-multiplicative and restricts to
the norm of `ℚ_p`. -/
instance isUltrametricDist : IsUltrametricDist Λ :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm <|
    (normRingSeminorm Λ).isNonarchimedean_of_isPowMul Λ.isSympathetic.isPowMul_norm fun n ↦ by
      rw [normRingSeminorm_apply, ← map_natCast (algebraMap C Λ), norm_algebraMap',
        ← map_natCast (algebraMap ℚ_[p] C), norm_algebraMap']
      exact IsUltrametricDist.norm_natCast_le_one ℚ_[p] n

/-- `‖p‖ < 1` in a sympathetic algebra over a normed extension of `ℚ_p`. -/
theorem norm_natCast_prime_lt_one : ‖(p : Λ)‖ < 1 := by
  rw [← map_natCast (algebraMap C Λ), ← map_natCast (algebraMap ℚ_[p] C), norm_algebraMap',
    norm_algebraMap']
  exact Padic.norm_p_lt_one

/-- `p` is a unit of a sympathetic algebra over a normed extension of `ℚ_p`. -/
theorem isUnit_natCast_prime : IsUnit (p : Λ) := by
  rw [← map_natCast (algebraMap C Λ), ← map_natCast (algebraMap ℚ_[p] C)]
  exact ((isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne p))).map _).map _

/-- `p` is a pseudouniformiser of a sympathetic algebra. -/
theorem isPseudoUniformizer_natCast : IsPseudoUniformizer (p : Λ) :=
  .of_norm_lt_one (isUnit_natCast_prime Λ) (norm_natCast_prime_lt_one Λ)

/-- Sympathetic algebras are Tate rings, with pseudouniformiser `p`. -/
instance isTateRing : IsTateRing Λ :=
  .of_isUnit_norm_lt_one (isUnit_natCast_prime Λ) (norm_natCast_prime_lt_one Λ)

variable {Λ} in
/-- The power-bounded elements of a sympathetic algebra form its closed unit ball. -/
theorem isPowerBounded_iff_norm_le_one {x : Λ} : IsPowerBounded x ↔ ‖x‖ ≤ 1 :=
  (isPseudoUniformizer_natCast Λ).isPowerBounded_iff_norm_le_one Λ.isSympathetic.isPowMul_norm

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

section Map

variable {Λ} {Λ' Λ'' : SympatheticAlgebra.{u, v} p C}

/-- The ring homomorphism `Λ° →+* Λ'°` between the closed unit balls induced by a morphism
`Λ ⟶ Λ'` of sympathetic algebras. -/
noncomputable def integersMap (f : Λ ⟶ Λ') :
    powerBoundedSubring Λ →+* powerBoundedSubring Λ' :=
  powerBoundedSubringMap (f.hom : Λ →+* Λ') f.hom.continuous

@[simp]
theorem coe_integersMap (f : Λ ⟶ Λ') (x : powerBoundedSubring Λ) :
    (integersMap f x : Λ') = f.hom x :=
  coe_powerBoundedSubringMap _ _ x

@[simp]
theorem integersMap_id : integersMap (𝟙 Λ) = RingHom.id (powerBoundedSubring Λ) :=
  RingHom.ext fun x ↦ Subtype.ext (by simp)

/-- `integersMap` respects composition. -/
theorem integersMap_comp (f : Λ ⟶ Λ') (g : Λ' ⟶ Λ'') :
    integersMap (f ≫ g) = (integersMap g).comp (integersMap f) :=
  RingHom.ext fun x ↦ Subtype.ext (by simp)

end Map

section Away

/-- The identification `Λ°[1/p] ≃ Λ` of algebras over the closed unit ball `Λ°`. -/
noncomputable def integersAwayEquiv :
    Localization.Away (p : powerBoundedSubring Λ) ≃ₐ[powerBoundedSubring Λ] Λ :=
  IsLocalization.algEquiv (Submonoid.powers (p : powerBoundedSubring Λ)) _ _

variable {Λ} in
/-- The identification `Λ°[1/p] ≃ Λ` is natural in `Λ`. -/
@[simp]
theorem integersAwayEquiv_awayNatCastMap {Λ' : SympatheticAlgebra.{u, v} p C} (f : Λ ⟶ Λ')
    (x : Localization.Away (p : powerBoundedSubring Λ)) :
    integersAwayEquiv Λ' (Localization.awayNatCastMap p (integersMap f) x) =
      f.hom (integersAwayEquiv Λ x) := by
  have h : (integersAwayEquiv Λ' : _ →+* Λ').comp (Localization.awayNatCastMap p (integersMap f)) =
      (f.hom : Λ →+* Λ').comp (integersAwayEquiv Λ : _ →+* Λ) :=
    IsLocalization.ringHom_ext (Submonoid.powers (p : powerBoundedSubring Λ)) <|
      RingHom.ext fun y ↦ by simp [Algebra.algebraMap_ofSubsemiring_apply]
  exact congr($h x)

end Away

end Perfectoid

section Constants

variable {p : ℕ} [Fact p.Prime] {C : Type u} [NontriviallyNormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C] (Λ : SympatheticAlgebra.{u, v} p C) {Λ' : SympatheticAlgebra.{u, v} p C}

/-- The structure map `C° →+* Λ°` from the ring of integers of `C` to the closed unit ball of a
sympathetic algebra. -/
noncomputable def integersAlgebraMap : powerBoundedSubring C →+* powerBoundedSubring Λ :=
  powerBoundedSubringMap (algebraMap C Λ) (continuous_algebraMap C Λ)

@[simp]
theorem coe_integersAlgebraMap (x : powerBoundedSubring C) :
    (integersAlgebraMap Λ x : Λ) = algebraMap C Λ x :=
  coe_powerBoundedSubringMap _ _ x

variable {Λ} in
/-- Morphisms of sympathetic algebras are compatible with the structure maps `C° →+* Λ°`. -/
@[simp]
theorem integersMap_comp_integersAlgebraMap (f : Λ ⟶ Λ') :
    (integersMap f).comp (integersAlgebraMap Λ) = integersAlgebraMap Λ' :=
  RingHom.ext fun x ↦ Subtype.ext (by simpa using AlgHomClass.commutes f.hom (x : C))

end Constants

end TauCeti.SympatheticAlgebra
