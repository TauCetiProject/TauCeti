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
public import TauCeti.RingTheory.Huber.Padic.Field
public import TauCeti.RingTheory.Perfectoid.Pair

import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Normed.Unbundled.RingSeminorm
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.RingTheory.Perfectoid.PrincipalUnits

/-!
# Sympathetic algebras are perfectoid

Let `Λ` be a sympathetic algebra over a nontrivially normed ultrametric field `C`. The norm of `Λ`
is power-multiplicative and at most `1` on the integers, so it is ultrametric, `Λ` is a Tate ring,
and its subring `Λ°` of power-bounded elements is the closed unit ball. A morphism of
sympathetic algebras restricts to the subrings `Λ°`.

These results apply to every normed extension `C` of `ℚ_p`, over which `p` is a pseudouniformiser of
`Λ`. Since every element of `Λ` at distance less than `1` from `1` is a `p`-th power, `Λ` is then a
perfectoid Tate ring at `p`
(`TauCeti.Perfectoid.isPerfectoidTateRing_of_isPowMul_of_forall_exists_pow_eq`), and hence `Λ°` is
an integral perfectoid ring with `Λ°[1/p] = Λ`. The restriction to `Λ°` is stated for algebras
which are ultrametric Tate rings, and so covers both kinds of base field.

## Main definitions

* `TauCeti.SympatheticAlgebra.powerBoundedMap`: the ring homomorphism `Λ° →+* Λ'°` induced by a
  morphism `Λ ⟶ Λ'` of sympathetic algebras.
* `TauCeti.SympatheticAlgebra.powerBoundedAlgebraMap`: the structure map `C° →+* Λ°`.

## Main results

* `TauCeti.SympatheticAlgebra.isUltrametricDist`: a sympathetic algebra over an ultrametric field is
  ultrametric.
* `TauCeti.SympatheticAlgebra.isTateRing`: a sympathetic algebra over a nontrivially normed
  ultrametric field is a Tate ring.
* `TauCeti.SympatheticAlgebra.isPowerBounded_iff_norm_le_one`: `Λ°` is the closed unit ball.
* `TauCeti.SympatheticAlgebra.isPerfectoidTateRing`: a sympathetic algebra over a normed
  extension of `ℚ_p` is a perfectoid Tate ring.
* `TauCeti.SympatheticAlgebra.completeSpace_base`,
  `TauCeti.SympatheticAlgebra.isPerfectoidTateRing_base`: if there is a sympathetic algebra over
  `C`, then `C` is complete, and it is perfectoid if it is a normed extension of `ℚ_p`.
* `TauCeti.SympatheticAlgebra.isLocalization_away_natCast_powerBoundedSubring`: `Λ = Λ°[1/p]`.
* `TauCeti.SympatheticAlgebra.fact_not_isUnit_natCast_powerBoundedSubring`: `p` is not a unit of
  `Λ°`.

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

/-- **Sympathetic algebras over an ultrametric field are ultrametric.** -/
instance isUltrametricDist [IsUltrametricDist C] (Λ : SympatheticAlgebra.{u, v} p C) :
    IsUltrametricDist Λ :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm <|
    (normRingSeminorm Λ).isNonarchimedean_of_isPowMul_of_forall_natCast_le_one
      Λ.isSympathetic.isPowMul_norm fun n ↦ by
      rw [normRingSeminorm_apply, ← map_natCast (algebraMap C Λ), norm_algebraMap']
      exact IsUltrametricDist.norm_natCast_le_one C n

/-- The power-bounded elements of a sympathetic algebra which is a Tate ring form its closed unit
ball. -/
theorem isPowerBounded_iff_norm_le_one {Λ : SympatheticAlgebra.{u, v} p C} [IsTateRing Λ] {x : Λ} :
    IsPowerBounded x ↔ ‖x‖ ≤ 1 :=
  let ⟨_, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := Λ)
  hϖ.isPowerBounded_iff_norm_le_one Λ.isSympathetic.isPowMul_norm

section Map

variable {Λ Λ' Λ'' : SympatheticAlgebra.{u, v} p C} [IsTateRing Λ] [IsUltrametricDist Λ']

/-- The ring homomorphism `Λ° →+* Λ'°` between the closed unit balls induced by a morphism
`Λ ⟶ Λ'` of sympathetic algebras. -/
noncomputable def powerBoundedMap (f : Λ ⟶ Λ') :
    powerBoundedSubring Λ →+* powerBoundedSubring Λ' :=
  (f.hom : Λ →+* Λ').powerBoundedSubringMap f.hom.continuous

@[simp]
theorem coe_powerBoundedMap (f : Λ ⟶ Λ') (x : powerBoundedSubring Λ) :
    (powerBoundedMap f x : Λ') = f.hom x :=
  RingHom.coe_powerBoundedSubringMap _ _ x

@[simp]
theorem powerBoundedMap_id [IsUltrametricDist Λ] :
    powerBoundedMap (𝟙 Λ) = RingHom.id (powerBoundedSubring Λ) :=
  RingHom.ext fun x ↦ Subtype.ext (by simp)

/-- `powerBoundedMap` respects composition. -/
theorem powerBoundedMap_comp [IsTateRing Λ'] [IsUltrametricDist Λ''] (f : Λ ⟶ Λ') (g : Λ' ⟶ Λ'') :
    powerBoundedMap (f ≫ g) = (powerBoundedMap g).comp (powerBoundedMap f) :=
  RingHom.ext fun x ↦ Subtype.ext (by simp)

end Map

section AlgebraMap

variable [IsUltrametricDist C] (Λ : SympatheticAlgebra.{u, v} p C)
  {Λ' : SympatheticAlgebra.{u, v} p C}

/-- The structure map `C° →+* Λ°` from the ring of integers of `C` to the power-bounded subring of a
sympathetic algebra. -/
noncomputable def powerBoundedAlgebraMap : powerBoundedSubring C →+* powerBoundedSubring Λ :=
  (algebraMap C Λ).restrict _ _ fun x hx ↦ mem_powerBoundedSubring.mpr <| .of_norm_le_one <| by
    rw [norm_algebraMap']
    exact TauCeti.Huber.isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp hx)

@[simp]
theorem coe_powerBoundedAlgebraMap (x : powerBoundedSubring C) :
    (powerBoundedAlgebraMap Λ x : Λ) = algebraMap C Λ x := (rfl)

variable {Λ} in
/-- Morphisms of sympathetic algebras are compatible with the structure maps `C° →+* Λ°`. -/
@[simp]
theorem powerBoundedMap_comp_powerBoundedAlgebraMap [IsTateRing Λ] (f : Λ ⟶ Λ') :
    (powerBoundedMap f).comp (powerBoundedAlgebraMap Λ) = powerBoundedAlgebraMap Λ' :=
  RingHom.ext fun x ↦ Subtype.ext (by simpa using AlgHomClass.commutes f.hom (x : C))

end AlgebraMap

end NormedField

section NontriviallyNormedField

variable {C : Type u} [NontriviallyNormedField C] [IsUltrametricDist C]
  (Λ : SympatheticAlgebra.{u, v} p C)

/-- Sympathetic algebras over a nontrivially normed ultrametric field are Tate rings. -/
instance isTateRing : IsTateRing Λ := .of_normedAlgebra C Λ

end NontriviallyNormedField

section Padic

variable [Fact p.Prime] {C : Type u} [NormedField C] [NormedAlgebra ℚ_[p] C]
  (Λ : SympatheticAlgebra.{u, v} p C)

/-- Sympathetic algebras over a normed extension of `ℚ_p` are ultrametric. -/
instance isUltrametricDist_of_normedAlgebra_padic : IsUltrametricDist Λ :=
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  isUltrametricDist Λ

/-- Sympathetic algebras over a normed extension of `ℚ_p` are Tate rings. -/
instance isTateRing_of_normedAlgebra_padic : IsTateRing Λ :=
  letI := NormedAlgebra.restrictScalars ℚ_[p] C Λ
  .of_normedAlgebra ℚ_[p] Λ

/-- `p` is a pseudouniformiser of a sympathetic algebra over a normed extension of `ℚ_p`. -/
theorem isPseudoUniformizer_natCast : IsPseudoUniformizer (p : Λ) :=
  letI := NormedAlgebra.restrictScalars ℚ_[p] C Λ
  Padic.isPseudoUniformizer_natCast Λ

/-- A sympathetic algebra over a normed extension of `ℚ_p` is recovered from its closed unit ball
`Λ°` by inverting `p`. -/
instance isLocalization_away_natCast_powerBoundedSubring :
    IsLocalization.Away (p : powerBoundedSubring Λ) Λ :=
  letI := NormedAlgebra.restrictScalars ℚ_[p] C Λ
  Padic.isLocalization_away_natCast_powerBoundedSubring Λ

/-- `p` is not a unit of the closed unit ball `Λ°` of a sympathetic algebra over a normed extension
of `ℚ_p`. -/
instance fact_not_isUnit_natCast_powerBoundedSubring : Fact ¬IsUnit (p : powerBoundedSubring Λ) :=
  letI := NormedAlgebra.restrictScalars ℚ_[p] C Λ
  Padic.fact_not_isUnit_natCast_powerBoundedSubring

/-- **Sympathetic algebras over a normed extension of `ℚ_p` are perfectoid Tate rings at `p`.** -/
instance isPerfectoidTateRing : IsPerfectoidTateRing p Λ :=
  isPerfectoidTateRing_of_isPowMul_of_forall_exists_pow_eq Λ.isSympathetic.isPowMul_norm
    (letI := NormedAlgebra.restrictScalars ℚ_[p] C Λ; norm_natCast_p_lt_one)
    Λ.isSympathetic.exists_pow_eq

include Λ

omit [Fact p.Prime] [NormedAlgebra ℚ_[p] C] in
/-- A normed field `C` which has a sympathetic algebra `Λ` is complete. -/
theorem completeSpace_base : CompleteSpace C := by
  -- A point `Λ → C` makes `C` a closed subspace of `Λ`.
  obtain ⟨φ, -⟩ := Λ.isSympathetic.exists_apply_ne_zero 1 one_ne_zero
  refine (algebraMap_isometry C Λ).isUniformInducing.completeSpace (IsClosed.isComplete ?_)
  convert isClosed_eq ((continuous_algebraMap C Λ).comp φ.continuous) continuous_id using 1
  ext x
  exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ congrArg _ (AlgHomClass.commutes φ c), fun h ↦ ⟨φ x, h⟩⟩

/-- A normed extension `C` of `ℚ_p` which has a sympathetic algebra `Λ` is a complete Tate ring, and
it is perfectoid. -/
theorem isPerfectoidTateRing_base :
    ∃ (_ : CompleteSpace C) (_ : IsTateRing C), IsPerfectoidTateRing p C := by
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  have := Λ.completeSpace_base
  have : IsTateRing C := .of_normedAlgebra ℚ_[p] C
  refine ⟨‹_›, ‹_›, ?_⟩
  -- A point `Λ → C` carries `p`-th roots in `Λ` to `p`-th roots in `C`.
  obtain ⟨φ, -⟩ := Λ.isSympathetic.exists_apply_ne_zero 1 one_ne_zero
  refine isPerfectoidTateRing_of_isPowMul_of_forall_exists_pow_eq (A := C)
    (fun x n _ ↦ norm_pow x n) norm_natCast_p_lt_one fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := Λ.isSympathetic.exists_pow_eq (algebraMap C Λ x) <| by
    rwa [← map_one (algebraMap C Λ), ← map_sub, norm_algebraMap']
  exact ⟨φ y, by rw [← map_pow, hy]; exact AlgHomClass.commutes φ x⟩

end Padic

end TauCeti.SympatheticAlgebra
