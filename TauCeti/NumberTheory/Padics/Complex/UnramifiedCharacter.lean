/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.NumberTheory.Padics.Complex.CharacterPeriod
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic

import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Twist
import TauCeti.RepresentationTheory.PeriodRing.ScalarCharacter
import TauCeti.RingTheory.TensorProduct.MulRight

/-!
# Potentially crystalline periods, Hodge–Tate jumps, and Weil-pair action for unramified characters

Let `Γ` be a topological group with an open embedding `j : Γ →* Gal(PadicAlgCl p / ℚ_[p])`, and
let `ν : Γ →* (PadicAlgCl p)ˣ` be a continuous character that is trivial on inertia near `1`.
Using the unramified period unit `y ∈ W(PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O` from
`TauCeti.PadicComplexInt.exists_period_of_character`, we establish three properties of scalar
representations `ρ g x = (ν g : PadicAlgCl p) • x`:

* **Weight-zero Hodge–Tate periods and jumps**
  (`PadicComplex.exists_weightZero_period_of_character`,
  `PadicComplex.hodgeTateJump_eq_trivial_of_unramified_char`,
  `PadicComplex.hasHodgeTateJumps_iff_trivial_of_unramified_char`): specializing `y` along
  `θ ⊗ γ : W(PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O →+* ℂ_[p]` for any `γ : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p]`
  produces a nonzero weight-`0` period for `ν⁻¹`, showing that `ρ` has the same Hodge–Tate jumps
  as the trivial representation at every `γ` and every weight `u`.
* **Potential period admissibility** (`TauCeti.PadicComplexInt.periodRingTensorMap`,
  `TauCeti.PadicComplexInt.exists_period_in_periodRing_of_character`,
  `TauCeti.PadicComplexInt.periodComparisonFilter_surjective_of_unramified_char`): for any
  commutative `ℚ_[p]`-algebra `B` receiving a `Γ`-equivariant map
  `ι : W(PreTilt 𝓞_ℂ_[p] p) →ₐ[ℤ_[p]] B`, the image of `y` in `B ⊗[ℚ_[p]] T` is a unit period
  making the comparison map `ρ.periodComparisonFilter B E (𝓝 1)` surjective.
* **Weil-pair action** (`TauCeti.PadicComplexInt.eq_lsmul_baseChange_of_unramified_char`,
  `TauCeti.PadicComplexInt.eval₂_X_sub_C_eq_zero_of_unramified_char`): if `φ : B →ₐ[ℚ_[p]] B`
  intertwines `ι` with Witt Frobenius and `(j s, k)` is a Weil pair, then any `B`-linear
  endomorphism `β` of `B ⊗[ℚ_[p]] T` agreeing with `(φ ^ k ∘ s) ⊗ ρ s` on
  `ρ.periodInvariantsFilter B E (𝓝 1)` equals multiplication by `ν s` and is annihilated by
  `X - C (ν s : PadicAlgCl p)`.

## References

* B. Conrad, *Lifting global representations with local properties* (preprint, 2011), Appendix B.
* J.-P. Serre, *Abelian `ℓ`-adic representations and elliptic curves* (1968), III, Appendix.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Characters.lean` (`New.Period.jump_eq_jump_one_of_period`,
`New.Period.IsPotentiallyCrystalline.of_unramified_char`,
`New.Period.jump_eq_jump_one_of_unramified_char`,
`New.Period.isKilledBy_X_sub_C_of_unramified_char`).
-/

public section

open Filter Module Polynomial TensorProduct Topology
open scoped Polynomial TensorProduct WittVector

namespace PadicComplex

section FontaineThetaAlg

variable {p : ℕ} [Fact p.Prime]

/-- The ring homomorphism `W(PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O →+* ℂ_[p]` induced by Fontaine's
map `θ` and a `ℚ_[p]`-algebra embedding `γ : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p]`. -/
noncomputable def fontaineThetaTensorAlg
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (O : TauCeti.PadicAlgCl.CoeffRing p) (γ : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p]) :
    WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val →+* ℂ_[p] :=
  letI : Algebra ℤ_[p] ℂ_[p] :=
    ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  (Algebra.TensorProduct.lift (R := ℤ_[p])
    ({ toRingHom := (TauCeti.PadicComplexInt.fontaineThetaTensor O).comp
          Algebra.TensorProduct.includeLeftRingHom
       commutes' r := by
         have h1 : (TauCeti.PadicComplexInt.fontaineThetaTensor O)
             (algebraMap ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p)) r ⊗ₜ[ℤ_[p]] (1 : O.val)) =
             algebraMap ℤ_[p] ℂ_[p] r := by
           rw [Algebra.algebraMap_eq_smul_one, smul_tmul, ← Algebra.algebraMap_eq_smul_one,
             TauCeti.PadicComplexInt.fontaineThetaTensor_one_tmul]
           simp [RingHom.algebraMap_toAlgebra,
             IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p),
             ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]
         exact h1 } :
      WittVector p (PreTilt 𝓞_ℂ_[p] p) →ₐ[ℤ_[p]] ℂ_[p])
    ({ toRingHom := γ.toRingHom.comp O.val.val.toRingHom
       commutes' r := by
         have h : (algebraMap ℤ_[p] O.val r : PadicAlgCl p) =
             algebraMap ℚ_[p] (PadicAlgCl p) (algebraMap ℤ_[p] ℚ_[p] r) :=
           IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p) r
         have h1 : γ (algebraMap ℤ_[p] O.val r : PadicAlgCl p) = algebraMap ℤ_[p] ℂ_[p] r := by
           rw [h, γ.commutes]; rfl
         exact h1 } : O.val →ₐ[ℤ_[p]] ℂ_[p])
    fun _ _ ↦ Commute.all _ _).toRingHom

/-- On pure tensors, `fontaineThetaTensorAlg` multiplies Fontaine's `θ` by `γ`. -/
@[simp]
theorem fontaineThetaTensorAlg_tmul
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (O : TauCeti.PadicAlgCl.CoeffRing p) (γ : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p])
    (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)) (o : O.val) :
    fontaineThetaTensorAlg O γ (w ⊗ₜ[ℤ_[p]] o) =
      (WittVector.fontaineTheta 𝓞_ℂ_[p] p w : ℂ_[p]) * γ (o : PadicAlgCl p) := by
  simp only [fontaineThetaTensorAlg, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Algebra.TensorProduct.lift_tmul]
  have h1 : TauCeti.PadicComplexInt.fontaineThetaTensor O (w ⊗ₜ[ℤ_[p]] (1 : O.val)) =
      (WittVector.fontaineTheta 𝓞_ℂ_[p] p w : ℂ_[p]) := by
    simp [TauCeti.PadicComplexInt.fontaineThetaTensor_tmul]
  exact congrArg (· * γ (o : PadicAlgCl p)) h1

end FontaineThetaAlg

section HodgeTate

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ν : Γ →* (PadicAlgCl p)ˣ}

/-- Specializing the unramified period unit of `ν` along `θ ⊗ γ` yields a nonzero weight-`0`
period `z : ℂ_[p]` satisfying `γ (ν g⁻¹) * z = j g • z` near `1`. -/
theorem exists_weightZero_period_of_character
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (hj : IsOpenEmbedding j) (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1)
    (γ : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p]) :
    ∃ z : ℂ_[p], z ≠ 0 ∧
      ∀ᶠ g in comap j (𝓝 1), γ (ν g⁻¹ : PadicAlgCl p) * z = j g • z := by
  obtain ⟨O, y, hy, -, hnear⟩ :=
    TauCeti.PadicComplexInt.exists_period_of_character hj hν hν_inertia
  have hnat : ∀ x : WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val,
      ∀ᶠ g in comap j (𝓝 1),
        fontaineThetaTensorAlg O γ (TauCeti.WittVector.mapTensor p O.val
          (PreTilt.map p (TauCeti.PadicComplexInt.galoisEquiv (j g)).toRingHom) x) =
        j g • fontaineThetaTensorAlg O γ x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul w o =>
      refine (eventually_comap_smul_algHom_apply j γ (o : PadicAlgCl p)).mono fun g hg ↦ ?_
      rw [TauCeti.WittVector.mapTensor_tmul, fontaineThetaTensorAlg_tmul,
        fontaineThetaTensorAlg_tmul, WittVector.theta_natural, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, TauCeti.PadicComplexInt.galoisEquiv_apply_coe, algEquiv_smul_mul, hg]
    | add x₁ x₂ hx₁ hx₂ =>
      filter_upwards [hx₁, hx₂] with g hg₁ hg₂
      rw [map_add, map_add, map_add, algEquiv_smul_add, hg₁, hg₂]
  have hnhds : comap j (𝓝 1) = 𝓝 (1 : Γ) := by
    simpa [map_one] using (hj.nhds_eq_comap 1).symm
  refine ⟨fontaineThetaTensorAlg O γ y, (hy.map (fontaineThetaTensorAlg O γ)).ne_zero, ?_⟩
  filter_upwards [hnhds ▸ hnear, hnat y] with g ⟨o, hline, ho⟩ hg
  have h := congrArg (fontaineThetaTensorAlg O γ) hline
  rw [hg, map_mul, fontaineThetaTensorAlg_tmul, map_one, OneMemClass.coe_one, one_mul, ho] at h
  exact h.symm

/-- A continuous character `ν : Γ →* (PadicAlgCl p)ˣ` trivial on inertia near `1` has the same
Hodge–Tate jumps as the trivial representation at every `γ : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p]` and
every weight `u : ℤ`. -/
theorem hodgeTateJump_eq_trivial_of_unramified_char
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    {T : Type*} [AddCommMonoid T] [Module (PadicAlgCl p) T]
    (hj : IsOpenEmbedding j) (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1)
    {ρ : Representation (PadicAlgCl p) Γ T}
    (hρ : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ g x = (ν g : PadicAlgCl p) • x)
    (γ : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p]) (u : ℤ) :
    hodgeTateJump j ρ (γ : PadicAlgCl p →+* ℂ_[p]) u =
      hodgeTateJump j (Representation.trivial (PadicAlgCl p) Γ T)
        (γ : PadicAlgCl p →+* ℂ_[p]) u := by
  obtain ⟨z, hz, hperiod⟩ := exists_weightZero_period_of_character hj hν hν_inertia γ
  have h := hodgeTateJump_twist_of_period (j := j) (ρ := ρ)
    (ρ' := Representation.trivial (PadicAlgCl p) Γ T) (γ := (γ : PadicAlgCl p →+* ℂ_[p]))
    (fun g ↦ (ν g⁻¹ : PadicAlgCl p)) (v := 0) hz
    (hperiod.mono fun g hg ↦ by simpa [twist_zero] using hg)
    (fun x ↦ (hρ x).mono fun g hg ↦ by simp [hg, smul_smul]) u
  simpa using h.symm

/-- A continuous character `ν : Γ →* (PadicAlgCl p)ˣ` trivial on inertia near `1` has the same
Hodge–Tate jump multiset as the trivial representation at every
`γ : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p]`. -/
theorem hasHodgeTateJumps_iff_trivial_of_unramified_char
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    {T : Type*} [AddCommMonoid T] [Module (PadicAlgCl p) T]
    (hj : IsOpenEmbedding j) (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1)
    {ρ : Representation (PadicAlgCl p) Γ T}
    (hρ : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ g x = (ν g : PadicAlgCl p) • x)
    (γ : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p]) (J : Multiset ℤ) :
    HasHodgeTateJumps j ρ (γ : PadicAlgCl p →+* ℂ_[p]) J ↔
      HasHodgeTateJumps j (Representation.trivial (PadicAlgCl p) Γ T)
        (γ : PadicAlgCl p →+* ℂ_[p]) J := by
  simp only [hasHodgeTateJumps_iff,
    hodgeTateJump_eq_trivial_of_unramified_char hj hν hν_inertia hρ γ]

end HodgeTate

end PadicComplex

namespace TauCeti.PadicComplexInt

section PeriodRingMap

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [Algebra ℚ_[p] B] [Algebra ℤ_[p] B]
  [IsScalarTower ℤ_[p] ℚ_[p] B]

/-- The ring homomorphism `W(PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O →+* B ⊗[ℚ_[p]] T` induced by
`ι : W(PreTilt 𝓞_ℂ_[p] p) →ₐ[ℤ_[p]] B` and the inclusion `O ⊆ PadicAlgCl p → T`. -/
noncomputable def periodRingTensorMap (T : Type*) [CommRing T] [Algebra ℚ_[p] T]
    [Algebra (PadicAlgCl p) T] [IsScalarTower ℚ_[p] (PadicAlgCl p) T]
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (ι : WittVector p (PreTilt 𝓞_ℂ_[p] p) →ₐ[ℤ_[p]] B) (O : PadicAlgCl.CoeffRing p) :
    WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val →+* B ⊗[ℚ_[p]] T :=
  (Algebra.TensorProduct.lift (R := ℤ_[p])
    ({ toRingHom := Algebra.TensorProduct.includeLeftRingHom.comp ι.toRingHom
       commutes' r := by
         have h1 : ι (algebraMap ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p)) r) ⊗ₜ[ℚ_[p]] (1 : T) =
             algebraMap ℤ_[p] (B ⊗[ℚ_[p]] T) r := by
           rw [ι.commutes]; rfl
         exact h1 } : WittVector p (PreTilt 𝓞_ℂ_[p] p) →ₐ[ℤ_[p]] B ⊗[ℚ_[p]] T)
    ({ toRingHom :=
         (Algebra.TensorProduct.includeRight (R := ℚ_[p]) (A := B) (B := T)).toRingHom.comp
           ((algebraMap (PadicAlgCl p) T).comp O.val.val.toRingHom)
       commutes' r := by
         have h : (algebraMap ℤ_[p] O.val r : PadicAlgCl p) =
             algebraMap ℚ_[p] (PadicAlgCl p) (algebraMap ℤ_[p] ℚ_[p] r) :=
           IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p) r
         have h1 : (1 : B) ⊗ₜ[ℚ_[p]] algebraMap (PadicAlgCl p) T (algebraMap ℤ_[p] O.val r) =
             algebraMap ℤ_[p] (B ⊗[ℚ_[p]] T) r := by
           rw [h, ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) T,
             Algebra.algebraMap_eq_smul_one, ← smul_tmul, ← Algebra.algebraMap_eq_smul_one,
             ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] B]
           rfl
         exact h1 } : O.val →ₐ[ℤ_[p]] B ⊗[ℚ_[p]] T)
    fun _ _ ↦ Commute.all _ _).toRingHom

/-- On pure tensors, `periodRingTensorMap` applies `ι` on the left and `O → T` on the right. -/
@[simp]
theorem periodRingTensorMap_tmul {T : Type*} [CommRing T] [Algebra ℚ_[p] T]
    [Algebra (PadicAlgCl p) T] [IsScalarTower ℚ_[p] (PadicAlgCl p) T]
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (ι : WittVector p (PreTilt 𝓞_ℂ_[p] p) →ₐ[ℤ_[p]] B) (O : PadicAlgCl.CoeffRing p)
    (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)) (o : O.val) :
    periodRingTensorMap T ι O (w ⊗ₜ[ℤ_[p]] o) =
      ι w ⊗ₜ[ℚ_[p]] algebraMap (PadicAlgCl p) T (o : PadicAlgCl p) := by
  simp [periodRingTensorMap]

/-- Galois equivariance of `periodRingTensorMap`. -/
theorem rTensor_toAlgHom_periodRingTensorMap {Γ T : Type*} [Group Γ]
    [MulSemiringAction Γ B] [SMulCommClass Γ ℚ_[p] B]
    [CommRing T] [Algebra ℚ_[p] T] [Algebra (PadicAlgCl p) T] [IsScalarTower ℚ_[p] (PadicAlgCl p) T]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (ι : WittVector p (PreTilt 𝓞_ℂ_[p] p) →ₐ[ℤ_[p]] B)
    (hι_gal : ∀ (g : Γ) (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)),
      g • ι w = ι (WittVector.map (PreTilt.map p (galoisEquiv (j g)).toRingHom) w))
    (O : PadicAlgCl.CoeffRing p) (g : Γ)
    (x : WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val) :
    (MulSemiringAction.toAlgHom ℚ_[p] B g).toLinearMap.rTensor T
        (periodRingTensorMap T ι O x) =
      periodRingTensorMap T ι O (TauCeti.WittVector.mapTensor p O.val
        (PreTilt.map p (galoisEquiv (j g)).toRingHom) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul w o => simp [TauCeti.WittVector.mapTensor_tmul, hι_gal]
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]

end PeriodRingMap

section AdmissibilityAndWeilPair

variable {p : ℕ} [Fact p.Prime] {Γ B T : Type*} [Group Γ] [TopologicalSpace Γ]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ν : Γ →* (PadicAlgCl p)ˣ}
  [CommRing B] [Algebra ℚ_[p] B] [Algebra ℤ_[p] B] [IsScalarTower ℤ_[p] ℚ_[p] B]
  [MulSemiringAction Γ B] [SMulCommClass Γ ℚ_[p] B]
  [CommRing T] [Algebra ℚ_[p] T] [Algebra (PadicAlgCl p) T] [IsScalarTower ℚ_[p] (PadicAlgCl p) T]

/-- Mapping the unramified period unit of `ν` into `B ⊗[ℚ_[p]] T` along a `Γ`- and
Frobenius-equivariant map `ι : W(PreTilt 𝓞_ℂ_[p] p) →ₐ[ℤ_[p]] B` produces a unit period fixed by
every Weil pair `(j s, k)` and scaled by `1 ⊗ ν g⁻¹` for `g` near `1`. -/
theorem exists_period_in_periodRing_of_character
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (hj : IsOpenEmbedding j) (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1)
    (ι : WittVector p (PreTilt 𝓞_ℂ_[p] p) →ₐ[ℤ_[p]] B)
    (hι_gal : ∀ (g : Γ) (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)),
      g • ι w = ι (WittVector.map (PreTilt.map p (galoisEquiv (j g)).toRingHom) w))
    (φ : B →ₐ[ℚ_[p]] B)
    (hι_frob : ∀ w : WittVector p (PreTilt 𝓞_ℂ_[p] p),
      φ (ι w) = ι (WittVector.frobeniusEquiv p (PreTilt 𝓞_ℂ_[p] p) w)) :
    ∃ z : B ⊗[ℚ_[p]] T,
      IsUnit z ∧
      (∀ (s : Γ) (k : ℕ),
        (PadicAlgCl.integerValuationSubring p).IsFrob
          (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ k) (j s)⁻¹ →
        ((φ ^ k).comp (MulSemiringAction.toAlgHom ℚ_[p] B s)).toLinearMap.rTensor T z = z) ∧
      ∀ᶠ g : Γ in 𝓝 1,
        (MulSemiringAction.toAlgHom ℚ_[p] B g).toLinearMap.rTensor T z =
          (1 : B) ⊗ₜ[ℚ_[p]] ((ν g⁻¹ : PadicAlgCl p) • (1 : T)) * z := by
  obtain ⟨O, y, hy, hweil, hnear⟩ := exists_period_of_character hj hν hν_inertia
  have hf_frob_one : ∀ x : WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val,
      φ.toLinearMap.rTensor T (periodRingTensorMap T ι O x) =
        periodRingTensorMap T ι O
          (TauCeti.WittVector.frobeniusTensor p (PreTilt 𝓞_ℂ_[p] p) O.val x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul w o => simp [TauCeti.WittVector.frobeniusTensor_tmul, hι_frob]
    | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  have hf_frob : ∀ (k : ℕ) (x : WittVector p (PreTilt 𝓞_ℂ_[p] p) ⊗[ℤ_[p]] O.val),
      (φ ^ k).toLinearMap.rTensor T (periodRingTensorMap T ι O x) =
        periodRingTensorMap T ι O
          ((TauCeti.WittVector.frobeniusTensor p (PreTilt 𝓞_ℂ_[p] p) O.val ^ k) x) := by
    intro k x
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, AlgHom.one_apply]
      exact LinearMap.rTensor_id_apply (R := ℚ_[p]) (M := T) (N := B) _
    | succ k ih =>
      have hmul : (φ * φ ^ k).toLinearMap = φ.toLinearMap.comp (φ ^ k).toLinearMap := rfl
      rw [pow_succ', pow_succ', hmul, LinearMap.rTensor_comp, LinearMap.comp_apply, ih,
        hf_frob_one]
      rfl
  refine ⟨periodRingTensorMap T ι O y, hy.map (periodRingTensorMap T ι O),
    fun s k hs ↦ ?_, hnear.mono fun g ⟨o, hline, ho⟩ ↦ ?_⟩
  · rw [AlgHom.comp_toLinearMap, LinearMap.rTensor_comp, LinearMap.comp_apply,
      rTensor_toAlgHom_periodRingTensorMap ι hι_gal, hf_frob, hweil (j s) k hs]
  · rw [rTensor_toAlgHom_periodRingTensorMap ι hι_gal, hline, map_mul, periodRingTensorMap_tmul,
      map_one, ho, Algebra.algebraMap_eq_smul_one]

/-- A scalar representation by a continuous character `ν : Γ →* (PadicAlgCl p)ˣ` trivial on inertia
near `1` is potentially `B`-admissible (the comparison map along `𝓝 1` is surjective) for every
period ring `B` receiving a `Γ`-equivariant map `ι : W(PreTilt 𝓞_ℂ_[p] p) →ₐ[ℤ_[p]] B`. -/
theorem periodComparisonFilter_surjective_of_unramified_char (E : Type*) [CommSemiring E]
    [Algebra E B] [SMulCommClass ℚ_[p] E B] [SMulCommClass Γ E B]
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (hj : IsOpenEmbedding j) (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1)
    (ι : WittVector p (PreTilt 𝓞_ℂ_[p] p) →ₐ[ℤ_[p]] B)
    (hι_gal : ∀ (g : Γ) (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)),
      g • ι w = ι (WittVector.map (PreTilt.map p (galoisEquiv (j g)).toRingHom) w))
    {ρ : Representation ℚ_[p] Γ T}
    (hρ : ∀ᶠ g in 𝓝 1, ∀ x : T, ρ g x = (ν g : PadicAlgCl p) • x) :
    Function.Surjective (ρ.periodComparisonFilter B E (𝓝 1)) := by
  obtain ⟨O, y, hy, -, hnear⟩ := exists_period_of_character hj hν hν_inertia
  refine Representation.periodComparisonFilter_surjective_of_unit_period B E
    (b := fun g ↦ (ν g⁻¹ : PadicAlgCl p)) (hy.map (periodRingTensorMap T ι O)) hρ
    (Eventually.of_forall fun g ↦ by simp)
    (hnear.mono fun g ⟨o, hline, ho⟩ ↦ ?_)
  rw [rTensor_toAlgHom_periodRingTensorMap ι hι_gal, hline, map_mul, periodRingTensorMap_tmul,
    map_one, ho, Algebra.algebraMap_eq_smul_one]

/-- For a Weil pair `(j s, k)` and a scalar representation `ρ g x = (ν g : PadicAlgCl p) • x` of an
unramified-near-`1` character `ν`, any `B`-linear endomorphism `β` of `B ⊗[ℚ_[p]] T` agreeing with
`(φ ^ k ∘ s) ⊗ ρ s` on `ρ.periodInvariantsFilter B E (𝓝 1)` equals multiplication by `ν s`. -/
theorem eq_lsmul_baseChange_of_unramified_char (E : Type*) [CommSemiring E]
    [Algebra E B] [SMulCommClass ℚ_[p] E B] [SMulCommClass Γ E B]
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (hj : IsOpenEmbedding j) (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1)
    (ι : WittVector p (PreTilt 𝓞_ℂ_[p] p) →ₐ[ℤ_[p]] B)
    (hι_gal : ∀ (g : Γ) (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)),
      g • ι w = ι (WittVector.map (PreTilt.map p (galoisEquiv (j g)).toRingHom) w))
    (φ : B →ₐ[ℚ_[p]] B)
    (hι_frob : ∀ w : WittVector p (PreTilt 𝓞_ℂ_[p] p),
      φ (ι w) = ι (WittVector.frobeniusEquiv p (PreTilt 𝓞_ℂ_[p] p) w))
    {ρ : Representation ℚ_[p] Γ T}
    (hρ : ∀ (g : Γ) (x : T), ρ g x = (ν g : PadicAlgCl p) • x)
    {s : Γ} {k : ℕ}
    (hs : (PadicAlgCl.integerValuationSubring p).IsFrob
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ k) (j s)⁻¹)
    {β : Module.End B (B ⊗[ℚ_[p]] T)}
    (hβ : ∀ x ∈ ρ.periodInvariantsFilter B E (𝓝 1),
      β x = TensorProduct.map
        ((φ ^ k).comp (MulSemiringAction.toAlgHom ℚ_[p] B s)).toLinearMap (ρ s) x) :
    β = (Algebra.lsmul ℚ_[p] ℚ_[p] T (ν s : PadicAlgCl p)).baseChange B := by
  obtain ⟨z, hz_unit, hweil, hnear⟩ :=
    exists_period_in_periodRing_of_character (B := B) (T := T) hj hν hν_inertia ι hι_gal φ hι_frob
  refine Algebra.TensorProduct.eq_lsmul_baseChange_of_unit_period (hρ s) hz_unit (hweil s k hs)
    fun x ↦ hβ _ ?_
  exact Representation.one_tmul_mul_mem_periodInvariantsFilter B E
    (Eventually.of_forall hρ) (Eventually.of_forall fun g ↦ by simp) hnear x

/-- Under the hypotheses of `eq_lsmul_baseChange_of_unramified_char`, the linear polynomial
`X - C (ν s : PadicAlgCl p)` annihilates `β`. -/
theorem eval₂_X_sub_C_eq_zero_of_unramified_char (E : Type*) [CommSemiring E]
    [Algebra E B] [SMulCommClass ℚ_[p] E B] [SMulCommClass Γ E B]
    [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]
    (hj : IsOpenEmbedding j) (hν : Continuous ν)
    (hν_inertia : ∀ᶠ g : Γ in 𝓝 1,
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 1 (j g)⁻¹ → ν g = 1)
    (ι : WittVector p (PreTilt 𝓞_ℂ_[p] p) →ₐ[ℤ_[p]] B)
    (hι_gal : ∀ (g : Γ) (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)),
      g • ι w = ι (WittVector.map (PreTilt.map p (galoisEquiv (j g)).toRingHom) w))
    (φ : B →ₐ[ℚ_[p]] B)
    (hι_frob : ∀ w : WittVector p (PreTilt 𝓞_ℂ_[p] p),
      φ (ι w) = ι (WittVector.frobeniusEquiv p (PreTilt 𝓞_ℂ_[p] p) w))
    {ρ : Representation ℚ_[p] Γ T}
    (hρ : ∀ (g : Γ) (x : T), ρ g x = (ν g : PadicAlgCl p) • x)
    {s : Γ} {k : ℕ}
    (hs : (PadicAlgCl.integerValuationSubring p).IsFrob
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ k) (j s)⁻¹)
    {β : Module.End B (B ⊗[ℚ_[p]] T)}
    (hβ : ∀ x ∈ ρ.periodInvariantsFilter B E (𝓝 1),
      β x = TensorProduct.map
        ((φ ^ k).comp (MulSemiringAction.toAlgHom ℚ_[p] B s)).toLinearMap (ρ s) x) :
    (X - C (ν s : PadicAlgCl p)).eval₂
      ((Module.End.baseChangeHom ℚ_[p] B T).comp
        (Algebra.lsmul ℚ_[p] ℚ_[p] T)).toRingHom β = 0 := by
  rw [eq_lsmul_baseChange_of_unramified_char E hj hν hν_inertia ι hι_gal φ hι_frob hρ hs hβ,
    eval₂_sub, eval₂_X, eval₂_C]
  exact sub_self _

end AdmissibilityAndWeilPair

end TauCeti.PadicComplexInt
