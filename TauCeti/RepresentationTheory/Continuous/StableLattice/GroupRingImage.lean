/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.StableLattice.CoeffRing
public import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Finite free group-ring quotients for a family of p-adic representations

Adapted from the common quotient construction in
`src/Lib/PadicHodge/Limit/CrystallineLimit.lean` of the community Riemann Hypothesis project
at `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Matrix Module Submodule

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {G κ : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Finite κ] {n : κ → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

local notation "k" => PadicAlgCl p
local notation "Zₚ" => ℤ_[p]
local notation "H" => MonoidAlgebra ℤ_[p] G
local notation "Mat" i => Matrix (n i) (n i) k

/-- The joint group-ring image of finitely many continuous matrix representations of a compact
group over the p-adic algebraic closure is a finite module over the p-adic integers. -/
theorem finite_range_groupRing_family
    (ρ : ∀ i, G →* Mat i) (hρ : ∀ i, Continuous (ρ i)) :
    Module.Finite Zₚ (AlgHom.pi (fun i ↦ MonoidAlgebra.lift Zₚ (Mat i) G (ρ i))).range := by
  let Φ : H →ₐ[Zₚ] ∀ i, Mat i := AlgHom.pi fun i ↦ MonoidAlgebra.lift Zₚ (Mat i) G (ρ i)
  choose O ν hν using fun i ↦ (PadicAlgCl.CoeffRing.eventually_exists_isLatticeIn (hρ i)).exists
  choose P hP using fun i ↦ MonoidHom.isLatticeIn_iff.1 (hν i)
  let incl (i : κ) : Matrix (n i) (n i) (O i).val →ₗ[Zₚ] Mat i :=
    (LinearMap.mulLeft Zₚ (P i).val).comp <|
      (LinearMap.mulRight Zₚ (P i)⁻¹.val).comp (O i).val.val.toLinearMap.mapMatrix
  let f (i : κ) : H →ₐ[Zₚ] Matrix (n i) (n i) (O i).val :=
    MonoidAlgebra.lift Zₚ _ G (ν i)
  classical
  let := Fintype.ofFinite κ
  refine Finite.of_fg ((fg_pi fun i ↦ fg_range (incl i)).of_le (S := Φ.range.toSubmodule) ?_)
  rintro _ ⟨y, rfl⟩ i -
  refine ⟨f i y, ?_⟩
  induction y using MonoidAlgebra.induction_on with
  | of g =>
    simp only [f, Φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.pi_apply,
      MonoidAlgebra.lift_of, incl, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.mapMatrix_apply]
    change (P i).val * (((ν i g).map (algebraMap (O i).val k)) * (P i)⁻¹.val) = ρ i g
    rw [← hP]
    let a : Mat i := (P i).val
    let b : Mat i := (P i)⁻¹.val
    have hab : a * b = 1 := by
      dsimp only [a, b]
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc
      a * (b * ρ i g * a * b) = (a * b) * ρ i g * (a * b) := by simp only [mul_assoc]
      _ = ρ i g := by rw [hab, one_mul, mul_one]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | smul r y hy =>
    change incl i (f i (r • y)) = Φ (r • y) i
    rw [map_smul, map_smul, map_smul, Pi.smul_apply, hy]
    rfl

/-- The joint group-ring image is free over the p-adic integers because it sits in a
product of matrix spaces over the p-adic algebraic closure. -/
theorem free_range_groupRing_family
    (ρ : ∀ i, G →* Mat i) (hρ : ∀ i, Continuous (ρ i)) :
    Free Zₚ (AlgHom.pi (fun i ↦ MonoidAlgebra.lift Zₚ (Mat i) G (ρ i))).range := by
  have := finite_range_groupRing_family ρ hρ
  let : FaithfulSMul Zₚ k := (faithfulSMul_iff_algebraMap_injective Zₚ k).2 (by
    rw [IsScalarTower.algebraMap_eq Zₚ ℚ_[p] k]
    exact (algebraMap ℚ_[p] k).injective.comp (FaithfulSMul.algebraMap_injective Zₚ ℚ_[p]))
  have : Module.IsTorsionFree Zₚ (∀ i, Mat i) :=
    Module.IsTorsionFree.trans_faithfulSMul Zₚ k _
  exact Module.free_of_finite_type_torsion_free'

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Finite κ] in
/-- The canonical quotient to the joint image has exactly the common kernel of the
representations of the group ring. -/
theorem groupRingFamily_rangeRestrict_eq_zero_iff (ρ : ∀ i, G →* Mat i) (y : H) :
    (AlgHom.pi (fun i ↦ MonoidAlgebra.lift Zₚ (Mat i) G (ρ i))).rangeRestrict y = 0 ↔
      ∀ i, MonoidAlgebra.lift Zₚ (Mat i) G (ρ i) y = 0 := by
  rw [Subtype.ext_iff]
  change (fun i ↦ MonoidAlgebra.lift Zₚ (Mat i) G (ρ i) y) = 0 ↔ _
  exact funext_iff

end TauCeti
