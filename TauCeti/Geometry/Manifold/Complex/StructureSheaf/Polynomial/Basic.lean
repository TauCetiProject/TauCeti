/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Germ

import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Polynomials as holomorphic functions

`TauCeti.ComplexAnalyticSpace.polynomialToHolomorphic` evaluates polynomials in the coordinate
sections of the holomorphic structure sheaf using `MvPolynomial.aeval`.
`TauCeti.ComplexAnalyticSpace.polynomialToHolomorphic_X` computes the section of a variable,
and `MvPolynomial.polynomialToHolomorphic_apply` computes any polynomial section at a point.
`TauCeti.ComplexAnalyticSpace.holomorphicGerm` takes the germ at a point of the section of a
polynomial.
Near each point, the section of a polynomial is the evaluation of the polynomial
(`MvPolynomial.toFilterGerm_germ_polynomialToHolomorphic`).

Polynomials `P₀, …, Pₘ₋₁` in `ℂ[X₀, …, Xₙ₋₁]` define a holomorphic map `ℂⁿ → ℂᵐ`
(`TauCeti.ComplexAnalyticSpace.polynomialMapTop`), which pulls the holomorphic function of a
polynomial `q` back to that of the substitution `q(P)`
(`TauCeti.ComplexAnalyticSpace.precompTop_polynomialMapTop_polynomialToHolomorphic`).
-/

public noncomputable section

open CategoryTheory Opposite TauCeti TopologicalSpace Topology
open scoped Manifold
open scoped ContDiff

variable {n : ℕ}

local notation "𝒫" => MvPolynomial (Fin n) ℂ
local notation "𝒰" => (⊤ : Opens (Fin n → ℂ))

namespace TauCeti.ComplexAnalyticSpace

/-- The holomorphic coordinate section on complex affine space. -/
def holomorphicCoordinate (i : Fin n) :
    (holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) 𝒰).presheaf.obj (op ⊤) :=
  holomorphicStructureSheaf.ofContMDiff (fun x ↦ x.val.val i)
    (((ContinuousLinearMap.proj (R := ℂ) i : (Fin n → ℂ) →L[ℂ] ℂ).contDiff.contMDiff).comp
      (contMDiff_subtypeVal.comp contMDiff_subtypeVal))

/-- A holomorphic coordinate section evaluates to the corresponding coordinate of the point. -/
@[simp]
theorem holomorphicCoordinate_apply (i : Fin n) (x : 𝒰) :
    holomorphicStructureSheaf.toFun (no_index 𝓘(ℂ, Fin n → ℂ)) (no_index 𝒰) (no_index (op ⊤))
      (no_index (holomorphicCoordinate i)) (no_index ⟨x, trivial⟩) = x.val i :=
  holomorphicStructureSheaf.ofContMDiff_apply _ _ _

/-- Polynomial evaluation as global holomorphic functions on complex affine space. -/
def polynomialToHolomorphic (n : ℕ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ]
      (holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) (⊤ : Opens (Fin n → ℂ))).presheaf.obj (op ⊤) :=
  MvPolynomial.aeval holomorphicCoordinate

/-- A variable evaluates to its holomorphic coordinate section. -/
-- Match before simplifying the coercions of the section ring.
@[simp↓]
theorem polynomialToHolomorphic_X (i : Fin n) :
    polynomialToHolomorphic n (MvPolynomial.X i) = holomorphicCoordinate i :=
  MvPolynomial.aeval_X _ _

/-- The germ at `z` of the holomorphic function of a polynomial. -/
def holomorphicGerm (z : 𝒰) :
    MvPolynomial (Fin n) ℂ →+* (holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) 𝒰).presheaf.stalk z :=
  (ConcreteCategory.hom ((holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) 𝒰).presheaf.Γgerm z)).comp
    (polynomialToHolomorphic n).toRingHom

/-- The germ of a polynomial is the germ at `z` of its holomorphic function. -/
theorem holomorphicGerm_apply (z : 𝒰) (p : 𝒫) :
    holomorphicGerm z p = (holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) 𝒰).presheaf.Γgerm z
      (polynomialToHolomorphic n p) :=
  (rfl)

end TauCeti.ComplexAnalyticSpace

open TauCeti.ComplexAnalyticSpace

namespace MvPolynomial

/-- The holomorphic section attached to a polynomial evaluates to its value at each point. -/
-- Index on evaluation across the unexposed section carrier and its dependent opens.
@[simp]
theorem polynomialToHolomorphic_apply (p : 𝒫) (x : 𝒰) :
    holomorphicStructureSheaf.toFun (no_index 𝓘(ℂ, Fin n → ℂ)) (no_index 𝒰) (no_index (op ⊤))
      (no_index (polynomialToHolomorphic n p)) (no_index ⟨x, trivial⟩) =
        MvPolynomial.eval x.val p := by
  rw [← holomorphicStructureSheaf.evalTopAlgHom_apply 𝓘(ℂ, Fin n → ℂ) 𝒰 x,
    polynomialToHolomorphic, MvPolynomial.comp_aeval_apply, ← MvPolynomial.aeval_eq_eval]
  apply congrArg (fun coords : Fin n → ℂ ↦ MvPolynomial.aeval coords p)
  exact funext fun i ↦
    (holomorphicStructureSheaf.evalTopAlgHom_apply _ _ _ _).trans (holomorphicCoordinate_apply i x)

/-- The germ at a point of the holomorphic section attached to a polynomial is the germ of the
evaluation of the polynomial. -/
theorem toFilterGerm_germ_polynomialToHolomorphic (p : 𝒫) (x : 𝒰) :
    holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, Fin n → ℂ) 𝒰 x (𝓝 x) le_rfl
        ((holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) 𝒰).presheaf.germ ⊤ x trivial
          (polynomialToHolomorphic n p)) =
      (fun y : 𝒰 ↦ MvPolynomial.eval y.val p) :=
  holomorphicStructureSheaf.toFilterGerm_germ le_rfl trivial _ _
    fun y ↦ p.polynomialToHolomorphic_apply y.val

end MvPolynomial

namespace TauCeti.ComplexAnalyticSpace

open holomorphicStructureSheaf

variable {m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ)

/-- The polynomial map `ℂⁿ → ℂᵐ` with coordinate functions `P`, as a map between the top open
subsets, the ambient spaces of the affine analytic models. -/
def polynomialMapTop : (⊤ : Opens (Fin n → ℂ)) → (⊤ : Opens (Fin m → ℂ)) :=
  fun x ↦ ⟨fun j ↦ MvPolynomial.eval x.val (P j), trivial⟩

/-- `polynomialMapTop P` evaluates the polynomials `P j`. -/
@[simp]
theorem coe_polynomialMapTop (x : (⊤ : Opens (Fin n → ℂ))) :
    (polynomialMapTop P x : Fin m → ℂ) = fun j ↦ MvPolynomial.eval x.val (P j) :=
  (rfl)

/-- A polynomial map is holomorphic. -/
theorem contMDiff_polynomialMapTop :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω (polynomialMapTop P) :=
  (ContMDiff.subtypeVal_comp_iff ⊤ _).mp
    ((contDiff_pi.mpr fun j ↦ (AnalyticOnNhd.eval_mvPolynomial (P j)).contDiff).contMDiff.comp
      contMDiff_subtypeVal)

/-- Pulling back the holomorphic function of a polynomial `q` along the polynomial map with
coordinates `P` gives the holomorphic function of the substitution `q(P)`. -/
@[simp]
theorem precompTop_polynomialMapTop_polynomialToHolomorphic (q : MvPolynomial (Fin m) ℂ) :
    precompTop _ _ (polynomialMapTop P) (contMDiff_polynomialMapTop P)
        (polynomialToHolomorphic m q) =
      polynomialToHolomorphic n (MvPolynomial.aeval P q) :=
  holomorphicStructureSheaf.ext fun x ↦ by
    rw [precompTop_apply _ _ _ (contMDiff_polynomialMapTop P), q.polynomialToHolomorphic_apply,
      (MvPolynomial.aeval P q).polynomialToHolomorphic_apply, coe_polynomialMapTop,
      ← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply]

end TauCeti.ComplexAnalyticSpace
