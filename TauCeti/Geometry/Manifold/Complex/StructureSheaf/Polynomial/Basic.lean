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

Global holomorphic functions `g 0, …, g (n - 1)` on a complex manifold `X` are the coordinates of a
holomorphic map `X → ℂⁿ` (`TauCeti.holomorphicStructureSheaf.toAffineSpace`), along which the
holomorphic function of a polynomial `p` pulls back to `p(g)`
(`TauCeti.holomorphicStructureSheaf.precompTop_toAffineSpace_polynomialToHolomorphic`). For the
functions of polynomials `P₀, …, Pₘ₋₁` in `ℂ[X₀, …, Xₙ₋₁]`, this is the polynomial map `ℂⁿ → ℂᵐ`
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

namespace TauCeti.holomorphicStructureSheaf

open ComplexAnalyticSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {𝓜 : ModelWithCorners ℂ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  (g : Fin n → (holomorphicStructureSheaf 𝓜 X).presheaf.obj (op ⊤))

/-- **The map to `ℂⁿ` with given holomorphic coordinates.** Global holomorphic functions
`g 0, …, g (n - 1)` on `X` are the coordinates of a map from `X` to `ℂⁿ`, regarded as the open
subset `⊤` on which the holomorphic functions of polynomials are defined. For the functions of
polynomials on `ℂᵐ`, this is `TauCeti.ComplexAnalyticSpace.polynomialMapTop`. -/
def toAffineSpace (x : X) : (⊤ : Opens (Fin n → ℂ)) :=
  ⟨fun i ↦ g i ⟨x, trivial⟩, trivial⟩

/-- The coordinates of `toAffineSpace g` are the functions `g i`. -/
@[simp]
theorem coe_toAffineSpace (x : X) :
    (toAffineSpace g x : Fin n → ℂ) = fun i ↦ g i ⟨x, trivial⟩ := (rfl)

/-- The map with holomorphic coordinates `g i` is holomorphic. -/
theorem contMDiff_toAffineSpace : ContMDiff 𝓜 𝓘(ℂ, Fin n → ℂ) ω (toAffineSpace g) :=
  (ContMDiff.subtypeVal_comp_iff ⊤ _).mp (contMDiff_pi_module_iff.mpr fun i ↦
    (contMDiff (g i)).comp
      ((ContMDiff.subtypeVal_comp_iff ⊤ fun x ↦ ⟨x, trivial⟩).mp contMDiff_id))

/-- Pulling the holomorphic function of a polynomial `p` back along the map with coordinates `g i`
gives `p(g 0, …, g (n - 1))`. -/
theorem precompTop_toAffineSpace_polynomialToHolomorphic (p : MvPolynomial (Fin n) ℂ) :
    precompTop 𝓜 X (toAffineSpace g) (contMDiff_toAffineSpace g) (polynomialToHolomorphic n p) =
      MvPolynomial.aeval (R := ℂ) g p := by
  -- Pulling back preserves constants, so it is a `ℂ`-algebra map and commutes with `aeval`; it
  -- sends the coordinate functions to the `g i`.
  let φ : _ →ₐ[ℂ] (holomorphicStructureSheaf 𝓜 X).presheaf.obj (op ⊤) :=
    { precompTop 𝓜 X (toAffineSpace g) (contMDiff_toAffineSpace g) with
      commutes' c := ext fun x ↦ (precompTop_apply 𝓜 X _ _ _ x).trans
        ((algebraMap_apply _ c _).trans (algebraMap_apply _ c x).symm) }
  refine (MvPolynomial.comp_aeval_apply _ φ p).trans
    (congrArg (MvPolynomial.aeval · p) (funext fun i ↦ ext fun x ↦ ?_))
  exact (precompTop_apply 𝓜 X _ _ _ x).trans (holomorphicCoordinate_apply i _)

end TauCeti.holomorphicStructureSheaf

namespace TauCeti.ComplexAnalyticSpace

open holomorphicStructureSheaf

variable {m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ)

/-- The polynomial map `ℂⁿ → ℂᵐ` with coordinate functions `P`, as a map between the top open
subsets, the ambient spaces of the affine analytic models. It is the map whose holomorphic
coordinates are the functions of the polynomials `P j`. -/
def polynomialMapTop : (⊤ : Opens (Fin n → ℂ)) → (⊤ : Opens (Fin m → ℂ)) :=
  toAffineSpace fun j ↦ polynomialToHolomorphic n (P j)

/-- The polynomial map with coordinates `P` is the map whose holomorphic coordinates are the
functions of the polynomials `P j`. -/
theorem polynomialMapTop_eq_toAffineSpace :
    polynomialMapTop P = toAffineSpace fun j ↦ polynomialToHolomorphic n (P j) :=
  (rfl)

/-- `polynomialMapTop P` evaluates the polynomials `P j`. -/
@[simp]
theorem coe_polynomialMapTop (x : (⊤ : Opens (Fin n → ℂ))) :
    (polynomialMapTop P x : Fin m → ℂ) = fun j ↦ MvPolynomial.eval x.val (P j) :=
  funext fun j ↦ (P j).polynomialToHolomorphic_apply x

/-- A polynomial map is holomorphic. -/
theorem contMDiff_polynomialMapTop :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω (polynomialMapTop P) :=
  contMDiff_toAffineSpace _

/-- Pulling back the holomorphic function of a polynomial `q` along the polynomial map with
coordinates `P` gives the holomorphic function of the substitution `q(P)`. -/
@[simp]
theorem precompTop_polynomialMapTop_polynomialToHolomorphic (q : MvPolynomial (Fin m) ℂ) :
    precompTop _ _ (polynomialMapTop P) (contMDiff_polynomialMapTop P)
        (polynomialToHolomorphic m q) =
      polynomialToHolomorphic n (MvPolynomial.aeval P q) :=
  (precompTop_toAffineSpace_polynomialToHolomorphic _ q).trans
    (MvPolynomial.comp_aeval_apply P (polynomialToHolomorphic n) q).symm

end TauCeti.ComplexAnalyticSpace
