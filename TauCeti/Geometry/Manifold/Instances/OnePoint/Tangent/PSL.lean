/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization
public import TauCeti.Geometry.Manifold.Instances.OnePoint.PSLAction
public import TauCeti.Geometry.Manifold.Instances.OnePoint.VectorField
public import TauCeti.Geometry.Manifold.Instances.SpecialLinearGroup
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Instances.OnePoint.Triple.Biholomorphism
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The infinitesimal Möbius action on the sphere

Differentiating the actual analytic PSL action gives all holomorphic vector fields on the
sphere. The derivative of the ordered triple orbit biholomorphism gives injectivity, and the
source and target both have complex dimension three. The fundamental fields of the left action
satisfy the usual opposite-bracket identity. The equivalence reads through the affine and
inverted tangent frames and commutes with the native sphere–projective line biholomorphism.

## Main declarations

- `OnePoint.pslLieEquivHolomorphicVectorFields`: the equivalence from the actual infinitesimal
  projective special linear action to the holomorphic tangent fields.
- `OnePoint.pslLieEquivHolomorphicVectorFields_bracket`:
  the opposite-bracket law of the left action.
- `OnePoint.mfderiv_diffeomorphProjectivization_pslLieEquivHolomorphicVectorFields`:
  compatibility with the infinitesimal action on the complex projective line.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §§1.5 and 2.
* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in Mathematics
  218, Springer, 2013, Chapter 20.
-/

public noncomputable section

open Bundle Function Manifold Matrix Module TauCeti
open scoped ContDiff Manifold MatrixGroups

namespace OnePoint

local notation "Sphere" => OnePoint ℂ
local notation "G" => PSL(2, ℂ)
local notation "IG" => 𝓘(ℂ, SpecialLinearGroup.Model (Fin 2) ℂ)
local notation "IC" => 𝓘(ℂ)
local notation "IT" => ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ)

private theorem fundamental_mem_holomorphicVectorFields (v : GroupLieAlgebra IG G) :
    (fun x : Sphere ↦ (fundamentalVectorField IC v x : ℂ)) ∈
      OnePoint.holomorphicVectorFields := by
  apply OnePoint.mem_holomorphicVectorFields.2
  exact (contMDiff_fundamentalVectorField (I' := IC) (M := Sphere)
    (m := 1) (n := ω) le_top v).mdifferentiable (by simp)

/-- The complex-linear map obtained by differentiating the actual Möbius action at the identity. -/
private def pslFundamentalMap : GroupLieAlgebra IG G →ₗ[ℂ] OnePoint.holomorphicVectorFields where
  toFun v := ⟨fun x ↦ fundamentalVectorField IC v x, fundamental_mem_holomorphicVectorFields v⟩
  map_add' v w := Subtype.ext (fundamentalVectorField_add (I' := IC) (M := Sphere) v w)
  map_smul' c v := Subtype.ext (fundamentalVectorField_smul (I' := IC) (M := Sphere) c v)

private theorem tripleOrbitDerivative (b : OnePoint.distinctTriples ℂ) (v : GroupLieAlgebra IG G) :
    let Φ := OnePoint.pslDiffeomorphDistinctTriples b
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := IT) (Φ 1)
      (Φ.mfderivToContinuousLinearEquiv (by simp) 1 v) =
      fun i ↦ (pslFundamentalMap v : Sphere → ℂ) (b.val i) := by
  dsimp only
  let Φ := OnePoint.pslDiffeomorphDistinctTriples b
  rw [Diffeomorph.mfderivToContinuousLinearEquiv_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    ← TauCeti.Manifold.mfderiv_subtype_val_comp_apply (f := ⇑Φ)]
  have hΦ : ((Subtype.val : OnePoint.distinctTriples ℂ → (Fin 3 → Sphere)) ∘ ⇑Φ) =
      fun (g : G) i ↦ g • b.val i :=
    funext fun g ↦ funext (OnePoint.pslDiffeomorphDistinctTriples_apply_coe b g)
  rw [hΦ, TauCeti.mfderiv_pi]
  · funext i
    exact (fundamentalVectorField_apply (I' := IC) v (b.val i)).symm
  · intro i
    exact (ContMDiffSMul.contMDiff_smul_const (n := ω) (b.val i)).mdifferentiableAt (by simp)

private theorem pslFundamentalMap_injective : Injective pslFundamentalMap := by
  apply (injective_iff_map_eq_zero pslFundamentalMap).2
  intro v hv
  let b : OnePoint.distinctTriples ℂ :=
    ⟨OnePoint.zeroOneInftyTriple ℂ,
      OnePoint.mem_distinctTriples.2 (OnePoint.zeroOneInftyTriple ℂ).property⟩
  let Φ := OnePoint.pslDiffeomorphDistinctTriples b
  let dΦ := Φ.mfderivToContinuousLinearEquiv (by simp) (1 : G)
  have h := tripleOrbitDerivative b v
  change TauCeti.Manifold.tangentSpaceOpenEquiv (I := IT) (Φ 1) (dΦ v) =
    fun i ↦ (pslFundamentalMap v : Sphere → ℂ) (b.val i) at h
  rw [hv] at h
  apply dΦ.injective
  apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := IT) (Φ 1)).injective
  rw [h, map_zero, map_zero]
  rfl

/-- The Lie algebra of the actual analytic Möbius group identifies with the native holomorphic
vector fields by taking the fundamental field of each Lie-algebra vector. -/
def pslLieEquivHolomorphicVectorFields :
    GroupLieAlgebra IG G ≃ₗ[ℂ] OnePoint.holomorphicVectorFields := by
  letI : FiniteDimensional ℂ OnePoint.holomorphicVectorFields :=
    FiniteDimensional.of_injective OnePoint.holomorphicVectorFieldsEquiv.toLinearMap
      OnePoint.holomorphicVectorFieldsEquiv.injective
  refine LinearMap.linearEquivOfInjective pslFundamentalMap pslFundamentalMap_injective ?_
  rw [OnePoint.finrank_holomorphicVectorFields]
  change Module.finrank ℂ (SpecialLinearGroup.Model (Fin 2) ℂ) = 3
  simp

/-- The equivalence takes precisely the differential at the identity of the actual action. -/
theorem pslLieEquivHolomorphicVectorFields_apply (v : GroupLieAlgebra IG G) (x : Sphere) :
    (pslLieEquivHolomorphicVectorFields v : Sphere → ℂ) x =
      mfderiv IG IC (fun g : G ↦ g • x) 1 v :=
  fundamentalVectorField_apply (I' := IC) v x

/-- The holomorphic fundamental fields of the left action carry the opposite Lie bracket. -/
theorem pslLieEquivHolomorphicVectorFields_bracket (v w : GroupLieAlgebra IG G) :
    VectorField.mlieBracket IC
      (fun x : Sphere ↦ (pslLieEquivHolomorphicVectorFields v : Sphere → ℂ) x)
      (fun x : Sphere ↦ (pslLieEquivHolomorphicVectorFields w : Sphere → ℂ) x) =
      -(fun x : Sphere ↦ (pslLieEquivHolomorphicVectorFields ⁅v, w⁆ : Sphere → ℂ) x) := by
  exact mlieBracket_fundamentalVectorField (I' := IC) (M := Sphere) v w

local notation "PLine" => Projectivization ℂ (Fin 2 → ℂ)
local notation "IP" => 𝓘(ℂ, Fin 1 → ℂ)

/-- The native sphere–projective line biholomorphism intertwines the differential of the actual
Möbius action at the identity on both carriers. -/
theorem mfderiv_diffeomorphProjectivization_pslLieEquivHolomorphicVectorFields
    (v : GroupLieAlgebra IG G) (x : Sphere) :
    mfderiv IC IP (diffeomorphProjectivization ℂ ω) x
        ((pslLieEquivHolomorphicVectorFields v : Sphere → ℂ) x) =
      fundamentalVectorField IP v (diffeomorphProjectivization ℂ ω x : PLine) := by
  let e := diffeomorphProjectivization ℂ ω
  have horbit : MDifferentiableAt IG IC (fun g : G ↦ g • x) 1 :=
    (ContMDiffSMul.contMDiff_smul_const (n := ω) x).mdifferentiableAt (by simp)
  exact mfderiv_fundamentalVectorField_of_map_smul
    (e.contMDiff.mdifferentiableAt (by simp)) horbit
    (fun g ↦ by
      simpa only [e, coe_diffeomorphProjectivization] using
        (equivProjectivization_psl_smul (g := g) x)) v

/-- The fundamental field reads as its polynomial through the native affine tangent frame. -/
theorem pslLieEquivHolomorphicVectorFields_affine (v : GroupLieAlgebra IG G) (z₀ z : ℂ) :
    (trivializationAt ℂ (TangentSpace IC) (z₀ : Sphere)
      ⟨(z : Sphere), (pslLieEquivHolomorphicVectorFields v : Sphere → ℂ) z⟩).2 =
      (holomorphicVectorFieldsEquiv (pslLieEquivHolomorphicVectorFields v) : Polynomial ℂ).eval z :=
  (trivializationAt_coe_apply_coe z₀ z _).trans
    (eval_holomorphicVectorFieldsEquiv_apply (pslLieEquivHolomorphicVectorFields v) z).symm

/-- The fundamental field of a Möbius tangent vector reads as `-(a w² + b w + c)` in the
native inverted frame, including at infinity. -/
theorem pslLieEquivHolomorphicVectorFields_inverted (v : GroupLieAlgebra IG G) (w : ℂ) :
    let P := (holomorphicVectorFieldsEquiv (pslLieEquivHolomorphicVectorFields v) : Polynomial ℂ)
    invChartCoeff (pslLieEquivHolomorphicVectorFields v) w =
      -(P.coeff 0 * w ^ 2 + P.coeff 1 * w + P.coeff 2) := by
  let X := pslLieEquivHolomorphicVectorFields v
  let P := holomorphicVectorFieldsEquiv X
  have h := coe_holomorphicVectorFieldsEquiv_symm_apply P
  rw [show holomorphicVectorFieldsEquiv.symm P = X from
    holomorphicVectorFieldsEquiv.symm_apply_apply X] at h
  change invChartCoeff (X : Sphere → ℂ) w = _
  rw [h]
  exact invChartCoeff_polynomialVectorField P.property w

end OnePoint
