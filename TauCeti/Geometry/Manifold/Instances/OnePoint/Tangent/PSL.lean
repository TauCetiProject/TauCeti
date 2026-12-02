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
satisfy the usual opposite-bracket identity, and the equivalence commutes with the native
sphere–projective line biholomorphism. Under `OnePoint.holomorphicVectorFieldsEquiv` the affine
polynomial is `a + b z + c z²`, where `a`, `b` and `c` are the coefficients of degrees zero,
one and two. Its inverted-frame coefficient is `-(a w² + b w + c)`, including at infinity.

## Main declarations

- `OnePoint.pslLieEquivHolomorphicVectorFields`: the equivalence from the actual infinitesimal
  projective special linear action to the holomorphic tangent fields.
- `OnePoint.mlieBracket_pslLieEquivHolomorphicVectorFields`:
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

open Function Manifold Matrix TauCeti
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
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := IT) (OnePoint.pslDiffeomorphDistinctTriples b 1)
      ((OnePoint.pslDiffeomorphDistinctTriples b).mfderivToContinuousLinearEquiv (by simp) 1 v) =
      fun i ↦ (pslFundamentalMap v : Sphere → ℂ) (b.val i) := by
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
  let e := TauCeti.Manifold.tangentSpaceOpenEquiv (I := IT) (Φ 1)
  have h := tripleOrbitDerivative b v
  rw [hv] at h
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply] at h
  refine dΦ.injective (e.injective (h.trans ?_))
  rw [map_zero, map_zero]
  exact Pi.zero_def.symm

/-- The Lie algebra of the actual analytic Möbius group identifies with the native holomorphic
vector fields by taking the fundamental field of each Lie-algebra vector. -/
def pslLieEquivHolomorphicVectorFields :
    GroupLieAlgebra IG G ≃ₗ[ℂ] OnePoint.holomorphicVectorFields :=
  LinearMap.linearEquivOfInjective pslFundamentalMap pslFundamentalMap_injective <| by
    rw [OnePoint.finrank_holomorphicVectorFields]
    exact (tangentSpaceCastModel IG (1 : G)).toLinearEquiv.finrank_eq.trans (by simp)

/-- The equivalence takes each Lie-algebra vector to its fundamental vector field. -/
@[simp]
theorem coe_pslLieEquivHolomorphicVectorFields (v : GroupLieAlgebra IG G) :
    (pslLieEquivHolomorphicVectorFields v : Sphere → ℂ) =
      fun x ↦ fundamentalVectorField IC v x := by
  simp only [pslLieEquivHolomorphicVectorFields, LinearMap.linearEquivOfInjective_apply,
    pslFundamentalMap, LinearMap.coe_mk, AddHom.coe_mk]
  -- The two sides differ only in reading `TangentSpace 𝓘(ℂ) x` as `ℂ`.
  rfl

/-- The equivalence takes precisely the differential at the identity of the actual action. -/
theorem pslLieEquivHolomorphicVectorFields_apply (v : GroupLieAlgebra IG G) (x : Sphere) :
    (pslLieEquivHolomorphicVectorFields v : Sphere → ℂ) x =
      mfderiv IG IC (fun g : G ↦ g • x) 1 v :=
  (congrFun (coe_pslLieEquivHolomorphicVectorFields v) x).trans
    (fundamentalVectorField_apply (I' := IC) v x)

/-- The holomorphic fundamental fields of the left action carry the opposite Lie bracket. -/
theorem mlieBracket_pslLieEquivHolomorphicVectorFields (v w : GroupLieAlgebra IG G) :
    VectorField.mlieBracket IC
      (fun x : Sphere ↦ (pslLieEquivHolomorphicVectorFields v : Sphere → ℂ) x)
      (fun x : Sphere ↦ (pslLieEquivHolomorphicVectorFields w : Sphere → ℂ) x) =
      -(fun x : Sphere ↦ (pslLieEquivHolomorphicVectorFields ⁅v, w⁆ : Sphere → ℂ) x) := by
  simp only [coe_pslLieEquivHolomorphicVectorFields]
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
  rw [coe_pslLieEquivHolomorphicVectorFields]
  let e := diffeomorphProjectivization ℂ ω
  have horbit : MDifferentiableAt IG IC (fun g : G ↦ g • x) 1 :=
    (ContMDiffSMul.contMDiff_smul_const (n := ω) x).mdifferentiableAt (by simp)
  exact mfderiv_fundamentalVectorField_of_map_smul
    (e.contMDiff.mdifferentiableAt (by simp)) horbit
    (fun g ↦ by
      simpa only [e, coe_diffeomorphProjectivization] using
        (equivProjectivization_psl_smul (g := g) x)) v

end OnePoint
