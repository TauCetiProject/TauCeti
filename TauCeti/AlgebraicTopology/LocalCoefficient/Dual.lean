/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.AlgebraicTopology.LocalCoefficient

/-!
# The dual of a local coefficient system

Let `L` be a local coefficient system of modules over a commutative ring `R` on a space `X`, a
functor from the fundamental groupoid of `X` to `R`-modules. Its **dual** `L^∨`
(`TauCeti.LocalCoefficientSystem.dual`) has fibre `Hom_R(L(x), R)` at `x`, and transports a linear
form along a path class `γ` from `x` to `y` by precomposing it with transport in `L` along the
reversed path:

`transport L^∨ γ = ((transport L γ)⁻¹)^*` (`TauCeti.LocalCoefficientSystem.transport_dual`).

Equivalently, transport in `L^∨` and in `L` preserve the evaluation pairing
`Hom_R(L(x), R) × L(x) → R` (`TauCeti.LocalCoefficientSystem.eval_transport_transport_dual`).
Since the fundamental groupoid is a groupoid, reversing paths turns the contravariant functor
`x ↦ Hom_R(L(x), R)` back into a covariant one.

The dual system is the coefficient system of the cochains dual to the chains with coefficients in
`L`. In Morse theory, the twisted Morse boundary of `-f` with coefficients in `L^∨` is the signed
transpose of the twisted Morse boundary of `f` with coefficients in `L` on an oriented manifold
(`TauCeti.Geometry.Manifold.Morse.Boundary.TwistedDual`).

## Main definitions

* `TauCeti.LocalCoefficientSystem.dual`: the dual `x ↦ Hom_R(L(x), R)` of a local coefficient
  system.
* `TauCeti.LocalCoefficientSystem.dualDualEval`: the evaluation morphism `L ⟶ L^∨∨`,
  `a ↦ (φ ↦ φ a)`.

## Main results

* `TauCeti.LocalCoefficientSystem.transport_dual`: transport in the dual system is the dual map of
  the inverse of transport, that is, of transport along the reversed path.
* `TauCeti.LocalCoefficientSystem.transport_dual_symm`: transport in the dual system along a
  reversed path is the dual map of transport along the path.
* `TauCeti.LocalCoefficientSystem.eval_transport_transport_dual`: transport in the dual system and
  in `L` preserve the evaluation pairing.
* `TauCeti.LocalCoefficientSystem.dual_map_hom_apply`: a morphism `γ` of the fundamental groupoid
  acts on a linear form by precomposition with the action of `γ⁻¹` on `L`.
* `TauCeti.LocalCoefficientSystem.bijective_dualDualEval_app_iff`: the evaluation morphism is
  bijective at `x` exactly when the fibre `L(x)` is reflexive.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (local coefficients).
-/

public section

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [CommRing R] {X : TopCat.{v}}

/-- **The dual of a local coefficient system.** Its fibre at `x` is the dual module
`Hom_R(L(x), R)`, and a path class `γ` acts by the dual map of transport along the reversed
path. -/
-- The body is exposed: statements about the dual system read its fibres as the dual modules.
@[expose]
noncomputable def dual (L : LocalCoefficientSystem.{u, v, w} R X) :
    LocalCoefficientSystem.{u, v, max u w} R X where
  obj x := ModuleCat.of R (Module.Dual R (L.obj x))
  map γ := ModuleCat.ofHom (transport L γ.symm).toLinearMap.dualMap
  map_id x := by
    ext φ a
    rw [FundamentalGroupoid.id_eq_path_refl]
    simp
  map_comp γ δ := by
    ext φ a
    rw [FundamentalGroupoid.comp_eq]
    simp

variable (L : LocalCoefficientSystem.{u, v, w} R X)

/-- The fibre of the dual system at `x` is the dual of the fibre of `L` at `x`. -/
theorem dual_obj (x : FundamentalGroupoid X) :
    L.dual.obj x = ModuleCat.of R (Module.Dual R (L.obj x)) :=
  (rfl)

/-- A path class `γ` acts on the dual system by the dual map of the action of the reversed path
`γ⁻¹` on `L`. -/
@[simp]
theorem dual_map {x y : X} (γ : Path.Homotopic.Quotient x y) :
    L.dual.map γ = ModuleCat.ofHom (transport L γ.symm).toLinearMap.dualMap :=
  rfl

/-- **Transport in the dual system** along `γ` is the dual map of the inverse of transport in `L`
along `γ`. -/
@[simp]
theorem transport_dual {x y : X} (γ : Path.Homotopic.Quotient x y) :
    transport L.dual γ = (transport L γ).symm.dualMap := by
  rw [← transport_symm]
  -- Transport is the action of the path class, which for the dual system is this dual map.
  exact LinearEquiv.ext fun φ ↦ transport_apply L.dual γ φ

/-- Transport in the dual system along the reversed path `γ⁻¹` is the dual map of transport in `L`
along `γ`. -/
theorem transport_dual_symm {x y : X} (γ : Path.Homotopic.Quotient x y) :
    transport L.dual γ.symm = (transport L γ).dualMap := by
  rw [transport_dual, transport_symm, LinearEquiv.symm_symm]

/-- Transport in the dual system and in `L` preserve the evaluation pairing: transporting a linear
form and a vector along the same path class does not change the value of the form. -/
theorem eval_transport_transport_dual {x y : X} (γ : Path.Homotopic.Quotient x y)
    (a : L.obj (FundamentalGroupoid.mk x)) (φ : L.dual.obj (FundamentalGroupoid.mk x)) :
    Module.Dual.eval R (L.obj (FundamentalGroupoid.mk y)) (transport L γ a)
        (transport L.dual γ φ) =
      Module.Dual.eval R (L.obj (FundamentalGroupoid.mk x)) a φ := by
  rw [transport_dual]
  -- The transported form evaluates `φ` on transport of `transport L γ a` back along `γ`.
  exact congrArg (Module.Dual.eval R _ · φ) ((transport L γ).symm_apply_apply a)

/-- A morphism `γ` of the fundamental groupoid acts on the dual system by precomposition with the
action of its inverse on `L`. -/
theorem dual_map_hom_apply {x y : FundamentalGroupoid X} (γ : x ⟶ y)
    (φ : Module.Dual R (L.obj x)) :
    (L.dual.map γ).hom φ = φ ∘ₗ (L.map (CategoryTheory.inv γ)).hom := by
  -- The reversed path class is a right inverse of `γ` (`Path.Homotopic.Quotient.trans_symm`),
  -- hence its groupoid inverse.
  rw [CategoryTheory.IsIso.inv_eq_of_hom_inv_id (Path.Homotopic.Quotient.trans_symm γ), dual_map]
  exact LinearMap.ext fun a ↦
    (LinearMap.dualMap_apply _ φ a).trans (congrArg φ (transport_apply L _ a))

/-- **Evaluation into the double dual system.** The morphism of local systems `L ⟶ L^∨∨` whose
component at `x` sends `a` to the form `φ ↦ φ a` on the dual fibre. It is natural because
transport in `L^∨` and in `L` preserve the evaluation pairing. Fibres of `L` must live in a universe
containing `R` for `L` and `L^∨∨` to be in the same category. -/
noncomputable def dualDualEval (L : LocalCoefficientSystem.{u, v, max u w} R X) :
    L ⟶ L.dual.dual where
  app x := ModuleCat.ofHom (Module.Dual.eval R (L.obj x))
  naturality x y γ := by
    ext a : 2
    refine LinearMap.ext fun φ ↦ ?_
    simp only [dual_map, transport_dual_symm]
    -- Both sides are the value of `φ` at the transport of `a` along `γ`. The components are
    -- `ModuleCat.ofHom (Module.Dual.eval R (L.obj x))`, whose codomain `Dual R (Dual R (L.obj x))`
    -- is the fibre `L.dual.dual.obj x` only after unfolding `LocalCoefficientSystem.dual`. So the
    -- goal is not type-correct at the `implicit` transparency of `rw`: `rw [ModuleCat.hom_comp]`
    -- finds no instance of its pattern, and the `simp` lemmas `ModuleCat.hom_comp`,
    -- `ModuleCat.hom_ofHom` and `LinearMap.dualMap_apply` do not fire. `change` performs this
    -- unfolding together with the composites in `ModuleCat` and the dual maps, leaving the action
    -- `L.map γ` to be rewritten as transport.
    change Module.Dual.eval R _ (L.map γ a) φ = Module.Dual.eval R _ (transport L γ a) φ
    rw [transport_apply]

/-- The evaluation into the double dual system sends `a` to the form `φ ↦ φ a`. The coercion to a
function is that of the dual of the dual fibre `L^∨(x)`, as the fibres of `L^∨∨` are double duals
only up to unfolding `TauCeti.LocalCoefficientSystem.dual`. -/
@[simp]
theorem dualDualEval_app_apply_apply (L : LocalCoefficientSystem.{u, v, max u w} R X)
    (x : FundamentalGroupoid X) (a : L.obj x) (φ : Module.Dual R (L.obj x)) :
    DFunLike.coe (F := Module.Dual R (L.dual.obj x)) (L.dualDualEval.app x a) φ = φ a :=
  (rfl)

/-- The evaluation into the double dual system is bijective at `x` exactly when the fibre `L(x)` is
a reflexive module. -/
theorem bijective_dualDualEval_app_iff (L : LocalCoefficientSystem.{u, v, max u w} R X)
    (x : FundamentalGroupoid X) :
    Function.Bijective (L.dualDualEval.app x).hom ↔ Module.IsReflexive R (L.obj x) :=
  ⟨fun h ↦ ⟨h⟩, fun _ ↦ Module.bijective_dual_eval R (L.obj x)⟩

end TauCeti.LocalCoefficientSystem
