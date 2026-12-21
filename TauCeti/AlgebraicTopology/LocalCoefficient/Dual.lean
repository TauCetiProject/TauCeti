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

More generally, for an `R`-module `M` the **Hom system** `Hom_R(L, M)`
(`TauCeti.LocalCoefficientSystem.homSystem`) has fibre the module of morphisms `L(x) ⟶ M` at `x`,
and transports a morphism along `γ` by precomposing it with transport in `L` along `γ⁻¹`
(`TauCeti.LocalCoefficientSystem.homSystem_map_hom_apply`). It is contravariant in `L`
(`TauCeti.LocalCoefficientSystem.homSystemMap`). When the fibres of `L` live in the universe of `R`,
the Hom system with values in `R` is the dual system
(`TauCeti.LocalCoefficientSystem.dualIsoHomSystem`). Evaluation embeds `L` into the double Hom
system `Hom_R(Hom_R(L, M), M)` whenever `M` detects every nonzero coefficient
(`TauCeti.LocalCoefficientSystem.mono_homSystemEval`), for instance when `M` is the product of all
fibres of `L`, and Hom systems are compatible with pullback along continuous maps
(`TauCeti.LocalCoefficientSystem.pullbackHomSystemIso`). Cohomology with values in a Hom system is
the cohomology of the cochains on twisted chains, so this embedding reduces statements about
cohomology with values in `L` to statements about twisted chains.

The dual system is the coefficient system of the cochains dual to the chains with coefficients in
`L`. In Morse theory, the twisted Morse boundary of `-f` with coefficients in `L^∨` is the signed
transpose of the twisted Morse boundary of `f` with coefficients in `L` on an oriented manifold
(`TauCeti.Geometry.Manifold.Morse.Boundary.TwistedDual`).

## Main definitions

* `TauCeti.LocalCoefficientSystem.dual`: the dual `x ↦ Hom_R(L(x), R)` of a local coefficient
  system.
* `TauCeti.LocalCoefficientSystem.homSystem`: the Hom system `x ↦ Hom_R(L(x), M)`.
* `TauCeti.LocalCoefficientSystem.homSystemMap`: the morphism of Hom systems induced by a morphism
  of local coefficient systems.
* `TauCeti.LocalCoefficientSystem.dualIsoHomSystem`: the dual system is the Hom system with values
  in `R`.
* `TauCeti.LocalCoefficientSystem.homSystemEval`: the evaluation morphism
  `L ⟶ Hom_R(Hom_R(L, M), M)`, `a ↦ (φ ↦ φ a)`.
* `TauCeti.LocalCoefficientSystem.pullbackHomSystemIso`: pulling back a Hom system gives the Hom
  system of the pullback.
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
* `TauCeti.LocalCoefficientSystem.mono_homSystemEval`: evaluation into the double Hom system is a
  monomorphism when `M` detects every nonzero coefficient of `L`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (local coefficients).
-/

public section

open CategoryTheory

universe u v w v₂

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

section HomSystem

variable (L : LocalCoefficientSystem.{u, v, w} R X) (M : ModuleCat.{w} R)

/-- **The Hom system** `Hom_R(L, M)` of a local coefficient system `L` with values in an
`R`-module `M`. Its fibre at `x` is the module of morphisms `L(x) ⟶ M`, and a path class `γ` acts
by precomposition with the action of its inverse on `L`. -/
-- The body is exposed: statements about the Hom system read its fibres as modules of morphisms.
@[expose]
noncomputable def homSystem : LocalCoefficientSystem.{u, v, w} R X where
  obj x := ModuleCat.of R (L.obj x ⟶ M)
  map γ := ModuleCat.ofHom (Linear.leftComp R M (L.map (inv γ)))
  map_id x := by
    ext φ
    simp
  map_comp γ δ := by
    ext φ
    simp

/-- The fibre of the Hom system at `x` is the module of morphisms `L(x) ⟶ M`. -/
theorem homSystem_obj (x : FundamentalGroupoid X) :
    (L.homSystem M).obj x = ModuleCat.of R (L.obj x ⟶ M) :=
  (rfl)

/-- A path class `γ` acts on the Hom system by precomposition with the action of `γ⁻¹` on `L`. -/
@[simp]
theorem homSystem_map_hom_apply {x y : FundamentalGroupoid X} (γ : x ⟶ y)
    (φ : (L.homSystem M).obj x) :
    ((L.homSystem M).map γ).hom φ = (L.map (inv γ) ≫ φ : L.obj y ⟶ M) :=
  (rfl)

variable {L} {K : LocalCoefficientSystem.{u, v, w} R X}

/-- The morphism of Hom systems `Hom_R(K, M) ⟶ Hom_R(L, M)` induced by a morphism `η : L ⟶ K` of
local coefficient systems: precomposition with `η` on every fibre. -/
def homSystemMap (η : L ⟶ K) : K.homSystem M ⟶ L.homSystem M where
  app x := ModuleCat.ofHom (Linear.leftComp R M (η.app x))
  naturality x y γ := by
    ext φ
    -- Both sides precompose `φ` with a side of the naturality square of `η` at `γ⁻¹`.
    exact (η.naturality_assoc (inv γ) φ).symm

/-- On a fibre, the morphism of Hom systems induced by `η` is precomposition with `η`. -/
@[simp]
theorem homSystemMap_app_hom_apply (η : L ⟶ K) (x : FundamentalGroupoid X)
    (φ : (K.homSystem M).obj x) :
    ((homSystemMap M η).app x).hom φ = (η.app x ≫ φ : L.obj x ⟶ M) :=
  (rfl)

/-- The identity of `L` induces the identity of its Hom system. -/
@[simp]
theorem homSystemMap_id (L : LocalCoefficientSystem.{u, v, w} R X) :
    homSystemMap M (𝟙 L) = 𝟙 _ := by
  ext x φ
  exact Category.id_comp (φ : L.obj x ⟶ M)

/-- Taking Hom systems is contravariant: a composite induces the composite in the opposite
order. -/
@[simp, reassoc]
theorem homSystemMap_comp {N : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K) (θ : K ⟶ N) :
    homSystemMap M (η ≫ θ) = homSystemMap M θ ≫ homSystemMap M η := by
  ext x φ
  exact Category.assoc (η.app x) (θ.app x) (φ : N.obj x ⟶ M)

/-- **The dual system is a Hom system.** When the fibres of `L` live in the universe of `R`, the
dual system of `L` is its Hom system with values in `R`: a linear form on `L(x)` is a morphism
`L(x) ⟶ R` of modules. -/
noncomputable def dualIsoHomSystem (L : LocalCoefficientSystem.{u, v, u} R X) :
    L.dual ≅ L.homSystem (ModuleCat.of R R) :=
  NatIso.ofComponents (fun x ↦ (ModuleCat.homLinearEquiv (M := L.obj x)
      (N := ModuleCat.of R R)).symm.toModuleIso) fun γ ↦ by
    ext φ : 2
    -- Both systems transport by precomposition with the action of `γ⁻¹` on `L`.
    exact ModuleCat.hom_ext (dual_map_hom_apply L γ φ)

/-- The comparison of the dual system with the Hom system reads a linear form as a morphism. -/
@[simp]
theorem dualIsoHomSystem_hom_app_hom_apply (L : LocalCoefficientSystem.{u, v, u} R X)
    (x : FundamentalGroupoid X) (φ : Module.Dual R (L.obj x)) :
    (L.dualIsoHomSystem.hom.app x).hom φ = (ModuleCat.ofHom φ : L.obj x ⟶ ModuleCat.of R R) :=
  (rfl)

/-- The inverse comparison of the Hom system with the dual system reads a morphism as a linear
form. -/
@[simp]
theorem dualIsoHomSystem_inv_app_hom_apply (L : LocalCoefficientSystem.{u, v, u} R X)
    (x : FundamentalGroupoid X) (φ : L.obj x ⟶ ModuleCat.of R R) :
    (L.dualIsoHomSystem.inv.app x).hom φ = φ.hom :=
  (rfl)

variable (L) in
/-- **Evaluation into the double Hom system** `L ⟶ Hom_R(Hom_R(L, M), M)`, sending `a ∈ L(x)` to
evaluation at `a`, the morphism `φ ↦ φ a`. -/
noncomputable def homSystemEval : L ⟶ (L.homSystem M).homSystem M where
  app x := ModuleCat.ofHom₂ (N := (L.homSystem M).obj x)
    (ModuleCat.homLinearEquiv (S := R) (M := L.obj x) (N := M)).toLinearMap.flip
  naturality x y γ := by
    ext a : 2
    refine ModuleCat.hom_ext (LinearMap.ext fun (φ : L.obj y ⟶ M) ↦ ?_)
    -- Both sides evaluate `φ` at the transport of `a` along `γ`: transport in the double Hom
    -- system precomposes with transport in `Hom_R(L, M)` along `γ⁻¹`, which precomposes `φ` with
    -- transport in `L` along `γ`. The evaluation reads its argument in `L.obj x ⟶ M`, which is the
    -- fibre of the Hom system only definitionally, so the composites are not type-correct for
    -- `rw` at reducible transparency; `change` states the two evaluations.
    change φ (L.map γ a) = (L.map (inv (inv γ)) ≫ φ) a
    rw [IsIso.inv_inv, ModuleCat.comp_apply]

variable (L) in
/-- Evaluation into the double Hom system evaluates a morphism at the coefficient. -/
@[simp]
theorem homSystemEval_app_hom_apply_hom_apply (x : FundamentalGroupoid X) (a : L.obj x)
    (φ : L.obj x ⟶ M) :
    (((L.homSystemEval M).app x).hom a).hom φ = φ a :=
  (rfl)

variable (L) in
/-- Evaluation into the double Hom system is a monomorphism when `M` cogenerates the fibres of
`L`: every nonzero coefficient is detected by some morphism to `M`. -/
theorem mono_homSystemEval (h : ∀ (x : FundamentalGroupoid X) (a : L.obj x), a ≠ 0 →
    ∃ φ : L.obj x ⟶ M, φ a ≠ 0) :
    Mono (L.homSystemEval M) := by
  have (x : FundamentalGroupoid X) : Mono ((L.homSystemEval M).app x) := by
    refine (ModuleCat.mono_iff_injective _).2 fun a b hab ↦ by_contra fun hne ↦ ?_
    obtain ⟨φ, hφ⟩ := h x (a - b) (sub_ne_zero.2 hne)
    have hφab := congrArg (fun ψ : (L.homSystem M).obj x ⟶ M ↦ ψ φ) hab
    simp only [homSystemEval_app_hom_apply_hom_apply] at hφab
    exact hφ (by rw [map_sub, hφab, sub_self])
  exact NatTrans.mono_of_mono_app _

end HomSystem

section Pullback

variable {Y : TopCat.{v₂}} (f : C(X, Y)) (L : LocalCoefficientSystem.{u, v₂, w} R Y)
  (M : ModuleCat.{w} R)

/-- **Pulling back a Hom system gives the Hom system of the pullback.** Both have fibre
`L(f x) ⟶ M` at `x`. -/
noncomputable def pullbackHomSystemIso :
    (pullback f).obj (L.homSystem M) ≅ ((pullback f).obj L).homSystem M :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun γ ↦ by
    ext φ : 2
    -- Both sides precompose `φ` with transport in `L` along the image of `γ⁻¹`.
    -- The components are identities between fibres that agree only definitionally, so the
    -- composites with them are not in a form `simp` can rewrite; `change` reads each side as a
    -- transport precomposed with `φ`.
    change (L.map (inv ((FundamentalGroupoid.map f).map γ)) ≫ φ : _ ⟶ M) =
      L.map ((FundamentalGroupoid.map f).map (inv γ)) ≫ φ
    rw [(FundamentalGroupoid.map f).map_inv, L.map_inv]

/-- The comparison of the pulled-back Hom system with the Hom system of the pullback is the
identity on fibres. -/
-- Not `@[simp]`: the source fibre in the left-hand side is the fibre of the pulled-back system,
-- which `simp` rewrites by `pullback_obj_obj`, so the left-hand side is not in simp normal form;
-- use `rw`.
theorem pullbackHomSystemIso_hom_app_hom_apply (x : FundamentalGroupoid X)
    (φ : ((pullback f).obj (L.homSystem M)).obj x) :
    ((pullbackHomSystemIso f L M).hom.app x).hom φ = φ :=
  (rfl)

/-- The inverse comparison of the pulled-back Hom system with the Hom system of the pullback is the
identity on fibres. -/
-- Not `@[simp]`, for the same reason as `pullbackHomSystemIso_hom_app_hom_apply`.
theorem pullbackHomSystemIso_inv_app_hom_apply (x : FundamentalGroupoid X)
    (φ : (((pullback f).obj L).homSystem M).obj x) :
    ((pullbackHomSystemIso f L M).inv.app x).hom φ = φ :=
  (rfl)

end Pullback

end TauCeti.LocalCoefficientSystem
