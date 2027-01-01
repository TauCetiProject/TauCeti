/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Functional
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.MulSemiringAction
public import TauCeti.LinearAlgebra.Dual.BaseChange

/-!
# Extension of scalars of the dual of a finite projective module

Let `f : A →+* B` be a homomorphism of commutative rings and `M` a finite projective `A`-module.
Extension of scalars along `f` commutes with taking linear duals: the map
`B ⊗_A M^∨ → (B ⊗_A M)^∨` sending `b ⊗ g` to the linear form `b' ⊗ m ↦ b * b' * f (g m)` is an
isomorphism (`ModuleCat.extendScalarsDualIso`). It is
`TauCeti.Module.Dual.baseChangeEvaluationEquiv` for the algebra structure of `B` defined by `f`,
stated for `ModuleCat.extendScalars` so that `f` may be any ring homomorphism, for instance one
that is not the structure map of an algebra already in scope. On `1 ⊗ g` it is the extension of
scalars `ModuleCat.extendScalarsFunctional f g` of the linear form `g`. It is natural in `M`, and
compatible with a change of the ring `B` and with an action on `B` by ring endomorphisms fixing the
image of `f`.

## Main declarations

* `ModuleCat.extendScalarsDualIso f M`: the isomorphism `B ⊗_A M^∨ ≅ (B ⊗_A M)^∨`.
* `ModuleCat.extendScalarsDualIso_hom_tmul_tmul`: its value on pure tensors.
* `ModuleCat.extendScalarsDualIso_hom_map_dualMap`: naturality in `M`.
* `ModuleCat.extendScalarsDualIso_hom_apply_apply_of_oneTmul`: the pairing is carried along
  semilinear maps as soon as it is on pure tensors.
* `ModuleCat.extendScalarsDualIso_hom_mapRingHom`: compatibility with the change of the ring
  `B ⊗_A - → C ⊗_A -` along `σ : B →+* C`.
* `ModuleCat.extendScalarsDualIso_hom_smulLeft_smulLeft`: compatibility with an action on `B`.
-/

public section

universe u

open CategoryTheory
open scoped ChangeOfRings

namespace ModuleCat

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (M : ModuleCat.{u} A)
  [Module.Finite A M] [Module.Projective A M]

/-- **Extension of scalars commutes with duals** of finite projective modules: the isomorphism
`B ⊗_A M^∨ ≅ (B ⊗_A M)^∨` sending `b ⊗ g` to `b' ⊗ m ↦ b * b' * f (g m)`. -/
noncomputable def extendScalarsDualIso :
    (extendScalars f).obj (of A (Module.Dual A M)) ≅
      of B (Module.Dual B ((extendScalars f).obj M)) :=
  -- For the algebra structure defined by `f`, `B ⊗_A M` is the extension of scalars along `f` by
  -- definition of `ModuleCat.extendScalars`.
  let := f.toAlgebra
  (TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := A) (A := B) (M := M)).toModuleIso

/-- The isomorphism `B ⊗_A M^∨ ≅ (B ⊗_A M)^∨` pairs `b ⊗ g` and `b' ⊗ m` to `b * b' * f (g m)`. -/
@[simp]
theorem extendScalarsDualIso_hom_tmul_tmul (b b' : B) (g : Module.Dual A M) (m : M) :
    (extendScalarsDualIso f M).hom (b ⊗ₜ[A,f] g) (b' ⊗ₜ[A,f] m) = b * b' * f (g m) := by
  let := f.toAlgebra
  -- For `f.toAlgebra`, `extendScalars f` and its pure tensors `⊗ₜ[A,f]` are the ordinary tensor
  -- product `B ⊗[A] -` and its pure tensors by definition, and `toModuleIso` applies the linear
  -- equivalence, so the formulas for `baseChangeEvaluationEquiv` apply as they stand.
  exact (congrArg (· (b' ⊗ₜ[A] m))
    (TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply (R := A) (A := B) (M := M) _)).trans
    (TauCeti.Module.Dual.baseChangeEvaluation_tmul (R := A) (A := B) (M := M) b b' g m)

/-- The isomorphism `B ⊗_A M^∨ ≅ (B ⊗_A M)^∨` pairs `1 ⊗ g` and `1 ⊗ m` to `f (g m)`. -/
@[simp]
theorem extendScalarsDualIso_hom_oneTmul_oneTmul (g : Module.Dual A M) (m : M) :
    (extendScalarsDualIso f M).hom (ExtendScalars.oneTmul f (of A (Module.Dual A M)) g)
        (ExtendScalars.oneTmul f M m) = f (g m) := by
  rw [ExtendScalars.oneTmul_apply, ExtendScalars.oneTmul_apply]
  exact (extendScalarsDualIso_hom_tmul_tmul f M 1 1 g m).trans (by rw [one_mul, one_mul])

/-- The isomorphism `B ⊗_A M^∨ ≅ (B ⊗_A M)^∨` sends `1 ⊗ g` to the extension of scalars
`b ⊗ m ↦ b * f (g m)` of the linear form `g`. -/
theorem extendScalarsDualIso_hom_oneTmul (g : Module.Dual A M) :
    (extendScalarsDualIso f M).hom (ExtendScalars.oneTmul f (of A (Module.Dual A M)) g) =
      extendScalarsFunctional f g := by
  refine LinearMap.ext_on_range (ExtendScalars.span_range_oneTmul f M) fun m ↦ ?_
  rw [extendScalarsFunctional_oneTmul, extendScalarsDualIso_hom_oneTmul_oneTmul]

variable {C : Type u} [CommRing C] {f' : A →+* C}

/-- The pairing `B ⊗_A M^∨ × B ⊗_A M → B` is carried along `σ`-semilinear maps as soon as it is on
pure tensors: if `σ : B →+* C` and `σ`-semilinear maps `Φ : B ⊗_A M^∨ → C ⊗_A M^∨` and
`Ψ : B ⊗_A M → C ⊗_A M` satisfy `⟨Φ (1 ⊗ g), Ψ (1 ⊗ m)⟩ = σ ⟨1 ⊗ g, 1 ⊗ m⟩` for all `g` and `m`,
then `⟨Φ u, Ψ v⟩ = σ ⟨u, v⟩` for all `u` and `v`. -/
theorem extendScalarsDualIso_hom_apply_apply_of_oneTmul {σ : B →+* C}
    {Φ : (extendScalars f).obj (of A (Module.Dual A M)) →ₛₗ[σ]
      (extendScalars f').obj (of A (Module.Dual A M))}
    {Ψ : (extendScalars f).obj M →ₛₗ[σ] (extendScalars f').obj M}
    (h : ∀ g m, (extendScalarsDualIso f' M).hom (Φ (ExtendScalars.oneTmul f _ g))
        (Ψ (ExtendScalars.oneTmul f M m)) =
      σ ((extendScalarsDualIso f M).hom (ExtendScalars.oneTmul f _ g)
        (ExtendScalars.oneTmul f M m)))
    (u : (extendScalars f).obj (of A (Module.Dual A M))) (v : (extendScalars f).obj M) :
    (extendScalarsDualIso f' M).hom (Φ u) (Ψ v) = σ ((extendScalarsDualIso f M).hom u v) := by
  -- Both sides are `σ`-semilinear in `v`, and then in `u`, so it suffices to compare them on
  -- `1 ⊗ m` and `1 ⊗ g`.
  suffices hv : ∀ u, ((extendScalarsDualIso f' M).hom (Φ u) : Module.Dual C _) ∘ₛₗ Ψ =
      σ.toSemilinearMap ∘ₛₗ (extendScalarsDualIso f M).hom u from
    LinearMap.congr_fun (hv u) v
  intro u
  refine LinearMap.ext_on_range (ExtendScalars.span_range_oneTmul f M) fun m ↦ ?_
  suffices hu : (extendScalarsDualIso f' M).hom.hom.flip (Ψ (ExtendScalars.oneTmul f M m)) ∘ₛₗ Φ =
      σ.toSemilinearMap ∘ₛₗ
        (extendScalarsDualIso f M).hom.hom.flip (ExtendScalars.oneTmul f M m) from
    LinearMap.congr_fun hu u
  exact LinearMap.ext_on_range (ExtendScalars.span_range_oneTmul f _) fun g ↦ h g m

/-- The isomorphism `B ⊗_A M^∨ ≅ (B ⊗_A M)^∨` is compatible with a change of the ring: for
`σ : B →+* C` with `σ ∘ f = f'`, pairing the images of `u` and `v` under `B ⊗_A - → C ⊗_A -`
gives the image under `σ` of the pairing of `u` and `v`. -/
@[simp]
theorem extendScalarsDualIso_hom_mapRingHom (σ : B →+* C) (h : σ.comp f = f')
    (u : (extendScalars f).obj (of A (Module.Dual A M))) (v : (extendScalars f).obj M) :
    (extendScalarsDualIso f' M).hom (ExtendScalars.mapRingHom _ σ h u)
        (ExtendScalars.mapRingHom M σ h v) =
      σ ((extendScalarsDualIso f M).hom u v) :=
  extendScalarsDualIso_hom_apply_apply_of_oneTmul f M (fun g m ↦ by
    subst h
    rw [ExtendScalars.mapRingHom_oneTmul, ExtendScalars.mapRingHom_oneTmul,
      extendScalarsDualIso_hom_oneTmul_oneTmul, extendScalarsDualIso_hom_oneTmul_oneTmul,
      RingHom.comp_apply]) u v

variable {M} in
/-- The isomorphism `B ⊗_A M^∨ ≅ (B ⊗_A M)^∨` is natural in `M`: for `α : M ⟶ N`, the extension of
scalars of the transpose `α^∨ : N^∨ → M^∨` corresponds to precomposition with `B ⊗ α`. -/
theorem extendScalarsDualIso_hom_map_dualMap {N : ModuleCat.{u} A} [Module.Finite A N]
    [Module.Projective A N] (α : M ⟶ N) (u : (extendScalars f).obj (of A (Module.Dual A N)))
    (v : (extendScalars f).obj M) :
    (extendScalarsDualIso f M).hom ((extendScalars f).map (ofHom α.hom.dualMap) u) v =
      (extendScalarsDualIso f N).hom u ((extendScalars f).map α v) := by
  let := f.toAlgebra
  -- For `f.toAlgebra`, `(extendScalars f).map` is `LinearMap.baseChange` by definition, so this is
  -- `LinearMap.baseChangeEvaluation_comp_baseChange_dualMap`.
  refine (congrArg (· v) (TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply (R := A) (A := B)
    (M := M) _)).trans ?_
  refine (LinearMap.congr_fun (LinearMap.congr_fun
    (α.hom.baseChangeEvaluation_comp_baseChange_dualMap (A := B)) u) v).trans ?_
  exact LinearMap.congr_fun
    (TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply (R := A) (A := B) (M := N) u).symm _

variable {G : Type*} [Monoid G] [MulSemiringAction G B] (hG : ∀ (γ : G) (a : A), γ • f a = f a)

/-- The isomorphism `B ⊗_A M^∨ ≅ (B ⊗_A M)^∨` is compatible with an action of a monoid `G` on `B`
by ring endomorphisms fixing the image of `f`: pairing `γ u` and `γ v` gives `γ` applied to the
pairing of `u` and `v`, for the action `γ (b ⊗ x) = γ b ⊗ x` on both sides. -/
@[simp]
theorem extendScalarsDualIso_hom_smulLeft_smulLeft (γ : G)
    (u : (extendScalars f).obj (of A (Module.Dual A M))) (v : (extendScalars f).obj M) :
    (extendScalarsDualIso f M).hom (ExtendScalars.smulLeft hG γ _ u)
        (ExtendScalars.smulLeft hG γ M v) =
      γ • (extendScalarsDualIso f M).hom u v :=
  -- `γ` fixes `1 ⊗ g`, `1 ⊗ m` and their pairing `f (g m)`.
  extendScalarsDualIso_hom_apply_apply_of_oneTmul f M (fun g m ↦ by
    rw [ExtendScalars.smulLeft_oneTmul, ExtendScalars.smulLeft_oneTmul,
      extendScalarsDualIso_hom_oneTmul_oneTmul, MulSemiringAction.toRingHom_apply, hG]) u v

end ModuleCat
