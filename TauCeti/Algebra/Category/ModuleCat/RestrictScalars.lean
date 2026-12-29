/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.Algebra.Category.ModuleCat.Basic
public import TauCeti.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.CategoryTheory.ObjectProperty.Kernels

/-!
# Semilinear maps, finite generation and projectivity under restriction of scalars

Restriction of scalars along a ring homomorphism `f : R →+* S` keeps the underlying abelian
group of a module and only changes which ring acts on it. This file records when the two
finiteness properties defining `K₀(proj R)` and `G₀(mod R)` survive it. It also restricts a
semilinear map along compatible coefficient maps to a linear map, or a linear equivalence
when the original map is bijective.

* Along a **surjective** ring homomorphism, finite generation is preserved and reflected: every
  scalar of `S` is the image of a scalar of `R`, so the `S`-span and the `R`-span of a set
  coincide. For the same reason every `R`-linear map between such modules is `S`-linear, so
  restriction of scalars is full.
* Along a ring homomorphism making `S` a **finitely generated** `R`-module, finite generation is
  preserved and reflected, so restriction of scalars is a functor between the categories of
  finitely generated modules.
* Along a ring homomorphism making `S` a **projective** `R`-module, projectivity is preserved: a
  projective `S`-module is a direct summand of a free `S`-module, which is projective over `R`.
* Along a ring **isomorphism**, projectivity is preserved and reflected: the identity of the
  module is then a semilinear equivalence between the two module structures.

Restriction of scalars along `f : B →+* A` keeps the underlying abelian group of an `A`-module `Z`
and lets `b` act as `f b`. So an additive isomorphism `g : Z ≃ W` onto a `B`-module `W` with
`g (f b • z) = b • g z` is an isomorphism of `B`-modules from the restricted module to `W`. Along a
surjective homomorphism of `R`-algebras `σ : Γ → Γ'`, restriction of scalars does not change which
additive endomorphisms of a `Γ'`-module are linear, so it keeps the endomorphism algebra.

For a functor `Φ : C ⥤ ModuleCat S` and `f : S' →+* S`, restricting scalars does not change the
underlying abelian-group functor (`CategoryTheory.Functor.moduleCoeff_comp_restrictScalars`), and
`s : S'` acts on it as `f s` (`CategoryTheory.Functor.moduleScalarAction_comp_restrictScalars`).

The API is dot notation on the ring homomorphism, respectively the ring isomorphism: use
`f.finite_restrictScalars_iff hf M` and `e.projective_restrictScalars_iff M`.

## Main definitions

* `ModuleCat.restrictScalarsLinearMap`: a semilinear map viewed linearly after
  restriction along compatible coefficient homomorphisms.
* `ModuleCat.restrictScalarsLinearEquivOfBijective`: a bijective semilinear map viewed as a
  linear equivalence after restriction along compatible coefficient homomorphisms.
* `RingHom.restrictScalarsSemilinearMap`: the identity of a module, as a semilinear map from its
  restriction of scalars.
* `RingHom.restrictScalarsLinearEquiv`: the identity of a module, as an `R`-linear equivalence to
  its restriction of scalars along a ring homomorphism compatible with the maps from `R`.
* `RingEquiv.restrictScalarsSemilinearEquiv`: the identity of a module, as a semilinear
  equivalence from its restriction of scalars along a ring isomorphism.
* `RingHom.finiteModulesRestrictScalars`: restriction of scalars along a finite ring
  homomorphism, as a functor between the categories of finitely generated modules.
* `RingHom.finiteModulesRestrictScalarsCompιIso`: the underlying module of an image under
  `RingHom.finiteModulesRestrictScalars` is the restriction of scalars, naturally in the module.
* `ModuleCat.uliftUnitToRestrictScalars`: the `R`-linear map `ULift R → S`, `x ↦ f x.down`, into
  the restriction of scalars of `S` along `f : R →+* S`, and `ModuleCat.unitToRestrictScalars`,
  the map `R → S`, `x ↦ f x`.
* `ModuleCat.isScalarTower_restrictScalars_algebraMap`: the actions of `R` and `S` on the
  restriction of scalars of an `S`-module along `algebraMap R S` form a scalar tower.
* `ModuleCat.restrictScalarsAlgebraMapIso`: restricting the scalars of an `S`-module along
  `algebraMap R S` gives back its compatible `R`-module structure.
* `ModuleCat.ofHomRestrictScalarsAlgebraMap`: an `R`-linear map between `S`-modules, as a morphism
  of their restrictions of scalars along `algebraMap R S`.
* `ModuleCat.restrictScalarsOpOpIso`: restricting scalars along `A ≃+* Aᵐᵒᵖᵐᵒᵖ` carries the
  `Aᵐᵒᵖᵐᵒᵖ`-module `Aᵐᵒᵖ` to the regular module `A`.
* `RingHom.restrictScalarsIsoOfUnit`: the natural comparison induced by an intertwining unit.
* `RingHom.restrictScalarsIsoOfAddEquiv`: an equivariant additive isomorphism, as an isomorphism
  out of a module with restricted scalars.
* `AlgHom.moduleEndRestrictScalarsAlgEquiv`: restriction of scalars along a surjective algebra
  homomorphism keeps the endomorphism algebra.

## Main results

* `ModuleCat.restrictScalars.smul_smul` combines a restricted action and an original action
  into one action on the original module.
* `RingHom.finite_restrictScalars_iff` and `RingHom.isFG_restrictScalars_iff`: finite generation
  is invariant under restriction of scalars along a surjective ring homomorphism.
* `RingHom.full_restrictScalars_of_forall_exists_isUnit`: restriction of scalars along `f : R →+* S`
  is full if every element of `S` becomes an element of the image of `f` after multiplication by a
  unit `f r`.
* `RingHom.full_restrictScalars`: restriction of scalars along a surjective ring homomorphism is
  full, and so is its restriction to finitely generated modules
  (`RingHom.full_finiteModulesRestrictScalars`).
* `RingHom.finite_restrictScalars_iff_of_finite`: finite generation is invariant under
  restriction of scalars along a ring homomorphism `f : R →+* S` making `S` a finitely generated
  `R`-module.
* `RingHom.projective_restrictScalars_of_projective`: projectivity is preserved by restriction of
  scalars along a ring homomorphism `f : R →+* S` making `S` a projective `R`-module.
* `RingEquiv.projective_restrictScalars_iff`: projectivity is invariant under restriction of
  scalars along a ring isomorphism.
* `RingHom.exists_restrictScalars_linearEquiv_quotient`: a quotient of the regular module
  remains a quotient of the regular module after restriction along a surjective ring homomorphism.
* `ModuleCat.restrictScalars.smul_eq_zero_of_map_eq_zero`: a scalar killed by `f` acts by zero
  on every module with scalars restricted along `f`.
* `ModuleCat.preservesColimitsOfShape_restrictScalars`: restriction of scalars preserves colimits
  of any shape that exist in `AddCommGrpCat`, with independent ring and module universes.
-/

public section

open CategoryTheory

universe v u u₁ u₂

variable {R : Type u₁} {S : Type u₂} [Ring R] [Ring S]

namespace RingHom

/-- The identity map of an `S`-module `M`, as an `f`-semilinear map from `M` with scalars
restricted along `f : R →+* S` to `M` itself. -/
def restrictScalarsSemilinearMap (f : R →+* S) (M : ModuleCat.{v} S) :
    (ModuleCat.restrictScalars f).obj M →ₛₗ[f] M where
  toFun m := m
  map_add' _ _ := rfl
  map_smul' r m := ModuleCat.restrictScalars.smul_def f r m

@[simp]
theorem restrictScalarsSemilinearMap_apply (f : R →+* S) (M : ModuleCat.{v} S)
    (m : (ModuleCat.restrictScalars f).obj M) :
    f.restrictScalarsSemilinearMap M m = m :=
  (rfl)

section LinearEquiv

open scoped ModuleCat.Algebra

variable {R : Type*} [CommSemiring R] {A : Type u₁} {B : Type u₂} [Ring A] [Ring B] [Algebra R A]
  [Algebra R B] (f : B →+* A) (hf : ∀ r : R, f (algebraMap R B r) = algebraMap R A r)

/-- **Restriction of scalars does not change the coefficient action.** If a ring homomorphism
`f : B →+* A` between `R`-algebras is compatible with the structure maps, the restriction of scalars
of an `A`-module along `f` is the same `R`-module, by the identity. -/
def restrictScalarsLinearEquiv (M : ModuleCat.{v} A) :
    M ≃ₗ[R] (ModuleCat.restrictScalars f).obj M where
  toFun m := m
  invFun m := m
  map_add' _ _ := rfl
  -- `r` acts on the restriction as `f (algebraMap R B r) = algebraMap R A r` acts on `M`.
  map_smul' r m := congrArg (· • m) (hf r).symm
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem restrictScalarsLinearEquiv_apply (M : ModuleCat.{v} A) (m : M) :
    f.restrictScalarsLinearEquiv hf M m = m :=
  (rfl)

@[simp]
theorem restrictScalarsLinearEquiv_symm_apply (M : ModuleCat.{v} A)
    (m : (ModuleCat.restrictScalars f).obj M) :
    (f.restrictScalarsLinearEquiv hf M).symm m = m :=
  (rfl)

end LinearEquiv

/-- **Finite generation along a surjective ring homomorphism.** Restricting scalars along a
surjective ring homomorphism preserves and reflects finite generation: every scalar of `S` is the
image of a scalar of `R`, so the two spans of a set agree. -/
theorem finite_restrictScalars_iff (f : R →+* S) (hf : Function.Surjective f)
    (M : ModuleCat.{v} S) :
    Module.Finite R ((ModuleCat.restrictScalars f).obj M) ↔ Module.Finite S M :=
  haveI : RingHomSurjective f := ⟨hf⟩
  LinearMap.finite_iff_of_bijective (f.restrictScalarsSemilinearMap M)
    Function.bijective_id

/-- **Restriction of scalars along a ring homomorphism with denominators is full.** Suppose that for
every `s : S` there is `r : R` such that `f r` is a unit and `f r * s` lies in the image of `f`.
Then every `R`-linear map between `S`-modules is `S`-linear. Surjective homomorphisms and
localizations of commutative rings satisfy the hypothesis. -/
theorem full_restrictScalars_of_forall_exists_isUnit (f : R →+* S)
    (hf : ∀ s, ∃ r, IsUnit (f r) ∧ f r * s ∈ Set.range f) :
    (ModuleCat.restrictScalars.{v} f).Full where
  map_surjective {M N} g := by
    -- `g` as an additive map between `M` and `N` themselves: restriction of scalars keeps the
    -- underlying additive groups.
    let φ : M →+ N := g.hom.toAddMonoidHom
    have hφ (r : R) (m : M) : φ (f r • m) = f r • φ m := by
      rw [← ModuleCat.restrictScalars.smul_def' f r m]
      exact (g.hom.map_smul r m).trans (ModuleCat.restrictScalars.smul_def f r (g.hom m))
    have hφ' (s : S) (m : M) : φ (s • m) = s • φ m := by
      obtain ⟨r, hr, q, hq⟩ := hf s
      rw [← hr.smul_left_cancel, ← hφ, smul_smul, smul_smul, ← hq, hφ]
    exact ⟨ModuleCat.ofHom { φ with map_smul' := hφ' }, rfl⟩

/-- **Restriction of scalars along a surjective ring homomorphism is full.** An `R`-linear map
between `S`-modules with scalars restricted along a surjective `f : R →+* S` is `S`-linear, since
every scalar of `S` is the image of a scalar of `R`. -/
theorem full_restrictScalars (f : R →+* S) (hf : Function.Surjective f) :
    (ModuleCat.restrictScalars.{v} f).Full :=
  f.full_restrictScalars_of_forall_exists_isUnit fun s ↦ ⟨1, by simp, by simpa using hf s⟩

/-- Restricting scalars along a surjective ring homomorphism preserves and reflects the object
property of being finitely generated. -/
theorem isFG_restrictScalars_iff (f : R →+* S) (hf : Function.Surjective f)
    (M : ModuleCat.{v} S) :
    ModuleCat.isFG R ((ModuleCat.restrictScalars f).obj M) ↔ ModuleCat.isFG S M := by
  rw [ModuleCat.isFG_iff, ModuleCat.isFG_iff, f.finite_restrictScalars_iff hf]

/-- **Finite generation along a finite ring homomorphism.** If `S` is finitely generated as an
`R`-module through `f : R →+* S`, then restricting scalars along `f` preserves and reflects finite
generation. Reflection holds for every `f`, since the `S`-span of a set contains its `R`-span. -/
theorem finite_restrictScalars_iff_of_finite (f : R →+* S)
    (hf : letI := f.toModule; Module.Finite R S) (M : ModuleCat.{v} S) :
    Module.Finite R ((ModuleCat.restrictScalars f).obj M) ↔ Module.Finite S M := by
  let : Module R S := f.toModule
  let : Module R M := Module.compHom M f
  have : IsScalarTower R S M := ⟨fun r s m ↦ mul_smul (f r) s m⟩
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · have : Module.Finite R M := h
    exact Module.Finite.of_restrictScalars_finite R S M
  · have : Module.Finite R S := hf
    -- Elaborated before being matched against the goal, so that the `R`-module structure of `M`
    -- is the local one carrying the scalar tower; the goal's is defeq but not syntactically equal.
    have hRM : Module.Finite R M := Module.Finite.trans S M
    exact hRM

/-- **Projectivity along a projective ring homomorphism.** If `S` is a projective `R`-module
through `f : R →+* S`, then restriction of scalars along `f` sends every projective `S`-module to
a projective `R`-module. -/
theorem projective_restrictScalars_of_projective (f : R →+* S)
    (hf : letI := f.toModule; Module.Projective R S)
    (M : ModuleCat.{v} S) [Module.Projective S M] :
    Module.Projective R ((ModuleCat.restrictScalars f).obj M) := by
  let : Module R S := f.toModule
  let : Module R M := Module.compHom M f
  have : Module.Projective R S := hf
  have : IsScalarTower R S S := ⟨fun r s s' ↦ mul_assoc (f r) s s'⟩
  have : IsScalarTower R S M := ⟨fun r s m ↦ mul_smul (f r) s m⟩
  -- Elaborated before being matched against the goal, so that the `R`-module structure of `M`
  -- is the local one carrying the scalar tower; the goal's is defeq but not syntactically equal.
  have hRM : Module.Projective R M := Module.Projective.trans R S M
  exact hRM

/-- **Restriction of scalars on finitely generated modules.** A ring homomorphism
`f : R →+* S` making `S` a finitely generated `R`-module induces a functor from the finitely
generated `S`-modules to the finitely generated `R`-modules, sending a module to the same module
with scalars restricted along `f`. -/
noncomputable def finiteModulesRestrictScalars (f : R →+* S)
    (hf : letI := f.toModule; Module.Finite R S) : FGModuleCat.{v} S ⥤ FGModuleCat.{v} R :=
  (ModuleCat.isFG R).lift ((ModuleCat.isFG S).ι ⋙ ModuleCat.restrictScalars f)
    fun M ↦ (ModuleCat.isFG_iff _).mpr
      ((f.finite_restrictScalars_iff_of_finite hf _).mpr ((ModuleCat.isFG_iff _).mp M.property))

instance (f : R →+* S) (hf : letI := f.toModule; Module.Finite R S) :
    (f.finiteModulesRestrictScalars.{v} hf).Additive := by
  unfold finiteModulesRestrictScalars
  infer_instance

/-- The underlying module of the image of a finitely generated module under
`RingHom.finiteModulesRestrictScalars` is the module with scalars restricted along `f`,
naturally in the module. -/
noncomputable def finiteModulesRestrictScalarsCompιIso (f : R →+* S)
    (hf : letI := f.toModule; Module.Finite R S) :
    f.finiteModulesRestrictScalars.{v} hf ⋙ (ModuleCat.isFG R).ι ≅
      (ModuleCat.isFG S).ι ⋙ ModuleCat.restrictScalars f :=
  ObjectProperty.liftCompιIso _ _ _

@[simp]
theorem finiteModulesRestrictScalars_obj_obj (f : R →+* S)
    (hf : letI := f.toModule; Module.Finite R S) (M : FGModuleCat.{v} S) :
    ((f.finiteModulesRestrictScalars hf).obj M).obj = (ModuleCat.restrictScalars f).obj M.obj :=
  (rfl)

/-- Restriction of scalars is faithful on finitely generated modules. -/
instance (f : R →+* S) (hf : letI := f.toModule; Module.Finite R S) :
    (f.finiteModulesRestrictScalars.{v} hf).Faithful :=
  Functor.Faithful.of_comp_iso (f.finiteModulesRestrictScalarsCompιIso hf)

/-- Restriction of scalars along a surjective ring homomorphism is full on finitely generated
modules. -/
theorem full_finiteModulesRestrictScalars (f : R →+* S) (hs : Function.Surjective f) :
    (f.finiteModulesRestrictScalars.{v} (f.finite_toModule_of_surjective hs)).Full :=
  have := f.full_restrictScalars.{v} hs
  Functor.Full.of_comp_faithful_iso (f.finiteModulesRestrictScalarsCompιIso _)

/-- Restriction of scalars on finitely generated modules preserves finite limits. -/
instance (f : R →+* S) (hf : letI := f.toModule; Module.Finite R S) :
    Limits.PreservesFiniteLimits (f.finiteModulesRestrictScalars.{v} hf) :=
  have := Limits.preservesFiniteLimits_of_natIso
    (f.finiteModulesRestrictScalarsCompιIso.{v} hf).symm
  Limits.preservesFiniteLimits_of_reflects_of_preserves _ (ModuleCat.isFG R).ι

/-- Restriction of scalars on finitely generated modules preserves finite colimits. -/
instance (f : R →+* S) (hf : letI := f.toModule; Module.Finite R S) :
    Limits.PreservesFiniteColimits (f.finiteModulesRestrictScalars.{v} hf) :=
  have := Limits.preservesFiniteColimits_of_natIso
    (f.finiteModulesRestrictScalarsCompιIso.{v} hf).symm
  Limits.preservesFiniteColimits_of_reflects_of_preserves _ (ModuleCat.isFG R).ι

end RingHom

namespace RingEquiv

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- The identity map of an `S`-module `M`, as an `e`-semilinear equivalence from `M` with scalars
restricted along `e : R ≃+* S` to `M` itself. The underlying additive group of
`(ModuleCat.restrictScalars (e : R →+* S)).obj M` is `M`, and `map_smul'` is
`ModuleCat.restrictScalars.smul_def`. -/
def restrictScalarsSemilinearEquiv (e : R ≃+* S) (M : ModuleCat.{v} S) :
    (ModuleCat.restrictScalars (e : R →+* S)).obj M ≃ₛₗ[(e : R →+* S)] M where
  toFun m := m
  invFun m := m
  map_add' _ _ := rfl
  map_smul' r m := ModuleCat.restrictScalars.smul_def (e : R →+* S) r m
  left_inv _ := rfl
  right_inv _ := rfl

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
@[simp]
theorem restrictScalarsSemilinearEquiv_toLinearMap (e : R ≃+* S) (M : ModuleCat.{v} S) :
    (e.restrictScalarsSemilinearEquiv M).toLinearMap =
      (e : R →+* S).restrictScalarsSemilinearMap M :=
  (rfl)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
@[simp]
theorem restrictScalarsSemilinearEquiv_apply (e : R ≃+* S) (M : ModuleCat.{v} S)
    (m : (ModuleCat.restrictScalars (e : R →+* S)).obj M) :
    e.restrictScalarsSemilinearEquiv M m = m :=
  (rfl)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
@[simp]
theorem restrictScalarsSemilinearEquiv_symm_apply (e : R ≃+* S) (M : ModuleCat.{v} S)
    (m : M) :
    (e.restrictScalarsSemilinearEquiv M).symm m = m :=
  (rfl)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- `RingEquiv.restrictScalarsSemilinearEquiv` is natural: the restriction of scalars of a morphism
is the same map. -/
theorem restrictScalarsSemilinearEquiv_map (e : R ≃+* S) {M₁ M₂ : ModuleCat.{v} S} (g : M₁ ⟶ M₂)
    (m : (ModuleCat.restrictScalars (e : R →+* S)).obj M₁) :
    e.restrictScalarsSemilinearEquiv M₂
        (((ModuleCat.restrictScalars (e : R →+* S)).map g).hom m) =
      g.hom (e.restrictScalarsSemilinearEquiv M₁ m) := by
  rw [restrictScalarsSemilinearEquiv_apply, restrictScalarsSemilinearEquiv_apply,
    ModuleCat.restrictScalars.map_apply]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- **Projectivity along a ring isomorphism.** Restricting scalars along a ring isomorphism
preserves and reflects projectivity: the identity is a semilinear equivalence between the two
module structures, and projectivity transports along semilinear equivalences. -/
theorem projective_restrictScalars_iff (e : R ≃+* S) (M : ModuleCat.{v} S) :
    Module.Projective R ((ModuleCat.restrictScalars (e : R →+* S)).obj M) ↔
      Module.Projective S M := by
  let φ := e.restrictScalarsSemilinearEquiv M
  exact ⟨fun _ ↦ Module.Projective.of_equiv φ, fun _ ↦ Module.Projective.of_equiv φ.symm⟩

end RingEquiv

namespace ModuleCat

/-- Acting first by a restricted scalar and then by an original scalar multiplies their
images in the original ring, with the outer scalar on the left. -/
theorem restrictScalars.smul_smul (f : R →+* S) {M : ModuleCat.{v} S} (a : S) (b : R) (x : M) :
    a • (show M from b • (show (restrictScalars f).obj M from x)) = (a * f b) • x := by
  rw [restrictScalars.smul_def' f (M := M), mul_smul]

/-- A scalar killed by `f : R →+* S` acts by zero on every `S`-module with scalars restricted
along `f`. -/
theorem restrictScalars.smul_eq_zero_of_map_eq_zero {f : R →+* S} {M : ModuleCat.{v} S} {r : R}
    (hr : f r = 0) (m : (restrictScalars f).obj M) : r • m = 0 := by
  rw [restrictScalars.smul_def, hr, zero_smul]
  -- The left side is the zero of `M` and the right side the zero of its restriction of scalars:
  -- restriction of scalars keeps the additive group of `M` by definition, as in `smul_def`.
  rfl

section SemilinearMap

variable {R₀ : Type*} {S₁ : Type*} {S₂ : Type*} [Ring R₀] [Ring S₁] [Ring S₂]
  (f₁ : R₀ →+* S₁) (f₂ : R₀ →+* S₂) {σ : S₁ →+* S₂}
  {M₁ : ModuleCat.{v} S₁} {M₂ : ModuleCat.{u} S₂}
  (g : M₁ →ₛₗ[σ] M₂) (hσ : ∀ r, σ (f₁ r) = f₂ r)

/-- A semilinear map becomes linear after restricting both scalar actions along compatible
ring homomorphisms. Its underlying function is unchanged. -/
def restrictScalarsLinearMap :
    (restrictScalars f₁).obj M₁ →ₗ[R₀] (restrictScalars f₂).obj M₂ where
  toFun := g
  map_add' := g.map_add
  map_smul' r x := by
    rw [restrictScalars.smul_def, RingHom.id_apply, restrictScalars.smul_def']
    exact (g.map_smulₛₗ (f₁ r) x).trans (by rw [hσ])

/-- Restriction of scalars preserves the chosen map. This remains a named rewrite to preserve
bundled maps in expressions where their generic laws apply. -/
theorem restrictScalarsLinearMap_apply (x) :
    restrictScalarsLinearMap f₁ f₂ g hσ x = g x := (rfl)

/-- A bijective semilinear map becomes a linear equivalence after restricting both scalar
actions along compatible ring homomorphisms. The source and target retain the native
`ModuleCat.restrictScalars` carriers; no inverse coefficient homomorphism is needed. -/
noncomputable def restrictScalarsLinearEquivOfBijective (hg : Function.Bijective g) :
    (restrictScalars f₁).obj M₁ ≃ₗ[R₀] (restrictScalars f₂).obj M₂ :=
  LinearEquiv.ofBijective (restrictScalarsLinearMap f₁ f₂ g hσ) hg

/-- The restricted linear equivalence has the original semilinear map as its underlying
function. This remains a named rewrite so generic equivalence inverse laws still simplify. -/
theorem restrictScalarsLinearEquivOfBijective_apply (hg : Function.Bijective g) (x) :
    restrictScalarsLinearEquivOfBijective f₁ f₂ g hσ hg x = g x :=
  (LinearEquiv.ofBijective_apply (restrictScalarsLinearMap f₁ f₂ g hσ) x).trans
    (restrictScalarsLinearMap_apply f₁ f₂ g hσ x)

/-- The inverse restricted equivalence cancels the original semilinear map. -/
@[simp]
theorem restrictScalarsLinearEquivOfBijective_symm_apply_apply (hg : Function.Bijective g)
    (x : (restrictScalars f₁).obj M₁) :
    (restrictScalarsLinearEquivOfBijective f₁ f₂ g hσ hg).symm (g x) = x := by
  rw [← restrictScalarsLinearEquivOfBijective_apply f₁ f₂ g hσ hg x]
  exact (restrictScalarsLinearEquivOfBijective f₁ f₂ g hσ hg).symm_apply_apply x

/-- The original semilinear map cancels the inverse restricted equivalence. The native target
carrier keeps this equation compatible with the semilinear map in importing modules. -/
@[simp]
theorem apply_restrictScalarsLinearEquivOfBijective_symm_apply (hg : Function.Bijective g)
    (y : M₂) :
    g ((restrictScalarsLinearEquivOfBijective f₁ f₂ g hσ hg).symm y) = y :=
  (restrictScalarsLinearEquivOfBijective_apply f₁ f₂ g hσ hg _).symm.trans
    ((restrictScalarsLinearEquivOfBijective f₁ f₂ g hσ hg).apply_symm_apply y)

end SemilinearMap

/-- The `R`-linear map `ULift R → S`, `x ↦ f x.down`, as a morphism to the restriction of scalars
of `S` along `f : R →+* S`. -/
noncomputable def uliftUnitToRestrictScalars {R S : Type v} [Ring R] [Ring S] (f : R →+* S) :
    of R (ULift.{v} R) ⟶ (restrictScalars f).obj (of S S) :=
  ofHom (Y := (restrictScalars f).obj (of S S))
    { toFun x := (f x.down : S)
      -- Addition and the `R`-action on the restriction of scalars are those of `S`.
      map_add' x y := by simp; rfl
      map_smul' r x := by simp; rfl }

@[simp]
lemma uliftUnitToRestrictScalars_apply {R S : Type v} [Ring R] [Ring S] (f : R →+* S)
    (x : ULift.{v} R) :
    uliftUnitToRestrictScalars f x = (f x.down : S) :=
  (rfl)

/-- The `R`-linear map `R → S`, `x ↦ f x`, as a morphism to the restriction of scalars of `S` along
`f : R →+* S`. -/
noncomputable def unitToRestrictScalars {R S : Type v} [Ring R] [Ring S] (f : R →+* S) :
    of R R ⟶ (restrictScalars f).obj (of S S) :=
  ofHom (Y := (restrictScalars f).obj (of S S))
    { toFun x := (f x : S)
      -- Addition and the `R`-action on the restriction of scalars are those of `S`.
      map_add' x y := by simp; rfl
      map_smul' r x := by simp; rfl }

@[simp]
lemma unitToRestrictScalars_apply {R S : Type v} [Ring R] [Ring S] (f : R →+* S) (x : R) :
    unitToRestrictScalars f x = (f x : S) :=
  (rfl)

/-- The map `R → S` underlying `ModuleCat.unitToRestrictScalars f` is `f`, so it is injective
exactly when `f` is. -/
lemma injective_unitToRestrictScalars_iff {R S : Type v} [Ring R] [Ring S] {f : R →+* S} :
    Function.Injective (unitToRestrictScalars f) ↔ Function.Injective f :=
  Iff.rfl

/-- Restriction of scalars preserves colimits of any shape that exist in `AddCommGrpCat.{v}`,
with no constraint between the ring universes and the module universe `v`. -/
instance preservesColimitsOfShape_restrictScalars
    {J : Type*} [Category* J] [Limits.HasColimitsOfShape J AddCommGrpCat.{v}] (f : R →+* S) :
    Limits.PreservesColimitsOfShape J (restrictScalars.{v} f) :=
  ⟨fun {_} ↦ inferInstance⟩

section Algebra

variable {R : Type u₁} {S : Type u₂} [CommRing R] [Ring S] [Algebra R S]

/-- The restriction of scalars of an `S`-module along `algebraMap R S` is an `R`-module for which
the actions of `R` and `S` form a scalar tower. -/
instance isScalarTower_restrictScalars_algebraMap (N : ModuleCat.{v} S) :
    IsScalarTower R S ((restrictScalars (algebraMap R S)).obj N) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

namespace RestrictedAction

variable {K L : Type*} [CommRing K] [CommRing L] [Algebra K L] in
/-- The original coefficient action on the carrier of a restricted module. -/
scoped instance module (V : ModuleCat.{v} L) :
    Module L ((ModuleCat.restrictScalars (algebraMap K L)).obj V) := V.isModule

variable {K L : Type*} [CommRing K] [CommRing L] [Algebra K L] in
/-- `ModuleCat.isScalarTower_restrictScalars_algebraMap`, restated for the local action above:
instance synthesis does not unify that action with the one in the global statement. -/
scoped instance (V : ModuleCat.{v} L) :
    IsScalarTower K L ((ModuleCat.restrictScalars (algebraMap K L)).obj V) :=
  ModuleCat.isScalarTower_restrictScalars_algebraMap V

variable {K L : Type*} [CommRing K] [CommRing L] [Algebra K L] in
/-- Commutativity of the `L`- and `K`-actions on the carrier of a restricted module. -/
scoped instance (V : ModuleCat.{v} L) :
    SMulCommClass L K ((ModuleCat.restrictScalars (algebraMap K L)).obj V) :=
  ⟨fun a c x ↦ by
    rw [ModuleCat.restrictScalars.smul_def, ModuleCat.restrictScalars.smul_def]
    exact smul_comm a (algebraMap K L c) (x : V)⟩

end RestrictedAction

/-- For an `S`-module `M` whose `R`-module structure factors through `algebraMap R S`,
restricting the scalars of `M` along `algebraMap R S` gives back `M` as an `R`-module. -/
noncomputable def restrictScalarsAlgebraMapIso (M : Type v) [AddCommGroup M] [Module R M]
    [Module S M] [IsScalarTower R S M] :
    (restrictScalars.{v} (algebraMap R S)).obj (of S M) ≅ of R M where
  -- Both carriers are `M` by definition, so each map is the identity function. The `show`s fix
  -- which carrier an element is viewed in: as an element of `M` it has the `S`-module structure
  -- needed by `algebraMap_smul`, while as an element of the restricted module it only has the
  -- restricted `R`-action. Without them, instance synthesis and `rw` see the wrong carrier.
  hom := ConcreteCategory.ofHom
    { toFun := fun m ↦ (show M from m)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r m ↦ by
        rw [restrictScalars.smul_def]
        exact algebraMap_smul S r (show M from m) }
  inv := ConcreteCategory.ofHom
    { toFun := fun m ↦ (show (restrictScalars.{v} (algebraMap R S)).obj (of S M) from m)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r m ↦ by
        rw [RingHom.id_apply, restrictScalars.smul_def]
        exact (algebraMap_smul S r m).symm }

@[simp]
theorem restrictScalarsAlgebraMapIso_hom_apply (M : Type v) [AddCommGroup M] [Module R M]
    [Module S M] [IsScalarTower R S M] (m : M) :
    (restrictScalarsAlgebraMapIso (R := R) (S := S) M).hom m = m :=
  (rfl)

@[simp]
theorem restrictScalarsAlgebraMapIso_inv_apply (M : Type v) [AddCommGroup M] [Module R M]
    [Module S M] [IsScalarTower R S M] (m : M) :
    (restrictScalarsAlgebraMapIso (R := R) (S := S) M).inv m = m :=
  (rfl)

variable (S) in
/-- An `R`-linear map between `S`-modules whose `R`-module structures factor through
`algebraMap R S`, as a morphism of their restrictions of scalars along `algebraMap R S`. -/
noncomputable def ofHomRestrictScalarsAlgebraMap {M N : Type v} [AddCommGroup M] [Module R M]
    [Module S M] [IsScalarTower R S M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] (f : M →ₗ[R] N) :
    (restrictScalars.{v} (algebraMap R S)).obj (of S M) ⟶
      (restrictScalars.{v} (algebraMap R S)).obj (of S N) :=
  (restrictScalarsAlgebraMapIso M).hom ≫ ofHom f ≫ (restrictScalarsAlgebraMapIso N).inv

@[simp]
theorem ofHomRestrictScalarsAlgebraMap_hom_apply {M N : Type v} [AddCommGroup M] [Module R M]
    [Module S M] [IsScalarTower R S M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] (f : M →ₗ[R] N) (m : M) :
    (ofHomRestrictScalarsAlgebraMap S f).hom m = f m :=
  (rfl)

end Algebra

section OpOp

variable (A : Type u) [Ring A]

/-- Restricting scalars along `A ≃+* Aᵐᵒᵖᵐᵒᵖ` carries `Aᵐᵒᵖ`, the regular right module of `Aᵐᵒᵖ`, to
the regular module `A`, through `MulOpposite.unop`. -/
noncomputable def restrictScalarsOpOpIso :
    (restrictScalars.{u} (RingEquiv.opOp A).toRingHom).obj (of Aᵐᵒᵖᵐᵒᵖ Aᵐᵒᵖ) ≅ of A A :=
  let X := (restrictScalars.{u} (RingEquiv.opOp A).toRingHom).obj (of Aᵐᵒᵖᵐᵒᵖ Aᵐᵒᵖ)
  let e : X ≃ₗ[A] A :=
    { (MulOpposite.opAddEquiv : A ≃+ Aᵐᵒᵖ).symm with
      map_smul' := fun a x ↦ by
        rw [restrictScalars.smul_def]
        -- The element `x` of the restricted module is an element of `Aᵐᵒᵖ`, on which `op (op a)`
        -- acts by right multiplication by `op a`.
        exact (congrArg MulOpposite.unop (op_smul_eq_mul (MulOpposite.op a) (x : Aᵐᵒᵖ))).trans
          (MulOpposite.unop_mul (x : Aᵐᵒᵖ) (MulOpposite.op a)) }
  e.toModuleIso

end OpOp

end ModuleCat

/-- A quotient of the regular `S`-module, after restriction along a surjective ring homomorphism
`f : R →+* S`, is linearly equivalent to `R ⧸ I` for some left ideal `I` of `R`. -/
theorem RingHom.exists_restrictScalars_linearEquiv_quotient (f : R →+* S)
    (hf : Function.Surjective f) {Y : ModuleCat.{v} S}
    (q : S →ₗ[S] Y) (hq : Function.Surjective q) :
    ∃ I : Ideal R, Nonempty ((R ⧸ I) ≃ₗ[R] (ModuleCat.restrictScalars f).obj Y) := by
  let i := (ModuleCat.restrictScalarsId R).app (ModuleCat.of R R)
  let g : R →ₗ[R] (ModuleCat.restrictScalars f).obj Y :=
    (ModuleCat.restrictScalarsLinearMap (M₁ := ModuleCat.of R R) (M₂ := Y)
      (RingHom.id R) f (q.comp f.toSemilinearMap) (fun _ ↦ rfl)).comp i.inv.hom
  have hi : Function.Surjective i.inv := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hg : Function.Surjective g := by
    simpa only [g, LinearMap.coe_comp, Function.comp_def, ModuleCat.restrictScalarsLinearMap_apply,
      RingHom.coe_toSemilinearMap] using! (hq.comp hf).comp hi
  exact ⟨LinearMap.ker g, ⟨g.quotKerEquivOfSurjective hg⟩⟩

section Iso

/-! ### Isomorphisms and endomorphisms under restriction of scalars -/

namespace RingHom

variable {A : Type u₁} {B : Type u₂} [Ring A] [Ring B] (f : B →+* A) {Z : ModuleCat.{v} A}
  {W : ModuleCat.{v} B} (g : Z ≃+ W) (hg : ∀ (b : B) (z : Z), g (f b • z) = b • g z)

/-- **An isomorphism out of a module with restricted scalars.** For a ring homomorphism
`f : B →+* A`, an additive isomorphism `g : Z ≃ W` from an `A`-module to a `B`-module that turns
the action of `f b` into the action of `b` is an isomorphism from `Z`, with scalars restricted
along `f`, to `W`. -/
def restrictScalarsIsoOfAddEquiv : (ModuleCat.restrictScalars f).obj Z ≅ W :=
  -- The restricted module has carrier `Z` and action `b • z = f b • z`, by definition.
  LinearEquiv.toModuleIso
    ({ g with map_smul' := hg } : (ModuleCat.restrictScalars f).obj Z ≃ₗ[B] W)

/-- `RingHom.restrictScalarsIsoOfAddEquiv` acts as the additive isomorphism. -/
@[simp]
theorem restrictScalarsIsoOfAddEquiv_hom_apply (z : (ModuleCat.restrictScalars f).obj Z) :
    (f.restrictScalarsIsoOfAddEquiv g hg).hom z = g z :=
  (rfl)

/-- The inverse of `RingHom.restrictScalarsIsoOfAddEquiv` acts as the inverse additive
isomorphism. -/
@[simp]
theorem restrictScalarsIsoOfAddEquiv_inv_apply (w : W) :
    (f.restrictScalarsIsoOfAddEquiv g hg).inv w = g.symm w :=
  (rfl)

section Unit

open ModuleCat

variable (g' : B →+* A) (u : Aˣ)

/-- An intertwining unit acts naturally on modules, comparing the two restrictions. -/
noncomputable def restrictScalarsIsoOfUnit (hu : ∀ a, ↑u * f a = g' a * ↑u) :
    restrictScalars.{v} f ≅ restrictScalars g' :=
  NatIso.ofComponents (fun M =>
    f.restrictScalarsIsoOfAddEquiv (Z := M) (W := (restrictScalars g').obj M)
      (DistribMulAction.toAddEquiv M u) fun a x => by
        -- The target action is pulled back along g', and u acts by its value.
        change (u : A) • f a • x = g' a • (u : A) • x
        rw [← mul_smul, hu, mul_smul])
    (fun {M N} p => by
      apply ConcreteCategory.hom_ext
      intro x
      simp only [ModuleCat.comp_apply, restrictScalars.map_apply]
      -- Restriction preserves the carriers of both additive equivalences.
      erw [f.restrictScalarsIsoOfAddEquiv_hom_apply, f.restrictScalarsIsoOfAddEquiv_hom_apply]
      -- Both additive equivalences act by the value of u on the original modules.
      erw [DistribMulAction.toAddEquiv_apply, DistribMulAction.toAddEquiv_apply,
        Units.smul_def, Units.smul_def]
      exact (p.hom.map_smul (u : A) x).symm)

variable (hu : ∀ a, ↑u * f a = g' a * ↑u)

@[simp↓]
theorem restrictScalarsIsoOfUnit_hom_app_apply (M : ModuleCat A) (x : M) :
    (f.restrictScalarsIsoOfUnit g' u hu).hom.app M x = (u : A) • x := by
  simp only [restrictScalarsIsoOfUnit, NatIso.ofComponents_hom_app]
  -- Reduce the restricted carrier to M to match the additive equivalence.
  erw [restrictScalarsIsoOfAddEquiv_hom_apply, DistribMulAction.toAddEquiv_apply,
    Units.smul_def _ x]

@[simp↓]
theorem restrictScalarsIsoOfUnit_inv_app_apply (M : ModuleCat A) (x : M) :
    (f.restrictScalarsIsoOfUnit g' u hu).inv.app M x = (↑u⁻¹ : A) • x := by
  simp only [restrictScalarsIsoOfUnit, NatIso.ofComponents_inv_app]
  -- Reduce the restricted carrier to M to match the inverse additive equivalence.
  erw [restrictScalarsIsoOfAddEquiv_inv_apply, DistribMulAction.toAddEquiv_symm_apply,
    Units.smul_def _ x]

/-- The identity unit induces the identity comparison. -/
@[simp]
theorem restrictScalarsIsoOfUnit_one :
    f.restrictScalarsIsoOfUnit.{v} f 1 (by simp) = Iso.refl _ := by
  ext M : 3
  apply ConcreteCategory.hom_ext
  intro x
  -- The restricted source has the same carrier as M.
  erw [restrictScalarsIsoOfUnit_hom_app_apply]
  exact one_smul A (show M from x)

/-- Successive comparisons act by the product in reverse order. -/
theorem restrictScalarsIsoOfUnit_trans (k : B →+* A) (w : Aˣ)
    (hw : ∀ a, ↑w * g' a = k a * ↑w) :
    f.restrictScalarsIsoOfUnit.{v} g' u hu ≪≫ g'.restrictScalarsIsoOfUnit k w hw =
      f.restrictScalarsIsoOfUnit k (w * u)
        (by intro a; rw [Units.val_mul, mul_assoc, hu, ← mul_assoc, hw, mul_assoc]) := by
  ext M : 3
  apply ConcreteCategory.hom_ext
  intro x
  simp only [Iso.trans_hom, NatTrans.comp_app, ModuleCat.comp_apply]
  -- All three restrictions have underlying carrier M.
  erw [restrictScalarsIsoOfUnit_hom_app_apply, restrictScalarsIsoOfUnit_hom_app_apply,
    restrictScalarsIsoOfUnit_hom_app_apply]
  exact (mul_smul (w : A) (u : A) (show M from x)).symm

/-- The inverse comparison acts by the inverse intertwining unit. -/
theorem restrictScalarsIsoOfUnit_symm :
    (f.restrictScalarsIsoOfUnit.{v} g' u hu).symm =
      g'.restrictScalarsIsoOfUnit f u⁻¹ (fun a => SemiconjBy.units_inv_symm_left (hu a)) := by
  ext M : 3
  apply ConcreteCategory.hom_ext
  intro x
  -- Both restricted modules have the underlying carrier of M.
  rw [Iso.symm_hom]
  exact (f.restrictScalarsIsoOfUnit_inv_app_apply g' u hu M x).trans
    (g'.restrictScalarsIsoOfUnit_hom_app_apply f u⁻¹ _ M x).symm

end Unit

end RingHom

namespace AlgHom

open scoped ModuleCat.Algebra

variable {R : Type*} [CommSemiring R] {Γ Γ' : Type*} [Ring Γ] [Ring Γ'] [Algebra R Γ]
  [Algebra R Γ'] (σ : Γ →ₐ[R] Γ') (hσ : Function.Surjective σ) (W : Type v) [AddCommGroup W]
  [Module Γ' W] [Module R W] [IsScalarTower R Γ' W]

/-- **Endomorphisms after restriction of scalars along a surjection.** Restricting the scalars of
a `Γ'`-module `W` along a surjective homomorphism of `R`-algebras `σ : Γ → Γ'` does not change its
endomorphism algebra: an additive endomorphism of `W` commutes with `σ γ` for all `γ` exactly when
it commutes with every element of `Γ'`. -/
noncomputable def moduleEndRestrictScalarsAlgEquiv :
    Module.End Γ ((ModuleCat.restrictScalars (σ : Γ →+* Γ')).obj (ModuleCat.of Γ' W)) ≃ₐ[R]
      Module.End Γ' W :=
  AlgEquiv.ofCommutes
  { -- The restricted module has carrier `W` and action `γ • w = σ γ • w`, by definition.
    toFun φ :=
      { toFun w := φ w
        map_add' := φ.map_add
        map_smul' γ w := by
          obtain ⟨γ, rfl⟩ := hσ γ
          exact φ.map_smul γ w }
    -- The same definitional carrier and action, read in the other direction.
    invFun ψ :=
      { toFun w := ψ w
        map_add' := ψ.map_add
        map_smul' γ w := ψ.map_smul (σ γ) w }
    left_inv _ := rfl
    right_inv _ := rfl
    map_mul' _ _ := rfl
    map_add' _ _ := rfl }
  fun r ↦ LinearMap.ext fun w ↦
    -- `smul_def` unfolds the action on the restricted module, whose carrier is `W`.
    (ModuleCat.restrictScalars.smul_def (M := ModuleCat.of Γ' W) (σ : Γ →+* Γ')
      (algebraMap R Γ r) w).trans <| by
        rw [Module.algebraMap_end_apply, ← algebraMap_smul Γ' r w]
        exact congrArg (· • w) (σ.commutes r)

/-- `AlgHom.moduleEndRestrictScalarsAlgEquiv` keeps the underlying function. -/
@[simp]
theorem moduleEndRestrictScalarsAlgEquiv_apply
    (φ : Module.End Γ ((ModuleCat.restrictScalars (σ : Γ →+* Γ')).obj (ModuleCat.of Γ' W)))
    (w : W) : σ.moduleEndRestrictScalarsAlgEquiv hσ W φ w = φ w :=
  (rfl)

/-- The inverse of `AlgHom.moduleEndRestrictScalarsAlgEquiv` keeps the underlying function. -/
@[simp]
theorem moduleEndRestrictScalarsAlgEquiv_symm_apply (ψ : Module.End Γ' W) (w : W) :
    (σ.moduleEndRestrictScalarsAlgEquiv hσ W).symm ψ w = ψ w :=
  (rfl)

end AlgHom

end Iso

namespace CategoryTheory.Functor

universe w v' u'

variable {C : Type u'} [Category.{v'} C] {S S' : Type*} [Ring S] [Ring S']

/-- Restricting scalars does not change the underlying abelian-group functor. -/
@[simp]
theorem moduleCoeff_comp_restrictScalars (Φ : C ⥤ ModuleCat.{w} S) (f : S' →+* S) :
    moduleCoeff (Φ ⋙ ModuleCat.restrictScalars.{w} f) = moduleCoeff Φ :=
  -- `ModuleCat.restrictScalars f` keeps the underlying abelian group of each module
  (rfl)

/-- The scalar action restricted along `f` is the scalar action of `Φ` composed with `f`. -/
@[simp]
theorem moduleScalarAction_comp_restrictScalars (Φ : C ⥤ ModuleCat.{w} S) (f : S' →+* S)
    (s : S') :
    moduleScalarAction (Φ ⋙ ModuleCat.restrictScalars.{w} f) s = moduleScalarAction Φ (f s) :=
  End.ext (by
    ext c x
    exact (moduleScalarAction_app_apply _ s c x).trans
      ((ModuleCat.restrictScalars.smul_def f (M := Φ.obj c) s x).trans
        (moduleScalarAction_app_apply Φ (f s) c x).symm))

end CategoryTheory.Functor
