/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.Algebra.Category.ModuleCat.Colimits
public import TauCeti.Algebra.Category.ModuleCat.Pseudofunctor
public import TauCeti.Algebra.Category.ModuleCat.Smooth.Basic
public import TauCeti.Algebra.Category.ModuleCat.Twist
public import TauCeti.Topology.Algebra.Module.CoefficientwiseContinuous

/-!
# Modules with coefficients which are discrete over a topological algebra

Let `Λ` be a topological algebra over a commutative ring `k` and let `R` be a commutative
`k`-algebra. A module over `R ⊗[k] Λ` is a `Λ`-module with a commuting `R`-linear structure. This
file studies the modules over `R ⊗[k] Λ` which are discrete as `Λ`-modules
(`TauCeti.relativeDiscreteModules`), that is, whose orbit maps `l ↦ (1 ⊗ l) • m` are continuous on
`Λ` for the discrete topology on the module. No topology on `R` or on `R ⊗[k] Λ` is involved.

## Main definitions

* `TauCeti.relativeDiscreteModules k Λ R`: the modules over `R ⊗[k] Λ` which are discrete over `Λ`.
* `CommAlgCat.discreteForgetCoefficients Λ R` and `CommAlgCat.discreteReduction Λ f`: the underlying
  `Λ`-module and the base change along `f` of a relatively discrete module, as functors to the
  discrete `Λ`-modules.

## Main results

* Relative discreteness is closed under subobjects, quotients, finite limits and all colimits.
* `CommAlgCat.relativeDiscreteModules_moduleCatBaseChange`: base change `M ↦ S ⊗[R] M` preserves
  relative discreteness, without any flatness.
* `TauCeti.relativeDiscreteModules_restrictScalars`: restriction of scalars along a ring
  homomorphism `R ⊗[k] Λ → S ⊗[k] Λ'` which is coefficientwise continuous on `Λ`
  (`TauCeti.IsCoefficientwiseContinuous`) preserves relative discreteness.
* `TauCeti.isCoefficientwiseContinuous_symm_of_one_tmul`: the inverse of an automorphism of
  `R ⊗[k] Λ` which extends an automorphism of `Λ` with continuous inverse is coefficientwise
  continuous on `Λ`.
* `CommAlgCat.isCoefficientwiseContinuous_symm_of_semiconj`: coefficientwise continuity on `Λ` of
  inverses of automorphisms passes from `R ⊗[k] Λ` to `S ⊗[k] Λ` along a morphism `R ⟶ S` which
  intertwines the automorphisms.
* `MonoidHom.isStableUnderLeftAction_relativeDiscreteModules`: twisting by automorphisms of
  `R ⊗[k] Λ` whose inverses are coefficientwise continuous on `Λ` preserves relative discreteness.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of discrete modules over a varying commutative base.
-/

public section

universe w v u

open CategoryTheory Limits TauCeti
open scoped TensorProduct ModuleCat.Algebra

namespace TauCeti

variable {k : Type*} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] [TopologicalSpace Λ]
  {R : Type*} [CommRing R] [Algebra k R]

variable (k Λ R) in
/-- The modules over `R ⊗[k] Λ` which are discrete as `Λ`-modules: every orbit map
`l ↦ (1 ⊗ l) • m` is continuous on `Λ` for the discrete topology on the module. -/
def relativeDiscreteModules : ObjectProperty (ModuleCat.{w} (R ⊗[k] Λ)) :=
  (discreteModules Λ).inverseImage (ModuleCat.restrictScalars
    (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom)

/-- A module over `R ⊗[k] Λ` is relatively discrete when its underlying `Λ`-module is discrete. -/
theorem relativeDiscreteModules_iff (M : ModuleCat.{w} (R ⊗[k] Λ)) :
    relativeDiscreteModules k Λ R M ↔ discreteModules Λ ((ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom).obj M) :=
  Iff.rfl

/-- A module over `R ⊗[k] Λ` is relatively discrete if and only if every set
`{l | (1 ⊗ l) • m = x}` is open in `Λ`. -/
theorem relativeDiscreteModules_iff_isOpen (M : ModuleCat.{w} (R ⊗[k] Λ)) :
    relativeDiscreteModules k Λ R M ↔ ∀ m x : M, IsOpen {l : Λ | ((1 : R) ⊗ₜ[k] l) • m = x} :=
  -- `l` acts on the restriction as `1 ⊗ l` acts on `M`, by `ModuleCat.restrictScalars.smul_def`.
  (relativeDiscreteModules_iff M).trans discreteModules_iff_isOpen

/-- Relative discreteness passes to submodules. -/
instance : (relativeDiscreteModules.{w} k Λ R).IsClosedUnderSubobjects :=
  inferInstanceAs ((discreteModules Λ).inverseImage _).IsClosedUnderSubobjects

/-- Relative discreteness passes to quotients. -/
instance : (relativeDiscreteModules.{w} k Λ R).IsClosedUnderQuotients :=
  inferInstanceAs ((discreteModules Λ).inverseImage _).IsClosedUnderQuotients

/-- The zero module is relatively discrete. -/
instance : (relativeDiscreteModules.{w} k Λ R).ContainsZero :=
  inferInstanceAs ((discreteModules Λ).inverseImage _).ContainsZero

/-- Relative discreteness is closed under finite limits. -/
instance : (relativeDiscreteModules.{w} k Λ R).IsClosedUnderFiniteLimits where
  isClosedUnderLimitsOfShape J _ _ :=
    inferInstanceAs (((discreteModules Λ).inverseImage _).IsClosedUnderLimitsOfShape J)

/-- Relative discreteness is closed under colimits. -/
instance (J : Type*) [Category* J] :
    (relativeDiscreteModules.{w} k Λ R).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro M ⟨p⟩
    -- The colimit is spanned over `Λ` by the images of its components.
    let i := (Algebra.TensorProduct.includeRight : Λ →ₐ[k] R ⊗[k] Λ).toRingHom
    rw [relativeDiscreteModules_iff]
    refine discreteModules_of_iSup_range_eq_top
      (fun j => ((ModuleCat.restrictScalars i).map (p.ι.app j)).hom)
      (eq_top_iff.2 fun (m : M) _ => ?_)
      fun j => (relativeDiscreteModules_iff _).1 (p.prop_diag_obj j)
    have hm := (ModuleCat.iSup_range_eq_top_of_isColimit p.isColimit).ge
      (Submodule.mem_top (x := m))
    induction hm using Submodule.iSup_induction' with
    | mem j x hx =>
      obtain ⟨n, rfl⟩ := hx
      -- The restriction of `p.ι.app j` is the same map, by `ModuleCat.restrictScalars.map_apply`.
      exact Submodule.mem_iSup_of_mem j ⟨n, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)

/-- Restriction of scalars along a ring homomorphism `σ : R ⊗[k] Λ → S ⊗[k] Λ'` which is
coefficientwise continuous on `Λ` carries modules which are discrete over `Λ'` to modules which are
discrete over `Λ`. -/
theorem relativeDiscreteModules_restrictScalars {S : Type*} [CommRing S] [Algebra k S]
    {Λ' : Type*} [Ring Λ'] [Algebra k Λ'] [TopologicalSpace Λ'] {σ : R ⊗[k] Λ →+* S ⊗[k] Λ'}
    (hσ : IsCoefficientwiseContinuous fun l => σ ((1 : R) ⊗ₜ[k] l))
    {M : ModuleCat.{w} (S ⊗[k] Λ')} (hM : relativeDiscreteModules k Λ' S M) :
    relativeDiscreteModules k Λ R ((ModuleCat.restrictScalars σ).obj M) := by
  obtain ⟨n, r, τ, hτ, h⟩ := isCoefficientwiseContinuous_iff.1 hσ
  rw [relativeDiscreteModules_iff_isOpen] at hM ⊢
  let : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have hc (m : M) : Continuous fun l : Λ' => ((1 : S) ⊗ₜ[k] l) • m :=
    continuous_discrete_rng.2 fun y => hM m y
  have hl (m : M) (l : Λ) :
      σ ((1 : R) ⊗ₜ[k] l) • m = ∑ i, r i • ((1 : S) ⊗ₜ[k] τ i l) • m := by
    simp only [h l, Finset.sum_smul, ← smul_assoc, ← TensorProduct.tmul_eq_smul_one_tmul]
  have ho (m x : M) : IsOpen {l : Λ | σ ((1 : R) ⊗ₜ[k] l) • m = x} := by
    simp only [hl]
    exact (isOpen_discrete ({x} : Set M)).preimage (continuous_finsetSum _ fun i _ =>
      (continuous_of_discreteTopology (f := (r i • · : M → M))).comp ((hc m).comp (hτ i)))
  -- `1 ⊗ l` acts on the restriction as its image under `σ`, by
  -- `ModuleCat.restrictScalars.smul_def`.
  exact ho

/-- If an automorphism `e` of `R ⊗[k] Λ` is given by an automorphism `f` of `Λ` on the tensors
`1 ⊗ l`, and the inverse of `f` is continuous, then the inverse of `e` is coefficientwise continuous
on `Λ`. -/
theorem isCoefficientwiseContinuous_symm_of_one_tmul {e : RingAut (R ⊗[k] Λ)} {f : Λ ≃ₐ[k] Λ}
    (hf : Continuous f.symm) (he : ∀ l, e ((1 : R) ⊗ₜ[k] l) = 1 ⊗ₜ[k] f l) :
    IsCoefficientwiseContinuous fun l => e.symm ((1 : R) ⊗ₜ[k] l) := by
  have h (l : Λ) : e.symm ((1 : R) ⊗ₜ[k] l) = 1 ⊗ₜ[k] f.symm l :=
    (RingEquiv.symm_apply_eq e).2 (by rw [he, AlgEquiv.apply_symm_apply])
  simpa only [h] using .tmul (1 : R) hf

end TauCeti

namespace CommAlgCat

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] [TopologicalSpace Λ]
  {R S : CommAlgCat.{u} k}

/-- Base change preserves discreteness over `Λ`. -/
theorem relativeDiscreteModules_moduleCatBaseChange (f : R ⟶ S)
    {M : ModuleCat.{u} (R ⊗[k] Λ)} (hM : relativeDiscreteModules k Λ R M) :
    relativeDiscreteModules k Λ S ((moduleCatBaseChange Λ f).obj M) := by
  rw [relativeDiscreteModules_iff] at hM ⊢
  -- The base change is spanned by the images of the `Λ`-linear maps `m ↦ s ⊗ m`, for `s` in `S`.
  let g (s : S) :=
    ((moduleCatBaseChangeUnit Λ f).app M ≫ (forgetCoefficients Λ S).map (s • 𝟙 _)).hom
  have hg (s : S) (m : M) : g s m = moduleCatBaseChangeTmul Λ f s m := by
    have hs : s • moduleCatBaseChangeTmul Λ f 1 m = moduleCatBaseChangeTmul Λ f s m := by
      rw [← algebraMap_smul (S ⊗[k] Λ), algebraMap_smul_moduleCatBaseChangeTmul, mul_one]
    exact (congrArg ((forgetCoefficients Λ S).map (s • 𝟙 _)).hom
      (moduleCatBaseChangeUnit_app_hom_apply Λ f M m)).trans
        ((forgetCoefficients_map_smul_id_hom_apply Λ _ s _).trans hs)
  refine discreteModules_of_iSup_range_eq_top g (eq_top_iff.2 fun x _ => ?_) fun _ => hM
  induction x using moduleCatBaseChange_obj_inductionOn with
  | tmul s m => exact Submodule.mem_iSup_of_mem s ⟨m, hg s m⟩
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

variable (Λ R) in
/-- The discrete `Λ`-module underlying a relatively discrete module over `R ⊗[k] Λ`. -/
@[expose] noncomputable def discreteForgetCoefficients :
    (relativeDiscreteModules.{u} k Λ R).FullSubcategory ⥤
      (discreteModules.{u} Λ).FullSubcategory :=
  (discreteModules Λ).lift ((relativeDiscreteModules k Λ R).ι ⋙ forgetCoefficients Λ R)
    fun Y ↦ (relativeDiscreteModules_iff Y.obj).1 Y.property

/-- The module underlying `discreteForgetCoefficients` is the underlying `Λ`-module. -/
@[simp]
theorem discreteForgetCoefficients_obj_obj
    (Y : (relativeDiscreteModules.{u} k Λ R).FullSubcategory) :
    ((discreteForgetCoefficients Λ R).obj Y).obj = (forgetCoefficients Λ R).obj Y.obj :=
  rfl

/-- The map underlying `discreteForgetCoefficients` is the underlying `Λ`-linear map. -/
@[simp]
theorem discreteForgetCoefficients_map_hom
    {Y Z : (relativeDiscreteModules.{u} k Λ R).FullSubcategory} (φ : Y ⟶ Z) :
    ((discreteForgetCoefficients Λ R).map φ).hom = (forgetCoefficients Λ R).map φ.hom :=
  rfl

variable (Λ) in
/-- The reduction `S ⊗[R] Y` of a relatively discrete module `Y` over `R ⊗[k] Λ` along
`f : R ⟶ S`, as a discrete `Λ`-module. -/
@[expose] noncomputable def discreteReduction (f : R ⟶ S) :
    (relativeDiscreteModules.{u} k Λ R).FullSubcategory ⥤
      (discreteModules.{u} Λ).FullSubcategory :=
  (discreteModules Λ).lift
    ((relativeDiscreteModules k Λ R).ι ⋙ moduleCatBaseChange Λ f ⋙ forgetCoefficients Λ S)
    fun Y ↦ (relativeDiscreteModules_iff _).1
      (relativeDiscreteModules_moduleCatBaseChange f Y.property)

/-- The module underlying `discreteReduction` is the base change. -/
@[simp]
theorem discreteReduction_obj_obj (f : R ⟶ S)
    (Y : (relativeDiscreteModules.{u} k Λ R).FullSubcategory) :
    ((discreteReduction Λ f).obj Y).obj =
      (forgetCoefficients Λ S).obj ((moduleCatBaseChange Λ f).obj Y.obj) :=
  rfl

/-- The map underlying `discreteReduction` is the base change of the map. -/
@[simp]
theorem discreteReduction_map_hom (f : R ⟶ S)
    {Y Z : (relativeDiscreteModules.{u} k Λ R).FullSubcategory} (φ : Y ⟶ Z) :
    ((discreteReduction Λ f).map φ).hom =
      (forgetCoefficients Λ S).map ((moduleCatBaseChange Λ f).map φ.hom) :=
  rfl

/-- The reduction of a map `φ` sends `s ⊗ y` to `s ⊗ φ y`. -/
theorem discreteReduction_map_hom_hom_tmul (f : R ⟶ S)
    {Y Z : (relativeDiscreteModules.{u} k Λ R).FullSubcategory} (φ : Y ⟶ Z) (s : S) (y : Y.obj) :
    ((discreteReduction Λ f).map φ).hom.hom (moduleCatBaseChangeTmul Λ f s y) =
      moduleCatBaseChangeTmul Λ f s (φ.hom.hom y) :=
  -- By `discreteReduction_map_hom` the map is a base change, regarded as `Λ`-linear. This does not
  -- change the elements or the underlying map, by definition.
  moduleCatBaseChange_map_hom_tmul Λ f φ.hom s y

/-- Two morphisms of discrete `Λ`-modules out of a reduction are equal if they agree on the tensors
`s ⊗ y`. -/
theorem discreteReduction_hom_ext (f : R ⟶ S)
    {Y : (relativeDiscreteModules.{u} k Λ R).FullSubcategory}
    {N : (discreteModules.{u} Λ).FullSubcategory} {φ ψ : (discreteReduction Λ f).obj Y ⟶ N}
    (h : ∀ (s : S) (y : Y.obj), φ.hom.hom (moduleCatBaseChangeTmul Λ f s y) =
      ψ.hom.hom (moduleCatBaseChangeTmul Λ f s y)) : φ = ψ := by
  refine InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  -- By `discreteReduction_obj_obj` the reduction is the base change, regarded as a `Λ`-module. This
  -- does not change the elements or their addition, by definition.
  exact moduleCatBaseChange_obj_inductionOn Λ f (N := Y.obj) x h fun x y hx hy ↦
    (map_add φ.hom.hom x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add ψ.hom.hom x y).symm)

/-- If `f ⊗ id` intertwines automorphisms `e` of `R ⊗[k] Λ` and `e'` of `S ⊗[k] Λ`, and the inverse
of `e` is coefficientwise continuous on `Λ`, so is the inverse of `e'`. -/
theorem isCoefficientwiseContinuous_symm_of_semiconj {f : R ⟶ S} {e : RingAut (R ⊗[k] Λ)}
    {e' : RingAut (S ⊗[k] Λ)}
    (hf : Function.Semiconj (Algebra.TensorProduct.map f.hom (AlgHom.id k Λ)) e e')
    (he : IsCoefficientwiseContinuous fun l => e.symm ((1 : R) ⊗ₜ[k] l)) :
    IsCoefficientwiseContinuous fun l => e'.symm ((1 : S) ⊗ₜ[k] l) := by
  have h (l : Λ) : e'.symm ((1 : S) ⊗ₜ[k] l) =
      Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) (e.symm (1 ⊗ₜ[k] l)) := by
    simpa using
      (hf.inverses_right e.apply_symm_apply e'.symm_apply_apply ((1 : R) ⊗ₜ[k] l)).symm
  simp only [h]
  exact he.map f.hom.toLinearMap (g := LinearMap.id) continuous_id

end CommAlgCat

namespace MonoidHom

variable {H : Type*} [Monoid H] {k : Type*} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ]
  [TopologicalSpace Λ] {R : Type*} [CommRing R] [Algebra k R] (a : H →* RingAut (R ⊗[k] Λ))

/-- Twisting by automorphisms whose inverses are coefficientwise continuous on `Λ` preserves
discreteness over `Λ`. -/
lemma isStableUnderLeftAction_relativeDiscreteModules
    (ha : ∀ h, IsCoefficientwiseContinuous fun l => (a h).symm ((1 : R) ⊗ₜ[k] l)) :
    letI := a.restrictScalarsMonoidalLeftAction.{w}
    (relativeDiscreteModules.{w} k Λ R).IsStableUnderLeftAction (Discrete H) :=
  isStableUnderLeftAction_restrictScalarsMonoidalLeftAction_iff.2 fun h _ hM =>
    relativeDiscreteModules_restrictScalars (σ := ((a h).symm : R ⊗[k] Λ →+* R ⊗[k] Λ)) (ha h) hM

end MonoidHom
