/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Skyscraper
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Submodule
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.RegularLocus
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Gluing local lattices inside a fixed generic vector space

On an integral scheme, `ofLocalLattices` glues any family locally realized by bundles.
The induced generic identification recovers the family at every stalk.

For the finite modification criterion, suppose the space is Noetherian of dimension at most one.
Prescribe free full lattices in a fixed generic vector space,
standard in a rational basis away from finitely many points.

* `exists_forall_modelLattice_eq_of_eventually_eq_span` constructs a bundle with a generic
  identification carrying the image of every stalk onto the prescribed lattice.
* `exists_forall_modelLattice_eq_of_eventually_eq` allows a reference bundle
  whose lattices agree with the prescribed ones away from finitely many points.
* `latticeSubmodule` cuts out a subsheaf of the skyscraper at the generic point.
  Its sections are precisely the rational vectors satisfying every local condition.
* `modelIso` identifies this construction with any given model of the same family.

The gluing takes place inside the common sheaf of rational vectors. At each point,
change rational coordinates to realize the prescribed lattice there. The change only
affects finitely many other lattices, so deleting those points gives a local model.
The stalk comparison then follows by extending a vector to a neighborhood.
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry Opposite

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X] (V : Type u) [AddCommGroup V] [Module X.functionField V]

/-- The sheaf of rational vectors. -/
abbrev genericSkyscraper : X.Modules :=
  @TauCeti.SheafOfModules.skyscraper _ X.sheaf (genericPoint X) V _
    (inferInstanceAs (Module X.functionField V))

namespace FiniteLocallyFreeSheaf

variable {V} (L : ∀ x : X, Submodule (X.stalkSubring x) V)

/-- Rational sections satisfying the lattice condition at every point. -/
def latticeSections (U : X.Opens) : Submodule Γ(X, U) Γ(genericSkyscraper (X := X) V, U) where
  carrier := {s | ∀ x ∈ U, ∀ p : PLift (genericPoint X ∈ U), s p ∈ L x}
  zero_mem' := fun x _ _ ↦ (L x).zero_mem
  add_mem' ha hb x hx p := (L x).add_mem (ha x hx p) (hb x hx p)
  smul_mem' r s h x hx p := by
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    exact (L x).smul_mem ⟨_, X.germToFunctionField_mem_stalkSubring hx r⟩ (h x hx p)

@[simp]
theorem mem_latticeSections_iff (U : X.Opens) (s : Γ(genericSkyscraper (X := X) V, U)) :
    s ∈ latticeSections L U ↔ ∀ x ∈ U, ∀ p : PLift (genericPoint X ∈ U), s p ∈ L x :=
  Iff.rfl

/-- The subsheaf cut out by the lattice conditions. -/
def latticeSubmodule : (genericSkyscraper (X := X) V).Submodule where
  obj U := latticeSections L U.unop
  map i := fun {_} hs x hx p ↦ hs x (i.unop.le hx) ⟨i.unop.le p.down⟩
  isSheaf {U} s hs := by
    intro x hx p
    obtain ⟨W, i, hi, hxW⟩ := hs x hx
    have : Nonempty W := ⟨⟨x, hxW⟩⟩
    exact hi x hxW ⟨Scheme.genericPoint_mem W⟩

@[simp]
theorem latticeSubmodule_obj (U : (Opens X)ᵒᵖ) :
    (latticeSubmodule L).obj U = latticeSections L U.unop := by rfl

variable (E : FiniteLocallyFreeSheaf X)
  (e : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] V)

/-- The local lattice of a model in the chosen rational coordinates. -/
def modelLattice (x : X) : Submodule (X.stalkSubring x) V :=
  (E.localLattice x).map (e.restrictScalars (X.stalkSubring x)).toLinearMap

/-- Membership in transported coordinates can be checked in the source lattice. -/
@[simp]
theorem mem_modelLattice_iff (x : X) (v : V) :
    v ∈ modelLattice E e x ↔ e.symm v ∈ E.localLattice x := by
  exact Submodule.mem_map_equiv (E.localLattice x) (e := e.restrictScalars (X.stalkSubring x))

/-- Embed a model in the sheaf of rational vectors by its generic identification. -/
def modelHom : E.obj ⟶ genericSkyscraper (X := X) V where
  val :=
    { app := fun U ↦ ModuleCat.ofHom (Y := (genericSkyscraper (X := X) V).val.obj U)
        { toFun := fun s p ↦
            have : Nonempty U.unop := ⟨⟨_, p.down⟩⟩
            e (E.sectionsToGenericFiber U.unop s)
          map_add' := fun s t ↦ by
            funext p
            have : Nonempty U.unop := ⟨⟨_, p.down⟩⟩
            exact (congrArg e (map_add (E.sectionsToGenericFiber U.unop) s t)).trans
              (map_add e _ _)
          map_smul' := fun r s ↦ by
            funext p
            have : Nonempty U.unop := ⟨⟨_, p.down⟩⟩
            exact (congrArg e ((E.sectionsToGenericFiber U.unop).map_smulₛₗ r s)).trans
              (map_smul e _ _) }
      naturality := by
        intro U W i
        ext s
        funext p
        have : Nonempty W.unop := ⟨⟨_, p.down⟩⟩
        have : Nonempty U.unop := ⟨⟨_, i.unop.le p.down⟩⟩
        exact congrArg e (E.sectionsToGenericFiber_restrict i.unop s) }

@[simp]
theorem modelHom_app_apply (U : X.Opens) [Nonempty U] (s : Γ(E.obj, U))
    (p : PLift (genericPoint X ∈ U)) :
    (modelHom E e).app U s p = e (E.sectionsToGenericFiber U s) := by rfl

/-- The sections of the model fill precisely the prescribed subsheaf. -/
theorem mem_latticeSections_modelLattice_iff (U : X.Opens)
    (s : Γ(genericSkyscraper (X := X) V, U)) :
    s ∈ latticeSections (modelLattice E e) U ↔ ∃ t, (modelHom E e).app U t = s := by
  constructor
  · intro hs
    by_cases h : Nonempty U
    · let p : PLift (genericPoint X ∈ U) := ⟨Scheme.genericPoint_mem U⟩
      obtain ⟨t, ht⟩ := (E.mem_range_sectionsToGenericFiber_iff U (e.symm (s p))).mpr
        fun x hx ↦ (mem_modelLattice_iff E e x _).mp (hs x hx p)
      refine ⟨t, ?_⟩
      funext q
      rw [modelHom_app_apply, ht, e.apply_symm_apply]
    · exact ⟨0, funext fun p ↦ (h ⟨⟨_, p.down⟩⟩).elim⟩
  · rintro ⟨t, rfl⟩ x hx p
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    exact ⟨_, E.sectionsToGenericFiber_mem_localLattice hx t, (modelHom_app_apply E e U t p).symm⟩

/-- Recover any given bundle from the lattice conditions on its generic vectors. -/
def modelIso : E.obj ≅ (latticeSubmodule (modelLattice E e)).toSheafOfModules := by
  let N := latticeSubmodule (modelLattice E e)
  have h (U : (Opens X)ᵒᵖ) (s : E.obj.val.obj U) :
      (modelHom E e).val.app U s ∈ N.obj U :=
    (mem_latticeSections_modelLattice_iff E e U.unop _).mpr ⟨s, rfl⟩
  have hi : IsIso (N.lift (modelHom E e) h) := by
    refine N.isIso_lift _ _ ?_ fun U s hs ↦
      (mem_latticeSections_modelLattice_iff E e U.unop s).mp hs
    intro U s t he
    by_cases hu : Nonempty U.unop
    · let p : PLift (genericPoint X ∈ U.unop) := ⟨Scheme.genericPoint_mem U.unop⟩
      -- The presheaf component at U is the sheaf morphism evaluated on U.unop.
      have he' := (modelHom_app_apply E e U.unop s p).symm.trans (congrFun he p)
      exact E.sectionsToGenericFiber_injective U.unop
        (e.injective (he'.trans (modelHom_app_apply E e U.unop t p)))
    · exact TopCat.Presheaf.section_ext ⟨E.obj.presheaf, E.obj.isSheaf⟩ U.unop _ _
        fun x hx ↦ (hu ⟨⟨x, hx⟩⟩).elim
  exact @asIso _ _ _ _ (N.lift (modelHom E e) h) hi

@[simp]
theorem modelIso_hom_ι :
    (modelIso E e).hom ≫ (latticeSubmodule (modelLattice E e)).ι = modelHom E e := by
  apply SheafOfModules.Submodule.lift_ι

/-- Equal lattice conditions on an open give the same sheaf there. -/
private def latticeRestrictIso (L' : ∀ x : X, Submodule (X.stalkSubring x) V) (U : X.Opens)
    (h : ∀ x ∈ U, L x = L' x) :
    Scheme.Modules.restrict (latticeSubmodule L).toSheafOfModules U.ι ≅
      Scheme.Modules.restrict (latticeSubmodule L').toSheafOfModules U.ι :=
  ((Scheme.Modules.overFunctorEquiv U).app _).symm ≪≫
    (Scheme.Modules.overEquiv U).functor.mapIso
      ((latticeSubmodule L).overIsoOfEq (latticeSubmodule L') U fun W i ↦ by
        ext s
        exact ⟨fun hs x hx p ↦ (h x (i.le hx)) ▸ hs x hx p,
          fun hs x hx p ↦ (h x (i.le hx)).symm ▸ hs x hx p⟩) ≪≫
    (Scheme.Modules.overFunctorEquiv U).app _

/-- If the prescribed lattices locally come from bundle models, their common
rational sections glue to a finite locally free sheaf. -/
theorem isFiniteLocallyFree_latticeSubmodule
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ (F : FiniteLocallyFreeSheaf X)
      (f : ((genericFiber X).obj F).obj ≃ₗ[X.functionField] V),
        ∀ y ∈ U, L y = modelLattice F f y) :
    Scheme.Modules.isFiniteLocallyFree X (latticeSubmodule L).toSheafOfModules := by
  refine Scheme.Modules.isFiniteLocallyFree_of_forall_exists_open _ fun x ↦ ?_
  obtain ⟨U, hx, F, f, hf⟩ := h x
  refine ⟨U, hx, (Scheme.Modules.isFiniteLocallyFree U.toScheme).prop_of_iso
    (((Scheme.Modules.restrictFunctor U.ι).mapIso (modelIso F f)) ≪≫
      (latticeRestrictIso L _ U hf).symm) ?_⟩
  exact Scheme.Modules.isFiniteLocallyFree_restrict U.ι F.property

open Filter

instance isFullLattice_modelLattice (x : X) :
    (modelLattice E e x).IsFullLattice X.functionField :=
  Submodule.IsFullLattice.map (E.localLattice x) e

instance free_modelLattice (x : X) : Module.Free (X.stalkSubring x) (modelLattice E e x) :=
  Module.Free.of_equiv ((E.localLattice x).equivMapOfInjective
    (e.restrictScalars (X.stalkSubring x)).toLinearMap e.injective)

private theorem fullLattice_genericPoint_eq_top
    (M : Submodule (X.stalkSubring (genericPoint X)) V) [M.IsFullLattice X.functionField] :
    M = ⊤ := by
  rw [← Submodule.span_eq M]
  exact X.span_stalkSubring_eq_top_of_coheight_eq_zero
    (Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint)
    (Submodule.IsFullLattice.span_eq_top (A := X.functionField) (M := M))

/-- At the generic point the lattice imposes no condition. -/
@[simp]
theorem modelLattice_genericPoint : modelLattice E e (genericPoint X) = ⊤ :=
  fullLattice_genericPoint_eq_top _

section Curve

variable [NoetherianSpace X]

/-- Rational coordinates on a bundle yield the standard lattice for any fixed
rational basis, outside a finite set. -/
theorem eventually_modelLattice_eq_span (hX : topologicalKrullDim X ≤ 1)
    {I : Type*} [Finite I] (b : Module.Basis I X.functionField V) :
    ∀ᶠ x in cofinite, modelLattice E e x = Submodule.span (X.stalkSubring x) (Set.range b) := by
  let c := b.map e.symm
  have he : ∀ᶠ x in cofinite, E.localLattice x =
      Submodule.span (X.stalkSubring x) (Set.range c) := by
    apply Scheme.finite_of_isClosed_of_genericPoint_notMem hX
      (E.isOpen_setOfPred_localLattice_eq_span (Set.finite_range c)).isClosed_compl
    apply not_not.mpr
    have hg := Order.coheight_eq_zero.mpr (Scheme.isMax_genericPoint (X := X))
    exact (E.localLattice_eq_top_of_coheight_eq_zero hg).trans
      (X.span_stalkSubring_eq_top_of_coheight_eq_zero hg c.span_eq).symm
  filter_upwards [he] with x hx
  unfold modelLattice
  rw [hx, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i
  exact e.apply_symm_apply (b i)

omit [NoetherianSpace X] in
include e in
/-- Change rational coordinates so that a prescribed full lattice is realized
at a given point when the lattice is free. -/
theorem exists_modelLattice_eq (x : X)
    (M : Submodule (X.stalkSubring x) V) [M.IsFullLattice X.functionField]
    [Module.Free (X.stalkSubring x) M] :
    ∃ f : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] V, modelLattice E f x = M := by
  obtain ⟨g⟩ := Submodule.nonempty_linearEquiv_of_isFullLattice X.functionField
    (modelLattice E e x) M
  refine ⟨e.trans (g.extendOfIsFullLattice (K := X.functionField)), ?_⟩
  have h := g.extendOfIsFullLattice_map (K := X.functionField)
  unfold modelLattice at h
  rw [← Submodule.map_comp] at h
  have he : ((e.trans (g.extendOfIsFullLattice (K := X.functionField))).restrictScalars
      (X.stalkSubring x)).toLinearMap =
      ((g.extendOfIsFullLattice (K := X.functionField)).restrictScalars
        (X.stalkSubring x)).toLinearMap.comp (e.restrictScalars (X.stalkSubring x)).toLinearMap :=
    rfl
  rw [modelLattice, he]
  exact h

/-- After a finite change of full lattices, every point has a neighborhood
on which one rational identification realizes all the new lattices. -/
theorem exists_open_forall_eq_modelLattice (hX : topologicalKrullDim X ≤ 1)
    [∀ x : X, Module.Free (X.stalkSubring x) (L x)]
    [∀ x, (L x).IsFullLattice X.functionField]
    (hfin : ∀ᶠ x in cofinite, L x = modelLattice E e x) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ f : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] V,
      ∀ y ∈ U, L y = modelLattice E f y := by
  obtain ⟨f, hf⟩ := exists_modelLattice_eq E e x (L x)
  have he : ∀ᶠ y in cofinite, L y = modelLattice E f y := by
    have := Module.Finite.equiv e
    let b := Module.Free.chooseBasis X.functionField V
    filter_upwards [hfin, E.eventually_modelLattice_eq_span e hX b,
      E.eventually_modelLattice_eq_span f hX b] with y hy h₁ h₂
    exact hy.trans (h₁.trans h₂.symm)
  let S := {y | L y ≠ modelLattice E f y}
  have hs : S.Finite := he
  have hc : IsClosed S := by
    rw [← Set.biUnion_of_singleton S]
    refine hs.isClosed_biUnion fun y hy ↦ Scheme.isClosed_singleton_of_ne_genericPoint hX ?_
    rintro rfl
    exact hy ((fullLattice_genericPoint_eq_top _).trans (E.modelLattice_genericPoint f).symm)
  exact ⟨⟨Sᶜ, hc.isOpen_compl⟩, fun h ↦ h hf.symm, f, fun _ h ↦ not_not.mp h⟩

end Curve

section Recovery

-- Both scalar actions use the stalk of the structure sheaf at the generic point.
attribute [local instance] genericStalkModule

/-- The function-field action on rational vectors as an action by the generic stalk. -/
local instance skyscraperValueModule :
    Module (TopCat.Presheaf.stalk (C := CommRingCat) X.sheaf.obj (genericPoint X)) V :=
  inferInstanceAs (Module X.functionField V)

variable (φ : E.obj ⟶ genericSkyscraper (X := X) V)

/-- The linear map from the generic fiber of `E` to `V` induced by the morphism `φ`
to the sheaf of rational vectors. -/
def genericFiberDesc : ((genericFiber X).obj E).obj →ₗ[X.functionField] V :=
  (TauCeti.SheafOfModules.skyscraperHomEquiv (R := X.sheaf) (genericPoint X) V E.obj).symm φ
    |>.comp E.genericStalkEquiv.symm.toLinearMap

theorem genericFiberDesc_genericStalkEquiv (m : E.obj.presheaf.stalk (genericPoint X)) :
    E.genericFiberDesc φ (E.genericStalkEquiv m) =
      (TauCeti.SheafOfModules.skyscraperHomEquiv (R := X.sheaf) (genericPoint X) V E.obj).symm
        φ m := by
  exact congrArg
    ((TauCeti.SheafOfModules.skyscraperHomEquiv (R := X.sheaf) (genericPoint X) V E.obj).symm φ)
    (E.genericStalkEquiv.symm_apply_apply m)

/-- On the image of a section `s`, the induced map on the generic fiber evaluates
`φ.app U s` at the generic point. -/
@[simp]
theorem genericFiberDesc_sectionsToGenericFiber (U : X.Opens) [Nonempty U] (s : Γ(E.obj, U)) :
    E.genericFiberDesc φ (E.sectionsToGenericFiber U s) =
      φ.app U s ⟨Scheme.genericPoint_mem U⟩ := by
  rw [← E.stalkToGenericFiber_germ (genericPoint X) U (Scheme.genericPoint_mem U),
    ← E.genericStalkEquiv_apply, E.genericFiberDesc_genericStalkEquiv]
  exact TauCeti.SheafOfModules.skyscraperHomEquiv_symm_apply_germ
    (R := X.sheaf) _ V E.obj φ U (Scheme.genericPoint_mem U) s

/-- The image of each local lattice under the induced map on the generic fiber
consists of values represented by sections on a neighborhood of the point. -/
theorem mem_genericFiberDesc_image_localLattice_iff (x : X) (v : V) :
    v ∈ E.genericFiberDesc φ '' (E.localLattice x : Set _) ↔
      ∃ (U : X.Opens) (_ : x ∈ U) (s : Γ(E.obj, U)) (p : PLift (genericPoint X ∈ U)),
        φ.app U s p = v := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨m, rfl⟩ := (E.mem_localLattice_iff _ _).mp hw
    obtain ⟨U, hx, s, rfl⟩ := E.obj.presheaf.exists_germ_eq m
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    exact ⟨U, hx, s, ⟨Scheme.genericPoint_mem U⟩, by
      rw [stalkToGenericFiber_germ, genericFiberDesc_sectionsToGenericFiber]⟩
  · rintro ⟨U, hx, s, p, rfl⟩
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    exact ⟨_, E.sectionsToGenericFiber_mem_localLattice hx s,
      E.genericFiberDesc_sectionsToGenericFiber φ U s⟩

/-- An embedding into the rational sheaf is injective on the generic fiber. -/
theorem genericFiberDesc_injective (h : ∀ U : X.Opens, Function.Injective (φ.app U)) :
    Function.Injective (E.genericFiberDesc φ) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨m, rfl⟩ := (E.mem_localLattice_iff (genericPoint X) v).mp
    (by rw [E.localLattice_genericPoint]; trivial)
  obtain ⟨U, hx, s, rfl⟩ := E.obj.presheaf.exists_germ_eq m
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  rw [stalkToGenericFiber_germ, genericFiberDesc_sectionsToGenericFiber] at hv
  have hs : s = 0 := h U (by rw [map_zero]; exact funext fun _ ↦ hv)
  rw [stalkToGenericFiber_germ, hs, map_zero]

end Recovery

section LocalModels

variable (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ (F : FiniteLocallyFreeSheaf X)
    (f : ((genericFiber X).obj F).obj ≃ₗ[X.functionField] V),
      ∀ y ∈ U, L y = modelLattice F f y)

/-- The bundle obtained by gluing the local models inside the sheaf of rational vectors. -/
@[expose] def ofLocalLattices : FiniteLocallyFreeSheaf X :=
  ⟨(latticeSubmodule L).toSheafOfModules, isFiniteLocallyFree_latticeSubmodule L h⟩

include h in
/-- For locally modeled lattices, membership of a fixed vector persists on a neighborhood. -/
theorem exists_open_forall_mem_of_mem (x : X) (v : V) (hv : v ∈ L x) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ y ∈ U, v ∈ L y := by
  obtain ⟨U, hx, E, f, hf⟩ := h x
  rw [hf x hx, mem_modelLattice_iff, mem_localLattice_iff] at hv
  obtain ⟨m, hm⟩ := hv
  obtain ⟨W, hxW, s, rfl⟩ := E.obj.presheaf.exists_germ_eq m
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  rw [stalkToGenericFiber_germ] at hm
  refine ⟨U ⊓ W, ⟨hx, hxW⟩, fun y hy ↦ ?_⟩
  rw [hf y hy.1, mem_modelLattice_iff, ← hm]
  exact E.sectionsToGenericFiber_mem_localLattice hy.2 s

private theorem image_localLattice_ofLocalLattices (x : X) :
    let F := ofLocalLattices L h
    F.genericFiberDesc (latticeSubmodule L).ι '' (F.localLattice x : Set _) = L x := by
  let F := ofLocalLattices L h
  let φ : F.obj ⟶ genericSkyscraper (X := X) V := (latticeSubmodule L).ι
  ext v
  rw [F.mem_genericFiberDesc_image_localLattice_iff φ]
  constructor
  · rintro ⟨U, hx, s, p, rfl⟩
    exact s.property x hx p
  · intro hv
    obtain ⟨U, hx, hU⟩ := exists_open_forall_mem_of_mem L h x v hv
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    exact ⟨U, hx, ⟨fun _ ↦ v, fun y hy _ ↦ hU y hy⟩, ⟨Scheme.genericPoint_mem U⟩, rfl⟩

/-- The generic identification of the glued bundle induced by its inclusion into the
sheaf of rational vectors. -/
def ofLocalLatticesEquiv :
    ((genericFiber X).obj (ofLocalLattices L h)).obj ≃ₗ[X.functionField] V := by
  let F := ofLocalLattices L h
  let φ : F.obj ⟶ genericSkyscraper (X := X) V := (latticeSubmodule L).ι
  have hi := F.genericFiberDesc_injective φ (fun _ _ _ h ↦ Subtype.ext h)
  have hs : Function.Surjective (F.genericFiberDesc φ) := by
    obtain ⟨U, hx, E, f, hf⟩ := h (genericPoint X)
    have ht := image_localLattice_ofLocalLattices L h (genericPoint X)
    dsimp only at ht
    rw [hf _ hx, modelLattice_genericPoint] at ht
    intro v
    obtain ⟨w, _, hw⟩ := (show v ∈ F.genericFiberDesc φ '' (F.localLattice (genericPoint X) : Set _)
      by rw [ht]; trivial)
    exact ⟨w, hw⟩
  exact LinearEquiv.ofBijective (F.genericFiberDesc φ) ⟨hi, hs⟩

@[simp]
theorem ofLocalLatticesEquiv_apply (v : ((genericFiber X).obj (ofLocalLattices L h)).obj) :
    ofLocalLatticesEquiv L h v =
      (ofLocalLattices L h).genericFiberDesc (V := V) (latticeSubmodule L).ι v := by
  rfl

/-- The generic identification recovers each prescribed lattice. -/
@[simp]
theorem modelLattice_ofLocalLattices (x : X) :
    modelLattice (ofLocalLattices L h) (ofLocalLatticesEquiv L h) x = L x := by
  apply SetLike.coe_injective
  rw [modelLattice, Submodule.map_coe]
  change (fun v ↦ ofLocalLatticesEquiv L h v) '' _ = _
  simp only [ofLocalLatticesEquiv_apply]
  exact image_localLattice_ofLocalLattices L h x

end LocalModels

variable [NoetherianSpace X]
variable (hX : topologicalKrullDim X ≤ 1)
    [∀ x : X, Module.Free (X.stalkSubring x) (L x)]
    [∀ x, (L x).IsFullLattice X.functionField]
    (hfin : ∀ᶠ x in cofinite, L x = modelLattice E e x)

include hX hfin

/-- On an integral scheme with Noetherian underlying space of dimension at most one,
free full lattices agreeing with those of a bundle away from finitely many points are
the stalk lattices of a bundle with generic fiber `V`. -/
theorem exists_forall_modelLattice_eq_of_eventually_eq :
    ∃ (F : FiniteLocallyFreeSheaf X)
      (f : ((genericFiber X).obj F).obj ≃ₗ[X.functionField] V), ∀ x, modelLattice F f x = L x :=
  by
    have h (x : X) : ∃ U : X.Opens, x ∈ U ∧ ∃ (F : FiniteLocallyFreeSheaf X)
        (f : ((genericFiber X).obj F).obj ≃ₗ[X.functionField] V),
          ∀ y ∈ U, L y = modelLattice F f y := by
      obtain ⟨U, hx, f, hf⟩ := exists_open_forall_eq_modelLattice L E e hX hfin x
      exact ⟨U, hx, E, f, hf⟩
    exact ⟨ofLocalLattices L h, ofLocalLatticesEquiv L h, modelLattice_ofLocalLattices L h⟩

omit hfin in
/-- Free full local lattices standard in a single rational basis away from finitely
many points are realized by a vector bundle with the given generic fiber. -/
theorem exists_forall_modelLattice_eq_of_eventually_eq_span {I : Type*} [Finite I]
    (b : Module.Basis I X.functionField V)
    (hb : ∀ᶠ x in cofinite, L x = Submodule.span (X.stalkSubring x) (Set.range b)) :
    ∃ (F : FiniteLocallyFreeSheaf X)
      (f : ((genericFiber X).obj F).obj ≃ₗ[X.functionField] V), ∀ x, modelLattice F f x = L x := by
  let J := ULift.{u} (Fin (Nat.card I))
  let r : I ≃ J := (Finite.equivFin I).trans Equiv.ulift.symm
  let c := b.reindex r
  let g := (genericFiberFreeIsoOfBasis (X := X)
    (M := ModuleCat.of X.functionField V) c).toLinearEquiv
  apply exists_forall_modelLattice_eq_of_eventually_eq L (free X J) g hX
  filter_upwards [hb, (free X J).eventually_modelLattice_eq_span g hX b] with x hx he
  exact hx.trans he.symm

end FiniteLocallyFreeSheaf

end

end TauCeti.AlgebraicGeometry
