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
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Gluing local lattices inside a fixed generic vector space

Let `X` be an integral scheme with Noetherian underlying space of dimension at most one
and principal local rings. Prescribe full lattices in a fixed generic vector space,
standard in a rational basis away from finitely many points.

* `exists_bundle_of_local_lattices` constructs a bundle with a generic identification
  carrying the image of every stalk onto the prescribed lattice.
* `exists_bundle_of_finite_lattice_modifications` allows a given reference bundle.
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

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X] (V : Type u) [AddCommGroup V] [Module X.functionField V]

/-- The sheaf of rational vectors. -/
abbrev ambient : X.Modules :=
  @TauCeti.SheafOfModules.skyscraper _ X.sheaf (genericPoint X) V _
    (inferInstanceAs (Module X.functionField V))

variable {V} (L : ∀ x : X, Submodule (X.stalkSubring x) V)

/-- Rational sections satisfying the lattice condition at every point. -/
def latticeSections (U : X.Opens) : Submodule Γ(X, U) Γ(ambient (X := X) V, U) where
  carrier := {s | ∀ x ∈ U, ∀ p : PLift (genericPoint X ∈ U), s p ∈ L x}
  zero_mem' := fun x _ _ ↦ (L x).zero_mem
  add_mem' ha hb x hx p := (L x).add_mem (ha x hx p) (hb x hx p)
  smul_mem' r s h x hx p := by
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    exact (L x).smul_mem ⟨_, X.germToFunctionField_mem_stalkSubring hx r⟩ (h x hx p)

/-- The subsheaf cut out by the lattice conditions. -/
def latticeSubmodule : (ambient (X := X) V).Submodule where
  obj U := latticeSections L U.unop
  map i := fun {_} hs x hx p ↦ hs x (i.unop.le hx) ⟨i.unop.le p.down⟩
  isSheaf {U} s hs := by
    intro x hx p
    obtain ⟨W, i, hi, hxW⟩ := hs x hx
    have : Nonempty W := ⟨⟨x, hxW⟩⟩
    exact hi x hxW ⟨Scheme.genericPoint_mem W⟩

variable (E : FiniteLocallyFreeSheaf X)
  (e : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] V)

/-- The local lattice of a model in the chosen rational coordinates. -/
def modelLattice (x : X) : Submodule (X.stalkSubring x) V :=
  (E.localLattice x).map (e.restrictScalars (X.stalkSubring x)).toLinearMap

/-- Membership in transported coordinates can be checked in the source lattice. -/
theorem mem_modelLattice_iff (x : X) (v : V) :
    v ∈ modelLattice E e x ↔ e.symm v ∈ E.localLattice x := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (show e.symm (e y) ∈ E.localLattice x by rw [e.symm_apply_apply]; exact hy)
  · exact fun h ↦ ⟨_, h, e.apply_symm_apply v⟩

/-- Embed a model in the sheaf of rational vectors by its generic identification. -/
def modelHom : E.obj ⟶ ambient (X := X) V where
  val :=
    { app := fun U ↦ ModuleCat.ofHom (Y := (ambient (X := X) V).val.obj U)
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

/-- The sections of the model fill precisely the prescribed subsheaf. -/
theorem mem_modelSubmodule_iff (U : X.Opens) (s : Γ(ambient (X := X) V, U)) :
    s ∈ latticeSections (modelLattice E e) U ↔ ∃ t, (modelHom E e).app U t = s := by
  constructor
  · intro hs
    by_cases h : Nonempty U
    · let p : PLift (genericPoint X ∈ U) := ⟨Scheme.genericPoint_mem U⟩
      obtain ⟨t, ht⟩ := (E.mem_range_sectionsToGenericFiber_iff U (e.symm (s p))).mpr
        fun x hx ↦ (mem_modelLattice_iff E e x _).mp (hs x hx p)
      refine ⟨t, ?_⟩
      funext q
      exact (congrArg e ht).trans (e.apply_symm_apply _)
    · exact ⟨0, funext fun p ↦ (h ⟨⟨_, p.down⟩⟩).elim⟩
  · rintro ⟨t, rfl⟩ x hx p
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    exact ⟨_, E.sectionsToGenericFiber_mem_localLattice hx t, rfl⟩

/-- Recover any given bundle from the lattice conditions on its generic vectors. -/
def modelIso : E.obj ≅ (latticeSubmodule (modelLattice E e)).toSheafOfModules := by
  let N := latticeSubmodule (modelLattice E e)
  have h (U : (Opens X)ᵒᵖ) (s : E.obj.val.obj U) :
      (modelHom E e).val.app U s ∈ N.obj U :=
    (mem_modelSubmodule_iff E e U.unop _).mpr ⟨s, rfl⟩
  have hi : IsIso (N.lift (modelHom E e) h) := by
    refine N.isIso_lift _ _ ?_ fun U s hs ↦ (mem_modelSubmodule_iff E e U.unop s).mp hs
    intro U s t he
    by_cases hu : Nonempty U.unop
    · exact E.sectionsToGenericFiber_injective U.unop (e.injective
        (congrFun he ⟨Scheme.genericPoint_mem U.unop⟩))
    · exact TopCat.Presheaf.section_ext ⟨E.obj.presheaf, E.obj.isSheaf⟩ U.unop _ _
        fun x hx ↦ (hu ⟨⟨x, hx⟩⟩).elim
  exact @asIso _ _ _ _ (N.lift (modelHom E e) h) hi

/-- Equal lattice conditions on an open give the same sheaf there. -/
def latticeRestrictIso (L' : ∀ x : X, Submodule (X.stalkSubring x) V) (U : X.Opens)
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

/-- At the generic point the lattice imposes no condition. -/
theorem modelLattice_genericPoint : modelLattice E e (genericPoint X) = ⊤ := by
  refine top_unique fun v _ ↦ (mem_modelLattice_iff E e _ _).mpr ?_
  rw [E.localLattice_eq_top_of_coheight_eq_zero (Order.coheight_eq_zero.mpr
    Scheme.isMax_genericPoint)]
  trivial

variable [NoetherianSpace X]

/-- Every rational vector is regular away from finitely many points on a curve. -/
private theorem eventually_mem_modelLattice (hX : topologicalKrullDim X ≤ 1) (v : V) :
    ∀ᶠ x in cofinite, v ∈ modelLattice E e x := by
  have hm : e.symm v ∈ E.localLattice (genericPoint X) :=
    (mem_modelLattice_iff E e _ v).mp (by rw [modelLattice_genericPoint]; trivial)
  obtain ⟨m, hm⟩ := (E.mem_localLattice_iff _ _).mp hm
  obtain ⟨U, hx, s, rfl⟩ := E.obj.presheaf.exists_germ_eq m
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  rw [stalkToGenericFiber_germ] at hm
  have hu : ∀ᶠ x in cofinite, x ∈ U :=
    Scheme.finite_of_isClosed_of_genericPoint_notMem hX U.isOpen.isClosed_compl
      (not_not.mpr hx)
  filter_upwards [hu] with x h
  exact (mem_modelLattice_iff E e x v).mpr (hm ▸ E.sectionsToGenericFiber_mem_localLattice h s)

/-- Every vector in the generic span is locally in the same span almost everywhere. -/
private theorem eventually_mem_span (hX : topologicalKrullDim X ≤ 1) {s : Set V} {v : V}
    (hv : v ∈ Submodule.span X.functionField s) :
    ∀ᶠ x in cofinite, v ∈ Submodule.span (X.stalkSubring x) s := by
  induction hv using Submodule.span_induction with
  | mem _ h => exact Eventually.of_forall fun _ ↦ Submodule.subset_span h
  | zero => exact Eventually.of_forall fun _ ↦ Submodule.zero_mem _
  | add _ _ _ _ ha hb =>
    filter_upwards [ha, hb] with x hx hy using Submodule.add_mem _ hx hy
  | smul a v _ hv =>
    obtain ⟨U, hx, r, rfl⟩ := X.presheaf.exists_germ_eq (x := genericPoint X) a
    have : Nonempty U := ⟨⟨_, hx⟩⟩
    have hu : ∀ᶠ x in cofinite, x ∈ U :=
      Scheme.finite_of_isClosed_of_genericPoint_notMem hX U.isOpen.isClosed_compl
        (not_not.mpr hx)
    filter_upwards [hu, hv] with x h h'
    exact Submodule.smul_mem _ (⟨_, X.germToFunctionField_mem_stalkSubring h r⟩ :
      X.stalkSubring x) h'

/-- Rational coordinates on a bundle yield the standard lattice for any fixed
rational basis, outside a finite set. -/
theorem eventually_modelLattice_eq_span (hX : topologicalKrullDim X ≤ 1)
    {I : Type*} [Finite I] (b : Module.Basis I X.functionField V) :
    ∀ᶠ x in cofinite, modelLattice E e x = Submodule.span (X.stalkSubring x) (Set.range b) := by
  obtain ⟨U, hU, hx, -, ⟨s⟩⟩ := E.exists_isAffineOpen_basis_sections
    (x := genericPoint X) (W := ⊤) trivial
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  have hu : ∀ᶠ x in cofinite, x ∈ U :=
    Scheme.finite_of_isClosed_of_genericPoint_notMem hX U.isOpen.isClosed_compl
      (not_not.mpr hx)
  have he : ∀ᶠ x in cofinite, ∀ i, e (E.sectionsToGenericFiber U (s i)) ∈
      Submodule.span (X.stalkSubring x) (Set.range b) :=
    eventually_all.mpr fun i ↦ eventually_mem_span hX (by rw [b.span_eq]; trivial)
  have hb : ∀ᶠ x in cofinite, ∀ i, b i ∈ modelLattice E e x :=
    eventually_all.mpr fun i ↦ E.eventually_mem_modelLattice e hX _
  filter_upwards [hu, he, hb] with x hx' he' hb'
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.range_subset_iff.mpr hb'))
  unfold modelLattice
  rw [E.localLattice_eq_span_of_span_eq_top hU hx' s s.span_eq, Submodule.map_span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact he' i

omit [NoetherianSpace X] in
include e in
/-- Change rational coordinates so that a prescribed full lattice is realized
at a given point with principal local ring. -/
theorem exists_modelLattice_eq (x : X) [IsPrincipalIdealRing (X.stalkSubring x)]
    (M : Submodule (X.stalkSubring x) V) [M.IsFullLattice X.functionField] :
    ∃ f : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] V, modelLattice E f x = M := by
  have := Submodule.IsLattice.free X.functionField (modelLattice E e x)
  have := Submodule.IsLattice.free X.functionField M
  obtain ⟨g⟩ := Submodule.nonempty_linearEquiv_of_isFullLattice X.functionField
    (modelLattice E e x) M
  refine ⟨e.trans (g.extendOfIsFullLattice (K := X.functionField)), ?_⟩
  have h := g.extendOfIsFullLattice_map (K := X.functionField)
  unfold modelLattice at h
  rw [← Submodule.map_comp] at h
  exact h

/-- After a finite change of full lattices, every point has a neighborhood
on which one rational identification realizes all the new lattices. -/
theorem exists_neighborhood_modelLattice (hX : topologicalKrullDim X ≤ 1)
    [∀ x : X, IsPrincipalIdealRing (X.stalkSubring x)]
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
    obtain ⟨g, hg⟩ := exists_modelLattice_eq E e (genericPoint X) (L (genericPoint X))
    exact hy (hg.symm.trans ((E.modelLattice_genericPoint g).trans
      (E.modelLattice_genericPoint f).symm))
  exact ⟨⟨Sᶜ, hc.isOpen_compl⟩, fun h ↦ h hf.symm, f, fun _ h ↦ not_not.mp h⟩

/-- The bundle obtained by gluing a finite modification of a rational model. -/
def ofLocalLattices (hX : topologicalKrullDim X ≤ 1)
    [∀ x : X, IsPrincipalIdealRing (X.stalkSubring x)]
    [∀ x, (L x).IsFullLattice X.functionField]
    (hfin : ∀ᶠ x in cofinite, L x = modelLattice E e x) : FiniteLocallyFreeSheaf X :=
  ⟨(latticeSubmodule L).toSheafOfModules, isFiniteLocallyFree_latticeSubmodule L fun x ↦ by
    obtain ⟨U, hx, f, hf⟩ := exists_neighborhood_modelLattice L E e hX hfin x
    exact ⟨U, hx, E, f, hf⟩⟩

section Recovery

omit [NoetherianSpace X]

/-- At the generic point the stalk map gives a linear equivalence over the function field. -/
def genericStalkEquiv :
    letI : Module X.functionField (E.obj.presheaf.stalk (genericPoint X)) :=
      inferInstanceAs (Module (X.presheaf.stalk (genericPoint X))
        (E.obj.presheaf.stalk (genericPoint X)))
    E.obj.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] ((genericFiber X).obj E).obj := by
  letI : Module X.functionField (E.obj.presheaf.stalk (genericPoint X)) :=
    inferInstanceAs (Module (X.presheaf.stalk (genericPoint X))
      (E.obj.presheaf.stalk (genericPoint X)))
  refine LinearEquiv.ofBijective
    { toFun := E.stalkToGenericFiber (genericPoint X)
      map_add' := map_add _
      map_smul' := ?_ } ⟨E.stalkToGenericFiber_injective _, ?_⟩
  · intro r m
    obtain ⟨U, hx, s, rfl⟩ := X.presheaf.exists_germ_eq (x := genericPoint X) r
    have : Nonempty U := ⟨⟨_, hx⟩⟩
    refine ((E.stalkToGenericFiber (genericPoint X)).map_smulₛₗ _ m).trans ?_
    exact congrArg (· • E.stalkToGenericFiber (genericPoint X) m)
      (X.coe_stalkSubringEquiv_germ hx s)
  · intro v
    exact (E.mem_localLattice_iff (genericPoint X) v).mp
      (by rw [E.localLattice_eq_top_of_coheight_eq_zero
        (Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint)]; trivial)

variable (φ : E.obj ⟶ ambient (X := X) V)

/-- Read the generic vector assigned to a section by a morphism to the rational sheaf. -/
def rationalMap : ((genericFiber X).obj E).obj →ₗ[X.functionField] V :=
  letI : Module X.functionField (E.obj.presheaf.stalk (genericPoint X)) :=
    inferInstanceAs (Module (X.presheaf.stalk (genericPoint X))
      (E.obj.presheaf.stalk (genericPoint X)))
  letI : Module (TopCat.Presheaf.stalk (C := CommRingCat) X.sheaf.obj (genericPoint X)) V :=
    inferInstanceAs (Module X.functionField V)
  (TauCeti.SheafOfModules.skyscraperHomEquiv (R := X.sheaf) (genericPoint X) V E.obj).symm φ
    |>.comp E.genericStalkEquiv.symm.toLinearMap

/-- On regular sections the rational map is given by evaluation at the generic point. -/
theorem rationalMap_sectionsToGenericFiber (U : X.Opens) [Nonempty U] (s : Γ(E.obj, U)) :
    E.rationalMap φ (E.sectionsToGenericFiber U s) = φ.app U s ⟨Scheme.genericPoint_mem U⟩ := by
  let : Module X.functionField (E.obj.presheaf.stalk (genericPoint X)) :=
    inferInstanceAs (Module (X.presheaf.stalk (genericPoint X))
      (E.obj.presheaf.stalk (genericPoint X)))
  let : Module (TopCat.Presheaf.stalk (C := CommRingCat) X.sheaf.obj (genericPoint X)) V :=
    inferInstanceAs (Module X.functionField V)
  rw [← E.stalkToGenericFiber_germ (genericPoint X) U (Scheme.genericPoint_mem U)]
  change E.rationalMap φ (E.genericStalkEquiv _) = _
  change (TauCeti.SheafOfModules.skyscraperHomEquiv (R := X.sheaf) (genericPoint X) V E.obj).symm φ
    (E.genericStalkEquiv.symm (E.genericStalkEquiv _)) = _
  rw [LinearEquiv.symm_apply_apply]
  exact TauCeti.SheafOfModules.skyscraperHomEquiv_symm_apply_germ
    (R := X.sheaf) _ V E.obj φ U (Scheme.genericPoint_mem U) s

/-- The image of each stalk under a rational map consists of values represented
by sections on some neighborhood of the point. -/
theorem mem_image_localLattice_iff (x : X) (v : V) :
    v ∈ E.rationalMap φ '' (E.localLattice x : Set _) ↔
      ∃ (U : X.Opens) (_ : x ∈ U) (s : Γ(E.obj, U)) (p : PLift (genericPoint X ∈ U)),
        φ.app U s p = v := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨m, rfl⟩ := (E.mem_localLattice_iff _ _).mp hw
    obtain ⟨U, hx, s, rfl⟩ := E.obj.presheaf.exists_germ_eq m
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    exact ⟨U, hx, s, ⟨Scheme.genericPoint_mem U⟩, by
      rw [stalkToGenericFiber_germ, rationalMap_sectionsToGenericFiber]⟩
  · rintro ⟨U, hx, s, p, rfl⟩
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    exact ⟨_, E.sectionsToGenericFiber_mem_localLattice hx s,
      E.rationalMap_sectionsToGenericFiber φ U s⟩

/-- An embedding into the rational sheaf is injective on the generic fiber. -/
theorem rationalMap_injective (h : ∀ U : X.Opens, Function.Injective (φ.app U)) :
    Function.Injective (E.rationalMap φ) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨m, rfl⟩ := (E.mem_localLattice_iff (genericPoint X) v).mp
    (by rw [E.localLattice_eq_top_of_coheight_eq_zero
      (Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint)]; trivial)
  obtain ⟨U, hx, s, rfl⟩ := E.obj.presheaf.exists_germ_eq m
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  rw [stalkToGenericFiber_germ, rationalMap_sectionsToGenericFiber] at hv
  have hs : s = 0 := h U (by rw [map_zero]; exact funext fun _ ↦ hv)
  rw [stalkToGenericFiber_germ, hs, map_zero]

end Recovery

variable (hX : topologicalKrullDim X ≤ 1)
    [∀ x : X, IsPrincipalIdealRing (X.stalkSubring x)]
    [∀ x, (L x).IsFullLattice X.functionField]
    (hfin : ∀ᶠ x in cofinite, L x = modelLattice E e x)

include hX hfin

/-- Every lattice vector extends to a rational vector satisfying all lattice
conditions throughout some neighborhood of the given point. -/
theorem exists_open_forall_mem_of_mem_localLattices (x : X) (v : V) (hv : v ∈ L x) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ y ∈ U, v ∈ L y := by
  obtain ⟨U, hx, f, hf⟩ := exists_neighborhood_modelLattice L E e hX hfin x
  rw [hf x hx, mem_modelLattice_iff, mem_localLattice_iff] at hv
  obtain ⟨m, hm⟩ := hv
  obtain ⟨W, hxW, s, rfl⟩ := E.obj.presheaf.exists_germ_eq m
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  rw [stalkToGenericFiber_germ] at hm
  refine ⟨U ⊓ W, ⟨hx, hxW⟩, fun y hy ↦ ?_⟩
  rw [hf y hy.1, mem_modelLattice_iff, ← hm]
  exact E.sectionsToGenericFiber_mem_localLattice hy.2 s

/-- Reconstruct a bundle in the original generic vector space. The rational
identification carries each stalk onto exactly the prescribed lattice. -/
theorem exists_bundle_of_finite_lattice_modifications :
    ∃ (F : FiniteLocallyFreeSheaf X)
      (f : ((genericFiber X).obj F).obj ≃ₗ[X.functionField] V), ∀ x, modelLattice F f x = L x := by
  let F := ofLocalLattices L E e hX hfin
  let φ : F.obj ⟶ ambient (X := X) V := (latticeSubmodule L).ι
  have hi := F.rationalMap_injective φ (fun _ _ _ h ↦ Subtype.ext h)
  have he (x : X) : F.rationalMap φ '' (F.localLattice x : Set _) = L x := by
    ext v
    rw [F.mem_image_localLattice_iff φ]
    constructor
    · rintro ⟨U, hx, s, p, rfl⟩
      exact s.property x hx p
    · intro hv
      obtain ⟨U, hx, hU⟩ := exists_open_forall_mem_of_mem_localLattices L E e hX hfin x v hv
      have : Nonempty U := ⟨⟨x, hx⟩⟩
      exact ⟨U, hx, ⟨fun _ ↦ v, fun y hy _ ↦ hU y hy⟩, ⟨Scheme.genericPoint_mem U⟩, rfl⟩
  have hs : Function.Surjective (F.rationalMap φ) := by
    obtain ⟨f, hf⟩ := exists_modelLattice_eq E e (genericPoint X) (L (genericPoint X))
    have ht := he (genericPoint X)
    rw [← hf, modelLattice_genericPoint] at ht
    intro v
    obtain ⟨w, _, hw⟩ := (show v ∈ F.rationalMap φ '' (F.localLattice (genericPoint X) : Set _)
      by rw [ht]; trivial)
    exact ⟨w, hw⟩
  exact ⟨F, LinearEquiv.ofBijective _ ⟨hi, hs⟩, fun x ↦ SetLike.coe_injective (he x)⟩

omit hfin in
/-- Full local lattices standard in a single rational basis away from finitely
many points are realized by a vector bundle with the given generic fiber. -/
theorem exists_bundle_of_local_lattices {I : Type u} [Finite I]
    (b : Module.Basis I X.functionField V)
    (hb : ∀ᶠ x in cofinite, L x = Submodule.span (X.stalkSubring x) (Set.range b)) :
    ∃ (F : FiniteLocallyFreeSheaf X)
      (f : ((genericFiber X).obj F).obj ≃ₗ[X.functionField] V), ∀ x, modelLattice F f x = L x := by
  let g :=
    (genericFiberFreeIsoOfBasis (X := X) (M := ModuleCat.of X.functionField V) b).toLinearEquiv
  apply exists_bundle_of_finite_lattice_modifications L (free X I) g hX
  filter_upwards [hb, (free X I).eventually_modelLattice_eq_span g hX b] with x hx he
  exact hx.trans he.symm

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
