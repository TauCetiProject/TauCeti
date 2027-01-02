/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.FormalCompletion
public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Congr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

/-!
# Coherent formal modules on adic thickening systems

A *coherent formal module* on an adic thickening system `𝔛 = (X n, ι n)` is an inverse system of
modules: a finitely presented `𝒪_{X n}`-module `F n` on every level, together with isomorphisms
`ι n ^* F (n + 1) ≅ F n` identifying each level with the reduction of the next one. Morphisms are
families of linear maps `F n ⟶ G n` compatible with these isomorphisms. For the formal completion
`X/V(I)` of a scheme `X` along `V(I)`, these are the systems `(F n)` with `F n` a finitely
presented module on `V(I ^ (n + 1))` and `F (n + 1) / I ^ (n + 1) F (n + 1) ≅ F n`. When `X` is
locally Noetherian, finitely presented and coherent modules agree, and this recovers the category
`Coh(X, I)` of coherent modules on `X/V(I)` used in the theorem on formal functions and in
Grothendieck's existence theorem (Stacks, Section 30.23); for general `X` the definition packages
finitely presented systems.

The category `CoherentFormalModule 𝔛` is preadditive, with sums and differences of morphisms
computed levelwise. It has cokernels, also computed levelwise: the cokernel of a morphism of
finitely presented modules is finitely presented, and pullback along the transition maps preserves
cokernels, being a left adjoint. Consequently a morphism is an epimorphism if and only if it is one
at every level. Kernels are not computed levelwise, since pullback is only right exact; for the
formal completion of a Noetherian scheme the category is nevertheless abelian
(Stacks, Lemma 30.23.2). The *completion functor*
`Scheme.formalCompletion.completionFunctor X I`, from finitely presented `𝒪_X`-modules to
coherent formal modules on `X.formalCompletion I`, sends `M` to the system of its restrictions
`M / I ^ (n + 1) M` to the infinitesimal neighbourhoods `V(I ^ (n + 1))`, i.e. to the pullbacks of
`M` along the closed immersions `V(I ^ (n + 1)) ⟶ X`; it is additive, and restricts to finite
locally free sheaves as `Scheme.formalCompletion.finiteLocallyFreeCompletionFunctor X I`. Finite
presentation is the condition preserved by pullback along arbitrary morphisms of schemes, which is
why the levels are required to be finitely presented rather than merely coherent. Completion
commutes with base change: for `f : X ⟶ Y` mapping `V(I)` into `V(J)`, pulling back the completion
of `M` along `X/V(I) ⟶ Y/V(J)` gives the completion of `f^* M`.

Coherent formal modules pull back along morphisms `g : 𝔛 ⟶ 𝔜` of adic thickening systems, level by
level, compatibly with composition of morphisms; along an isomorphism `g` this is an equivalence of
categories, so isomorphic adic thickening systems carry equivalent categories of coherent formal
modules. Pulling back along the morphism of
formal completions induced by the inclusion of an open subscheme `U ⊆ X` restricts a coherent
formal module on `X/V(I)` to `U/V(I|_U)`, and being an isomorphism is a local property: a morphism
of coherent formal modules on `X/V(I)` is an isomorphism as soon as its restrictions to the
members of an open cover of `X` are. This is how statements about the category of coherent formal
modules on the formal completion of a Noetherian scheme reduce to affine opens, where it is
described by finite modules over the completed ring (Stacks, Lemmas 30.23.1 and 30.23.2).

## Main definitions

* `TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule`: inverse systems of
  finitely presented modules on the levels of an adic thickening system.
* `TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.Hom`: compatible families of
  linear maps, making `CoherentFormalModule 𝔛` a preadditive category.
* `TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.isoMk`: an isomorphism of
  coherent formal modules from compatible levelwise isomorphisms; a morphism is an isomorphism iff
  it is one at every level (`CoherentFormalModule.isIso_iff_forall_isIso_app`).
* `TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.cokernelCocone`: the
  levelwise cokernel of a morphism, a cokernel by
  `CoherentFormalModule.cokernelIsColimit`; a morphism is an epimorphism if and only if it is one at
  every level (`CoherentFormalModule.epi_iff_forall_epi_app`).
* `TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.pullback`: the pullback of
  coherent formal modules along a morphism of adic thickening systems, an additive functor
  preserving epimorphisms, and an equivalence along an isomorphism
  (`CoherentFormalModule.isEquivalence_pullback`).
* `TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.pullbackComp`: pulling back
  along `h` and then along `g` is pulling back along `g ≫ h`.
* `TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.pullbackId`: pulling back
  along the identity is the identity.
* `TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.pullbackCompOfEq`: pulling
  back along `f` and then along `g` is pulling back along any morphism equal to `g ≫ f`.
* `AlgebraicGeometry.Scheme.formalCompletion.completionFunctor`: the completion functor from
  finitely presented `𝒪_X`-modules to coherent formal modules on the formal completion.
* `AlgebraicGeometry.Scheme.formalCompletion.finiteLocallyFreeCompletionFunctor`: its restriction
  to `FiniteLocallyFreeSheaf X`.
* `AlgebraicGeometry.Scheme.formalCompletion.completionFunctorCompPullbackIso`: completion commutes
  with base change along a morphism `f : X ⟶ Y` mapping `V(I)` into `V(J)`.

## Main results

* `CoherentFormalModule.isIso_iff_of_isOpenCover_opensRange`: a morphism of coherent formal
  modules is an isomorphism if and only if its pullbacks along a family of morphisms of adic
  thickening systems that are levelwise open covers are.
* `CoherentFormalModule.jointlyFaithful_pullback_of_isOpenCover_opensRange`: pullbacks along such a
  family are jointly faithful, so they also jointly reflect monomorphisms.
* `AlgebraicGeometry.Scheme.formalCompletion.hom_ext_of_isFiniteLocallyFree`: under faithfulness of
  `finiteLocallyFreeCompletionFunctor X I`, morphisms of finite locally free `𝒪_X`-modules are
  determined by their pullbacks to all levels of `X.formalCompletion I`.
* `AlgebraicGeometry.Scheme.formalCompletion.isIso_iff_of_isOpenCover`: a morphism of coherent
  formal modules on `X/V(I)` is an isomorphism if and only if its restrictions to the formal
  completions of the members of an open cover of `X` are.
* `AlgebraicGeometry.Scheme.formalCompletion.jointlyFaithful_pullback_map_of_isOpenCover`: two
  morphisms of coherent formal modules on `X/V(I)` agree if their restrictions to the formal
  completions of the members of an open cover of `X` agree.

## References

* [Stacks Project, Section 30.23](https://stacks.math.columbia.edu/tag/087W).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AdicThickeningSystem

/-- A *coherent formal module* on an adic thickening system `𝔛`: a finitely presented
`𝒪_{X n}`-module `obj n` on each level, with isomorphisms `ι n ^* obj (n + 1) ≅ obj n` identifying
each level with the reduction of the next. -/
structure CoherentFormalModule (𝔛 : AdicThickeningSystem.{u}) where
  /-- The module on the `n`-th level `X n` of the system. -/
  obj : ∀ n, (𝔛.X n).Modules
  /-- Every level is a finitely presented module. -/
  isFinitePresentation : ∀ n, (obj n).IsFinitePresentation
  /-- The reduction of the module at level `n + 1` to level `n` is the module at level `n`. -/
  transitionIso : ∀ n, (Scheme.Modules.pullback (𝔛.ι n)).obj (obj (n + 1)) ≅ obj n

attribute [instance] CoherentFormalModule.isFinitePresentation

namespace CoherentFormalModule

variable {𝔛 : AdicThickeningSystem.{u}}

/-- A morphism of coherent formal modules is a family of linear maps `app n : M.obj n ⟶ N.obj n`
compatible with the reduction isomorphisms. -/
@[ext]
structure Hom (M N : CoherentFormalModule 𝔛) where
  /-- The component at level `n`. -/
  app : ∀ n, M.obj n ⟶ N.obj n
  /-- The reduction of the component at level `n + 1` is the component at level `n`. -/
  naturality : ∀ n, (Scheme.Modules.pullback (𝔛.ι n)).map (app (n + 1)) ≫
    (N.transitionIso n).hom = (M.transitionIso n).hom ≫ app n := by cat_disch

attribute [reassoc (attr := simp)] Hom.naturality

instance : Category (CoherentFormalModule 𝔛) where
  Hom := Hom
  id M := { app n := 𝟙 (M.obj n) }
  comp f g :=
    { app n := f.app n ≫ g.app n
      naturality n := by simp }

@[ext]
theorem hom_ext {M N : CoherentFormalModule 𝔛} {f g : M ⟶ N} (h : ∀ n, f.app n = g.app n) :
    f = g :=
  Hom.ext (funext h)

@[simp]
theorem id_app (M : CoherentFormalModule 𝔛) (n : ℕ) : (𝟙 M : M ⟶ M).app n = 𝟙 (M.obj n) :=
  (rfl)

@[reassoc, simp]
theorem comp_app {M N P : CoherentFormalModule 𝔛} (f : M ⟶ N) (g : N ⟶ P) (n : ℕ) :
    (f ≫ g).app n = f.app n ≫ g.app n :=
  (rfl)

/-- The components of an `eqToHom` between coherent formal modules are `eqToHom`s. -/
@[simp]
theorem eqToHom_app {M N : CoherentFormalModule 𝔛} (e : M = N) (n : ℕ) :
    (eqToHom e).app n = eqToHom (by rw [e]) := by
  subst e
  rfl

/-- The inverse of a reduction isomorphism is compatible with the components of a morphism. -/
@[reassoc (attr := simp)]
theorem Hom.transitionIso_inv_naturality {M N : CoherentFormalModule 𝔛} (f : M ⟶ N) (n : ℕ) :
    (M.transitionIso n).inv ≫ (Scheme.Modules.pullback (𝔛.ι n)).map (f.app (n + 1)) =
      f.app n ≫ (N.transitionIso n).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← f.naturality, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Construct an isomorphism of coherent formal modules from levelwise isomorphisms compatible with
the reduction isomorphisms. -/
def isoMk {M N : CoherentFormalModule 𝔛} (e : ∀ n, M.obj n ≅ N.obj n)
    (h : ∀ n, (Scheme.Modules.pullback (𝔛.ι n)).map (e (n + 1)).hom ≫ (N.transitionIso n).hom =
      (M.transitionIso n).hom ≫ (e n).hom := by cat_disch) : M ≅ N where
  hom :=
    { app n := (e n).hom
      naturality := h }
  inv :=
    { app n := (e n).inv
      naturality n := by
        rw [Iso.eq_comp_inv, Category.assoc, ← h, ← Functor.map_comp_assoc, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp] }

@[simp]
theorem isoMk_hom_app {M N : CoherentFormalModule 𝔛} (e : ∀ n, M.obj n ≅ N.obj n)
    (h : ∀ n, (Scheme.Modules.pullback (𝔛.ι n)).map (e (n + 1)).hom ≫ (N.transitionIso n).hom =
      (M.transitionIso n).hom ≫ (e n).hom) (n : ℕ) :
    (isoMk e h).hom.app n = (e n).hom :=
  (rfl)

@[simp]
theorem isoMk_inv_app {M N : CoherentFormalModule 𝔛} (e : ∀ n, M.obj n ≅ N.obj n)
    (h : ∀ n, (Scheme.Modules.pullback (𝔛.ι n)).map (e (n + 1)).hom ≫ (N.transitionIso n).hom =
      (M.transitionIso n).hom ≫ (e n).hom) (n : ℕ) :
    (isoMk e h).inv.app n = (e n).inv :=
  (rfl)

/-- The component isomorphism at level `n` induced by an isomorphism of coherent formal modules. -/
def appIso {M N : CoherentFormalModule 𝔛} (e : M ≅ N) (n : ℕ) : M.obj n ≅ N.obj n where
  hom := e.hom.app n
  inv := e.inv.app n
  hom_inv_id := by rw [← comp_app, e.hom_inv_id, id_app]
  inv_hom_id := by rw [← comp_app, e.inv_hom_id, id_app]

@[simp]
theorem appIso_hom {M N : CoherentFormalModule 𝔛} (e : M ≅ N) (n : ℕ) :
    (appIso e n).hom = e.hom.app n :=
  (rfl)

@[simp]
theorem appIso_inv {M N : CoherentFormalModule 𝔛} (e : M ≅ N) (n : ℕ) :
    (appIso e n).inv = e.inv.app n :=
  (rfl)

instance isIso_app_of_isIso {M N : CoherentFormalModule 𝔛} (f : M ⟶ N) [IsIso f] (n : ℕ) :
    IsIso (f.app n) :=
  (appIso (asIso f) n).isIso_hom

/-- A morphism of coherent formal modules is an isomorphism if and only if each levelwise component
is an isomorphism of modules. -/
theorem isIso_iff_forall_isIso_app {M N : CoherentFormalModule 𝔛} (f : M ⟶ N) :
    IsIso f ↔ ∀ n, IsIso (f.app n) :=
  ⟨fun _ n ↦ inferInstance, fun h ↦
    ⟨(isoMk (fun n ↦ @asIso _ _ _ _ (f.app n) (h n)) f.naturality).inv, by ext; simp, by ext; simp⟩⟩

/-! ### The preadditive structure -/

section Preadditive

noncomputable section

variable {M N : CoherentFormalModule 𝔛}

instance : Zero (M ⟶ N) where
  zero := { app _ := 0 }

instance : Add (M ⟶ N) where
  add f g := { app n := f.app n + g.app n }

instance : Neg (M ⟶ N) where
  neg f := { app n := -f.app n }

instance : Sub (M ⟶ N) where
  sub f g := { app n := f.app n - g.app n }

instance : SMul ℕ (M ⟶ N) where
  smul k f := { app n := k • f.app n }

instance : SMul ℤ (M ⟶ N) where
  smul k f := { app n := k • f.app n }

@[simp]
theorem zero_app (n : ℕ) : (0 : M ⟶ N).app n = 0 :=
  (rfl)

@[simp]
theorem add_app (f g : M ⟶ N) (n : ℕ) : (f + g).app n = f.app n + g.app n :=
  (rfl)

@[simp]
theorem neg_app (f : M ⟶ N) (n : ℕ) : (-f).app n = -f.app n :=
  (rfl)

@[simp]
theorem sub_app (f g : M ⟶ N) (n : ℕ) : (f - g).app n = f.app n - g.app n :=
  (rfl)

@[simp]
theorem nsmul_app (k : ℕ) (f : M ⟶ N) (n : ℕ) : (k • f).app n = k • f.app n :=
  (rfl)

@[simp]
theorem zsmul_app (k : ℤ) (f : M ⟶ N) (n : ℕ) : (k • f).app n = k • f.app n :=
  (rfl)

instance : AddCommGroup (M ⟶ N) :=
  Function.Injective.addCommGroup (fun f : M ⟶ N ↦ f.app)
    (fun _ _ h ↦ hom_ext (congrFun h)) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Preadditive (CoherentFormalModule 𝔛) where
  add_comp _ _ _ _ _ _ := hom_ext fun _ ↦ Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := hom_ext fun _ ↦ Preadditive.comp_add _ _ _ _ _ _

/-- A coherent formal module is zero if and only if each of its levels is zero. -/
theorem isZero_iff_forall_isZero_obj (M : CoherentFormalModule 𝔛) :
    IsZero M ↔ ∀ n, IsZero (M.obj n) := by
  simp only [IsZero.iff_id_eq_zero]
  exact ⟨fun h n ↦ by rw [← id_app, h, zero_app], fun h ↦ hom_ext fun n ↦ by simp [h n]⟩

end

end Preadditive

/-! ### Cokernels -/

section Cokernels

noncomputable section

variable {M N : CoherentFormalModule 𝔛} (f : M ⟶ N)

/-- The reduction isomorphisms of the levelwise cokernel: pullback along `ι n` preserves the
cokernel of `f.app (n + 1)`, which the reduction isomorphisms of `M` and `N` then identify with the
cokernel of `f.app n`. -/
def cokernelTransitionIso (n : ℕ) :
    (Scheme.Modules.pullback (𝔛.ι n)).obj (cokernel (f.app (n + 1))) ≅ cokernel (f.app n) :=
  PreservesCokernel.iso _ _ ≪≫
    cokernel.mapIso _ _ (M.transitionIso n) (N.transitionIso n) (f.naturality n)

@[reassoc (attr := simp)]
theorem map_π_cokernelTransitionIso_hom (n : ℕ) :
    (Scheme.Modules.pullback (𝔛.ι n)).map (cokernel.π (f.app (n + 1))) ≫
        (cokernelTransitionIso f n).hom =
      (N.transitionIso n).hom ≫ cokernel.π (f.app n) := by
  simp [cokernelTransitionIso]

/-- The cokernel of a morphism `f : M ⟶ N` of coherent formal modules, computed levelwise: its
`n`-th level is the cokernel of `f.app n`, which is finitely presented, and its reduction
isomorphisms come from pullback along `ι n` preserving cokernels. -/
-- `@[expose]` is forced by dependent typing: without the levels of `(cokernelCocone f).pt`
-- reducing definitionally to `cokernel (f.app n)`, `cokernelCocone_pt_transitionIso` and
-- `cokernelCocone_π_app` do not typecheck.
@[expose]
def cokernelCocone : CokernelCofork f :=
  CokernelCofork.ofπ
    (Z := ⟨fun n ↦ cokernel (f.app n), fun n ↦
      have := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation (M.obj n)
      have := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation (M.obj n)
      inferInstance, cokernelTransitionIso f⟩)
    { app n := cokernel.π (f.app n) } (by ext n; simp)

@[simp]
theorem cokernelCocone_pt_obj (n : ℕ) : (cokernelCocone f).pt.obj n = cokernel (f.app n) :=
  (rfl)

@[simp]
theorem cokernelCocone_pt_transitionIso (n : ℕ) :
    (cokernelCocone f).pt.transitionIso n = cokernelTransitionIso f n :=
  (rfl)

@[simp]
theorem cokernelCocone_π_app (n : ℕ) :
    (Cofork.π (cokernelCocone f)).app n = cokernel.π (f.app n) :=
  (rfl)

private lemma π_app_comp_eq_zero (s : CokernelCofork f) (n : ℕ) :
    f.app n ≫ (Cofork.π s).app n = 0 := by
  rw [← comp_app, CokernelCofork.condition, zero_app]

/-- The levelwise descents through the cokernels of a cokernel cofork are compatible with the
reduction isomorphisms. -/
private lemma desc_naturality (s : CokernelCofork f) (n : ℕ) :
    (Scheme.Modules.pullback (𝔛.ι n)).map
        (cokernel.desc (f.app (n + 1)) ((Cofork.π s).app (n + 1)) (π_app_comp_eq_zero f s _)) ≫
        (s.pt.transitionIso n).hom =
      (cokernelTransitionIso f n).hom ≫
        cokernel.desc (f.app n) ((Cofork.π s).app n) (π_app_comp_eq_zero f s n) := by
  refine (cancel_epi ((Scheme.Modules.pullback (𝔛.ι n)).map (cokernel.π (f.app (n + 1))))).mp ?_
  rw [← Functor.map_comp_assoc, cokernel.π_desc, map_π_cokernelTransitionIso_hom_assoc,
    cokernel.π_desc, Hom.naturality]

/-- The levelwise cokernel is a cokernel in the category of coherent formal modules. -/
def cokernelIsColimit : IsColimit (cokernelCocone f) :=
  Cofork.IsColimit.mk _
    (fun s ↦
      { app n := cokernel.desc (f.app n) ((Cofork.π s).app n) (π_app_comp_eq_zero f s n)
        naturality := desc_naturality f s })
    (fun s ↦ hom_ext fun n ↦ cokernel.π_desc _ _ _)
    (fun s m hm ↦ hom_ext fun n ↦ (cancel_epi (cokernel.π (f.app n))).mp <| by
      rw [cokernel.π_desc]
      exact congrArg (·.app n) hm)

instance : HasCokernels (CoherentFormalModule 𝔛) where
  has_colimit f := ⟨⟨_, cokernelIsColimit f⟩⟩

/-- A morphism of coherent formal modules is an epimorphism if and only if it is one at every
level. -/
theorem epi_iff_forall_epi_app : Epi f ↔ ∀ n, Epi (f.app n) := by
  rw [Preadditive.epi_iff_isZero_cokernel' _ (cokernelIsColimit f), isZero_iff_forall_isZero_obj]
  exact forall_congr' fun n ↦ (Preadditive.epi_iff_isZero_cokernel (f.app n)).symm

end

end Cokernels

/-! ### Pullback along morphisms of adic thickening systems -/

section Pullback

noncomputable section

variable {𝔜 : AdicThickeningSystem.{u}}

/-- The pullback of a coherent formal module on `𝔜` along a morphism `g : 𝔛 ⟶ 𝔜` of adic
thickening systems: its `n`-th level is the pullback of the `n`-th level along `g.app n`, which is
finitely presented, and its reduction isomorphisms are those of the original module, transported
along the squares `𝔛.ι n ≫ g.app (n + 1) = g.app n ≫ 𝔜.ι n`. For the morphism of formal
completions induced by an open immersion, this is the restriction of a coherent formal module to an
open subscheme. -/
-- `@[expose]` is forced by dependent typing: without the levels of `(pullback g).obj M` reducing
-- definitionally to pullbacks of the levels of `M`, `pullback_obj_transitionIso_hom` and
-- `pullback_map_app` do not typecheck.
@[expose]
def pullback (g : 𝔛 ⟶ 𝔜) : CoherentFormalModule 𝔜 ⥤ CoherentFormalModule 𝔛 where
  obj M :=
    { obj n := (Scheme.Modules.pullback (g.app n)).obj (M.obj n)
      isFinitePresentation _ := inferInstance
      transitionIso n :=
        (Scheme.Modules.pullbackCompIsoOfCommSq ⟨g.naturality n⟩).app (M.obj (n + 1)) ≪≫
          (Scheme.Modules.pullback (g.app n)).mapIso (M.transitionIso n) }
  map {M N} φ :=
    { app n := (Scheme.Modules.pullback (g.app n)).map (φ.app n)
      naturality n := by
        simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
        rw [← Functor.comp_map, NatTrans.naturality_assoc, Functor.comp_map, ← Functor.map_comp,
          Hom.naturality, Functor.map_comp] }
  map_id M := hom_ext fun n ↦ (Scheme.Modules.pullback (g.app n)).map_id (M.obj n)
  map_comp φ ψ := hom_ext fun n ↦
    (Scheme.Modules.pullback (g.app n)).map_comp (φ.app n) (ψ.app n)

@[simp]
theorem pullback_obj_obj (g : 𝔛 ⟶ 𝔜) (M : CoherentFormalModule 𝔜) (n : ℕ) :
    ((pullback g).obj M).obj n = (Scheme.Modules.pullback (g.app n)).obj (M.obj n) :=
  (rfl)

@[simp, reassoc]
theorem pullback_obj_transitionIso_hom (g : 𝔛 ⟶ 𝔜) (M : CoherentFormalModule 𝔜) (n : ℕ) :
    (((pullback g).obj M).transitionIso n).hom =
      (Scheme.Modules.pullbackCompIsoOfCommSq ⟨g.naturality n⟩).hom.app (M.obj (n + 1)) ≫
        (Scheme.Modules.pullback (g.app n)).map (M.transitionIso n).hom :=
  (rfl)

@[simp]
theorem pullback_map_app (g : 𝔛 ⟶ 𝔜) {M N : CoherentFormalModule 𝔜} (φ : M ⟶ N) (n : ℕ) :
    ((pullback g).map φ).app n = (Scheme.Modules.pullback (g.app n)).map (φ.app n) :=
  (rfl)

/-- The reduction isomorphisms of the pullback of a coherent formal module along `g` carry the
pullback of a global section of the `(n + 1)`-st level to the pullback of its reduction. -/
theorem transitionIso_pullbackSections (g : 𝔛 ⟶ 𝔜) (M : CoherentFormalModule 𝔜) (n : ℕ)
    (x : Γ(M.obj (n + 1), ⊤)) :
    (((pullback g).obj M).transitionIso n).hom.app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction (𝔛.ι n)).unit.app
        (((pullback g).obj M).obj (n + 1))).app ⊤ ((g.app (n + 1)).pullbackSections _ ⊤ x)) =
      (g.app n).pullbackSections _ ⊤ ((M.transitionIso n).hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction (𝔜.ι n)).unit.app (M.obj (n + 1))).app ⊤
          x)) := by
  have h := (congrArg (((Scheme.Modules.pullback (g.app n)).map (M.transitionIso n).hom).app ⊤)
    (Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSections ⟨g.naturality n⟩
      (M.obj (n + 1)) x)).trans
    (Scheme.Hom.pullbackSections_naturality (g.app n) _ ⊤ (M.transitionIso n).hom _)
  -- The unit components are the section pullbacks along `𝔛.ι n` and `𝔜.ι n`, but their
  -- source modules are only definitionally the pullback levels, so these are matched with `erw`.
  erw [Scheme.Hom.pullbackSections_apply (𝔛.ι n), Scheme.Hom.pullbackSections_apply (𝔜.ι n)] at h
  exact h

/-- Pullback of coherent formal modules is additive, since pullback of modules is additive at
every level. -/
instance pullback_additive (g : 𝔛 ⟶ 𝔜) : (pullback g).Additive where
  map_add := hom_ext fun _ ↦ (Scheme.Modules.pullback _).map_add

/-- Pullback of coherent formal modules preserves epimorphisms, since these are the levelwise
epimorphisms and pullback of modules is a left adjoint. -/
instance pullback_preservesEpimorphisms (g : 𝔛 ⟶ 𝔜) : (pullback g).PreservesEpimorphisms where
  preserves φ _ := (epi_iff_forall_epi_app _).mpr fun n ↦ by
    have := (epi_iff_forall_epi_app φ).mp ‹_› n
    exact Functor.map_epi (Scheme.Modules.pullback (g.app n)) (φ.app n)

section Comp

variable {𝔚 : AdicThickeningSystem.{u}}

/-- The reduction isomorphisms of the iterated pullback along `h` and then `g`, and of the pullback
along `g ≫ h`, agree through the composition isomorphisms of pullback of modules. -/
private lemma pullbackComp_transition (g : 𝔛 ⟶ 𝔜) (h : 𝔜 ⟶ 𝔚) (n : ℕ)
    {M₁ : (𝔚.X (n + 1)).Modules} {M₀ : (𝔚.X n).Modules}
    (T : (Scheme.Modules.pullback (𝔚.ι n)).obj M₁ ⟶ M₀) :
    (Scheme.Modules.pullback (𝔛.ι n)).map
        ((Scheme.Modules.pullbackComp (g.app (n + 1)) (h.app (n + 1))).hom.app M₁) ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq
        (CommSq.vert_comp ⟨g.naturality n⟩ ⟨h.naturality n⟩)).hom.app M₁ ≫
        (Scheme.Modules.pullback (g.app n ≫ h.app n)).map T =
    ((Scheme.Modules.pullbackCompIsoOfCommSq ⟨g.naturality n⟩).hom.app
        ((Scheme.Modules.pullback (h.app (n + 1))).obj M₁) ≫
      (Scheme.Modules.pullback (g.app n)).map
        ((Scheme.Modules.pullbackCompIsoOfCommSq ⟨h.naturality n⟩).hom.app M₁ ≫
          (Scheme.Modules.pullback (h.app n)).map T)) ≫
      (Scheme.Modules.pullbackComp (g.app n) (h.app n)).hom.app M₀ := by
  rw [Scheme.Modules.pullbackCompIsoOfCommSq_vert_comp_hom_app_assoc, Functor.map_comp,
    Category.assoc, Category.assoc, ← Functor.comp_map, NatTrans.naturality]

/-- The component at level `n` of `pullbackComp g h`, typed by the levels of the two pullbacks. -/
private def pullbackCompApp (g : 𝔛 ⟶ 𝔜) (h : 𝔜 ⟶ 𝔚)
    (M : CoherentFormalModule 𝔚) (n : ℕ) :
    ((pullback h ⋙ pullback g).obj M).obj n ≅ ((pullback (g ≫ h)).obj M).obj n :=
  (Scheme.Modules.pullbackComp (g.app n) (h.app n)).app (M.obj n)

private lemma pullbackCompApp_naturality (g : 𝔛 ⟶ 𝔜) (h : 𝔜 ⟶ 𝔚) (M : CoherentFormalModule 𝔚)
    (n : ℕ) :
    (Scheme.Modules.pullback (𝔛.ι n)).map (pullbackCompApp g h M (n + 1)).hom ≫
        (((pullback (g ≫ h)).obj M).transitionIso n).hom =
      (((pullback h ⋙ pullback g).obj M).transitionIso n).hom ≫ (pullbackCompApp g h M n).hom :=
  pullbackComp_transition g h n (M.transitionIso n).hom

/-- Pulling back coherent formal modules along `h` and then along `g` is pulling back along
`g ≫ h`, levelwise through the composition isomorphisms `g.app n ^* h.app n ^* ≅ (g ≫ h).app n ^*`
of pullback of modules. -/
def pullbackComp (g : 𝔛 ⟶ 𝔜) (h : 𝔜 ⟶ 𝔚) :
    pullback h ⋙ pullback g ≅ pullback (g ≫ h) :=
  NatIso.ofComponents (fun M ↦ isoMk (pullbackCompApp g h M) (pullbackCompApp_naturality g h M))
    fun φ ↦ by
      refine hom_ext fun n ↦ ?_
      rw [comp_app, comp_app, isoMk_hom_app, isoMk_hom_app]
      exact (Scheme.Modules.pullbackComp (g.app n) (h.app n)).hom.naturality (φ.app n)

@[simp]
theorem pullbackComp_hom_app_app (g : 𝔛 ⟶ 𝔜) (h : 𝔜 ⟶ 𝔚) (M : CoherentFormalModule 𝔚) (n : ℕ) :
    ((pullbackComp g h).hom.app M).app n =
      (Scheme.Modules.pullbackComp (g.app n) (h.app n)).hom.app (M.obj n) := by
  simp only [pullbackComp, NatIso.ofComponents_hom_app, isoMk_hom_app, pullbackCompApp,
    Iso.app_hom]
  -- The two sides differ only in how the source and target modules are written: as levels of the
  -- pullbacks of `M`, or as pullbacks of the levels of `M`.
  rfl

@[simp]
theorem pullbackComp_inv_app_app (g : 𝔛 ⟶ 𝔜) (h : 𝔜 ⟶ 𝔚) (M : CoherentFormalModule 𝔚) (n : ℕ) :
    ((pullbackComp g h).inv.app M).app n =
      (Scheme.Modules.pullbackComp (g.app n) (h.app n)).inv.app (M.obj n) := by
  simp only [pullbackComp, NatIso.ofComponents_inv_app, isoMk_inv_app, pullbackCompApp,
    Iso.app_inv]
  -- The two sides differ only in how the source and target modules are written: as levels of the
  -- pullbacks of `M`, or as pullbacks of the levels of `M`.
  rfl

end Comp

section Id

/-- The identification `𝟙^* ≅ 𝟭` of pullback of modules commutes with reduction along `𝔛.ι n`,
through the comparison of composite pullbacks around the square `𝔛.ι n ≫ 𝟙 = 𝟙 ≫ 𝔛.ι n`. -/
private lemma pullbackId_transition (n : ℕ) (M : (𝔛.X (n + 1)).Modules) :
    (Scheme.Modules.pullback (𝔛.ι n)).map ((Scheme.Modules.pullbackId _).hom.app M) =
      (Scheme.Modules.pullbackCompIsoOfCommSq
          (⟨by simp⟩ : CommSq (𝔛.ι n) (𝟙 _) (𝟙 _) (𝔛.ι n))).hom.app M ≫
        (Scheme.Modules.pullbackId _).hom.app ((Scheme.Modules.pullback (𝔛.ι n)).obj M) := by
  rw [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Category.assoc, Category.assoc,
    Scheme.Modules.pseudofunctor_right_unitality_app, ← Scheme.Modules.pullbackComp_id_hom]
  simp [Scheme.Modules.pullbackCongr]

variable (𝔛) in
/-- Pulling back coherent formal modules along the identity of `𝔛` is the identity, levelwise
through the identifications `𝟙^* ≅ 𝟭` of pullback of modules. -/
def pullbackId : pullback (𝟙 𝔛) ≅ 𝟭 (CoherentFormalModule 𝔛) :=
  NatIso.ofComponents
    (fun M ↦ isoMk (fun n ↦ (Scheme.Modules.pullbackId (𝔛.X n)).app (M.obj n)) fun n ↦ by
      -- The levels of the pullback of `M` along `𝟙 𝔛` are only definitionally the pullbacks of
      -- the levels of `M` along the identities of the levels.
      change (Scheme.Modules.pullback (𝔛.ι n)).map
          ((Scheme.Modules.pullbackId _).hom.app (M.obj (n + 1))) ≫ (M.transitionIso n).hom =
        ((Scheme.Modules.pullbackCompIsoOfCommSq
            (⟨by simp⟩ : CommSq (𝔛.ι n) (𝟙 _) (𝟙 _) (𝔛.ι n))).hom.app (M.obj (n + 1)) ≫
          (Scheme.Modules.pullback (𝟙 _)).map (M.transitionIso n).hom) ≫
          (Scheme.Modules.pullbackId _).hom.app (M.obj n)
      rw [pullbackId_transition, Category.assoc, Category.assoc]
      exact congrArg _ ((Scheme.Modules.pullbackId _).hom.naturality _).symm)
    fun φ ↦ hom_ext fun n ↦ (Scheme.Modules.pullbackId (𝔛.X n)).hom.naturality (φ.app n)

@[simp]
theorem pullbackId_hom_app_app (M : CoherentFormalModule 𝔛) (n : ℕ) :
    ((pullbackId 𝔛).hom.app M).app n = (Scheme.Modules.pullbackId (𝔛.X n)).hom.app (M.obj n) :=
  (rfl)

@[simp]
theorem pullbackId_inv_app_app (M : CoherentFormalModule 𝔛) (n : ℕ) :
    ((pullbackId 𝔛).inv.app M).app n = (Scheme.Modules.pullbackId (𝔛.X n)).inv.app (M.obj n) :=
  (rfl)

/-- Pulling back along `f` and then along the identity is pulling back along `f`: the composition
isomorphism `pullbackComp (𝟙 𝔛) f` is `pullbackId`. -/
theorem pullbackComp_id_left_hom_app (f : 𝔛 ⟶ 𝔜) (M : CoherentFormalModule 𝔜) :
    (pullbackComp (𝟙 𝔛) f).hom.app M =
      (pullbackId 𝔛).hom.app ((pullback f).obj M) ≫ eqToHom (by simp) := by
  refine hom_ext fun n ↦ ?_
  simp only [comp_app, pullbackComp_hom_app_app, pullbackId_hom_app_app, eqToHom_app]
  -- The levels of the pullbacks of `M` are only definitionally the pullbacks of its levels.
  exact Scheme.Modules.pullbackComp_id_left_hom_app (f.app n) (M.obj n)

end Id

/-- The associativity of the composition isomorphisms of pullback: the two ways of identifying
`a^* b^* c^* M` with `(a ≫ b ≫ c)^* M` agree. -/
@[reassoc]
theorem pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app
    {𝔚 𝔙 : AdicThickeningSystem.{u}} (a : 𝔛 ⟶ 𝔜) (b : 𝔜 ⟶ 𝔚) (c : 𝔚 ⟶ 𝔙)
    (M : CoherentFormalModule 𝔙) :
    (pullback a).map ((pullbackComp b c).hom.app M) ≫ (pullbackComp a (b ≫ c)).hom.app M =
      (pullbackComp a b).hom.app ((pullback c).obj M) ≫ (pullbackComp (a ≫ b) c).hom.app M ≫
        eqToHom (by simp) := by
  refine hom_ext fun n ↦ ?_
  simp only [comp_app, pullback_map_app, pullbackComp_hom_app_app, eqToHom_app]
  -- The levels of the pullbacks of `M` are only definitionally the pullbacks of its levels.
  exact Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app
    (a.app n) (b.app n) (c.app n) (M.obj n)

/-! ### Pullback along a morphism equal to a composite -/

section CompOfEq

variable {𝔄 𝔅 ℭ 𝔇 : AdicThickeningSystem.{u}}

-- The proofs below substitute the equations between morphisms before they simplify. If two
-- compositions differ only in the proof inside an `eqToHom`, the kernel unfolds both of them,
-- which is very slow here (https://github.com/leanprover/lean4/issues/16613).

/-- Pulling back along `f` and then along `g` is pulling back along any morphism `f'` equal to
`g ≫ f`: the composition isomorphism `pullbackComp g f`, transported along `g ≫ f = f'`. -/
def pullbackCompOfEq {g : 𝔄 ⟶ 𝔅} {f : 𝔅 ⟶ ℭ} {f' : 𝔄 ⟶ ℭ} (w : g ≫ f = f') :
    pullback f ⋙ pullback g ≅ pullback f' :=
  pullbackComp g f ≪≫ eqToIso (by rw [w])

/-- The components of `pullbackCompOfEq` are those of `pullbackComp`, transported. -/
lemma pullbackCompOfEq_hom_app {g : 𝔄 ⟶ 𝔅} {f : 𝔅 ⟶ ℭ} {f' : 𝔄 ⟶ ℭ} (w : g ≫ f = f')
    (M : CoherentFormalModule ℭ) :
    (pullbackCompOfEq w).hom.app M =
      (pullbackComp g f).hom.app M ≫ eqToHom (by rw [w]) := by
  subst w
  simp [pullbackCompOfEq]

/-- The restriction isomorphisms only depend on the composite, up to transport along an
equality of the first morphisms. -/
lemma pullbackCompOfEq_hom_app_of_eq {g g' : 𝔄 ⟶ 𝔅} (hg : g = g') {f : 𝔅 ⟶ ℭ}
    {f' : 𝔄 ⟶ ℭ} (w : g ≫ f = f') (w' : g' ≫ f = f') (M : CoherentFormalModule ℭ) :
    (pullbackCompOfEq w).hom.app M =
      eqToHom (by subst hg; rfl) ≫ (pullbackCompOfEq w').hom.app M := by
  subst hg w
  simp [pullbackCompOfEq]

/-- Pullback along a morphism equal to the identity is the identity, through `pullbackId`. -/
lemma pullbackCompOfEq_hom_app_of_eq_id {g : 𝔄 ⟶ 𝔄} (hg : g = 𝟙 𝔄) {f f' : 𝔄 ⟶ ℭ}
    (w : g ≫ f = f') (M : CoherentFormalModule ℭ) :
    (pullbackCompOfEq w).hom.app M =
      eqToHom (by subst hg; rfl) ≫ (pullbackId 𝔄).hom.app ((pullback f).obj M) ≫
        eqToHom (by subst hg w; simp) := by
  -- `subst hg` would turn `hg` into `hg.symm.symm` inside the `eqToHom`s.
  obtain rfl := hg.symm
  subst w
  simp [pullbackCompOfEq_hom_app, pullbackComp_id_left_hom_app]

/-- The **associativity of the restriction isomorphisms**: restricting along `c`, then along `b`,
then along `a` is restricting along `a ≫ b ≫ c`, whichever two steps are composed first. -/
lemma pullbackCompOfEq_assoc {a : 𝔄 ⟶ 𝔅} {b : 𝔅 ⟶ ℭ} {c : ℭ ⟶ 𝔇} {bc : 𝔅 ⟶ 𝔇}
    {ab : 𝔄 ⟶ ℭ} {abc : 𝔄 ⟶ 𝔇} (w₁ : b ≫ c = bc) (w₂ : a ≫ bc = abc) (w₃ : a ≫ b = ab)
    (w₄ : ab ≫ c = abc) (M : CoherentFormalModule 𝔇) :
    (pullback a).map ((pullbackCompOfEq w₁).hom.app M) ≫ (pullbackCompOfEq w₂).hom.app M =
      (pullbackCompOfEq w₃).hom.app ((pullback c).obj M) ≫ (pullbackCompOfEq w₄).hom.app M := by
  subst w₁ w₂ w₃
  simp only [pullbackCompOfEq_hom_app, eqToHom_refl, Category.comp_id]
  rw [pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app]

/-- Pullback along equal morphisms of adic thickening systems, through the `eqToHom` between the
pulled back modules: `eqToHom_naturality` for the maps `(pullback g).map a`. -/
-- Stated once here because rewriting with `eqToHom_naturality` directly in the cocycle proof of
-- the kernel gluing (`CoherentFormalModule/Kernels.lean`) makes the kernel's check time out.
@[reassoc]
lemma pullback_map_comp_eqToHom {g g' : 𝔄 ⟶ 𝔅} (hg : g = g') {P Q : CoherentFormalModule 𝔅}
    (a : P ⟶ Q) :
    (pullback g).map a ≫ eqToHom (by rw [hg]) = eqToHom (by rw [hg]) ≫ (pullback g').map a := by
  subst hg
  simp

end CompOfEq

/-- **Isomorphisms of coherent formal modules are local.** Let `g i : 𝔘 i ⟶ 𝔛` be morphisms of
adic thickening systems such that at every level `n` the components `(g i).app n` are open
immersions whose images cover `𝔛.X n`. Then a morphism of coherent formal modules on `𝔛` is an
isomorphism if and only if its pullbacks along all `g i` are. -/
theorem isIso_iff_of_isOpenCover_opensRange {ι : Type*} {𝔘 : ι → AdicThickeningSystem.{u}}
    (g : ∀ i, 𝔘 i ⟶ 𝔛) [∀ i n, IsOpenImmersion ((g i).app n)]
    (hg : ∀ n, TopologicalSpace.IsOpenCover fun i ↦ ((g i).app n).opensRange)
    {M N : CoherentFormalModule 𝔛} (φ : M ⟶ N) :
    IsIso φ ↔ ∀ i, IsIso ((pullback (g i)).map φ) := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ (isIso_iff_forall_isIso_app φ).mpr fun n ↦ ?_⟩
  refine (Scheme.Modules.isIso_iff_of_isOpenCover_opensRange _ (hg n) _).mpr fun i ↦ ?_
  rw [← pullback_map_app]
  exact (isIso_iff_forall_isIso_app _).mp (h i) n

/-- **Pullbacks along a levelwise open cover are jointly faithful.** Let `g i : 𝔘 i ⟶ 𝔛` be
morphisms of adic thickening systems such that at every level `n` the components `(g i).app n` are
open immersions whose images cover `𝔛.X n`. Then two morphisms of coherent formal modules on `𝔛`
agree as soon as their pullbacks along all `g i` agree; in particular a morphism is a monomorphism
as soon as all its pullbacks are (`JointlyFaithful.jointlyReflectMonomorphisms`). -/
theorem jointlyFaithful_pullback_of_isOpenCover_opensRange {ι : Type*}
    {𝔘 : ι → AdicThickeningSystem.{u}} (g : ∀ i, 𝔘 i ⟶ 𝔛) [∀ i n, IsOpenImmersion ((g i).app n)]
    (hg : ∀ n, TopologicalSpace.IsOpenCover fun i ↦ ((g i).app n).opensRange) :
    JointlyFaithful fun i ↦ pullback (g i) where
  map_injective h := hom_ext fun n ↦
    (Scheme.Modules.jointlyFaithful_pullback_of_isOpenCover_opensRange _ (hg n)).map_injective
      fun i ↦ by rw [← pullback_map_app, ← pullback_map_app, h i]

section IsIso

variable (g : 𝔛 ⟶ 𝔜) [IsIso g]

/-- Pullback along an isomorphism is faithful: two morphisms with the same pullback agree, since
they agree after pullback along every `g.app n`, which is faithful. -/
private theorem pullback_faithful : (pullback g).Faithful where
  map_injective {M N} φ ψ h := hom_ext fun n ↦
    (Scheme.Modules.pullback (g.app n)).map_injective (by
      rw [← pullback_map_app, ← pullback_map_app, h])

/-- Pullback along an isomorphism is full: a morphism `ψ` between pullbacks is the pullback of the
morphism whose levels are the preimages of the levels of `ψ` under pullback along `g.app n`, these
being compatible with the reduction isomorphisms since pullback along `g.app n` is faithful. -/
private theorem pullback_full : (pullback g).Full where
  map_surjective {M N} ψ := by
    refine ⟨{ app n := (Scheme.Modules.pullback (g.app n)).preimage (ψ.app n)
              naturality n := ?_ }, hom_ext fun n ↦ Functor.map_preimage _ (ψ.app n)⟩
    apply (Scheme.Modules.pullback (g.app n)).map_injective
    have h := ψ.naturality n
    rw [pullback_obj_transitionIso_hom_assoc, pullback_obj_transitionIso_hom,
      ← Functor.map_preimage (Scheme.Modules.pullback (g.app (n + 1))) (ψ.app (n + 1)),
      ← Functor.map_preimage (Scheme.Modules.pullback (g.app n)) (ψ.app n)] at h
    rw [Functor.map_comp, Functor.map_comp, ← cancel_epi
      ((Scheme.Modules.pullbackCompIsoOfCommSq ⟨g.naturality n⟩).hom.app (M.obj (n + 1)))]
    -- `Functor.comp_map` unfolds the naturality square of the comparison definitionally.
    exact ((Scheme.Modules.pullbackCompIsoOfCommSq _).hom.naturality_assoc _ _).symm.trans h

section EssSurj

variable (M : CoherentFormalModule 𝔛)

/-- The identification `g n ^* (g n)⁻¹ ^* M n ≅ M n`. -/
private def counitApp (n : ℕ) :
    (Scheme.Modules.pullback (g.app n)).obj
        ((Scheme.Modules.pullback (inv (g.app n))).obj (M.obj n)) ≅ M.obj n :=
  (Scheme.Modules.pullbackCompIsoId (IsIso.hom_inv_id (g.app n))).app (M.obj n)

/-- The isomorphism `g n ^* ι n ^* N (n + 1) ≅ g n ^* N n` whose preimage is the reduction
isomorphism of the descended module `N n = (g n)⁻¹ ^* M n`. -/
private def descentTransitionIso (n : ℕ) :
    (Scheme.Modules.pullback (g.app n)).obj ((Scheme.Modules.pullback (𝔜.ι n)).obj
        ((Scheme.Modules.pullback (inv (g.app (n + 1)))).obj (M.obj (n + 1)))) ≅
      (Scheme.Modules.pullback (g.app n)).obj
        ((Scheme.Modules.pullback (inv (g.app n))).obj (M.obj n)) :=
  (Scheme.Modules.pullbackCompIsoOfCommSq ⟨g.naturality n⟩).symm.app _ ≪≫
    (Scheme.Modules.pullback (𝔛.ι n)).mapIso (counitApp g M (n + 1)) ≪≫ M.transitionIso n ≪≫
      (counitApp g M n).symm

/-- The coherent formal module on `𝔜` whose pullback along the isomorphism `g` is isomorphic to
`M`. -/
private abbrev descent : CoherentFormalModule 𝔜 where
  obj n := (Scheme.Modules.pullback (inv (g.app n))).obj (M.obj n)
  isFinitePresentation _ := inferInstance
  transitionIso n := (Scheme.Modules.pullback (g.app n)).preimageIso (descentTransitionIso g M n)

private lemma counitApp_naturality (n : ℕ) :
    (Scheme.Modules.pullback (𝔛.ι n)).map (counitApp g M (n + 1)).hom ≫ (M.transitionIso n).hom =
      ((Scheme.Modules.pullbackCompIsoOfCommSq ⟨g.naturality n⟩).hom.app _ ≫
        (descentTransitionIso g M n).hom) ≫ (counitApp g M n).hom := by
  rw [descentTransitionIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.hom_inv_id_app_assoc]
  simp

/-- The pullback of `descent g M` along `g` is isomorphic to `M`. -/
private def pullbackDescentIso : (pullback g).obj (descent g M) ≅ M :=
  isoMk (counitApp g M) fun n ↦ by
    rw [pullback_obj_transitionIso_hom, Functor.preimageIso_hom, Functor.map_preimage]
    -- The goal and `counitApp_naturality` differ only in how the levels of
    -- `(pullback g).obj (descent g M)` are written.
    exact counitApp_naturality g M n

/-- Pullback along an isomorphism is essentially surjective: `M` is isomorphic to the pullback of
the system `(g.app n)⁻¹ ^* M n`. -/
private theorem pullback_essSurj : (pullback g).EssSurj where
  mem_essImage M := ⟨descent g M, ⟨pullbackDescentIso g M⟩⟩

end EssSurj

/-- **Pullback along an isomorphism of adic thickening systems is an equivalence** of categories of
coherent formal modules. -/
instance isEquivalence_pullback : (pullback g).IsEquivalence where
  faithful := pullback_faithful g
  full := pullback_full g
  essSurj := pullback_essSurj g

end IsIso

end

end Pullback

end CoherentFormalModule

end TauCeti.AlgebraicGeometry.AdicThickeningSystem

/-! ### The completion functor -/

namespace AlgebraicGeometry.Scheme.formalCompletion

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AdicThickeningSystem

variable (X : Scheme.{u}) (I : X.IdealSheafData)

/-- The completion functor `M ↦ (M / I ^ (n + 1) M)ₙ` from finitely presented `𝒪_X`-modules to
coherent formal modules on the formal completion `X/V(I)`: its `n`-th level is the pullback of `M`
along the closed immersion `V(I ^ (n + 1)) ⟶ X`, and its reduction isomorphisms come from
`V(I ^ (n + 1)) ⟶ V(I ^ (n + 2)) ⟶ X` being the closed immersion `V(I ^ (n + 1)) ⟶ X`. -/
-- `@[expose]` is forced by dependent typing: without the levels of `(completionFunctor X I).obj M`
-- reducing definitionally to pullbacks of `M`, `completionFunctor_obj_transitionIso` and
-- `completionFunctor_map_app` do not typecheck.
@[expose]
noncomputable def completionFunctor :
    FinitelyPresentedSheaf X ⥤ CoherentFormalModule (X.formalCompletion I) where
  obj M :=
    { obj n := (Modules.pullback (toScheme X I n)).obj M.obj
      isFinitePresentation _ := Modules.isFinitePresentation_pullback _ (M := M.obj)
      transitionIso n :=
        (Modules.pullbackComp _ _ ≪≫ Modules.pullbackCongr (ι_toScheme X I n)).app M.obj }
  map φ :=
    { app n := (Modules.pullback (toScheme X I n)).map φ.hom
      naturality n :=
        (Modules.pullbackComp _ _ ≪≫ Modules.pullbackCongr (ι_toScheme X I n)).hom.naturality
          φ.hom }
  map_id M := CoherentFormalModule.hom_ext fun _ ↦ (Modules.pullback _).map_id M.obj
  map_comp φ ψ := CoherentFormalModule.hom_ext fun _ ↦ (Modules.pullback _).map_comp φ.hom ψ.hom

@[simp]
theorem completionFunctor_obj_obj (M : FinitelyPresentedSheaf X) (n : ℕ) :
    ((completionFunctor X I).obj M).obj n = (Modules.pullback (toScheme X I n)).obj M.obj :=
  (rfl)

@[simp]
theorem completionFunctor_obj_transitionIso (M : FinitelyPresentedSheaf X) (n : ℕ) :
    ((completionFunctor X I).obj M).transitionIso n =
      (Modules.pullbackComp _ _ ≪≫ Modules.pullbackCongr (ι_toScheme X I n)).app M.obj :=
  (rfl)

@[simp]
theorem completionFunctor_map_app {M N : FinitelyPresentedSheaf X} (φ : M ⟶ N) (n : ℕ) :
    ((completionFunctor X I).map φ).app n = (Modules.pullback (toScheme X I n)).map φ.hom :=
  (rfl)

/-- The completion functor is additive, since pullback of modules is additive at every level. -/
instance completionFunctor_additive : (completionFunctor X I).Additive where
  map_add := CoherentFormalModule.hom_ext fun _ ↦ (Modules.pullback _).map_add

section BaseChange

variable {X I} {Y : Scheme.{u}} {J : Y.IdealSheafData}

/-- **Completion commutes with base change.** For a morphism `f : X ⟶ Y` mapping `V(I)` into
`V(J)`, the pullback of the completion of a finitely presented `𝒪_Y`-module `M` along the induced
morphism `X/V(I) ⟶ Y/V(J)` of formal completions is the completion of `f^* M`: at level `n`, both
are pullbacks of `M` along `V(I ^ (n + 1)) ⟶ X ⟶ Y`. -/
noncomputable def completionFunctorCompPullbackIso (f : X ⟶ Y) (hf : J.comap f ≤ I) :
    completionFunctor Y J ⋙ CoherentFormalModule.pullback (map f hf) ≅
      FinitelyPresentedSheaf.pullback f ⋙ completionFunctor X I :=
  NatIso.ofComponents
    (fun M ↦ CoherentFormalModule.isoMk
      (fun n ↦ (Modules.pullbackCompIsoOfCommSq ⟨map_app_toScheme f hf n⟩).app M.obj)
      (fun n ↦ Modules.pullback_map_pullbackCompIsoOfCommSq_hom_app_comp_pullbackComp_hom_app f
        (ι_toScheme X I n) (ι_toScheme Y J n) ⟨(map f hf).naturality n⟩
        ⟨map_app_toScheme f hf (n + 1)⟩ ⟨map_app_toScheme f hf n⟩ M.obj))
    (fun φ ↦ CoherentFormalModule.hom_ext fun n ↦
      (Modules.pullbackCompIsoOfCommSq ⟨map_app_toScheme f hf n⟩).hom.naturality φ.hom)

@[simp]
theorem completionFunctorCompPullbackIso_hom_app_app (f : X ⟶ Y) (hf : J.comap f ≤ I)
    (M : FinitelyPresentedSheaf Y) (n : ℕ) :
    ((completionFunctorCompPullbackIso f hf).hom.app M).app n =
      (Modules.pullbackCompIsoOfCommSq ⟨map_app_toScheme f hf n⟩).hom.app M.obj :=
  (rfl)

@[simp]
theorem completionFunctorCompPullbackIso_inv_app_app (f : X ⟶ Y) (hf : J.comap f ≤ I)
    (M : FinitelyPresentedSheaf Y) (n : ℕ) :
    ((completionFunctorCompPullbackIso f hf).inv.app M).app n =
      (Modules.pullbackCompIsoOfCommSq ⟨map_app_toScheme f hf n⟩).inv.app M.obj :=
  (rfl)

end BaseChange

/-- The restriction of `completionFunctor X I` to finite locally free sheaves on `X`, sending `E`
to the coherent formal module `(E / I ^ (n + 1) E)ₙ` on `X.formalCompletion I`. Because this is an
abbreviation for `FiniteLocallyFreeSheaf.toFinitelyPresented X ⋙ completionFunctor X I`, `Full`
and `Faithful` instances on `completionFunctor X I` restrict automatically to
`finiteLocallyFreeCompletionFunctor X I`. -/
noncomputable abbrev finiteLocallyFreeCompletionFunctor :
    FiniteLocallyFreeSheaf X ⥤ CoherentFormalModule (X.formalCompletion I) :=
  FiniteLocallyFreeSheaf.toFinitelyPresented X ⋙ completionFunctor X I

/-- If `finiteLocallyFreeCompletionFunctor X I` is faithful, two morphisms between finite locally
free `𝒪_X`-modules are equal as soon as their pullbacks to all levels `V(I ^ (n + 1))` of the
formal completion agree. -/
theorem hom_ext_of_isFiniteLocallyFree {X : Scheme.{u}} (I : X.IdealSheafData)
    [(finiteLocallyFreeCompletionFunctor X I).Faithful]
    {M N : X.Modules} (hM : Modules.isFiniteLocallyFree X M)
    (hN : Modules.isFiniteLocallyFree X N) {f g : M ⟶ N}
    (h : ∀ n, (Modules.pullback (toScheme X I n)).map f =
      (Modules.pullback (toScheme X I n)).map g) :
    f = g := by
  let E : FiniteLocallyFreeSheaf X := ⟨M, hM⟩
  let F : FiniteLocallyFreeSheaf X := ⟨N, hN⟩
  let fE : E ⟶ F := ObjectProperty.homMk f
  let gE : E ⟶ F := ObjectProperty.homMk g
  have hfg : (finiteLocallyFreeCompletionFunctor X I).map fE =
      (finiteLocallyFreeCompletionFunctor X I).map gE :=
    CoherentFormalModule.hom_ext h
  exact congrArg (·.hom) ((finiteLocallyFreeCompletionFunctor X I).map_injective hfg)

/-- **Isomorphisms of coherent formal modules on a formal completion are local on the scheme.** For
an open cover `U` of `X`, a morphism of coherent formal modules on `X/V(I)` is an isomorphism if
and only if its restrictions to the formal completions `U i/V(I|_{U i})` are. -/
theorem isIso_iff_of_isOpenCover {ι : Type*} {U : ι → X.Opens}
    (hU : TopologicalSpace.IsOpenCover U) {M N : CoherentFormalModule (X.formalCompletion I)}
    (φ : M ⟶ N) :
    IsIso φ ↔ ∀ i, IsIso ((CoherentFormalModule.pullback (map (I := I.comap (U i).ι)
      (U i).ι le_rfl)).map φ) :=
  CoherentFormalModule.isIso_iff_of_isOpenCover_opensRange _ (fun n ↦ by
    simp only [opensRange_map_app, Scheme.Opens.opensRange_ι]
    exact hU.comap (toScheme X I n).base.hom) φ

/-- **Morphisms of coherent formal modules on a formal completion are determined locally on the
scheme.** For an open cover `U` of `X`, two morphisms of coherent formal modules on `X/V(I)` agree
as soon as their restrictions to the formal completions `U i/V(I|_{U i})` agree; in particular a
morphism is a monomorphism as soon as all its restrictions are. -/
theorem jointlyFaithful_pullback_map_of_isOpenCover {ι : Type*} {U : ι → X.Opens}
    (hU : TopologicalSpace.IsOpenCover U) :
    JointlyFaithful fun i ↦
      CoherentFormalModule.pullback (map (I := I.comap (U i).ι) (U i).ι le_rfl) :=
  CoherentFormalModule.jointlyFaithful_pullback_of_isOpenCover_opensRange _ fun n ↦ by
    simp only [opensRange_map_app, Scheme.Opens.opensRange_ι]
    exact hU.comap (toScheme X I n).base.hom

end AlgebraicGeometry.Scheme.formalCompletion
