/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.FiberBundle
public import TauCeti.AlgebraicTopology.Singular.PrincipalBundle
public import TauCeti.Topology.FiberBundle.Associated.Map
import Mathlib.CategoryTheory.Functor.RegularEpi
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Types.Epimorphisms
import TauCeti.Topology.FiberBundle.Associated.Pullback
import TauCeti.Topology.FiberBundle.Associated.Section
import TauCeti.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
# Singular orbits of associated bundles

The singular quotient map to an associated bundle is the base change of the singular
principal projection along the singular associated projection. To establish the pullback,
express a simplex of the associated bundle in any lifted frame of the underlying base simplex.

The diagonal action and the second projection form the kernel pair of this map, yielding
an isomorphism of the orbit simplicial set with the singular complex of the associated
bundle. The comparison commutes with the projection to the principal orbit space and is
natural in continuous equivariant maps of the model fibre.
-/

public section

noncomputable section

open CategoryTheory Limits Bundle MulOpposite MonoidalCategory CartesianMonoidalCategory
open TauCeti.TopCat

universe u

namespace TauCeti.AssociatedBundle

variable {B : Type u} [TopologicalSpace B] (G : Type u) [Group G] [TopologicalSpace G]
  (P : B → Type u) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  (F : Type u) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
  {n : SimplexCategoryᵒᵖ}

section ClassMap

/-- The singular class map to the associated bundle, on the product of singular complexes. -/
def singularMk :
    TopCat.toSSet.obj (TopCat.of (TotalSpace G P)) ⊗ TopCat.toSSet.obj (TopCat.of F) ⟶
      TopCat.toSSet.obj (TopCat.of (TotalSpace F (AssociatedBundle G P F))) :=
  Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫
    TopCat.toSSet.map (TopCat.ofHom ⟨_, continuous_totalSpaceMk_mk G P F⟩)

/-- The singular class of a pair of simplices is computed pointwise. -/
theorem simplexMap_singularMk_apply
    (x : (TopCat.toSSet.obj (TopCat.of (TotalSpace G P))).obj n)
    (v : (TopCat.toSSet.obj (TopCat.of F)).obj n)
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    simplexMap ((singularMk G P F).app n (x, v)) t =
      TotalSpace.mk' F (simplexMap x t).proj (mk G (simplexMap x t).snd (simplexMap v t)) :=
  congrArg (fun z : TotalSpace G P × F ↦ TotalSpace.mk' F z.1.proj (mk G z.1.snd z.2))
    (simplexMap_μ_apply x v t)

/-- In a prescribed frame the representing simplex is unique. -/
theorem singularMk_injective
    (x : (TopCat.toSSet.obj (TopCat.of (TotalSpace G P))).obj n) :
    Function.Injective fun v ↦ (singularMk G P F).app n (x, v) := by
  intro v w h
  apply simplexMap_injective
  ext t
  have he := DFunLike.congr_fun (congrArg simplexMap h) t
  rw [simplexMap_singularMk_apply, simplexMap_singularMk_apply, TotalSpace.mk_inj] at he
  exact (mk_bijective (simplexMap x t).snd).1 he

section

variable {F}

/-- The singular class map commutes with continuous equivariant maps of model fibres. -/
@[reassoc]
theorem singularMk_naturality {F' : Type u} [TopologicalSpace F'] [MulAction G F']
    [ContinuousSMul G F'] (f : F →[G] F') (hf : Continuous f) :
    _ ◁ TopCat.toSSet.map (TopCat.ofHom ⟨f, hf⟩) ≫ singularMk G P F' =
      singularMk G P F ≫ TopCat.toSSet.map
        (TopCat.ofHom ⟨_, continuous_totalSpaceMap (P := P) f hf⟩) := by
  ext m ⟨x, v⟩
  apply simplexMap_injective
  ext t : 1
  -- The left whiskering maps the second coordinate, and the right composite maps the class.
  change simplexMap ((singularMk G P F').app m
      (x, (TopCat.toSSet.map (TopCat.ofHom ⟨f, hf⟩)).app m v)) t =
    totalSpaceMap f (simplexMap ((singularMk G P F).app m (x, v)) t)
  rw [simplexMap_singularMk_apply, simplexMap_singularMk_apply, totalSpaceMap_mk]
  simp only [simplexMap_app, TopCat.hom_ofHom, ContinuousMap.comp_apply, ContinuousMap.coe_mk]

end

variable [ContinuousInv G]

/-- In a frame on the pullback, the inverse trivialization recovers the fibre coordinate. -/
private theorem mk_pullback_coordinate {X : Type u} [TopologicalSpace X] (f : C(X, B))
    (s : ∀ t, ((⇑f) *ᵖ P) t) (hs : Continuous fun t ↦ TotalSpace.mk' G t (s t))
    (t : X) (q : AssociatedBundle G P F (f t)) :
    letI := nonempty_fiber_of_nonempty G P
    mk G (P := P) (s t)
      (((prodHomeomorphOfSection (F := F) s hs).trans
        (pullbackHomeomorph f)).symm ⟨t, q⟩).2 = q := by
  have := nonempty_fiber_of_nonempty G P
  obtain ⟨v, rfl⟩ := (mk_bijective (G := G) (P := P) (F := F) (s t)).surjective q
  -- A pullback fibre reduces to the original fibre at f t only at default transparency.
  erw [Homeomorph.symm_trans_apply, pullbackHomeomorph_symm_mk, prodHomeomorphOfSection_symm_mk]

/-- Every singular simplex of the associated bundle can be expressed in a prescribed
frame over its projection. -/
theorem exists_singularMk_eq_of_proj_eq
    (x : (TopCat.toSSet.obj (TopCat.of (TotalSpace G P))).obj n)
    (y : (TopCat.toSSet.obj (TopCat.of (TotalSpace F (AssociatedBundle G P F)))).obj n)
    (h : ∀ t, (simplexMap x t).proj = (simplexMap y t).proj) :
    ∃ v, (singularMk G P F).app n (x, v) = y := by
  have := nonempty_fiber_of_nonempty G P
  let f : C(SimplexCategory.toTop.{u}.obj n.unop, B) :=
    ⟨fun t ↦ (simplexMap x t).proj,
      (FiberBundle.continuous_proj G P).comp (simplexMap x).continuous⟩
  let s : ∀ t, ((⇑f) *ᵖ P) t := fun t ↦ (simplexMap x t).snd
  have hs : Continuous fun t ↦ TotalSpace.mk' G t (s t) :=
    Pullback.continuous_iff.mpr ⟨continuous_id, (simplexMap x).continuous⟩
  obtain ⟨q, hq⟩ := TotalSpace.exists_section_eq_of_proj_eq f (simplexMap y) h
  let z : C(SimplexCategory.toTop.{u}.obj n.unop,
      TotalSpace F ((⇑f) *ᵖ (AssociatedBundle G P F))) :=
    ⟨fun t ↦ ⟨t, q t⟩, Pullback.continuous_iff.mpr ⟨continuous_id,
      hq.symm ▸ (simplexMap y).continuous⟩⟩
  let e := (prodHomeomorphOfSection (F := F) s hs).trans (pullbackHomeomorph f)
  let v : C(SimplexCategory.toTop.{u}.obj n.unop, F) :=
    ⟨fun t ↦ (e.symm (z t)).2, (e.symm.continuous.comp z.continuous).snd⟩
  obtain ⟨σ, hσ⟩ := simplexMap_surjective (X := TopCat.of F) (n := n) v
  refine ⟨σ, simplexMap_injective (ContinuousMap.ext fun t ↦ ?_)⟩
  rw [simplexMap_singularMk_apply, hσ, ← congrFun hq t]
  exact congrArg (TotalSpace.mk' F (f t)) (mk_pullback_coordinate G P F f s hs t (q t))

/-- The singular class map is the pullback of the singular principal projection along
the associated bundle projection. -/
theorem isPullback_singularMk :
    IsPullback (fst _ _) (singularMk G P F)
      (TopCat.toSSet.map (TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj G P⟩ :
        TopCat.of (TotalSpace G P) ⟶ TopCat.of B))
      (TopCat.toSSet.map (TopCat.ofHom ⟨TotalSpace.proj,
        FiberBundle.continuous_proj F (AssociatedBundle G P F)⟩ :
        TopCat.of (TotalSpace F (AssociatedBundle G P F)) ⟶ TopCat.of B)) := by
  refine IsPullback.of_forall_isPullback_app fun m ↦ (Types.isPullback_iff _ _ _ _).mpr
    ⟨?_, ?_, ?_⟩
  · ext z
    obtain ⟨x, v⟩ := z
    apply simplexMap_injective
    ext t
    have he := congrArg (π F (AssociatedBundle G P F)) (simplexMap_singularMk_apply G P F x v t)
    exact he.symm
  · rintro ⟨x, v⟩ ⟨y, w⟩ ⟨hxy, he⟩
    simp only [Functor.Monoidal.fst_app_apply] at hxy
    subst y
    exact Prod.ext rfl (singularMk_injective G P F x he)
  · intro x y he
    obtain ⟨v, hv⟩ := exists_singularMk_eq_of_proj_eq G P F x y
      (fun t ↦ DFunLike.congr_fun (congrArg simplexMap he) t)
    exact ⟨(x, v), rfl, hv⟩

end ClassMap

variable [IsTopologicalGroup G]

/-- Diagonal singular action for the associated bundle. The principal coordinate transforms
by right translation by the inverse, and the second coordinate by the given left action. -/
def singularAction :
    TopCat.toSSet.obj (TopCat.of G) ⊗
      (TopCat.toSSet.obj (TopCat.of (TotalSpace G P)) ⊗ TopCat.toSSet.obj (TopCat.of F)) ⟶
        TopCat.toSSet.obj (TopCat.of (TotalSpace G P)) ⊗ TopCat.toSSet.obj (TopCat.of F) :=
  lift ((_ ◁ fst _ _) ≫ PrincipalBundle.singularAction G P)
    ((_ ◁ snd _ _) ≫ Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫
      TopCat.toSSet.map (TopCat.ofHom ⟨fun z : G × F ↦ z.1 • z.2, continuous_smul⟩))

/-- Projection to frames is equivariant. -/
@[reassoc (attr := simp)]
theorem singularAction_fst :
    singularAction G P F ≫ fst _ _ =
      _ ◁ fst _ _ ≫ PrincipalBundle.singularAction G P :=
  lift_fst _ _

/-- The diagonal action is the given pointwise left action on its second factor. -/
theorem simplexMap_singularAction_snd_apply
    (g : (TopCat.toSSet.obj (TopCat.of G)).obj n)
    (x : (TopCat.toSSet.obj (TopCat.of (TotalSpace G P))).obj n)
    (v : (TopCat.toSSet.obj (TopCat.of F)).obj n)
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    simplexMap ((singularAction G P F).app n (g, x, v)).2 t =
      (simplexMap g t : G) • simplexMap v t := by
  exact congrArg (fun z : G × F ↦ z.1 • z.2) (simplexMap_μ_apply g v t)

/-- The constant unit simplex fixes both coordinates of the diagonal action. -/
@[simp]
theorem one_singularAction
    (x : (TopCat.toSSet.obj (TopCat.of (TotalSpace G P))).obj n)
    (v : (TopCat.toSSet.obj (TopCat.of F)).obj n) :
    (singularAction G P F).app n
      (ULift.up (TopCat.ofHom (1 : C(SimplexCategory.toTop.{u}.obj n.unop, G))), x, v) =
        (x, v) := by
  refine Prod.ext (PrincipalBundle.one_singularAction G P x) ?_
  apply simplexMap_injective
  ext t : 1
  refine (simplexMap_singularAction_snd_apply G P F _ x v t).trans ?_
  exact one_smul G (simplexMap v t : F)

/-- Pointwise multiplication acts by composition on the diagonal product. -/
@[simp]
theorem mul_singularAction (g h : (TopCat.toSSet.obj (TopCat.of G)).obj n)
    (x : (TopCat.toSSet.obj (TopCat.of (TotalSpace G P))).obj n)
    (v : (TopCat.toSSet.obj (TopCat.of F)).obj n) :
    (singularAction G P F).app n (ULift.up (TopCat.ofHom (simplexMap g * simplexMap h)), x, v) =
      (singularAction G P F).app n (g, (singularAction G P F).app n (h, x, v)) := by
  refine Prod.ext (PrincipalBundle.mul_singularAction G P g h x) ?_
  apply simplexMap_injective
  ext t : 1
  refine (simplexMap_singularAction_snd_apply G P F _ x v t).trans ?_
  -- The product simplex uses the underlying ULift model of the topological simplex.
  erw [simplexMap_singularAction_snd_apply, simplexMap_singularAction_snd_apply]
  exact mul_smul (simplexMap g t : G) (simplexMap h t : G) (simplexMap v t : F)

/-- The singular class map is invariant under the diagonal action. -/
@[reassoc (attr := simp)]
theorem singularAction_singularMk :
    singularAction G P F ≫ singularMk G P F = snd _ _ ≫ singularMk G P F := by
  ext m ⟨g, x, v⟩
  apply simplexMap_injective
  ext t : 1
  -- Expose the two coordinates of the categorical lift before evaluating the class map.
  change simplexMap ((singularMk G P F).app m
    ((PrincipalBundle.singularAction G P).app m (g, x),
      ((singularAction G P F).app m (g, x, v)).2)) t =
    simplexMap ((singularMk G P F).app m (x, v)) t
  rw [simplexMap_singularMk_apply, simplexMap_singularMk_apply,
    PrincipalBundle.simplexMap_singularAction_apply, simplexMap_singularAction_snd_apply]
  simp only [TotalSpace.proj_smul, TotalSpace.snd_smul, mk_smul, inv_smul_smul]

/-- The diagonal action gives exactly the kernel pair of the singular class map. -/
theorem isKernelPair_singularMk :
    IsKernelPair (singularMk G P F) (snd _ _) (singularAction G P F) := by
  have sq := isPullback_singularMk G P F
  refine IsPullback.of_bot ?_ (singularAction_singularMk G P F).symm sq.flip
  rw [singularAction_fst, ← sq.w]
  refine IsPullback.paste_vert ?_ (PrincipalBundle.isKernelPair_toSSet_map_proj G P)
  refine IsPullback.of_forall_isPullback_app fun m ↦ (Types.isPullback_iff _ _ _ _).mpr
    ⟨rfl, ?_, ?_⟩
  · rintro ⟨g, z⟩ ⟨h, w⟩ ⟨hzw, he⟩
    have hgh := congrArg Prod.fst he
    exact Prod.ext hgh hzw
  · rintro z ⟨g, x⟩ he
    exact ⟨(g, z), rfl, Prod.ext rfl he⟩

/-- The class map is the coequalizer of the second projection and the diagonal action. -/
def isColimitSingularMk :
    IsColimit (Cofork.ofπ (singularMk G P F) (singularAction_singularMk G P F).symm) := by
  have hp := FiberBundle.epi_toSSet_map_proj G P
  have : Epi (singularMk G P F) := by
    refine (NatTrans.epi_iff_epi_app _).2 fun m ↦ ?_
    exact (MorphismProperty.epimorphisms _).of_isPullback ((isPullback_singularMk G P F).app m)
      ((NatTrans.epi_iff_epi_app _).1 hp m)
  exact (isKernelPair_singularMk G P F).toCoequalizer (regularEpiOfEpi _)

/-- The orbits of the diagonal action on the product of singular complexes form the singular
complex of the associated bundle. -/
def singularOrbitIso :
    coequalizer (snd _ _) (singularAction G P F) ≅
      TopCat.toSSet.obj (TopCat.of (TotalSpace F (AssociatedBundle G P F))) :=
  (coequalizerIsCoequalizer _ _).coconePointUniqueUpToIso
    (isColimitSingularMk G P F)

/-- The singular orbit comparison carries the quotient map to the class map. -/
@[reassoc (attr := simp)]
theorem π_singularOrbitIso_hom :
    coequalizer.π _ _ ≫ (singularOrbitIso G P F).hom = singularMk G P F :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (coequalizerIsCoequalizer _ _)
    (isColimitSingularMk G P F) WalkingParallelPair.one

/-- The map of singular orbit spaces induced by projection to the principal factor. -/
def singularOrbitProj :
    coequalizer (snd _ _) (singularAction G P F) ⟶
      coequalizer (snd _ _) (PrincipalBundle.singularAction G P) :=
  coequalizer.desc (fst _ _ ≫ coequalizer.π _ _) (by
    rw [singularAction_fst_assoc, ← coequalizer.condition]
    simp)

/-- Projecting the orbit of a pair gives the orbit of its frame. -/
@[reassoc (attr := simp)]
theorem π_singularOrbitProj :
    coequalizer.π _ _ ≫ singularOrbitProj G P F =
      fst _ _ ≫ coequalizer.π _ (PrincipalBundle.singularAction G P) :=
  coequalizer.π_desc _ _

/-- The global comparison square relating the two singular orbit projections. -/
@[reassoc]
theorem singularOrbitProj_singularOrbitIso_hom :
    singularOrbitProj G P F ≫ (PrincipalBundle.singularOrbitIso G P).hom =
      (singularOrbitIso G P F).hom ≫
        TopCat.toSSet.map (TopCat.ofHom ⟨TotalSpace.proj,
          FiberBundle.continuous_proj F (AssociatedBundle G P F)⟩ :
          TopCat.of (TotalSpace F (AssociatedBundle G P F)) ⟶ TopCat.of B) := by
  apply coequalizer.hom_ext
  rw [π_singularOrbitProj_assoc, PrincipalBundle.π_singularOrbitIso_hom,
    π_singularOrbitIso_hom_assoc]
  exact (isPullback_singularMk G P F).w

section Naturality

variable {F} {F' : Type u} [TopologicalSpace F'] [MulAction G F'] [ContinuousSMul G F']
  (f : F →[G] F') (hf : Continuous f)

/-- The map of diagonal orbits induced by a continuous equivariant map of model fibres. -/
def singularOrbitMap :
    coequalizer (snd _ _) (singularAction G P F) ⟶
      coequalizer (snd _ _) (singularAction G P F') :=
  coequalizer.desc ((_ ◁ TopCat.toSSet.map (TopCat.ofHom ⟨f, hf⟩)) ≫ coequalizer.π _ _) (by
    apply (cancel_mono (singularOrbitIso G P F').hom).mp
    simp only [Category.assoc, π_singularOrbitIso_hom, singularMk_naturality,
      singularAction_singularMk_assoc])

/-- On representatives the induced map applies the model map to the second coordinate. -/
@[reassoc (attr := simp)]
theorem π_singularOrbitMap :
    coequalizer.π _ _ ≫ singularOrbitMap G P f hf =
      _ ◁ TopCat.toSSet.map (TopCat.ofHom ⟨f, hf⟩) ≫ coequalizer.π _ _ :=
  coequalizer.π_desc _ _

/-- Naturality of the associated orbit isomorphism in continuous equivariant fibre maps. -/
@[reassoc]
theorem singularOrbitMap_singularOrbitIso_hom :
    singularOrbitMap G P f hf ≫ (singularOrbitIso G P F').hom =
      (singularOrbitIso G P F).hom ≫ TopCat.toSSet.map
        (TopCat.ofHom ⟨_, continuous_totalSpaceMap (P := P) f hf⟩) := by
  apply coequalizer.hom_ext
  rw [π_singularOrbitMap_assoc, π_singularOrbitIso_hom, π_singularOrbitIso_hom_assoc]
  exact singularMk_naturality G P f hf

/-- The induced maps preserve the projection to the principal orbit space. -/
@[reassoc (attr := simp)]
theorem singularOrbitMap_singularOrbitProj :
    singularOrbitMap G P f hf ≫ singularOrbitProj G P F' = singularOrbitProj G P F := by
  apply coequalizer.hom_ext
  rw [π_singularOrbitMap_assoc, π_singularOrbitProj, π_singularOrbitProj]
  simp

/-- The identity on the fibre acts by the identity on the diagonal quotient. -/
@[simp]
theorem singularOrbitMap_id :
    singularOrbitMap G P (MulActionHom.id G : F →[G] F) continuous_id = 𝟙 _ := by
  apply coequalizer.hom_ext
  rw [π_singularOrbitMap, Category.comp_id]
  -- Bundling the underlying identity of MulActionHom gives the TopCat identity.
  change _ ◁ TopCat.toSSet.map (𝟙 (TopCat.of F)) ≫ _ = _
  simp

/-- Composition of equivariant maps is respected by the diagonal quotient. -/
@[reassoc]
theorem singularOrbitMap_comp {F'' : Type u} [TopologicalSpace F'']
    [MulAction G F''] [ContinuousSMul G F''] (g : F' →[G] F'') (hg : Continuous g) :
    singularOrbitMap G P (g.comp f) (hg.comp hf) =
      singularOrbitMap G P f hf ≫ singularOrbitMap G P g hg := by
  apply coequalizer.hom_ext
  rw [π_singularOrbitMap, π_singularOrbitMap_assoc, π_singularOrbitMap]
  -- Bundling the equivariant composite agrees definitionally with composing in TopCat.
  change _ ◁ TopCat.toSSet.map (TopCat.ofHom ⟨f, hf⟩ ≫ TopCat.ofHom ⟨g, hg⟩) ≫ _ = _
  rw [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Naturality

end TauCeti.AssociatedBundle
