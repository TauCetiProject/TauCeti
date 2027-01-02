/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Sheaf.Resolution
public import TauCeti.Topology.Sheaves.Functors

/-!
# Pullback of the sheaves of forms of type `(p,q)` along holomorphic maps

Let `f : M → M'` be a holomorphic map of complex manifolds. Pullback of forms along the restrictions
`f⁻¹(U) → U` of `f` is a morphism `ℰ^(p,q)_M' ⟶ f_* ℰ^(p,q)_M` of sheaves of complex vector spaces.
It commutes with the operators `∂bar`, so these morphisms form a map from the Dolbeault complex of
sheaves of `M'` to the direct image of that of `M`. For `p = q = 0` it extends the map
`𝒪_M' ⟶ f_* 𝒪_M` given by composition of holomorphic functions with `f`. On global sections it is
the pullback of forms along `f`.

As for `TauCeti.SmoothAlmostComplexStructure.mpullbackType`, the map `f` is given as a smooth map of
the underlying real manifolds which is pseudoholomorphic for the almost complex structures of `M`
and `M'`. A holomorphic map satisfies both conditions, by `ContMDiff.restrictScalars` and
`TauCeti.isPseudoholomorphic_ofComplexManifold_iff`.

## Main declarations

* `TauCeti.typeFormsSheaf.comap`: the morphism `ℰ^(p,q)_M' ⟶ f_* ℰ^(p,q)_M`. It is functorial
  (`TauCeti.typeFormsSheaf.comap_id`, `TauCeti.typeFormsSheaf.comap_comp`), commutes with `∂bar`
  (`TauCeti.typeFormsSheaf.delBar_comp_comap`) and is pullback of forms on global sections
  (`TauCeti.typeFormsSheaf.globalSectionsEquiv_comap`).
* `TauCeti.dolbeaultSheafComplex.comapX`: the same morphisms on the terms of the Dolbeault complex
  of sheaves. They commute with the differentials (`TauCeti.dolbeaultSheafComplex.d_comp_comapX`).
* `TauCeti.Dolbeault.kernelDelBarComap`: the restriction of `TauCeti.typeFormsSheaf.comap` to the
  kernels of `∂bar` on forms of type `(p,0)`. It is functorial
  (`TauCeti.Dolbeault.kernelDelBarComap_id`, `TauCeti.Dolbeault.kernelDelBarComap_comp`).
* `TauCeti.typeFormsSheaf.holomorphicInclusion_comp_comap`: compatibility with the inclusion of the
  sheaf of holomorphic functions.

## References

* Claire Voisin, *Hodge Theory and Complex Algebraic Geometry I*, Chapters 2 and 4.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

universe u v w

section Comap

variable {E E' : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {M M' : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : M → M'} {p q : ℕ}

namespace typeFormsSheaf

/-- Pullback along `f⁻¹(U) → U` on the sections over `U`. -/
private def comapApp (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (U : Opens M') :
    (typeFormsSheaf E' M' F p q).obj.obj (op U) ⟶
      (typeFormsSheaf E M F p q).obj.obj (op (Opens.comap ⟨f, hf.continuous⟩ U)) :=
  ModuleCat.ofHom <| (sectionsEquiv (Opens.comap ⟨f, hf.continuous⟩ U)).symm.toLinearMap ∘ₗ
    mpullbackType (hf.restrictPreimage U) (hJ.restrictPreimage U) p q ∘ₗ
      (sectionsEquiv U).toLinearMap

private theorem sectionsEquiv_comapApp (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (U : Opens M')
    (s : (typeFormsSheaf E' M' F p q).obj.obj (op U)) :
    sectionsEquiv (Opens.comap ⟨f, hf.continuous⟩ U) (comapApp hf hJ U s) =
      mpullbackType (hf.restrictPreimage U) (hJ.restrictPreimage U) p q
        (sectionsEquiv U s) :=
  (sectionsEquiv (Opens.comap ⟨f, hf.continuous⟩ U)).apply_symm_apply _

/-- Pullback of forms of type `(p,q)` along the restrictions `f⁻¹(U) → U` of a holomorphic map
`f : M → M'`, as a morphism `ℰ^(p,q)_M' ⟶ f_* ℰ^(p,q)_M` of sheaves of complex vector spaces. -/
def comap (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ) :
    typeFormsSheaf E' M' F p q ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{max u v w} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        (typeFormsSheaf E M F p q) where
  hom :=
    { app U := comapApp hf hJ U.unop
      naturality U V i := ConcreteCategory.hom_ext _ _ fun s ↦
        have hi : Opens.comap ⟨f, hf.continuous⟩ V.unop ≤ Opens.comap ⟨f, hf.continuous⟩ U.unop :=
          fun _ hx ↦ i.unop.le hx
        -- Both sides are two successive pullbacks, along the sides of a commutative square.
        -- Composites are evaluated on sections one factor at a time, and the restriction map of the
        -- direct image along `V ⊆ U` is the one along `f⁻¹(V) ⊆ f⁻¹(U)`, both by definition.
        (sectionsEquiv (Opens.comap ⟨f, hf.continuous⟩ V.unop)).injective <|
          (sectionsEquiv_comapApp hf hJ V.unop _).trans <|
          (congrArg (mpullbackType (hf.restrictPreimage V.unop)
            (hJ.restrictPreimage V.unop) p q) (sectionsEquiv_map i.unop s)).trans <|
          (mpullbackType_mpullbackType_of_comp_eq (by rfl) _ _ _ _ (contMDiff_inclusion hi)
            (isPseudoholomorphic_ofComplexManifold_inclusion hi) (hf.restrictPreimage U.unop)
            (hJ.restrictPreimage U.unop) p q (sectionsEquiv U.unop s)).trans <|
          (congrArg (mpullbackType (contMDiff_inclusion hi)
            (isPseudoholomorphic_ofComplexManifold_inclusion hi) p q)
              (sectionsEquiv_comapApp hf hJ U.unop s)).symm.trans
            (sectionsEquiv_map (homOfLE hi) (comapApp hf hJ U.unop s)).symm }

-- This lemma and the ones on global sections below are not `simp` lemmas: in their left-hand sides
-- `simp` rewrites the type of the sections of the direct image
-- (`TopCat.Sheaf.pushforward_obj_val`).
/-- On sections over `U`, the morphism `TauCeti.typeFormsSheaf.comap` is the pullback of forms along
the restriction `f⁻¹(U) → U` of `f`. -/
theorem sectionsEquiv_comap (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f)
    (U : Opens M') (s : (typeFormsSheaf E' M' F p q).obj.obj (op U)) :
    sectionsEquiv (Opens.comap ⟨f, hf.continuous⟩ U) ((comap hf hJ p q).hom.app (op U) s) =
      mpullbackType (hf.restrictPreimage U) (hJ.restrictPreimage U) p q
        (sectionsEquiv U s) :=
  sectionsEquiv_comapApp hf hJ U s

/-- Pullback along a holomorphic map commutes with the operators `∂bar`. -/
@[reassoc]
theorem delBar_comp_comap (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ) :
    delBar E' M' F p q ≫ comap hf hJ p (q + 1) = comap hf hJ p q ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{max u v w} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩)).map
        (delBar E M F p q) :=
  -- a composite is evaluated on sections one factor at a time, and the direct image of a morphism
  -- over `U` is the morphism over `f⁻¹(U)`, both by definition
  Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    (sectionsEquiv (Opens.comap ⟨f, hf.continuous⟩ U.unop)).injective <|
      (sectionsEquiv_comap hf hJ U.unop _).trans <|
      (congrArg _ (sectionsEquiv_delBar U.unop s)).trans <|
      (delBarType_mpullbackType _ _ _ p q _).symm.trans <|
      (congrArg _ (sectionsEquiv_comap hf hJ U.unop s)).symm.trans
        (sectionsEquiv_delBar (Opens.comap ⟨f, hf.continuous⟩ U.unop) _).symm

/-- Pullback along the identity is the identity. The direct image along the identity of `M` is the
sheaf itself, by definition. -/
@[simp]
theorem comap_id (p q : ℕ) :
    comap (F := F) contMDiff_id (isPseudoholomorphic_id (ofComplexManifold E M)) p q =
      𝟙 (typeFormsSheaf E M F p q) :=
  Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    (sectionsEquiv U.unop).injective <|
      (sectionsEquiv_comap contMDiff_id (isPseudoholomorphic_id _) U.unop s).trans <|
        LinearMap.congr_fun ((mpullbackType_congr (rfl) _ _ contMDiff_id
          (isPseudoholomorphic_id _) p q).trans (mpullbackType_id _ p q)) _

/-- Pullback along `g ∘ f` is pullback along `g`, followed by the direct image along `g` of pullback
along `f`. The direct image along `g ∘ f` is the direct image along `g` of that along `f`, by
definition. -/
theorem comap_comp {E'' : Type v} [NormedAddCommGroup E''] [NormedSpace ℂ E''] {M'' : Type u}
    [TopologicalSpace M''] [ChartedSpace E'' M''] [IsManifold 𝓘(ℂ, E'') ∞ M''] {g : M' → M''}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f)
    (hg : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E'') ∞ g)
    (hJ' : IsPseudoholomorphic (ofComplexManifold E' M') (ofComplexManifold E'' M'') g)
    (p q : ℕ) :
    comap (F := F) (hg.comp hf) (hJ'.comp hJ) p q = comap hg hJ' p q ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{max u v w} ℂ) (TopCat.ofHom ⟨g, hg.continuous⟩)).map
        (comap hf hJ p q) :=
  Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    (sectionsEquiv (Opens.comap ⟨g ∘ f, (hg.comp hf).continuous⟩ U.unop)).injective <| by
      refine (sectionsEquiv_comap (hg.comp hf) (hJ'.comp hJ) U.unop s).trans ?_
      -- the direct image of a morphism over `U` is the morphism over `g⁻¹(U)`, by definition
      refine Eq.trans ?_ (sectionsEquiv_comap hf hJ (Opens.comap ⟨g, hg.continuous⟩ U.unop) _).symm
      refine Eq.trans ?_ (congrArg _ (sectionsEquiv_comap hg hJ' U.unop s).symm)
      exact LinearMap.congr_fun (mpullbackType_comp (hf.restrictPreimage _)
        (hJ.restrictPreimage _) (hg.restrictPreimage U.unop)
        (hJ'.restrictPreimage U.unop) p q) (sectionsEquiv U.unop s)

/-- On global sections, the morphism `TauCeti.typeFormsSheaf.comap` is the pullback of forms
along `f`. -/
theorem globalSectionsEquiv_comap (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f)
    (s : (typeFormsSheaf E' M' F p q).obj.obj (op ⊤)) :
    globalSectionsEquiv E M F p q ((comap hf hJ p q).hom.app (op ⊤) s) =
      mpullbackType hf hJ p q (globalSectionsEquiv E' M' F p q s) := by
  obtain ⟨φ, rfl⟩ := (globalSectionsEquiv E' M' F p q).symm.surjective s
  rw [LinearEquiv.apply_symm_apply]
  refine ((LinearEquiv.symm_apply_eq _).1 <| (sectionsEquiv ⊤).injective ?_).symm
  refine (sectionsEquiv_globalSectionsEquiv_symm _).trans ?_
  -- the preimage of `⊤` is `⊤`, so the sections of the direct image over `⊤` are the sections over
  -- `⊤`, both by definition
  refine Eq.trans ?_ (sectionsEquiv_comap hf hJ ⊤ _).symm
  refine Eq.trans ?_ (congrArg _ (sectionsEquiv_globalSectionsEquiv_symm φ).symm)
  exact mpullbackType_mpullbackType_of_comp_eq (by rfl) _ _ _ _ _ _ _ _ p q φ

end typeFormsSheaf

/-! ### The Dolbeault complex of sheaves -/

namespace dolbeaultSheafComplex

/-- Pullback along a holomorphic map `f : M → M'` on the terms of degree `q` of the Dolbeault
complexes of sheaves. -/
def comapX (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ) :
    (dolbeaultSheafComplex E' M' F p).X q ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{max u v w} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        ((dolbeaultSheafComplex E M F p).X q) :=
  (dolbeaultSheafComplexXIso p q).hom ≫ typeFormsSheaf.comap hf hJ p q ≫
    (TopCat.Sheaf.pushforward (ModuleCat.{max u v w} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩)).map
      (dolbeaultSheafComplexXIso p q).inv

/-- Under the identification of the terms with the sheaves of forms of type `(p,q)`,
`TauCeti.dolbeaultSheafComplex.comapX` is `TauCeti.typeFormsSheaf.comap`. -/
theorem comapX_def (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ) :
    comapX (F := F) hf hJ p q =
      (dolbeaultSheafComplexXIso p q).hom ≫ typeFormsSheaf.comap hf hJ p q ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{max u v w} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩)).map
          (dolbeaultSheafComplexXIso p q).inv :=
  (rfl)

/-- The pullbacks along a holomorphic map commute with the differentials of the Dolbeault complexes
of sheaves. -/
@[reassoc]
theorem d_comp_comapX (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ) :
    (dolbeaultSheafComplex E' M' F p).d q (q + 1) ≫ comapX hf hJ p (q + 1) =
      comapX hf hJ p q ≫ (TopCat.Sheaf.pushforward (ModuleCat.{max u v w} ℂ)
        (TopCat.ofHom ⟨f, hf.continuous⟩)).map ((dolbeaultSheafComplex E M F p).d q (q + 1)) := by
  have h : (dolbeaultSheafComplexXIso p q).inv ≫ (dolbeaultSheafComplex E M F p).d q (q + 1) =
      typeFormsSheaf.delBar E M F p q ≫ (dolbeaultSheafComplexXIso p (q + 1)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, dolbeaultSheafComplex_d]
  simp only [comapX_def, Category.assoc, ← Functor.map_comp, h]
  rw [dolbeaultSheafComplex_d_assoc, typeFormsSheaf.delBar_comp_comap_assoc, Functor.map_comp]

/-- On global sections, `TauCeti.dolbeaultSheafComplex.comapX` is the pullback of forms along
`f`. -/
theorem globalSectionsEquiv_comapX (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (s : ((dolbeaultSheafComplex E' M' F p).X q).obj.obj (op ⊤)) :
    globalSectionsEquiv (E := E) (M := M) (F := F) p q ((comapX hf hJ p q).hom.app (op ⊤) s) =
      mpullbackType hf hJ p q (globalSectionsEquiv (E := E') (M := M') p q s) := by
  rw [globalSectionsEquiv_apply p q s]
  refine (globalSectionsEquiv_apply p q _).trans ?_
  refine Eq.trans ?_ (typeFormsSheaf.globalSectionsEquiv_comap hf hJ _)
  refine congrArg (typeFormsSheaf.globalSectionsEquiv E M F p q) ?_
  rw [comapX_def]
  -- a composite of morphisms of sheaves is evaluated on sections one factor at a time, and a direct
  -- image over `⊤` is the morphism over `⊤`, both by definition
  exact congr(($((dolbeaultSheafComplexXIso (E := E) (M := M) (F := F) p q).inv_hom_id)).hom.app
    (op ⊤) ((typeFormsSheaf.comap hf hJ p q).hom.app (op ⊤)
      ((dolbeaultSheafComplexXIso p q).hom.hom.app (op ⊤) s)))

end dolbeaultSheafComplex

/-! ### The kernel of `∂bar` on forms of type `(p,0)` -/

namespace Dolbeault

/-- Pullback of `∂bar`-closed forms of type `(p,0)` along a holomorphic map `f : M → M'`, as a
morphism from the kernel of `∂bar` on `M'` to the direct image of the kernel of `∂bar` on `M`. -/
def kernelDelBarComap (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p : ℕ) :
    Limits.kernel (typeFormsSheaf.delBar E' M' F p 0) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{max u v w} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        (Limits.kernel (typeFormsSheaf.delBar E M F p 0)) :=
  Limits.kernel.map _ _ (typeFormsSheaf.comap hf hJ p 0) (typeFormsSheaf.comap hf hJ p 1)
      (typeFormsSheaf.delBar_comp_comap hf hJ p 0) ≫
    (Limits.PreservesKernel.iso _ _).inv

/-- The morphism `TauCeti.Dolbeault.kernelDelBarComap` is the restriction of the pullback of forms
of type `(p,0)` to the kernels of `∂bar`. -/
@[reassoc (attr := simp)]
theorem kernelDelBarComap_comp_map_ι (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p : ℕ) :
    kernelDelBarComap hf hJ p ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{max u v w} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩)).map
          (Limits.kernel.ι (typeFormsSheaf.delBar E M F p 0)) =
      Limits.kernel.ι (typeFormsSheaf.delBar E' M' F p 0) ≫ typeFormsSheaf.comap hf hJ p 0 := by
  rw [kernelDelBarComap, Category.assoc, Limits.PreservesKernel.iso_inv_ι, Limits.kernel.lift_ι]

/-- Pullback along the identity is the identity. The direct image along the identity of `M` is the
sheaf itself, by definition. -/
@[simp]
theorem kernelDelBarComap_id (p : ℕ) :
    kernelDelBarComap (F := F) contMDiff_id (isPseudoholomorphic_id (ofComplexManifold E M)) p =
      𝟙 (Limits.kernel (typeFormsSheaf.delBar E M F p 0)) :=
  (cancel_mono (Limits.kernel.ι (typeFormsSheaf.delBar E M F p 0))).1 <|
    (kernelDelBarComap_comp_map_ι _ _ p).trans <|
      (congrArg (Limits.kernel.ι (typeFormsSheaf.delBar E M F p 0) ≫ ·)
        (typeFormsSheaf.comap_id p 0)).trans <|
        (Category.comp_id _).trans (Category.id_comp _).symm

/-- Pullback along `g ∘ f` is pullback along `g`, followed by the direct image along `g` of pullback
along `f`. The direct image along `g ∘ f` is the direct image along `g` of that along `f`, by
definition. -/
theorem kernelDelBarComap_comp {E'' : Type v} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
    {M'' : Type u} [TopologicalSpace M''] [ChartedSpace E'' M''] [IsManifold 𝓘(ℂ, E'') ∞ M'']
    {g : M' → M''} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f)
    (hg : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E'') ∞ g)
    (hJ' : IsPseudoholomorphic (ofComplexManifold E' M') (ofComplexManifold E'' M'') g) (p : ℕ) :
    kernelDelBarComap (F := F) (hg.comp hf) (hJ'.comp hJ) p = kernelDelBarComap hg hJ' p ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{max u v w} ℂ) (TopCat.ofHom ⟨g, hg.continuous⟩)).map
        (kernelDelBarComap hf hJ p) := by
  let Q := TopCat.Sheaf.pushforward (ModuleCat.{max u v w} ℂ) (TopCat.ofHom ⟨g, hg.continuous⟩)
  refine (cancel_mono ((TopCat.Sheaf.pushforward (ModuleCat.{max u v w} ℂ)
    (TopCat.ofHom ⟨g ∘ f, (hg.comp hf).continuous⟩)).map
      (Limits.kernel.ι (typeFormsSheaf.delBar E M F p 0)))).1 ?_
  refine (kernelDelBarComap_comp_map_ι (hg.comp hf) (hJ'.comp hJ) p).trans ?_
  refine (congrArg (Limits.kernel.ι (typeFormsSheaf.delBar E'' M'' F p 0) ≫ ·)
    (typeFormsSheaf.comap_comp hf hJ hg hJ' p 0)).trans ?_
  refine (kernelDelBarComap_comp_map_ι_assoc hg hJ' p _).symm.trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (kernelDelBarComap hg hJ' p ≫ ·) <| (Q.map_comp _ _).symm.trans <|
    (congrArg Q.map (kernelDelBarComap_comp_map_ι hf hJ p).symm).trans (Q.map_comp _ _)

end Dolbeault

end Comap

/-! ### Holomorphic functions -/

section Holomorphic

variable {E E' : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] {M M' : Type (max u v)}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M'] {f : M → M'}

namespace typeFormsSheaf

/-- Let `g : V → U` be a holomorphic map between open subsets of complex manifolds. The pullback
along `g` of a holomorphic function `s` on `U`, seen as a form of type `(0,0)`, is the form of the
holomorphic function `s ∘ g`. -/
theorem mpullbackType_holomorphicInclusion {U : Opens M'} {V : Opens M} {g : V → U}
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ g)
    (hJ : IsPseudoholomorphic (ofComplexManifold E V) (ofComplexManifold E' U) g)
    (s : (holomorphicStructureSheafModules 𝓘(ℂ, E') M').obj.obj (op U))
    (t : (holomorphicStructureSheafModules 𝓘(ℂ, E) M).obj.obj (op V)) (h : ∀ x, t x = s (g x)) :
    mpullbackType hg hJ 0 0
        (sectionsEquiv U ((holomorphicInclusion.{u, v} E' M').hom.app (op U) s)) =
      sectionsEquiv (E := E) (F := ℂ) (p := 0) (q := 0) V
        ((holomorphicInclusion.{u, v} E M).hom.app (op V) t) := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [sectionsEquiv_holomorphicInclusion, coe_mpullbackType, SmoothForm.coe_mpullback,
    sectionsEquiv_holomorphicInclusion, mpullback_ofFunction]
  exact congrArg (RoughForm.ofFunction 𝓘(ℝ, E)) (funext fun x ↦ (h x).symm)

/-- **Compatibility with holomorphic functions.** The pullback of forms of type `(0,0)` along a
holomorphic map `f` extends the map `𝒪_M' ⟶ f_* 𝒪_M` given by composition with `f`. -/
theorem holomorphicInclusion_comp_comap (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ω f) :
    holomorphicInclusion.{u, v} E' M' ≫ comap.{max u v, v, 0} (f := f) (by
          simpa only [modelWithCornersSelf_restrictScalars] using
            (hf.restrictScalars ℝ).of_le le_top)
        (isPseudoholomorphic_ofComplexManifold_iff.2 (hf.mdifferentiable (by simp))) 0 0 =
      holomorphicStructureSheafModules.sheafHomOfContMDiff hf ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{max u v} ℂ) (TopCat.ofHom ⟨f, hf.continuous⟩)).map
          (holomorphicInclusion.{u, v} E M) := by
  have hfr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := by
    simpa only [modelWithCornersSelf_restrictScalars] using (hf.restrictScalars ℝ).of_le le_top
  have hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f :=
    isPseudoholomorphic_ofComplexManifold_iff.2 (hf.mdifferentiable (by simp))
  refine Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  refine (sectionsEquiv.{max u v, v, 0} (Opens.comap ⟨f, hf.continuous⟩ U.unop)).injective ?_
  refine (sectionsEquiv_comap.{max u v, v, 0} hfr hJ U.unop _).trans ?_
  -- the direct image of the inclusion over `U` is the inclusion over `f⁻¹(U)`, by definition
  refine mpullbackType_holomorphicInclusion.{u, v}
    (V := Opens.comap ⟨f, hf.continuous⟩ U.unop) _ _ s
    ((holomorphicStructureSheafModules.sheafHomOfContMDiff hf).hom.app U s) fun x ↦ ?_
  rw [holomorphicStructureSheafModules.sheafHomOfContMDiff_hom,
    holomorphicStructureSheafModules.homOfContMDiff_app]
  exact holomorphicStructureSheafModules.precompLinearMap_apply 𝓘(ℂ, E) M f hf U s x

end typeFormsSheaf

end Holomorphic

end TauCeti
