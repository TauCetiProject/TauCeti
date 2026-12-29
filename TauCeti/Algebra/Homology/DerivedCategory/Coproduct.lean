/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Limits
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import TauCeti.Algebra.Homology.Homotopy
public import TauCeti.Algebra.Homology.HomotopyCategory.Coproduct
public import TauCeti.Algebra.Homology.ShortComplex.Colimit

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Localization.Coproducts
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.MorphismProperty.Limits
import TauCeti.CategoryTheory.Limits.Shapes.Products
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans
import TauCeti.CategoryTheory.Triangulated.CoproductTriangle

/-!
# Coproducts in the derived category

For exact coproducts in an abelian category `C`, homology preserves coproducts in the
homotopy category. Quasi-isomorphisms are therefore stable under coproducts. The calculus of
right fractions gives coproducts in the derived category and shows that localization preserves
them. Thus the homology functors on the derived category also preserve coproducts.

If `C` has K-injective resolutions, the reflective embedding into the homotopy category
gives coproducts independently of exactness. In this case the coproducts of `C` are exact
(`TauCeti.HasKInjectiveResolutions.hasExactColimitsOfShape_discrete`): for monomorphisms
`Xⱼ ⟶ Yⱼ` with cokernels `Zⱼ`, the coproduct of the distinguished triangles
`Xⱼ ⟶ Yⱼ ⟶ Zⱼ ⟶ Xⱼ⟦1⟧` is distinguished, and its third object `∐ Zⱼ` has no homology in degree
`-1`. Hence the homology functors `DerivedCategory.homologyFunctor C n` preserve coproducts as well.

Further, let `N` be an object of the derived category and `(Xᵢ)` a family of objects of `C` with a
coproduct `∐ Xᵢ`. If every map from each `Xᵢ` placed in degree `n` to `N` vanishes, then so does
every map from `∐ Xᵢ` placed in degree `n`
(`DerivedCategory.singleFunctor_hom_eq_zero_of_isColimit`). No exactness of coproducts in `C` is
assumed. Represent `N` by a K-injective complex `L`. Maps from `X` placed in degree `n` to `L` in
the derived category are homotopy classes of chain maps, that is, maps `X ⟶ Lⁿ` killed by the
differential, modulo those factoring through the differential `Lⁿ⁻¹ ⟶ Lⁿ`
(`CochainComplex.nonempty_homotopy_zero_iff_of_single`). A factorization through the differential
can be chosen on each summand and glued along the coproduct.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory MorphismProperty

universe w' w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

namespace DerivedCategory

section

variable [TauCeti.HasKInjectiveResolutions C] {J : Type w'} [HasColimitsOfShape (Discrete J) C]

/-- The derived category of an abelian category with K-injective resolutions has the coproducts
which exist in the abelian category: it is a reflective subcategory of the homotopy category. -/
local instance hasKInjectiveCoproducts : HasColimitsOfShape (Discrete J) (DerivedCategory C) :=
  have : Reflective (TauCeti.kInjectiveReplacement C) :=
    { L := Qh, adj := TauCeti.kInjectiveReplacementAdjunction C }
  hasColimitsOfShape_of_reflective (TauCeti.kInjectiveReplacement C)

/-- A coproduct in the derived category is represented by the degreewise coproduct of
complexes. -/
local instance preservesKInjectiveCoproducts :
    PreservesColimitsOfShape (Discrete J) (Q : CochainComplex C ℤ ⥤ DerivedCategory C) :=
  have := (TauCeti.kInjectiveReplacementAdjunction C).leftAdjoint_preservesColimits
  preservesColimitsOfShape_of_natIso (quotientCompQhIso C)

/-- Placing objects in degree `n` preserves coproducts. -/
local instance preservesKInjectiveSingle (n : ℤ) :
    PreservesColimitsOfShape (Discrete J) (singleFunctor C n) :=
  preservesColimitsOfShape_of_natIso (singleFunctorIsoCompQ C n).symm

omit [HasDerivedCategory.{w} C] in
variable (C J) in
/-- **Coproducts are exact in an abelian category with K-injective resolutions.** -/
theorem _root_.TauCeti.HasKInjectiveResolutions.hasExactColimitsOfShape_discrete :
    HasExactColimitsOfShape (Discrete J) C := by
  have := HasDerivedCategory.standard C
  suffices (colim (J := Discrete J) (C := C)).PreservesMonomorphisms from
    hasExactColimitsOfShape_of_preservesMono C (Discrete J)
  have : (monomorphisms C).IsStableUnderCoproductsOfShape J := by
    refine MorphismProperty.IsStableUnderCoproductsOfShape.mk (monomorphisms C) J ?_
    intro X Y _ _ f hf
    let S (j : J) := ShortComplex.cokernelSequence (f j)
    have hS (j : J) : (S j).ShortExact := by
      have : Mono (f j) := hf j
      exact TauCeti.cokernelSequence_shortExact (f j)
    -- The third object of the coproduct of the triangles is `∐ Zⱼ` placed in degree zero.
    let T := Pretriangulated.coproductTriangle fun j ↦ (hS j).singleTriangle
    have hT : T ∈ distTriang _ :=
      Pretriangulated.coproductTriangle_distinguished fun j ↦ (hS j).singleTriangle_distinguished
    have hZ : IsZero ((homologyFunctor C (-1)).obj T.obj₃) :=
      (isZero_homologyFunctor_obj_singleFunctor_obj _ (by decide)).of_iso
        ((homologyFunctor C (-1)).mapIso
          (asIso (sigmaComparison (singleFunctor C 0) fun j ↦ (S j).X₃)))
    have : Mono ((homologyFunctor C 0).map
        (Limits.Sigma.map fun j ↦ (singleFunctor C 0).map (f j))) :=
      (HomologySequence.mono_homologyMap_mor₁_iff T hT (-1) 0).2 (hZ.eq_of_src _ _)
    -- Its first morphism is the coproduct map placed in degree zero.
    have h := TauCeti.sigmaComparison_map_sigmaMap (singleFunctor C 0) f
    have : Mono ((singleFunctor C 0 ⋙ homologyFunctor C 0).map (Limits.Sigma.map f)) := by
      rw [Functor.comp_map, ← (IsIso.inv_comp_eq _).2 h.symm, Functor.map_comp, Functor.map_comp]
      infer_instance
    have h' := NatIso.naturality_1 (singleFunctorCompHomologyFunctorIso C 0) (Limits.Sigma.map f)
    rw [Functor.id_map] at h'
    rw [← h']
    infer_instance
  refine ⟨fun {F G} f _ ↦ ?_⟩
  exact MorphismProperty.colimMap (W := monomorphisms C) f fun j ↦
    (NatTrans.mono_iff_mono_app f).1 ‹_› j

end

attribute [instance 100] TauCeti.HasKInjectiveResolutions.hasExactColimitsOfShape_discrete

section

variable {J : Type w'} [HasColimitsOfShape (Discrete J) C]
  [HasExactColimitsOfShape (Discrete J) C]

/-- Homology on the homotopy category preserves exact coproducts. -/
instance (n : ℤ) : PreservesColimitsOfShape (Discrete J)
    (HomotopyCategory.homologyFunctor C (.up ℤ) n) where
  preservesColimit {G} := by
    let H := HomotopyCategory.quotient C (.up ℤ)
    let K : Discrete J ⥤ CochainComplex C ℤ := Discrete.functor fun j ↦ H.objPreimage (G.obj ⟨j⟩)
    let e : K ⋙ H ≅ G := Discrete.natIso fun j ↦ H.objObjPreimageIso (G.obj j)
    have : PreservesColimitsOfShape (Discrete J)
        (H ⋙ HomotopyCategory.homologyFunctor C (.up ℤ) n) :=
      preservesColimitsOfShape_of_natIso (HomotopyCategory.homologyFunctorFactors C (.up ℤ) n).symm
    have : PreservesColimit (K ⋙ H) (HomotopyCategory.homologyFunctor C (.up ℤ) n) :=
      TauCeti.preservesColimit_comp_of_preservesColimit H _
    exact preservesColimit_of_iso_diagram _ e

/-- Exact coproducts preserve quasi-isomorphisms in the homotopy category. -/
instance : (HomotopyCategory.quasiIso C (.up ℤ)).IsStableUnderCoproductsOfShape J := by
  refine MorphismProperty.IsStableUnderCoproductsOfShape.mk _ J ?_
  intro X Y _ _ f hf n
  let H := HomotopyCategory.homologyFunctor C (.up ℤ) n
  have (j : J) : IsIso (H.map (f j)) := hf j n
  have h := TauCeti.sigmaComparison_map_sigmaMap H f
  rw [← (IsIso.inv_comp_eq _).2 h.symm]
  infer_instance

/-- The derived category has the exact coproducts of the abelian category. -/
instance : HasColimitsOfShape (Discrete J) (DerivedCategory C) :=
  Localization.hasCoproductsOfShape_of_hasRightCalculusOfFractions
    Qh (HomotopyCategory.quasiIso C (.up ℤ)) J

/-- Localization of the homotopy category preserves exact coproducts. -/
instance : PreservesColimitsOfShape (Discrete J)
    (Qh : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C) :=
  Localization.preservesCoproductsOfShape_of_hasRightCalculusOfFractions
    Qh (HomotopyCategory.quasiIso C (.up ℤ)) J

/-- Localization of complexes preserves exact coproducts. -/
instance : PreservesColimitsOfShape (Discrete J) (Q : CochainComplex C ℤ ⥤ DerivedCategory C) :=
  preservesColimitsOfShape_of_natIso (quotientCompQhIso C)

/-- Placing objects in degree `n` preserves exact coproducts. -/
instance (n : ℤ) : PreservesColimitsOfShape (Discrete J) (singleFunctor C n) :=
  preservesColimitsOfShape_of_natIso (singleFunctorIsoCompQ C n).symm

/-- The homology functors of the derived category preserve exact coproducts. -/
instance (n : ℤ) :
    PreservesColimitsOfShape (Discrete J) (homologyFunctor C n) where
  preservesColimit {G} := by
    -- represent the diagram by complexes, and compute its coproduct degreewise
    let K : Discrete J ⥤ CochainComplex C ℤ := Discrete.functor fun j ↦ Q.objPreimage (G.obj ⟨j⟩)
    let e : K ⋙ Q ≅ G := Discrete.natIso fun j ↦ Q.objObjPreimageIso (G.obj j)
    have : PreservesColimitsOfShape (Discrete J) (Q ⋙ homologyFunctor C n) :=
      preservesColimitsOfShape_of_natIso (homologyFunctorFactors C n).symm
    have : PreservesColimit (K ⋙ Q) (homologyFunctor C n) :=
      TauCeti.preservesColimit_comp_of_preservesColimit Q _
    exact preservesColimit_of_iso_diagram _ e

end

variable [TauCeti.HasKInjectiveResolutions C]

open CochainComplex in
/-- If every map from each `Xᵢ` placed in degree `n` to `N` vanishes, then so does every map from
their coproduct placed in degree `n`. -/
lemma singleFunctor_hom_eq_zero_of_isColimit {ι : Type*} {X : ι → C} {c : Cofan X}
    (hc : IsColimit c) {n : ℤ} {N : DerivedCategory C}
    (h : ∀ i (φ : (singleFunctor C n).obj (X i) ⟶ N), φ = 0)
    (φ : (singleFunctor C n).obj c.pt ⟶ N) : φ = 0 := by
  obtain ⟨L, i, _, _⟩ :=
    TauCeti.HasKInjectiveResolutions.exists_quasiIso_isKInjective (Q.objPreimage N)
  let e : N ≅ Q.obj L := (Q.objObjPreimageIso N).symm ≪≫ asIso (Q.map i)
  rw [← cancel_mono e.hom, zero_comp]
  obtain ⟨χ, hχ⟩ := IsKInjective.Q_map_surjective _ L (φ ≫ e.hom)
  rw [← hχ, IsKInjective.Q_map_eq_zero_iff,
    nonempty_homotopy_zero_iff_of_single L (sub_add_cancel n 1)]
  -- On each summand the composite vanishes, so its component factors through the differential.
  have (j : ι) : ∃ g : X j ⟶ L.X (n - 1), g ≫ L.d (n - 1) n =
      (HomologicalComplex.singleObjXSelf (.up ℤ) n (X j)).inv ≫
        ((HomologicalComplex.single C _ n).map (c.inj j) ≫ χ).f n := by
    rw [← nonempty_homotopy_zero_iff_of_single L (sub_add_cancel n 1),
      ← IsKInjective.Q_map_eq_zero_iff, Functor.map_comp, hχ, Q_map_single_map, ← Category.assoc]
    have := h j ((singleFunctor C n).map (c.inj j) ≫ φ)
    rw [this, zero_comp]
  choose g hg using this
  refine ⟨Cofan.IsColimit.desc hc g, Cofan.IsColimit.hom_ext hc _ _ fun j ↦ ?_⟩
  rw [Cofan.IsColimit.fac_assoc, hg]
  simp [HomologicalComplex.single_map_f_self]

end DerivedCategory
