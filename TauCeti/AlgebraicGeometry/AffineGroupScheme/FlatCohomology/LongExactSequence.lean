/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.FlatCohomology
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import TauCeti.CategoryTheory.Sites.ShortExact

/-!
# Short exact sequences of coefficients and the long exact sequence of flat cohomology

Let `R` be a commutative ring and let `f : G' ⟶ G` and `g : G ⟶ G''` be homomorphisms of
commutative finite locally free group schemes over `R`. This file shows that such a sequence
gives a short exact sequence of fppf coefficient sheaves under the expected hypotheses, and
constructs the resulting long exact sequence of flat cohomology groups `Hⁿ_fppf(A, -)`.

* **Short exactness.** Suppose that `G'(A)` is the kernel of `G(A) → G''(A)` for every
  `R`-algebra `A`, and that `g` is faithfully flat, meaning that its coordinate Hopf algebra map
  `H_{G''} → H_G` is faithfully flat. Then `0 → G' → G → G'' → 0` is a short exact sequence of
  fppf sheaves. The kernel is computed sectionwise, since limits of sheaves are; the
  epimorphism is only fppf local: a point `H_{G''} → A` extends along `H_{G''} → H_G` after the
  faithfully flat, finitely presented base change `A → A ⊗_{H_{G''}} H_G`
  (`AlgHom.exists_faithfullyFlat_lift`), which is a single fppf covering.
* **The long exact sequence.** A short exact sequence of coefficient sheaves has an extension
  class, and postcomposition with it is the connecting homomorphism
  `Hⁿ_fppf(A, G'') → Hⁿ⁺¹_fppf(A, G')`, natural in `A`. Exactness of the long sequence at each of
  its three kinds of terms is the covariant exact sequence of `Ext` groups. In degree zero, the
  sequence begins with `0 → G'(A) → G(A) → G''(A) → H¹_fppf(A, G')`.

## Main declarations

* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.isLocallySurjective_coefficientSheafMap`:
  a faithfully flat homomorphism induces a locally surjective morphism of coefficient sheaves;
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.isLimitCoefficientSheafMapKernelFork`:
  kernels of coefficient sheaves are computed on points;
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.coefficientShortComplex` and
  `coefficientShortComplex_shortExact`: the short exact sequence of coefficient sheaves;
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.flatCohomologyδ`: the connecting
  homomorphism, with `exact_flatCohomologyMap`, `exact_flatCohomologyMap_flatCohomologyδ` and
  `exact_flatCohomologyδ_flatCohomologyMap` the exactness of the long exact sequence;
* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.flatCohomologyMap_zero_app_injective` and
  `exact_pointsAddMap_flatCohomologyδ`: the beginning of the long exact sequence in degree zero.

## References

* K. Česnavičius and P. Scholze, *Purity for flat cohomology*, Ann. of Math. 199 (2024),
  §5.2.5.
* J. S. Milne, *Étale cohomology*, Chapter II, §2 and Chapter III, §1.
-/

public section

open CategoryTheory Limits Opposite WithConv

universe w u

namespace TauCeti

namespace FiniteLocallyFreeCommAffineGroupSchemeCat

variable {R : Type u} [CommRing R]
  {G' G G'' : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)}

section CoefficientSheaf

/-- If the composite `G'(A) → G(A) → G''(A)` vanishes for every `A`, then so does the composite of
the induced morphisms of coefficient sheaves. -/
theorem coefficientSheafMap_comp_coefficientSheafMap_eq_zero {f : G' ⟶ G} {g : G ⟶ G''}
    (w : pointsAddMap f ≫ pointsAddMap g = 0) :
    coefficientSheafMap f ≫ coefficientSheafMap g = 0 := by
  apply (sheafToPresheaf _ _).map_injective
  rw [Functor.map_comp, Functor.map_zero, ← cancel_mono (coefficientSheafIso G'').hom, zero_comp,
    ObjectProperty.ι_map, ObjectProperty.ι_map, Category.assoc,
    coefficientSheafMap_hom_comp_coefficientSheafIso_hom,
    coefficientSheafMap_hom_comp_coefficientSheafIso_hom_assoc, ← Functor.whiskerLeft_comp,
    ← Functor.whiskerRight_comp, w, Functor.whiskerRight_zero]
  ext : 2
  simp

/-- The sections of the coefficient sheaf over `Spec A` are the points `G(A)`. -/
private noncomputable def sectionsAddEquiv
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) (A : CommAlgCat.{u} R) :
    (coefficientSheaf G).obj.obj (op (op A)) ≃+ (pointsAddFunctor G).obj A :=
  ((coefficientSheafIso G).app (op (op A))).addCommGroupIsoToAddEquiv.trans AddEquiv.ulift

private lemma sectionsAddEquiv_coefficientSheafMap (g : G ⟶ G'') (A : CommAlgCat.{u} R)
    (s : (coefficientSheaf G).obj.obj (op (op A))) :
    sectionsAddEquiv G'' A ((coefficientSheafMap g).hom.app (op (op A)) s) =
      (pointsAddMap g).app A (sectionsAddEquiv G A s) :=
  congrArg ULift.down (coefficientSheafIso_hom_app_coefficientSheafMap g A s)

private lemma sectionsAddEquiv_map {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (s : (coefficientSheaf G).obj.obj (op (op A))) :
    sectionsAddEquiv G B ((coefficientSheaf G).obj.map φ.op.op s) =
      (pointsAddFunctor G).map φ (sectionsAddEquiv G A s) :=
  congrArg ULift.down (NatTrans.naturality_apply (coefficientSheafIso G).hom φ.op.op s)

/-- **A faithfully flat homomorphism is an epimorphism of fppf sheaves.** If the coordinate Hopf
algebra map `H_{G''} → H_G` of `g : G ⟶ G''` is faithfully flat, then every point of `G''` lifts
to a point of `G` fppf locally, so the induced morphism of coefficient sheaves is locally
surjective. -/
theorem isLocallySurjective_coefficientSheafMap (g : G ⟶ G'')
    (hg : ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).rightOp.inverse.map g.op).hom.hom.toAlgHom.toRingHom.FaithfullyFlat) :
    Sheaf.IsLocallySurjective (coefficientSheafMap g) := by
  set φH :=
    ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).rightOp.inverse.map g.op).hom.hom.toAlgHom
  -- The coordinate map is finitely presented, since both coordinate algebras are finite
  -- projective, hence finitely presented, over `R`.
  have hfp : φH.toRingHom.FinitePresentation := by
    have := Module.finitePresentation_of_projective R (coordinateHopfAlgebra R G)
    refine RingHom.FinitePresentation.of_comp_finiteType
      (algebraMap R (coordinateHopfAlgebra R G'')) ?_
      (RingHom.finiteType_algebraMap.2 inferInstance)
    convert RingHom.finitePresentation_algebraMap.2
      (inferInstance : Algebra.FinitePresentation R (coordinateHopfAlgebra R G))
    exact φH.comp_algebraMap
  constructor
  rintro ⟨A⟩ s
  obtain ⟨A', φ, z, hφ, hφfp, hz⟩ :=
    φH.exists_faithfullyFlat_lift hg hfp (Additive.toMul (sectionsAddEquiv G'' A s)).ofConv
  refine (CommAlgCat.fppfTopology R).superset_covering ?_
    (CommAlgCat.generate_singleton_op_mem_fppfTopology φ hφ hφfp)
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  obtain ⟨t, ht⟩ := (sectionsAddEquiv G A').surjective (Additive.ofMul (toConv z))
  refine ⟨t, (sectionsAddEquiv G'' A').injective ?_⟩
  rw [sectionsAddEquiv_coefficientSheafMap, sectionsAddEquiv_map, ht]
  apply Additive.toMul.injective
  apply WithConv.ofConv_injective
  ext h
  exact (pointsAddMap_app_apply g _ h).trans
    ((AlgHom.congr_fun hz h).trans (pointsAddFunctor_map_apply φ _ h).symm)

/-- **Kernels of coefficient sheaves are computed on points.** If for every `A` the map
`G'(A) → G(A)` is injective with image the kernel of `G(A) → G''(A)`, then the induced morphism of
coefficient sheaves `coefficientSheafMap f` is a kernel of `coefficientSheafMap g`. -/
noncomputable def isLimitCoefficientSheafMapKernelFork {f : G' ⟶ G} {g : G ⟶ G''}
    (w : pointsAddMap f ≫ pointsAddMap g = 0)
    (hf : ∀ A, Function.Injective ((pointsAddMap f).app A))
    (hfg : ∀ A x, (pointsAddMap g).app A x = 0 → ∃ y, (pointsAddMap f).app A y = x) :
    IsLimit (KernelFork.ofι (coefficientSheafMap f)
      (coefficientSheafMap_comp_coefficientSheafMap_eq_zero w)) := by
  refine isLimitOfReflects (sheafToPresheaf _ _) <| (KernelFork.isLimitMapConeEquiv _ _).symm <|
    evaluationJointlyReflectsLimits _ fun ⟨⟨A⟩⟩ ↦ (KernelFork.isLimitMapConeEquiv _ _).symm ?_
  let S := ShortComplex.mk ((coefficientSheafMap f).hom.app (op (op A)))
    ((coefficientSheafMap g).hom.app (op (op A)))
    (by rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom,
      coefficientSheafMap_comp_coefficientSheafMap_eq_zero w]; rfl)
  have : Mono S.f := (AddCommGrpCat.mono_iff_injective _).2 fun s t hst ↦
    (sectionsAddEquiv G' A).injective <| hf A <| by
      rw [← sectionsAddEquiv_coefficientSheafMap, ← sectionsAddEquiv_coefficientSheafMap]
      exact congrArg _ hst
  refine ShortComplex.Exact.fIsKernel (S := S) ((ShortComplex.ab_exact_iff S).2 fun s hs ↦ ?_)
  obtain ⟨y, hy⟩ := hfg A (sectionsAddEquiv G A s) <| by
    rw [← sectionsAddEquiv_coefficientSheafMap]
    exact (congrArg _ hs).trans (map_zero _)
  obtain ⟨t, rfl⟩ := (sectionsAddEquiv G' A).surjective y
  refine ⟨t, (sectionsAddEquiv G A).injective ?_⟩
  rw [← hy, ← sectionsAddEquiv_coefficientSheafMap]

/-- The complex `0 → G' → G → G'' → 0` of coefficient sheaves induced by homomorphisms
`f : G' ⟶ G` and `g : G ⟶ G''` whose composite vanishes on points.

It is an abbreviation, so that its objects and maps are reducibly the coefficient sheaves and the
morphisms `coefficientSheafMap f` and `coefficientSheafMap g`. -/
noncomputable abbrev coefficientShortComplex {f : G' ⟶ G} {g : G ⟶ G''}
    (w : pointsAddMap f ≫ pointsAddMap g = 0) :
    ShortComplex (Sheaf (CommAlgCat.fppfTopology R) AddCommGrpCat.{u + 1}) :=
  ShortComplex.mk (coefficientSheafMap f) (coefficientSheafMap g)
    (coefficientSheafMap_comp_coefficientSheafMap_eq_zero w)

/-- **Short exact sequences of coefficient sheaves.** Let `f : G' ⟶ G` and `g : G ⟶ G''` be
homomorphisms of commutative finite locally free `R`-groups such that `G'(A)` is the kernel of
`G(A) → G''(A)` for every `A`, and such that `g` is faithfully flat, that is, its coordinate Hopf
algebra map `H_{G''} → H_G` is faithfully flat. Then `0 → G' → G → G'' → 0` is a short exact
sequence of fppf sheaves. Exactness holds for sheaves, not for sections: a point of `G''` lifts to
`G` only fppf locally. -/
theorem coefficientShortComplex_shortExact {f : G' ⟶ G} {g : G ⟶ G''}
    (w : pointsAddMap f ≫ pointsAddMap g = 0)
    (hf : ∀ A, Function.Injective ((pointsAddMap f).app A))
    (hfg : ∀ A x, (pointsAddMap g).app A x = 0 → ∃ y, (pointsAddMap f).app A y = x)
    (hg : ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).rightOp.inverse.map g.op).hom.hom.toAlgHom.toRingHom.FaithfullyFlat) :
    (coefficientShortComplex w).ShortExact :=
  have : Sheaf.IsLocallySurjective (coefficientShortComplex w).g :=
    isLocallySurjective_coefficientSheafMap g hg
  ShortComplex.shortExact_of_isLocallySurjective (isLimitCoefficientSheafMapKernelFork w hf hfg)

end CoefficientSheaf

/-! ### The long exact sequence -/

section LongExactSequence

open TauCeti.CategoryTheory

variable [HasExt.{w} (Sheaf (CommAlgCat.fppfTopology R) AddCommGrpCat.{u + 1})]

/-- **The long exact sequence begins with an injection.** If the morphism of coefficient sheaves
induced by `f` is a monomorphism, for instance when it is the first map of a short exact
sequence, then `H⁰_fppf(A, G') → H⁰_fppf(A, G)` is injective. -/
theorem flatCohomologyMap_zero_app_injective (f : G' ⟶ G) [Mono (coefficientSheafMap f)]
    (A : CommAlgCat.{u} R) : Function.Injective ((flatCohomologyMap f 0).app A) := by
  intro x y hxy
  rw [flatCohomologyMap_app_apply, flatCohomologyMap_app_apply] at hxy
  exact Abelian.Ext.postcomp_mk₀_injective_of_mono _ _ hxy

variable {f : G' ⟶ G} {g : G ⟶ G''} {w : pointsAddMap f ≫ pointsAddMap g = 0}
  (hS : (coefficientShortComplex w).ShortExact)

/-- The component at `A` of `flatCohomologyδ`. -/
private noncomputable def flatCohomologyδApp (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (A : CommAlgCat.{u} R) :
    (flatCohomology G'' n₀).obj A ⟶ (flatCohomology G' n₁).obj A :=
  AddCommGrpCat.ofHom (hS.extClass.postcomp
    ((uliftFreeYonedaSheafFunctor.{u + 1} (CommAlgCat.fppfTopology R)).obj (op A)) h)

private lemma flatCohomologyδApp_apply (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (A : CommAlgCat.{u} R)
    (x : (flatCohomology G'' n₀).obj A) :
    flatCohomologyδApp hS n₀ n₁ h A x = x.comp hS.extClass h :=
  (rfl)

/-- The **connecting homomorphism** `Hⁿ_fppf(A, G'') → Hⁿ⁺¹_fppf(A, G')` of a short exact sequence
`0 → G' → G → G'' → 0` of coefficient sheaves, natural in `A`: postcomposition with the extension
class of the sequence. -/
noncomputable def flatCohomologyδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    flatCohomology G'' n₀ ⟶ flatCohomology G' n₁ where
  app := flatCohomologyδApp hS n₀ n₁ h
  naturality A B φ := by
    refine AddCommGrpCat.ext fun x ↦ ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, flatCohomologyδApp_apply,
      flatCohomology_map_apply, flatCohomology_map_apply, flatCohomologyδApp_apply]
    exact Abelian.Ext.comp_assoc _ _ _ (zero_add n₀) h (by lia)

/-- The connecting homomorphism postcomposes with the extension class. -/
lemma flatCohomologyδ_app_apply (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (A : CommAlgCat.{u} R)
    (x : (flatCohomology G'' n₀).obj A) :
    (flatCohomologyδ hS n₀ n₁ h).app A x = x.comp hS.extClass h :=
  flatCohomologyδApp_apply hS n₀ n₁ h A x

include hS in
/-- **Exactness at `Hⁿ_fppf(A, G)`**: the sequence
`Hⁿ_fppf(A, G') → Hⁿ_fppf(A, G) → Hⁿ_fppf(A, G'')` is exact. -/
theorem exact_flatCohomologyMap (n : ℕ) (A : CommAlgCat.{u} R) :
    Function.Exact ((flatCohomologyMap f n).app A) ((flatCohomologyMap g n).app A) := by
  intro y
  rw [flatCohomologyMap_app_apply]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS y hy
    exact ⟨x, (flatCohomologyMap_app_apply f n A x).trans hx⟩
  · rintro ⟨x, rfl⟩
    rw [flatCohomologyMap_app_apply]
    have key (x : Abelian.Ext ((uliftFreeYonedaSheafFunctor.{u + 1}
        (CommAlgCat.fppfTopology R)).obj (op A)) (coefficientSheaf G') n) :
        (x.comp (Abelian.Ext.mk₀ (coefficientSheafMap f)) (add_zero n)).comp
          (Abelian.Ext.mk₀ (coefficientSheafMap g)) (add_zero n) = 0 := by
      rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
        coefficientSheafMap_comp_coefficientSheafMap_eq_zero w, Abelian.Ext.mk₀_zero,
        Abelian.Ext.comp_zero]
    exact key x

/-- **Exactness at `Hⁿ_fppf(A, G'')`**: the sequence
`Hⁿ_fppf(A, G) → Hⁿ_fppf(A, G'') → Hⁿ⁺¹_fppf(A, G')` is exact. -/
theorem exact_flatCohomologyMap_flatCohomologyδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (A : CommAlgCat.{u} R) :
    Function.Exact ((flatCohomologyMap g n₀).app A) ((flatCohomologyδ hS n₀ n₁ h).app A) := by
  intro y
  rw [flatCohomologyδ_app_apply]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS y h hy
    exact ⟨x, (flatCohomologyMap_app_apply g n₀ A x).trans hx⟩
  · rintro ⟨x, rfl⟩
    rw [flatCohomologyMap_app_apply]
    have key (x : Abelian.Ext ((uliftFreeYonedaSheafFunctor.{u + 1}
        (CommAlgCat.fppfTopology R)).obj (op A)) (coefficientSheaf G) n₀) :
        (x.comp (Abelian.Ext.mk₀ (coefficientSheafMap g)) (add_zero n₀)).comp
          hS.extClass h = 0 := by
      rw [Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Abelian.Ext.comp_zero]
    exact key x

/-- **Exactness at `Hⁿ⁺¹_fppf(A, G')`**: the sequence
`Hⁿ_fppf(A, G'') → Hⁿ⁺¹_fppf(A, G') → Hⁿ⁺¹_fppf(A, G)` is exact. -/
theorem exact_flatCohomologyδ_flatCohomologyMap (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁)
    (A : CommAlgCat.{u} R) :
    Function.Exact ((flatCohomologyδ hS n₀ n₁ h).app A) ((flatCohomologyMap f n₁).app A) := by
  intro y
  rw [flatCohomologyMap_app_apply]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS y hy h
    exact ⟨x, (flatCohomologyδ_app_apply hS n₀ n₁ h A x).trans hx⟩
  · rintro ⟨x, rfl⟩
    rw [flatCohomologyδ_app_apply]
    have key (x : Abelian.Ext ((uliftFreeYonedaSheafFunctor.{u + 1}
        (CommAlgCat.fppfTopology R)).obj (op A)) (coefficientSheaf G'') n₀) :
        (x.comp hS.extClass h).comp (Abelian.Ext.mk₀ (coefficientSheafMap f))
          (add_zero n₁) = 0 := by
      rw [Abelian.Ext.comp_assoc_of_third_deg_zero, hS.extClass_comp, Abelian.Ext.comp_zero]
    exact key x

/-- **The degree-zero part of the long exact sequence, on points.** The sequence
`G(A) → G''(A) → H¹_fppf(A, G')` is exact, where the second map is the connecting homomorphism
read on points through `flatCohomologyZeroAddEquiv`: a point of `G''` comes from `G` exactly when
the class of the `G'`-torsor of its local lifts vanishes. -/
theorem exact_pointsAddMap_flatCohomologyδ (A : CommAlgCat.{u} R) :
    Function.Exact ((pointsAddMap g).app A) fun y ↦
      (flatCohomologyδ hS 0 1 rfl).app A ((flatCohomologyZeroAddEquiv G'' A).symm ⟨y⟩) := by
  intro y
  refine (exact_flatCohomologyMap_flatCohomologyδ hS 0 1 rfl A _).trans ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    refine ⟨(flatCohomologyZeroAddEquiv G A x).down, ?_⟩
    have := congrArg ULift.down ((flatCohomologyZeroAddEquiv_flatCohomologyMap g A x).symm.trans
      (congrArg (flatCohomologyZeroAddEquiv G'' A) hx))
    rwa [AddEquiv.apply_symm_apply] at this
  · rintro ⟨p, rfl⟩
    refine ⟨(flatCohomologyZeroAddEquiv G A).symm ⟨p⟩,
      (flatCohomologyZeroAddEquiv G'' A).injective ?_⟩
    rw [flatCohomologyZeroAddEquiv_flatCohomologyMap, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply]

end LongExactSequence

end FiniteLocallyFreeCommAffineGroupSchemeCat

end TauCeti
