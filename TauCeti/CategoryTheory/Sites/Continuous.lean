/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import TauCeti.CategoryTheory.Sites.Abelian.LocallySurjective
public import TauCeti.CategoryTheory.Sites.Linear

/-!
# Exactness properties of the pushforward along a continuous functor

Let `u : C ⥤ D` be a continuous functor from a site `(C, J)` to a site `(D, K)`. The pushforward
`u.sheafPushforwardContinuous A J K`, sending a sheaf `F` on `D` to `F ∘ u` on `C`, preserves zero
morphisms when `A` has them, is additive when `A` is preadditive, linear when `A` is linear, and
preserves limits of any shape `I` that `A` has (in particular finite limits and sequential limits),
since limits of sheaves are computed on the underlying presheaves.

When `u` is moreover cocontinuous (`u.IsCocontinuous J K`), precomposition with `u.op` preserves
locally surjective morphisms (`CategoryTheory.Presheaf.isLocallySurjective_whisker`), so
`u.sheafPushforwardContinuous` preserves local surjectivity, and hence preserves epimorphisms of
`Type w`-valued sheaves when `K` admits sheafification (`[HasSheafify K (Type w)]`), and of
`A`-valued sheaves under `[J.HasSheafCompose (forget A)]` and the standard hypotheses on `(D, K)`
and `A` identifying epimorphisms in `Sheaf K A` with locally surjective morphisms. On abelian
sheaves it then preserves finite colimits, so it is exact
(`CategoryTheory.Functor.preservesFiniteColimits_sheafPushforwardContinuous_addCommGrpCat`).

Pushforward along natural transformations of continuous functors is contravariant
(`CategoryTheory.Functor.sheafPushforwardContinuousNatTrans_comp`). For adjunctions of continuous
functors, the mate of a transformation of sheaf pushforwards can be computed by taking the mate on
the underlying sites and then precomposing
(`CategoryTheory.Adjunction.mateEquiv_sheafPushforwardContinuousNatTrans`); precomposition
reverses the order of the two adjunctions. Likewise, for adjunctions `F ⊣ G` of continuous functors,
conjugate isomorphisms `F ≅ 𝟭` and `G ≅ 𝟭`, or `F₁ ⋙ F₂ ≅ F₁₂` and `G₂ ⋙ G₁ ≅ G₁₂`, induce conjugate
comparisons of sheaf pushforwards
(`CategoryTheory.Adjunction.conjugateEquiv_sheafPushforwardContinuousId'_hom`,
`CategoryTheory.Adjunction.conjugateEquiv_sheafPushforwardContinuousComp'_hom`).
-/

public section

universe w

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {D : Type*} [Category* D] (u : C ⥤ D)
  (A : Type*) [Category* A] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [u.IsContinuous J K]

/-- The pushforward of sheaves along a continuous functor is additive. -/
instance [Preadditive A] : (u.sheafPushforwardContinuous A J K).Additive where
  map_add := rfl

/-- The pushforward of sheaves along a continuous functor preserves zero morphisms. -/
instance preservesZeroMorphisms_sheafPushforwardContinuous [HasZeroMorphisms A] :
    (u.sheafPushforwardContinuous A J K).PreservesZeroMorphisms where
  map_zero F G := by
    ext X
    rw [sheafPushforwardContinuous_map_hom_app, ObjectProperty.zero_hom, ObjectProperty.zero_hom]
    -- The sections of the pushforward at `X` are the sections at `u.obj X`.
    exact (zero_app _ _ _).trans (zero_app _ _ _).symm

/-- The pushforward of sheaves along a continuous functor is linear. -/
instance sheafPushforwardContinuous_linear (R : Type*) [Semiring R] [Preadditive A]
    [CategoryTheory.Linear R A] : (u.sheafPushforwardContinuous A J K).Linear R where
  map_smul f r := by
    ext X
    -- Both sides are computed sectionwise: at `X` they are the value of `r • f` at `u.obj X`.
    rw [Sheaf.Hom.smul_hom, NatTrans.app_smul]
    exact congrArg (NatTrans.app · (u.op.obj X)) (Sheaf.Hom.smul_hom r f)

/-- The pushforward of sheaves along a continuous functor preserves limits of any shape that `A`
has, since limits of sheaves are computed on the underlying presheaves. -/
instance preservesLimitsOfShape_sheafPushforwardContinuous {I : Type*} [Category* I]
    [HasLimitsOfShape I A] :
    PreservesLimitsOfShape I (u.sheafPushforwardContinuous A J K) := by
  have : PreservesLimitsOfShape I (u.sheafPushforwardContinuous A J K ⋙ sheafToPresheaf J A) :=
    preservesLimitsOfShape_of_natIso (u.sheafPushforwardContinuousCompSheafToPresheafIso A J K).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf J A)

/-- The pushforward of sheaves along a continuous functor preserves finite limits, since limits
of sheaves are computed on the underlying presheaves. -/
instance [HasFiniteLimits A] : PreservesFiniteLimits (u.sheafPushforwardContinuous A J K) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- If `u : C ⥤ D` is both continuous and cocontinuous, then `u.sheafPushforwardContinuous A J K`
preserves locally surjective morphisms of sheaves. -/
instance isLocallySurjective_sheafPushforwardContinuous_map
    {FA : A → A → Type*} {CA : A → Type*} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
    [ConcreteCategory A FA] [u.IsCocontinuous J K] {F G : Sheaf K A} (φ : F ⟶ G)
    [Sheaf.IsLocallySurjective φ] :
    Sheaf.IsLocallySurjective ((u.sheafPushforwardContinuous A J K).map φ) := by
  rw [← Sheaf.isLocallySurjective_sheafToPresheaf_map_iff,
    ← Presheaf.isLocallySurjective_comp_iff J _
      ((u.sheafPushforwardContinuousCompSheafToPresheafIso A J K).hom.app G),
    ← Functor.comp_map,
    (u.sheafPushforwardContinuousCompSheafToPresheafIso A J K).hom.naturality φ,
    Presheaf.comp_isLocallySurjective_iff, Functor.comp_map, whiskeringLeft_obj_map]
  have : Presheaf.IsLocallySurjective K ((sheafToPresheaf K A).map φ) :=
    (Sheaf.isLocallySurjective_sheafToPresheaf_map_iff φ).2 ‹_›
  exact Presheaf.isLocallySurjective_whisker J K u ((sheafToPresheaf K A).map φ)

/-- If `u : C ⥤ D` is both continuous and cocontinuous and `K` admits sheafification of
`Type w`-valued presheaves, then `u.sheafPushforwardContinuous (Type w) J K` preserves
epimorphisms. -/
instance preservesEpimorphisms_sheafPushforwardContinuous_types
    [u.IsCocontinuous J K] [HasSheafify K (Type w)] :
    (u.sheafPushforwardContinuous (Type w) J K).PreservesEpimorphisms where
  preserves φ _ := by
    have : Sheaf.IsLocallySurjective φ := (Sheaf.isLocallySurjective_iff_epi φ).2 ‹_›
    infer_instance

/-- If `u : C ⥤ D` is both continuous and cocontinuous, then `u.sheafPushforwardContinuous A J K`
preserves epimorphisms of `A`-valued sheaves under `[J.HasSheafCompose (forget A)]` and the
standard hypotheses on `(D, K)` and `A` identifying epimorphisms in `Sheaf K A` with locally
surjective morphisms. -/
instance preservesEpimorphisms_sheafPushforwardContinuous
    {FA : A → A → Type*} {CA : A → Type w} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
    [ConcreteCategory.{w} A FA] [u.IsCocontinuous J K]
    [HasSheafify K A] [K.HasSheafCompose (forget A)] [J.HasSheafCompose (forget A)]
    [K.WEqualsLocallyBijective A]
    [ConcreteCategory.HasFunctorialSurjectiveInjectiveFactorization A] [Balanced (Sheaf K A)] :
    (u.sheafPushforwardContinuous A J K).PreservesEpimorphisms where
  preserves φ _ := by
    have : Sheaf.IsLocallySurjective φ := (Sheaf.isLocallySurjective_iff_epi' (φ := φ)).2 ‹_›
    infer_instance

/-- If `u` is both continuous and cocontinuous, the pushforward of abelian sheaves along `u`
preserves finite colimits: it preserves finite limits, and epimorphisms because they are locally
surjective. -/
instance preservesFiniteColimits_sheafPushforwardContinuous_addCommGrpCat [u.IsCocontinuous J K]
    [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}] :
    PreservesFiniteColimits (u.sheafPushforwardContinuous AddCommGrpCat.{w} J K) := by
  have : (u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).PreservesEpimorphisms :=
    ⟨fun φ _ ↦ by
      have := Sheaf.isLocallySurjective_of_epi_addCommGrp φ
      infer_instance⟩
  have := Functor.preservesHomology_of_preservesEpis_and_kernels
    (u.sheafPushforwardContinuous AddCommGrpCat.{w} J K)
  exact Functor.preservesFiniteColimits_of_preservesHomology _

end CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] {F F' F'' : C ⥤ D}
  (A : Type*) [Category* A] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [F.IsContinuous J K] [F'.IsContinuous J K] [F''.IsContinuous J K]

/-- Pushforward of sheaves along natural transformations of continuous functors reverses
composition. -/
theorem sheafPushforwardContinuousNatTrans_comp (α : F ⟶ F') (β : F' ⟶ F'') :
    sheafPushforwardContinuousNatTrans (α ≫ β) A J K =
      sheafPushforwardContinuousNatTrans β A J K ≫ sheafPushforwardContinuousNatTrans α A J K := by
  apply NatTrans.ext
  funext P
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  exact (congrArg P.obj.map op_comp).trans (P.obj.map_comp _ _)

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
    {G : C ⥤ E} {H : D ⥤ F}

/-- Precomposition of sheaves takes mates of site transformations to mates for the
induced sheaf adjunctions, reversing the order of the two adjunctions. Thus the mate of a
transformation of sheaf pushforwards is computed by taking the mate on the underlying sites and
then precomposing. -/
theorem mateEquiv_sheafPushforwardContinuousNatTrans (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (M : GrothendieckTopology E) (N : GrothendieckTopology F)
    [L₁.IsContinuous J K] [R₁.IsContinuous K J] [L₂.IsContinuous M N] [R₂.IsContinuous N M]
    [G.IsContinuous J M] [H.IsContinuous K N] (A : Type*) [Category* A]
    (α : TwoSquare G L₁ L₂ H) :
    letI := G.isContinuous_comp L₂ J M N
    letI := L₁.isContinuous_comp H J K N
    letI := R₁.isContinuous_comp G K J M
    letI := H.isContinuous_comp R₂ K N M
    mateEquiv (G := H.sheafPushforwardContinuous A K N)
        (H := G.sheafPushforwardContinuous A J M)
        (adj₂.sheafPushforwardContinuous M N) (adj₁.sheafPushforwardContinuous J K)
        (Functor.sheafPushforwardContinuousNatTrans α A J N) =
      Functor.sheafPushforwardContinuousNatTrans (mateEquiv adj₁ adj₂ α) A K M := by
  apply NatTrans.ext
  funext P
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  -- `sheafPushforwardContinuousNatTrans α` has source `(L₁ ⋙ H).sheafPushforwardContinuous`, but
  -- the mate uses it where `H.sheafPushforwardContinuous ⋙ L₁.sheafPushforwardContinuous` is
  -- expected. These agree only up to unfolding, so `simp` cannot rewrite the middle component,
  -- which is definitionally `P.obj.map (R₂.map (α.app _)).op`.
  simp [mateEquiv]
  rfl

/-- Let `F ⊣ G` be an adjunction of continuous endofunctors. If `e : F ≅ 𝟭 C` and `e' : G ≅ 𝟭 C` are
conjugate, then so are the induced comparisons of sheaf pushforwards with the identity. -/
theorem conjugateEquiv_sheafPushforwardContinuousId'_hom {F G : C ⥤ C} (adj : F ⊣ G)
    (A : Type*) [Category* A] (J : GrothendieckTopology C)
    [F.IsContinuous J J] [G.IsContinuous J J] (e : F ≅ 𝟭 C) (e' : G ≅ 𝟭 C)
    (h : conjugateEquiv adj .id e.inv = e'.hom) :
    conjugateEquiv .id (adj.sheafPushforwardContinuous J J)
        (Functor.sheafPushforwardContinuousId' e A J).hom =
      (Functor.sheafPushforwardContinuousId' e' A J).inv := by
  ext P V
  have h' : e.inv.app (G.obj V.unop) ≫ adj.counit.app V.unop = e'.hom.app V.unop := by
    rw [← h, conjugateEquiv_adjunction_id]
  have hP := congrArg (fun f ↦ P.obj.map f.op) h'
  simp only [op_comp, Functor.map_comp] at hP
  -- `using!`: the goal is about sections over `V` of the pushforward of `P` along `G`, and `hP`
  -- about sections of `P` over `G.obj V`. These objects agree by unfolding the pushforward.
  simpa using! hP

/-- Let `F₁ ⊣ G₁`, `F₂ ⊣ G₂` and `F₁₂ ⊣ G₁₂` be adjunctions of continuous functors. If
`e : F₁ ⋙ F₂ ≅ F₁₂` and `e' : G₂ ⋙ G₁ ≅ G₁₂` are conjugate, then so are the induced comparisons of
composites of sheaf pushforwards. -/
theorem conjugateEquiv_sheafPushforwardContinuousComp'_hom {F₁ : C ⥤ D} {G₁ : D ⥤ C}
    {F₂ : D ⥤ E} {G₂ : E ⥤ D} {F₁₂ : C ⥤ E} {G₁₂ : E ⥤ C}
    (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (adj₁₂ : F₁₂ ⊣ G₁₂) (A : Type*) [Category* A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (L : GrothendieckTopology E)
    [F₁.IsContinuous J K] [G₁.IsContinuous K J] [F₂.IsContinuous K L] [G₂.IsContinuous L K]
    [F₁₂.IsContinuous J L] [G₁₂.IsContinuous L J]
    (e : F₁ ⋙ F₂ ≅ F₁₂) (e' : G₂ ⋙ G₁ ≅ G₁₂)
    (h : conjugateEquiv (adj₁.comp adj₂) adj₁₂ e.inv = e'.hom) :
    conjugateEquiv (adj₁₂.sheafPushforwardContinuous J L)
        ((adj₂.sheafPushforwardContinuous K L).comp (adj₁.sheafPushforwardContinuous J K))
        (Functor.sheafPushforwardContinuousComp' e A J K L).hom =
      (Functor.sheafPushforwardContinuousComp' e' A L K J).inv := by
  ext P V
  have hP := congrArg (fun f ↦ P.obj.map f.op) (congr_app h V.unop)
  rw [Functor.sheafPushforwardContinuousComp'_inv_app_hom_app]
  -- `using!`: as above, sections over `V` of the pushforwards of `P` are sections of `P` only after
  -- unfolding the pushforwards.
  simpa using! hP

end CategoryTheory.Adjunction
