/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Exactness of functors between abelian categories

## Right exact functors

A functor between abelian categories which preserves finite colimits preserves cokernels and
binary biproducts, hence is additive (Mathlib's `preservesFiniteColimits_le_additiveFunctor`). If it
kills the first morphism of an exact sequence `X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, it sends the second one to an
isomorphism (`ShortComplex.Exact.isIso_map_g_of_map_f_eq_zero`).

Such a functor preserves homology as soon as it preserves monomorphisms (Mathlib's
`Functor.preservesHomology_of_preservesMonos_and_cokernels`), hence preserves finite limits.

For example, tensoring with a fixed object `M` in a closed abelian monoidal category is a left
adjoint, so `M` is flat, in the sense that `M ⊗ -` is exact, as soon as `M ⊗ -` preserves
monomorphisms. This applies to categories such as sheaves of modules, whose tensor product is
right exact but not exact in general.

## Kernels of natural transformations

Let `α : F ⟶ G` be the kernel of `β : G ⟶ K`, computed objectwise. Then `F` is left exact if `G` is
left exact and `K` preserves monomorphisms (`Functor.preservesFiniteLimits_of_kernel`). If `G` is
exact and `K` is left exact, a short exact sequence `S` gives an input of the snake lemma with the
rows `S.map F`, `S.map G`, `S.map K` (`ShortComplex.ShortExact.kernelSnakeInput`).

## Exact functors with projective values

If an exact functor `F` takes only projective values, then the image of a short exact sequence
splits, so `F ⋙ G` is exact for every additive functor `G`, exact or not
(`Functor.preservesFiniteLimits_and_preservesFiniteColimits_comp_of_projective`).

## Faithfulness

An additive functor preserving monomorphisms and epimorphisms is faithful as soon as it does not
kill a nonzero object (`Functor.faithful_of_forall_isZero`).
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

/-- A functor between abelian categories which preserves finite colimits and monomorphisms
preserves finite limits: being right exact, preserving monomorphisms makes it exact. -/
lemma preservesFiniteLimits_of_preservesMonomorphisms {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [PreservesFiniteColimits F] [F.PreservesMonomorphisms] :
    PreservesFiniteLimits F := by
  have : F.Additive := preservesFiniteColimits_le_additiveFunctor _ _ F ‹_›
  have := F.preservesHomology_of_preservesMonos_and_cokernels
  exact F.preservesFiniteLimits_of_preservesHomology

/-- The objectwise kernel `F` of a natural transformation `β : G ⟶ K` is left exact if `G` is left
exact and `K` preserves monomorphisms. -/
theorem preservesFiniteLimits_of_kernel {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) {G K : C ⥤ D} [PreservesFiniteLimits G]
    [K.PreservesMonomorphisms] {α : F ⟶ G} {β : G ⟶ K} [∀ X, Mono (α.app X)]
    {w : ∀ X, α.app X ≫ β.app X = 0}
    (hαβ : ∀ X, (ShortComplex.mk (α.app X) (β.app X) (w X)).Exact) :
    PreservesFiniteLimits F := by
  -- `G` is additive because it preserves finite products, and `F` because `α` is a monomorphism.
  have := G.additive_of_preserves_binary_products
  have : F.Additive := ⟨fun {X Y f g} ↦ by
    rw [← cancel_mono (α.app Y), Preadditive.add_comp, α.naturality, α.naturality, α.naturality,
      G.map_add, Preadditive.comp_add]⟩
  refine F.preservesFiniteLimits_iff_forall_exact_map_and_mono.2 fun S hS ↦ ?_
  have := hS.mono_f
  have hG : (S.map G).Exact := hS.exact.map_of_mono_of_preservesKernel G inferInstance inferInstance
  have hFG : Mono (F.map S.f ≫ α.app S.X₂) := by
    rw [α.naturality]
    exact mono_comp _ _
  have hF : Mono (S.map F).f := mono_of_mono (F.map S.f) (α.app S.X₂)
  refine ⟨ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun k hk ↦ ?_), hF⟩
  -- Lift `k` to `G.obj S.X₁`; the lift is killed by `β`, because `K.map S.f` is a monomorphism.
  have : Mono (S.map G).f := inferInstanceAs (Mono (G.map S.f))
  have hk' : k ≫ F.map S.g = 0 := hk
  let l := hG.lift (k ≫ α.app S.X₂) (by
    rw [ShortComplex.map_g, Category.assoc, ← α.naturality, reassoc_of% hk', zero_comp])
  have hl : l ≫ G.map S.f = k ≫ α.app S.X₂ := hG.lift_f _ _
  have hlβ : l ≫ β.app S.X₁ = 0 := by
    rw [← cancel_mono (K.map S.f), Category.assoc, ← β.naturality, reassoc_of% hl, w, comp_zero,
      zero_comp]
  have : Mono (ShortComplex.mk (α.app S.X₁) (β.app S.X₁) (w _)).f :=
    inferInstanceAs (Mono (α.app S.X₁))
  have hm : (hαβ S.X₁).lift l hlβ ≫ α.app S.X₁ = l := (hαβ S.X₁).lift_f _ _
  refine ⟨(hαβ S.X₁).lift l hlβ, ?_⟩
  rw [← cancel_mono (α.app S.X₂), Category.assoc, ShortComplex.map_f, α.naturality,
    reassoc_of% hm, hl]

/-- If `F` is an exact functor between abelian categories all of whose values are projective, then
`F ⋙ G` is exact for every additive functor `G` to an abelian category. -/
theorem preservesFiniteLimits_and_preservesFiniteColimits_comp_of_projective {C D E : Type*}
    [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E] (F : C ⥤ D)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [∀ X, Projective (F.obj X)] (G : D ⥤ E)
    [G.Additive] : PreservesFiniteLimits (F ⋙ G) ∧ PreservesFiniteColimits (F ⋙ G) := by
  have := F.additive_of_preserves_binary_products
  refine ((F ⋙ G).exact_tfae.out 1 4).1 fun S hS ↦ ?_
  -- The image of `S` under `F` splits, because its quotient term is projective.
  have : Projective (S.map F).X₃ := inferInstanceAs (Projective (F.obj S.X₃))
  exact ((hS.map_of_exact F).splittingOfProjective.map G).shortExact

/-- An additive functor from an abelian category that preserves monomorphisms and epimorphisms is
faithful if every object that it sends to a zero object is zero. -/
theorem faithful_of_forall_isZero {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Preadditive D] (F : C ⥤ D) [F.Additive] [F.PreservesMonomorphisms] [F.PreservesEpimorphisms]
    (h : ∀ X, IsZero (F.obj X) → IsZero X) : F.Faithful where
  map_injective {X Y f g} hfg := by
    rw [← sub_eq_zero, ← F.map_sub] at hfg
    rw [← sub_eq_zero]
    -- The image of `f - g` is killed by `F`.
    have h0 : F.map (image.ι (f - g)) = 0 := by
      rwa [← cancel_epi (F.map (factorThruImage (f - g))), ← F.map_comp, image.fac, comp_zero]
    rw [← image.fac (f - g), (h _ (IsZero.of_mono_eq_zero _ h0)).eq_of_src (image.ι _) 0,
      comp_zero]

end CategoryTheory.Functor

namespace CategoryTheory.ShortComplex

variable {C D : Type*} [Category* C] [Category* D] [Abelian D]

/-- If a right exact functor `F` kills the first morphism of an exact sequence
`X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, it sends the second one to an isomorphism. -/
theorem Exact.isIso_map_g_of_map_f_eq_zero [Abelian C] {S : ShortComplex C} (hS : S.Exact)
    [Epi S.g] (F : C ⥤ D) [PreservesFiniteColimits F] (hf : F.map S.f = 0) :
    IsIso (F.map S.g) := by
  have : F.Additive := preservesFiniteColimits_le_additiveFunctor _ _ F ‹_›
  have : Mono (F.map S.g) := (ShortComplex.exact_iff_mono _ hf).1
    (hS.map_of_epi_of_preservesCokernel F ‹_› inferInstance)
  exact isIso_of_mono_of_epi _

/-- If `α : F ⟶ G` is objectwise the kernel of `β : G ⟶ K`, then it induces on the images of a short
complex `S` a kernel in the category of short complexes. -/
noncomputable def isLimitMapNatTrans [HasZeroMorphisms C] {F G K : C ⥤ D} [F.PreservesZeroMorphisms]
    [G.PreservesZeroMorphisms] [K.PreservesZeroMorphisms] {α : F ⟶ G} {β : G ⟶ K}
    [∀ X, Mono (α.app X)] {w : ∀ X, α.app X ≫ β.app X = 0}
    (hαβ : ∀ X, (ShortComplex.mk (α.app X) (β.app X) (w X)).Exact) (S : ShortComplex C)
    (h : S.mapNatTrans α ≫ S.mapNatTrans β = 0) :
    IsLimit (KernelFork.ofι (S.mapNatTrans α) h) :=
  isLimitOfIsLimitπ _
    ((isLimitMapConeForkEquiv' π₁ h).symm (hαβ S.X₁).fIsKernel)
    ((isLimitMapConeForkEquiv' π₂ h).symm (hαβ S.X₂).fIsKernel)
    ((isLimitMapConeForkEquiv' π₃ h).symm (hαβ S.X₃).fIsKernel)

/-- Let `α : F ⟶ G` be objectwise the kernel of `β : G ⟶ K`, with `G` exact and `K` left exact. The
images under `F`, `G` and `K` of a short exact sequence, and the cokernel of the map induced by `β`,
are an input of the snake lemma. -/
@[expose, simps L₀ L₁ L₂ L₃ v₀₁ v₁₂ v₂₃]
noncomputable def ShortExact.kernelSnakeInput [Abelian C] {S : ShortComplex C} (hS : S.ShortExact)
    {F G K : C ⥤ D} [F.PreservesZeroMorphisms] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits K] {α : F ⟶ G} {β : G ⟶ K} [∀ X, Mono (α.app X)]
    {w : ∀ X, α.app X ≫ β.app X = 0}
    (hαβ : ∀ X, (ShortComplex.mk (α.app X) (β.app X) (w X)).Exact) : SnakeInput D where
  L₀ := S.map F
  L₁ := S.map G
  L₂ := S.map K
  L₃ := cokernel (S.mapNatTrans β)
  v₀₁ := S.mapNatTrans α
  v₁₂ := S.mapNatTrans β
  v₂₃ := cokernel.π _
  w₀₂ := hom_ext _ _ (w _) (w _) (w _)
  w₁₃ := cokernel.condition _
  h₀ := isLimitMapNatTrans hαβ S _
  h₃ := cokernelIsCokernel _
  L₁_exact := (hS.map_of_exact G).exact
  epi_L₁_g := (hS.map_of_exact G).epi_g
  L₂_exact :=
    have := hS.mono_f
    hS.exact.map_of_mono_of_preservesKernel K inferInstance inferInstance
  mono_L₂_f :=
    have := hS.mono_f
    inferInstanceAs (Mono (K.map S.f))

end CategoryTheory.ShortComplex
