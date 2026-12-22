/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.RightDerived.Acyclic
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.LongExactSequence

/-!
# The right derived functors of the kernel of a map of exact functors

Let `β : G ⟶ K` be a natural transformation of exact functors between abelian categories, and let
`α : F ⟶ G` be its kernel, computed objectwise. Suppose that the source category has enough
injectives, and that `β.app I` is an epimorphism for every injective object `I`. Then the right
derived functors of `F` are the cohomology of the two-term complex `G ⟶ K`:

* `R¹F(X)` is the cokernel of `β.app X`;
* `RⁿF(X) = 0` for `n ≥ 2`.

The proof embeds `X` in an injective object `I`. The snake lemma for `0 ⟶ X ⟶ I ⟶ I/X ⟶ 0`
identifies the cokernel of `β.app X` with the cokernel of `F(I) ⟶ F(I/X)`, and this is `R¹F(X)`.
Because `β.app (I/X)` is again an epimorphism, `R¹F(I/X) = 0`, and the rest is dimension shifting.

## Main definitions

* `CategoryTheory.Functor.rightDerivedOneIsoCokernelApp`: the isomorphism of `R¹F(X)` with the
  cokernel of `β.app X`.

## Main results

* `CategoryTheory.Functor.isZero_rightDerived_add_two_of_kernel`: `RⁿF = 0` for `n ≥ 2`.
* `CategoryTheory.Functor.rightAcyclic_iff_epi_of_kernel`: `X` is `F`-acyclic if and only if
  `β.app X` is an epimorphism.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

namespace Functor

variable {F G K : C ⥤ D} [F.Additive] [G.Additive] [K.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits K] [PreservesFiniteColimits K]
  {α : F ⟶ G} {β : G ⟶ K} [∀ X, Mono (α.app X)] {w : ∀ X, α.app X ≫ β.app X = 0}
  (hαβ : ∀ X, (ShortComplex.mk (α.app X) (β.app X) (w X)).Exact)

/-- The kernel, in short complexes, of the map induced by `β`. -/
private def isLimitMapNatTrans (S : ShortComplex C)
    (h : S.mapNatTrans α ≫ S.mapNatTrans β = 0) :
    IsLimit (KernelFork.ofι (S.mapNatTrans α) h) :=
  have : Mono (S.mapNatTrans α) := ⟨fun a b hab ↦ by
    ext
    · exact (cancel_mono (α.app S.X₁)).1 (congrArg ShortComplex.Hom.τ₁ hab)
    · exact (cancel_mono (α.app S.X₂)).1 (congrArg ShortComplex.Hom.τ₂ hab)
    · exact (cancel_mono (α.app S.X₃)).1 (congrArg ShortComplex.Hom.τ₃ hab)⟩
  KernelFork.IsLimit.ofι' _ h fun k hk ↦
    have h₁ := (hαβ S.X₁).lift_f k.τ₁ (congrArg ShortComplex.Hom.τ₁ hk)
    have h₂ := (hαβ S.X₂).lift_f k.τ₂ (congrArg ShortComplex.Hom.τ₂ hk)
    have h₃ := (hαβ S.X₃).lift_f k.τ₃ (congrArg ShortComplex.Hom.τ₃ hk)
    ⟨{  τ₁ := (hαβ S.X₁).lift k.τ₁ (congrArg ShortComplex.Hom.τ₁ hk)
        τ₂ := (hαβ S.X₂).lift k.τ₂ (congrArg ShortComplex.Hom.τ₂ hk)
        τ₃ := (hαβ S.X₃).lift k.τ₃ (congrArg ShortComplex.Hom.τ₃ hk)
        comm₁₂ := by
          dsimp at h₁ h₂ ⊢
          rw [← cancel_mono (α.app S.X₂), Category.assoc, Category.assoc, h₂, α.naturality,
            reassoc_of% h₁]
          exact k.comm₁₂
        comm₂₃ := by
          dsimp at h₂ h₃ ⊢
          rw [← cancel_mono (α.app S.X₃), Category.assoc, Category.assoc, h₃, α.naturality,
            reassoc_of% h₂]
          exact k.comm₂₃ },
      ShortComplex.hom_ext _ _ h₁ h₂ h₃⟩

/-- The input of the snake lemma for the images under `G` and `K` of a short exact sequence. -/
@[simps L₀ L₁ L₂ L₃ v₀₁ v₁₂ v₂₃]
private def kernelSnakeInput {S : ShortComplex C} (hS : S.ShortExact) :
    ShortComplex.SnakeInput D where
  L₀ := S.map F
  L₁ := S.map G
  L₂ := S.map K
  L₃ := cokernel (S.mapNatTrans β)
  v₀₁ := S.mapNatTrans α
  v₁₂ := S.mapNatTrans β
  v₂₃ := cokernel.π _
  w₀₂ := ShortComplex.hom_ext _ _ (w _) (w _) (w _)
  w₁₃ := cokernel.condition _
  h₀ := isLimitMapNatTrans hαβ S _
  h₃ := cokernelIsCokernel _
  L₁_exact := (hS.map_of_exact G).exact
  epi_L₁_g := (hS.map_of_exact G).epi_g
  L₂_exact := (hS.map_of_exact K).exact
  mono_L₂_f := (hS.map_of_exact K).mono_f

include hαβ in
/-- The kernel of a map of exact functors is left exact. -/
theorem preservesFiniteLimits_of_kernel : PreservesFiniteLimits F :=
  F.preservesFiniteLimits_iff_forall_exact_map_and_mono.2 fun S hS ↦
    ⟨(kernelSnakeInput hαβ hS).L₀_exact, by
      have : Mono (G.map S.f) := (hS.map_of_exact G).mono_f
      have : Mono (F.map S.f ≫ α.app S.X₂) := by
        rw [α.naturality]
        exact mono_comp _ _
      exact mono_of_mono _ (α.app S.X₂)⟩

variable [EnoughInjectives C] (hβ : ∀ (I : C) [Injective I], Epi (β.app I))

/-- The short exact sequence `0 ⟶ X ⟶ I ⟶ I/X ⟶ 0` for the chosen embedding in an injective. -/
private abbrev underSequence (X : C) : ShortComplex C :=
  ShortComplex.mk (Injective.ι X) (cokernel.π _) (cokernel.condition _)

private theorem shortExact_underSequence (X : C) : (underSequence X).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)

include hαβ hβ in
/-- The connecting map of the snake lemma is a cokernel of `F(I) ⟶ F(I/X)`. -/
private theorem epi_δ_kernelSnakeInput (X : C) :
    Epi (kernelSnakeInput hαβ (shortExact_underSequence X)).δ := by
  let T := kernelSnakeInput hαβ (shortExact_underSequence X)
  refine T.epi_δ ((IsZero.iff_id_eq_zero _).2 (Cofork.IsColimit.hom_ext T.h₃τ₂ ?_))
  have : Epi T.v₁₂.τ₂ := hβ (Injective.under X)
  have h : T.v₂₃.τ₂ = 0 := (cancel_epi T.v₁₂.τ₂).1 (by rw [T.w₁₃_τ₂, comp_zero])
  exact (Category.comp_id _).trans (h.trans comp_zero.symm)

/-- Let `F` be the kernel of a map `β : G ⟶ K` of exact functors for which `β.app I` is an
epimorphism for every injective `I`. Then `R¹F(X)` is the cokernel of `β.app X`. -/
def rightDerivedOneIsoCokernelApp (X : C) : (F.rightDerived 1).obj X ≅ cokernel (β.app X) :=
  let hS := shortExact_underSequence X
  let T := kernelSnakeInput hαβ hS
  have := preservesFiniteLimits_of_kernel hαβ
  have : Epi T.L₁'.g := epi_δ_kernelSnakeInput hαβ hβ X
  F.rightDerivedOneIsoCokernel hS ≪≫
    (cokernelIsCokernel _).coconePointUniqueUpToIso T.L₁'_exact.gIsCokernel ≪≫
    T.h₃τ₁.coconePointUniqueUpToIso (colimit.isColimit (parallelPair (β.app X) 0))

include hαβ hβ in
/-- Let `F` be the kernel of a map `β : G ⟶ K` of exact functors for which `β.app I` is an
epimorphism for every injective `I`. Then `R¹F(X) = 0` if and only if `β.app X` is an
epimorphism. -/
theorem isZero_rightDerived_one_iff_epi_of_kernel (X : C) :
    IsZero ((F.rightDerived 1).obj X) ↔ Epi (β.app X) := by
  rw [(rightDerivedOneIsoCokernelApp hαβ hβ X).isZero_iff]
  exact ⟨fun h ↦ Preadditive.epi_of_isZero_cokernel _ h, fun _ ↦ isZero_cokernel_of_epi _⟩

include hαβ hβ in
/-- Let `F` be the kernel of a map `β : G ⟶ K` of exact functors for which `β.app I` is an
epimorphism for every injective `I`. Then `RⁿF = 0` for `n ≥ 2`. -/
theorem isZero_rightDerived_add_two_of_kernel (n : ℕ) (X : C) :
    IsZero ((F.rightDerived (n + 2)).obj X) := by
  induction n generalizing X with
  | zero =>
    refine (F.rightDerived_exact₁ (shortExact_underSequence X) 1 2 rfl).isZero_X₂_iff.2
      ⟨IsZero.eq_of_src ?_ _ _,
        (F.isZero_rightDerived_obj_injective_succ 1 (Injective.under X)).eq_of_tgt _ _⟩
    refine (isZero_rightDerived_one_iff_epi_of_kernel hαβ hβ _).2 ?_
    have := hβ (Injective.under X)
    exact epi_of_epi_fac (β.naturality (cokernel.π (Injective.ι X)))
  | succ n ih =>
    exact (F.rightDerived_exact₁ (shortExact_underSequence X) (n + 2) (n + 3) rfl).isZero_X₂_iff.2
      ⟨(ih _).eq_of_src _ _,
        (F.isZero_rightDerived_obj_injective_succ (n + 2) (Injective.under X)).eq_of_tgt _ _⟩

include hαβ hβ in
/-- Let `F` be the kernel of a map `β : G ⟶ K` of exact functors for which `β.app I` is an
epimorphism for every injective `I`. Then `X` is `F`-acyclic if and only if `β.app X` is an
epimorphism. -/
theorem rightAcyclic_iff_epi_of_kernel (X : C) : F.rightAcyclic X ↔ Epi (β.app X) := by
  rw [← isZero_rightDerived_one_iff_epi_of_kernel hαβ hβ, F.rightAcyclic_iff]
  refine ⟨fun h ↦ h 0, fun h q ↦ ?_⟩
  cases q with
  | zero => exact h
  | succ q => exact isZero_rightDerived_add_two_of_kernel hαβ hβ q X

end Functor

end CategoryTheory
