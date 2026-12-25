/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import TauCeti.CategoryTheory.Abelian.FunctorialResolution
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma

/-!
# Exactness of functorial resolutions

Let `C` be an abelian category and `ι : 𝟭 C ⟶ G` a natural transformation whose components are
monomorphisms. It gives the resolution `G X ⟶ G (Z¹ X) ⟶ G (Z² X) ⟶ ⋯` of `X`, with
`Zⁿ⁺¹ X = coker (Zⁿ X ⟶ G (Zⁿ X))`. This file shows that the resolution is an exact functor of `X`
when `G` is exact.

The point is that `X ↦ coker (ι_X)` is exact. For a short exact sequence `S`, the snake lemma for
the monomorphism of short exact sequences `ι : S ⟶ G S` shows that its cokernel is short exact.

For the embedding of a sheaf into its Godement sheaf, this is the way to see that the Godement
resolution is an exact functor to complexes of sheaves.

## Main results

* `CategoryTheory.NatTrans.shortExact_map_cokernelFunctor`: `X ↦ coker (ι_X)` keeps a short exact
  sequence short exact when `G` does.
* `CategoryTheory.NatTrans.preservesHomology_cosyzygyFunctor`: `X ↦ Zⁿ X` is exact when `G` is.
* `CategoryTheory.NatTrans.preservesHomology_resolution`: the resolution is an exact functor to
  cochain complexes when `G` is exact.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.NatTrans

variable {C : Type*} [Category* C] [Abelian C] {G : C ⥤ C} [G.Additive] (ι : 𝟭 C ⟶ G)
  [∀ X, Mono (ι.app X)]

/-- If `ι : 𝟭 C ⟶ G` is a monomorphism and `G` keeps a short exact sequence short exact, then so
does `X ↦ coker (ι_X)`. -/
theorem shortExact_map_cokernelFunctor {S : ShortComplex C} (hS : S.ShortExact)
    (hG : (S.map G).ShortExact) : (S.map ι.cokernelFunctor).ShortExact := by
  let v : S ⟶ S.map G :=
    { τ₁ := ι.app _
      τ₂ := ι.app _
      τ₃ := ι.app _
      comm₁₂ := (ι.naturality S.f).symm
      comm₂₃ := (ι.naturality S.g).symm }
  let q : S.map G ⟶ S.map ι.cokernelFunctor :=
    { τ₁ := cokernel.π (ι.app _)
      τ₂ := cokernel.π (ι.app _)
      τ₃ := cokernel.π (ι.app _)
      comm₁₂ := cokernel.π_desc _ _ _
      comm₂₃ := cokernel.π_desc _ _ _ }
  have hvq : v ≫ q = 0 := by ext <;> exact cokernel.condition _
  have : Mono v := ⟨fun a b hab ↦ by
    ext
    · exact (cancel_mono (ι.app S.X₁)).1 congr(($hab).τ₁)
    · exact (cancel_mono (ι.app S.X₂)).1 congr(($hab).τ₂)
    · exact (cancel_mono (ι.app S.X₃)).1 congr(($hab).τ₃)⟩
  have h := hS.epi_g
  have h' := hG.mono_f
  have h'' := hG.epi_g
  let T : ShortComplex.SnakeInput C :=
    { L₀ := kernel v
      L₁ := S
      L₂ := S.map G
      L₃ := S.map ι.cokernelFunctor
      v₀₁ := kernel.ι v
      v₁₂ := v
      v₂₃ := q
      w₀₂ := kernel.condition v
      w₁₃ := hvq
      h₀ := kernelIsKernel v
      h₃ := ShortComplex.isColimitOfIsColimitπ _
        ((CokernelCofork.isColimitMapCoconeEquiv _ ShortComplex.π₁).symm (cokernelIsCokernel _))
        ((CokernelCofork.isColimitMapCoconeEquiv _ ShortComplex.π₂).symm (cokernelIsCokernel _))
        ((CokernelCofork.isColimitMapCoconeEquiv _ ShortComplex.π₃).symm (cokernelIsCokernel _))
      L₁_exact := hS.exact
      epi_L₁_g := h
      L₂_exact := hG.exact
      mono_L₂_f := h' }
  have : Epi T.L₂.g := h''
  have hz : IsZero T.L₀.X₃ :=
    (ShortComplex.π₃ : ShortComplex C ⥤ C).map_isZero (isZero_kernel_of_mono v)
  exact { exact := T.L₃_exact
          mono_f := T.L₂'_exact.mono_g (hz.eq_of_src _ _)
          epi_g := T.epi_L₃_g }

variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- If `G` is exact, then so is `X ↦ coker (ι_X)`. -/
instance preservesHomology_cokernelFunctor : ι.cokernelFunctor.PreservesHomology :=
  ((Functor.exact_tfae ι.cokernelFunctor).out 1 3).1 fun _ hS ↦
    ι.shortExact_map_cokernelFunctor hS (hS.map_of_exact G)

/-- If `G` is exact, then the cosyzygies of a short exact sequence form short exact sequences. -/
theorem shortExact_map_cosyzygyFunctor {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    (S.map (ι.cosyzygyFunctor n)).ShortExact := by
  induction n with
  | zero => exact hS
  | succ n ih => exact ι.shortExact_map_cokernelFunctor ih (ih.map_of_exact G)

/-- If `G` is exact, then so is `X ↦ Zⁿ X`. -/
instance preservesHomology_cosyzygyFunctor (n : ℕ) :
    (ι.cosyzygyFunctor n).PreservesHomology :=
  ((Functor.exact_tfae (ι.cosyzygyFunctor n)).out 1 3).1 fun _ hS ↦
    ι.shortExact_map_cosyzygyFunctor hS n

/-- If `G` is exact, then the resolutions of a short exact sequence form a short exact sequence of
complexes. -/
theorem shortExact_map_resolution {S : ShortComplex C} (hS : S.ShortExact) :
    (S.map ι.resolution).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    (ι.shortExact_map_cosyzygyFunctor hS n).map_of_exact G

/-- **The functorial resolution of an exact functor is exact.** -/
instance preservesHomology_resolution : ι.resolution.PreservesHomology :=
  ((Functor.exact_tfae ι.resolution).out 1 3).1 fun _ hS ↦ ι.shortExact_map_resolution hS

end CategoryTheory.NatTrans
