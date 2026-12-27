/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import TauCeti.CategoryTheory.Abelian.FunctorialResolution
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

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

variable {C : Type*} [Category* C] [Abelian C] {G : C ⥤ C} (ι : 𝟭 C ⟶ G)

/-- If `S` is exact with `S.g` an epimorphism, `ι.app S.X₃` is a monomorphism, `G` preserves zero
morphisms, and `S.map G` is short exact, then `S.map ι.cokernelFunctor` is short exact. -/
theorem shortExact_map_cokernelFunctor [G.PreservesZeroMorphisms] {S : ShortComplex C}
    (hS : S.Exact) [Epi S.g] [Mono (ι.app S.X₃)] (hG : (S.map G).ShortExact) :
    (S.map ι.cokernelFunctor).ShortExact := by
  let v : S ⟶ S.map G := S.mapNatTrans ι
  let q : S.map G ⟶ S.map ι.cokernelFunctor :=
    { τ₁ := cokernel.π (ι.app _)
      τ₂ := cokernel.π (ι.app _)
      τ₃ := cokernel.π (ι.app _)
      comm₁₂ := cokernel.π_desc _ _ _
      comm₂₃ := cokernel.π_desc _ _ _ }
  have hvq : v ≫ q = 0 := by ext <;> exact cokernel.condition _
  have : Mono v.τ₃ := inferInstanceAs (Mono (ι.app S.X₃))
  exact hG.of_isColimit_cokernelCofork hS v q hvq
    (ShortComplex.isColimitOfIsColimitπ _
      ((CokernelCofork.isColimitMapCoconeEquiv _ ShortComplex.π₁).symm (cokernelIsCokernel _))
      ((CokernelCofork.isColimitMapCoconeEquiv _ ShortComplex.π₂).symm (cokernelIsCokernel _))
      ((CokernelCofork.isColimitMapCoconeEquiv _ ShortComplex.π₃).symm (cokernelIsCokernel _)))

variable [G.Additive] [∀ X, Mono (ι.app X)] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- If `G` is exact, then so is `X ↦ coker (ι_X)`. -/
instance preservesHomology_cokernelFunctor : ι.cokernelFunctor.PreservesHomology :=
  ((Functor.exact_tfae ι.cokernelFunctor).out 1 3).1 fun (S : ShortComplex C) (hS : S.ShortExact) ↦
    have := hS.epi_g
    ι.shortExact_map_cokernelFunctor hS.exact (hS.map_of_exact G)

/-- If `G` is exact, then the cosyzygies of a short exact sequence form short exact sequences. -/
theorem shortExact_map_cosyzygyFunctor {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    (S.map (ι.cosyzygyFunctor n)).ShortExact := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    have := ih.epi_g
    exact ι.shortExact_map_cokernelFunctor ih.exact (ih.map_of_exact G)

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
