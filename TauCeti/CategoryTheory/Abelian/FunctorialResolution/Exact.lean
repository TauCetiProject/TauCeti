/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import TauCeti.CategoryTheory.Abelian.FunctorialResolution
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Exactness of functorial resolutions

Let `C` be an abelian category and `ι : 𝟭 C ⟶ G` a natural transformation. It gives the complex
`G X ⟶ G (Z¹ X) ⟶ G (Z² X) ⟶ ⋯`, with `Zⁿ⁺¹ X = coker (Zⁿ X ⟶ G (Zⁿ X))`, which is a resolution of
`X` when the components of `ι` are monomorphisms. This file shows that it is an exact functor of `X`
when `G` and `X ↦ coker (ι_X)` are exact.

If `G` is exact and the components of `ι` are monomorphisms, then `X ↦ coker (ι_X)` is exact. For a
short exact sequence `S`, the snake lemma for the monomorphism of short exact sequences
`ι : S ⟶ G S` shows that its cokernel is short exact.

For the embedding of a sheaf into its Godement sheaf, this is the way to see that the Godement
resolution is an exact functor to complexes of sheaves.

## Main results

* `CategoryTheory.NatTrans.shortExact_map_cokernelFunctor`: `X ↦ coker (ι_X)` keeps a short exact
  sequence short exact when `G` does.
* `CategoryTheory.NatTrans.preservesHomology_cokernelFunctor`: `X ↦ coker (ι_X)` is exact when `G`
  is and the components of `ι` are monomorphisms.
* `CategoryTheory.NatTrans.preservesHomology_cosyzygyFunctor`: `X ↦ Zⁿ X` is exact when
  `X ↦ coker (ι_X)` is.
* `CategoryTheory.NatTrans.preservesHomology_resolution`: the resolution is an exact functor to
  cochain complexes when `G` and `X ↦ coker (ι_X)` are exact.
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

/-- If `G` is exact and the components of `ι` are monomorphisms, then `X ↦ coker (ι_X)` is exact. -/
instance preservesHomology_cokernelFunctor [G.Additive] [∀ X, Mono (ι.app X)]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] : ι.cokernelFunctor.PreservesHomology :=
  ((Functor.exact_tfae ι.cokernelFunctor).out 1 3).1 fun (S : ShortComplex C) (hS : S.ShortExact) ↦
    have := hS.epi_g
    ι.shortExact_map_cokernelFunctor hS.exact (hS.map_of_exact G)

section Iterates

variable {D : Type*} [Category* D] [HasZeroMorphisms D] [HasCokernels D] {F : D ⥤ D}
  (η : 𝟭 D ⟶ F) [η.cokernelFunctor.PreservesZeroMorphisms]

/-- Iterating a cokernel functor preserving zero morphisms preserves zero morphisms. -/
instance preservesZeroMorphisms_cosyzygyFunctor (n : ℕ) :
    (η.cosyzygyFunctor n).PreservesZeroMorphisms := by
  induction n with
  | zero => rw [cosyzygyFunctor_zero]; infer_instance
  | succ n ih => rw [cosyzygyFunctor_succ]; infer_instance

/-- If the cokernel functor preserves homology, so does each iterate. -/
instance preservesHomology_cosyzygyFunctor [η.cokernelFunctor.PreservesHomology] (n : ℕ) :
    (η.cosyzygyFunctor n).PreservesHomology := by
  induction n with
  | zero => exact inferInstanceAs (𝟭 D).PreservesHomology
  | succ n ih =>
    exact inferInstanceAs (η.cosyzygyFunctor n ⋙ η.cokernelFunctor).PreservesHomology

end Iterates

/-- If `X ↦ coker (ι_X)` is exact, then the cosyzygies of a short exact sequence form short exact
sequences. -/
theorem shortExact_map_cosyzygyFunctor [ι.cokernelFunctor.Additive]
    [ι.cokernelFunctor.PreservesHomology] {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    (S.map (ι.cosyzygyFunctor n)).ShortExact := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    have h := (Functor.exact_tfae ι.cokernelFunctor).out 1 3
    exact h.2 inferInstance _ ih

variable [G.Additive] [ι.cokernelFunctor.PreservesHomology]
variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- If `G` and `X ↦ coker (ι_X)` are exact, then the resolutions of a short exact sequence form a
short exact sequence of complexes. -/
theorem shortExact_map_resolution {S : ShortComplex C} (hS : S.ShortExact) :
    (S.map ι.resolution).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    (ι.shortExact_map_cosyzygyFunctor hS n).map_of_exact G

/-- **The functorial resolution of an exact functor is exact**, if `X ↦ coker (ι_X)` is exact. By
`preservesHomology_cokernelFunctor`, it is enough that the components of `ι` are monomorphisms. -/
instance preservesHomology_resolution : ι.resolution.PreservesHomology :=
  ((Functor.exact_tfae ι.resolution).out 1 3).1 fun _ hS ↦ ι.shortExact_map_resolution hS

end CategoryTheory.NatTrans
