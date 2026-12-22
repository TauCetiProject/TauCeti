/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.FormalCompletion
import Mathlib.RingTheory.Filtration
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk

/-!
# Global sections on an adic thickening system

The rings of global sections of the levels form an inverse system. Its limit is the ring of
compatible functions on the infinitesimal neighbourhoods. On a locally Noetherian scheme,
restriction to this system detects ambient functions when every point specializes to the center.

The separation argument adapts [QPainleve's ideal-sheaf completion
file](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IdealSheaf/Completion.lean)
(Apache-2.0). See also the Krull intersection argument in [Stacks, Lemma 52.28.2](https://stacks.math.columbia.edu/tag/0EL2).
-/

public section

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace TauCeti.AlgebraicGeometry.AdicThickeningSystem

/-- The inverse system of rings of global sections, with restriction along the transition
immersions. -/
-- Keep the level rings definitionally equal to the global sections of the level schemes.
noncomputable abbrev globalSectionsDiagram (T : AdicThickeningSystem.{u}) :
    ℕᵒᵖ ⥤ CommRingCat.{u} :=
  Functor.ofOpSequence (X := fun n ↦ Γ(T.X n, ⊤)) (fun n ↦ (T.ι n).appTop)

end TauCeti.AlgebraicGeometry.AdicThickeningSystem

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- On a locally Noetherian scheme where every point specializes to the support of `I`, a
global function vanishing on every positive thickening defined by `I` is zero. -/
theorem eq_zero_of_forall_formalCompletionToScheme_appTop_eq_zero
    {X : Scheme.{u}} [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (hI : ∀ x : X, ∃ y ∈ I.support, x ⤳ y) {s : Γ(X, ⊤)}
    (hs : ∀ n : ℕ, (formalCompletion.toScheme X I n).appTop s = 0) : s = 0 := by
  simp only [formalCompletion.toScheme_def] at hs
  have germ_zero (y : X) (hy : y ∈ I.support) : X.presheaf.Γgerm y s = 0 := by
    have hproper := (I.mem_support_iff_stalkIdeal_ne_top y).mp hy
    rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ hproper, Ideal.mem_iInf]
    intro n
    cases n with
    | zero => simp
    | succ n =>
      have hy' : y ∈ ((I ^ (n + 1)).support : Set X) := by simpa using hy
      obtain ⟨z, rfl⟩ := (I ^ (n + 1)).range_subschemeι.symm ▸ hy'
      let i := (I ^ (n + 1)).subschemeι
      have hker : RingHom.ker (i.stalkMap z).hom = I.stalkIdeal (i z) ^ (n + 1) := by
        rw [Hom.ker_stalkMap_of_isClosedImmersion, ker_subschemeι, stalkIdeal_pow]
      rw [← hker, RingHom.mem_ker]
      have hres : i.app ⊤ s = 0 := hs n
      exact (i.germ_stalkMap_apply ⊤ z (TopologicalSpace.Opens.mem_top _) s).trans
        (by rw [hres, map_zero])
  apply TopCat.Presheaf.section_ext X.sheaf ⊤ s 0
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hI x
  -- Use the scheme presheaf to apply the specialization formula for germs.
  change X.presheaf.germ ⊤ x hx s = X.presheaf.germ ⊤ x hx 0
  rw [← X.presheaf.germ_stalkSpecializes (TopologicalSpace.Opens.mem_top y) hxy,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ← TopCat.Presheaf.Γgerm,
    germ_zero y hy]
  simp

end AlgebraicGeometry.Scheme.IdealSheafData
