/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.Preadditive
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Compatible maps between short complexes

A morphism of short complexes consists of three maps. When the target starts with
a kernel, the middle and last maps determine the first. Their compatibility is the
vanishing of a single difference of composites.

For Tate's two sequences this gives the underlying additive exact sequence for
compatible triples. The group action is separate. See R. Kottwitz, *B(G) for all
local and global fields*, §6.2.
-/

public section

namespace CategoryTheory.ShortComplex

variable {C : Type*} [Category* C] [Preadditive C] (S T : ShortComplex C)

/-- Forget the first component of a morphism of short complexes. -/
def homPair : (S ⟶ T) →+ (S.X₂ ⟶ T.X₂) × (S.X₃ ⟶ T.X₃) :=
  π₂.mapAddHom.prod π₃.mapAddHom

/-- The projection records the middle and last components in that order. -/
@[simp]
lemma homPair_apply (φ : S ⟶ T) : S.homPair T φ = (φ.τ₂, φ.τ₃) := (rfl)

/-- The difference of the two composites in the last square. -/
def homPairDiff : (S.X₂ ⟶ T.X₂) × (S.X₃ ⟶ T.X₃) →+ (S.X₂ ⟶ T.X₃) :=
  (Preadditive.rightComp S.X₂ T.g).comp (AddMonoidHom.fst _ _) -
    (Preadditive.leftComp T.X₃ S.g).comp (AddMonoidHom.snd _ _)

/-- Evaluate the difference by composing along the two paths of the last square. -/
@[simp]
lemma homPairDiff_apply (p : (S.X₂ ⟶ T.X₂) × (S.X₃ ⟶ T.X₃)) :
    S.homPairDiff T p = p.1 ≫ T.g - S.g ≫ p.2 := (rfl)

/-- The difference of composites is natural in both complexes. -/
lemma Hom.homPairDiff_naturality
    {S S' T T' : ShortComplex C} (a : S' ⟶ S) (b : T ⟶ T')
    (p : (S.X₂ ⟶ T.X₂) × (S.X₃ ⟶ T.X₃)) :
    S'.homPairDiff T' (a.τ₂ ≫ p.1 ≫ b.τ₂, a.τ₃ ≫ p.2 ≫ b.τ₃) =
      a.τ₂ ≫ S.homPairDiff T p ≫ b.τ₃ := by
  simp only [homPairDiff_apply, Preadditive.comp_sub, Preadditive.sub_comp,
    Category.assoc, b.comm₂₃, a.comm₂₃_assoc]

/-- A monic first arrow of the target makes the first component unique. -/
theorem homPair_injective [Mono T.f] : Function.Injective (S.homPair T) := by
  intro φ ψ h
  rw [homPair_apply, homPair_apply, Prod.mk.injEq] at h
  refine hom_ext φ ψ ((cancel_mono T.f).mp ?_) h.1 h.2
  rw [φ.comm₁₂, ψ.comm₁₂, h.1]

/-- Every commuting last square extends to a morphism if the target starts with a
kernel. The source need not be exact. -/
theorem exact_homPair_homPairDiff [Balanced C] [Mono T.f] (hT : T.Exact) :
    Function.Exact (S.homPair T) (S.homPairDiff T) := by
  intro p
  rw [homPairDiff_apply, sub_eq_zero]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := hT.lift' (S.f ≫ p.1)
      (by rw [Category.assoc, h, S.zero_assoc, Limits.zero_comp])
    exact ⟨homMk w p.1 p.2 hw h, rfl⟩
  · rintro ⟨φ, rfl⟩
    exact φ.comm₂₃

/-- Projectivity of the middle object of the source suffices for surjectivity
when the last arrow of the target is epic. -/
theorem homPairDiff_surjective [Projective S.X₂] [Epi T.g] :
    Function.Surjective (S.homPairDiff T) := by
  intro u
  exact ⟨(Projective.factorThru u T.g, 0), by simp⟩

end CategoryTheory.ShortComplex
