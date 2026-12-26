/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.TorsionPair
public import TauCeti.CategoryTheory.Triangulated.TStructure.Heart.Basic

/-!
# The torsion pair of a heart defined by a second t-structure

Let `t` and `s` be t-structures on a triangulated category with `t.le 0 ≤ s.le 0 ≤ t.le 1`. The
truncation triangle for `t` of an object of the heart of `s` lies in the heart of `s`, so it is a
short exact sequence there. Hence the objects of the heart of `s` which are `≤ 0` for `t`, and those
which are `≥ 1` for `t`, form a torsion pair of the heart of `s`.

## Main results

* `CategoryTheory.Triangulated.TStructure.torsionPair_inverseImage_heart_ι`: the torsion pair of the
  heart of `s` defined by `t`.
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Abelian Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {t s : TStructure C}

/-- Let `t` and `s` be t-structures such that `t.le 0 ≤ s.le 0` and `t.ge 1 ≤ s.ge 0`, or
equivalently `t.le 0 ≤ s.le 0 ≤ t.le 1`. Then the objects of the heart of `s` which are `≤ 0` for
`t`, and those which are `≥ 1` for `t`, form a torsion pair of the heart of `s`. -/
theorem torsionPair_inverseImage_heart_ι (hle : t.le 0 ≤ s.le 0) (hge : t.ge 1 ≤ s.ge 0) :
    TorsionPair ((t.le 0).inverseImage s.heart.ι) ((t.ge 1).inverseImage s.heart.ι) := by
  refine .of_le_rightOrthogonal (fun Y hY X f hX ↦ ?_) fun X ↦ ?_
  · exact ObjectProperty.hom_ext _ (t.zero' f.hom hX hY)
  · -- The truncation triangle of `X` for `t` lies in the heart of `s`.
    obtain ⟨A, B, hA, hB, f, g, δ, hT⟩ := t.exists_triangle_zero_one X.obj
    have hA' : s.IsLE A 0 := ⟨hle A hA⟩
    have hB' : s.IsGE B 0 := ⟨hge B hB⟩
    have : s.IsGE A 0 := s.isGE₁ _ hT 0 (by dsimp; infer_instance) (s.isGE_of_ge B (0 - 1) 0)
    have : s.IsLE B 0 := s.isLE₃ _ hT 0 (s.isLE_of_le A 0 (0 + 1)) (by dsimp; infer_instance)
    let := s.hasHeartFullSubcategory
    let S : ShortComplex s.heart.FullSubcategory :=
      .mk (X₁ := ⟨A, (s.mem_heart_iff A).2 ⟨‹_›, ‹_›⟩⟩) (X₂ := X)
        (X₃ := ⟨B, (s.mem_heart_iff B).2 ⟨‹_›, ‹_›⟩⟩) (ObjectProperty.homMk f)
        (ObjectProperty.homMk g) (ObjectProperty.hom_ext _ (comp_distTriang_mor_zero₁₂ _ hT))
    -- The objects of `S` are `A`, `X` and `B`, with their inclusion in `C`, by definition.
    exact ⟨S.X₁, S.X₃, S.f, S.g, S.zero, (s.shortExact_iff_exists_distTriang S).2 ⟨δ, hT⟩, hA, hB⟩

end CategoryTheory.Triangulated.TStructure
