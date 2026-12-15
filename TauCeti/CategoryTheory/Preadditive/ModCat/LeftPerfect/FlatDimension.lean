/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Filtered.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Dimension

import Mathlib.Algebra.Category.Grp.AB
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import TauCeti.CategoryTheory.Preadditive.ModCat.FiniteFree
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Colimits
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Lazard

/-!
# Projectivity of flat modules and flat dimension

Let `C` be an essentially small preadditive category. This file proves that the following
conditions on the left modules over `C` are equivalent
(`TauCeti.ModCat.flat_projective_tfae`):

1. every flat module is projective;
2. every module has equal flat and projective dimensions;
3. for every `n : ℕ`, a small filtered colimit of modules of projective dimension `≤ n` has
   projective dimension `≤ n`;
4. a small filtered colimit of projective modules is projective.

Conditions 2, 3 and 4 are the homological conditions (3), (4) and (5) of Bass's Theorem P,
and condition 1 is condition (1) of Simson's Theorem 5.4 (for the opposite category, since
Simson's modules are covariant functors). Bass and Simson show that these conditions
characterize left perfect rings and categories; this file proves only their mutual
equivalence, which needs no ring-theoretic input.

## Proof

If every flat module is projective, then a module of flat dimension `≤ n` has projective
dimension `≤ n` (`TauCeti.ModCat.hasProjectiveDimensionLT_of_flat_projective`): along
`0 → K → P → F → 0` with `P` projective, both dimensions drop by one from `F` to `K`, so
induction reduces to flat modules. Hence flat and projective dimensions agree
(`TauCeti.ModCat.flatDimension_eq_projectiveDimension_of_flat_projective`). Since `Tor`
commutes with filtered colimits, flat dimension `≤ n` passes to filtered colimits
(`TauCeti.ModCat.HasFlatDimensionLT.of_isColimit`), which shows that condition 2 implies
condition 3, as in Bass's proof that (3) implies (4) in Theorem P. Condition 4 is the case
`n = 0` of condition 3. Finally, by Lazard's theorem (`TauCeti.ModCat.Flat.ind_isFiniteFree`),
every flat module is a small filtered colimit of finite sums of representable modules, which are
projective, so condition 4 implies condition 1.

## References

* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488, Theorem P, pp. 467–468, and the proof of
  (3) ⇒ (4) ⇒ (5) on p. 468.
* D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
  Fund. Math. 96 (1977), 91–116, Theorem 5.4, p. 108.
* D. Lazard, *Autour de la platitude*, Bull. Soc. Math. France 97 (1969), 81–128,
  Théorème 1.2, pp. 84–85, (i) ⇒ (iii).
-/

public section

noncomputable section

open CategoryTheory Limits

universe v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]

/-- If every flat module is projective, then a module of flat dimension `< n` has projective
dimension `< n`. -/
theorem hasProjectiveDimensionLT_of_flat_projective
    (h : ∀ M : ModCat.{v} C, M.Flat → Projective M) (F : ModCat.{v} C) (n : ℕ)
    [F.HasFlatDimensionLT n] : HasProjectiveDimensionLT F n := by
  induction n generalizing F with
  | zero => exact ((hasFlatDimensionLT_zero_iff_isZero F).1 ‹_›).hasProjectiveDimensionLT_zero
  | succ n ih =>
    cases n with
    | zero =>
      exact projective_iff_hasProjectiveDimensionLT_one.1
        (h F ((flat_iff_hasFlatDimensionLE_zero F).2 ‹_›))
    | succ n =>
      -- Shift along `0 → K → P → F → 0` with `P` projective.
      have hS := Projective.kernelShortComplex_shortExact F
      have : HasFlatDimensionLT (Projective.kernelShortComplex F).X₁ (n + 1) :=
        (hS.hasFlatDimensionLT_X₃_iff n).1 ‹_›
      exact (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).2 (ih _)

/-- If every flat module is projective, then every module has equal flat and projective
dimensions. -/
theorem flatDimension_eq_projectiveDimension_of_flat_projective
    (h : ∀ M : ModCat.{v} C, M.Flat → Projective M) (F : ModCat.{v} C) :
    F.flatDimension = projectiveDimension F :=
  (flatDimension_le_projectiveDimension F).antisymm <|
    (projectiveDimension_le_flatDimension_iff F).2 fun n _ ↦
      hasProjectiveDimensionLT_of_flat_projective h F n

/-- Over an essentially small preadditive category, the following are equivalent:
1. every flat module is projective;
2. every module has equal flat and projective dimensions;
3. for every `n : ℕ`, a small filtered colimit of modules of projective dimension `≤ n` has
   projective dimension `≤ n`;
4. a small filtered colimit of projective modules is projective. -/
theorem flat_projective_tfae :
    List.TFAE
      [∀ M : ModCat.{v} C, M.Flat → Projective M,
        ∀ M : ModCat.{v} C, M.flatDimension = projectiveDimension M,
        ∀ (n : ℕ) (J : Type v) [SmallCategory J] [IsFiltered J] (D : J ⥤ ModCat.{v} C),
          (∀ j, HasProjectiveDimensionLE (D.obj j) n) → HasProjectiveDimensionLE (colimit D) n,
        ∀ (J : Type v) [SmallCategory J] [IsFiltered J] (D : J ⥤ ModCat.{v} C),
          (∀ j, Projective (D.obj j)) → Projective (colimit D)] := by
  tfae_have 1 → 2 := flatDimension_eq_projectiveDimension_of_flat_projective
  tfae_have 2 → 3 := fun h n J _ _ D hD ↦ by
    have (j : J) : (D.obj j).HasFlatDimensionLE n := by
      rw [← flatDimension_le_iff, h, projectiveDimension_le_iff]
      exact hD j
    have := HasFlatDimensionLT.of_isColimit (colimit.isColimit D) (n + 1)
    rw [← projectiveDimension_le_iff, ← h, flatDimension_le_iff]
    exact this
  tfae_have 3 → 4 := fun h J _ _ D hD ↦ by
    simp only [projective_iff_hasProjectiveDimensionLE_zero] at hD ⊢
    exact h 0 J D hD
  tfae_have 4 → 1 := fun h M _ ↦ by
    -- By Lazard's theorem, `M` is a small filtered colimit of finite free modules.
    obtain ⟨J, _, _, pres, hJ⟩ := Flat.ind_isFiniteFree (F := M)
    have := h J pres.diag fun j ↦ projective_of_isFiniteFree (hJ j)
    exact Projective.of_iso ((colimit.isColimit _).coconePointUniqueUpToIso pres.isColimit) this
  tfae_finish

end TauCeti.ModCat
