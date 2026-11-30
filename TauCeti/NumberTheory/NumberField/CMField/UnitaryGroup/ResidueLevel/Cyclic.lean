/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
import TauCeti.Algebra.Group.Subgroup.CyclicCoordinate

/-!
# Cyclic enlargements of adelic residue levels

Adjoining an integral scaling whose reduction is trivial away from a selected place leaves the
other residue conditions unchanged. In particular, one can relax a level-prime condition without
relaxing any of the auxiliary conditions used to ensure trivial class stabilizers. This is the
cyclic enlargement in `New.Data.finrank_ker_one_sub_scalingGenerator_le`, in
[`New/UpperBound/Size/ShortColumns.lean` of lsernau/grh-lean at `72fead1`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean
-/

public section

open IsDedekindDomain IsLocalRing Matrix NumberField

namespace TauCeti

open integralAdelicUnitaryGroup

/-- Adjoin an integral translation `z` to a level defined by separate local residue conditions.
If `z` is trivial at the tested places other than `w i`, and normalizes the condition there,
the enlarged level is still defined by separate conditions: only at `w i` does the subgroup
change. No surjectivity or finiteness of the simultaneous reduction is required. -/
theorem residueLevel_sup_zpowers_single {E ι σ : Type*} [Field E] [NumberField E] [IsCMField E]
    [Fintype ι] [DecidableEq ι] [DecidableEq σ] {w : σ → HeightOneSpectrum (𝓞 E)}
    (H : ∀ j, Subgroup (GL ι (ResidueField ((w j).adicCompletionIntegers E))))
    (i : σ) (z : integralAdelicUnitaryGroup E ι)
    (haway : ∀ j ≠ i, residueProj E ι (w j) z = 1)
    (hn : residueProj E ι (w i) z ∈ Subgroup.normalizer (H i : Set _)) :
    residueLevel E ι w (Subgroup.pi Set.univ H) ⊔
        Subgroup.zpowers (z : finiteAdelicUnitaryGroup E ι) =
      residueLevel E ι w (Subgroup.pi Set.univ
        (Function.update H i (H i ⊔ Subgroup.zpowers (residueProj E ι (w i) z)))) := by
  have hmap (J : Subgroup (∀ j, GL ι (ResidueField ((w j).adicCompletionIntegers E)))) :
      (J.comap (residuePi E ι w)).map (integralAdelicUnitaryGroup E ι).subtype =
        residueLevel E ι w J := by
    ext g
    rw [mem_residueLevel_iff, Subgroup.mem_map]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨u.property, hu⟩, fun ⟨hg, hu⟩ ↦ ⟨⟨g, hg⟩, hu, rfl⟩⟩
  have hz := (integralAdelicUnitaryGroup E ι).subtype.map_zpowers z
  rw [Subgroup.coe_subtype] at hz
  have hcoord := Subgroup.comap_pi_sup_zpowers H (residuePi E ι w) i z
    (by simpa only [residuePi_apply] using haway) (by simpa only [residuePi_apply] using hn)
  rw [← hmap, ← hz, ← Subgroup.map_sup, hcoord, hmap, residuePi_apply]

end TauCeti
