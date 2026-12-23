/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteArtinMap
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.TotallyPositive

/-!
# The kernel of the Artin symbol of a finite Galois extension on finite ideles

Let `L/K` be a finite Galois extension of number fields. Restricting the global Artin map on
finite ideles `Art_K : 𝔸_{K,f}^× → G_K^ab` to `L` gives the Artin symbol of `L/K` on finite
ideles, `a ↦ Art_K(a)|_L ∈ Gal(L/K)^ab`. This file computes its kernel and the index of that
kernel.

The kernel is the subgroup `K^×_+ · N_{L/K}(𝔸_{L,f}^×)` of finite ideles of the form `x · N(y)`
with `x ∈ Kˣ` totally positive and `y` a finite idele of `L`
(`TauCeti.GlobalNumberFields.finiteIdeleNormGroupWithTotallyPositiveUnits`). On the full idele
class group the kernel is the norm group `N_{L/K}(C_L)`
(`decompositionRestrict_absoluteGlobalArtinMap_eq_one_iff`), so a finite idele lies in the kernel
exactly when its idele, with trivial infinite components, is a norm from `C_L` modulo `Kˣ`. Such
a finite idele lies in `K^×_+ · N_{L/K}(𝔸_{L,f}^×)`
(`comap_range_ideleClassNormMap_le_finiteIdeleNormGroupWithTotallyPositiveUnits`).
Conversely, `Art_K` kills totally positive elements of `Kˣ`, and the Artin symbol of `L/K` kills
norms.

The Artin symbol of `L/K` on finite ideles is onto `Gal(L/K)^ab`
(`surjective_decompositionRestrict_comp_finiteIdeleArtinMap`). So the index of
`K^×_+ · N_{L/K}(𝔸_{L,f}^×)` in the finite ideles is the order of `Gal(L/K)^ab`, and `[L : K]`
when `L/K` is abelian.

In the language of characters: let `χ` be a homomorphism on `G_K^ab` with the same kernel as the
restriction `G_K^ab → Gal(L/K)^ab`. Then `χ ∘ Art_K` has kernel `K^×_+ · N_{L/K}(𝔸_{L,f}^×)`.
The kernel of that restriction pulls back to `G_{L'}` in `G_K`, where `L'` is the maximal abelian
subextension of `L/K`. When `L/K` is abelian, `L' = L`: this covers a character of `G_K` with
kernel `G_L`, which makes `L/K` cyclic.

## Main results

* `Units.decompositionRestrict_finiteIdeleArtinMap_eq_one_iff`,
  `TauCeti.ClassFieldTheory.ker_decompositionRestrict_comp_finiteIdeleArtinMap`: the kernel of the
  Artin symbol of `L/K` on finite ideles is `K^×_+ · N_{L/K}(𝔸_{L,f}^×)`.
* `comap_range_ideleClassNormMap_eq_finiteIdeleNormGroupWithTotallyPositiveUnits`:
  `K^×_+ · N_{L/K}(𝔸_{L,f}^×)` consists of the finite ideles whose class in `C_K` is a norm from
  `C_L`.
* `TauCeti.ClassFieldTheory.index_finiteIdeleNormGroupWithTotallyPositiveUnits`,
  `TauCeti.ClassFieldTheory.index_finiteIdeleNormGroupWithTotallyPositiveUnits_eq_finrank`: the
  index of `K^×_+ · N_{L/K}(𝔸_{L,f}^×)` is the order of `Gal(L/K)^ab`, which is `[L : K]` for
  `L/K` abelian.
* `MonoidHom.ker_comp_finiteIdeleArtinMap_of_ker_eq_decompositionRestrict`: the same kernel for
  a homomorphism on `G_K^ab` with the kernel of the restriction to `Gal(L/K)^ab`.
* `MonoidHom.finrank_eq_natCard_range_of_ker_eq_decompositionRestrict`: for `L/K`
  abelian, the order of the image of such a homomorphism is `[L : K]`.

## Provenance

The statements follow `New.abelianLift_artinMap_eq_one_iff` and
`New.index_ker_abelianLift_comp_artinMap` in `src/Lib/ClassField/Global/NormTheorems.lean` of
[lsernau/grh-lean][grh] at `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC), stated there for
the character of a cyclic extension. The proofs here are new, on Tau Ceti's global class
formation.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Global/NormTheorems.lean

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, §5, and Chapter VII, §5.
* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic
  Number Theory*, Chapter VII, §5.
-/

public noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]
  [Normal K L]

variable (K L) in
/-- **`K^×_+ · N_{L/K}(𝔸_{L,f}^×)` is the norm group on finite ideles.** For a finite normal
(hence Galois) extension `L/K` of number fields, a finite idele lies in
`K^×_+ · N_{L/K}(𝔸_{L,f}^×)` exactly when its idele, with trivial infinite components, is a norm
from `C_L` modulo `Kˣ`. -/
theorem comap_range_ideleClassNormMap_eq_finiteIdeleNormGroupWithTotallyPositiveUnits :
    (ideleClassNormMap K L).range.comap (IdeleClassGroup.ofFiniteIdele (𝓞 K) K) =
      finiteIdeleNormGroupWithTotallyPositiveUnits K L := by
  have : IsGalois K L := ⟨⟩
  refine le_antisymm comap_range_ideleClassNormMap_le_finiteIdeleNormGroupWithTotallyPositiveUnits
    (finiteIdeleNormGroupWithTotallyPositiveUnits_le_iff.mpr ⟨fun x hx ↦ ?_, fun y ↦ ?_⟩)
  · -- `Art_K` kills totally positive elements, so their classes are norms from `C_L`.
    have h := finiteIdeleArtinMap_unitEmbedding_of_isTotallyPositive hx
    rw [finiteIdeleArtinMap_apply, inv_eq_one] at h
    exact (decompositionRestrict_absoluteGlobalArtinMap_eq_one_iff K L _).mp (by simp [h])
  · exact ⟨(IdeleGroup.ofFiniteIdele (𝓞 L) L y : IdeleClassGroup (𝓞 L) L), by simp⟩

/-- **The kernel of the Artin symbol of `L/K` on finite ideles.** For a finite normal (hence
Galois) extension `L/K` of number fields, the restriction to `L` of the global Artin symbol
`Art_K(a)` of a finite idele `a` is trivial exactly when `a = x · N(y)` with `x ∈ Kˣ` totally
positive and `y` a finite idele of `L`. -/
@[simp]
theorem _root_.Units.decompositionRestrict_finiteIdeleArtinMap_eq_one_iff
    (a : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    decompositionRestrict K K L (finiteIdeleArtinMap K a) = 1 ↔
      a ∈ finiteIdeleNormGroupWithTotallyPositiveUnits K L := by
  rw [← comap_range_ideleClassNormMap_eq_finiteIdeleNormGroupWithTotallyPositiveUnits,
    finiteIdeleArtinMap_apply, map_inv, inv_eq_one,
    decompositionRestrict_absoluteGlobalArtinMap_eq_one_iff]
  simp

variable (K L) in
/-- **The kernel of the Artin symbol of `L/K` on finite ideles** is the subgroup
`K^×_+ · N_{L/K}(𝔸_{L,f}^×)`, for a finite normal (hence Galois) extension `L/K` of number
fields. -/
theorem ker_decompositionRestrict_comp_finiteIdeleArtinMap :
    ((decompositionRestrict K K L).comp (finiteIdeleArtinMap K)).ker =
      finiteIdeleNormGroupWithTotallyPositiveUnits K L :=
  Subgroup.ext fun a ↦
    MonoidHom.mem_ker.trans a.decompositionRestrict_finiteIdeleArtinMap_eq_one_iff

variable (K L) in
/-- **The norm index on finite ideles.** For a finite normal (hence Galois) extension `L/K` of
number fields, the index of `K^×_+ · N_{L/K}(𝔸_{L,f}^×)` in the finite ideles of `K` is the order
of `Gal(L/K)^ab`. -/
theorem index_finiteIdeleNormGroupWithTotallyPositiveUnits :
    (finiteIdeleNormGroupWithTotallyPositiveUnits K L).index =
      Nat.card (Group.Abelianization Gal(L/K)) := by
  rw [← ker_decompositionRestrict_comp_finiteIdeleArtinMap, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (surjective_decompositionRestrict_comp_finiteIdeleArtinMap K L),
    Subgroup.card_top]

open scoped IsMulCommutative in
variable (K L) in
/-- **The norm index on finite ideles of an abelian extension.** For a finite abelian extension
`L/K` of number fields, the index of `K^×_+ · N_{L/K}(𝔸_{L,f}^×)` in the finite ideles of `K` is
`[L : K]`. -/
theorem index_finiteIdeleNormGroupWithTotallyPositiveUnits_eq_finrank
    [IsMulCommutative Gal(L/K)] :
    (finiteIdeleNormGroupWithTotallyPositiveUnits K L).index = Module.finrank K L := by
  have : IsGalois K L := ⟨⟩
  rw [index_finiteIdeleNormGroupWithTotallyPositiveUnits,
    Nat.card_congr (Group.Abelianization.equivOfComm (H := Gal(L/K))).toEquiv.symm,
    IsGalois.card_aut_eq_finrank]

/-- **The kernel of a character on finite ideles.** Let `L/K` be a finite normal (hence Galois)
extension of number fields and `χ` a homomorphism on `G_K^ab` with the same kernel as the
restriction to `Gal(L/K)^ab`. Then the kernel of `χ ∘ Art_K` on finite ideles is
`K^×_+ · N_{L/K}(𝔸_{L,f}^×)`. For `L/K` abelian, `χ` can be the homomorphism induced by a
character of `G_K` with kernel `G_L`. -/
theorem _root_.MonoidHom.ker_comp_finiteIdeleArtinMap_of_ker_eq_decompositionRestrict
    {M : Type*} [MulOneClass M] (χ : Field.absoluteGaloisGroupAbelianization K →* M)
    (hχ : χ.ker = (decompositionRestrict K K L).ker) :
    (χ.comp (finiteIdeleArtinMap K)).ker = finiteIdeleNormGroupWithTotallyPositiveUnits K L := by
  rw [← MonoidHom.comap_ker, hχ, MonoidHom.comap_ker,
    ker_decompositionRestrict_comp_finiteIdeleArtinMap]

/-- **The degree of an abelian extension is the order of the image of a character.** Let `L/K` be a
finite abelian extension of number fields and `χ` a homomorphism on `G_K^ab` with the same kernel as
the restriction to `Gal(L/K)^ab`. Then `[L : K]` is the order of the image of `χ`. -/
theorem _root_.MonoidHom.finrank_eq_natCard_range_of_ker_eq_decompositionRestrict
    [IsMulCommutative Gal(L/K)]
    {M : Type*} [Group M] (χ : Field.absoluteGaloisGroupAbelianization K →* M)
    (hχ : χ.ker = (decompositionRestrict K K L).ker) :
    Module.finrank K L = Nat.card χ.range := by
  rw [← index_finiteIdeleNormGroupWithTotallyPositiveUnits_eq_finrank K L,
    ← χ.ker_comp_finiteIdeleArtinMap_of_ker_eq_decompositionRestrict hχ, Subgroup.index_ker,
    MonoidHom.range_comp_of_surjective _ _ (surjective_finiteIdeleArtinMap K)]

end TauCeti.ClassFieldTheory
