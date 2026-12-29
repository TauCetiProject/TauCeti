/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Field.TopologicalTrdeg.Modified.Basic
import TauCeti.Analysis.Normed.Field.Amalgamation
import TauCeti.Analysis.Normed.Field.TopologicalTrdeg.Basic

/-!
# The modified topological transcendence degree in towers and after base change

The topological transcendence degree is subadditive in towers of complete algebraically closed
fields, and it does not grow after a dense compositum (Scholze, *Étale cohomology of diamonds*,
Lemma 21.3). This file proves the same two laws for the modified topological transcendence degree
`TauCeti.modifiedTopologicalTrdeg`, as Scholze states in the paragraph before Definition 21.5.
They bound the geometric transcendence dimension of composites and base changes of maps of
diamonds.

The modified degree is an infimum over complete algebraically closed extensions, so the proofs
start from such extensions `E₁` and `E₂` realizing the two degrees on the right. The amalgamation
of nonarchimedean normed fields (`TauCeti.exists_isometry_isAlgClosed`) embeds both into one
complete algebraically closed field `E`. Topological generators of `E₁` and `E₂` then generate a
closed algebraically closed subfield `F` of `E`
(`TauCeti.exists_isClosed_isAlgClosed_topologicalTrdeg_le_encard`), which contains the image of the
field on the left and so bounds its modified degree.

## Main results

* `TauCeti.modifiedTopologicalTrdeg_le_add`: in a tower `K → L → M`,
  `modifiedTopologicalTrdeg K M ≤ modifiedTopologicalTrdeg K L + modifiedTopologicalTrdeg L M`.
* `TauCeti.modifiedTopologicalTrdeg_le_of_dense_setOf_isAlgebraic`: for a commutative square
  `K → K' → L'`, `K → L → L'` in which the elements algebraic over the compositum `L(K')` are dense
  in `L'`, `modifiedTopologicalTrdeg L L' ≤ modifiedTopologicalTrdeg K K'`.

## References

* P. Scholze, *Étale cohomology of diamonds*, Lemma 21.3 and the paragraph before
  Definition 21.5.
-/

public section

open IntermediateField Topology

namespace TauCeti

section Tower

variable {K L M : Type*} [Field K] [NontriviallyNormedField L] [NormedField M] [Algebra K L]
  [Algebra K M] [NormedAlgebra L M] [IsScalarTower K L M]

/-- The tower bound for given extensions: `E₂` of `L` and `E₁` of `M`, where `E₁` is regarded as
an extension of `L` through `M`. -/
private theorem modifiedTopologicalTrdeg_le_topologicalTrdeg_add [IsUltrametricDist L]
    (E₁ E₂ : Type*) [NormedField E₁] [Algebra L E₁] [NormedAlgebra M E₁] [IsScalarTower L M E₁]
    [NormedField E₂] [Algebra K E₂] [NormedAlgebra L E₂] [IsScalarTower K L E₂] :
    modifiedTopologicalTrdeg K M ≤ topologicalTrdeg K E₂ + topologicalTrdeg L E₁ := by
  -- Topological generating sets `s` of `E₂` over `K` and `t` of `E₁` over `L`.
  obtain ⟨s, hs, hsd⟩ := (topologicalTrdeg_le_iff_exists_encard_le (K := K) (L := E₂)).mp le_rfl
  obtain ⟨t, ht, htd⟩ := (topologicalTrdeg_le_iff_exists_encard_le (K := L) (L := E₁)).mp le_rfl
  -- The composite `L → M → E₁` is isometric.
  let : NormedAlgebra L E₁ :=
    { ‹Algebra L E₁› with
      norm_smul_le r x := by
        rw [Algebra.smul_def, norm_mul, IsScalarTower.algebraMap_apply L M E₁, norm_algebraMap',
          norm_algebraMap'] }
  -- Amalgamate `E₁` and `E₂` over `L` into a complete algebraically closed field `E`.
  obtain ⟨E, _, _, f, g, _, _, _, hf, hg⟩ := exists_isometry_isAlgClosed L E₁ E₂
  let : Algebra K E := Algebra.compHom E (algebraMap K L)
  have : IsScalarTower K L E := .of_algebraMap_eq fun _ ↦ rfl
  -- The images of `s` and `t` generate a closed algebraically closed field `F` of small degree.
  obtain ⟨F, hF, hFc, hFa, hFtr, -⟩ :=
    exists_isClosed_isAlgClosed_topologicalTrdeg_le_encard (K := K) (g '' s ∪ f '' t)
  -- `F` contains the image of `E₂`, hence of `L` ...
  have hgF : ∀ y, g y ∈ F := fun y ↦
    (g.restrictScalars K).fieldRange_le_of_dense_setOf_isAlgebraic_adjoin hg.continuous hsd hFc
      (Set.subset_union_left.trans hF) (AlgHom.mem_fieldRange.mpr ⟨y, rfl⟩)
  have hLF : ∀ x : L, algebraMap L E x ∈ F := fun x ↦ g.commutes x ▸ hgF _
  -- ... so, as an intermediate field over `L`, it contains `t` and hence the image of `E₁`.
  -- This intermediate field has the carrier and field structure of `F`.
  have : IsAlgClosed (F.toSubfield.toIntermediateField hLF) := hFa
  have hfF : ∀ y, f y ∈ F := fun y ↦
    f.fieldRange_le_of_dense_setOf_isAlgebraic_adjoin hf.continuous htd
      (F := F.toSubfield.toIntermediateField hLF) hFc (Set.subset_union_right.trans hF)
      (AlgHom.mem_fieldRange.mpr ⟨y, rfl⟩)
  -- The isometric embedding `M → E₁ → E` over `K` lands in `F`. By definition, the function
  -- underlying `φ` is `f ∘ algebraMap M E₁`, and composing the corestriction of `φ` to `F` with
  -- the inclusion `Subtype.val` of `F` gives back `φ`.
  let φ : M →ₐ[K] E :=
    { f.toRingHom.comp (algebraMap M E₁) with
      commutes' x := by
        simp [IsScalarTower.algebraMap_apply K L M, ← IsScalarTower.algebraMap_apply L M E₁,
          IsScalarTower.algebraMap_apply K L E] }
  have hφ : IsInducing φ :=
    (hf.comp (algebraMap_isometry M E₁)).isUniformInducing.isInducing
  calc modifiedTopologicalTrdeg K M ≤ topologicalTrdeg K F :=
        modifiedTopologicalTrdeg_le_topologicalTrdeg_of_algHom
          (φ.codRestrict F.toSubalgebra fun _ ↦ hfF _ : M →ₐ[K] F)
          (IsInducing.subtypeVal.of_comp_iff.mp hφ)
    _ ≤ (g '' s ∪ f '' t).encard := hFtr
    _ ≤ topologicalTrdeg K E₂ + topologicalTrdeg L E₁ := (Set.encard_union_le _ _).trans <|
        add_le_add ((Set.encard_image_le _ _).trans hs) ((Set.encard_image_le _ _).trans ht)

/-- **Modified topological transcendence degree in a tower.** For a tower `K → L → M` of fields
with `L` nontrivially normed and `L → M` isometric,
`modifiedTopologicalTrdeg K M ≤ modifiedTopologicalTrdeg K L + modifiedTopologicalTrdeg L M`.
No field needs to be complete or algebraically closed, and `K` carries no norm. -/
theorem modifiedTopologicalTrdeg_le_add :
    modifiedTopologicalTrdeg K M ≤ modifiedTopologicalTrdeg K L + modifiedTopologicalTrdeg L M := by
  by_cases hL : IsUltrametricDist L
  swap
  · simp [modifiedTopologicalTrdeg_eq_top_of_not_isUltrametricDist hL]
  rcases eq_or_ne (modifiedTopologicalTrdeg K L) ⊤ with h₁ | h₁
  · simp [h₁]
  rcases eq_or_ne (modifiedTopologicalTrdeg L M) ⊤ with h₂ | h₂
  · simp [h₂]
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp h₁
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp h₂
  rw [← ha, ← hb]
  -- Extensions `E₂` of `L` and `E₁` of `M` realizing the two degrees.
  obtain ⟨E₂, _, _, _, _, _, _, _, hE₂⟩ := modifiedTopologicalTrdeg_le_natCast_iff.mp ha.ge
  obtain ⟨E₁, _, _, _, _, _, _, _, hE₁⟩ := modifiedTopologicalTrdeg_le_natCast_iff.mp hb.ge
  exact (modifiedTopologicalTrdeg_le_topologicalTrdeg_add E₁ E₂).trans (add_le_add hE₂ hE₁)

end Tower

section Compositum

variable {K K' L L' : Type*} [Field K] [NontriviallyNormedField K'] [Field L] [NormedField L']
  [Algebra K K'] [Algebra K L] [Algebra K L'] [NormedAlgebra K' L'] [Algebra L L']
  [IsScalarTower K K' L'] [IsScalarTower K L L']

/-- **Modified topological transcendence degree after a dense compositum.** Consider a commutative
square of field extensions `K → K' → L'` and `K → L → L'`, with `K'` nontrivially normed and
`K' → L'` isometric. If the elements of `L'` algebraic over the compositum
`L(K')` are dense in `L'`, then `modifiedTopologicalTrdeg L L' ≤ modifiedTopologicalTrdeg K K'`.
No field needs to be complete or algebraically closed, and `K` and `L` carry no norm. -/
theorem modifiedTopologicalTrdeg_le_of_dense_setOf_isAlgebraic
    (hd : Dense {y : L' | IsAlgebraic (adjoin L (Set.range (algebraMap K' L'))) y}) :
    modifiedTopologicalTrdeg L L' ≤ modifiedTopologicalTrdeg K K' := by
  by_cases hK' : IsUltrametricDist K'
  swap
  · simp [modifiedTopologicalTrdeg_eq_top_of_not_isUltrametricDist hK']
  rcases eq_or_ne (modifiedTopologicalTrdeg K K') ⊤ with h | h
  · simp [h]
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp h
  rw [← ha]
  -- An extension `E₁` of `K'` realizing its degree, with a topological generating set `s`.
  obtain ⟨E₁, _, _, _, _, _, _, _, hE₁⟩ := modifiedTopologicalTrdeg_le_natCast_iff.mp ha.ge
  obtain ⟨s, hs, hsd⟩ := topologicalTrdeg_le_iff_exists_encard_le.mp hE₁
  -- Amalgamate `E₁` and `L'` over `K'` into a complete algebraically closed field `E`.
  obtain ⟨E, _, _, f, g, _, _, _, hf, hg⟩ := exists_isometry_isAlgClosed K' E₁ L'
  let : Algebra L' E := g.toRingHom.toAlgebra
  let : Algebra L E := Algebra.compHom E (algebraMap L L')
  have : IsScalarTower L L' E := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra K E := Algebra.compHom E (algebraMap K K')
  have : IsScalarTower K K' E := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K L E := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K K' E, IsScalarTower.algebraMap_apply L L' E,
      ← IsScalarTower.algebraMap_apply K L L', IsScalarTower.algebraMap_apply K K' L']
    exact (g.commutes _).symm
  -- The image of `s` generates a closed algebraically closed field `F` over `L` of small degree.
  obtain ⟨F, hF, hFc, hFa, hFtr, -⟩ :=
    exists_isClosed_isAlgClosed_topologicalTrdeg_le_encard (K := L) (f '' s)
  -- `F` contains the image of `E₁`. Restricting scalars changes neither the carrier nor the field
  -- structure of `F`.
  have : IsAlgClosed (F.restrictScalars K) := hFa
  have hfF : ∀ y, f y ∈ F := fun y ↦
    (f.restrictScalars K).fieldRange_le_of_dense_setOf_isAlgebraic_adjoin hf.continuous hsd
      (F := F.restrictScalars K) hFc hF (AlgHom.mem_fieldRange.mpr ⟨y, rfl⟩)
  -- Hence `F` contains the image of `K'` and of `L`, so the image of `L'` by density.
  have hgF : ∀ y, g y ∈ F := fun y ↦
    (IsScalarTower.toAlgHom L L' E).fieldRange_le_of_dense_setOf_isAlgebraic_adjoin
      hg.continuous hd hFc
      (by
        rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
        -- Both `g` and `f` send the image of `c ∈ K'` to the image of `c` in `E`.
        exact (f.commutes c ▸ g.commutes c) ▸ hfF _)
      (AlgHom.mem_fieldRange.mpr ⟨y, rfl⟩)
  -- The algebra map `L' → E` is `g` by definition, so composing the corestriction of
  -- `IsScalarTower.toAlgHom L L' E` to `F` with the inclusion `Subtype.val` of `F` gives `g`.
  calc modifiedTopologicalTrdeg L L' ≤ topologicalTrdeg L F :=
        modifiedTopologicalTrdeg_le_topologicalTrdeg_of_algHom
          ((IsScalarTower.toAlgHom L L' E).codRestrict F.toSubalgebra hgF : L' →ₐ[L] F)
          (IsInducing.subtypeVal.of_comp_iff.mp hg.isUniformInducing.isInducing)
    _ ≤ (f '' s).encard := hFtr
    _ ≤ a := (Set.encard_image_le _ _).trans hs

end Compositum

end TauCeti
