/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Pi.Map
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Compactness of the adelic quotient of a rational subspace

Let `K` be a number field with adele ring `𝔸[K]`, let `ι` be a type and let `Z` be a
`K`-subspace of `ι → K`. Its *adelic points* `Z(𝔸)` are the `𝔸[K]`-span of the coordinatewise
image of `Z` in `ι → 𝔸[K]`, and its *rational points* `Z(K)` are the image of `Z` itself, an
additive subgroup of `Z(𝔸)`. When `Z` is finite-dimensional, the quotient `Z(𝔸) / Z(K)` is
compact.

A basis `b₁, …, b_d` of `Z` makes every adelic point a combination `∑ aⱼ bⱼ` with `aⱼ ∈ 𝔸[K]`.
Translating each coefficient by an element of `K` into the compact set of representatives of
`𝔸[K] / K` moves the point by a rational point into the image of a compact box `D^d` under the
continuous map `a ↦ ∑ aⱼ bⱼ`. When `ι` is finite every subspace is finite-dimensional, so the
compactness holds for all subspaces of `K^ι`.

## Main definitions

* `Submodule.adelicPoints`: the adelic points `Z(𝔸)` of a subspace `Z`.
* `Submodule.rationalPoints`: the rational points `Z(K)` as a subgroup of `Z(𝔸)`.

## Main results

* `Submodule.adelicPoints_le_iff`: `Z(𝔸)` lies in an `𝔸[K]`-submodule exactly when the images
  of the vectors of `Z` do.
* `Submodule.adelicPoints_map_mulVecLin`: a rational matrix maps the adelic points of `Z` onto those
  of the image of `Z`.
* `Submodule.adelicPoints_pi_bot`: the adelic points of the subspace of vectors vanishing on
  `S ⊆ ι` are the adelic vectors vanishing on `S`, for `ι` finite.
* `Submodule.star_comp_dotProduct_mulVec_comp_eq_zero`: the sesquilinear pairing of a matrix
  over `K` that vanishes on `Z` vanishes, after mapping the matrix to `R`, on the images of
  `Z(𝔸)` under a ring homomorphism `F : 𝔸[K] →+* R` whose composite
  `F.comp (algebraMap K 𝔸[K])` with the embedding of `K` commutes with `star`.
* `Submodule.adelicPoints_span`, `Submodule.mem_adelicPoints_span_range_iff`: the adelic points
  of the span of a set of vectors are the `𝔸[K]`-span of their images, and for finitely many vectors
  their adelic combinations.
* `Submodule.mem_adelicPoints_iff_exists_sum_smul`: the adelic points of `Z` are the
  `𝔸[K]`-combinations of the images of a basis of `Z`.
* `Submodule.exists_isCompact_forall_exists_sub_mem_rationalPoints`: a compact set of
  representatives for `Z(𝔸) / Z(K)`.
* `Submodule.compactSpace_adelicPoints_quotient`: the quotient `Z(𝔸) / Z(K)` is compact.

## References

* The statement is the compactness of `Z(𝔸)/Z(E)` used by the formal proof in the folder `grh`
  of https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207
  (`New.Space.adelicPoints`, `New.Space.ratPoints`,
  `New.Space.compactSpace_adelicPoints_quotient`).
* It extends `TauCeti.GlobalNumberFields.compactSpace_quotient_principalSubgroup`, the case of
  the line.

## Provenance

`Submodule.adelicPoints_span` and `Submodule.mem_adelicPoints_span_range_iff` are ported from the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/Lib/Weil/DualPair/ShortIsotropicVectors.lean`, lines 263-273
(`New.Space.mem_adelicPoints_span_range_iff`). There the span identity is an intermediate step of
the membership criterion; here it is stated separately for any set of vectors.
-/

public section

open NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing Pointwise

namespace Submodule

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

/-- The *adelic points* `Z(𝔸)` of a `K`-subspace `Z` of `ι → K`: the `𝔸[K]`-span in
`ι → 𝔸[K]` of the coordinatewise images `i ↦ algebraMap K 𝔸[K] (z i)` of the vectors `z ∈ Z`. -/
noncomputable def adelicPoints (Z : Submodule K (ι → K)) : Submodule 𝔸[K] (ι → 𝔸[K]) :=
  span 𝔸[K] (Z.map ((Algebra.linearMap K 𝔸[K]).compLeft ι))

/-- The *rational points* `Z(K)` of a `K`-subspace `Z` of `ι → K`, as an additive subgroup of
its adelic points: the coordinatewise images of the vectors of `Z`. -/
noncomputable def rationalPoints (Z : Submodule K (ι → K)) : AddSubgroup Z.adelicPoints :=
  (Z.map ((Algebra.linearMap K 𝔸[K]).compLeft ι)).toAddSubgroup.comap
    Z.adelicPoints.subtype.toAddMonoidHom

/-- The coordinatewise image of a vector of `Z` is an adelic point of `Z`. -/
theorem algebraMap_comp_mem_adelicPoints {Z : Submodule K (ι → K)} {z : ι → K} (hz : z ∈ Z) :
    (fun i ↦ algebraMap K 𝔸[K] (z i)) ∈ Z.adelicPoints :=
  subset_span ⟨z, hz, rfl⟩

/-- The adelic points of `Z` lie in an `𝔸[K]`-submodule `N` of `ι → 𝔸[K]` if and only if the
coordinatewise images of all vectors of `Z` do. -/
theorem adelicPoints_le_iff {Z : Submodule K (ι → K)} {N : Submodule 𝔸[K] (ι → 𝔸[K])} :
    Z.adelicPoints ≤ N ↔ ∀ z ∈ Z, (fun i ↦ algebraMap K 𝔸[K] (z i)) ∈ N :=
  span_le.trans ⟨fun h z hz ↦ h ⟨z, hz, rfl⟩, fun h _ ⟨z, hz, hx⟩ ↦ hx ▸ h z hz⟩

/-- Taking adelic points is monotone in the subspace. -/
theorem adelicPoints_mono {Z W : Submodule K (ι → K)} (h : Z ≤ W) :
    Z.adelicPoints ≤ W.adelicPoints :=
  adelicPoints_le_iff.mpr fun _ hz ↦ algebraMap_comp_mem_adelicPoints (h hz)

open Matrix in
/-- The adelic points of the image of a subspace `Z` under a rational matrix `M` are the image under
`M` of the adelic points of `Z`. -/
theorem adelicPoints_map_mulVecLin [Fintype ι] {κ : Type*} (Z : Submodule K (ι → K))
    (M : Matrix κ ι K) :
    (Z.map M.mulVecLin).adelicPoints =
      Z.adelicPoints.map (M.map (algebraMap K 𝔸[K])).mulVecLin := by
  have h (z : ι → K) : (fun i ↦ algebraMap K 𝔸[K] ((M *ᵥ z) i)) =
      M.map (algebraMap K 𝔸[K]) *ᵥ fun i ↦ algebraMap K 𝔸[K] (z i) :=
    funext (RingHom.map_mulVec _ M z)
  refine le_antisymm (adelicPoints_le_iff.2 ?_) (map_le_iff_le_comap.2 (adelicPoints_le_iff.2 ?_))
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, algebraMap_comp_mem_adelicPoints hz, (h z).symm⟩
  · intro z hz
    rw [mem_comap, mulVecLin_apply, ← h]
    exact algebraMap_comp_mem_adelicPoints (mem_map_of_mem hz)

/-- For `ι` finite, the adelic points of the subspace of the vectors vanishing on `S ⊆ ι` are
the adelic vectors vanishing on `S`. -/
theorem adelicPoints_pi_bot [Finite ι] (S : Set ι) :
    (pi S fun _ ↦ ⊥ : Submodule K (ι → K)).adelicPoints = pi S fun _ ↦ ⊥ := by
  rw [adelicPoints, map_coe]
  exact span_image_map_pi_bot (algebraMap K 𝔸[K]) S

/-- For `ι` finite, an adelic vector is an adelic point of the subspace of the vectors vanishing
on `S ⊆ ι` if and only if it vanishes on `S`. -/
theorem mem_adelicPoints_pi_bot_iff [Finite ι] {S : Set ι} {a : ι → 𝔸[K]} :
    a ∈ (pi S fun _ ↦ (⊥ : Submodule K K)).adelicPoints ↔ ∀ r ∈ S, a r = 0 := by
  simp [adelicPoints_pi_bot, mem_pi]

open Matrix in
/-- If the pairing `(u, v) ↦ star u ⬝ᵥ J *ᵥ v` of a matrix `J` over `K` vanishes on `Z`, and the
composite `f = F.comp (algebraMap K 𝔸[K])` of a ring homomorphism `F` out of the adeles with the
embedding of `K` commutes with `star` (`f (star c) = star (f c)` for `c : K`), then the pairing of
`J.map f` vanishes on the images under `F` of the adelic points of `Z`:
`star (F ∘ b) ⬝ᵥ J.map f *ᵥ (F ∘ a) = 0` for `a, b ∈ Z(𝔸)`. -/
theorem star_comp_dotProduct_mulVec_comp_eq_zero [Star K] [Fintype ι] (Z : Submodule K (ι → K))
    {R : Type*} [CommSemiring R] [StarRing R] (F : 𝔸[K] →+* R)
    (hF : ∀ c : K, F.comp (algebraMap K 𝔸[K]) (star c) = star (F.comp (algebraMap K 𝔸[K]) c))
    {J : Matrix ι ι K} (hZ : ∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ J *ᵥ η = 0)
    {a b : ι → 𝔸[K]} (ha : a ∈ Z.adelicPoints) (hb : b ∈ Z.adelicPoints) :
    star (F ∘ b) ⬝ᵥ J.map (F.comp (algebraMap K 𝔸[K])) *ᵥ (F ∘ a) = 0 := by
  -- `Z(𝔸)` maps under `F` into the `R`-span of the images of `Z`.
  have h_le : Z.adelicPoints ≤ (span R ((F.comp (algebraMap K 𝔸[K]) ∘ ·) '' Z)).comap
      (F.toSemilinearMap.compLeftSemilinear ι) :=
    adelicPoints_le_iff.2 fun z hz ↦ subset_span ⟨z, hz, by ext; simp⟩
  have h_map {c : ι → 𝔸[K]} (hc : c ∈ Z.adelicPoints) :
      F ∘ c ∈ span R ((F.comp (algebraMap K 𝔸[K]) ∘ ·) '' Z) := by
    convert mem_comap.1 (h_le hc) using 1
    ext; simp
  exact (F.comp (algebraMap K 𝔸[K])).star_dotProduct_map_mulVec_eq_zero_of_mem_span hF hZ
    (h_map ha) (h_map hb)

/-- An adelic point of `Z` is a rational point if and only if it is the coordinatewise image of
a vector of `Z`. -/
@[simp]
theorem mem_rationalPoints_iff {Z : Submodule K (ι → K)} {x : Z.adelicPoints} :
    x ∈ Z.rationalPoints ↔ ∃ z ∈ Z, (fun i ↦ algebraMap K 𝔸[K] (z i)) = (x : ι → 𝔸[K]) :=
  Iff.rfl

/-- The adelic points of the span of a set `S` of vectors are the `𝔸[K]`-span of the
coordinatewise images of the vectors of `S`. -/
theorem adelicPoints_span {S : Set (ι → K)} :
    (span K S).adelicPoints = span 𝔸[K] ((fun z i ↦ algebraMap K 𝔸[K] (z i)) '' S) := by
  have h_map : ⇑((Algebra.linearMap K 𝔸[K]).compLeft ι) = fun z i ↦ algebraMap K 𝔸[K] (z i) := by
    ext z i
    simp only [LinearMap.compLeft_apply, Function.comp_apply, Algebra.linearMap_apply]
  rw [adelicPoints, map_span, span_span_of_tower, h_map]

/-- The adelic points of the span of finitely many vectors `z i` are the adelic combinations
`∑ i, c i • z i` of the `z i`. -/
theorem mem_adelicPoints_span_range_iff {κ : Type*} [Fintype κ] {z : κ → ι → K}
    {a : ι → 𝔸[K]} :
    a ∈ (span K (Set.range z)).adelicPoints ↔
      ∃ c : κ → 𝔸[K], ∑ i, c i • (fun k ↦ algebraMap K 𝔸[K] (z i k)) = a := by
  rw [adelicPoints_span, ← Set.range_comp, mem_span_range_iff_exists_fun]
  rfl

/-- The adelic points of `Z` are the `𝔸[K]`-combinations of the coordinatewise images of a
basis `b` of `Z`. -/
theorem mem_adelicPoints_iff_exists_sum_smul {Z : Submodule K (ι → K)} {d : Type*}
    [Fintype d] (b : Module.Basis d K Z) {x : ι → 𝔸[K]} :
    x ∈ Z.adelicPoints ↔
      ∃ a : d → 𝔸[K], ∑ j, a j • (fun i ↦ algebraMap K 𝔸[K] ((b j : ι → K) i)) = x := by
  have h_span : span K (Set.range (Z.subtype ∘ b)) = Z := by
    rw [Set.range_comp, span_image, b.span_eq, map_subtype_top]
  simpa only [h_span, Function.comp_apply, Submodule.subtype_apply] using
    mem_adelicPoints_span_range_iff (z := Z.subtype ∘ b) (a := x)

/-- **A compact set of representatives for `Z(𝔸) / Z(K)`.** For a finite-dimensional subspace `Z`
of `ι → K` there is a compact set `C` of adelic points of `Z` such that every adelic point of `Z`
is a rational point plus an element of `C`. -/
theorem exists_isCompact_forall_exists_sub_mem_rationalPoints (Z : Submodule K (ι → K))
    [FiniteDimensional K Z] :
    ∃ C : Set Z.adelicPoints, IsCompact C ∧
      ∀ x : Z.adelicPoints, ∃ y ∈ Z.rationalPoints, x - y ∈ C := by
  classical
  obtain ⟨D, hD, hcover⟩ := exists_isCompact_forall_exists_sub_algebraMap_mem K
  let b := Module.finBasis K Z
  let v : Fin (Module.finrank K Z) → ι → 𝔸[K] := fun j i ↦ algebraMap K 𝔸[K] ((b j : ι → K) i)
  let F : (Fin (Module.finrank K Z) → 𝔸[K]) → Z.adelicPoints := fun a ↦
    ⟨∑ j, a j • v j, (mem_adelicPoints_iff_exists_sum_smul b).mpr ⟨a, rfl⟩⟩
  have hF : Continuous F := (continuous_finsetSum _ fun j _ ↦
    (continuous_apply j).smul continuous_const).subtype_mk _
  refine ⟨F '' Set.univ.pi fun _ ↦ D, (isCompact_univ_pi fun _ ↦ hD).image hF, fun x ↦ ?_⟩
  obtain ⟨a, ha⟩ := (mem_adelicPoints_iff_exists_sum_smul b).mp x.property
  choose k hk using fun j ↦ hcover (a j)
  -- The rational point to subtract is the image of `w = ∑ kⱼ bⱼ ∈ Z`.
  let w : ι → K := ∑ j, k j • (b j : ι → K)
  have hw : w ∈ Z := Z.sum_mem fun j _ ↦ Z.smul_mem _ (b j).property
  refine ⟨⟨_, algebraMap_comp_mem_adelicPoints hw⟩, mem_rationalPoints_iff.mpr ⟨w, hw, rfl⟩,
    fun j ↦ a j - algebraMap K 𝔸[K] (k j), fun j _ ↦ hk j, Subtype.ext ?_⟩
  -- Both sides are `∑ (aⱼ - kⱼ) • vⱼ`; the image of `w` is `∑ kⱼ • vⱼ`.
  have hwv : (fun i ↦ algebraMap K 𝔸[K] (w i)) = ∑ j, algebraMap K 𝔸[K] (k j) • v j := by
    ext i
    simp [w, v, Finset.sum_apply, Algebra.smul_def]
  simp only [F, v, AddSubgroupClass.coe_sub, hwv, ← ha, sub_smul, Finset.sum_sub_distrib]

/-- **The adelic quotient of a rational subspace is compact.** For a finite-dimensional subspace
`Z` of `ι → K`, the quotient `Z(𝔸) / Z(K)` of its adelic points by its rational points is
compact. -/
instance compactSpace_adelicPoints_quotient (Z : Submodule K (ι → K)) [FiniteDimensional K Z] :
    CompactSpace (Z.adelicPoints ⧸ Z.rationalPoints) := by
  obtain ⟨C, hC, hcover⟩ := Z.exists_isCompact_forall_exists_sub_mem_rationalPoints
  have hCZ : C + (Z.rationalPoints : Set Z.adelicPoints) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦
      let ⟨y, hy, hxy⟩ := hcover x
      ⟨x - y, hxy, y, hy, sub_add_cancel x y⟩
  exact QuotientAddGroup.compactSpace_of_isCompact_add_eq_univ hC hCZ

end Submodule
