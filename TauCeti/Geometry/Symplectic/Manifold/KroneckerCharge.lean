/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.LocalEvaluation
public import TauCeti.Analysis.Complex.UnitDisc.Retraction
public import TauCeti.Geometry.Symplectic.Manifold.SectionZeroCharge
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Disjoint
import TauCeti.Data.Set.Lattice

/-!
# Charges of discs from a relative cohomology class

Let `Z` be a subset of a space `Y`. Taubes's reconstruction of pseudoholomorphic curves takes as
input an integer for every disc `σ : 𝔻 → Y` whose preimage `σ⁻¹(Z)` is compact, subject to the laws
of a positive cohomology assignment (`TauCeti.PositiveCohomologyAssignment`). This file produces
such integers from any relative class `c ∈ H²(Y, Y ∖ Z; ℤ)`.

**The relative class of a disc.** The disc `𝔻` carries the orientation of `ℂ`, and its fundamental
class `[𝔻]_A ∈ H₂(𝔻, 𝔻 ∖ A; ℤ)` along the compact set `A = σ⁻¹(Z)`
(`TauCeti.HomologicalOrientation.fundamentalClassOn`) is pushed forward by the map of pairs
`σ : (𝔻, 𝔻 ∖ A) ⟶ (Y, Y ∖ Z)` to the class

`σ_*[𝔻]_A ∈ H₂(Y, Y ∖ Z; ℤ)`

(`ContinuousMap.relativeDiscClass`). It obeys, as an identity of homology classes, all the laws of
a positive cohomology assignment other than positivity:

* **vacuum**: it vanishes when `σ` misses `Z` (`ContinuousMap.relativeDiscClass_eq_zero`), since it
  then factors through `H₂(𝔻, 𝔻) = 0`;
* **homotopy**: it is constant along a homotopy whose total preimage of `Z` is compact
  (`ContinuousMap.relativeDiscClass_eq_of_homotopy`): the homotopy is a homotopy of maps of pairs
  `(𝔻, 𝔻 ∖ S) ⟶ (Y, Y ∖ Z)`, for `S` the projection of that preimage to `𝔻`;
* **degree**: it multiplies by the degree of a proper reparametrization `θ : 𝔻 → 𝔻`
  (`ContinuousMap.relativeDiscClass_comp`), because `θ_*[𝔻]_{θ⁻¹(A)} = deg θ • [𝔻]_A`
  (`TauCeti.HomologicalOrientation.localHomologyMap_fundamentalClassOn_preimage`);
* **additivity**: it is the sum of the classes of finitely many disjoint subdiscs containing
  `σ⁻¹(Z)`, parametrized by orientation-preserving open embeddings `𝔻 → 𝔻`
  (`ContinuousMap.relativeDiscClass_eq_sum_of_isOpenEmbedding`), in particular of round subdiscs
  (`ContinuousMap.relativeDiscClass_eq_sum`), because the fundamental class along `A` splits along
  them (`TauCeti.HomologicalOrientation.`
  `fundamentalClassOn_eq_sum_localHomologyMap_of_isOpenEmbedding`).

**The charge of a relative class.** Pairing with a class `c ∈ H²(Y, Y ∖ Z; ℤ)` turns these laws
into the laws of an integer assignment: the **charge** `TauCeti.relativeCharge c σ` is the Kronecker
pairing `⟨c, σ_*[𝔻]_A⟩ = ⟨σ^* c, [𝔻]_A⟩`, the relative Euler degree of `c` along `σ`. It is additive
in `c` (`TauCeti.relativeCharge_add`, `TauCeti.relativeCharge_zsmul`, `TauCeti.relativeCharge_sum`)
and obeys the vacuum, homotopy, degree and additivity laws for every `c`
(`TauCeti.relativeCharge_eq_zero`, `TauCeti.relativeCharge_eq_of_homotopy`,
`TauCeti.relativeCharge_comp`, `TauCeti.relativeCharge_eq_sum`). When it is positive on the
nonconstant pseudoholomorphic discs meeting `Z`, the charges form a positive cohomology assignment
(`TauCeti.PositiveCohomologyAssignment.ofRelativeClass`).

The charge is local on the disc. It does not change when a disc is cut off at a radius beyond
`σ⁻¹(Z)` (`TauCeti.relativeCharge_comp_discRetraction`), and when `σ⁻¹(Z)` is finite it is the sum
of the local evaluations of `c` along `σ` at the points of `σ⁻¹(Z)`
(`TauCeti.relativeCharge_eq_sum_localEval`), the local intersection numbers of `σ` with `Z` when `c`
is a Thom class.

**Changing the set.** For `Z ⊆ Z'`, the relative class along `Z'` restricts to the one along `Z`
(`ContinuousMap.localHomologyRestriction_relativeDiscClass`), so a class over `Z` and its image
over `Z'` give the same charges (`TauCeti.relativeCharge_singularCohomologyMap_ofSubsetMap`). Hence
the sum of the assignments of classes over closed sets `Zs i` is given by the sum of their images
over `⋃ i, Zs i` (`TauCeti.PositiveCohomologyAssignment.charge_sum_ofRelativeClass`). For
finitely many closed, pairwise disjoint sets `Z i`, a class over `⋃ i, Z i` is determined by its
charges on discs each meeting only one `Z i`, as soon as these discs determine the classes over
that `Z i` (`TauCeti.singularCohomology_iUnion_ext_relativeCharge`).

**Sections of line bundles.** For a continuous map `α` to the total space of a complex line bundle,
such as a section, with zero set `Z`, the zero charges of discs (`ContinuousMap.sectionZeroCharge`)
are the charges of the relative Euler class `α^* U ∈ H²(Y, Y ∖ Z; ℤ)`, the pull-back of the Thom
class `U` of the bundle (`ContinuousMap.sectionZeroCharge_eq_relativeCharge`). So the framed
charges of a Hermitian line with a framing section are the relative Euler degrees of one class on
`Y`, read along each disc.

## Main definitions

* `ContinuousMap.relativeDiscClass σ Z h`: the class `σ_*[𝔻]_{σ⁻¹(Z)} ∈ H₂(Y, Y ∖ Z; ℤ)`.
* `TauCeti.relativeCharge c σ h`: the Kronecker pairing of `c ∈ H²(Y, Y ∖ Z; ℤ)` with it.
* `TauCeti.PositiveCohomologyAssignment.ofRelativeClass`: the positive cohomology assignment of
  a relative class whose charges are positive on pseudoholomorphic discs.

## Main results

* `ContinuousMap.relativeDiscClass_eq_zero`, `ContinuousMap.relativeDiscClass_eq_of_homotopy`,
  `ContinuousMap.relativeDiscClass_comp`, `ContinuousMap.relativeDiscClass_eq_sum`: the vacuum,
  homotopy, degree and additivity laws of the relative class of a disc.
* `TauCeti.relativeCharge_eq_zero`, `TauCeti.relativeCharge_eq_of_homotopy`,
  `TauCeti.relativeCharge_comp`, `TauCeti.relativeCharge_eq_sum`: the same laws for the charge of
  any relative class.
* `TauCeti.relativeCharge_comp_discRetraction`, `TauCeti.relativeCharge_eq_sum_localEval`: the
  charge is unchanged by cutting off the disc beyond `σ⁻¹(Z)`, and is the sum of the local
  evaluations at the points of `σ⁻¹(Z)` when this set is finite.
* `TauCeti.relativeCharge_singularCohomologyMap_ofSubsetMap`,
  `TauCeti.PositiveCohomologyAssignment.charge_sum_ofRelativeClass`: charges are unchanged by
  enlarging the set, and sums of assignments of relative classes are charges of one class.
* `TauCeti.relativeCharge_coe_eq_singularKronecker_localOrientation`: the charge of the unit disc
  `𝔻 ↪ ℂ` for a class of `(ℂ, ℂ ∖ {0})` is its pairing with the local orientation of `ℂ`.
* `ContinuousMap.sectionZeroCharge_eq_relativeCharge`: the zero charge of a disc for a map to a
  complex line bundle is the charge of the pulled-back Thom class, and
  `ContinuousMap.sectionZeroCharge_eq_relativeCharge_of_ne_zero` reads it along any set containing
  the zeros.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (fundamental classes along compact sets).
-/

public section

noncomputable section

open Bundle CategoryTheory Metric Set Topology TauCeti
open TauCeti.Complex.UnitDisc
open scoped Complex.UnitDisc Manifold ContDiff

namespace ContinuousMap

variable {Y : Type} [TopologicalSpace Y]

/-! ### The relative class of a disc -/

/-- The **relative class of a disc** `σ : 𝔻 → Y` along a set `Z ⊆ Y` with compact preimage
`A = σ⁻¹(Z)`: the image `σ_*[𝔻]_A ∈ H₂(Y, Y ∖ Z; ℤ)` of the fundamental class of `𝔻` along `A`,
for the orientation of `ℂ`, under the map of pairs `σ : (𝔻, 𝔻 ∖ A) ⟶ (Y, Y ∖ Z)`. -/
def relativeDiscClass (σ : C(𝔻, Y)) (Z : Set Y) (h : IsCompact (σ ⁻¹' Z)) :
    localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) Z 2 :=
  localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) σ (subset_refl _) 2
    (((complexHomologicalOrientation ℂ).comap
      Complex.UnitDisc.isOpenEmbedding_coe).fundamentalClassOn Complex.finrank_real_complex h)

/-- The relative class of a disc is the image of the fundamental class of `𝔻` along `σ⁻¹(Z)` under
the map of local homology induced by `σ`. -/
theorem relativeDiscClass_def (σ : C(𝔻, Y)) (Z : Set Y) (h : IsCompact (σ ⁻¹' Z)) :
    σ.relativeDiscClass Z h =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) σ (subset_refl _) 2
        (((complexHomologicalOrientation ℂ).comap
          Complex.UnitDisc.isOpenEmbedding_coe).fundamentalClassOn
          Complex.finrank_real_complex h) :=
  (rfl)

/-- **The vacuum law.** A disc missing `Z` has relative class zero. -/
theorem relativeDiscClass_eq_zero {σ : C(𝔻, Y)} {Z : Set Y} (h : IsCompact (σ ⁻¹' Z))
    (hZ : ∀ z, σ z ∉ Z) : σ.relativeDiscClass Z h = 0 := by
  -- The map of pairs factors through `H₂(𝔻, 𝔻) = 0`, the local homology along `∅`.
  have hmap : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) σ (subset_refl (σ ⁻¹' Z)) 2 = 0 := by
    rw [← localHomologyRestriction_comp_localHomologyMap _ σ (empty_subset _)
        fun z hz ↦ (hZ z hz).elim,
      (isZero_localHomology_empty _ 2).eq_zero_of_tgt (localHomologyRestriction _ _ 2),
      Limits.zero_comp]
  rw [relativeDiscClass, hmap]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]

/-- **The homotopy law.** Discs joined by a homotopy whose total preimage of `Z` is compact have the
same relative class. -/
theorem relativeDiscClass_eq_of_homotopy {σ₀ σ₁ : C(𝔻, Y)} (F : σ₀.Homotopy σ₁) {Z : Set Y}
    (hF : IsCompact ((F : unitInterval × 𝔻 → Y) ⁻¹' Z)) (h₀ : IsCompact (σ₀ ⁻¹' Z))
    (h₁ : IsCompact (σ₁ ⁻¹' Z)) : σ₀.relativeDiscClass Z h₀ = σ₁.relativeDiscClass Z h₁ := by
  set O := (complexHomologicalOrientation ℂ).comap Complex.UnitDisc.isOpenEmbedding_coe
  -- The projection `S ⊆ 𝔻` of the total preimage of `Z` contains both preimages.
  set S := Prod.snd '' ((F : unitInterval × 𝔻 → Y) ⁻¹' Z)
  have hS : IsCompact S := hF.image continuous_snd
  have hS₀ : σ₀ ⁻¹' Z ⊆ S := fun z hz ↦ ⟨(0, z), by simpa using hz, rfl⟩
  have hS₁ : σ₁ ⁻¹' Z ⊆ S := fun z hz ↦ ⟨(1, z), by simpa using hz, rfl⟩
  rw [relativeDiscClass, relativeDiscClass,
    ← O.localHomologyRestriction_fundamentalClassOn_of_subset _ hS h₀ hS₀,
    ← O.localHomologyRestriction_fundamentalClassOn_of_subset _ hS h₁ hS₁,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    localHomologyRestriction_comp_localHomologyMap, localHomologyRestriction_comp_localHomologyMap,
    localHomologyMap_eq_of_homotopy _ F fun τ y hy hFy ↦
      hy (mem_image_of_mem Prod.snd (show (τ, y) ∈ (F : unitInterval × 𝔻 → Y) ⁻¹' Z from hFy))]

/-- **The degree law.** For a proper reparametrization `θ : 𝔻 → 𝔻`, the relative class of `σ ∘ θ`
is `deg θ` times that of `σ`, the degree being taken for any orientation `o` of `𝔻` on both
sides. -/
theorem relativeDiscClass_comp (o : HomologicalOrientation 𝔻 ℂ 2) {σ : C(𝔻, Y)} {Z : Set Y}
    (h : IsCompact (σ ⁻¹' Z)) {θ : C(𝔻, 𝔻)} (hθ : IsProperMap θ)
    (h' : IsCompact ((σ.comp θ) ⁻¹' Z)) :
    (σ.comp θ).relativeDiscClass Z h' =
      o.degree o Complex.finrank_real_complex θ • σ.relativeDiscClass Z h := by
  set O := (complexHomologicalOrientation ℂ).comap Complex.UnitDisc.isOpenEmbedding_coe
  rw [O.degree_self_eq Complex.finrank_real_complex o, relativeDiscClass, relativeDiscClass,
    ← map_zsmul,
    ← O.localHomologyMap_fundamentalClassOn_preimage O _ Complex.finrank_real_complex hθ h,
    ← ConcreteCategory.comp_apply, localHomologyMap_comp]

/-- **Additivity over embedded subdiscs.** Let `e i : 𝔻 → 𝔻` be finitely many open embeddings that
preserve the orientation, in the sense that `e i` read in `ℂ` pulls the canonical orientation of
`ℂ` back to its restriction to `𝔻`, with pairwise disjoint images containing `σ⁻¹(Z)`. Then the
relative class of `σ` is the sum of the relative classes of its restrictions `σ ∘ e i`. The family
may be empty. -/
theorem relativeDiscClass_eq_sum_of_isOpenEmbedding {ι : Type*} [Fintype ι] {σ : C(𝔻, Y)}
    {Z : Set Y} (h : IsCompact (σ ⁻¹' Z)) (e : ι → C(𝔻, 𝔻)) (he : ∀ i, IsOpenEmbedding (e i))
    (ho : ∀ i, (complexHomologicalOrientation ℂ).comap
      (Complex.UnitDisc.isOpenEmbedding_coe.comp (he i)) =
        (complexHomologicalOrientation ℂ).comap Complex.UnitDisc.isOpenEmbedding_coe)
    (hdisj : Pairwise fun i j ↦ Disjoint (range (e i)) (range (e j)))
    (hcov : ∀ z, σ z ∈ Z → ∃ i, z ∈ range (e i)) (h' : ∀ i, IsCompact ((σ.comp (e i)) ⁻¹' Z)) :
    σ.relativeDiscClass Z h = ∑ i, (σ.comp (e i)).relativeDiscClass Z (h' i) := by
  set O := (complexHomologicalOrientation ℂ).comap Complex.UnitDisc.isOpenEmbedding_coe
  rw [relativeDiscClass, O.fundamentalClassOn_eq_sum_localHomologyMap_of_isOpenEmbedding _ h he
    (fun i k hik ↦ (hdisj hik).mono inter_subset_right inter_subset_right)
    (fun z hz ↦ mem_iUnion.2 (hcov z hz)), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- Each `e i` pulls the orientation of `𝔻` back to itself.
  have hO : O.comap (he i) = O := by rw [HomologicalOrientation.comap_comap]; exact ho i
  rw [hO, relativeDiscClass, ← ConcreteCategory.comp_apply, localHomologyMap_comp]

/-- **Additivity.** If finitely many disjoint round discs `B(cᵢ, rᵢ) ⊆ 𝔻` contain `σ⁻¹(Z)`, the
relative class of `σ` is the sum of the relative classes of its restrictions `σ ∘ sᵢ` to them,
where `sᵢ = TauCeti.Complex.UnitDisc.subdisc cᵢ rᵢ`. The family may be empty. -/
theorem relativeDiscClass_eq_sum {ι : Type*} [Fintype ι] {σ : C(𝔻, Y)} {Z : Set Y}
    (h : IsCompact (σ ⁻¹' Z)) (c : ι → ℂ) (r : ι → ℝ) (hc : ∀ i, ‖c i‖ + r i ≤ 1)
    (hr : ∀ i, 0 < r i) (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hcov : ∀ z, σ z ∈ Z → ∃ i, (z : ℂ) ∈ ball (c i) (r i))
    (h' : ∀ i, IsCompact ((σ.comp (subdisc (c i) (r i) (hc i) (hr i))) ⁻¹' Z)) :
    σ.relativeDiscClass Z h =
      ∑ i, (σ.comp (subdisc (c i) (r i) (hc i) (hr i))).relativeDiscClass Z (h' i) :=
  relativeDiscClass_eq_sum_of_isOpenEmbedding h _ (fun _ ↦ isOpenEmbedding_subdisc)
    (fun _ ↦ comap_coe_comp_subdisc_complexHomologicalOrientation)
    (fun _ _ hij ↦ disjoint_range_subdisc (hdisj hij))
    (fun z hz ↦ (hcov z hz).imp fun _ ↦ mem_range_subdisc.2) h'

/-- **Restriction to a smaller set.** For `Z ⊆ Z'`, the relative class of `σ` along `Z'` restricts
under `H₂(Y, Y ∖ Z'; ℤ) ⟶ H₂(Y, Y ∖ Z; ℤ)` to its relative class along `Z`. -/
theorem localHomologyRestriction_relativeDiscClass {σ : C(𝔻, Y)} {Z Z' : Set Y} (hZ : Z ⊆ Z')
    (h : IsCompact (σ ⁻¹' Z)) (h' : IsCompact (σ ⁻¹' Z')) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) hZ 2 (σ.relativeDiscClass Z' h') =
      σ.relativeDiscClass Z h := by
  set O := (complexHomologicalOrientation ℂ).comap Complex.UnitDisc.isOpenEmbedding_coe
  rw [relativeDiscClass, relativeDiscClass, ← ConcreteCategory.comp_apply,
    localHomologyMap_comp_localHomologyRestriction,
    ← O.localHomologyRestriction_fundamentalClassOn_of_subset _ h' h (preimage_mono hZ),
    ← ConcreteCategory.comp_apply, localHomologyRestriction_comp_localHomologyMap]

end ContinuousMap

namespace TauCeti

variable {Y : Type} [TopologicalSpace Y] {Z : Set Y}

/-! ### The charge of a relative class -/

/-- The **charge** of a disc `σ : 𝔻 → Y` with compact preimage `A = σ⁻¹(Z)` for a relative class
`c ∈ H²(Y, Y ∖ Z; ℤ)`: the Kronecker pairing `⟨c, σ_*[𝔻]_A⟩` of `c` with the relative class of the
disc (`ContinuousMap.relativeDiscClass`), equivalently of `σ^* c` with `[𝔻]_A`. -/
def relativeCharge
    (c : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) : ℤ :=
  (((TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularKronecker ℤ 2 c).hom
    (σ.relativeDiscClass Z h)).down

/-- The charge of a disc is the Kronecker pairing of the class with the relative class of the
disc. -/
theorem relativeCharge_def
    (c : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    relativeCharge c σ h =
      (((TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularKronecker ℤ 2 c).hom
        (σ.relativeDiscClass Z h)).down :=
  (rfl)

/-- The charge of a relative class is the Kronecker pairing of its pull-back along the disc with
the fundamental class of the disc along the preimage of `Z`. -/
theorem relativeCharge_eq_singularKronecker_singularCohomologyMap
    (c : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    relativeCharge c σ h =
      (((TopPair.ofSubset ((σ ⁻¹' Z)ᶜ : Set (TopCat.of 𝔻))).singularKronecker ℤ 2
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom σ)
          ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 (subset_refl _)))) 2 c)).hom
        (((complexHomologicalOrientation ℂ).comap
          Complex.UnitDisc.isOpenEmbedding_coe).fundamentalClassOn
          Complex.finrank_real_complex h)).down := by
  rw [TopPair.singularKronecker_naturality, relativeCharge, ContinuousMap.relativeDiscClass,
    localHomologyMap_def, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- The charge of the zero class vanishes. -/
@[simp]
theorem relativeCharge_zero (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    relativeCharge (Z := Z) 0 σ h = 0 := by
  simp [relativeCharge]

/-- The charge is additive in the relative class. -/
@[simp]
theorem relativeCharge_add
    (c c' : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    relativeCharge (c + c') σ h = relativeCharge c σ h + relativeCharge c' σ h := by
  simp [relativeCharge]

/-- The charge of the negated class is the negated charge. -/
@[simp]
theorem relativeCharge_neg
    (c : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    relativeCharge (-c) σ h = -relativeCharge c σ h := by
  simp [relativeCharge]

/-- The charge of a difference of classes is the difference of their charges. -/
@[simp]
theorem relativeCharge_sub
    (c c' : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    relativeCharge (c - c') σ h = relativeCharge c σ h - relativeCharge c' σ h := by
  simp [relativeCharge]

/-- The charge of an integer multiple of a class is that multiple of its charge. -/
@[simp]
theorem relativeCharge_zsmul (m : ℤ)
    (c : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    relativeCharge (m • c) σ h = m * relativeCharge c σ h := by
  simp [relativeCharge]

/-- The charge of a finite sum of classes is the sum of their charges. -/
@[simp]
theorem relativeCharge_sum {ι : Type*} (s : Finset ι)
    (c : ι → (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    relativeCharge (∑ i ∈ s, c i) σ h = ∑ i ∈ s, relativeCharge (c i) σ h := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, relativeCharge_add, ih]

/-! ### The laws of the charge -/

section Laws

variable
  (c : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)

/-- **The vacuum law.** A disc missing `Z` has charge zero. -/
theorem relativeCharge_eq_zero {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z)) (hZ : ∀ z, σ z ∉ Z) :
    relativeCharge c σ h = 0 := by
  rw [relativeCharge, σ.relativeDiscClass_eq_zero h hZ, map_zero, ULift.zero_down]

/-- **The homotopy law.** Discs joined by a homotopy whose total preimage of `Z` is compact have the
same charge. -/
theorem relativeCharge_eq_of_homotopy {σ₀ σ₁ : C(𝔻, Y)} (F : σ₀.Homotopy σ₁)
    (hF : IsCompact ((F : unitInterval × 𝔻 → Y) ⁻¹' Z)) (h₀ : IsCompact (σ₀ ⁻¹' Z))
    (h₁ : IsCompact (σ₁ ⁻¹' Z)) : relativeCharge c σ₀ h₀ = relativeCharge c σ₁ h₁ := by
  rw [relativeCharge, relativeCharge, ContinuousMap.relativeDiscClass_eq_of_homotopy F hF h₀ h₁]

/-- **The degree law.** For a proper reparametrization `θ : 𝔻 → 𝔻`, the charge of `σ ∘ θ` is
`deg θ` times that of `σ`, the degree being taken for any orientation `o` of `𝔻` on both sides. -/
theorem relativeCharge_comp (o : HomologicalOrientation 𝔻 ℂ 2) {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' Z)) {θ : C(𝔻, 𝔻)} (hθ : IsProperMap θ)
    (h' : IsCompact ((σ.comp θ) ⁻¹' Z)) :
    relativeCharge c (σ.comp θ) h' =
      o.degree o Complex.finrank_real_complex θ * relativeCharge c σ h := by
  rw [relativeCharge, relativeCharge, ContinuousMap.relativeDiscClass_comp o h hθ h', map_zsmul,
    ULift.smul_down, smul_eq_mul]

/-- **Additivity over embedded subdiscs.** Let `e i : 𝔻 → 𝔻` be finitely many orientation-preserving
open embeddings with pairwise disjoint images containing `σ⁻¹(Z)`, as in
`ContinuousMap.relativeDiscClass_eq_sum_of_isOpenEmbedding`. Then the charge of `σ` is the sum of
the charges of its restrictions `σ ∘ e i`. -/
theorem relativeCharge_eq_sum_of_isOpenEmbedding {ι : Type*} [Fintype ι] {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' Z)) (e : ι → C(𝔻, 𝔻)) (he : ∀ i, IsOpenEmbedding (e i))
    (ho : ∀ i, (complexHomologicalOrientation ℂ).comap
      (Complex.UnitDisc.isOpenEmbedding_coe.comp (he i)) =
        (complexHomologicalOrientation ℂ).comap Complex.UnitDisc.isOpenEmbedding_coe)
    (hdisj : Pairwise fun i j ↦ Disjoint (range (e i)) (range (e j)))
    (hcov : ∀ z, σ z ∈ Z → ∃ i, z ∈ range (e i)) (h' : ∀ i, IsCompact ((σ.comp (e i)) ⁻¹' Z)) :
    relativeCharge c σ h = ∑ i, relativeCharge c (σ.comp (e i)) (h' i) := by
  -- `ULift.down` is the linear equivalence `ULift.moduleEquiv`, so it commutes with finite sums.
  rw [relativeCharge_def,
    ContinuousMap.relativeDiscClass_eq_sum_of_isOpenEmbedding h e he ho hdisj hcov h', map_sum,
    ← ULift.moduleEquiv_apply (R := ℤ), map_sum]
  simp only [ULift.moduleEquiv_apply, relativeCharge_def]

/-- **Additivity.** If finitely many disjoint round discs `B(cᵢ, rᵢ) ⊆ 𝔻` contain `σ⁻¹(Z)`, the
charge of `σ` is the sum of the charges of its restrictions `σ ∘ sᵢ` to them, where
`sᵢ = TauCeti.Complex.UnitDisc.subdisc cᵢ rᵢ`. -/
theorem relativeCharge_eq_sum {ι : Type*} [Fintype ι] {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z))
    (a : ι → ℂ) (r : ι → ℝ) (ha : ∀ i, ‖a i‖ + r i ≤ 1) (hr : ∀ i, 0 < r i)
    (hdisj : Pairwise fun i j ↦ Disjoint (ball (a i) (r i)) (ball (a j) (r j)))
    (hcov : ∀ z, σ z ∈ Z → ∃ i, (z : ℂ) ∈ ball (a i) (r i))
    (h' : ∀ i, IsCompact ((σ.comp (subdisc (a i) (r i) (ha i) (hr i))) ⁻¹' Z)) :
    relativeCharge c σ h =
      ∑ i, relativeCharge c (σ.comp (subdisc (a i) (r i) (ha i) (hr i))) (h' i) :=
  relativeCharge_eq_sum_of_isOpenEmbedding c h _ (fun _ ↦ isOpenEmbedding_subdisc)
    (fun _ ↦ comap_coe_comp_subdisc_complexHomologicalOrientation)
    (fun _ _ hij ↦ disjoint_range_subdisc (hdisj hij))
    (fun z hz ↦ (hcov z hz).imp fun _ ↦ mem_range_subdisc.2) h'

/-- **Cutting off a disc.** If `σ⁻¹(Z)` lies in the open disc of radius `ρ`, the charge of `σ` does
not change when `σ` is precomposed with the radial retraction of `𝔻` onto its closed subdisc of
radius `ρ`: both discs restrict to the same disc on the subdisc of radius `ρ`. -/
theorem relativeCharge_comp_discRetraction {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hσ : ∀ z : 𝔻, σ z ∈ Z → ‖(z : ℂ)‖ < ρ)
    (h' : IsCompact ((σ.comp (discRetraction ρ hρ hρ₁)) ⁻¹' Z)) :
    relativeCharge c (σ.comp (discRetraction ρ hρ hρ₁)) h' = relativeCharge c σ h := by
  rcases hρ.eq_or_lt with rfl | hρ₀
  · -- Then `σ` misses `Z`, and so does the constant disc `σ ∘ D₀`.
    have hZ : ∀ z, σ z ∉ Z := fun z hz ↦ (norm_nonneg _).not_gt (hσ z hz)
    rw [relativeCharge_eq_zero c h hZ, relativeCharge_eq_zero c h' fun z ↦ hZ _]
  have hr : ‖(0 : ℂ)‖ + ρ ≤ 1 := by simpa using hρ₁.le
  have hball {z : 𝔻} (hz : ‖(z : ℂ)‖ < ρ) : (z : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 hz
  -- On the subdisc of radius `ρ` the retraction is the identity.
  have hcomp : (σ.comp (discRetraction ρ hρ hρ₁)).comp (subdisc 0 ρ hr hρ₀) =
      σ.comp (subdisc 0 ρ hr hρ₀) := by
    ext z
    have hz : ‖(subdisc 0 ρ hr hρ₀ z : ℂ)‖ < ρ :=
      mem_ball_zero_iff.1 (mem_range_subdisc.1 (mem_range_self z))
    simp only [ContinuousMap.comp_apply, discRetraction_apply_of_norm_le hz.le]
  have hc : IsCompact ((σ.comp (subdisc 0 ρ hr hρ₀)) ⁻¹' Z) :=
    isOpenEmbedding_subdisc.isInducing.isCompact_preimage'
      h fun z hz ↦ mem_range_subdisc.2 (hball (hσ z hz))
  rw [relativeCharge_eq_sum c h (fun _ : Unit ↦ 0) (fun _ ↦ ρ) (fun _ ↦ hr) (fun _ ↦ hρ₀)
      Subsingleton.pairwise (fun z hz ↦ ⟨(), hball (hσ z hz)⟩) fun _ ↦ hc,
    relativeCharge_eq_sum c h' (fun _ : Unit ↦ 0) (fun _ ↦ ρ) (fun _ ↦ hr) (fun _ ↦ hρ₀)
      Subsingleton.pairwise (fun z hz ↦ ⟨(), hball
        (discRetraction_apply_eq_and_norm_lt (hσ _ hz) le_rfl).2⟩) fun _ ↦ hcomp ▸ hc]
  simp only [hcomp]

/-- **The charge is a sum of local evaluations.** If a disc `σ` meets `Z` in a finite set, its
charge is the sum, over the points `z` of `σ⁻¹(Z)`, of the local evaluations of `c` along `σ` at `z`
(`TauCeti.HomologicalOrientation.localEval`), for the orientation of `𝔻` as a Riemann surface. -/
theorem relativeCharge_eq_sum_localEval {σ : C(𝔻, Y)} (hfin : (σ ⁻¹' Z).Finite) :
    relativeCharge c σ hfin.isCompact =
      ∑ z ∈ hfin.toFinset, ((complexHomologicalOrientation 𝔻).localEval
        (ModuleCat.of ℤ (ULift.{0} ℤ)) c σ z).down := by
  rw [relativeCharge_eq_singularKronecker_singularCohomologyMap,
    comap_unitDisc_coe_complexHomologicalOrientation,
    HomologicalOrientation.singularKronecker_fundamentalClassOn_eq_sum_localEval (hS := hfin),
    ← ULift.moduleEquiv_apply (R := ℤ), map_sum]
  simp only [ULift.moduleEquiv_apply]

/-- **Enlarging the set.** For `Z ⊆ Z'`, a class `c ∈ H²(Y, Y ∖ Z; ℤ)` and its image in
`H²(Y, Y ∖ Z'; ℤ)` under the map induced by the inclusion `(Y, Y ∖ Z') ⟶ (Y, Y ∖ Z)` give every
disc the same charge. -/
theorem relativeCharge_singularCohomologyMap_ofSubsetMap {Z' : Set Y} (hZ : Z ⊆ Z')
    {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' Z)) (h' : IsCompact (σ ⁻¹' Z')) :
    relativeCharge (TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of Y)) (compl_subset_compl.2 hZ)) 2 c) σ h' =
      relativeCharge c σ h := by
  rw [relativeCharge, relativeCharge, TopPair.singularKronecker_naturality, ModuleCat.hom_comp,
    LinearMap.comp_apply, ← localHomologyRestriction_def _ hZ,
    ContinuousMap.localHomologyRestriction_relativeDiscClass hZ h h']

/-- **Enlarging the set, off the original set.** For `Z ⊆ Z'`, the image in `H²(Y, Y ∖ Z'; ℤ)` of a
class `c ∈ H²(Y, Y ∖ Z; ℤ)` has charge zero on every disc missing `Z`. -/
theorem relativeCharge_singularCohomologyMap_ofSubsetMap_eq_zero {Z' : Set Y} (hZ : Z ⊆ Z')
    {σ : C(𝔻, Y)} (hσ : ∀ z, σ z ∉ Z) (h' : IsCompact (σ ⁻¹' Z')) :
    relativeCharge (TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of Y)) (compl_subset_compl.2 hZ)) 2 c) σ h' = 0 := by
  have h : IsCompact (σ ⁻¹' Z) := by
    rw [eq_empty_of_forall_notMem (s := σ ⁻¹' Z) hσ]
    exact isCompact_empty
  exact (relativeCharge_singularCohomologyMap_ofSubsetMap c hZ h h').trans
    (relativeCharge_eq_zero c h hσ)

/-- **The homotopy law for discs meeting `Z` at their centres.** Discs joined by a homotopy whose
discs all meet `Z` exactly at their centre have the same charge. -/
theorem relativeCharge_eq_of_homotopy_of_mem_iff {σ₀ σ₁ : C(𝔻, Y)} (F : σ₀.Homotopy σ₁)
    (hF : ∀ t z, F (t, z) ∈ Z ↔ z = 0) (h₀ : IsCompact (σ₀ ⁻¹' Z))
    (h₁ : IsCompact (σ₁ ⁻¹' Z)) : relativeCharge c σ₀ h₀ = relativeCharge c σ₁ h₁ := by
  refine relativeCharge_eq_of_homotopy c F ?_ h₀ h₁
  have hF' : (F : unitInterval × 𝔻 → Y) ⁻¹' Z = univ ×ˢ {0} := by
    ext q
    simp [hF q.1 q.2]
  rw [hF']
  exact isCompact_univ.prod isCompact_singleton

end Laws

/-- **Classes supported on separate sets.** Let `c j ∈ H²(Y, Y ∖ Z j; ℤ)` be finitely many classes
and `σ` a disc missing every `Z j` with `j ≠ i`. On `σ`, the sum of the images of the `c j` in
`H²(Y, Y ∖ ⋃ j, Z j; ℤ)` has the charge of `c i`. -/
theorem relativeCharge_sum_singularCohomologyComplRestrict {ι : Type*} [Fintype ι]
    {Z : ι → Set Y}
    (c : ∀ j, (TopPair.ofSubset ((Z j)ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    {σ : C(𝔻, Y)} {i : ι} (hσ : ∀ j ≠ i, ∀ z, σ z ∉ Z j) (h : IsCompact (σ ⁻¹' Z i))
    (h' : IsCompact (σ ⁻¹' ⋃ j, Z j)) :
    relativeCharge (∑ j, TopCat.singularCohomologyComplRestrict _ ℤ _
      (subset_iUnion (fun j ↦ (Z j : Set (TopCat.of Y))) j) 2 (c j)) σ h' =
      relativeCharge (c i) σ h := by
  rw [relativeCharge_sum, Finset.sum_eq_single i]
  · exact relativeCharge_singularCohomologyMap_ofSubsetMap (c i) (subset_iUnion Z i) h h'
  · exact fun j _ hji ↦
      relativeCharge_singularCohomologyMap_ofSubsetMap_eq_zero (c j) (subset_iUnion Z j)
        (hσ j hji) h'
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

open Function in
/-- **Classes on disjoint sets are determined set by set.** Let `Z i` be finitely many closed,
pairwise disjoint sets, and for each `i` let `σ i t` be discs missing every `Z j` with `j ≠ i`
whose charges determine the classes of `H²(Y, Y ∖ Z i; ℤ)`. Two classes of
`H²(Y, Y ∖ ⋃ i, Z i; ℤ)` with the same charges on all the discs `σ i t` are equal. -/
theorem singularCohomology_iUnion_ext_relativeCharge {ι : Type*} [Finite ι] {Z : ι → Set Y}
    (hZ : ∀ i, IsClosed (Z i)) (hdZ : Pairwise (Disjoint on Z)) {T : ι → Type*}
    {σ : ∀ i, T i → C(𝔻, Y)} (hσ : ∀ i t, ∀ j ≠ i, ∀ z, σ i t z ∉ Z j)
    (hσZ : ∀ i t, IsCompact (σ i t ⁻¹' Z i))
    (hext : ∀ i (a₁ a₂ : (TopPair.ofSubset ((Z i)ᶜ : Set (TopCat.of Y))).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2),
      (∀ t, relativeCharge a₁ (σ i t) (hσZ i t) = relativeCharge a₂ (σ i t) (hσZ i t)) → a₁ = a₂)
    {c₁ c₂ : (TopPair.ofSubset ((⋃ i, Z i)ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hc : ∀ i t (h : IsCompact (σ i t ⁻¹' ⋃ j, Z j)),
      relativeCharge c₁ (σ i t) h = relativeCharge c₂ (σ i t) h) :
    c₁ = c₂ := by
  have := Fintype.ofFinite ι
  -- Split the classes into classes supported on the separate sets. On a disc `σ i t`, which misses
  -- the other sets, each sum only sees its `i`-th term.
  obtain ⟨a₁, rfl⟩ :=
    TopCat.exists_eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint hZ hdZ c₁
  obtain ⟨a₂, rfl⟩ :=
    TopCat.exists_eq_sum_singularCohomologyComplRestrict_of_pairwise_disjoint hZ hdZ c₂
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ <| hext i _ _ fun t ↦ ?_
  have h : IsCompact (σ i t ⁻¹' ⋃ j, Z j) := by
    rw [preimage_iUnion_eq_of_ne _ (hσ i t)]
    exact hσZ i t
  rw [← relativeCharge_sum_singularCohomologyComplRestrict a₁ (hσ i t) _ h,
    ← relativeCharge_sum_singularCohomologyComplRestrict a₂ (hσ i t) _ h]
  exact hc i t h

/-- **The charge of the unit disc in `ℂ`.** The charge of the inclusion `𝔻 ↪ ℂ` along the origin,
for a class `β ∈ H²(ℂ, ℂ ∖ {0}; ℤ)`, is the pairing of `β` with the local orientation of `ℂ` at
the origin, since the inclusion has local degree one there. -/
theorem relativeCharge_coe_eq_singularKronecker_localOrientation
    (β : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (h : IsCompact ((⟨(↑), Complex.UnitDisc.continuous_coe⟩ : C(𝔻, ℂ)) ⁻¹' {0})) :
    relativeCharge β ⟨(↑), Complex.UnitDisc.continuous_coe⟩ h =
      (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularKronecker ℤ 2 β).hom
        (Complex.orientation.localOrientation Complex.finrank_real_complex).val).down := by
  -- The inclusion `𝔻 → ℂ` has local degree one at the origin: it is the zero charge of the
  -- identity of `ℂ` along the unit disc.
  have hdeg : ((complexHomologicalOrientation ℂ).comap
      Complex.UnitDisc.isOpenEmbedding_coe).localDegree (complexHomologicalOrientation ℂ)
      Complex.finrank_real_complex ⟨(↑), Complex.UnitDisc.continuous_coe⟩ 0 = 1 := by
    have h := ContinuousMap.zeroCharge_eq_ite_norm_sub_lt (f := ContinuousMap.id ℂ)
      (σ := ⟨(↑), Complex.UnitDisc.continuous_coe⟩) (c := 0) (a := 0) one_pos fun z ↦ by simp
    rwa [sub_zero, norm_zero, ite_eq_left_iff.2 (fun h ↦ (h one_pos).elim),
      ContinuousMap.zeroCharge_eq_localDegree (complexHomologicalOrientation ℂ),
      ContinuousMap.id_comp] at h
  rw [relativeCharge_eq_singularKronecker_singularCohomologyMap,
    TopPair.singularKronecker_naturality, ModuleCat.hom_comp, LinearMap.comp_apply,
    ← localHomologyMap_def _ _ subset_rfl,
    ((complexHomologicalOrientation ℂ).comap
      Complex.UnitDisc.isOpenEmbedding_coe).localHomologyMap_fundamentalClassOn_preimage_singleton
      (complexHomologicalOrientation ℂ) Complex.finrank_real_complex _ h,
    hdeg, one_smul, complexHomologicalOrientation_complex_zero]

/-- **The charge of the unit disc of a map from `ℂ` meeting `Z` only at the origin.** Let
`g : ℂ → Y` send the origin, and no other point, into `Z`. The charge of its restriction to the
unit disc, for a class `c ∈ H²(Y, Y ∖ Z; ℤ)`, is the pairing of the pull-back
`g^* c ∈ H²(ℂ, ℂ ∖ {0}; ℤ)` with the local orientation of `ℂ` at the origin. -/
theorem relativeCharge_comp_coe_eq_singularKronecker
    (c : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (g : C(ℂ, Y)) (hg : MapsTo g {0}ᶜ Zᶜ) (hg₀ : g 0 ∈ Z)
    (h : IsCompact ((g.comp (⟨(↑), Complex.UnitDisc.continuous_coe⟩ : C(𝔻, ℂ))) ⁻¹' Z)) :
    relativeCharge c (g.comp (⟨(↑), Complex.UnitDisc.continuous_coe⟩ : C(𝔻, ℂ))) h =
      (((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularKronecker ℤ 2
        (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (TopCat.ofHom g) hg) 2 c)).hom
        (Complex.orientation.localOrientation Complex.finrank_real_complex).val).down := by
  -- The disc meets `Z` exactly at its centre.
  have hA : (g.comp (⟨(↑), Complex.UnitDisc.continuous_coe⟩ : C(𝔻, ℂ))) ⁻¹' Z =
      (⟨(↑), Complex.UnitDisc.continuous_coe⟩ : C(𝔻, ℂ)) ⁻¹' {0} := by
    ext z
    simp only [mem_preimage, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mem_singleton_iff]
    exact ⟨fun hz ↦ by_contra fun h0 ↦ hg h0 hz, fun h0 ↦ h0 ▸ hg₀⟩
  have hmaps : MapsTo (TopCat.ofHom ⟨((↑) : 𝔻 → ℂ), Complex.UnitDisc.continuous_coe⟩)
      ((g.comp (⟨(↑), Complex.UnitDisc.continuous_coe⟩ : C(𝔻, ℂ))) ⁻¹' Z)ᶜ
      ({0}ᶜ : Set (TopCat.of ℂ)) := by
    rw [hA, ← preimage_compl, ConcreteCategory.hom_ofHom]
    exact mapsTo_preimage _ _
  -- The disc, as a map of pairs, is the inclusion of the unit disc into `ℂ` followed by `g`.
  have hfac : TopPair.ofSubsetMap
      (TopCat.ofHom (g.comp (⟨(↑), Complex.UnitDisc.continuous_coe⟩ : C(𝔻, ℂ))))
      ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 (subset_refl _))) =
      TopPair.ofSubsetMap (TopCat.ofHom ⟨((↑) : 𝔻 → ℂ), Complex.UnitDisc.continuous_coe⟩) hmaps ≫
        TopPair.ofSubsetMap (TopCat.ofHom g) hg :=
    TopPair.hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun _ ↦ by
      simp [TopPair.Hom.fst_comp])
  -- The preimage of the origin under the unit disc is its centre only propositionally, so the
  -- charge of the inclusion of the unit disc is read along any set equal to it.
  have key (A : Set 𝔻) (hA : A = (⟨(↑), Complex.UnitDisc.continuous_coe⟩ : C(𝔻, ℂ)) ⁻¹' {0})
      (hAc : IsCompact A)
      (hmaps : MapsTo (TopCat.ofHom ⟨((↑) : 𝔻 → ℂ), Complex.UnitDisc.continuous_coe⟩) Aᶜ
        ({0}ᶜ : Set (TopCat.of ℂ)))
      (β : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
      (((TopPair.ofSubset (Aᶜ : Set (TopCat.of 𝔻))).singularKronecker ℤ 2
          (TopPair.singularCohomologyMap (TopPair.ofSubsetMap
            (TopCat.ofHom ⟨((↑) : 𝔻 → ℂ), Complex.UnitDisc.continuous_coe⟩) hmaps) 2 β)).hom
          (((complexHomologicalOrientation ℂ).comap
            Complex.UnitDisc.isOpenEmbedding_coe).fundamentalClassOn
            Complex.finrank_real_complex hAc)).down =
        relativeCharge β ⟨(↑), Complex.UnitDisc.continuous_coe⟩ (hA ▸ hAc) := by
    subst hA
    exact (relativeCharge_eq_singularKronecker_singularCohomologyMap _ _ _).symm
  rw [relativeCharge_eq_singularKronecker_singularCohomologyMap, hfac,
    TopPair.singularCohomologyMap_comp_apply, key _ hA,
    relativeCharge_coe_eq_singularKronecker_localOrientation]

section Assignment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H Y] [IsManifold I ∞ Y]
  {J : SmoothAlmostComplexStructure I Y}

/-- **The positive cohomology assignment of a relative class.** A class `c ∈ H²(Y, Y ∖ Z; ℤ)` whose
charge is positive on every nonconstant `J`-holomorphic disc meeting `Z` gives a positive cohomology
assignment to `Z`, the integer of a disc being its charge (`TauCeti.relativeCharge`). -/
def PositiveCohomologyAssignment.ofRelativeClass
    (c : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hpos : ∀ (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) (u : ℂ → Y), (∀ z : 𝔻, u z = σ z) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ Z) → 0 < relativeCharge c σ h) :
    PositiveCohomologyAssignment J Z where
  charge σ h := relativeCharge c σ h
  charge_eq_zero _ h hZ := relativeCharge_eq_zero c h hZ
  charge_eq_of_homotopy F hF h₀ h₁ := relativeCharge_eq_of_homotopy c F hF h₀ h₁
  charge_comp o _ h _ hθ h' := relativeCharge_comp c o h hθ h'
  charge_eq_sum _ h a r ha hr hdisj hcov h' := relativeCharge_eq_sum c h a r ha hr hdisj hcov h'
  charge_pos σ h u hu hhol hnc hZ := hpos σ h u hu hhol hnc hZ

/-- The integer of a disc for the assignment of a relative class is its charge. -/
@[simp]
theorem PositiveCohomologyAssignment.charge_ofRelativeClass
    (c : (TopPair.ofSubset (Zᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hpos : ∀ (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) (u : ℂ → Y), (∀ z : 𝔻, u z = σ z) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ Z) → 0 < relativeCharge c σ h)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)) :
    (PositiveCohomologyAssignment.ofRelativeClass c hpos).charge σ h = relativeCharge c σ h :=
  (rfl)

/-- **Sums of assignments of relative classes.** For classes `c i ∈ H²(Y, Y ∖ Zs i; ℤ)` of finitely
many closed sets `Zs i` with positive charges, the integer of a disc for the sum of their
assignments (`TauCeti.PositiveCohomologyAssignment.sum`) is the charge of the sum of their images
in `H²(Y, Y ∖ ⋃ i, Zs i; ℤ)`. -/
theorem PositiveCohomologyAssignment.charge_sum_ofRelativeClass {ι : Type*} [Fintype ι]
    {Zs : ι → Set Y}
    (c : ∀ i, (TopPair.ofSubset ((Zs i)ᶜ : Set (TopCat.of Y))).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hpos : ∀ i (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Zs i)) (u : ℂ → Y), (∀ z : 𝔻, u z = σ z) →
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) → (∃ z w, σ z ≠ σ w) → (∃ z, σ z ∈ Zs i) → 0 < relativeCharge (c i) σ h)
    (hZ : ∀ i, IsClosed (Zs i)) (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' ⋃ i, Zs i)) :
    (PositiveCohomologyAssignment.sum
      (fun i ↦ PositiveCohomologyAssignment.ofRelativeClass (c i) (hpos i)) hZ).charge σ h =
      relativeCharge (∑ i, TopPair.singularCohomologyMap (TopPair.ofSubsetMap
        (𝟙 (TopCat.of Y)) (compl_subset_compl.2 (subset_iUnion Zs i))) 2 (c i)) σ h := by
  rw [PositiveCohomologyAssignment.charge_sum, relativeCharge_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (relativeCharge_singularCohomologyMap_ofSubsetMap (c i) (subset_iUnion Zs i) _ h).symm

end Assignment

end TauCeti

/-! ### Zero charges of sections as charges of the relative Euler class -/

namespace ContinuousMap

variable {Y : Type} [TopologicalSpace Y]
  {E : Y → Type} [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)] [∀ y, Module ℝ (E y)]
  [∀ y, IsScalarTower ℝ ℂ (E y)] [∀ y, TopologicalSpace (E y)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [∀ y, IsTopologicalAddGroup (E y)] [∀ y, ContinuousSMul ℂ (E y)]

local instance : VectorBundle ℝ ℂ E := VectorBundle.restrictScalars ℝ ℂ ℂ E

/-- **Zero charges are charges of the relative Euler class.** Let `E` be a complex line bundle with
its canonical orientation as a real plane bundle and Thom class `U ∈ H²(E, E₀; ℤ)`, and let
`α : Y → E` be continuous, with zero set `Z = {y | α y = 0}`. For a disc `σ` with compact
`σ⁻¹(Z)`, the zero charge of `σ` for `α` is the charge of the relative Euler class
`α^* U ∈ H²(Y, Y ∖ Z; ℤ)`, the pull-back of `U` along `α : (Y, Y ∖ Z) ⟶ (E, E₀)`. -/
theorem sectionZeroCharge_eq_relativeCharge (α : C(Y, TotalSpace ℂ E)) {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' {y | (α y).snd = 0})) :
    α.sectionZeroCharge σ =
      relativeCharge (TopPair.singularCohomologyMap (thomPairMapOfNeZero α fun _ hy ↦ hy) 2
        ((VectorBundleOrientation.reindex (finCongr (by simp))
          (VectorBundleOrientation.complex ℂ E)).thomClass Complex.finrank_real_complex)) σ h := by
  rw [relativeCharge_eq_singularKronecker_singularCohomologyMap,
    ← TopPair.singularCohomologyMap_comp_apply,
    ofSubsetMap_comp_thomPairMapOfNeZero_of_comp_eq α _ σ _ rfl fun _ hz ↦ hz]
  exact α.sectionZeroCharge_eq_kronecker_thomClass h

/-- **Zero charges are charges of a relative Euler class along any set containing the zeros.** Let
`α : Y → E` be continuous and nonzero off a set `S`. For a disc `σ` with compact `σ⁻¹(S)`, the zero
charge of `σ` for `α` is the charge of the relative Euler class `α^* U ∈ H²(Y, Y ∖ S; ℤ)`, the
pull-back of the Thom class along `α : (Y, Y ∖ S) ⟶ (E, E₀)`. For `S` the zero set of `α` this is
`ContinuousMap.sectionZeroCharge_eq_relativeCharge`. -/
theorem sectionZeroCharge_eq_relativeCharge_of_ne_zero (α : C(Y, TotalSpace ℂ E)) {S : Set Y}
    (hS : ∀ y ∉ S, (α y).snd ≠ 0) {σ : C(𝔻, Y)} (h : IsCompact (σ ⁻¹' S)) :
    α.sectionZeroCharge σ =
      relativeCharge (TopPair.singularCohomologyMap (thomPairMapOfNeZero α hS) 2
        ((VectorBundleOrientation.reindex (finCongr (by simp))
          (VectorBundleOrientation.complex ℂ E)).thomClass Complex.finrank_real_complex)) σ h := by
  have hZS : {y | (α y).snd = 0} ⊆ S := fun y hy ↦ by_contra fun hyS ↦ hS y hyS hy
  -- The zeros of `α ∘ σ` form a closed subset of the compact set `σ⁻¹(S)`.
  have hZ : IsCompact (σ ⁻¹' {y | (α y).snd = 0}) :=
    h.of_isClosed_subset ((α.continuous.isClosed_setOf_snd_eq_zero ℝ).preimage σ.continuous)
      (preimage_mono hZS)
  rw [α.sectionZeroCharge_eq_relativeCharge hZ,
    ← relativeCharge_singularCohomologyMap_ofSubsetMap _ hZS hZ h,
    ← TopPair.singularCohomologyMap_comp_apply]
  -- Both classes pull back the Thom class; it remains to compare the maps of pairs.
  exact congrArg (fun g ↦ relativeCharge (TopPair.singularCohomologyMap g 2 _) σ h)
    (ofSubsetMap_comp_thomPairMapOfNeZero_of_comp_eq α _ (ContinuousMap.id Y) _ α.comp_id hS)

end ContinuousMap
