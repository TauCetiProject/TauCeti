/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Basic
public import TauCeti.AlgebraicTopology.Cellular.Homology
public import TauCeti.Geometry.Manifold.Morse.Projectivization.Cell.Homotopy
public import TauCeti.Geometry.Manifold.Morse.Projectivization.Sublevel

/-!
# The cellular chains of `ℂℙⁿ` are the Morse relative homology of the moment function

Let `f [z] = (∑ j, j * ‖z j‖ ^ 2) / ∑ j, ‖z j‖ ^ 2` be the moment function with the standard
weights on `ℂℙⁿ = ℙ ℂ (Fin (n + 1) → ℂ)`, and let `X = ComplexProjectiveSpace n` carry the
standard CW structure `TauCeti.ComplexProjectiveSpace.cwComplex`, with one cell in each even
dimension. This file compares the cellular chain group `H_{2m}(X^{2m}, X^{2m-1})` of that CW
structure with the relative homology `H_{2m}({f ≤ m + ε}, {f ≤ m - ε})` of the sublevel pair of
`f` across its critical level `m`, which Morse theory computes from the cell attached at `[eₘ]`.

**The skeletal pair lies in the sublevel pair.** Read in `ℙ ℂ (Fin (n + 1) → ℂ)` through
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`, the skeleton `skeletonLT k` is the
set of lines in the span of the coordinate vectors `eⱼ` with `2j < k`
(`TauCeti.ComplexProjectiveSpace.image_homeomorphProjectivization_skeletonLT_cwComplex`), and on
such a line `f` is at most the largest of these weights `j`
(`TauCeti.projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT`). So the
`2m`-skeleton lies in `{f ≤ m}` and the `(2m - 1)`-skeleton in `{f ≤ m - 1}`, and for
`0 ≤ ε ≤ 1` the homeomorphism is a map of pairs from the skeletal pair `(X^{2m}, X^{2m-1})` to the
sublevel pair (`TauCeti.projectiveMomentSkeletonPairMap`).

**It induces isomorphisms on relative homology.** The characteristic map of the standard `2m`-cell,
as a map of pairs `(D^{2m}, S^{2m-1}) → ({f ≤ m + ε}, {f ≤ m - ε})`
(`TauCeti.projectiveMomentCellPairMap`), factors through this map: it is the characteristic map
`TauCeti.characteristicPairMap` of the unique `2m`-cell of `X`, read on the Euclidean disc through
a homeomorphism of pairs, followed by the inclusion of the skeletal pair. For `0 < ε < 1/2` the
first induces an isomorphism on `H_{2m}`, since it is homotopic to the Morse characteristic map
of the chart at `[eₘ]` (`TauCeti.isIso_singularHomologyMap_projectiveMomentCellPairMap`); so
does the characteristic map of the CW structure
(`TauCeti.isIso_singularHomologyMap_characteristicPairMap`). Hence so does the inclusion of the
skeletal pair. In the other degrees both relative homologies vanish: the skeletal pair has its
only cells in dimension `2m` (`TauCeti.isZero_singularHomology_skeletonPair_of_ne`), and the
sublevel pair has the single critical point `[eₘ]` of index `2m` in its band
(`TauCeti.isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap`). So the inclusion
induces isomorphisms `Hₖ(X^{2m}, X^{2m-1}; R) ≅ Hₖ({f ≤ m + ε}, {f ≤ m - ε}; R)` in every degree
(`TauCeti.isIso_singularHomologyMap_projectiveMomentSkeletonPairMap`); in degree `2m` it identifies
the cellular chain group of the CW structure with the Morse relative homology of the critical level.
Being induced by a map of pairs of spaces, this identification involves no choice of generators of
the two groups.

## Main results

* `TauCeti.projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT`: the skeleton
  `skeletonLT k` of `ℂℙⁿ` lies in the sublevel `{f ≤ c}` when every `j` with `2j < k` has `j ≤ c`.
* `TauCeti.projectiveMomentSkeletonPairMap`: the skeletal pair `(X^{2m}, X^{2m-1})` maps into the
  sublevel pair `({f ≤ m + ε}, {f ≤ m - ε})` for `0 ≤ ε ≤ 1`.
* `TauCeti.isIso_singularHomologyMap_projectiveMomentSkeletonPairMap`: for `0 < ε < 1/2` this map
  induces isomorphisms on relative singular homology in every degree.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2, Remark 3.3 and the example of `ℂℙⁿ` in §4.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Example 0.6 (the cell structure of `ℂℙⁿ`) and Section 2.2 (cellular homology).
-/

public section

noncomputable section

open CategoryTheory Limits Set Metric Topology Topology.RelCWComplex Projectivization

universe v w

namespace TauCeti

attribute [local instance] ComplexProjectiveSpace.cwComplex Abelian.hasFiniteBiproducts

variable {n : ℕ}

/-- **The skeleta of `ℂℙⁿ` lie in sublevels of the moment function.** If every `j` with `2j < k`
satisfies `j ≤ c`, the moment function `f` with the standard weights is at most `c` on the image in
`ℙ ℂ (Fin (n + 1) → ℂ)` of the skeleton `skeletonLT k` of the standard CW structure: that image is
the set of lines spanned by the coordinate vectors `eⱼ` with `2j < k`. -/
theorem projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT {k : ℕ} {c : ℝ}
    (hc : ∀ j : ℕ, 2 * j < k → (j : ℝ) ≤ c) {x : ComplexProjectiveSpace n}
    (hx : x ∈ (skeletonLT (univ : Set (ComplexProjectiveSpace n)) (k : ℕ∞) :
      Set (ComplexProjectiveSpace n))) :
    projectiveMomentFunction ℂ (fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
      (ComplexProjectiveSpace.homeomorphProjectivization n x) ≤ c := by
  have hx' := mem_image_of_mem (ComplexProjectiveSpace.homeomorphProjectivization n) hx
  rw [ComplexProjectiveSpace.image_homeomorphProjectivization_skeletonLT_cwComplex,
    SetLike.mem_coe, Submodule.mem_projectivization_iff_submodule_le] at hx'
  refine projectiveMomentFunction_le_of_mem_projectivization ?_
  rw [Submodule.mem_projectivization_iff_submodule_le]
  exact hx'.trans (Submodule.span_mono (image_mono fun j hj ↦ hc j hj))

/-- **The skeletal pair of `ℂℙⁿ` in the sublevel pair.** For `0 ≤ ε ≤ 1`, the homeomorphism
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` as a map of pairs from the skeletal pair
`(X^{2m}, X^{2m-1})` of the standard CW structure on `ℂℙⁿ` to the sublevel pair
`({f ≤ m + ε}, {f ≤ m - ε})` of the moment function with the standard weights: the `2m`-skeleton
lies in `{f ≤ m}` and the `(2m - 1)`-skeleton in `{f ≤ m - 1}`
(`TauCeti.projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT`). -/
def projectiveMomentSkeletonPairMap (m : Fin (n + 1)) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    skeletonPair (univ : Set (ComplexProjectiveSpace n)) (2 * m) ⟶
      sublevelPair (projectiveMomentFunction ℂ fun i : Fin (n + 1) ↦ ((i : ℕ) : ℝ))
        (a := (m : ℕ) - ε) (b := (m : ℕ) + ε) (by linarith) :=
  TopPair.ofInclusionMap _ _
    { toFun x := ⟨ComplexProjectiveSpace.homeomorphProjectivization n x,
        projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT
          (fun j hj ↦ by
            have : j ≤ (m : ℕ) := by omega
            have : (j : ℝ) ≤ (m : ℕ) := by exact_mod_cast this
            linarith) x.property⟩
      continuous_toFun := ((ComplexProjectiveSpace.homeomorphProjectivization n).continuous.comp
        continuous_subtypeVal).subtype_mk _ }
    fun x hx ↦ projectiveMomentFunction_homeomorphProjectivization_le_of_mem_skeletonLT
      (fun j hj ↦ by
        have : j + 1 ≤ (m : ℕ) := by omega
        have : (j : ℝ) + 1 ≤ (m : ℕ) := by exact_mod_cast this
        linarith) hx

/-- On the ambient spaces, `TauCeti.projectiveMomentSkeletonPairMap` is the homeomorphism
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization`. -/
theorem coe_projectiveMomentSkeletonPairMap_fst_apply (m : Fin (n + 1)) {ε : ℝ} (hε : 0 ≤ ε)
    (hε₁ : ε ≤ 1)
    (x : skeletonLT (univ : Set (ComplexProjectiveSpace n)) ((2 * m + 1 : ℕ) : ℕ∞)) :
    (TopPair.Hom.fst (projectiveMomentSkeletonPairMap m hε hε₁) x).val =
      ComplexProjectiveSpace.homeomorphProjectivization n x :=
  by rw [projectiveMomentSkeletonPairMap, TopPair.ofInclusionMap_fst_apply]; rfl

/-! ### The standard cell factors through the skeletal pair -/

/-- The closed Euclidean disc `D^{2m}`, read in the interleaved real coordinates of `ℂᵐ` and then
through the radial homeomorphism `(TauCeti.complexEuclideanRealCoords _).unitBallHomeomorph`, as
the domain of the characteristic map of the unique `2m`-cell of `ℂℙⁿ`. -/
private def cellDiskHomeomorph (m : Fin (n + 1)) :
    TopCat.disk.{0} (2 * m) ≃ₜ
      Σ _ : cell (univ : Set (ComplexProjectiveSpace n)) (2 * m),
        closedBall (0 : Fin (2 * m) → ℝ) 1 :=
  letI := ComplexProjectiveSpace.uniqueCellCWComplex (n := n) (Nat.lt_succ_iff.1 m.is_lt)
  Homeomorph.ulift.trans <|
    (((complexEuclideanRealLinearIsometryEquiv m).symm.toHomeomorph.subtype
      (p := (· ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * m))) 1))
      (q := (· ∈ closedBall (0 : EuclideanSpace ℂ (Fin m)) 1)) fun _ ↦ by
        simp only [mem_closedBall_zero_iff, LinearIsometryEquiv.coe_toHomeomorph,
          LinearIsometryEquiv.norm_map]).trans
      ((complexEuclideanRealCoords rfl).unitBallHomeomorph.subtype
        (q := (· ∈ closedBall (0 : Fin (2 * m) → ℝ) 1)) fun _ ↦ by
        simp only [mem_closedBall_zero_iff,
          ContinuousLinearEquiv.norm_unitBallHomeomorph_le_one_iff])).trans
    { toFun y := ⟨default, y⟩
      invFun p := p.2
      left_inv _ := rfl
      right_inv p := by
        obtain ⟨i, y⟩ := p
        rw [Unique.eq_default i]
      continuous_toFun := continuous_sigmaMk (σ := fun _ : cell (univ : Set
        (ComplexProjectiveSpace n)) (2 * m) ↦ closedBall (0 : Fin (2 * m) → ℝ) 1)
      continuous_invFun := continuous_sigma fun _ ↦ continuous_id }

private theorem coe_cellDiskHomeomorph_snd (m : Fin (n + 1)) (w : TopCat.disk.{0} (2 * m)) :
    ((cellDiskHomeomorph m w).2 : Fin (2 * m) → ℝ) =
      (complexEuclideanRealCoords rfl).unitBallHomeomorph
        ((complexEuclideanRealLinearIsometryEquiv m).symm w.down) := by
  unfold cellDiskHomeomorph
  rfl

/-- The homeomorphism `cellDiskHomeomorph` carries the boundary sphere onto the boundary spheres. -/
private theorem mem_range_diskBoundaryInclusion_iff_cellDiskHomeomorph (m : Fin (n + 1))
    (w : TopCat.disk.{0} (2 * m)) :
    w ∈ range (diskBoundaryPair.{0} (2 * m)).map ↔
      cellDiskHomeomorph m w ∈ {p : Σ _ : cell (univ : Set (ComplexProjectiveSpace n)) (2 * m),
        closedBall (0 : Fin (2 * m) → ℝ) 1 | ‖(p.2 : Fin (2 * m) → ℝ)‖ = 1} := by
  rw [diskBoundaryPair_map, mem_range_diskBoundaryInclusion_iff, mem_ofPred_eq,
    coe_cellDiskHomeomorph_snd, ContinuousLinearEquiv.norm_unitBallHomeomorph_eq_one_iff,
    LinearIsometryEquiv.norm_map]

/-- The disc pair `(D^{2m}, S^{2m-1})` is isomorphic, through `cellDiskHomeomorph`, to the domain
pair of the characteristic map of the unique `2m`-cell of `ℂℙⁿ`. -/
private def cellDiskPairIso (m : Fin (n + 1)) :
    diskBoundaryPair.{0} (2 * m) ≅
      sigmaDiskPair (cell (univ : Set (ComplexProjectiveSpace n)) (2 * m)) (2 * m) :=
  TopPair.isoOfSubsetRange _ ≪≫
    TopPair.ofSubsetIso (cellDiskHomeomorph m)
      (mem_range_diskBoundaryInclusion_iff_cellDiskHomeomorph m)

private theorem cellDiskPairIso_hom_fst_apply (m : Fin (n + 1)) (w : TopCat.disk.{0} (2 * m)) :
    TopPair.Hom.fst (cellDiskPairIso m).hom w = cellDiskHomeomorph m w := by
  simp only [cellDiskPairIso, Iso.trans_hom, TopPair.Hom.fst_comp, TopCat.comp_app,
    TopPair.isoOfSubsetRange_hom_fst_apply, TopPair.ofSubsetIso_hom]
  erw [TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The characteristic map `TauCeti.projectiveMomentCellPairMap` of the standard `2m`-cell is the
characteristic map of the unique `2m`-cell of the CW structure, read on the disc through
`cellDiskPairIso`, followed by the inclusion of the skeletal pair into the sublevel pair. -/
private theorem projectiveMomentCellPairMap_eq_comp (m : Fin (n + 1)) {ε : ℝ} (hε : 0 ≤ ε)
    (hε₁ : ε ≤ 1) :
    projectiveMomentCellPairMap m hε hε₁ = (cellDiskPairIso m).hom ≫
      characteristicPairMap (univ : Set (ComplexProjectiveSpace n)) (2 * m) ≫
        projectiveMomentSkeletonPairMap m hε hε₁ := by
  refine TopPair.hom_ext_of_fst _ ?_
  ext w
  refine Subtype.ext ((coe_projectiveMomentCellPairMap_fst_apply m hε hε₁ w).trans ?_)
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.comp_app, TopCat.comp_app,
    coe_projectiveMomentSkeletonPairMap_fst_apply]
  refine congrArg (ComplexProjectiveSpace.homeomorphProjectivization n) ?_
  refine Eq.trans ?_ (characteristicPairMap_fst_apply _ (2 * m) _).symm
  rw [ComplexProjectiveSpace.map_cwComplex, cellDiskPairIso_hom_fst_apply,
    coe_cellDiskHomeomorph_snd]

/-! ### Relative homology -/

/-- **The cellular chains of `ℂℙⁿ` are the Morse relative homology of the moment function.** For
the moment function `f` with the standard weights on `ℂℙⁿ` and `0 < ε < 1/2`, the inclusion
`TauCeti.projectiveMomentSkeletonPairMap` of the skeletal pair `(X^{2m}, X^{2m-1})` of the standard
CW structure into the sublevel pair `({f ≤ m + ε}, {f ≤ m - ε})` induces isomorphisms
`Hₖ(X^{2m}, X^{2m-1}; R) ≅ Hₖ({f ≤ m + ε}, {f ≤ m - ε}; R)` on relative singular homology in every
degree `k`, with coefficients in any abelian category with coproducts. In degree `2m` the source is
the cellular chain group `TauCeti.cellularChainGroup`: crossing the critical level `m` adds to
the homology of the sublevels exactly the cellular chains of the `2m`-cell. -/
theorem isIso_singularHomologyMap_projectiveMomentSkeletonPairMap (m : Fin (n + 1)) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : 2 * ε < 1) {A : Type v} [Category.{w} A] [Abelian A]
    [HasCoproducts.{0} A] (R : A) (k : ℕ) :
    IsIso ((skeletonPair (univ : Set (ComplexProjectiveSpace n)) (2 * m)).singularHomologyMap
      (projectiveMomentSkeletonPairMap m hε.le (by linarith)) R k) := by
  by_cases hk : k = 2 * m
  · subst hk
    have hP := isIso_singularHomologyMap_projectiveMomentCellPairMap m hε hε₁ R
    rw [projectiveMomentCellPairMap_eq_comp, TopPair.singularHomologyMap_comp,
      TopPair.singularHomologyMap_comp] at hP
    have : IsIso ((diskBoundaryPair.{0} (2 * m)).singularHomologyMap (cellDiskPairIso m).hom R
        (2 * m)) :=
      inferInstanceAs (IsIso (TopPair.singularHomologyMapIso R (cellDiskPairIso m) (2 * m)).hom)
    rwa [isIso_comp_left_iff, isIso_comp_left_iff] at hP
  · refine (isZero_singularHomology_skeletonPair_of_ne _ R hk).isIso ?_ _
    have hball : closedBall 0 √(2 * ε) ⊆ (projectiveMomentCellChart m).target :=
      closedBall_subset_projectiveMomentCellChart_target m
        ((Real.sqrt_lt' one_pos).2 (by simpa using hε₁))
    have h := isIso_sigmaDesc_singularHomologyMap_morseCharacteristicPairMap (ι := Unit)
      (contMDiff_projectiveMomentFunction _) (fun _ ↦ projectiveMomentCellChart m)
      Subsingleton.pairwise (k := fun _ ↦ 2 * m) (fun _ ↦ Nat.mul_le_mul_left 2 m.is_le) hε
      (fun _ ↦ hball)
      (fun _ _ hy ↦ projectiveMomentFunction_eq_of_mem_projectiveMomentCellChart_source m hy)
      (isClosed_Icc.preimage (continuous_projectiveMomentFunction _)).isCompact
      (fun x hx ↦ mem_iUnion.2
        ⟨(), criticalPoints_inter_preimage_Icc_subset_projectiveMomentCellChart_source m hε₁ hx⟩)
      R k
    -- No chart has index `k`, so the coproduct over the charts of index `k` is zero.
    have : IsEmpty {_i : Unit // 2 * (m : ℕ) = k} := ⟨fun i ↦ hk i.property.symm⟩
    exact ((IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ isEmptyElim)).of_iso
      (@asIso _ _ _ _ _ h).symm

end TauCeti
