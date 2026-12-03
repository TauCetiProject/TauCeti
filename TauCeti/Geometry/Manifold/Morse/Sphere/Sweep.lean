/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Interval
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod
public import TauCeti.Geometry.Manifold.Morse.Sphere.TrajectorySpace
import Mathlib.Topology.LocalAtTarget

/-!
# The sweep of the trajectories of the height function on the sphere has local degree one

Let `X` be a pseudo-gradient adapted to the height function `sphereHeight v` on the unit sphere
`Sⁿ` of a Euclidean space, with its maximum at the north pole `v` and its minimum at the south pole
`-v`, and let `L = L(v, -v)` be the space of its trajectories from the north to the south pole,
recorded on levels dense between the heights of the poles
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`). The **sweep**
(`TauCeti.IsAdaptedPseudoGradient.sphereHeightSweep`) is the map

`I × L → Sⁿ`,  `(t, w) ↦ w(t)`,

sending `(t, w)` to the point of the trajectory `w` of height `1 - 2t`, the point at the fraction
`t` of the duration of the Moore path of `w` parametrized by the height
(`TauCeti.IsAdaptedPseudoGradient.sphereHeightSweep_eq_morseLevelPath_apply`). It sends `t = 0`
to the north pole and `t = 1` to the south pole. It is the sweep of the paths of the entry of the
Barraud–Cornea cocycle of the height function from the north to the south pole, whose class in the
relative homology `Hₙ(Sⁿ, {v, -v})` measures that entry against the attaching cycle of the top cell
of the sphere (compare `TauCeti.homologyπ_eq_smul_homologyπ_sphereAttachingCycle_iff`).

* **Off the poles the sweep is a homeomorphism.** Two trajectories through a common point off the
  poles are equal (`TauCeti.IsAdaptedPseudoGradient.sphereHeightSweep_injOn`), and every point off
  the poles lies on a trajectory from the north to the south pole
  (`TauCeti.IsAdaptedPseudoGradient.exists_sphereHeightSweep_eq`). The trajectory space is a sphere,
  hence compact
  (`TauCeti.IsAdaptedPseudoGradient.compactSpace_morseBrokenTrajectorySpace_sphereHeight`), so the
  sweep is a closed map, and on `(0, 1) × L` it is an open embedding into `Sⁿ`
  (`TauCeti.IsAdaptedPseudoGradient.isOpenEmbedding_sphereHeightSweep`), onto the complement of
  the poles.
* **The sweep has local degree one.** Let `μ` be a class of `L` generating its local homology at a
  trajectory `w`, as a fundamental class of the sphere `L` does. The cross product of the class of
  the unit interval relative to its ends (`TauCeti.cubeOneInteriorClass`) with `μ`, carried to `Sⁿ`
  by the sweep, generates the local homology of `Sⁿ` at the point of `w` at half its duration
  (`TauCeti.IsAdaptedPseudoGradient.span_homologyMap_sphereHeightCubeSweep_eq_top`). This is the
  local Künneth theorem
  `TauCeti.span_homologyMap_cubicalChainComplexMap_cubicalHomologyKunnethPair_eq_top`, with the
  interval generating its local homology at its midpoint
  (`TauCeti.span_localHomologyRestriction_cubeOneInteriorClass`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.sphereHeightSweep`: the sweep `I × L(v, -v) → Sⁿ`.
* `TauCeti.IsAdaptedPseudoGradient.sphereHeightCubeSweep`: the sweep, read on the lifted one-cube.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.isOpenEmbedding_sphereHeightSweep`: the sweep is an open
  embedding on `(0, 1) × L(v, -v)`.
* `TauCeti.IsAdaptedPseudoGradient.span_homologyMap_sphereHeightCubeSweep_eq_top`: the sweep has
  local degree one.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 (the path-loop fibration of the
  sphere).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7.
-/

public section

noncomputable section

open Metric Module Set Topology
open scoped ContDiff Manifold NNReal unitInterval

namespace TauCeti

namespace IsAdaptedPseudoGradient

section Sweep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] [FiniteDimensional ℝ E]
  {v : sphere (0 : E) 1} {X : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x}
  (hX : IsAdaptedPseudoGradient (sphereHeight v) X) {ι : Type*} {c : ι → ℝ}
  (hdense : Ioo (sphereHeight v (-v)) (sphereHeight v v) ⊆ closure (range c))

/-- **The sweep of the trajectories of the height function** on the sphere: at `(t, w)` it is the
point of height `1 - 2t` of the trajectory `w` from the north pole to the south pole. -/
def sphereHeightSweep : C(I × hX.morseBrokenTrajectorySpace c v (-v), sphere (0 : E) 1) where
  toFun q := hX.morseLevelPoint v (-v)
    ((c ⁻¹' Ioo (sphereHeight v (-v)) (sphereHeight v v)).domRestrict c) q.2 (1 - 2 * q.1)
  continuous_toFun := (hX.continuousOn_morseLevelPoint (isMorse_sphereHeight v)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)).comp_continuous
      ((continuous_subtypeVal.comp continuous_snd).prodMk (by fun_prop))
      fun q ↦ ⟨morseBrokenTrajectorySpace_subset _ _ q.2.property, mem_univ _⟩

theorem sphereHeightSweep_apply (t : I) (w : hX.morseBrokenTrajectorySpace c v (-v)) :
    hX.sphereHeightSweep hdense (t, w) =
      hX.morseLevelPoint v (-v) ((c ⁻¹' Ioo (sphereHeight v (-v)) (sphereHeight v v)).domRestrict c)
        w (1 - 2 * t) :=
  (rfl)

/-- The sweep is the point of the Moore path of the trajectory, parametrized by the height, at the
fraction `t` of its duration. -/
theorem sphereHeightSweep_eq_morseLevelPath_apply (t : I)
    (w : hX.morseBrokenTrajectorySpace c v (-v)) :
    hX.sphereHeightSweep hdense (t, w) =
      hX.morseLevelPath (isMorse_sphereHeight v)
        (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
        ⟨w, morseBrokenTrajectorySpace_subset _ _ w.property⟩
        (unitInterval.toNNReal t * (hX.morseLevelPath (isMorse_sphereHeight v)
          (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
          ⟨w, morseBrokenTrajectorySpace_subset _ _ w.property⟩).length) := by
  have hlen : (hX.morseLevelPath (isMorse_sphereHeight v)
      (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
      ⟨w, morseBrokenTrajectorySpace_subset _ _ w.property⟩).length = 2 := by
    simp only [length_morseLevelPath, sphereHeight_self, sphereHeight_neg_self]
    norm_num
  rw [hlen, morseLevelPath_apply, sphereHeightSweep_apply]
  congr 1
  rw [sphereHeight_self, NNReal.coe_mul, unitInterval.coe_toNNReal, NNReal.coe_ofNat, mul_comm]

/-- The point of the sweep at `(t, w)` has height `1 - 2t`. -/
theorem sphereHeight_sphereHeightSweep (t : I) (w : hX.morseBrokenTrajectorySpace c v (-v)) :
    sphereHeight v (hX.sphereHeightSweep hdense (t, w)) = 1 - 2 * t := by
  rw [sphereHeightSweep_apply]
  refine hX.apply_morseLevelPoint (morseBrokenTrajectorySpace_subset _ _ w.property) ?_
  rw [sphereHeight_self, sphereHeight_neg_self]
  constructor <;> linarith [unitInterval.nonneg t, unitInterval.le_one t]

/-- The sweep sends `(t, w)` off the poles exactly when `0 < t < 1`. -/
theorem sphereHeightSweep_mem_compl_iff (t : I) (w : hX.morseBrokenTrajectorySpace c v (-v)) :
    hX.sphereHeightSweep hdense (t, w) ∈ ({v, -v} : Set (sphere (0 : E) 1))ᶜ ↔
      (t : ℝ) ∈ Ioo 0 1 := by
  rw [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or, ← sphereHeight_mem_Ioo_iff,
    sphereHeight_sphereHeightSweep, mem_Ioo, mem_Ioo]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- **The sweep is injective off the poles.** Two trajectories meeting at a point off the poles
are equal. -/
theorem sphereHeightSweep_injOn :
    InjOn (hX.sphereHeightSweep hdense) {q | (q.1 : ℝ) ∈ Ioo 0 1} := by
  rintro ⟨t, w⟩ ht ⟨t', w'⟩ ht' h
  have hv := (mfderiv_sphereHeight_eq_zero_iff (n := n) v v).2 (Or.inl rfl)
  have hnv := (mfderiv_sphereHeight_eq_zero_iff (n := n) v (-v)).2 (Or.inr rfl)
  have hd := subset_closure_range_domRestrict_preimage isOpen_Ioo hdense
  -- The two points have the same height, so the same time.
  have htt : t = t' := Subtype.ext <| by
    have := congrArg (sphereHeight v) h
    rw [sphereHeight_sphereHeightSweep, sphereHeight_sphereHeightSweep] at this
    linarith
  subst htt
  rw [sphereHeightSweep_apply, sphereHeightSweep_apply] at h
  have ha : 1 - 2 * (t : ℝ) ∈ Ioo (sphereHeight v (-v)) (sphereHeight v v) := by
    rw [sphereHeight_self, sphereHeight_neg_self]
    constructor <;> linarith [ht.1, ht.2]
  -- The common point lies on a trajectory from the north to the south pole.
  have hw : (w : _ → _) ∈ hX.morseTrajectoryRecords v (-v)
      ((c ⁻¹' Ioo (sphereHeight v (-v)) (sphereHeight v v)).domRestrict c) :=
    notMem_morseBrokenTrajectorySpaceBoundary.1 <| by
      rw [hX.morseBrokenTrajectorySpaceBoundary_sphereHeight_eq_empty c hv hnv]
      exact notMem_empty _
  have hm := hX.morseLevelPoint_mem_of_mem_morseTrajectoryRecords (isMorse_sphereHeight v) hd hv
    hnv (ne_neg_of_mem_unit_sphere ℝ v) hw ha
  -- So the two trajectories agree on every level, and their records agree.
  refine Prod.ext rfl (Subtype.ext (funext fun i ↦ ?_))
  have hi := (hX.level_mem_Ioo_of_mem_morseBrokenTrajectoryRecords
    (morseBrokenTrajectorySpace_subset _ _ w.property) i)
  rw [← hX.morseLevelPoint_apply_level (isMorse_sphereHeight v) hd
      (morseBrokenTrajectorySpace_subset _ _ w.property) i,
    ← hX.morseLevelPoint_apply_level (isMorse_sphereHeight v) hd
      (morseBrokenTrajectorySpace_subset _ _ w'.property) i]
  exact hX.morseLevelPoint_eq_of_morseLevelPoint_eq (isMorse_sphereHeight v) hd
    (morseBrokenTrajectorySpace_subset _ _ w.property)
    (morseBrokenTrajectorySpace_subset _ _ w'.property)
    (Ioo_subset_Icc_self ha) h (ne_neg_of_mem_unit_sphere ℝ v) hm hi

/-- **Every point off the poles lies on the sweep**, at a time strictly between `0` and `1`: it
lies on a trajectory from the north to the south pole. -/
theorem exists_sphereHeightSweep_eq {x : sphere (0 : E) 1} (hx : x ≠ v ∧ x ≠ -v) :
    ∃ q : I × hX.morseBrokenTrajectorySpace c v (-v),
      (q.1 : ℝ) ∈ Ioo 0 1 ∧ hX.sphereHeightSweep hdense q = x := by
  have hv := (mfderiv_sphereHeight_eq_zero_iff (n := n) v v).2 (Or.inl rfl)
  have hnv := (mfderiv_sphereHeight_eq_zero_iff (n := n) v (-v)).2 (Or.inr rfl)
  have hh := sphereHeight_mem_Ioo_iff.2 hx
  have hm : x ∈ hX.flow.unstableSet v ∩ hX.flow.stableSet (-v) := by
    have hx' : x ∈ {y | sphereHeight v y = sphereHeight v x} := rfl
    rw [← hX.unstableSet_inter_stableSet_inter_setOf_sphereHeight_eq hh] at hx'
    exact hx'.1
  obtain ⟨w, -, hw⟩ := hX.exists_notMem_morseBrokenTrajectorySpaceBoundary (c := c)
    (isMorse_sphereHeight v) hdense hv hnv (ne_neg_of_mem_unit_sphere ℝ v) hm
  refine ⟨(⟨(1 - sphereHeight v x) / 2, ?_, ?_⟩, w), ?_, ?_⟩
  · linarith [hh.2]
  · linarith [hh.1]
  · constructor <;> simp only <;> linarith [hh.1, hh.2]
  · rw [sphereHeightSweep_apply]
    have h0 := hw 0
    simp only [Flow.map_zero_apply] at h0
    convert h0 using 2
    simp only
    ring

include hdense in
/-- **The trajectory space of the height function is compact**: it is a sphere. -/
theorem compactSpace_morseBrokenTrajectorySpace_sphereHeight :
    CompactSpace (hX.morseBrokenTrajectorySpace c v (-v)) := by
  -- Some level lies strictly between the heights of the poles.
  have h0 : (0 : ℝ) ∈ Ioo (sphereHeight v (-v)) (sphereHeight v v) := by
    rw [sphereHeight_self, sphereHeight_neg_self]
    norm_num
  obtain ⟨_, hi, i, rfl⟩ := mem_closure_iff_nhds.1 (hdense h0) _ (isOpen_Ioo.mem_nhds h0)
  obtain ⟨Φ, -⟩ := hX.exists_homeomorph_morseBrokenTrajectorySpace_sphereHeight c ⟨i, hi⟩
  have : CompactSpace (sphere (0 : (ℝ ∙ (v : E))ᗮ) 1) := isCompact_iff_compactSpace.1
    (isCompact_sphere _ _)
  exact Φ.symm.compactSpace

/-- **The sweep is an open embedding off the poles.** On `(0, 1) × L(v, -v)` it is a homeomorphism
onto the complement of the poles. -/
theorem isOpenEmbedding_sphereHeightSweep :
    IsOpenEmbedding fun r : unitIntervalInterior × hX.morseBrokenTrajectorySpace c v (-v) ↦
      hX.sphereHeightSweep hdense
        (inclusion (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1)) r.1, r.2) := by
  have := hX.compactSpace_morseBrokenTrajectorySpace_sphereHeight (c := c) hdense
  set V := ({v, -v} : Set (sphere (0 : E) 1))ᶜ
  have hV : IsOpen V := (Set.toFinite _).isClosed.isOpen_compl
  set Ψ := hX.sphereHeightSweep hdense
  -- The restriction of the sweep to the preimage of `V` is a closed bijection onto `V`.
  have hmem (a : Ψ ⁻¹' V) : (a.val.1 : ℝ) ∈ Ioo 0 1 :=
    (hX.sphereHeightSweep_mem_compl_iff hdense a.val.1 a.val.2).1 a.property
  have hR : IsOpenEmbedding (V.restrictPreimage Ψ) := by
    refine (IsClosedEmbedding.of_continuous_injective_isClosedMap
      (Ψ.continuous.restrictPreimage) (fun a b h ↦ Subtype.ext ?_)
      (IsClosedMap.restrictPreimage Ψ.continuous.isClosedMap V)).isEmbedding
        |>.isOpenEmbedding_of_surjective ?_
    · exact hX.sphereHeightSweep_injOn hdense (hmem a) (hmem b) (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      have hx' : x ≠ v ∧ x ≠ -v := by simpa [V, not_or] using hx
      obtain ⟨q, -, hq⟩ := hX.exists_sphereHeightSweep_eq hdense hx'
      exact ⟨⟨q, by simpa [Ψ, hq] using hx⟩, Subtype.ext hq⟩
  -- Precompose with the inclusion of `(0, 1) × L(v, -v)` into the preimage of `V`.
  have hI (t : unitIntervalInterior) :
      (inclusion (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1)) t : ℝ) ∈ Ioo 0 1 :=
    t.property
  have hk : ∀ r : unitIntervalInterior × hX.morseBrokenTrajectorySpace c v (-v),
      (inclusion (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1)) r.1, r.2) ∈ Ψ ⁻¹' V := fun r ↦
    (hX.sphereHeightSweep_mem_compl_iff hdense _ _).2 (hI r.1)
  have hj := (IsOpenEmbedding.inclusion (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1))
    (isOpen_Ioo.preimage continuous_subtypeVal)).prodMap
    (IsOpenEmbedding.id (X := hX.morseBrokenTrajectorySpace c v (-v)))
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact Ψ.continuous.comp hj.continuous
  · intro a b h
    exact hj.injective (hX.sphereHeightSweep_injOn hdense (hI a.1) (hI b.1) h)
  · exact (hV.isOpenEmbedding_subtypeVal.comp hR).isOpenMap.comp (hj.isOpenMap.codRestrict hk)

end Sweep

section Degree

open CategoryTheory TopPair HomologicalComplex MonoidalCategory
open scoped TensorProduct

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] [FiniteDimensional ℝ E]
  {v : sphere (0 : E) 1} {X : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x}
  (hX : IsAdaptedPseudoGradient (sphereHeight v) X) {ι : Type} {c : ι → ℝ}
  (hdense : Ioo (sphereHeight v (-v)) (sphereHeight v v) ⊆ closure (range c))

/-- The sweep of the trajectories of the height function, read on the lifted one-cube. -/
def sphereHeightCubeSweep :
    C(ULift.{0} (I^(Fin 1)) × hX.morseBrokenTrajectorySpace c v (-v), sphere (0 : E) 1) :=
  (hX.sphereHeightSweep hdense).comp
    ((⟨fun y : ULift.{0} (I^(Fin 1)) ↦ y.down 0, by fun_prop⟩ : C(_, I)).prodMap
      (ContinuousMap.id _))

/-- The sweep on the lifted one-cube is the sweep at the coordinate of the cube. -/
theorem sphereHeightCubeSweep_apply (y : ULift.{0} (I^(Fin 1)))
    (w : hX.morseBrokenTrajectorySpace c v (-v)) :
    hX.sphereHeightCubeSweep hdense (y, w) = hX.sphereHeightSweep hdense (y.down 0, w) :=
  (rfl)

/-- The sweep on the lifted one-cube sends the boundary of the product off the point of the
trajectory `w` at half its duration. -/
theorem mapsTo_sphereHeightCubeSweep_prodSubspace
    (w : ↥(hX.morseBrokenTrajectorySpaceBoundary c v (-v))ᶜ) :
    MapsTo (TopCat.ofHom (X := ↑((TopPair.ofSubset (X := TopCat.of (ULift.{0} (I^(Fin 1))))
        (range cubeOneInteriorEmbedding)ᶜ).fst ⊗ (TopPair.ofSubset
          (X := TopCat.of (hX.morseBrokenTrajectorySpace c v (-v)))
          (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c v (-v))ᶜ →
            hX.morseBrokenTrajectorySpace c v (-v)))ᶜ).fst)) (hX.sphereHeightCubeSweep hdense))
      ((TopPair.ofSubset (range cubeOneInteriorEmbedding)ᶜ).prodSubspace (TopPair.ofSubset
        (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c v (-v))ᶜ →
          hX.morseBrokenTrajectorySpace c v (-v)))ᶜ))
      {hX.sphereHeightCubeSweep hdense
        (cubeOneInteriorEmbedding unitIntervalInteriorHalf, w)}ᶜ := by
  have hv := (mfderiv_sphereHeight_eq_zero_iff (n := n) v v).2 (Or.inl rfl)
  have hnv := (mfderiv_sphereHeight_eq_zero_iff (n := n) v (-v)).2 (Or.inr rfl)
  rintro ⟨y, w'⟩ hq heq
  simp only [prodSubspace, range_ofSubset_map] at hq
  rcases hq with hq | hq
  · -- The first coordinate is an end of the interval, sent to a pole, while the point at half
    -- the duration of a trajectory is not a pole.
    obtain ⟨i, hi⟩ := (mem_compl_range_cubeOneInteriorEmbedding_iff y).1 hq
    have h₁ : hX.sphereHeightSweep hdense
        ((y : ULift.{0} (I^(Fin 1))).down 0, (w' : hX.morseBrokenTrajectorySpace c v (-v))) ∉
          ({v, -v} : Set (sphere (0 : E) 1))ᶜ := fun h ↦ by
      have ht := (hX.sphereHeightSweep_mem_compl_iff hdense _ _).1 h
      rw [Subsingleton.elim (0 : Fin 1) i] at ht
      rcases hi with hi | hi <;> simp [hi] at ht
    have h₂ := (hX.sphereHeightSweep_mem_compl_iff hdense
      ((cubeOneInteriorEmbedding unitIntervalInteriorHalf).down 0) w).2
        (by norm_num [cubeOneInteriorEmbedding_down_apply, coe_inclusion])
    exact h₁ ((mem_singleton_iff.1 heq) ▸ h₂)
  · -- The trajectory space of the height function has no boundary.
    refine hq ⟨⟨w', ?_⟩, rfl⟩
    rw [hX.morseBrokenTrajectorySpaceBoundary_sphereHeight_eq_empty c hv hnv]
    exact notMem_empty _

/-- **The sweep of the trajectories of the height function has local degree one.** Let `μ` be a
class of the trajectory space `L(v, -v)` that generates its local homology at the trajectory `w`.
The cross product of the class of the unit interval relative to its ends with `μ`, carried by the
sweep `(t, w) ↦ w(t)` to the sphere, generates the local homology of the sphere at the point of `w`
at half its duration. -/
theorem span_homologyMap_sphereHeightCubeSweep_eq_top (k : Type)
    [CommRing k] {q : ℕ}
    (μ : ((TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c v (-v)))
      (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c v (-v))ᶜ →
        hX.morseBrokenTrajectorySpace c v (-v)))ᶜ).cubicalChainComplex k).homology q)
    (w : ↥(hX.morseBrokenTrajectorySpaceBoundary c v (-v))ᶜ)
    (hμ : (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self w)) q
        ((TopPair.singularCubicalHomologyIso k _ q).inv.hom μ)) = ⊤) :
    (k ∙ (homologyMap (cubicalChainComplexMap k
      (ofSubsetMap _ (hX.mapsTo_sphereHeightCubeSweep_prodSubspace hdense w))) (1 + q)).hom
        ((homologyMap ((TopPair.ofSubset (X := TopCat.of (ULift.{0} (I^(Fin 1))))
          (range cubeOneInteriorEmbedding)ᶜ).cubicalChainComplexProdComparison k
            (TopPair.ofSubset (X := TopCat.of (hX.morseBrokenTrajectorySpace c v (-v)))
              (range (Subtype.val : ↥(hX.morseBrokenTrajectorySpaceBoundary c v (-v))ᶜ →
                hX.morseBrokenTrajectorySpace c v (-v)))ᶜ)) (1 + q)).hom
          ((GradedObject.Monoidal.ιTensorObj _ _ 1 q (1 + q) rfl ≫
            cubicalHomologyKunnethPair k _ _ (1 + q)).hom (cubeOneInteriorClass k ⊗ₜ μ)))) = ⊤ := by
  have hv := (mfderiv_sphereHeight_eq_zero_iff (n := n) v v).2 (Or.inl rfl)
  have hnv := (mfderiv_sphereHeight_eq_zero_iff (n := n) v (-v)).2 (Or.inr rfl)
  have hcl : IsClosed (hX.morseBrokenTrajectorySpaceBoundary c v (-v)) := by
    rw [hX.morseBrokenTrajectorySpaceBoundary_sphereHeight_eq_empty c hv hnv]
    exact isClosed_empty
  have hj₂ := hcl.isOpen_compl.isOpenEmbedding_subtypeVal
  have hg : IsOpenEmbedding fun r : unitIntervalInterior ×
      ↥(hX.morseBrokenTrajectorySpaceBoundary c v (-v))ᶜ ↦
        hX.sphereHeightCubeSweep hdense (cubeOneInteriorEmbedding r.1, (r.2 : _)) := by
    have he : (fun r : unitIntervalInterior × ↥(hX.morseBrokenTrajectorySpaceBoundary c v (-v))ᶜ ↦
        hX.sphereHeightCubeSweep hdense (cubeOneInteriorEmbedding r.1, (r.2 : _))) =
          (fun r : unitIntervalInterior × hX.morseBrokenTrajectorySpace c v (-v) ↦
            hX.sphereHeightSweep hdense
              (inclusion (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1)) r.1, r.2)) ∘
                Prod.map id Subtype.val := by
      funext r
      rw [Function.comp_apply, sphereHeightCubeSweep_apply, cubeOneInteriorEmbedding_down_apply]
      rfl
    rw [he]
    exact (hX.isOpenEmbedding_sphereHeightSweep hdense).comp (IsOpenEmbedding.id.prodMap hj₂)
  exact span_homologyMap_cubicalChainComplexMap_cubicalHomologyKunnethPair_eq_top
    isOpenEmbedding_cubeOneInteriorEmbedding hj₂ (F := ℝ) (Module.finrank_self ℝ) rfl
    (cubeOneInteriorClass k) μ (hX.sphereHeightCubeSweep hdense) hg
    (unitIntervalInteriorHalf, w) (span_localHomologyRestriction_cubeOneInteriorClass k) hμ
    (hX.mapsTo_sphereHeightCubeSweep_prodSubspace hdense w)

end Degree

end IsAdaptedPseudoGradient

end TauCeti
