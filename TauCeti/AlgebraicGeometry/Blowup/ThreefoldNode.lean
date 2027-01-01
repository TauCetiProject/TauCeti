/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Blowup.RegularSlice
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Intersection
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.RingTheory.Node.Threefold.Blowup
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.Blowup.IsoLocus
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.IsoLocus
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# The two small resolutions of the threefold node

Let `k` be a commutative ring and let `Z = V(xy - zw)` be the threefold node over `k`, the spectrum
of `TauCeti.ThreefoldNodeRing k`. The planes `V(x, z)` and `V(x, w)` in `Z` pass through the vertex
`x = y = z = w = 0`, where they are not Cartier divisors. This file studies the blowups of `Z` along
these two planes, whose ideal sheaves are `planeIdealSheaf k 2` and `planeIdealSheaf k 3`. They are
the two resolutions of `Z` related by the Atiyah flop.

Each blowup is covered by two copies of affine three-space, so it is smooth over `k` of relative
dimension three. It is an isomorphism exactly away from the vertex section, and its points over the
vertex section have codimension at least two: no divisor of the blowup is contracted. Over the
vertex the fibre is a projective line `ℓ`, and the exceptional divisor `F` of the blowup, the
inverse image of the plane, satisfies `F · ℓ = -1` when `k` is a field.

The fibre is computed on a *regular slice*: the plane `V(x, z)` is cut out in the opposite plane
`V(y, w)` by the regular sequence of the two coordinates `x, z` of that plane, and dually for
`V(x, w)`; see `TauCeti.AlgebraicGeometry.Blowup.RegularSlice`.

## Main definitions

* `TauCeti.ThreefoldNodeRing.planeIdealSheaf k j`: the ideal sheaf of the plane `V(x, z)` for
  `j = 2` and of the plane `V(x, w)` for `j = 3`.
* `TauCeti.ThreefoldNodeRing.planeBlowupChartι`: the charts `𝔸³ ⟶ Bl Z`.

## Main results

* `TauCeti.ThreefoldNodeRing.smoothOfRelativeDimension_blowup_planeIdealSheaf`: the blowups are
  smooth over `k`, of relative dimension three.
* `TauCeti.ThreefoldNodeRing.centre_blowupToBase_planeIdealSheaf`: the blowup morphisms are
  isomorphisms exactly away from the vertex section.
* `TauCeti.ThreefoldNodeRing.two_le_coheight_of_blowupToBase_mem_centre`: the points of the blowups
  over the vertex section have codimension at least two.
* `TauCeti.ThreefoldNodeRing.exists_isPullback_projectiveLine_blowup_planeIdealSheaf`: the fibre
  over the vertex is a projective line, on which the exceptional ideal is `𝒪(1)`.
* `TauCeti.ThreefoldNodeRing.exists_vertex_fiber_iso_projectiveLine`: over a field, the exceptional
  curve is `ℙ¹_k` and the exceptional divisor has degree `-1` on it.

## References

* M. F. Atiyah, *On analytic surfaces with double points*, Proc. Roy. Soc. London Ser. A 247 (1958),
  237-244.
* J. Kollár and S. Mori, *Birational geometry of algebraic varieties*, Cambridge Tracts in
  Mathematics 134 (1998), Chapter 6.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MvPolynomial
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.ThreefoldNodeRing

variable (k : Type u) [CommRing k]

/-- The ideal sheaf of a plane through the vertex of the threefold node `V(xy - zw)`: of `V(x, z)`
for `j = 2`, and of `V(x, w)` for `j = 3`. -/
abbrev planeIdealSheaf (j : Fin 4) : (Spec (.of (ThreefoldNodeRing k))).IdealSheafData :=
  ofIdealSpec (R := .of (ThreefoldNodeRing k)) (planeIdeal k j)

variable {k} {i j m : Fin 4}

/-- On the identity chart of the node, the centre is defined by any two generators of the ideal of
the plane. -/
private theorem comap_id_planeIdealSheaf {s t : ThreefoldNodeRing k}
    (h : Ideal.span {s, t} = planeIdeal k m) :
    (planeIdealSheaf k m).comap (𝟙 _) =
      ofIdealSpec (R := .of (ThreefoldNodeRing k))
        (Ideal.span {s, t} : Ideal (ThreefoldNodeRing k)) := by
  rw [comap_id, h]

/-! ### The charts -/

/-- **The charts of the blowup of a plane in the threefold node.** Let `s = coord k i` and
`t = coord k j` be the two coordinates generating the ideal of the plane, in either order. This is
the chart of the blowup of the plane on which `s` generates the exceptional ideal, as an open
immersion of affine three-space with coordinates `s`, `t/s` and the coordinate opposite to `t`. -/
def planeBlowupChartι (hij : j ≠ i) (hij' : j ≠ opposite i)
    (h : Ideal.span {coord k i, coord k j} = planeIdeal k m) :
    Spec (.of (MvPolynomial (Fin 3) k)) ⟶ (planeIdealSheaf k m).blowup :=
  letI S := Localization.Away (coord k i)
  Spec.map (affineBlowupEquivMvPolynomial S hij hij').toRingEquiv.toCommRingCatIso.hom ≫
    affineBlowupι S (Ideal.subset_span (Set.mem_insert _ _)) ≫
      (planeIdealSheaf k m).blowupChartSpec (𝟙 _) (comap_id_planeIdealSheaf h)

/-- The image of an affine chart of a blowup, with the ideal of the centre presented in two ways. -/
private theorem opensRange_affineBlowupι_blowupChartSpec {R : Type u} [CommRing R] {K K' : Ideal R}
    (h : K' = K) {a : R} (T : Type u) [CommRing T] [Algebra R T] [IsLocalization.Away a T]
    (ha : a ∈ K') (I : (Spec (.of R)).IdealSheafData) (hK' : I.comap (𝟙 _) = ofIdealSpec K')
    (hK : I.comap (𝟙 _) = ofIdealSpec K) :
    (affineBlowupι T ha ≫ I.blowupChartSpec (𝟙 _) hK').opensRange =
      I.blowupChartSpec (𝟙 _) hK ''ᵁ Proj.basicOpen (reesAlgebra.grade K)
        (reesAlgebra.monomialDegreeOne (h ▸ ha)) := by
  subst h
  rw [Scheme.Hom.opensRange_comp, opensRange_affineBlowupι]

section planeBlowupChartι

variable (hij : j ≠ i) (hij' : j ≠ opposite i)
  (h : Ideal.span {coord k i, coord k j} = planeIdeal k m)

instance : IsOpenImmersion (planeBlowupChartι hij hij' h) := by
  rw [planeBlowupChartι]
  infer_instance

/-- On a chart, the blowup morphism is given by `planeChartHom`. -/
@[reassoc (attr := simp)]
theorem planeBlowupChartι_blowupToBase :
    planeBlowupChartι hij hij' h ≫ (planeIdealSheaf k m).blowupToBase =
      Spec.map (CommRingCat.ofHom (planeChartHom (k := k) hij hij').toRingHom) := by
  rw [planeBlowupChartι, Category.assoc, Category.assoc, blowupChartSpec_blowupToBase,
    Category.comp_id, affineBlowupι_toSpecCoeff, ← Spec.map_comp]
  congr 1
  ext r
  simp

/-- The image of `planeBlowupChartι` is the standard open `D₊(s T)` of the blowup, the projective
spectrum of the Rees algebra in the variable `T`, where `s = coord k i`. -/
theorem opensRange_planeBlowupChartι :
    (planeBlowupChartι hij hij' h).opensRange =
      (planeIdealSheaf k m).blowupChartSpec (𝟙 _) (comap_id _) ''ᵁ
        Proj.basicOpen (reesAlgebra.grade (planeIdeal k m)) (reesAlgebra.monomialDegreeOne
          (h ▸ Ideal.subset_span (Set.mem_insert _ _) : coord k i ∈ planeIdeal k m)) :=
  (Scheme.Hom.opensRange_comp_of_isIso _ _).trans <|
    opensRange_affineBlowupι_blowupChartSpec h _ _ _ _ _

end planeBlowupChartι

/-- **The charts cover the blowup.** Every point of the blowup of a plane in the threefold node lies
in one of the two charts. -/
theorem exists_mem_opensRange_planeBlowupChartι (hj : j = 2 ∨ j = 3)
    (y : (planeIdealSheaf k j).blowup) :
    ∃ (s t : Fin 4) (hst : t ≠ s) (hst' : t ≠ opposite s)
      (h : Ideal.span {coord k s, coord k t} = planeIdeal k j),
      y ∈ (planeBlowupChartι hst hst' h).opensRange := by
  have hs : Ideal.span (Set.range ![coord k 0, coord k j]) = planeIdeal k j := by
    rw [Matrix.range_cons_cons_empty, planeIdeal_def]
  have hy : y ∈ ((planeIdealSheaf k j).blowupChartSpec (𝟙 _) (comap_id _)).opensRange := by
    rw [opensRange_blowupChartSpec]
    exact ⟨_, rfl⟩
  obtain ⟨z, rfl⟩ := hy
  have hz : z ∈ (⊤ : (Proj (reesAlgebra.grade (planeIdeal k j))).Opens) := trivial
  rw [← iSup_basicOpen_monomialDegreeOne hs, TopologicalSpace.Opens.mem_iSup,
    Fin.exists_fin_two] at hz
  obtain hz | hz := hz
  · refine ⟨0, j, ?_, ?_, (planeIdeal_def j).symm, ?_⟩
    · rcases hj with rfl | rfl <;> simp
    · rcases hj with rfl | rfl <;> simp
    · rw [opensRange_planeBlowupChartι]
      exact ⟨z, hz, rfl⟩
  · refine ⟨j, 0, ?_, ?_, (congrArg _ (Set.pair_comm _ _)).trans (planeIdeal_def j).symm, ?_⟩
    · rcases hj with rfl | rfl <;> simp
    · rcases hj with rfl | rfl <;> simp
    · rw [opensRange_planeBlowupChartι]
      exact ⟨z, hz, rfl⟩

/-! ### Smoothness -/

/-- **The blowups of the threefold node along the planes `V(x, z)` and `V(x, w)` are smooth** over
`k`, of relative dimension three. -/
theorem smoothOfRelativeDimension_blowup_planeIdealSheaf (hj : j = 2 ∨ j = 3) :
    SmoothOfRelativeDimension 3 ((planeIdealSheaf k j).blowupToBase ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (ThreefoldNodeRing k)))) := by
  choose s t hst hst' h hy using exists_mem_opensRange_planeBlowupChartι (k := k) hj
  refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension 3)
    (fun y ↦ (planeBlowupChartι (hst y) (hst' y) (h y)).opensRange)
    (top_le_iff.mp fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hy y⟩)).mpr fun y ↦ ?_
  let c := planeBlowupChartι (hst y) (hst' y) (h y)
  rw [← MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 3)
    c.isoOpensRange.hom, Scheme.Hom.isoOpensRange_hom_ι_assoc,
    planeBlowupChartι_blowupToBase_assoc, ← Spec.map_comp,
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 3)]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  have : Algebra.IsStandardSmoothOfRelativeDimension 3 k (MvPolynomial (Fin 3) k) := inferInstance
  convert (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 3).mpr this
  exact RingHom.ext (planeChartHom (hst y) (hst' y)).commutes

/-! ### The fibre over the vertex -/

/-- The plane `V(x, t)`, where `t` is the coordinate `j`, is cut out in the opposite plane by a
regular sequence. -/
private theorem isWeaklyRegular_restrictOppositePlane (hj : j = 2 ∨ j = 3) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2) k)
      ([coord k 0, coord k j].map (restrictOppositePlane k j)) := by
  simpa [hj] using isWeaklyRegular_map_X (R := k) [(0 : Fin 2), 1] (by decide)

variable (k) in
/-- **The fibre over the vertex is a projective line.** For every `k`-algebra `K`, the fibre over
the vertex `Spec K ⟶ Spec k ⟶ Z` of the blowup of the threefold node `Z` along the plane `V(x, z)`
or `V(x, w)` is the projective line over `K`, and the ideal of the exceptional divisor restricts to
`𝒪(1)` on it. -/
theorem exists_isPullback_projectiveLine_blowup_planeIdealSheaf (hj : j = 2 ∨ j = 3) (K : Type u)
    [CommRing K] [Algebra k K] :
    ∃ g : projectiveLine K ⟶ (planeIdealSheaf k j).blowup,
      IsPullback g (projectiveLine K ↘ Spec (.of K)) (planeIdealSheaf k j).blowupToBase
          (Spec.map (CommRingCat.ofHom ((algebraMap k K).comp (vertexHom k).toRingHom))) ∧
        LineBundleClass.pullback g (LineBundleClass.mk
          (planeIdealSheaf k j).isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf) =
            projectiveLine.twistingSheafClass K 1 := by
  -- The slice is the opposite plane, and `K` is an algebra over it by evaluation at its origin.
  let := (restrictOppositePlane k j).toRingHom.toAlgebra
  let : Algebra (MvPolynomial (Fin 2) k) K := ((algebraMap k K).comp constantCoeff).toAlgebra
  let : Algebra (ThreefoldNodeRing k) K :=
    ((algebraMap k K).comp (vertexHom k).toRingHom).toAlgebra
  have : IsScalarTower (ThreefoldNodeRing k) (MvPolynomial (Fin 2) k) K :=
    .of_algebraMap_eq fun r ↦
      congrArg (algebraMap k K) (constantCoeff_restrictOppositePlane j r).symm
  have hz (i : Fin 4) : algebraMap (ThreefoldNodeRing k) K (coord k i) = 0 := by
    simp [RingHom.algebraMap_toAlgebra]
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 2) k)
      ([coord k 0, coord k j].map (algebraMap _ (MvPolynomial (Fin 2) k))) :=
    isWeaklyRegular_restrictOppositePlane hj
  have h0 : ∀ r ∈ [coord k 0, coord k j], algebraMap (ThreefoldNodeRing k) K r = 0 := by simp [hz]
  have hK : Ideal.ofList [coord k 0, coord k j] = planeIdeal k j := by
    simp [planeIdeal_def, Ideal.span_insert]
  have H := (planeIdealSheaf k j).isPullback_regularPairSliceι_blowupChartSpec K (𝟙 _)
    (comap_id _) hreg h0 hK
  rw [Category.comp_id] at H
  exact ⟨_, H, (planeIdealSheaf k j).pullback_regularPairSliceι_mk_toInvertibleSheaf K (𝟙 _)
    (comap_id _) hreg h0 hK⟩

/-- **The exceptional curves of the Atiyah flop.** Let `k` be a field. The fibre over the vertex of
the blowup of the threefold node `V(xy - zw)` along the plane `V(x, z)` or `V(x, w)` is isomorphic
over `k` to the projective line `ℓ = ℙ¹_k`, and the exceptional divisor `F` of the blowup, whose
ideal is the inverse image of the ideal of the plane, has degree `F · ℓ = -1` on it. -/
theorem exists_vertex_fiber_iso_projectiveLine {k : Type u} [Field k] (hj : j = 2 ∨ j = 3) :
    ∃ e : Limits.pullback (planeIdealSheaf k j).blowupToBase
        (Spec.map (CommRingCat.ofHom (vertexHom k).toRingHom)) ≅ projectiveLine k,
      e.hom ≫ SymmetricAlgebra.projToSpec k (Fin 2 → k) = Limits.pullback.snd _ _ ∧
        LineBundleClass.intersectionNumber k (e.inv ≫ Limits.pullback.fst _ _)
          (LineBundleClass.mk
            (planeIdealSheaf k j).isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf)⁻¹ =
          -1 := by
  obtain ⟨g, H, hg⟩ := exists_isPullback_projectiveLine_blowup_planeIdealSheaf k hj k
  rw [Algebra.algebraMap_self, RingHom.id_comp] at H
  refine ⟨H.isoPullback.symm, ?_, ?_⟩
  · rw [← SymmetricAlgebra.over_eq_projToSpec]
    exact H.isoPullback_inv_snd
  · rw [Iso.symm_inv, H.isoPullback_hom_fst, LineBundleClass.intersectionNumber_def,
      LineBundleClass.pullback_inv, hg, ← projectiveLine.twistingSheafClass_neg,
      projectiveLine.eulerDegree_twistingSheafClass]

/-! ### The centre of the blowup morphism -/

/-- Where the coordinate `l` is invertible, one of the two coordinates of the plane generates its
ideal. -/
private theorem exists_span_eq_planeIdeal_and_mul_mem (hj : j = 2 ∨ j = 3) (l : Fin 4) :
    ∃ s t : Fin 4, Ideal.span {coord k s, coord k t} = planeIdeal k j ∧
      coord k l * coord k t ∈ Ideal.span {coord k s} := by
  have hne : j ≠ 0 := by rcases hj with rfl | rfl <;> simp
  have hne' : j ≠ opposite 0 := by rcases hj with rfl | rfl <;> simp
  have h' : Ideal.span {coord k j, coord k 0} = planeIdeal k j :=
    (congrArg _ (Set.pair_comm _ _)).trans (planeIdeal_def j).symm
  have hmul (s t : Fin 4) : coord k (opposite t) * coord k t ∈ Ideal.span {coord k s} := by
    rw [mul_comm, coord_mul_coord_opposite, ← coord_mul_coord_opposite k s]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hself (s t : Fin 4) : coord k s * coord k t ∈ Ideal.span {coord k s} :=
    Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rcases eq_or_eq_opposite_or hne hne' l with rfl | rfl | rfl | rfl
  exacts [⟨0, j, (planeIdeal_def j).symm, hself _ _⟩, ⟨j, 0, h', hmul _ _⟩,
    ⟨l, 0, h', hself _ _⟩, ⟨0, j, (planeIdeal_def j).symm, hmul _ _⟩]

/-- The blowup of a plane is an isomorphism over the locus where some coordinate is invertible. -/
private theorem mem_isoLocus_of_coord_notMem (hj : j = 2 ∨ j = 3)
    (x : Spec (.of (ThreefoldNodeRing k))) (l : Fin 4) (hl : coord k l ∉ x.asIdeal) :
    x ∈ (planeIdealSheaf k j).blowupToBase.isoLocus := by
  let T := Localization.Away (coord k l)
  let φ := algebraMap (ThreefoldNodeRing k) T
  let g : Spec (.of T) ⟶ Spec (.of (ThreefoldNodeRing k)) := Spec.map (CommRingCat.ofHom φ)
  have : IsOpenImmersion g := IsOpenImmersion.of_isLocalization (coord k l)
  obtain ⟨s, t, h, hmul⟩ := exists_span_eq_planeIdeal_and_mul_mem (k := k) hj l
  have hmap : (planeIdeal k j).map φ = Ideal.span {φ (coord k s)} := by
    have hu : IsUnit (φ (coord k l)) := IsLocalization.Away.algebraMap_isUnit _
    have ht := Ideal.mem_map_of_mem φ hmul
    rw [Ideal.map_span, Set.image_singleton, map_mul, Ideal.unit_mul_mem_iff_mem _ hu] at ht
    rw [← h, Ideal.map_span, Set.image_pair, Set.pair_comm, Ideal.span_insert, sup_eq_right,
      Ideal.span_singleton_le_iff_mem]
    exact ht
  have hg : ((planeIdealSheaf k j).comap g).IsEffectiveCartier := by
    rw [comap_ofIdealSpec, CommRingCat.hom_ofHom, hmap]
    refine isEffectiveCartier_ofIdealSpec_span_singleton ?_
    exact (isRegular_iff_mem_nonZeroDivisors.mpr (Module.Flat.algebraMap_mem_nonZeroDivisors
      (coord_mem_nonZeroDivisors k s))).left.isSMulRegular
  refine (mem_isoLocus_blowupToBase_iff _).mpr ⟨g.opensRange, ?_, ?_⟩
  · obtain ⟨y, hy⟩ : x ∈ Set.range (PrimeSpectrum.comap φ) := by
      rw [PrimeSpectrum.localization_away_comap_range T (coord k l)]
      exact (PrimeSpectrum.mem_basicOpen _ _).mpr hl
    exact Scheme.Hom.mem_opensRange.mpr ⟨y, (Spec.map_apply (CommRingCat.ofHom φ) y).trans hy⟩
  · rw [← g.isoOpensRange_inv_comp, comap_comp]
    exact hg.comap _

/-- **The blowups are isomorphisms exactly away from the vertex.** The blowup of the threefold node
along the plane `V(x, z)` or `V(x, w)` is an isomorphism over a neighbourhood of a point exactly
when the point does not lie on the vertex section `Spec k ⟶ Spec k[x, y, z, w] ⧸ (xy - zw)`. -/
theorem centre_blowupToBase_planeIdealSheaf (hj : j = 2 ∨ j = 3) :
    (planeIdealSheaf k j).blowupToBase.centre =
      Set.range (Spec.map (CommRingCat.ofHom (vertexHom k).toRingHom)) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) ?_
  · have hx' : x ∈ PrimeSpectrum.zeroLocus (Set.range (coord k)) := by
      rintro _ ⟨l, rfl⟩
      by_contra hl
      exact (Scheme.Hom.mem_isoLocus_iff_notMem_centre _).mp
        (mem_isoLocus_of_coord_notMem hj x l hl) hx
    rw [← PrimeSpectrum.zeroLocus_span, ← ker_vertexHom] at hx'
    obtain ⟨v, hv⟩ := (range_comap_of_surjective _ _ (vertexHom_surjective k)).ge hx'
    exact ⟨v, (Spec.map_apply (CommRingCat.ofHom (vertexHom k).toRingHom) v).trans hv⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨g, H, -⟩ := exists_isPullback_projectiveLine_blowup_planeIdealSheaf k hj k
    rw [Algebra.algebraMap_self, RingHom.id_comp] at H
    simpa [Scheme.Hom.mem_isoLocus_iff_notMem_centre] using
      notMem_isoLocus_of_isPullback_projectiveLine H v

/-- **The blowups contract no divisor.** Every point of the blowup of the threefold node along the
plane `V(x, z)` or `V(x, w)` that lies over the centre of the blowup morphism, which is the vertex
section, has codimension at least two. -/
theorem two_le_coheight_of_blowupToBase_mem_centre (hj : j = 2 ∨ j = 3)
    {y : (planeIdealSheaf k j).blowup}
    (hy : (planeIdealSheaf k j).blowupToBase y ∈ (planeIdealSheaf k j).blowupToBase.centre) :
    2 ≤ Order.coheight y := by
  obtain ⟨s, t, hst, hst', h, q, rfl⟩ := exists_mem_opensRange_planeBlowupChartι hj y
  rw [centre_blowupToBase_planeIdealSheaf hj, ← Scheme.Hom.comp_apply,
    planeBlowupChartι_blowupToBase] at hy
  obtain ⟨v, hv⟩ := hy
  -- On points `Spec.map` is `PrimeSpectrum.comap` by definition (`Spec.map_apply`), so the ideal of
  -- an image point is the preimage of the ideal of the point.
  have hcoord (l : Fin 4) : planeChartHom hst hst' (coord k l) ∈ q.asIdeal := by
    have h0 : coord k l ∈ (Spec.map (CommRingCat.ofHom (vertexHom k).toRingHom) v).asIdeal :=
      Ideal.mem_comap.mpr (by simp)
    rw [hv] at h0
    exact Ideal.mem_comap.mp h0
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin 3) k)
      [(X 0 : MvPolynomial (Fin 3) k), X 2] := by
    simpa using isWeaklyRegular_map_X (R := k) [(0 : Fin 3), 2] (by decide)
  rw [coheight_eq_of_isOpenImmersion, ← idealHeight_eq_coheight]
  -- A point of `Spec` is by definition a point of the prime spectrum; this provides the instance
  -- that its ideal is prime.
  let q' : PrimeSpectrum (MvPolynomial (Fin 3) k) := q
  refine hreg.length_le_height q'.asIdeal ?_
  rw [Ideal.ofList, Ideal.span_le]
  intro r hr
  obtain rfl | rfl : r = X 0 ∨ r = X 2 := by simpa using hr
  · simpa using hcoord s
  · simpa using hcoord (opposite t)

end TauCeti.ThreefoldNodeRing
