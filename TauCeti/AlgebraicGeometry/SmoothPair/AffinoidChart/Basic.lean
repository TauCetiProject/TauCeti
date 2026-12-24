/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Zariski.Basic
public import TauCeti.RingTheory.Huber.Pair.InfinitesimalLifting
public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Comp
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Pair.Polydisc

/-!
# Affinoid normal crossings charts

An affinoid chart presents the ideal of a boundary as the pullback of a product of
distinct coordinates on a closed polydisc. As in `TauCeti.SmoothPair.AlgebraicChart`,
the equation specifies the ideal itself, retaining multiplicities. The analytic
coordinate map uses Huber's infinitesimal lifting condition and is topologically
of finite type on rings.

The open complement can be tested on the individual coordinates at any valuation,
or equivalently by extending the ideal to the stalk. Charts pull back along
formally étale morphisms of topologically finite type over the base.

## References

* R. Huber, *Étale Cohomology of Rigid Analytic Varieties and Adic Spaces*,
  §1.1 and Definition 1.6.5.
* H. Diao, K.-W. Lan, R. Liu, X. Zhu, *Logarithmic adic spaces: some foundational results*,
  Example 2.3.17, for the coordinate-boundary description.
-/

public section

namespace TauCeti.SmoothPair

open Huber ValuationSpectrum

universe u

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]

/-- A strict normal crossings chart for a boundary ideal on a complete affinoid pair
over `K`. The boundary is cut out by the first `r` coordinates of an étale chart to
the closed unit polydisc, with `r = 0` giving the empty boundary. -/
@[ext] structure AffinoidChart {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsHuberRing A] [CompleteSpace A] [T2Space A] [Algebra K A]
    (S : Pair A) (I : Ideal A) where
  /-- Dimension of the polydisc. -/
  n : ℕ
  /-- Number of boundary coordinates. -/
  r : ℕ
  /-- The boundary coordinates are among the ambient ones. -/
  le : r ≤ n
  /-- Pullback of functions along the coordinate map. -/
  coord : Pair.Hom (Pair.powerBounded (restrictedMvPowerSeriesCompletion n K)) S
  /-- The map is over the specified ground field. -/
  scalars : coord.toRingHom.comp (algebraMap K _) = algebraMap K A
  /-- The coordinate homomorphism is topologically of finite type. -/
  finiteType : IsTopologicallyFiniteType coord.toRingHom
  /-- The coordinate map has unique lifts across closed square-zero thickenings. -/
  etale : coord.IsFormallyEtale
  /-- The coordinate product generates the given ideal. -/
  ideal_eq : I = Ideal.span {coord.toRingHom (∏ i : Fin r, Pair.polydiscVar n K (Fin.castLE le i))}

variable {K} {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsHuberRing A] [CompleteSpace A] [T2Space A] [Algebra K A]
  {S : Pair A} {I : Ideal A}

namespace AffinoidChart

/-- The coordinate homomorphism takes constants to the specified scalars. -/
@[simp] theorem coord_weightedC (c : AffinoidChart K S I) (a : K) :
    c.coord.toRingHom (weightedC (fun _ : Fin c.n ↦ ({1} : Set K))
      isWeightFamily_one_weight a) = algebraMap K A a := by
  rw [← algebraMap_completion_weightedRestrictedSubring_apply]
  exact RingHom.congr_fun c.scalars a

/-- The pullback of the `i`th boundary coordinate. -/
noncomputable def boundaryCoord (c : AffinoidChart K S I) (i : Fin c.r) : A :=
  c.coord.toRingHom (Pair.polydiscVar c.n K (Fin.castLE c.le i))

/-- Each boundary coordinate is the image of its polydisc variable. -/
theorem boundaryCoord_def (c : AffinoidChart K S I) (i : Fin c.r) :
    c.boundaryCoord i = c.coord.toRingHom (Pair.polydiscVar c.n K (Fin.castLE c.le i)) :=
  (rfl)

/-- The local equation of the boundary in this chart. -/
noncomputable def generator (c : AffinoidChart K S I) : A :=
  ∏ i, c.boundaryCoord i

/-- The boundary equation is a product of the individual coordinates. -/
theorem generator_eq_prod (c : AffinoidChart K S I) :
    c.generator = ∏ i, c.boundaryCoord i := (rfl)

/-- The equation generates the boundary ideal. -/
theorem ideal_eq_span_generator (c : AffinoidChart K S I) :
    I = Ideal.span {c.generator} := by
  simpa only [map_prod, generator_eq_prod, boundaryCoord_def] using c.ideal_eq

/-- A function belongs to the boundary ideal precisely when divisible by its equation. -/
theorem mem_ideal_iff (c : AffinoidChart K S I) {x : A} : x ∈ I ↔ c.generator ∣ x := by
  simp only [c.ideal_eq_span_generator, Ideal.mem_span_singleton]

/-- With no boundary coordinates the ideal is the unit ideal. -/
theorem ideal_eq_top_of_r_eq_zero (c : AffinoidChart K S I) (hr : c.r = 0) : I = ⊤ := by
  have h : c.generator = 1 := by
    rw [c.generator_eq_prod]
    exact Finset.prod_eq_one fun i _ ↦ Fin.elim0 (hr ▸ i)
  rw [c.ideal_eq_span_generator, h, Ideal.span_singleton_one]

/-- The boundary complement consists of the points where every boundary coordinate
has nonzero value, including valuations of higher rank. -/
theorem mem_complement_iff (c : AffinoidChart K S I) (v : Spv A) :
    ¬ I ≤ v.supp ↔ ∀ i, c.boundaryCoord i ∉ v.supp := by
  simp [c.ideal_eq_span_generator, c.generator_eq_prod,
    Ideal.IsPrime.prod_mem_iff]

/-- The boundary complement is the intersection of the nonvanishing loci of the
boundary coordinates. -/
theorem compl_spaZeroLocus_eq_iInter (c : AffinoidChart K S I) :
    (spaZeroLocus S.plus I)ᶜ = ⋂ i, {v : spa S.plus | c.boundaryCoord i ∉ v.val.supp} := by
  ext v
  simp [c.mem_complement_iff]

/-- The stalk ideal is the unit ideal exactly where all boundary coordinates are nonvanishing. -/
theorem ideal_map_globalGerm_eq_top_iff (c : AffinoidChart K S I) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus) (v : spa S.plus) :
    I.map (presentationLimitGlobalGerm P S.plus v) = ⊤ ↔ ∀ i, c.boundaryCoord i ∉ v.val.supp := by
  rw [← c.mem_complement_iff, ← mem_spaZeroLocus,
    mem_spaZeroLocus_iff_map_globalGerm_ne_top P
      (fun _ ha ↦ S.isRingOfIntegralElements.isPowerBounded_of_mem ha) hP, not_ne_iff]

section Map

variable {B C : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [IsHuberRing B] [CompleteSpace B] [T2Space B] [Algebra K B]
  [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [IsHuberRing C] [CompleteSpace C] [T2Space C] [Algebra K C]
  {T : Pair B} {U : Pair C} {J : Ideal B} {L : Ideal C}
  (c : AffinoidChart K S I) (f : S.Hom T)
  (hf : f.toRingHom.comp (algebraMap K A) = algebraMap K B)
  (hfin : IsTopologicallyFiniteType f.toRingHom) (het : f.IsFormallyEtale)
  (hJ : I.map f.toRingHom = J)

/-- Pull back a chart along an étale map over the ground field. Specifying the target
ideal by equality with the extension avoids transports when iterating pullbacks. -/
-- Expose the dimensions so that the same indices and series work in both charts.
@[expose] noncomputable def map : AffinoidChart K T J where
  n := c.n
  r := c.r
  le := c.le
  coord := f.comp c.coord
  scalars := by rw [Pair.Hom.toRingHom_comp, RingHom.comp_assoc, c.scalars, hf]
  finiteType := by rw [Pair.Hom.toRingHom_comp]; exact hfin.comp c.finiteType
  etale := het.comp c.etale
  ideal_eq := by
    simpa only [Ideal.map_span, Set.image_singleton, Pair.Hom.toRingHom_comp, RingHom.comp_apply]
      using hJ.symm.trans (congrArg (Ideal.map f.toRingHom) c.ideal_eq)

/-- The target polydisc is unchanged by pullback. -/
@[simp] theorem map_n : (c.map f hf hfin het hJ).n = c.n := (rfl)

/-- Pullback retains the number of boundary coordinates. -/
@[simp] theorem map_r : (c.map f hf hfin het hJ).r = c.r := (rfl)

/-- The new coordinate map is the composite of the two pair morphisms. -/
@[simp] theorem map_coord : (c.map f hf hfin het hJ).coord = f.comp c.coord := (rfl)

/-- Boundary coordinates pull back individually. -/
@[simp] theorem map_boundaryCoord (i : Fin (c.map f hf hfin het hJ).r) :
    (c.map f hf hfin het hJ).boundaryCoord i = f.toRingHom (c.boundaryCoord i) := by
  rw [(c.map f hf hfin het hJ).boundaryCoord_def i, c.boundaryCoord_def i]
  exact RingHom.congr_fun (Pair.Hom.toRingHom_comp f c.coord) _

/-- The new equation is the image of the original boundary equation. -/
@[simp] theorem map_generator :
    (c.map f hf hfin het hJ).generator = f.toRingHom c.generator := by
  simp only [generator_eq_prod, map_boundaryCoord, map_prod]
  -- The index types agree by the dimension computation in map_r.
  rfl

/-- The identity pullback recovers the original chart. -/
@[simp] theorem map_id :
    c.map (Pair.Hom.id S) (by simp)
      (Pair.Hom.isTopologicallyFiniteType_id S).isTopologicallyFiniteType_toRingHom
      (Pair.Hom.isFormallyEtale_id S) (by simp) = c :=
  AffinoidChart.ext rfl rfl (heq_of_eq (Pair.Hom.id_comp c.coord))

/-- Two successive pullbacks coincide with pullback along the composite. -/
@[simp] theorem map_map (g : T.Hom U)
    (hg : g.toRingHom.comp (algebraMap K B) = algebraMap K C)
    (hgfin : IsTopologicallyFiniteType g.toRingHom) (hget : g.IsFormallyEtale)
    (hL : J.map g.toRingHom = L) :
    (c.map f hf hfin het hJ).map g hg hgfin hget hL =
      c.map (g.comp f) (by rw [Pair.Hom.toRingHom_comp, RingHom.comp_assoc, hf, hg])
        (by rw [Pair.Hom.toRingHom_comp]; exact hgfin.comp hfin) (hget.comp het)
        (by rw [Pair.Hom.toRingHom_comp, ← Ideal.map_map, hJ, hL]) :=
  AffinoidChart.ext rfl rfl (heq_of_eq (Pair.Hom.comp_assoc g f c.coord).symm)

end Map

end AffinoidChart

end TauCeti.SmoothPair
