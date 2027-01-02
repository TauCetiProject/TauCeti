/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CutEnd.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Defs
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Finite
import TauCeti.MeasureTheory.Function.Jacobian.Plane

/-!
# Floer solutions on plumbed pairs of pants with prescribed ends

Let the output end `∞` of a pair of pants `S_a`, with end Hamiltonians `H^a_r`, be plumbed into the
input end `q` of a pair of pants `S_b`, with end Hamiltonians `H^b_r`, where `H^b_q = H^a_∞`, along
a neck of length `L`. The result is the four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ_L(1)}`, for the
plumbing map `ψ_L`, with the plumbed perturbation `TauCeti.Floer.plumbedPerturbation`. This file
studies the solutions of the Floer equation on `Σ_L` in a symplectic vector space `(V, ω)`, with
values in a set `B`, which converge to given one-periodic orbits along the four ends of `Σ_L`: the
ends `r ≠ q` of `S_b` and `r ≠ ∞` of `S_a`. For a fixed end `q`, the spheres `Σ_L` with `L → ∞` form
one of the two long-neck ends of the family of four-punctured spheres that compares the two ways of
composing pair-of-pants products. Here the neck length is fixed, but the energy bound is uniform in
`L > 4`.

* **The two pieces.** On the part of `S_b` below the height `L - 2` of the end `q`, and, after the
  plumbing map, on the part of `S_a` below the height `L - 2` of the end `∞`, the perturbation is
  that of a pair of pants. If the almost complex structures are there those of `S_b` and `S_a`, a
  solution on `Σ_L` restricts to solutions on pairs of pants with one end cut at the height `L - 2`
  (`TauCeti.SymplecticForm.IsFloerPairOfPantsBelow`).
* **The energy bound.** By the energy identity on `Σ_L`
  (`TauCeti.SymplecticForm.lintegral_floerEnergyDensity_plumbedPerturbation_eq`), the energy is the
  sum of the actions at the four ends minus the integrated curvature of the perturbation. For maps
  with values in a compact set `B` the latter is bounded uniformly in `L > 4`
  (`TauCeti.SymplecticForm.exists_forall_abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le`).

## Main definitions

* `TauCeti.SymplecticForm.floerPlumbedSpheresWithEnds`: the solutions on the plumbed sphere with
  prescribed ends.

## Main results

* `TauCeti.SymplecticForm.isFloerPairOfPantsBelow_of_mem_floerPlumbedSpheresWithEnds` and
  `TauCeti.SymplecticForm.isFloerPairOfPantsBelow_comp_of_mem_floerPlumbedSpheresWithEnds`: the
  receiving and the inserted piece of a solution.
* `TauCeti.SymplecticForm.contDiffOn_of_mem_floerPlumbedSpheresWithEnds`: solutions are of class
  `C^ℓ` for structures of class `C^ℓ` and Hamiltonians of class `C^{ℓ + 1}`.
* `TauCeti.SymplecticForm.mem_floerPlumbedSpheresWithEnds_congr`: being a solution only depends on
  the values on the plumbed sphere.

In the same namespace:

* `exists_forall_setLIntegral_floerEnergyDensity_le_of_mem_floerPlumbedSpheresWithEnds`: the energy
  bound, uniform in the neck length `L > 4`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on glued surfaces and the energy of solutions on them.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, EMS (2008), Section 8
  (perturbation data, curvature and energy).
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere TauCeti.Floer
open TauCeti.Complex TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {Ha Hb : Puncture → ℝ → V → ℝ} {q : Puncture} {L : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V}
  {x : ∀ r, r ≠ q → ω.periodicOrbitsIn (Hb r) B} {x' : ∀ r, r ≠ inf → ω.periodicOrbitsIn (Ha r) B}
  {u : ℝ × ℝ → V}

/-! ### The solution set -/

variable (ω q L J) in
/-- **Floer solutions on the plumbed sphere with prescribed ends.** Let the output end of a pair of
pants with end Hamiltonians `Ha` be plumbed into the input end `q` of a pair of pants with end
Hamiltonians `Hb`, along a neck of length `L`. This is the set of `C¹` solutions `u` of the Floer
equation `(du - X_K)^{0,1} = 0` on the plumbed sphere `ℂ ∖ {0, 1, ψ(1)}`, for the plumbed
perturbation `K` and the almost complex structures `J(z, u)`, with values in `B`, which converge,
uniformly and in action, to the one-periodic orbit `x_r` along every end `r ≠ q` of the receiving
pair of pants, and to `x'_r` along the end `r ≠ ∞` of the inserted one. The ends are read in the
positive end charts, the second ones after the plumbing map `ψ`. The energy is not mentioned: for
`C¹` one-periodic Hamiltonians, tamed structures and compact `B`, the energy of the `C²` elements
(all of them, for `C³` Hamiltonians and `C²` structures, if `L > 4`, by
`contDiffOn_of_mem_floerPlumbedSpheresWithEnds`) is bounded in terms of the ends, uniformly in
`L > 4`, by `exists_forall_setLIntegral_floerEnergyDensity_le_of_mem_floerPlumbedSpheresWithEnds`,
both in this namespace. -/
def floerPlumbedSpheresWithEnds (x : ∀ r, r ≠ q → ω.periodicOrbitsIn (Hb r) B)
    (x' : ∀ r, r ≠ inf → ω.periodicOrbitsIn (Ha r) B) : Set (ℝ × ℝ → V) :=
  {u | ContDiffOn ℝ 1 u {z | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} ∧
    (∀ z, ((Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1) → u z ∈ B ∧
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
    (∀ r hr, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian Hb r)
          (fun t ↦ (u ∘ positiveEndChart r) (s, t))) atTop
          (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian Hb r) fun t ↦
            (x r hr).val (r.endSign * t))) ∧
        TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t))
          (fun t ↦ (x r hr).val (r.endSign * t)) atTop) ∧
    ∀ r hr, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian Ha r)
          (fun t ↦ ((u ∘ realChart (q.plumbingMap L)) ∘ positiveEndChart r) (s, t))) atTop
          (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian Ha r) fun t ↦
            (x' r hr).val (r.endSign * t))) ∧
        TendstoUniformly
          (fun s t ↦ ((u ∘ realChart (q.plumbingMap L)) ∘ positiveEndChart r) (s, t))
          (fun t ↦ (x' r hr).val (r.endSign * t)) atTop}

theorem mem_floerPlumbedSpheresWithEnds :
    u ∈ ω.floerPlumbedSpheresWithEnds q L J x x' ↔
      ContDiffOn ℝ 1 u {z | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} ∧
      (∀ z, ((Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
          Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1) → u z ∈ B ∧
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      (∀ r hr, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian Hb r)
            (fun t ↦ (u ∘ positiveEndChart r) (s, t))) atTop
            (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian Hb r) fun t ↦
              (x r hr).val (r.endSign * t))) ∧
          TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart r) (s, t))
            (fun t ↦ (x r hr).val (r.endSign * t)) atTop) ∧
      ∀ r hr, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian Ha r)
            (fun t ↦ ((u ∘ realChart (q.plumbingMap L)) ∘ positiveEndChart r) (s, t))) atTop
            (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian Ha r) fun t ↦
              (x' r hr).val (r.endSign * t))) ∧
          TendstoUniformly
            (fun s t ↦ ((u ∘ realChart (q.plumbingMap L)) ∘ positiveEndChart r) (s, t))
            (fun t ↦ (x' r hr).val (r.endSign * t)) atTop :=
  Iff.rfl

/-- **Solutions on the plumbed sphere are maps on the plumbed sphere.** For a positive neck length,
membership in the set of Floer solutions with prescribed ends only depends on the values on the
plumbed sphere `ℂ ∖ {0, 1, ψ(1)}`. -/
theorem mem_floerPlumbedSpheresWithEnds_congr (hq : q ≠ inf) (hL : 0 < L) {v : ℝ × ℝ → V}
    (h : EqOn u v {z | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) :
    u ∈ ω.floerPlumbedSpheresWithEnds q L J x x' ↔
      v ∈ ω.floerPlumbedSpheresWithEnds q L J x x' := by
  have hgerm (z : ℝ × ℝ) (hz : z ∈ {z | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) : u =ᶠ[𝓝 z] v :=
    eventuallyEq_of_mem ((isOpen_plumbedSphere q L).mem_nhds hz) h
  -- At positive heights the loops along the four ends lie in the plumbed sphere.
  have hb (r : Puncture) (hr : r ≠ q) {s : ℝ} (hs : 0 < s) (t : ℝ) :
      u (positiveEndChart r (s, t)) = v (positiveEndChart r (s, t)) := by
    obtain ⟨h₁, h₂⟩ := positiveEndChart_mem_and_fst_positiveEndCoord_nonpos hr (ζ := (s, t)) hs
    rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at h₂
    exact h ⟨mem_thricePuncturedSphereReal_iff.1 h₁,
      q.ne_plumbingMap_one_of_re_endCoord_le (h₂.trans hL.le)⟩
  have ha (r : Puncture) (hr : r ≠ inf) {s : ℝ} (hs : 0 < s) (t : ℝ) :
      u (realChart (q.plumbingMap L) (positiveEndChart r (s, t))) =
        v (realChart (q.plumbingMap L) (positiveEndChart r (s, t))) := by
    obtain ⟨h₁, h₂⟩ := positiveEndChart_mem_and_fst_positiveEndCoord_nonpos hr (ζ := (s, t)) hs
    rw [fst_positiveEndCoord, endSign_inf] at h₂
    refine h ?_
    rw [mem_ofPred_eq, equivRealProdCLM_symm_realChart]
    exact mapsTo_plumbingMap hq ⟨mem_thricePuncturedSphereReal_iff.1 h₁, by linarith⟩
  rw [mem_floerPlumbedSpheresWithEnds, mem_floerPlumbedSpheresWithEnds]
  refine and_congr (contDiffOn_congr fun z hz ↦ h hz) (and_congr (forall₂_congr fun z hz ↦ by
    rw [h hz, ω.perturbedFDeriv_congr_of_eventuallyEq _ _ (hgerm z hz)]) (and_congr
      (forall₂_congr fun r hr ↦ and_congr (tendsto_congr' ?_) (tendstoUniformly_congr ?_))
      (forall₂_congr fun r hr ↦ and_congr (tendsto_congr' ?_) (tendstoUniformly_congr ?_))))
  · exact (eventually_gt_atTop 0).mono fun s hs ↦
      congrArg (ω.hamiltonianAction (positiveEndHamiltonian Hb r)) (funext (hb r hr hs))
  · exact (eventually_gt_atTop 0).mono fun s hs ↦ funext (hb r hr hs)
  · exact (eventually_gt_atTop 0).mono fun s hs ↦
      congrArg (ω.hamiltonianAction (positiveEndHamiltonian Ha r)) (funext (ha r hr hs))
  · exact (eventually_gt_atTop 0).mono fun s hs ↦ funext (ha r hr hs)

/-! ### The two pieces -/

section Pieces

variable {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V}

/-- The part of the receiving pair of pants below the height `L - 2` of the end `q` lies in the
plumbed sphere. -/
private theorem mem_plumbedSphere_of_fst_positiveEndCoord_lt (hq : q ≠ inf) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord q z).1) ⁻¹' Iio (L - 2)) :
    ((Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1) ∧
      (q.endCoord (Complex.equivRealProdCLM.symm z)).re < L - 2 := by
  have h : (q.endCoord (Complex.equivRealProdCLM.symm z)).re < L - 2 := by
    simpa only [mem_preimage, mem_Iio, fst_positiveEndCoord, endSign_eq_one hq, one_mul] using hz.2
  exact ⟨⟨mem_thricePuncturedSphereReal_iff.1 hz.1,
    q.ne_plumbingMap_one_of_re_endCoord_le (by linarith)⟩, h⟩

/-- The plumbing map carries the part of the inserted pair of pants below the height `L - 2` of the
end `∞` into the plumbed sphere. -/
private theorem realChart_plumbingMap_mem_plumbedSphere_of_lt (hq : q ≠ inf) {w : ℝ × ℝ}
    (hw : w ∈ thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord inf z).1) ⁻¹' Iio (L - 2)) :
    ((Complex.equivRealProdCLM.symm (realChart (q.plumbingMap L) w) ≠ 0 ∧
      Complex.equivRealProdCLM.symm (realChart (q.plumbingMap L) w) ≠ 1) ∧
      Complex.equivRealProdCLM.symm (realChart (q.plumbingMap L) w) ≠ q.plumbingMap L 1) ∧
      2 - L < (inf.endCoord (Complex.equivRealProdCLM.symm w)).re := by
  have h : 2 - L < (inf.endCoord (Complex.equivRealProdCLM.symm w)).re := by
    have := hw.2
    rw [mem_preimage, mem_Iio, fst_positiveEndCoord, endSign_inf] at this
    linarith
  rw [equivRealProdCLM_symm_realChart]
  exact ⟨mapsTo_plumbingMap hq ⟨mem_thricePuncturedSphereReal_iff.1 hw.1, by linarith⟩, h⟩

/-- **The receiving piece.** Let `Hb q = Ha ∞`. If the structures on the plumbed sphere are `J_b` on
the receiving pair of pants up to the height `L - 2` of the end `q`, then a solution on the plumbed
sphere of energy at most `E` is, below this height, a solution on the receiving pair of pants, of
energy at most `E`. -/
theorem isFloerPairOfPantsBelow_of_mem_floerPlumbedSpheresWithEnds (hq : q ≠ inf)
    (hab : Hb q = Ha inf)
    (hJb : ∀ z ∈ thricePuncturedSphereReal,
      (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L - 2 → J z = Jb z)
    (hu : u ∈ ω.floerPlumbedSpheresWithEnds q L J x x') {E : ℝ}
    (hE : ∫⁻ z in {z | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
      u z) ≤ ENNReal.ofReal E) :
    ω.IsFloerPairOfPantsBelow (pairOfPantsPerturbation Hb) Jb B E q (L - 2) u := by
  obtain ⟨hu₁, hu₂, -⟩ := mem_floerPlumbedSpheresWithEnds.1 hu
  have hK {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal ∩
      (fun z ↦ (positiveEndCoord q z).1) ⁻¹' Iio (L - 2)) (v : ℂ) :
      (fun x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x v) =
        fun x ↦ pairOfPantsPerturbation Hb (Complex.equivRealProdCLM.symm z) x v :=
    funext fun y ↦ by rw [plumbedPerturbation_of_re_endCoord_le hq hab
      (mem_plumbedSphere_of_fst_positiveEndCoord_lt hq hz).2.le]
  refine ⟨hu₁.mono fun z hz ↦ (mem_plumbedSphere_of_fst_positiveEndCoord_lt hq hz).1,
    fun z hz ↦ (hu₂ z (mem_plumbedSphere_of_fst_positiveEndCoord_lt hq hz).1).1,
    fun z hz ↦ ?_, ?_⟩
  · have h := mem_plumbedSphere_of_fst_positiveEndCoord_lt hq hz
    rw [← hJb z hz.1 h.2.le, ω.perturbedFDeriv_congr
      (Ks' := fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
      (Kt' := fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
      u (hK hz 1).symm (hK hz Complex.I).symm]
    exact (hu₂ z h.1).2
  · rw [setLIntegral_congr_fun (isOpen_fst_positiveEndCoord_lt q _).measurableSet fun z hz ↦
      congrArg ENNReal.ofReal (ω.floerEnergyDensity_congr_perturbation
        (Ks' := fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (Kt' := fun z x ↦
          plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        u (hK hz 1).symm (hK hz Complex.I).symm)]
    exact (lintegral_mono_set fun z hz ↦
      (mem_plumbedSphere_of_fst_positiveEndCoord_lt hq hz).1).trans hE

/-- **The inserted piece.** Let the Hamiltonians `Ha` and `Hb` be `C¹` and one-periodic, with
`Hb q = Ha ∞`, and let the neck length be `L > 4`. If the structures on the plumbed sphere, read
through the plumbing map, are `J_a` on the inserted pair of pants up to the height `L - 2` of the
end `∞`, then a solution on the plumbed sphere of energy at most `E`, read through the plumbing map,
is below this height a solution on the inserted pair of pants, of energy at most `E`. -/
theorem isFloerPairOfPantsBelow_comp_of_mem_floerPlumbedSpheresWithEnds (hq : q ≠ inf)
    (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContDiff ℝ 1 (uncurry (Ha r))) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r)))
    (hab : Hb q = Ha inf) (hL : 4 < L)
    (hJa : ∀ w ∈ thricePuncturedSphereReal,
      2 - L ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J (realChart (q.plumbingMap L) w) = Ja w)
    (hu : u ∈ ω.floerPlumbedSpheresWithEnds q L J x x') {E : ℝ}
    (hE : ∫⁻ z in {z | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
      u z) ≤ ENNReal.ofReal E) :
    ω.IsFloerPairOfPantsBelow (pairOfPantsPerturbation Ha) Ja B E inf (L - 2)
      (u ∘ realChart (q.plumbingMap L)) := by
  obtain ⟨hu₁, hu₂, -⟩ := mem_floerPlumbedSpheresWithEnds.1 hu
  have hmem {w : ℝ × ℝ} (hw : w ∈ thricePuncturedSphereReal ∩
      (fun z ↦ (positiveEndCoord inf z).1) ⁻¹' Iio (L - 2)) :=
    realChart_plumbingMap_mem_plumbedSphere_of_lt hq hw
  have hd {w : ℝ × ℝ} (hw : w ∈ thricePuncturedSphereReal ∩
      (fun z ↦ (positiveEndCoord inf z).1) ⁻¹' Iio (L - 2)) :
      DifferentiableAt ℝ u (realChart (q.plumbingMap L) w) :=
    (hu₁.differentiableOn one_ne_zero).differentiableAt
      ((isOpen_plumbedSphere q L).mem_nhds (hmem hw).1)
  refine ⟨hu₁.comp (contDiff_realChart_plumbingMap q L).contDiffOn fun w hw ↦ (hmem hw).1,
    fun w hw ↦ (hu₂ _ (hmem hw).1).1, fun w hw ↦ ?_, ?_⟩
  · rw [← hJa w hw.1 (hmem hw).2.le]
    exact ω.isComplexLinearMap_perturbedFDeriv_comp_realChart_plumbingMap hq hHa hHb hHas hHbs hab
      hL ⟨mem_thricePuncturedSphereReal_iff.1 hw.1, (hmem hw).2⟩ (hd hw) (hu₂ _ (hmem hw).1).2
  · rw [← lintegral_ofReal_image_eq_lintegral_ofReal_of_eq_abs_det_mul
      (isOpen_fst_positiveEndCoord_lt inf _).measurableSet
      (leftInverse_realChart_plumbingMap q L).injective.injOn
      (fun w _ ↦ (contDiff_realChart_plumbingMap q L (n := 1)).differentiable one_ne_zero w)
      fun w hw ↦ ?_]
    · refine (lintegral_mono_set ?_).trans hE
      rintro _ ⟨w, hw, rfl⟩
      exact (hmem hw).1
    · rw [abs_of_nonneg (det_fderiv_realChart_plumbingMap_nonneg q L w)]
      have hwL := (hmem hw).2
      simpa only [floerEnergyDensity_constSmooth] using
        SmoothTwoForm.floerEnergyDensity_comp_realChart_plumbingMap ω.constSmooth hq hHa hHb
          (fun r ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHas r).contMDiff)
          (fun r ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHbs r).contMDiff) hab hL
          (mem_thricePuncturedSphereReal_iff.1 hw.1) (by rw [endSign_inf]; linarith)
          (hd hw).mdifferentiableAt

/-- **Elliptic regularity on the plumbed sphere.** For one-periodic Hamiltonians `Ha` and `Hb`
of class `C^{ℓ + 1}` with `Hb q = Ha ∞`, and almost complex structures of class `C^ℓ`, `ℓ ≤ ∞`, the
Floer solutions on the plumbed sphere of neck length `L > 4` are of class `C^ℓ`. -/
theorem contDiffOn_of_mem_floerPlumbedSpheresWithEnds {ℓ : ℕ∞} (hq : q ≠ inf)
    (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContDiff ℝ (ℓ + 1) (uncurry (Ha r)))
    (hHbs : ∀ r, ContDiff ℝ (ℓ + 1) (uncurry (Hb r))) (hab : Hb q = Ha inf) (hL : 4 < L)
    (hJ : ContDiffOn ℝ ℓ
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      ({z | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} ×ˢ univ))
    (hu : u ∈ ω.floerPlumbedSpheresWithEnds q L J x x') :
    ContDiffOn ℝ ℓ u {z | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} := by
  obtain ⟨hu₁, hu₂, -⟩ := mem_floerPlumbedSpheresWithEnds.1 hu
  have hO := isOpen_plumbedSphere q L
  exact ω.contDiffOn_of_isComplexLinearMap_perturbedFDeriv hO (hO.prod isOpen_univ) hJ
    (contDiffOn_uncurry_plumbedPerturbation (n := ℓ + 1) hq hHa hHb hHas hHbs hab hL 1)
    (contDiffOn_uncurry_plumbedPerturbation (n := ℓ + 1) hq hHa hHb hHas hHbs hab hL Complex.I)
    (fun _ hz ↦ ⟨hz, mem_univ _⟩) hu₁ fun z hz ↦ (hu₂ z hz).2

end Pieces

/-! ### The energy bound -/

section Energy

/-- **The ends bound the energy of a solution on a plumbed sphere, uniformly in the neck length.**
Let the Hamiltonians `Ha` and `Hb` be `C¹` and one-periodic, with `Hb q = Ha ∞`, and let `B` be
compact. For given orbits `x_r` and `x'_r` there is a constant `E` such that, for every neck length
`L > 4` and all almost complex structures tamed by `ω` on `B`, every `C²` solution with values in
`B` and these ends has energy at most `E`. -/
theorem exists_forall_setLIntegral_floerEnergyDensity_le_of_mem_floerPlumbedSpheresWithEnds
    (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContDiff ℝ 1 (uncurry (Ha r))) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r)))
    (hab : Hb q = Ha inf) (hB : IsCompact B) (x : ∀ r, r ≠ q → ω.periodicOrbitsIn (Hb r) B)
    (x' : ∀ r, r ≠ inf → ω.periodicOrbitsIn (Ha r) B) :
    ∃ E, ∀ L, 4 < L → ∀ J : ℝ × ℝ → V → AlmostComplexStructure V,
      (∀ z, ((Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1) → ∀ y ∈ B, ω.Tames (J z y)) →
      ∀ u ∈ ω.floerPlumbedSpheresWithEnds q L J x x',
        ContDiffOn ℝ 2 u {z | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
          Complex.equivRealProdCLM.symm z ≠ 1) ∧
          Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} →
        ∫⁻ z in {z | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
          Complex.equivRealProdCLM.symm z ≠ 1) ∧
          Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1},
          ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
            u z) ≤ ENNReal.ofReal E := by
  classical
  obtain ⟨C, hC⟩ :=
    ω.exists_forall_abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le hq hHa hHb hHas hHbs
      hab hB
  let a (r : Puncture) : ℝ := if h : r = q then 0 else
    ω.hamiltonianAction (positiveEndHamiltonian Hb r) fun t ↦ (x r h).val (r.endSign * t)
  let a' (r : Puncture) : ℝ := if h : r = inf then 0 else
    ω.hamiltonianAction (positiveEndHamiltonian Ha r) fun t ↦ (x' r h).val (r.endSign * t)
  refine ⟨∑ r ∈ Finset.univ.erase q, a r + ∑ r ∈ Finset.univ.erase inf, a' r + C,
    fun L hL J hJt u hu hu₂ ↦ ?_⟩
  obtain ⟨-, hufl, hux, hux'⟩ := mem_floerPlumbedSpheresWithEnds.1 hu
  -- The energy identity, with the end actions read in the positive end charts.
  rw [ω.lintegral_floerEnergyDensity_plumbedPerturbation_eq hq hHa hHb hHas hHbs hab hL hu₂
    (J := fun z ↦ J z (u z)) (fun z hz ↦ hJt z hz _ (hufl z hz).1) (fun z hz ↦ (hufl z hz).2)
    (b := fun r ↦ r.endSign * a r) (a := a') (fun r hr ↦ ?_) (fun r hr ↦ ?_)]
  · have hCu := neg_le_of_abs_le (hC L hL _ u (isOpen_plumbedSphere q L).measurableSet
      fun z hz ↦ (hufl z hz).1)
    simp only [endSign_mul_endSign_mul]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine (((hux r hr).1.const_mul r.endSign).congr fun s ↦ ?_).trans_eq ?_
    · simp only [← endChart_mk, hamiltonianAction_comp_endChart (hHb r)]
    · simp only [a, dite_eq_right hr]
  · refine ((hux' r hr).1.congr fun s ↦ ?_).trans_eq ?_
    · have h := hamiltonianAction_comp_endChart (ω := ω) (hHa r) (u ∘ realChart (q.plumbingMap L)) s
      simpa only [endSign_eq_one hr, one_mul, comp_apply, endChart_mk,
        realChart_equivRealProdCLM] using h.symm
    · simp only [a', dite_eq_right hr]

end Energy

end TauCeti.SymplecticForm
