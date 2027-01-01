/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CutEnd
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Defs
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Action
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Domain
import TauCeti.MeasureTheory.Function.Jacobian.Plane
import TauCeti.MeasureTheory.Integral.Lebesgue.Exhaustion

/-!
# Floer solutions on plumbed pairs of pants with prescribed ends

Let the output end `∞` of a pair of pants `S_a`, with end Hamiltonians `H^a_r`, be plumbed into the
input end `q` of a pair of pants `S_b`, with end Hamiltonians `H^b_r`, where `H^b_q = H^a_∞`, along
a neck of length `L`. The result is the four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ_L(1)}`, for the
plumbing map `ψ_L`, with the plumbed perturbation `TauCeti.Floer.plumbedPerturbation`. This file
studies the solutions of the Floer equation on `Σ_L` in a symplectic vector space `(V, ω)`, with
values in a set `B`, which converge to given one-periodic orbits along the four ends of `Σ_L`: the
ends `r ≠ q` of `S_b` and `r ≠ ∞` of `S_a`. The solutions on `Σ_L` for all `L` are the family that
compares the two ways of composing pair-of-pants products; here the neck length is fixed, but the
estimates do not depend on it.

* **The two pieces.** On the part of `S_b` below the height `L - 2` of the end `q`, and, after the
  plumbing map, on the part of `S_a` below the height `L - 2` of the end `∞`, the perturbation is
  that of a pair of pants. If the almost complex structures are there those of `S_b` and `S_a`, a
  solution on `Σ_L` restricts to solutions on pairs of pants with one end cut at the height `L - 2`
  (`TauCeti.SymplecticForm.IsFloerPairOfPantsBelow`).
* **The energy bound.** By the energy identity on the truncations of `Σ_L`, the energy is the sum of
  the actions at the four ends minus the integrated curvature of the perturbation. For maps with
  values in a compact set `B` the latter is bounded uniformly in `L`: cutting the Hamiltonians off
  outside a neighbourhood of `B` does not change it, and bounded Hamiltonians have bounded
  integrated curvature.

## Main definitions

* `TauCeti.SymplecticForm.floerPlumbedSpheresWithEnds`: the solutions on the plumbed sphere with
  prescribed ends.

## Main results

* `TauCeti.SymplecticForm.isFloerPairOfPantsBelow_of_mem_floerPlumbedSpheresWithEnds` and
  `TauCeti.SymplecticForm.isFloerPairOfPantsBelow_comp_of_mem_floerPlumbedSpheresWithEnds`: the
  receiving and the inserted piece of a solution.
* `TauCeti.SymplecticForm.contDiffOn_of_mem_floerPlumbedSpheresWithEnds`: solutions are smooth.

In the same namespace:

* `exists_forall_abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le`: the bound on the
  integrated curvature over a compact set.
* `exists_forall_setLIntegral_floerEnergyDensity_le_of_mem_floerPlumbedSpheresWithEnds`: the energy
  bound, uniform in the neck length.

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
tamed structures and compact `B` it is bounded in terms of the ends, uniformly in `L`, by
`exists_forall_setLIntegral_floerEnergyDensity_le_of_mem_floerPlumbedSpheresWithEnds`,
in this namespace. -/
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

/-- **The receiving piece.** If the structures on the plumbed sphere are `J_b` on the receiving pair
of pants up to the height `L - 2` of the end `q`, then a solution on the plumbed sphere of energy at
most `E` is, below this height, a solution on the receiving pair of pants, of energy at most
`E`. -/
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

/-- **The inserted piece.** If the structures on the plumbed sphere, read through the plumbing map,
are `J_a` on the inserted pair of pants up to the height `L - 2` of the end `∞`, then a solution on
the plumbed sphere of energy at most `E`, read through the plumbing map, is below this height a
solution on the inserted pair of pants, of energy at most `E`. -/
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

omit [FiniteDimensional ℝ V] in
/-- **Structures glued from tame ones are tame.** If the structures on the plumbed sphere are `J_b`
on the receiving pair of pants up to the height `L - 2` of the end `q`, and `J_a`, read through the
plumbing map, on the inserted one up to the height `L - 2` of the end `∞`, for `J_a` and `J_b` tamed
by `ω` on `B`, then they are tamed by `ω` on `B`. -/
theorem tames_of_plumbed (hq : q ≠ inf) (hL : 4 < L)
    (hJat : ∀ z ∈ thricePuncturedSphereReal, ∀ y ∈ B, ω.Tames (Ja z y))
    (hJbt : ∀ z ∈ thricePuncturedSphereReal, ∀ y ∈ B, ω.Tames (Jb z y))
    (hJa : ∀ w ∈ thricePuncturedSphereReal,
      2 - L ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J (realChart (q.plumbingMap L) w) = Ja w)
    (hJb : ∀ z ∈ thricePuncturedSphereReal,
      (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L - 2 → J z = Jb z) (z : ℝ × ℝ)
    (hz : (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1) (y : V) (hy : y ∈ B) :
    ω.Tames (J z y) := by
  have hz' : z ∈ {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} := hz
  rw [plumbedSphere_eq_union hq (by linarith)] at hz'
  obtain ⟨hzS, h⟩ | ⟨w, ⟨hwS, h⟩, rfl⟩ := hz'
  · rw [mem_ofPred_eq, endSign_eq_one hq, one_mul] at h
    rw [hJb z hzS (by linarith)]
    exact hJbt z hzS y hy
  · rw [mem_ofPred_eq, endSign_inf, neg_one_mul] at h
    rw [hJa w hwS (by linarith)]
    exact hJat w hwS y hy

/-- **Structures glued from smooth ones are smooth.** If the structures on the plumbed sphere are
`J_b` on the receiving pair of pants up to the height `L - 2` of the end `q`, and `J_a`, read
through the plumbing map, on the inserted one up to the height `L - 2` of the end `∞`, for smooth
`J_a` and `J_b`, then they are smooth. -/
theorem _root_.TauCeti.Floer.contDiffOn_toContinuousLinearMap_of_plumbed (hq : q ≠ inf) (hL : 4 < L)
    (hJas : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (Ja p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJbs : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (Jb p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJa : ∀ w ∈ thricePuncturedSphereReal,
      2 - L ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J (realChart (q.plumbingMap L) w) = Ja w)
    (hJb : ∀ z ∈ thricePuncturedSphereReal,
      (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L - 2 → J z = Jb z) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      ({z | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} ×ˢ univ) := by
  have hS := isOpen_thricePuncturedSphereReal.prod (isOpen_univ (X := V))
  rintro ⟨z, y⟩ ⟨hz, -⟩
  have hzS : z ∈ thricePuncturedSphereReal := mem_thricePuncturedSphereReal_iff.2 hz.1
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_ge (positiveEndCoord q z).1 (L - 2) with h | h
  · refine (hJbs.contDiffAt (hS.mem_nhds ⟨hzS, mem_univ y⟩)).congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_fst_positiveEndCoord_lt q (L - 2)).preimage
      continuous_fst).mem_nhds ⟨hzS, h⟩] with p hp
    rw [hJb p.1 hp.1 (mem_plumbedSphere_of_fst_positiveEndCoord_lt hq hp).2.le]
  · -- Beyond the height `L - 2`, read the structures through the inverse of the plumbing map.
    set g : ℝ × ℝ → ℝ × ℝ := realChart fun w ↦ (w - q.endCenter) / q.plumbingFactor L
    have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
      rw [show g = _ from (funext fun z ↦ (q.inv_re_plumbingFactor_smul_add L z).symm)]
      exact (contDiff_const_smul _).add contDiff_const
    have hgz : g z ∈
        thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord inf z).1) ⁻¹' Iio (L - 2) := by
      refine ⟨(realChart_sub_endCenter_div_mem_thricePuncturedSphereReal_iff q L z).2
        ⟨ne_endCenter hz.1 q, hz.2⟩, ?_⟩
      rw [mem_preimage, mem_Iio, fst_positiveEndCoord_inf_realChart_sub_endCenter_div_plumbingFactor
        hq (ne_endCenter hz.1 q)]
      linarith
    refine ((hJas.contDiffAt (hS.mem_nhds ⟨hgz.1, mem_univ y⟩)).comp (z, y)
      ((hg.comp contDiff_fst).prodMk contDiff_snd).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_fst_positiveEndCoord_lt inf (L - 2)).preimage
      (hg.continuous.comp continuous_fst)).mem_nhds hgz] with p hp
    have h := hJa _ hp.1 (realChart_plumbingMap_mem_plumbedSphere_of_lt hq hp).2.le
    rw [comp_apply, rightInverse_realChart_plumbingMap] at h
    rw [h]
    rfl

/-- **Elliptic regularity on the plumbed sphere.** For smooth Hamiltonians and almost complex
structures, the Floer solutions on the plumbed sphere are smooth. -/
theorem contDiffOn_of_mem_floerPlumbedSpheresWithEnds (hq : q ≠ inf)
    (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Ha r)))
    (hHbs : ∀ r, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Hb r))) (hab : Hb q = Ha inf) (hL : 4 < L)
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      ({z | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} ×ˢ univ))
    (hu : u ∈ ω.floerPlumbedSpheresWithEnds q L J x x') :
    ContDiffOn ℝ (⊤ : ℕ∞) u {z | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} := by
  obtain ⟨hu₁, hu₂, -⟩ := mem_floerPlumbedSpheresWithEnds.1 hu
  have hO := isOpen_plumbedSphere q L
  exact ω.contDiffOn_of_isComplexLinearMap_perturbedFDeriv hO (hO.prod isOpen_univ) hJ
    (contDiffOn_uncurry_plumbedPerturbation hq hHa hHb hHas hHbs hab hL 1)
    (contDiffOn_uncurry_plumbedPerturbation hq hHa hHb hHas hHbs hab hL Complex.I)
    (fun _ hz ↦ ⟨hz, mem_univ _⟩) hu₁ fun z hz ↦ (hu₂ z hz).2

end Pieces

/-! ### The energy bound -/

section Energy

/-- **Cutting off Hamiltonians.** For a compact set `B` there is a `C¹` function `σ` on `V`, equal
to one near `B`, such that `σ H_r` is bounded for all `C¹` one-periodic Hamiltonians `H_r`. -/
private theorem exists_contDiff_eventually_eq_one_and_forall_abs_mul_le (hB : IsCompact B) :
    ∃ σ : V → ℝ, ContDiff ℝ 1 σ ∧ (∀ᶠ y in 𝓝ˢ B, σ y = 1) ∧
      ∀ H : Puncture → ℝ → V → ℝ, (∀ r, Periodic (H r) 1) → (∀ r, ContDiff ℝ 1 (uncurry (H r))) →
        ∃ C : Puncture → ℝ, ∀ r t y, |σ y * H r t y| ≤ C r := by
  obtain ⟨σ, hσ, hσ₁, hσc, -, hσI⟩ :=
    hB.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, V) isOpen_univ (subset_univ B)
  refine ⟨σ, hσ.contDiff.of_le (by simp), hσ₁, fun H hH hHs ↦ ?_⟩
  have h (r : Puncture) : ∃ C, ∀ t y, |σ y * H r t y| ≤ C := by
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      hσc.isCompact).exists_bound_of_continuousOn (hHs r).continuous.continuousOn
    refine ⟨max C 0, fun t y ↦ ?_⟩
    by_cases hy : y ∈ tsupport σ
    · obtain ⟨t', ht', htt'⟩ := (hH r).exists_mem_Ico₀ one_pos t
      rw [htt', abs_mul, abs_of_nonneg (hσI y).1]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hσI y).2).trans (le_max_of_le_left ?_)
      exact hC (t', y) ⟨Ico_subset_Icc_self ht', hy⟩
    · simp [image_eq_zero_of_notMem_tsupport hy]
  exact ⟨fun r ↦ (h r).choose, fun r ↦ (h r).choose_spec⟩

/-- **The integrated curvature of the plumbed perturbations is bounded over a compact set**,
uniformly in the neck length `L`, in the region of integration, and in the map with values in the
compact set `B`. Unlike in
`TauCeti.SymplecticForm.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le`, the
Hamiltonians need not be bounded. -/
theorem exists_forall_abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le
    (ω : SymplecticForm V) (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1)
    (hHb : ∀ r, Periodic (Hb r) 1) (hHas : ∀ r, ContDiff ℝ 1 (uncurry (Ha r)))
    (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r))) (hab : Hb q = Ha inf) (hB : IsCompact B) :
    ∃ C, ∀ L, 4 < L → ∀ (s : Set (ℝ × ℝ)) (u : ℝ × ℝ → V), MeasurableSet s → MapsTo u s B →
      |∫ z in s, ω.hamiltonianCurvature
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        z (u z)| ≤ C := by
  obtain ⟨σ, hσ, hσ₁, hσH⟩ := exists_contDiff_eventually_eq_one_and_forall_abs_mul_le hB
  obtain ⟨Ca, hCa⟩ := hσH Ha hHa hHas
  obtain ⟨Cb, hCb⟩ := hσH Hb hHb hHbs
  refine ⟨∑ r, Ca r + ∑ r, Cb r, fun L hL s u hs hu ↦ ?_⟩
  -- Near `B` the cut-off Hamiltonians are the original ones, so the curvatures agree there.
  have hσK (w : ℂ) (y : V) (v : ℂ) : plumbedPerturbation (fun r t y ↦ σ y * Ha r t y)
      (fun r t y ↦ σ y * Hb r t y) q L w y v = σ y * plumbedPerturbation Ha Hb q L w y v := by
    simp only [plumbedPerturbation_def, pairOfPantsPerturbation_def]
    split_ifs <;> simp [Finset.mul_sum, mul_assoc, mul_left_comm (σ y)]
  have hKσ {y : V} (hy : y ∈ B) (w v : ℂ) :
      (fun y ↦ plumbedPerturbation (fun r t y ↦ σ y * Ha r t y) (fun r t y ↦ σ y * Hb r t y) q L w y
        v) =ᶠ[𝓝 y] fun y ↦ plumbedPerturbation Ha Hb q L w y v :=
    (hσ₁.filter_mono (nhds_le_nhdsSet hy)).mono fun y' hy' ↦ by simp only [hσK, hy', one_mul]
  have h := ω.abs_setIntegral_hamiltonianCurvature_plumbedPerturbation_le (L := L) hq
    (Ha := fun r t y ↦ σ y * Ha r t y) (Hb := fun r t y ↦ σ y * Hb r t y)
    (fun r t ↦ funext fun y ↦ by simp only [hHa r t])
    (fun r t ↦ funext fun y ↦ by simp only [hHb r t])
    (fun r ↦ (hσ.comp contDiff_snd).mul (hHas r)) (fun r ↦ (hσ.comp contDiff_snd).mul (hHbs r))
    (by simp only [hab]) hL hCa hCb u s
  rwa [setIntegral_congr_fun hs fun z hz ↦ ?_] at h
  have hz := hu hz
  have hσz : σ (u z) = 1 := hσ₁.self_of_nhdsSet _ hz
  rw [hamiltonianCurvature_def, hamiltonianCurvature_def, poissonBracket_def, poissonBracket_def,
    ω.hamiltonianVectorField_congr_of_eventuallyEq (hKσ hz _ 1),
    ω.hamiltonianVectorField_congr_of_eventuallyEq (hKσ hz _ Complex.I)]
  simp only [hσK, hσz, one_mul]

/-- The energy of a solution on the truncation at height `R` of the plumbed sphere is at most the
sum of the actions at the boundary plus a bound `C` on the integrated curvature. -/
private theorem setLIntegral_floerEnergyDensity_plumbedTruncation_le (hq : q ≠ inf)
    (hHa : ∀ r, Periodic (Ha r) 1) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContDiff ℝ 1 (uncurry (Ha r))) (hHbs : ∀ r, ContDiff ℝ 1 (uncurry (Hb r)))
    (hab : Hb q = Ha inf) (hL : 4 < L) {C R : ℝ} (hR : L / 2 ≤ R)
    (hJt : ∀ z, ((Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1) → ∀ y ∈ B, ω.Tames (J z y))
    (hu : u ∈ ω.floerPlumbedSpheresWithEnds q L J x x')
    (hu₂ : ContDiffOn ℝ 2 u {z | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hC : |∫ z in Complex.equivRealProdCLM.symm ⁻¹' q.plumbedTruncation L R, ω.hamiltonianCurvature
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
      z (u z)| ≤ C) :
    ∫⁻ z in Complex.equivRealProdCLM.symm ⁻¹' q.plumbedTruncation L R,
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z) ≤
      ENNReal.ofReal (∑ r ∈ Finset.univ.erase q, ω.hamiltonianAction (positiveEndHamiltonian Hb r)
        (fun t ↦ (u ∘ positiveEndChart r) (R, t)) +
        ∑ r ∈ Finset.univ.erase inf, ω.hamiltonianAction (positiveEndHamiltonian Ha r)
          (fun t ↦ ((u ∘ realChart (q.plumbingMap L)) ∘ positiveEndChart r) (R, t)) + C) := by
  obtain ⟨-, hufl, -⟩ := mem_floerPlumbedSpheresWithEnds.1 hu
  have hsub := preimage_mono (f := Complex.equivRealProdCLM.symm)
    (plumbedTruncation_subset hq (by linarith : 0 < L) R)
  have hKs := contDiffOn_uncurry_plumbedPerturbation (n := 1) hq hHa hHb hHas hHbs hab hL 1
  have hKt := contDiffOn_uncurry_plumbedPerturbation (n := 1) hq hHa hHb hHas hHbs hab hL Complex.I
  rw [← ofReal_integral_eq_lintegral_ofReal
    (((ω.continuousOn_floerEnergyDensity (isOpen_plumbedSphere q L) (hu₂.of_le one_le_two) hKs
      hKt).mono hsub).integrableOn_compact (q.isCompact_preimage_plumbedTruncation L R))
    ((ae_restrict_iff' (q.measurableSet_preimage_plumbedTruncation L R)).2
      (.of_forall fun z hz ↦ ω.floerEnergyDensity_nonneg (hJt z (hsub hz) _ (hufl z (hsub hz)).1)
        (hufl z (hsub hz)).2)),
    ω.integral_floerEnergyDensity_plumbedTruncation_eq_sum_hamiltonianAction hq hHa hHb hHas hHbs
      hab hL hR hu₂]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (sub_le_sub_left (neg_le_of_abs_le hC) _).trans_eq ?_
  rw [sub_neg_eq_add]
  -- Read the loops in the positive end charts.
  congr 2
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [← endChart_mk, hamiltonianAction_comp_endChart (hHb r), endSign_mul_endSign_mul]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    have h := hamiltonianAction_comp_endChart (ω := ω) (hHa r) (u ∘ realChart (q.plumbingMap L)) R
    simpa only [endSign_eq_one (Finset.ne_of_mem_erase hr), one_mul, comp_apply, endChart_mk,
      realChart_equivRealProdCLM] using h

/-- **The ends bound the energy of a solution on a plumbed sphere, uniformly in the neck length.**
Let the Hamiltonians `Ha` and `Hb` be `C¹` and one-periodic, and let `B` be compact. For given
orbits `x_r` and `x'_r` there is a constant `E` such that, for every neck length `L > 4` and all
almost complex structures tamed by `ω` on `B`, every `C²` solution with values in `B` and these
ends has energy at most `E`. -/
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
  have hL₀ : 0 < L := by linarith
  have hsub (R : ℝ) := preimage_mono (f := Complex.equivRealProdCLM.symm)
    (plumbedTruncation_subset hq hL₀ R)
  have hlim := (((tendsto_finsetSum (Finset.univ.erase q) fun r hr ↦
      (show Tendsto _ atTop (𝓝 (a r)) by
        simpa only [a, dite_eq_right (Finset.ne_of_mem_erase hr)] using
          (hux r (Finset.ne_of_mem_erase hr)).1)).add
    (tendsto_finsetSum (Finset.univ.erase inf) fun r hr ↦
      (show Tendsto _ atTop (𝓝 (a' r)) by
        simpa only [a', dite_eq_right (Finset.ne_of_mem_erase hr)] using
          (hux' r (Finset.ne_of_mem_erase hr)).1))).add_const C).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  -- The energies of the truncations are bounded by the actions at their boundary circles.
  refine setLIntegral_le_of_forall_inter_le
    (V := fun n : ℕ ↦ Complex.equivRealProdCLM.symm ⁻¹' q.plumbedTruncation L n)
    (fun m n hmn ↦ preimage_mono (q.plumbedTruncation_mono L (mod_cast hmn))) (fun z hz ↦ ?_)
    ((ENNReal.continuous_ofReal.tendsto _).comp hlim)
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (L / 2)).mono fun n hn ↦ ?_)
  · rw [← iUnion_preimage_plumbedTruncation hq hL₀] at hz
    obtain ⟨R, hR⟩ := mem_iUnion.1 hz
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact mem_iUnion.2 ⟨n, q.plumbedTruncation_mono L hn hR⟩
  · exact (lintegral_mono_set inter_subset_right).trans
      (setLIntegral_floerEnergyDensity_plumbedTruncation_le hq hHa hHb hHas hHbs hab hL hn hJt hu
        hu₂ (hC L hL _ u (q.measurableSet_preimage_plumbedTruncation L n)
          fun z hz ↦ (hufl z (hsub n hz)).1))

end Energy

end TauCeti.SymplecticForm
