/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.PrescribedEnds
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Basic
import TauCeti.Geometry.Symplectic.Floer.Cylinder.Chain
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CutEnd
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Domain
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Breaking of plumbed pairs of pants with long necks in a symplectic vector space

Let the output end `∞` of a pair of pants with end Hamiltonians `H^a_r` be plumbed into the input
end `q` of a pair of pants with end Hamiltonians `H^b_r`, where `H^b_q = H^a_∞`, along necks of
lengths `L_n → ∞`, and let `u_n` be solutions of the Floer equation on the plumbed spheres, in a
symplectic vector space `(V, ω)`, with values in a compact set `B` and with the same four ends
(`TauCeti.SymplecticForm.floerPlumbedSpheresWithEnds`). This file proves that a subsequence breaks
into two Floer pairs of pants, `v` on the receiving and `v'` on the inserted pair of pants, and
finite chains of connecting trajectories: one at each of the four free ends, between the end of `v`
or `v'` and the prescribed orbit, and one in the neck, between the end `q` of `v` and the end `∞` of
`v'`. So the limits of the solutions on plumbed spheres, as the neck gets long, are pairs of pants
composed at the plumbed end, possibly with trajectories in between.

The energies of the `u_n` are bounded by their common ends, uniformly in the neck length, so the
compactness theorem for pairs of pants with one end cut at a height tending to infinity
(`TauCeti.SymplecticForm.IsFloerPairOfPantsBelow.exists_subseq_tendstoLocallyUniformlyOn_fderiv`)
applies to the two restrictions of the `u_n`, and its counterpart for the chains at the uncut ends
to the four free ends. The neck is, in the positive end chart of `q` translated to its middle, a
Floer neck over an interval of length `L_n - 2 max(T₀, 2)`, whose loops converge near one end to
those of `v` and near the other to those of `v'`; the chain is the one between the limits at the two
ends of long necks (`TauCeti.SymplecticForm.IsFloerNeck`).

The target is not compact, so the solutions are asked to take values in a compact set. In a closed
manifold, where spheres may bubble off, the corresponding broken limit is taken off finite sets of
bubbling points, for solutions of bounded energy, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.BrokenLimit`. Here `ω` is exact,
so nothing bubbles off: the convergence holds on all of both pieces, and the energy bound is not a
hypothesis.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_subseq_tendstoLocallyUniformlyOn_of_mem_floerPlumbedSpheresWithEnds`: breaking of
  solutions on plumbed spheres with long necks.
* `reflTransGen_isActionIncreasingConnection_of_tendsto_comp_plumbingMap`: the chain of trajectories
  in the neck.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of solutions on surfaces with long necks and the
  composition of the operations.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere TauCeti.Floer
open TauCeti.Complex TauCeti.ThricePuncturedSphere.Puncture
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {Ha Hb : Puncture → ℝ → V → ℝ} {q : Puncture} {T₀ : ℝ}
  {Ja Jb : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V}
  {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → V} {v v' : ℝ × ℝ → V}
  {y : ∀ r, ω.periodicOrbitsIn (Hb r) B} {y' : ∀ r, ω.periodicOrbitsIn (Ha r) B}

/-- The restriction to the receiving pair of pants of a solution on a plumbed sphere is, in the
positive end chart of the plumbed end `q` translated to the middle of the neck, a Floer neck. -/
private theorem isFloerNeck_comp_positiveEndChart_add_of_plumbed
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Hb r)))
    (hJbs : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (Jb p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ)) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2) {L E : ℝ} (hL : 4 < L)
    {u : ℝ × ℝ → V}
    (hu : ω.IsFloerPairOfPantsBelow (pairOfPantsPerturbation Hb) Jb B E q (L - 2) u) :
    ω.IsFloerNeck (positiveEndHamiltonian Hb q) Je B E (Ioo (max T₀ 2 - L / 2) (L / 2 - max T₀ 2))
      (fun ζ ↦ (u ∘ positiveEndChart q) (ζ + (L / 2, 0))) := by
  have hS : 2 ≤ max T₀ 2 := le_max_right _ _
  refine ((hu.isFloerNeck_comp_positiveEndChart (T₀ := max T₀ 2)
    (I := Ioo (max (max T₀ 2) 0) (L - 2)) (contDiffOn_uncurry_pairOfPantsPerturbation hHb hHbs 1)
    (contDiffOn_uncurry_pairOfPantsPerturbation hHb hHbs Complex.I) hJbs
    (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm (hS.trans hw) x) (hHb q)
    (fun ζ hζ ↦ hJe ζ ((le_max_left _ _).trans hζ)) (by linarith) isOpen_Ioo Ioo_subset_Ioi_self
    fun _ ↦ Ioo_subset_Iio_self).comp_add_right (L / 2)).mono subset_rfl le_rfl fun s hs ↦ ?_
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ max T₀ 2)]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- At the far end of the neck, the loops of a map on the plumbed sphere are those of its reading on
the inserted pair of pants along the end `∞`. -/
private theorem comp_positiveEndChart_add_eq_comp_plumbingMap {X : Type*} (hq : q ≠ inf)
    (u : ℝ × ℝ → X) (L s t : ℝ) :
    (u ∘ positiveEndChart q) ((s + L / 2, t) + (L / 2, 0)) =
      (u ∘ realChart (q.plumbingMap L)) (endChart inf (s, t)) := by
  rw [comp_apply, comp_apply, ← endChart_add_eq_realChart_plumbingMap,
    positiveEndChart_of_endSign_eq_one (endSign_eq_one hq)]
  congr 2
  simp [add_assoc]

omit [FiniteDimensional ℝ V] in
/-- The action of the loops of a map along the end `∞` of the inserted pair of pants, read in the
chart of that end, for the Hamiltonian of the plumbed end `q`. -/
private theorem hamiltonianAction_comp_endChart_inf_of_plumbed (hq : q ≠ inf)
    (hHa : Periodic (Ha inf) 1) (hab : Hb q = Ha inf) (f : ℝ × ℝ → V) (s : ℝ) :
    ω.hamiltonianAction (positiveEndHamiltonian Hb q) (fun t ↦ f (endChart inf (s, t))) =
      -ω.hamiltonianAction (positiveEndHamiltonian Ha inf)
        (fun t ↦ (f ∘ positiveEndChart inf) (-s, t)) := by
  simpa [positiveEndHamiltonian_of_endSign_eq_one Hb (endSign_eq_one hq), hab] using
    hamiltonianAction_comp_endChart (ω := ω) hHa f (-s)

variable (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
  (hHbs : ∀ r, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Hb r))) (hab : Hb q = Ha inf)
  (hJbs : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : (ℝ × ℝ) × V ↦ (Jb p.1 p.2).toLinearMap.toContinuousLinearMap)
    (thricePuncturedSphereReal ×ˢ univ))
  (hB : IsCompact B) (hJbt : ∀ z ∈ thricePuncturedSphereReal, ∀ y ∈ B, ω.Tames (Jb z y))
include hq hHb hHbs hab hJbs hB hJbt

/-- **The chain of trajectories in the neck.** Let `Hb` be smooth one-periodic Hamiltonians on the
receiving pair of pants, and let `Ha` be Hamiltonians on the inserted one with
`H_q := Hb q = Ha ∞`, where `q ≠ ∞`. Let `J_b` be smooth almost complex structures on the receiving
pair of pants, tamed by `ω` on the compact set `B`, which are `J_e(t, x)` beyond the height `T₀` of
the end `q`, in the positive end chart. Let the suspended Hamiltonian vector field of `H_q` be
globally Lipschitz and its one-periodic orbits in `B` nondegenerate.

Let `u_n` be maps on the plumbed spheres of neck lengths `L_n > 4` tending to infinity, which
restrict to Floer solutions with values in `B` and energy at most `E` on the receiving and on the
inserted pair of pants, below the height `L_n - 2` of the plumbed ends. Suppose that the
restrictions converge in `C¹`, locally uniformly on `S = ℂ ∖ {0, 1}`, to Floer pairs of pants `v`,
with the ends `y`, and `v'`, with the ends `y'`. Then the orbits `y_q` and `y'_∞` of `H_q`, at the
two ends of the neck, are joined by a finite, possibly empty, chain of connecting trajectories in
`B` for `(H_q, J_e)`, along each of which the action increases strictly. -/
theorem reflTransGen_isActionIncreasingConnection_of_tendsto_comp_plumbingMap
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → Jb (positiveEndChart q ζ) = Je ζ.2) {Λ : ℝ≥0}
    (hΛ : LipschitzWith Λ (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian Hb q)))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian Hb q) hΛ 0 1) (y 0))
    (hL₄ : ∀ n, 4 < L n) (hL : Tendsto L atTop atTop) {E : ℝ}
    (hu : ∀ n, ω.IsFloerPairOfPantsBelow (pairOfPantsPerturbation Hb) Jb B E q (L n - 2) (u n))
    (hu' : ∀ n, ω.IsFloerPairOfPantsBelow (pairOfPantsPerturbation Ha) Ja B E inf (L n - 2)
      (u n ∘ realChart (q.plumbingMap (L n))))
    (hv : v ∈ ω.floerPairsOfPantsWithEnds (pairOfPantsPerturbation Hb) Jb positiveEndChart y)
    (hv' : v' ∈ ω.floerPairsOfPantsWithEnds (pairOfPantsPerturbation Ha) Ja positiveEndChart y')
    (huv : TendstoLocallyUniformlyOn u v atTop thricePuncturedSphereReal)
    (hduv : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop
      thricePuncturedSphereReal)
    (huv' : TendstoLocallyUniformlyOn (fun n ↦ u n ∘ realChart (q.plumbingMap (L n))) v' atTop
      thricePuncturedSphereReal)
    (hduv' : TendstoLocallyUniformlyOn
      (fun n ↦ fderiv ℝ (u n ∘ realChart (q.plumbingMap (L n)))) (fderiv ℝ v') atTop
      thricePuncturedSphereReal) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection (Hb q) Je B) (y q).val (y' inf).val := by
  -- At the plumbed end the Hamiltonian of the inserted pair of pants is `Hb q`.
  have hHa : Periodic (Ha inf) 1 := hab ▸ hHb q
  have hHas : ContDiff ℝ (⊤ : ℕ∞) (uncurry (Ha inf)) := hab ▸ hHbs q
  have hq₁ := endSign_eq_one hq
  have hHq : positiveEndHamiltonian Hb q = Hb q := positiveEndHamiltonian_of_endSign_eq_one Hb hq₁
  obtain ⟨hv₁, -, -, -, hvy⟩ := mem_floerPairsOfPantsWithEnds.1 hv
  obtain ⟨hv'₁, -, -, -, hvy'⟩ := mem_floerPairsOfPantsWithEnds.1 hv'
  have ha : Tendsto (fun n ↦ L n - 2) atTop atTop := tendsto_atTop_add_const_right _ (-2) hL
  have hHe := contDiff_uncurry_positiveEndHamiltonian (hHbs q)
  have hS : 2 ≤ max T₀ 2 := le_max_right _ _
  have hloop (n : ℕ) := comp_positiveEndChart_add_eq_comp_plumbingMap hq (u n) (L n)
  have hact := hamiltonianAction_comp_endChart_inf_of_plumbed (ω := ω) (Hb := Hb) hq hHa hab
  have hpt (f : ℝ × ℝ → V) (s : ℝ) :
      f (endChart inf (s, 0)) = (f ∘ positiveEndChart inf) (-s, 0) := by
    simp [positiveEndChart_inf]
  have hlim {s : ℝ} (hs : max T₀ 2 < s) :=
    IsFloerPairOfPantsBelow.tendsto_comp_positiveEndChart_and_tendsto_hamiltonianAction hu ha hv₁
      huv hduv hHe.continuous q (by linarith : 0 < s)
  have hlim' {s : ℝ} (hs : s < -max T₀ 2) :=
    IsFloerPairOfPantsBelow.tendsto_comp_positiveEndChart_and_tendsto_hamiltonianAction hu' ha hv'₁
      huv' hduv' (contDiff_uncurry_positiveEndHamiltonian hHas).continuous inf
      (by linarith : 0 < -s)
  have hyi : (y' inf).val ∈ ω.periodicOrbitsIn (positiveEndHamiltonian Hb q) B := by
    rw [hHq, hab]
    exact (y' inf).property
  suffices h : Relation.ReflTransGen (ω.IsActionIncreasingConnection (positiveEndHamiltonian Hb q)
      Je B) (y q).val (y' inf).val by rwa [hHq] at h
  refine IsFloerNeck.reflTransGen_isActionIncreasingConnection_of_tendsto hHe
    (periodic_positiveEndHamiltonian (hHb q))
    (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq hJbs hJe)
    (periodic_of_forall_positiveEndChart_eq q hJe) hB
    (forall_apply_of_forall_positiveEndChart_eq ω.Tames hJbt hJe) hΛ hnd
    (fun n ↦ isFloerNeck_comp_positiveEndChart_add_of_plumbed hHb hHbs hJbs hJe (hL₄ n) (hu n))
    (hL.atTop_div_const two_pos) ⟨(y q).val, by rw [hHq]; exact (y q).property⟩
    ⟨(y' inf).val, hyi⟩ (u := v ∘ positiveEndChart q) (v := v' ∘ endChart inf)
    (fun s hs ↦ by simpa using (hlim hs).1) (fun s hs ↦ by simpa using (hlim hs).2)
    (fun s hs ↦ by simpa only [hloop, comp_apply (f := v'), hpt] using (hlim' hs).1)
    (fun s hs ↦ by simpa only [hloop, comp_apply (f := v'), hact] using (hlim' hs).2.neg)
    (by simpa using (hvy q).2.tendsto_at 0) (by simpa [hq₁] using (hvy q).1)
    (by simpa [comp_apply (f := v'), hpt, comp_def] using
      ((hvy' inf).2.tendsto_at 0).comp tendsto_neg_atBot_atTop) ?_
  have hA := ((hvy' inf).1.comp tendsto_neg_atBot_atTop).neg
  rw [hamiltonianAction_positiveEndHamiltonian hHa
    (periodic_comp_endSign_mul (periodicOrbitsIn.periodic (y' inf)))] at hA
  simp only [endSign_inf, neg_one_mul, neg_neg] at hA
  rw [show ω.hamiltonianAction (positiveEndHamiltonian Hb q) (y' inf).val =
    ω.hamiltonianAction (Ha inf) (y' inf).val by rw [hHq, hab]]
  exact hA.congr fun s ↦ (hact v' s).symm

/-- **Breaking of solutions on plumbed spheres with long necks.** Let the output end of a pair of
pants with smooth one-periodic Hamiltonians `Ha` be plumbed into the input end `q` of one with
Hamiltonians `Hb`, where `Hb q = Ha ∞`, along necks of lengths `L_n > 4` with `L_n → ∞`. Let `J_a`
and `J_b` be smooth almost complex structures on the two pairs of pants, tamed by `ω` on the compact
set `B`, which beyond the height `T₀` of every end, in the positive end charts, do not depend on the
height. Let the suspended vector fields of the end Hamiltonians be globally Lipschitz and their
one-periodic orbits in `B` nondegenerate. Let `J_n` be structures on the plumbed spheres which are
`J_b` and `J_a` up to the height `L_n - 2` of the plumbed ends, and let `u_n` be Floer solutions for
them with values in `B` and with the same four ends `x_r`, for `r ≠ q`, and `x'_r`, for `r ≠ ∞`.

Then there are a subsequence, a Floer pair of pants `v` for `(Hb, J_b)` with ends `y` and one `v'`
for `(Ha, J_a)` with ends `y'`, such that along the subsequence `u_n` converges to `v` and
`u_n ∘ ψ_{L_n}` to `v'`, for the plumbing maps `ψ_L`, in `C¹` and locally uniformly on
`ℂ ∖ {0, 1}`. Moreover, at each free end `r ≠ q`, the ends read in the positive end chart,
`t ↦ y_r(±t)` and `t ↦ x_r(±t)`, are joined by a finite, possibly empty, chain of connecting
trajectories in `B` for the end Hamiltonian `H'_r` of `Hb` read in that chart and the structures
`J_r` of `J_b` there, along each of which the action for `H'_r` increases strictly; so are the ends
of `y'` and `x'` at each free end `r ≠ ∞`, for the data of `Ha` and `J_a`. In the neck, `y_q` and
`y'_∞` are joined by such a chain for `(Hb q, J_q)`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_of_mem_floerPlumbedSpheresWithEnds
    (hHa : ∀ r, Periodic (Ha r) 1) (hHas : ∀ r, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Ha r)))
    (hJas : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (Ja p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJat : ∀ z ∈ thricePuncturedSphereReal, ∀ y ∈ B, ω.Tames (Ja z y))
    {Jae Jbe : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJae : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → Ja (positiveEndChart r ζ) = Jae r ζ.2)
    (hJbe : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → Jb (positiveEndChart r ζ) = Jbe r ζ.2)
    {Λa Λb : Puncture → ℝ≥0} (hΛa : ∀ r, LipschitzWith (Λa r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian Ha r)))
    (hΛb : ∀ r, LipschitzWith (Λb r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian Hb r)))
    (hnda : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian Ha r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian Ha r) (hΛa r) 0 1) (y 0))
    (hndb : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian Hb r) (hΛb r) 0 1) (y 0))
    (hL₄ : ∀ n, 4 < L n) (hL : Tendsto L atTop atTop)
    {J : ℕ → ℝ × ℝ → V → AlmostComplexStructure V}
    (hJa : ∀ n, ∀ w ∈ thricePuncturedSphereReal,
      2 - L n ≤ (inf.endCoord (Complex.equivRealProdCLM.symm w)).re →
        J n (realChart (q.plumbingMap (L n)) w) = Ja w)
    (hJb : ∀ n, ∀ z ∈ thricePuncturedSphereReal,
      (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L n - 2 → J n z = Jb z)
    {x : ∀ r, r ≠ q → ω.periodicOrbitsIn (Hb r) B}
    {x' : ∀ r, r ≠ inf → ω.periodicOrbitsIn (Ha r) B}
    (hu : ∀ n, u n ∈ ω.floerPlumbedSpheresWithEnds q (L n) (J n) x x') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (y : ∀ r, ω.periodicOrbitsIn (Hb r) B) (y' : ∀ r, ω.periodicOrbitsIn (Ha r) B),
      ∃ v ∈ ω.floerPairsOfPantsWithEnds (pairOfPantsPerturbation Hb) Jb positiveEndChart y,
      ∃ v' ∈ ω.floerPairsOfPantsWithEnds (pairOfPantsPerturbation Ha) Ja positiveEndChart y',
        (TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop thricePuncturedSphereReal ∧
          TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop
            thricePuncturedSphereReal ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) v' atTop
            thricePuncturedSphereReal ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ fderiv ℝ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))) (fderiv ℝ v') atTop
            thricePuncturedSphereReal) ∧
        (∀ r hr, Relation.ReflTransGen
          (ω.IsActionIncreasingConnection (positiveEndHamiltonian Hb r) (Jbe r) B)
          (fun t ↦ (y r).val (r.endSign * t)) fun t ↦ (x r hr).val (r.endSign * t)) ∧
        (∀ r hr, Relation.ReflTransGen
          (ω.IsActionIncreasingConnection (positiveEndHamiltonian Ha r) (Jae r) B)
          (fun t ↦ (y' r).val (r.endSign * t)) fun t ↦ (x' r hr).val (r.endSign * t)) ∧
        Relation.ReflTransGen (ω.IsActionIncreasingConnection (Hb q) (Jbe q) B)
          (y q).val (y' inf).val := by
  have hHas₁ (r : Puncture) : ContDiff ℝ 1 (uncurry (Ha r)) := (hHas r).of_le (by simp)
  have hHbs₁ (r : Puncture) : ContDiff ℝ 1 (uncurry (Hb r)) := (hHbs r).of_le (by simp)
  -- The ends bound the energies of the two restrictions.
  obtain ⟨E, hE⟩ :=
    exists_forall_setLIntegral_floerEnergyDensity_le_of_mem_floerPlumbedSpheresWithEnds hq hHa hHb
      hHas₁ hHbs₁ hab hB x x'
  have huE (n : ℕ) := hE (L n) (hL₄ n) (J n)
    (tames_of_plumbed hq (hL₄ n) hJat hJbt (hJa n) (hJb n)) (u n) (hu n)
    ((contDiffOn_of_mem_floerPlumbedSpheresWithEnds hq hHa hHb (fun r ↦ (hHas r).of_le (by simp))
      (fun r ↦ (hHbs r).of_le (by simp)) hab (hL₄ n)
      (contDiffOn_toContinuousLinearMap_of_plumbed hq (hL₄ n) hJas hJbs (hJa n) (hJb n))
      (hu n)).of_le (by simp))
  have hub (n : ℕ) := isFloerPairOfPantsBelow_of_mem_floerPlumbedSpheresWithEnds hq hab (hJb n)
    (hu n) (huE n)
  have hua (n : ℕ) := isFloerPairOfPantsBelow_comp_of_mem_floerPlumbedSpheresWithEnds hq hHa hHb
    hHas₁ hHbs₁ hab (hL₄ n) (hJa n) (hu n) (huE n)
  have ha : Tendsto (fun n ↦ L n - 2) atTop atTop := tendsto_atTop_add_const_right _ (-2) hL
  have hKa (r : Puncture) (w : ℂ) (x : V) (hw : max T₀ 2 ≤ r.endSign * (r.endCoord w).re) :=
    pairOfPantsPerturbation_eq_smul_endAngularForm (H := Ha) ((le_max_right T₀ 2).trans hw) x
  have hKb (r : Puncture) (w : ℂ) (x : V) (hw : max T₀ 2 ≤ r.endSign * (r.endCoord w).re) :=
    pairOfPantsPerturbation_eq_smul_endAngularForm (H := Hb) ((le_max_right T₀ 2).trans hw) x
  have hKas := contDiffOn_uncurry_pairOfPantsPerturbation hHa hHas
  have hKbs := contDiffOn_uncurry_pairOfPantsPerturbation hHb hHbs
  have hJae' (r : Puncture) (ζ : ℝ × ℝ) (hζ : max T₀ 2 ≤ ζ.1) :=
    hJae r ζ ((le_max_left _ _).trans hζ)
  have hJbe' (r : Puncture) (ζ : ℝ × ℝ) (hζ : max T₀ 2 ≤ ζ.1) :=
    hJbe r ζ ((le_max_left _ _).trans hζ)
  obtain ⟨φ, y, v, hφ, hv, -, -, huv, hduv⟩ :=
    IsFloerPairOfPantsBelow.exists_subseq_tendstoLocallyUniformlyOn_fderiv (hKbs 1) (hKbs Complex.I)
      hJbs hB hKb hHb hJbt hJbe' hΛb hndb hub ha
  obtain ⟨ψ, y', v', hψ, hv', -, -, huv', hduv'⟩ :=
    IsFloerPairOfPantsBelow.exists_subseq_tendstoLocallyUniformlyOn_fderiv (hKas 1) (hKas Complex.I)
      hJas hB hKa hHa hJat hJae' hΛa hnda (fun n ↦ hua (φ n)) (ha.comp hφ.tendsto_atTop)
  replace huv := huv.comp_tendsto hψ.tendsto_atTop
  replace hduv := hduv.comp_tendsto hψ.tendsto_atTop
  have hφψ := (hφ.comp hψ).tendsto_atTop
  refine ⟨φ ∘ ψ, hφ.comp hψ, y, y', v, hv, v', hv', ⟨huv, hduv, huv', hduv'⟩, fun r hr ↦ ?_,
    fun r hr ↦ ?_, ?_⟩
  · exact IsFloerPairOfPantsBelow.reflTransGen_isActionIncreasingConnection (hKbs 1)
      (hKbs Complex.I) hJbs hB (hKb r) (hHb r) hJbt (hJbe' r) (hΛb r) (hndb r)
      (fun n ↦ hub (φ (ψ n))) (ha.comp hφψ) hr hv huv hduv
      fun n ↦ ((mem_floerPlumbedSpheresWithEnds.1 (hu (φ (ψ n)))).2.2.1 r hr).2
  · exact IsFloerPairOfPantsBelow.reflTransGen_isActionIncreasingConnection (hKas 1)
      (hKas Complex.I) hJas hB (hKa r) (hHa r) hJat (hJae' r) (hΛa r) (hnda r)
      (fun n ↦ hua (φ (ψ n))) (ha.comp hφψ) hr hv' huv' hduv'
      fun n ↦ ((mem_floerPlumbedSpheresWithEnds.1 (hu (φ (ψ n)))).2.2.2 r hr).2
  · exact reflTransGen_isActionIncreasingConnection_of_tendsto_comp_plumbingMap hq hHb hHbs hab
      hJbs hB hJbt (hJbe q) (hΛb q) (hndb q) (fun n ↦ hL₄ _) (hL.comp hφψ)
      (fun n ↦ hub (φ (ψ n))) (fun n ↦ hua (φ (ψ n))) hv hv' huv hduv huv' hduv'

end TauCeti.SymplecticForm
