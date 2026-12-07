/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Neck
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Matching the levels along the necks of the comparison family with the pieces at its ends

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes, giving a sphere with
three poles `0`, `1` and `∞`, with the Floer data `K_R = TauCeti.Floer.cappedComparisonPerturbation
H R` and `J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`. For
`R ≥ 2`, read in the positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`) of an end `q`,
the band `2 ≤ s ≤ R + 1` is a neck on which these data are the cylindrical data `H'_q(t) dt` and
`J_q(±t)` of the end Hamiltonian `H'_q = TauCeti.Floer.positiveEndHamiltonian H q`. As `R → ∞`
solutions `uₖ` of the family break into a limit `v` on the pair of pants
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.LimitOrbit`), a limit `w` on
the PSS plane piece of the end `q`, the limit of `uₖ(φ'_q(z + (Rₖ + 3, 0)))`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Plane`), and Floer cylinders
of `H'_q(t) dt` between them, the limits of the readings `uₖ(φ'_q(s + ρₖ, t))` of the neck at
heights `ρₖ` (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Neck`). For the
limit configuration to be a broken solution, consecutive levels must meet at orbits. This file
proves these matching conditions, in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
assuming that every one-periodic orbit of `H'_q` is nondegenerate.

* **Consecutive neck levels meet.** Take two levels `g` and `g'` of the neck, read at heights
  `aₖ` and `bₖ` with `2 ≤ aₖ`, `bₖ ≤ Rₖ + 1` and `bₖ - aₖ → ∞`, with no energy lost between them.
  Then `g` ends at an orbit `x` as `s → ∞` exactly when `g'` starts at `x` as `s → -∞`
  (`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_neck`).
* **The first neck level starts at the end orbit of the pair-of-pants limit.** With no energy
  lost between the pair of pants and a level read at heights `bₖ → ∞`, the end loops
  `t ↦ v(φ'_q(s, t))` of the pair-of-pants limit converge to `x` as `s → ∞` exactly when the level
  starts at `x`
  (`tendstoUniformlyOn_positiveEndChart_iff_tendstoUniformlyOn_atBot_cappedComparison_neck`).
* **The last neck level ends at the end orbit of the plane limit.** With no energy lost between a
  level read at heights `aₖ` with `Rₖ - aₖ → ∞` and the PSS plane piece, the level ends at `x` as
  `s → ∞` exactly when the loops `t ↦ w(s, t)` of the plane limit converge to `x` as `s → -∞`
  (`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_plane`).
* **Without breaking along the neck the two pieces share their orbit.** With no energy lost along
  the whole neck, the end loops of the pair-of-pants limit converge to `x` exactly when those of
  the plane limit do
  (`tendstoUniformlyOn_positiveEndChart_iff_tendstoUniformlyOn_atBot_cappedComparison_plane`).

Convergence is uniform in `t ∈ [0, 1]` after applying an injective immersion `e : M → F` into a
finite-dimensional normed space, such as a Whitney embedding, and the convergence of the solutions
to the levels and to the limits on the pieces is only assumed pointwise at heights far enough out,
as for the limits of Gromov–Floer compactness off their finitely many bubbling points. These are
the matching conditions for Floer cylinders of
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`, applied to the readings
`uₖ ∘ φ'_q` on the necks. There they solve the Floer equation of the end data: in the coordinates
`(s - Rₖ - 3, t)` of the PSS plane piece the neck is the part `s ≤ -2` of its end, where the plane
data are cylindrical
(`TauCeti.SmoothTwoForm.Compatible.negativePlane_data_eq_cylindrical_of_le_neg_two`).

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 12.1
  (the PSS isomorphism).
-/

public section

open Bundle Complex Filter Function MeasureTheory Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {J₀ : SmoothAlmostComplexStructure I M} {J : Puncture → ℝ → SmoothAlmostComplexStructure I M}
  {e : M → F} {q : Puncture}

/-! ### The data and the solutions on the necks -/

omit [FiniteDimensional ℝ F] in
/-- The cylindrical data `H'_q(t) dt` and `J_q(±t)` of the neck of the end `q` satisfy the
hypotheses of the matching conditions for Floer cylinders: the end Hamiltonian is `C²` and of
period one, the data read on the cylinder are `C²` in the charts of `M`, the structures are
uniformly tame through `e`, and the one-periodic orbits of the end Hamiltonian are isolated. -/
private theorem neckData (hω : ω.IsNondegenerate) (hJ : ∀ t, ω.Tames (J q t))
    (hJp : Periodic (J q) 1)
    (hJs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry (positiveEndHamiltonian H q)) ∧
      Periodic (positiveEndHamiltonian H q) 1 ∧
      (∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α
          fun z : ℝ × ℝ ↦ (J q (q.endSign * z.2)).almostComplexStructureAt)
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ α, ContDiffOn ℝ 2
        (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ positiveEndHamiltonian H q z.2)
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∃ c > 0, ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
        hω.symplecticFormAt x v ((J q (q.endSign * t)).almostComplexStructureAt x v)) ∧
      ∀ x ∈ periodicSolutions
          (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
        ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions
          (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          x' 0 = y → x' = x := by
  have hH' := contMDiff_uncurry_positiveEndHamiltonian hHs
  -- The end structures `t ↦ J_q(±t)` are `C²` on `ℝ × M` and of period one.
  have hJqs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q (q.endSign * p.1)).toEndomorphism p.2)) :=
    hJs.comp (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hJqp := periodic_comp_endSign_mul (q := q) hJp
  have hcyl (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 2)
      hH' (fun α ↦ contDiffOn_almostComplexInChartAt_almostComplexStructureAt (U := univ)
        (J := fun t ↦ J q (q.endSign * t)) (fun _ _ _ ↦ hJqs.contMDiffAt) α) α
  -- The structures are uniformly tame, by periodicity in `t`.
  obtain ⟨c, hc, hJc⟩ :=
    hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt_of_periodic hJqs one_pos
      hJqp (fun _ ↦ hJ _) isCompact_univ he
  -- Nondegenerate orbits are isolated.
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  exact ⟨hH'.of_le (by norm_num), periodic_positiveEndHamiltonian hH, fun α ↦ (hcyl α).1,
    fun α ↦ (hcyl α).2, ⟨c, hc, fun t x v ↦ hJc t x (mem_univ x) v⟩, fun x hx ↦
      hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq (hH'.of_le (by norm_num))
        hx (hnd x hx)⟩

omit [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ F] in
/-- **The necks of a solution of the comparison family are Floer bands.** For `R ≥ 2`, let `u` be
`C³` on the plane chart of the three-pole sphere and solve the Floer equation of the comparison
family. On a band `a < s < b` inside the neck `2 ≤ s ≤ R + 1` of the end `q`, the reading
`u ∘ φ'_q` is `C³`, of period one in `t`, and solves the Floer equation of the cylindrical data
`H'_q(t) dt` and `J_q(±t)`. -/
private theorem neckBand (h₀ : ω.Compatible J₀) {hJ : ∀ q t, ω.Tames (J q t)}
    (hJp : Periodic (J q) 1) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) {R : ℝ} (hR : 2 ≤ R)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    {a b : ℝ} (ha : 2 ≤ a) (hb : b ≤ R + 1) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u ∘ positiveEndChart q) (Ioo a b ×ˢ univ) ∧
      (∀ s ∈ Ioo a b, Periodic (fun t ↦ (u ∘ positiveEndChart q) (s, t)) 1) ∧
      ∀ z ∈ Ioo a b ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((J q (q.endSign * z.2)).almostComplexStructureAt ((u ∘ positiveEndChart q) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (u ∘ positiveEndChart q) z).toLinearMap := by
  refine ⟨(hu.comp (contDiff_positiveEndChart q 3).contMDiff).contMDiffOn,
    fun s _ t ↦ by simp only [comp_apply, positiveEndChart_add_one], fun z hz ↦ ?_⟩
  -- The point `z` is the translate by `c = (R + 3, 0)` of the point `y = z - c` of the PSS plane
  -- piece of the end `q`, which lies on the part `s ≤ -2` of its end.
  set c : ℝ × ℝ := (R + 3, 0)
  have hyc : z - c + c = z := sub_add_cancel z c
  have hy₁ : -2 ≤ (z - c).1 + (R - 1) := by
    simp only [Prod.fst_sub, c]; linarith [hz.1.1]
  have hy₂ : (z - c).1 ≤ -2 := by
    simp only [Prod.fst_sub, c]; linarith [hz.1.2]
  have hy₃ : (z - c).2 = z.2 := by simp only [Prod.snd_sub, c, sub_zero]
  -- There the plane piece `y ↦ u(φ'_q(y + c))` solves the plane equation, whose data are the
  -- cylindrical data.
  have hplane := ω.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_cappedComparison
    h₀ hJp hH hHs hR hy₁ (u := u) (by rw [hyc]; exact (hu.mdifferentiable (by norm_num)) _)
    (by rw [hyc]; exact hfl _)
  obtain ⟨hKs, hKt, hJy⟩ := h₀.negativePlane_data_eq_cylindrical_of_le_neg_two (fun _ ↦ hJ q _)
    (periodic_comp_endSign_mul (q := q) hJp) (periodic_positiveEndHamiltonian (hH q)) hy₂
  rw [hJy, ω.perturbedMFDeriv_congr_perturbation (Ks' := fun _ _ ↦ 0)
    (Kt' := fun w ↦ positiveEndHamiltonian H q w.2) _ hKs hKt, hy₃, hyc] at hplane
  -- Translating back by `c` gives the equation of `u ∘ φ'_q` at `z`.
  have h := ω.isComplexLinearMap_perturbedMFDeriv_comp_add_right (Ks := fun _ _ ↦ 0)
    (Kt := fun w ↦ positiveEndHamiltonian H q w.2) (u := fun w ↦ u (positiveEndChart q (w + c)))
    (z := z) (c := -c) rfl (by simp [c]) (by rwa [← sub_eq_add_neg])
  have hfun : (fun w ↦ u (positiveEndChart q (w + -c + c))) = u ∘ positiveEndChart q :=
    funext fun w ↦ by simp only [neg_add_cancel_right, comp_apply]
  rwa [hfun] at h

/-! ### Consecutive levels along the neck -/

/-- **Consecutive levels along a neck of the comparison family meet at orbits.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `J₀` be `ω`-compatible, let `J_q(t)` be
`ω`-tame end structures, and let `H_q` be period-one `C¹` Hamiltonians. Fix an end `q`, whose end
structures `J_q(t)` have period one and are `C²` on `ℝ × M` and whose Hamiltonian `H_q` is `C³`,
such that all `1`-periodic orbits of the end Hamiltonian `H'_q = positiveEndHamiltonian H q` are
nondegenerate. Let `e : M → F` be a `C¹` injective map with injective differential into a
finite-dimensional normed space.

Let `uₖ` be `C³` maps of the plane chart of the three-pole sphere solving the Floer equation of the
comparison family for parameters `Rₖ ≥ 2`. Let `2 ≤ aₖ` and `bₖ ≤ Rₖ + 1` be heights of the neck of
the end `q` with `bₖ - aₖ → ∞`, and suppose that no energy is lost between them: for every `δ > 0`
there is `ρ` such that the energy of `uₖ ∘ φ'_q` for the datum `H'_q(t) dt` over
`(aₖ + ρ, bₖ - ρ) × [0, 1]` is eventually less than `δ`. Let `g` be the level at the heights `aₖ`
and `g'` the level at the heights `bₖ`: `e(uₖ(φ'_q(s + aₖ, t))) → e(g(s, t))` for all large `s`,
and `e(uₖ(φ'_q(s + bₖ, t))) → e(g'(s, t))` for all `s` close enough to `-∞`, for `t ∈ [0, 1]`.
Then the loops of `g` converge uniformly to `e ∘ x` as `s → ∞` exactly when the loops of `g'` do as
`s → -∞`. -/
theorem tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_neck
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t)) (q : Puncture)
    (hJp : Periodic (J q) 1)
    (hJs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {R : ℕ → ℝ} (hR : ∀ k, 2 ≤ R k) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R k)
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {a b : ℕ → ℝ} (ha : ∀ k, 2 ≤ a k) (hb : ∀ k, b k ≤ R k + 1)
    (hab : Tendsto (fun k ↦ b k - a k) atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo (a k + ρ) (b k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {g g' : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + a k, t)))) atTop (𝓝 (e (g (s, t)))))
    (hg' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + b k, t)))) atTop (𝓝 (e (g' (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  obtain ⟨hH₂, hHper, hJq, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    neckData hω (hJ q) hJp hJs (hH q) hHqs he he_inj hnd
  -- Between the heights `aₖ` and `bₖ` the readings `uₖ ∘ φ'_q` are Floer bands of the end data.
  have hband (k : ℕ) := neckBand h₀ hJp hH hHs (hR k) (hu k) (hfl k) (ha k) (hb k)
  exact ⟨tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop hω hH₂ hHper hJq hX he he_inj hde
      hc hJc hiso (u := fun k ↦ u k ∘ positiveEndChart q) (fun k ↦ (hband k).1)
      (fun k ↦ (hband k).2.1) (fun k ↦ (hband k).2.2) hab hE hg hg',
    tendstoUniformlyOn_atTop_of_floer_of_tendsto_sub_atTop hω hH₂ hHper hJq hX he he_inj hde
      hc hJc hiso (u := fun k ↦ u k ∘ positiveEndChart q) (fun k ↦ (hband k).1)
      (fun k ↦ (hband k).2.1) (fun k ↦ (hband k).2.2) hab hE hg hg'⟩

/-! ### The pieces at the ends of the necks -/

/-- **The first level along a neck of the comparison family starts at the end orbit of the
pair-of-pants limit.** Under the hypotheses on the data and the solutions of
`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_neck`, let `v` be a map
with `e(uₖ(φ'_q(s, t))) → e(v(φ'_q(s, t)))` for all large `s` and `t ∈ [0, 1]`, such as the limit
of the solutions on the pair of pants. Let `bₖ → ∞` be heights with `bₖ ≤ Rₖ + 1`, and suppose that
no energy is lost along the neck below them: for every `δ > 0` there is `ρ` such that the energy of
`uₖ ∘ φ'_q` for the datum `H'_q(t) dt` over `(ρ, bₖ - ρ) × [0, 1]` is eventually less than `δ`. Let
`g` be the level at the heights `bₖ`: `e(uₖ(φ'_q(s + bₖ, t))) → e(g(s, t))` for all `s` close
enough to `-∞` and `t ∈ [0, 1]`. Then the loops `t ↦ v(φ'_q(s, t))` converge uniformly to `e ∘ x`
as `s → ∞` exactly when the loops of `g` do as `s → -∞`. -/
theorem tendstoUniformlyOn_positiveEndChart_iff_tendstoUniformlyOn_atBot_cappedComparison_neck
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t)) (q : Puncture)
    (hJp : Periodic (J q) 1)
    (hJs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {R : ℕ → ℝ} (hR : ∀ k, 2 ≤ R k) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R k)
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {b : ℕ → ℝ} (hbR : ∀ k, b k ≤ R k + 1) (hb : Tendsto b atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (b k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s, t)))) atTop
        (𝓝 (e (v (positiveEndChart q (s, t))))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + b k, t)))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart q (s, t)))) (fun t ↦ e (x t)) atTop
        (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  -- The limit along the end is the level at the constant height `2`, the bottom of the neck.
  have hshift := tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_id
  have hlev := tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_neck hω h₀
    hJ q hJp hJs hH hHs hHqs he he_inj hde hnd hR hu hfl (x := x) (a := fun _ ↦ 2) (b := b)
    (fun _ ↦ le_rfl) hbR (tendsto_atTop_add_const_right atTop (-2) hb |>.congr fun k ↦ by ring)
    (fun δ hδ ↦ ?_) (g := fun z ↦ v (positiveEndChart q (z.1 + 2, z.2))) (hshift.eventually hv) hg
  · rw [← hlev]
    refine ⟨fun h ↦ h.comp_tendsto hshift, fun h ↦ ?_⟩
    simpa only [comp_def, id_eq, neg_add_cancel_right] using
      h.comp_tendsto (tendsto_atTop_add_const_right atTop (-2) tendsto_id)
  -- No energy is lost on the neck above the height `2`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
    (Ioo_subset_Ioo (by linarith) le_rfl) subset_rfl)).trans_lt hk⟩

/-- **The last level along a neck of the comparison family ends at the end orbit of the plane
limit.** Under the hypotheses on the data and the solutions of
`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_neck`, let `w` be a map
with `e(uₖ(φ'_q(z + (Rₖ + 3, 0)))) → e(w(z))` for all `z = (s, t)` with `s` close enough to `-∞`
and `t ∈ [0, 1]`, such as the limit of the solutions on the PSS plane piece of the end `q`. Let
`aₖ ≥ 2` be heights with `Rₖ - aₖ → ∞`, and suppose that no energy is lost along the neck above
them: for every `δ > 0` there is `ρ` such that the energy of `uₖ ∘ φ'_q` for the datum
`H'_q(t) dt` over `(aₖ + ρ, Rₖ + 1 - ρ) × [0, 1]` is eventually less than `δ`. Let `g` be the level
at the heights `aₖ`: `e(uₖ(φ'_q(s + aₖ, t))) → e(g(s, t))` for all large `s` and `t ∈ [0, 1]`.
Then the loops of `g` converge uniformly to `e ∘ x` as `s → ∞` exactly when the loops
`t ↦ w(s, t)` do as `s → -∞`. -/
theorem tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_plane
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t)) (q : Puncture)
    (hJp : Periodic (J q) 1)
    (hJs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {R : ℕ → ℝ} (hR : ∀ k, 2 ≤ R k) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R k)
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {a : ℕ → ℝ} (ha : ∀ k, 2 ≤ a k) (hRa : Tendsto (fun k ↦ R k - a k) atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo (a k + ρ) (R k + 1 - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {g w : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + a k, t)))) atTop (𝓝 (e (g (s, t)))))
    (hw : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q ((s, t) + (R k + 3, 0))))) atTop
        (𝓝 (e (w (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (w (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  -- The limit on the plane piece is the level at the height `Rₖ + 1`, the top of the neck, read
  -- with the shift `s ↦ s - 2`.
  have hshift := tendsto_atBot_add_const_right atBot (-2 : ℝ) tendsto_id
  have hpt (k : ℕ) (s t : ℝ) :
      (s - 2, t) + (R k + 3, 0) = (s + (R k + 1), t) := by
    simp only [Prod.mk_add_mk, add_zero]; congr 1; ring
  have hlev := tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_neck hω h₀
    hJ q hJp hJs hH hHs hHqs he he_inj hde hnd hR hu hfl (x := x) (a := a) (b := fun k ↦ R k + 1) ha
    (fun _ ↦ le_rfl) (tendsto_atTop_add_const_right atTop 1 hRa |>.congr fun k ↦ by ring) hE
    (g' := fun z ↦ w (z.1 - 2, z.2)) hg
    ((hshift.eventually hw).mono fun s hs t ht ↦ by
      simpa only [id_eq, ← sub_eq_add_neg, hpt] using hs t ht)
  rw [hlev]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [comp_def, id_eq, sub_eq_add_neg, neg_neg, add_neg_cancel_right] using
      h.comp_tendsto (tendsto_atBot_add_const_right atBot (2 : ℝ) tendsto_id)
  · simpa only [comp_def, id_eq, sub_eq_add_neg] using h.comp_tendsto hshift

/-- **Without breaking along a neck of the comparison family, the pair-of-pants limit and the plane
limit share their end orbit.** Under the hypotheses on the data and the solutions of
`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_neck`, with `Rₖ → ∞`, let
`v` and `w` be maps with `e(uₖ(φ'_q(s, t))) → e(v(φ'_q(s, t)))` for all large `s`, and
`e(uₖ(φ'_q(z + (Rₖ + 3, 0)))) → e(w(z))` for all `z = (s, t)` with `s` close enough to `-∞`, for
`t ∈ [0, 1]`, such as the limits of the solutions on the pair of pants and on the PSS plane piece of
the end `q`. Suppose that no energy is lost along the whole neck: for every `δ > 0` there is `ρ`
such that the energy of `uₖ ∘ φ'_q` for the datum `H'_q(t) dt` over `(ρ, Rₖ - ρ) × [0, 1]` is
eventually less than `δ`. Then the loops `t ↦ v(φ'_q(s, t))` converge uniformly to `e ∘ x` as
`s → ∞` exactly when the loops `t ↦ w(s, t)` do as `s → -∞`. -/
theorem tendstoUniformlyOn_positiveEndChart_iff_tendstoUniformlyOn_atBot_cappedComparison_plane
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t)) (q : Puncture)
    (hJp : Periodic (J q) 1)
    (hJs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {R : ℕ → ℝ} (hR : ∀ k, 2 ≤ R k) (hRt : Tendsto R atTop atTop) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R k)
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {v w : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s, t)))) atTop
        (𝓝 (e (v (positiveEndChart q (s, t))))))
    (hw : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q ((s, t) + (R k + 3, 0))))) atTop
        (𝓝 (e (w (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart q (s, t)))) (fun t ↦ e (x t)) atTop
        (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (w (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  -- The limit along the end of the pair of pants is the level at the constant height `2`, the
  -- bottom of the neck; the plane limit is matched with that level across the whole neck.
  have hshift := tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_id
  have hlev := tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_plane hω h₀
    hJ q hJp hJs hH hHs hHqs he he_inj hde hnd hR hu hfl (x := x) (a := fun _ ↦ 2) (fun _ ↦ le_rfl)
    (tendsto_atTop_add_const_right atTop (-2) hRt |>.congr fun k ↦ by ring) (fun δ hδ ↦ ?_)
    (g := fun z ↦ v (positiveEndChart q (z.1 + 2, z.2))) (hshift.eventually hv) hw
  · rw [← hlev]
    refine ⟨fun h ↦ h.comp_tendsto hshift, fun h ↦ ?_⟩
    simpa only [comp_def, id_eq, neg_add_cancel_right] using
      h.comp_tendsto (tendsto_atTop_add_const_right atTop (-2) tendsto_id)
  -- No energy is lost on the neck between the heights `2` and `Rₖ + 1`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ + 1, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
    (Ioo_subset_Ioo (by linarith) (by linarith)) subset_rfl)).trans_lt hk⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
