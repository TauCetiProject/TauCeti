/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Neck
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import TauCeti.Topology.UniformSpace.UniformConvergence.Shift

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
`uₖ ∘ φ'_q` on the necks. There they solve the Floer equation of the end data (in the namespace
`TauCeti.SmoothTwoForm.Compatible`,
`isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_cappedComparison_neck`): in the
coordinates `(s - Rₖ - 3, t)` of the PSS plane piece the neck is the part `s ≤ -2` of its end, where
the plane data are cylindrical. The end data satisfy the hypotheses of these matching conditions
(`contDiffOn_and_exists_pos_and_eventually_eq_of_isNondegenerateFixedPt`). The parameters need not
satisfy `Rₖ ≥ 2` for every `k`: the hypotheses on the lengths of the necks force it eventually, and
the proofs pass to that tail. The no-energy-loss windows are shrunk with
`TauCeti.exists_eventually_lintegral_Ioo_prod_lt_of_le`.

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
  -- This is the equation on the neck, read at the height `0`.
  have h := h₀.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_cappedComparison_neck
    (ρ := 0) hJp hH hHs hR (hu.mdifferentiable (by norm_num)) hfl z
    ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have h0 (w : ℝ × ℝ) : w + ((0 : ℝ), (0 : ℝ)) = w := by rw [Prod.mk_zero_zero, add_zero]
  rwa [h0 z, show (fun w ↦ u (positiveEndChart q (w + (0, 0)))) = u ∘ positiveEndChart q from
    funext fun w ↦ by rw [h0, comp_apply]] at h

/-! ### Consecutive levels along the neck -/

/-- **Consecutive levels along a neck of the comparison family meet at orbits.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `J₀` be `ω`-compatible, let `J_q(t)` be
`ω`-tame end structures, and let `H_q` be period-one `C¹` Hamiltonians. Fix an end `q`, whose end
structures `J_q(t)` have period one and are `C²` on `ℝ × M` and whose Hamiltonian `H_q` is `C³`,
such that all `1`-periodic orbits of the end Hamiltonian `H'_q = positiveEndHamiltonian H q` are
nondegenerate. Let `e : M → F` be a `C¹` injective map with injective differential into a
finite-dimensional normed space.

Let `uₖ` be `C³` maps of the plane chart of the three-pole sphere solving the Floer equation of the
comparison family for parameters `Rₖ`. Let `2 ≤ aₖ` and `bₖ ≤ Rₖ + 1` be heights of the neck of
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
    {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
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
  -- The end structures `t ↦ J_q(±t)` are `C²` on `ℝ × M`, so the end data satisfy the hypotheses
  -- of the matching conditions for Floer cylinders.
  have hJqs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q (q.endSign * p.1)).toEndomorphism p.2)) :=
    contMDiff_toEndomorphism_endSign_mul q hJs
  have hH₃ := contMDiff_uncurry_positiveEndHamiltonian hHqs
  have hH₂ := hH₃.of_le (m := 2) (by norm_num)
  have hHper := periodic_positiveEndHamiltonian (hH q)
  obtain ⟨hJq, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    hω.contDiffOn_and_exists_pos_and_eventually_eq_of_isNondegenerateFixedPt hH₃
      (J := fun t ↦ (J q (q.endSign * t)).almostComplexStructureAt)
      (fun α ↦ contDiffOn_almostComplexInChartAt_almostComplexStructureAt (U := univ)
        (fun _ _ _ ↦ hJqs.contMDiffAt) α)
      (fun _ x ↦ hω.tames_iff.1 (hJ q _) x)
      (fun t ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt
        (periodic_comp_endSign_mul (q := q) hJp t)) he he_inj hnd
  -- Eventually the neck between the two heights has length at least `1`, so `Rₖ ≥ 2` and the
  -- comparison datum is cylindrical on it; pass to that tail of the sequence.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hab.eventually_ge_atTop 1)
  have hRN (k : ℕ) : 2 ≤ R (k + N) := by
    linarith [ha (k + N), hb (k + N), hN (k + N) (Nat.le_add_left N k)]
  have hN' := tendsto_add_atTop_nat N
  -- Between the heights `aₖ` and `bₖ` the readings `uₖ ∘ φ'_q` are Floer bands of the end data.
  have hband (k : ℕ) :=
    neckBand h₀ hJp hH hHs (hRN k) (hu (k + N)) (hfl (k + N)) (ha (k + N)) (hb (k + N))
  have hE' (δ : ℝ) (hδ : δ > 0) := (hE δ hδ).imp fun _ hρ ↦ hN'.eventually hρ
  have hgN := hg.mono fun s hs t ht ↦ (hs t ht).comp hN'
  have hg'N := hg'.mono fun s hs t ht ↦ (hs t ht).comp hN'
  exact ⟨tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop hω hH₂ hHper hJq hX he he_inj hde
      hc hJc hiso (u := fun k ↦ u (k + N) ∘ positiveEndChart q) (fun k ↦ (hband k).1)
      (fun k ↦ (hband k).2.1) (fun k ↦ (hband k).2.2) (hab.comp hN') hE' hgN hg'N,
    tendstoUniformlyOn_atTop_of_floer_of_tendsto_sub_atTop hω hH₂ hHper hJq hX he he_inj hde
      hc hJc hiso (u := fun k ↦ u (k + N) ∘ positiveEndChart q) (fun k ↦ (hband k).1)
      (fun k ↦ (hband k).2.1) (fun k ↦ (hband k).2.2) (hab.comp hN') hE' hgN hg'N⟩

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
    {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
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
    hJ q hJp hJs hH hHs hHqs he he_inj hde hnd hu hfl (x := x) (a := fun _ ↦ 2) (b := b)
    (fun _ ↦ le_rfl) hbR (tendsto_atTop_add_const_right atTop (-2) hb |>.congr fun k ↦ by ring)
    -- No energy is lost on the neck above the height `2`.
    (fun δ hδ ↦ exists_eventually_lintegral_Ioo_prod_lt_of_le (a := fun _ ↦ 0) (b := b) (C := 0)
      (.of_forall fun _ ↦ by norm_num) (.of_forall fun _ ↦ by norm_num)
      (by simpa only [zero_add] using hE δ hδ))
    (g := fun z ↦ v (positiveEndChart q (z.1 + 2, z.2))) (hshift.eventually hv) hg
  rw [← hlev]
  exact (tendstoUniformlyOn_atTop_comp_add_const_iff 2).symm

/-- **The last level along a neck of the comparison family ends at the end orbit of the plane
limit.** Under the hypotheses on the data and the solutions of
`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_neck`, let `w` be a map
with `e(uₖ(φ'_q(z + (Rₖ + 3, 0)))) → e(w(z))` for all `z = (s, t)` with `s` close enough to `-∞`
and `t ∈ [0, 1]`, such as the limit of the solutions on the PSS plane piece of the end `q`. Let
`aₖ ≥ 2` be heights with `Rₖ - aₖ → ∞`, and suppose that no energy is lost along the neck above
them: for every `δ > 0` there is `ρ` such that the energy of `uₖ ∘ φ'_q` for the datum
`H'_q(t) dt` over `(aₖ + ρ, Rₖ - ρ) × [0, 1]` is eventually less than `δ`. Let `g` be the level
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
    {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R k)
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {a : ℕ → ℝ} (ha : ∀ k, 2 ≤ a k) (hRa : Tendsto (fun k ↦ R k - a k) atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo (a k + ρ) (R k - ρ) ×ˢ Icc 0 1,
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
      (s + -2, t) + (R k + 3, 0) = (s + (R k + 1), t) := by
    simp only [Prod.mk_add_mk, add_zero]; congr 1; ring
  have hlev := tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_neck hω h₀
    hJ q hJp hJs hH hHs hHqs he he_inj hde hnd hu hfl (x := x) (a := a) (b := fun k ↦ R k + 1) ha
    (fun _ ↦ le_rfl) (tendsto_atTop_add_const_right atTop 1 hRa |>.congr fun k ↦ by ring)
    -- No energy is lost on the neck above the heights `aₖ`.
    (fun δ hδ ↦ exists_eventually_lintegral_Ioo_prod_lt_of_le (C := 1)
      (.of_forall fun _ ↦ by linarith) (.of_forall fun _ ↦ le_rfl) (hE δ hδ))
    (g' := fun z ↦ w (z.1 + -2, z.2)) hg
    ((hshift.eventually hw).mono fun s hs t ht ↦ by simpa only [id_eq, hpt] using hs t ht)
  rw [hlev]
  exact tendstoUniformlyOn_atBot_comp_add_const_iff (F := fun s t ↦ e (w (s, t))) (-2)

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
    {R : ℕ → ℝ} (hRt : Tendsto R atTop atTop) {u : ℕ → ℝ × ℝ → M}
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
    hJ q hJp hJs hH hHs hHqs he he_inj hde hnd hu hfl (x := x) (a := fun _ ↦ 2) (fun _ ↦ le_rfl)
    (tendsto_atTop_add_const_right atTop (-2) hRt |>.congr fun k ↦ by ring)
    -- No energy is lost on the neck between the heights `2` and `Rₖ`.
    (fun δ hδ ↦ exists_eventually_lintegral_Ioo_prod_lt_of_le (a := fun _ ↦ 0) (b := R) (C := 0)
      (.of_forall fun _ ↦ by norm_num) (.of_forall fun _ ↦ by norm_num)
      (by simpa only [zero_add] using hE δ hδ))
    (g := fun z ↦ v (positiveEndChart q (z.1 + 2, z.2))) (hshift.eventually hv) hw
  rw [← hlev]
  exact (tendstoUniformlyOn_atTop_comp_add_const_iff 2).symm

end TauCeti.SmoothTwoForm.IsNondegenerate
