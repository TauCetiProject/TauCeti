/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Neck
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching
import TauCeti.Topology.UniformSpace.UniformConvergence.Translate

/-!
# Matching the levels along the necks of the comparison family in a closed manifold

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes, giving a sphere with
three poles, with the data `K_R = TauCeti.Floer.cappedComparisonPerturbation H R` and the
structures `J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`. For
`R ≥ 2` the end `q`, read in its positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`),
carries a neck `2 ≤ s ≤ R + 1` between the pair of pants and the PSS plane, and as `R → ∞` a
sequence of solutions `uₖ` converges, off finitely many bubbling points, on three kinds of
pieces:

* the **pair-of-pants limit** `v`, the limit of the `uₖ` on `S`
  (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.LimitOrbit`), read along
  the end as `v ∘ φ'_q`;
* the **neck levels** `g`, the limits of the readings `uₖ(φ'_q(s + aₖ, t))` at heights `aₖ` of the
  neck (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Neck`);
* the **plane limit** `w`, the limit of the readings `uₖ(φ'_q((s, t) + (Rₖ + 3, 0)))` in the end
  coordinates of the PSS plane, whose end faces the neck as `s → -∞`
  (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Plane`).

For the limit configuration to be a broken solution, consecutive pieces must meet at orbits of the
end Hamiltonian `H'_q = TauCeti.Floer.positiveEndHamiltonian H q`. This file proves these
matching conditions, assuming that every one-periodic orbit of `H'_q` is nondegenerate and that no
energy is lost between the pieces. The results are in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`.

* **Two neck levels meet.** For heights `2 ≤ aₖ` and `bₖ ≤ Rₖ + 1` with `bₖ - aₖ → ∞` and no energy
  lost between them, the level at `aₖ` ends at a loop `x` exactly when the level at `bₖ` starts at
  `x` (`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_neck`).
* **The pair-of-pants limit meets the first neck level.** The limit `v` ends along `q` at `x`
  exactly when the neck level at heights `bₖ → ∞` starts at `x`, if no energy is lost before `bₖ`
  (`tendstoUniformlyOn_positiveEndChart_iff_tendstoUniformlyOn_atBot_cappedComparison_neck`).
* **The last neck level meets the plane limit.** The neck level at heights `aₖ` with
  `Rₖ - aₖ → ∞` ends at `x` exactly when the plane limit `w` starts at `x` as `s → -∞`, if no
  energy is lost beyond `aₖ` along the neck
  (`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_plane`).
* **Without breaking along the neck.** If no energy is lost along the whole neck, the pair-of-pants
  limit and the plane limit share their orbit at the end `q`
  (`tendstoUniformlyOn_positiveEndChart_iff_tendstoUniformlyOn_atBot_cappedComparison_plane`).

The last three are the cases `aₖ = 2` and `bₖ = Rₖ + 1` of the first, the pair-of-pants limit and
the plane limit being the neck levels at these constant offsets from the ends of the neck. All are
the matching conditions for Floer cylinders of
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`, applied to the readings
`uₖ ∘ φ'_q` on the necks, where they solve the Floer equation of the cylindrical datum `H'_q(t) dt`
for the end structures `J_q(±t)`
(`isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_cappedComparison_neck` in the
namespace `TauCeti.SmoothTwoForm`). Convergence is uniform in `t ∈ [0, 1]` after applying an
injective immersion `e : M → F` into a finite-dimensional normed space, such as a Whitney
embedding, and the convergence of the solutions to the pieces is only assumed pointwise at heights
far enough out, as for the limits of Gromov–Floer compactness off their finitely many bubbling
points.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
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
  {e : M → F}

/-! ### The readings of the necks -/

omit [I.Boundaryless] [CompactSpace M] in
/-- The reading `u ∘ φ'_q` of a `C³` solution of the comparison family is `C³`, of period one in
`t`, and solves on the neck `2 ≤ s ≤ R + 1` the cylindrical Floer equation of `H'_q(t) dt` and
`J_q(±t)`. -/
private theorem neckReading (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t)) (q : Puncture)
    (hJp : Periodic (J q) 1) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) {R : ℝ} (hR : 2 ≤ R)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (fun z ↦ u (positiveEndChart q z)) ∧
      (∀ s, Periodic (fun t ↦ u (positiveEndChart q (s, t))) 1) ∧
      ∀ z : ℝ × ℝ, z.1 ∈ Icc 2 (R + 1) → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((J q (q.endSign * z.2)).almostComplexStructureAt (u (positiveEndChart q z)))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ positiveEndHamiltonian H q z.2)
          (fun z ↦ u (positiveEndChart q z)) z).toLinearMap :=
  ⟨hu.comp (contDiff_positiveEndChart q 3).contMDiff,
    fun s t ↦ by simp only [positiveEndChart_add_one],
    fun z hz ↦ ω.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_cappedComparison_neck h₀
      hJp hH hHs hR hz (hu.mdifferentiableAt (by norm_num)) (hfl _)⟩

/-- If no energy is lost on the windows `(aₖ + ρ, bₖ - ρ) × T` for large `ρ`, then none is lost on
the smaller windows `(a'ₖ + ρ, b'ₖ - ρ) × T` with `aₖ ≤ a'ₖ + C` and `b'ₖ ≤ bₖ + C`. -/
private theorem exists_eventually_lintegral_Ioo_prod_lt_of_le {ι : Type*} {l : Filter ι}
    {f : ι → ℝ × ℝ → ℝ≥0∞} {T : Set ℝ} {a b a' b' : ι → ℝ} {C : ℝ} (ha : ∀ k, a k ≤ a' k + C)
    (hb : ∀ k, b' k ≤ b k + C)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in l, ∫⁻ z in Ioo (a k + ρ) (b k - ρ) ×ˢ T, f k z < ENNReal.ofReal δ) :
    ∀ δ > 0, ∃ ρ, ∀ᶠ k in l, ∫⁻ z in Ioo (a' k + ρ) (b' k - ρ) ×ˢ T, f k z < ENNReal.ofReal δ :=
  fun δ hδ ↦ (hE δ hδ).elim fun ρ hρ ↦ ⟨ρ + C, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
    (Ioo_subset_Ioo (by linarith [ha k]) (by linarith [hb k])) subset_rfl)).trans_lt hk⟩

/-! ### Matching across the necks -/

/-- **Two levels along a neck of the comparison family meet.** Let `ω` be a nondegenerate two-form
on a closed manifold `M`, let `J₀` be `ω`-compatible, let `J_q(t)` be `ω`-tame end structures,
and let `H_q` be period-one `C¹` Hamiltonians. Fix an end `q`, whose end structures have period one
and are `C²` on `ℝ × M` and whose Hamiltonian `H_q` is `C³`, such that all `1`-periodic orbits of
the end Hamiltonian `H'_q = positiveEndHamiltonian H q` are nondegenerate, and let `e : M → F` be an
injective `C¹` map with injective differential into a finite-dimensional normed space.

Let `uₖ` be `C³` maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the
Floer equation of the comparison family for parameters `Rₖ`. Take heights `2 ≤ aₖ` and
`bₖ ≤ Rₖ + 1` along the neck of the end `q`, with `bₖ - aₖ → ∞`, such that no energy is lost
between them: for every `δ > 0` there is `ρ` such that the energy of `uₖ ∘ φ'_q` for the datum
`H'_q(t) dt` over `(aₖ + ρ, bₖ - ρ) × [0, 1]` is eventually less than `δ`. Let
`e(uₖ(φ'_q(s + aₖ, t))) → e(g(s, t))` for all large `s` and `e(uₖ(φ'_q(s + bₖ, t))) → e(g'(s, t))`
for all `s` close enough to `-∞`, for `t ∈ [0, 1]`. Then the loops of the lower level `g` converge
uniformly to `e ∘ x` as `s → ∞` exactly when the loops of the upper level `g'` converge uniformly to
`e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_neck
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t)) (q : Puncture)
    (hJp : Periodic (J q) 1)
    (hJs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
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
        (fun z ↦ u k (positiveEndChart q z)) z) < ENNReal.ofReal δ)
    {g g' : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + a k, t)))) atTop (𝓝 (e (g (s, t)))))
    (hg' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + b k, t)))) atTop (𝓝 (e (g' (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  -- The cylindrical data `H'_q(t) dt` and `J_q(±t)` of the neck satisfy the hypotheses of the
  -- matching conditions for Floer cylinders.
  have hJqs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q (q.endSign * p.1)).toEndomorphism p.2)) :=
    hJs.comp (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨hH₂, hHper, hJt, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    hω.contMDiff_and_periodic_and_contDiffOn_and_exists_pos_and_eventually_positiveEndHamiltonian
      (hH q) hHqs (contDiffOn_almostComplexInChartAt_almostComplexStructureAt
        (J := fun t ↦ J q (q.endSign * t)) (U := univ) fun _ _ _ ↦ hJqs.contMDiffAt)
      (fun _ x ↦ hω.tames_iff.1 (hJ q _) x)
      (fun t ↦ congrArg (·.almostComplexStructureAt) (periodic_comp_endSign_mul (q := q) hJp t)) he
      he_inj hnd
  -- Eventually the neck between the two heights has length at least `1`, so `Rₖ ≥ 2` and the
  -- comparison datum is cylindrical on it; pass to that tail of the sequence.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hab.eventually_ge_atTop 1)
  have hRN (k : ℕ) : 2 ≤ R (k + N) := by
    linarith [ha (k + N), hb (k + N), hN (k + N) (Nat.le_add_left N k)]
  have hr (k : ℕ) := neckReading h₀ hJ q hJp hH hHs (hRN k) (hu (k + N)) (hfl (k + N))
  have hN' := tendsto_add_atTop_nat N
  -- Along the tail, the readings solve the Floer equation of the neck between the two heights.
  have hu' (k : ℕ) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (fun z ↦ u (k + N) (positiveEndChart q z))
      (Ioo (a (k + N)) (b (k + N)) ×ˢ univ) := (hr k).1.contMDiffOn
  have hfl' (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ Ioo (a (k + N)) (b (k + N)) ×ˢ univ) :=
    (hr k).2.2 z ⟨(ha _).trans hz.1.1.le, hz.1.2.le.trans (hb _)⟩
  have hper' (k : ℕ) (s : ℝ) (_ : s ∈ Ioo (a (k + N)) (b (k + N))) := (hr k).2.1 s
  have hE' (δ : ℝ) (hδ : δ > 0) := (hE δ hδ).imp fun _ hρ ↦ hN'.eventually hρ
  have hgN := hg.mono fun s hs t ht ↦ (hs t ht).comp hN'
  have hg'N := hg'.mono fun s hs t ht ↦ (hs t ht).comp hN'
  -- The two levels match by the matching conditions for Floer cylinders.
  exact ⟨tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop hω hH₂ hHper hJt hX he he_inj hde hc
      hJc hiso hu' hper' hfl' (hab.comp hN') hE' hgN hg'N,
    tendstoUniformlyOn_atTop_of_floer_of_tendsto_sub_atTop hω hH₂ hHper hJt hX he he_inj hde hc
      hJc hiso hu' hper' hfl' (hab.comp hN') hE' hgN hg'N⟩

/-- **The pair-of-pants limit at the long-neck end ends where the first neck level starts.** Under
the hypotheses on the data and the solutions of
`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_neck`, take heights
`bₖ ≤ Rₖ + 1` along the neck of the end `q` with `bₖ → ∞`, such that no energy is lost before them:
for every `δ > 0` there is `ρ` such that the energy of `uₖ ∘ φ'_q` for the datum `H'_q(t) dt` over
`(ρ, bₖ - ρ) × [0, 1]` is eventually less than `δ`. Let `e(uₖ(φ'_q(s, t))) → e(v(φ'_q(s, t)))` for
all large `s` and `e(uₖ(φ'_q(s + bₖ, t))) → e(g(s, t))` for all `s` close enough to `-∞`, for
`t ∈ [0, 1]`. Then the loops `t ↦ v(φ'_q(s, t))` of the limit along the end converge uniformly to
`e ∘ x` as `s → ∞` exactly when the loops of the level `g` converge uniformly to `e ∘ x` as
`s → -∞`. -/
theorem tendstoUniformlyOn_positiveEndChart_iff_tendstoUniformlyOn_atBot_cappedComparison_neck
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t)) (q : Puncture)
    (hJp : Periodic (J q) 1)
    (hJs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R k)
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {b : ℕ → ℝ} (hb : ∀ k, b k ≤ R k + 1) (hbt : Tendsto b atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (b k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u k (positiveEndChart q z)) z) < ENNReal.ofReal δ)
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
  -- The limit along the end is the neck level at the constant height `2`.
  have hlev := tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_neck hω h₀ hJ
    q hJp hJs hH hHs hHqs he he_inj hde hnd hu hfl (a := fun _ ↦ 2) (fun _ ↦ le_rfl) hb
    (tendsto_atTop_add_const_right atTop (-2) hbt)
    (exists_eventually_lintegral_Ioo_prod_lt_of_le (a := fun _ ↦ 0) (b := b) (C := 0)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by simpa only [zero_add] using hE))
    (g := fun z ↦ v (positiveEndChart q (z.1 + 2, z.2)))
    ((tendsto_atTop_add_const_right atTop 2 tendsto_id).eventually hv) hg (x := x)
  exact (tendstoUniformlyOn_comp_add_const_atTop_iff (2 : ℝ)).symm.trans hlev

/-- **The last neck level at the long-neck end ends where the PSS plane limit starts.** Under the
hypotheses on the data and the solutions of
`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_neck`, take heights
`2 ≤ aₖ` along the neck of the end `q` with `Rₖ - aₖ → ∞`, such that no energy is lost beyond them
along the neck: for every `δ > 0` there is `ρ` such that the energy of `uₖ ∘ φ'_q` for the datum
`H'_q(t) dt` over `(aₖ + ρ, Rₖ - ρ) × [0, 1]` is eventually less than `δ`. Let
`e(uₖ(φ'_q(s + aₖ, t))) → e(g(s, t))` for all large `s`, and let the readings
`uₖ(φ'_q((s, t) + (Rₖ + 3, 0)))` in the end coordinates of the PSS plane piece satisfy
`e(uₖ(φ'_q((s, t) + (Rₖ + 3, 0)))) → e(w(s, t))` for all `s` close enough to `-∞`, for
`t ∈ [0, 1]`. Then the loops of the level `g` converge uniformly to `e ∘ x` as `s → ∞` exactly when
the loops of the plane limit `w` converge uniformly to `e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_plane
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t)) (q : Puncture)
    (hJp : Periodic (J q) 1)
    (hJs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R k)
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {a : ℕ → ℝ} (ha : ∀ k, 2 ≤ a k) (haR : Tendsto (fun k ↦ R k - a k) atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo (a k + ρ) (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u k (positiveEndChart q z)) z) < ENNReal.ofReal δ)
    {g w : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + a k, t)))) atTop (𝓝 (e (g (s, t)))))
    (hw : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q ((s, t) + (R k + 3, 0))))) atTop
        (𝓝 (e (w (s, t)))))
    {x : ℝ → M} :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) ↔
      TendstoUniformlyOn (fun s t ↦ e (w (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  -- The plane limit, moved down by `2`, is the neck level at the end `Rₖ + 1` of the neck.
  have hlev := tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_neck hω h₀ hJ
    q hJp hJs hH hHs hHqs he he_inj hde hnd hu hfl ha (b := fun k ↦ R k + 1) (fun _ ↦ le_rfl)
    (by simpa only [add_sub_right_comm] using tendsto_atTop_add_const_right atTop 1 haR)
    (exists_eventually_lintegral_Ioo_prod_lt_of_le (C := 1) (fun _ ↦ by linarith)
      (fun _ ↦ le_rfl) hE)
    hg (g' := fun z ↦ w (z.1 + -2, z.2))
    (((tendsto_atBot_add_const_right atBot (-2) tendsto_id).eventually hw).mono
      fun s hs t ht ↦ by
        simpa only [id_eq, Prod.mk_add_mk, add_zero,
          show ∀ r : ℝ, s + -2 + (r + 3) = s + (r + 1) from fun r ↦ by ring] using hs t ht)
    (x := x)
  exact hlev.trans
    (tendstoUniformlyOn_comp_add_const_atBot_iff (Φ := fun s t ↦ e (w (s, t))) (-2))

/-- **Without breaking along a neck of the comparison family, the pair-of-pants limit and the PSS
plane limit share their orbit.** Under the hypotheses on the data and the solutions of
`tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_neck`, let `Rₖ → ∞`, and
suppose that no energy is lost along the neck of the end `q`: for every `δ > 0` there is `ρ` such
that the energy of `uₖ ∘ φ'_q` for the datum `H'_q(t) dt` over `(ρ, Rₖ - ρ) × [0, 1]` is eventually
less than `δ`. Let `e(uₖ(φ'_q(s, t))) → e(v(φ'_q(s, t)))` for all large `s`, and
`e(uₖ(φ'_q((s, t) + (Rₖ + 3, 0)))) → e(w(s, t))` for all `s` close enough to `-∞`, for
`t ∈ [0, 1]`. Then the loops `t ↦ v(φ'_q(s, t))` of the pair-of-pants limit along the end converge
uniformly to `e ∘ x` as `s → ∞` exactly when the loops of the plane limit `w` converge uniformly to
`e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_positiveEndChart_iff_tendstoUniformlyOn_atBot_cappedComparison_plane
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t)) (q : Puncture)
    (hJp : Periodic (J q) 1)
    (hJs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R k)
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u k (positiveEndChart q z)) z) < ENNReal.ofReal δ)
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
  -- The limit along the end is the neck level at the constant height `2`, and the plane limit is
  -- matched with that level across the whole neck.
  exact (tendstoUniformlyOn_comp_add_const_atTop_iff (2 : ℝ)).symm.trans
    (tendstoUniformlyOn_atTop_iff_tendstoUniformlyOn_atBot_cappedComparison_plane hω h₀ hJ q hJp
      hJs hH hHs hHqs he he_inj hde hnd hu hfl (a := fun _ ↦ 2) (fun _ ↦ le_rfl)
      (tendsto_atTop_add_const_right atTop (-2) hR)
      (exists_eventually_lintegral_Ioo_prod_lt_of_le (a := fun _ ↦ 0) (b := R) (C := 0)
        (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by simpa only [zero_add] using hE))
      (g := fun z ↦ v (positiveEndChart q (z.1 + 2, z.2)))
      ((tendsto_atTop_add_const_right atTop 2 tendsto_id).eventually hv) hw)

end TauCeti.SmoothTwoForm.IsNondegenerate
