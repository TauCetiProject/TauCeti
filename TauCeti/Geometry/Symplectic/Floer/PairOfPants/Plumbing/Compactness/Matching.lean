/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Breaking
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching

/-!
# Matching the levels along the free ends of plumbed four-punctured spheres with their end orbits

Plumb the output end at `∞` of a pair of pants `S'`, with Hamiltonians `Ha`, into the input end
`q ≠ ∞` of a pair of pants `S`, with Hamiltonians `Hb q = Ha ∞`, along a neck of length `L`. The
result is the four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ_L(1)}`, for the plumbing map
`ψ_L = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`, `ψ_L(w) = c_q + f_L w`, with the
plumbed perturbation `TauCeti.Floer.plumbedPerturbation`. As `L → ∞` these domains break into the
two pairs of pants: this is the broken-product end of the one-parameter families of
four-punctured spheres behind the associativity of the pair-of-pants product. Let `uₖ` be Floer
solutions on `Σ_{Lₖ}` in a closed manifold `M`. Along the four free ends of `Σ_{Lₖ}` energy may
escape, and Floer cylinders break off: read at heights `Rₖ → ∞` of a free end, the solutions
converge to a level `g`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Breaking`). For the limit
configuration to be a broken solution, the levels must be joined at orbits. This file proves the
matching conditions along the four free ends, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, assuming that every one-periodic orbit of the end
Hamiltonian is nondegenerate. The matching along the neck between the two pieces is
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Neck`.

* **The free ends of the receiving pair of pants.** These are the ends `r ≠ q` of `S`, read in the
  positive end chart `φ'_r`. They do not move with `L`, and the limit along such an end is a map `v`
  on the receiving pair of pants, such as the limit of
  `exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_plumbedPerturbation_pieces`, read
  through `φ'_r`.
  - If no energy is lost along the neck between the heights `ρ` and `Rₖ - ρ` and the loops of `v`
    along the end converge to an orbit `x` as `s → ∞`, then the loops of the level `g` at the
    heights `Rₖ` converge to `x` as `s → -∞`
    (`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_plumbedPerturbation`), and
    conversely
    (`tendstoUniformlyOn_positiveEndChart_plumbedPerturbation_of_tendstoUniformlyOn_atBot`).
  - If every `uₖ` converges along the end to the same orbit `x`, and no energy is lost beyond the
    heights `Rₖ`, then the loops of `g` converge to `x` as `s → ∞`
    (`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart_plumbedPerturbation`).
  - If every `uₖ` converges along the end to the same orbit `x`, and no energy is lost along the
    whole end, then the loops of `v` converge to `x`
    (`tendstoUniformlyOn_positiveEndChart_plumbedPerturbation_of_forall_tendstoUniformlyOn`).
* **The inputs of the inserted pair of pants.** These are the ends `p ≠ ∞` of `S'`, read through
  the plumbing maps as `uₖ ∘ ψ_{Lₖ} ∘ φ'_p`. They move with `Lₖ`, so the limit along such an input
  is a map `v` of the half-cylinder, the limit of these readings, and the same four conditions hold
  (`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation`,
  `tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation_of_tendstoUniformlyOn_atBot`,
  `tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation`
  and
  `tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation_of_forall_tendstoUniformlyOn`).

Convergence is uniform in `t ∈ [0, 1]` after applying an injective immersion `e : M → F` into a
finite-dimensional normed space, such as a Whitney embedding, and the convergence of the solutions
to `v` and to `g` is only assumed pointwise at heights far enough out, as for the limits of
Gromov–Floer compactness off their finitely many bubbling points. Neither the neck lengths nor the
energies of the solutions need to be bounded: beyond the height `max T₀ 2` of a free end every
plumbed perturbation is the end datum. These are the matching conditions along ends read through
affine maps (`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_add_mul_positiveEndChart`
and its companions in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching`),
applied to the identity `w ↦ 0 + 1 w` on the free ends of the receiving pair of pants
(`plumbedPerturbation_zero_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem`) and to
the plumbing maps on the inputs of the inserted one
(`plumbedPerturbation_endCenter_add_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem`).

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold
open TauCeti.Complex (realChart realChart_zero_add_one_mul)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {q : Puncture}
  {Ha Hb : Puncture → ℝ → M → ℝ} {e : M → F}
  {Jr Jp : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-! ### The free ends of the receiving pair of pants -/

/-- **The first level along a free end of the receiving pair of pants starts at the end orbit of the
limit.** Let `ω` be a nondegenerate two-form on a closed manifold `M`. Plumb the output end of a
pair of pants with Hamiltonians `Ha` into the input end `q ≠ ∞` of a pair of pants with
Hamiltonians `Hb`, and let `r ≠ q` be one of the other ends of the receiving pair of pants, with
`Hb r` of period one and `C³` and every one-periodic orbit of the Hamiltonian `H'_r` of the positive
end chart `φ'_r` nondegenerate. Let `J_r(t)` be structures on the tangent spaces of `M`, of period
one, tamed by `ω` and `C²` in the charts of `M`, and `e : M → F` an injective `C¹` map with
injective differential into a finite-dimensional normed space.

Let `uₖ` be `C³` solutions on the plumbed spheres `Σ_{Lₖ} = ℂ ∖ {0, 1, ψ_{Lₖ}(1)}`, `Lₖ ≥ 0`, of
the Floer equation of the plumbed perturbation for structures `Jₖ` equal to `J_r(t)` beyond the
height `T₀` in `φ'_r`. No bound on the energy of the `uₖ` is assumed. Let `Rₖ → ∞`, and suppose
that no energy is lost along the necks between the heights `ρ` and `Rₖ - ρ` of the end: for every
`δ > 0` there is `ρ` such that the energy of `uₖ ∘ φ'_r` for the datum `H'_r(t) dt` over
`(ρ, Rₖ - ρ) × [0, 1]` is eventually less than `δ`. Let `e(uₖ(φ'_r(s, t))) → e(v(φ'_r(s, t)))` for
all large `s`, and `e(uₖ(φ'_r(s + Rₖ, t))) → e(g(s, t))` for all `s` close enough to `-∞`, for
`t ∈ [0, 1]`. If the loops of `v` along the end converge uniformly to `e ∘ x` as `s → ∞`, then the
loops of the level `g` converge uniformly to `e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q)
    (hH : Periodic (Hb r) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    (hJr : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jr) (univ ×ˢ (extChartAt I α).target))
    (hJrt : ∀ t x, (hω.symplecticFormAt x).Tames (Jr t x)) (hJrp : Periodic Jr 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 ≤ L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart r (s, t)) x = Jr t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb r w.2)
        (u k ∘ positiveEndChart r) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart r (s, t)))) atTop
        (𝓝 (e (v (positiveEndChart r (s, t))))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart r (s + R k, t)))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hvx : TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart r (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  have hid : (realChart fun w : ℂ ↦ 0 + 1 * w) = id := funext realChart_zero_add_one_mul
  -- Beyond `max T₀ 2` the free end `r`, read through the identity `w ↦ 0 + 1 w`, carries the end
  -- data `Hb r (t) dt` and `J_r(t)`, and lies in the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_zero_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hrq (hL k) (hJe k)
  refine tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_add_mul_positiveEndChart
    (q := r) (Jq := Jr) hω hH hHs hJr hJrt hJrp he he_inj hde hnd (c := fun _ ↦ 0) (a := fun _ ↦ 1)
    (K := fun k ↦ plumbedPerturbation Ha Hb q (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ isOpen_plumbedSphere q (L k)) (fun k ↦ (hk k).2.2) hu hfl hR ?_
    (v := fun z ↦ v (positiveEndChart r z)) ?_ ?_ hvx
  -- Read through the identity, the readings are `uₖ ∘ φ'_r` and the limit is `v ∘ φ'_r`.
  · simpa only [hid, comp_id] using hE
  · simpa only [realChart_zero_add_one_mul] using hv
  · simpa only [realChart_zero_add_one_mul] using hg

/-- **The limit along a free end of the receiving pair of pants ends at the start of the first
level.** Under the hypotheses of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_plumbedPerturbation`, if the loops
of the level `g` converge uniformly to `e ∘ x` as `s → -∞`, then the loops of the limit `v` along
the end `r` converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_positiveEndChart_plumbedPerturbation_of_tendstoUniformlyOn_atBot
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q)
    (hH : Periodic (Hb r) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    (hJr : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jr) (univ ×ˢ (extChartAt I α).target))
    (hJrt : ∀ t x, (hω.symplecticFormAt x).Tames (Jr t x)) (hJrp : Periodic Jr 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 ≤ L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart r (s, t)) x = Jr t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb r w.2)
        (u k ∘ positiveEndChart r) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart r (s, t)))) atTop
        (𝓝 (e (v (positiveEndChart r (s, t))))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart r (s + R k, t)))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart r (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
  have hid : (realChart fun w : ℂ ↦ 0 + 1 * w) = id := funext realChart_zero_add_one_mul
  -- Beyond `max T₀ 2` the free end `r`, read through the identity `w ↦ 0 + 1 w`, carries the end
  -- data `Hb r (t) dt` and `J_r(t)`, and lies in the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_zero_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hrq (hL k) (hJe k)
  refine tendstoUniformlyOn_realChart_add_mul_positiveEndChart_of_tendstoUniformlyOn_atBot
    (q := r) (Jq := Jr) hω hH hHs hJr hJrt hJrp he he_inj hde hnd (c := fun _ ↦ 0) (a := fun _ ↦ 1)
    (K := fun k ↦ plumbedPerturbation Ha Hb q (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ isOpen_plumbedSphere q (L k)) (fun k ↦ (hk k).2.2) hu hfl hR ?_
    (v := fun z ↦ v (positiveEndChart r z)) ?_ ?_ hgx
  -- Read through the identity, the readings are `uₖ ∘ φ'_r` and the limit is `v ∘ φ'_r`.
  · simpa only [hid, comp_id] using hE
  · simpa only [realChart_zero_add_one_mul] using hv
  · simpa only [realChart_zero_add_one_mul] using hg

/-- **The last level along a free end of the receiving pair of pants ends at the end orbit of the
solutions.** Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_plumbedPerturbation`, let the loops
`t ↦ uₖ(φ'_r(s, t))` of every solution converge uniformly to `e ∘ x` as `s → ∞`. Let `Rₖ → ∞`, and
suppose that no energy is lost beyond the heights `Rₖ`: for every `δ > 0` there is `ρ` such that
the energy of `uₖ ∘ φ'_r` over `(Rₖ + ρ, ∞) × [0, 1]` is eventually less than `δ`. If
`e(uₖ(φ'_r(s + Rₖ, t))) → e(g(s, t))` for all large `s` and `t ∈ [0, 1]`, then the loops of the
level `g` converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q)
    (hH : Periodic (Hb r) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    (hJr : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jr) (univ ×ˢ (extChartAt I α).target))
    (hJrt : ∀ t x, (hω.symplecticFormAt x).Tames (Jr t x)) (hJrp : Periodic Jr 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 ≤ L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart r (s, t)) x = Jr t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn
      (fun s t ↦ e (u k (positiveEndChart r (s, t)))) (fun t ↦ e (x t)) atTop (Icc 0 1))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb r w.2)
        (u k ∘ positiveEndChart r) z) < ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart r (s + R k, t)))) atTop (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  have hid : (realChart fun w : ℂ ↦ 0 + 1 * w) = id := funext realChart_zero_add_one_mul
  -- Beyond `max T₀ 2` the free end `r`, read through the identity `w ↦ 0 + 1 w`, carries the end
  -- data `Hb r (t) dt` and `J_r(t)`, and lies in the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_zero_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hrq (hL k) (hJe k)
  refine tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_realChart_add_mul_positiveEndChart
    (q := r) (Jq := Jr) hω hH hHs hJr hJrt hJrp he he_inj hde hnd (c := fun _ ↦ 0) (a := fun _ ↦ 1)
    (K := fun k ↦ plumbedPerturbation Ha Hb q (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ isOpen_plumbedSphere q (L k)) (fun k ↦ (hk k).2.2) hu hfl ?_ hR ?_ ?_
  -- Read through the identity, the readings are `uₖ ∘ φ'_r`.
  · simpa only [realChart_zero_add_one_mul] using hux
  · simpa only [hid, comp_id] using hE
  · simpa only [realChart_zero_add_one_mul] using hg

/-- **Without breaking along a free end of the receiving pair of pants, the limit keeps the end
orbit.** Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_plumbedPerturbation`, let the loops
`t ↦ uₖ(φ'_r(s, t))` of every solution converge uniformly to `e ∘ x` as `s → ∞`. Suppose that no
energy is lost along the end: for every `δ > 0` there is `ρ` such that the energy of `uₖ ∘ φ'_r`
over `(ρ, ∞) × [0, 1]` is eventually less than `δ`. If `e(uₖ(φ'_r(s, t))) → e(v(φ'_r(s, t)))` for
all large `s` and `t ∈ [0, 1]`, then the loops of `v` along the end converge uniformly to `e ∘ x`
as `s → ∞`. -/
theorem tendstoUniformlyOn_positiveEndChart_plumbedPerturbation_of_forall_tendstoUniformlyOn
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q)
    (hH : Periodic (Hb r) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    (hJr : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jr) (univ ×ˢ (extChartAt I α).target))
    (hJrt : ∀ t x, (hω.symplecticFormAt x).Tames (Jr t x)) (hJrp : Periodic Jr 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 ≤ L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart r (s, t)) x = Jr t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn
      (fun s t ↦ e (u k (positiveEndChart r (s, t)))) (fun t ↦ e (x t)) atTop (Icc 0 1))
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb r w.2)
        (u k ∘ positiveEndChart r) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart r (s, t)))) atTop
        (𝓝 (e (v (positiveEndChart r (s, t)))))) :
    TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart r (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
  have hid : (realChart fun w : ℂ ↦ 0 + 1 * w) = id := funext realChart_zero_add_one_mul
  -- Beyond `max T₀ 2` the free end `r`, read through the identity `w ↦ 0 + 1 w`, carries the end
  -- data `Hb r (t) dt` and `J_r(t)`, and lies in the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_zero_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hrq (hL k) (hJe k)
  refine tendstoUniformlyOn_realChart_add_mul_positiveEndChart_of_forall_tendstoUniformlyOn
    (q := r) (Jq := Jr) hω hH hHs hJr hJrt hJrp he he_inj hde hnd (c := fun _ ↦ 0) (a := fun _ ↦ 1)
    (K := fun k ↦ plumbedPerturbation Ha Hb q (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ isOpen_plumbedSphere q (L k)) (fun k ↦ (hk k).2.2) hu hfl ?_ ?_
    (v := fun z ↦ v (positiveEndChart r z)) ?_
  -- Read through the identity, the readings are `uₖ ∘ φ'_r` and the limit is `v ∘ φ'_r`.
  · simpa only [realChart_zero_add_one_mul] using hux
  · simpa only [hid, comp_id] using hE
  · simpa only [realChart_zero_add_one_mul] using hv

/-! ### The inputs of the inserted pair of pants -/

/-- **The first level along an input of the inserted pair of pants starts at the end orbit of the
limit.** Let `ω` be a nondegenerate two-form on a closed manifold `M`. Plumb the output end of a
pair of pants with Hamiltonians `Ha` into the input end `q ≠ ∞` of a pair of pants with
Hamiltonians `Hb`, and let `p ≠ ∞` be an input of the inserted pair of pants, with `Ha p` of
period one and `C³` and every one-periodic orbit of `Ha p` nondegenerate. Let `J_p(t)` be
structures on the tangent spaces of `M`, of period one, tamed by `ω` and `C²` in the charts of `M`,
and `e : M → F` an injective `C¹` map with injective differential into a finite-dimensional normed
space.

Let `uₖ` be `C³` solutions on the plumbed spheres `Σ_{Lₖ} = ℂ ∖ {0, 1, ψ_{Lₖ}(1)}`, `Lₖ > 0`, of
the Floer equation of the plumbed perturbation for structures `Jₖ` equal to `J_p(t)` beyond the
height `T₀` in the chart `ψ_{Lₖ} ∘ φ'_p`, and write `wₖ = uₖ ∘ ψ_{Lₖ} ∘ φ'_p` for the readings of
the input. No bound on the energy of the `uₖ` is assumed. Let `Rₖ → ∞`, and suppose that no energy
is lost along the necks between the heights `ρ` and `Rₖ - ρ` of the input: for every `δ > 0` there
is `ρ` such that the energy of `wₖ` for the datum `Ha p (t) dt` over `(ρ, Rₖ - ρ) × [0, 1]` is
eventually less than `δ`. Let `e(wₖ(s, t)) → e(v(s, t))` for all large `s`, and
`e(wₖ(s + Rₖ, t)) → e(g(s, t))` for all `s` close enough to `-∞`, for `t ∈ [0, 1]`. If the loops of
`v` converge uniformly to `e ∘ x` as `s → ∞`, then the loops of the level `g` converge uniformly to
`e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {p : Puncture} (hp : p ≠ inf)
    (hH : Periodic (Ha p) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha p)))
    (hJp : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jp) (univ ×ˢ (extChartAt I α).target))
    (hJpt : ∀ t x, (hω.symplecticFormAt x).Tames (Jp t x)) (hJpp : Periodic Jp 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 < L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s →
      J k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t))) x = Jp t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2)
        ((u k ∘ realChart (q.plumbingMap (L k))) ∘ positiveEndChart p) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t)))))
        atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (q.plumbingMap (L k))
        (positiveEndChart p (s + R k, t))))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hvx : TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  -- Beyond `max T₀ 2` the input `p`, read through the plumbing maps `w ↦ c_q + f_{Lₖ} w`, carries
  -- the end data `Ha p (t) dt` and `J_p(t)`, and lies in the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_endCenter_add_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hp (hL k) (hJe k)
  have hψ (L : ℝ) : (fun w ↦ q.endCenter + q.plumbingFactor L * w) = q.plumbingMap L :=
    funext fun w ↦ (plumbingMap_apply q L w).symm
  refine tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_add_mul_positiveEndChart
    (q := p) (Jq := Jp) hω hH hHs hJp hJpt hJpp he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)] using hnd)
    (c := fun _ ↦ q.endCenter) (a := fun k ↦ q.plumbingFactor (L k))
    (K := fun k ↦ plumbedPerturbation Ha Hb q (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (fun k ↦ q.plumbingFactor_ne_zero (L k)) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ isOpen_plumbedSphere q (L k)) (fun k ↦ (hk k).2.2) hu hfl hR ?_ ?_ ?_ hvx
  -- In the coordinates of the plumbing maps, the readings are `uₖ ∘ ψ_{Lₖ} ∘ φ'_p`.
  · simpa only [hψ, positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)] using hE
  · simpa only [hψ] using hv
  · simpa only [hψ] using hg

/-- **The limit along an input of the inserted pair of pants ends at the start of the first
level.** Under the hypotheses of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation`, if the
loops of the level `g` converge uniformly to `e ∘ x` as `s → -∞`, then the loops of the limit `v`
of the readings `uₖ ∘ ψ_{Lₖ} ∘ φ'_p` converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation_of_tendstoUniformlyOn_atBot
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {p : Puncture} (hp : p ≠ inf)
    (hH : Periodic (Ha p) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha p)))
    (hJp : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jp) (univ ×ˢ (extChartAt I α).target))
    (hJpt : ∀ t x, (hω.symplecticFormAt x).Tames (Jp t x)) (hJpp : Periodic Jp 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 < L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s →
      J k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t))) x = Jp t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2)
        ((u k ∘ realChart (q.plumbingMap (L k))) ∘ positiveEndChart p) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t)))))
        atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (q.plumbingMap (L k))
        (positiveEndChart p (s + R k, t))))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  -- Beyond `max T₀ 2` the input `p`, read through the plumbing maps `w ↦ c_q + f_{Lₖ} w`, carries
  -- the end data `Ha p (t) dt` and `J_p(t)`, and lies in the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_endCenter_add_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hp (hL k) (hJe k)
  have hψ (L : ℝ) : (fun w ↦ q.endCenter + q.plumbingFactor L * w) = q.plumbingMap L :=
    funext fun w ↦ (plumbingMap_apply q L w).symm
  refine tendstoUniformlyOn_realChart_add_mul_positiveEndChart_of_tendstoUniformlyOn_atBot
    (q := p) (Jq := Jp) hω hH hHs hJp hJpt hJpp he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)] using hnd)
    (c := fun _ ↦ q.endCenter) (a := fun k ↦ q.plumbingFactor (L k))
    (K := fun k ↦ plumbedPerturbation Ha Hb q (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (fun k ↦ q.plumbingFactor_ne_zero (L k)) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ isOpen_plumbedSphere q (L k)) (fun k ↦ (hk k).2.2) hu hfl hR ?_ ?_ ?_ hgx
  -- In the coordinates of the plumbing maps, the readings are `uₖ ∘ ψ_{Lₖ} ∘ φ'_p`.
  · simpa only [hψ, positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)] using hE
  · simpa only [hψ] using hv
  · simpa only [hψ] using hg

/-- **The last level along an input of the inserted pair of pants ends at the end orbit of the
solutions.** Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation`, let the
loops `t ↦ uₖ(ψ_{Lₖ}(φ'_p(s, t)))` of every solution converge uniformly to `e ∘ x` as `s → ∞`. Let
`Rₖ → ∞`, and suppose that no energy is lost beyond the heights `Rₖ`: for every `δ > 0` there is
`ρ` such that the energy of `uₖ ∘ ψ_{Lₖ} ∘ φ'_p` over `(Rₖ + ρ, ∞) × [0, 1]` is eventually less
than `δ`. If `e(uₖ(ψ_{Lₖ}(φ'_p(s + Rₖ, t)))) → e(g(s, t))` for all large `s` and `t ∈ [0, 1]`, then
the loops of the level `g` converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem
    tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {p : Puncture} (hp : p ≠ inf)
    (hH : Periodic (Ha p) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha p)))
    (hJp : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jp) (univ ×ˢ (extChartAt I α).target))
    (hJpt : ∀ t x, (hω.symplecticFormAt x).Tames (Jp t x)) (hJpp : Periodic Jp 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 < L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s →
      J k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t))) x = Jp t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn
      (fun s t ↦ e (u k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t)))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2)
        ((u k ∘ realChart (q.plumbingMap (L k))) ∘ positiveEndChart p) z) < ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (q.plumbingMap (L k))
        (positiveEndChart p (s + R k, t))))) atTop (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  -- Beyond `max T₀ 2` the input `p`, read through the plumbing maps `w ↦ c_q + f_{Lₖ} w`, carries
  -- the end data `Ha p (t) dt` and `J_p(t)`, and lies in the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_endCenter_add_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hp (hL k) (hJe k)
  have hψ (L : ℝ) : (fun w ↦ q.endCenter + q.plumbingFactor L * w) = q.plumbingMap L :=
    funext fun w ↦ (plumbingMap_apply q L w).symm
  refine tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_realChart_add_mul_positiveEndChart
    (q := p) (Jq := Jp) hω hH hHs hJp hJpt hJpp he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)] using hnd)
    (c := fun _ ↦ q.endCenter) (a := fun k ↦ q.plumbingFactor (L k))
    (K := fun k ↦ plumbedPerturbation Ha Hb q (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (fun k ↦ q.plumbingFactor_ne_zero (L k)) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ isOpen_plumbedSphere q (L k)) (fun k ↦ (hk k).2.2) hu hfl ?_ hR ?_ ?_
  -- In the coordinates of the plumbing maps, the readings are `uₖ ∘ ψ_{Lₖ} ∘ φ'_p`.
  · simpa only [hψ] using hux
  · simpa only [hψ, positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)] using hE
  · simpa only [hψ] using hg

/-- **Without breaking along an input of the inserted pair of pants, the limit keeps the end
orbit.** Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation`, let the
loops `t ↦ uₖ(ψ_{Lₖ}(φ'_p(s, t)))` of every solution converge uniformly to `e ∘ x` as `s → ∞`.
Suppose that no energy is lost along the input: for every `δ > 0` there is `ρ` such that the energy
of `uₖ ∘ ψ_{Lₖ} ∘ φ'_p` over `(ρ, ∞) × [0, 1]` is eventually less than `δ`. If
`e(uₖ(ψ_{Lₖ}(φ'_p(s, t)))) → e(v(s, t))` for all large `s` and `t ∈ [0, 1]`, then the loops of `v`
converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation_of_forall_tendstoUniformlyOn
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {p : Puncture} (hp : p ≠ inf)
    (hH : Periodic (Ha p) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha p)))
    (hJp : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jp) (univ ×ˢ (extChartAt I α).target))
    (hJpt : ∀ t x, (hω.symplecticFormAt x).Tames (Jp t x)) (hJpp : Periodic Jp 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 < L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s →
      J k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t))) x = Jp t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn
      (fun s t ↦ e (u k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t)))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2)
        ((u k ∘ realChart (q.plumbingMap (L k))) ∘ positiveEndChart p) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t)))))
        atTop (𝓝 (e (v (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  -- Beyond `max T₀ 2` the input `p`, read through the plumbing maps `w ↦ c_q + f_{Lₖ} w`, carries
  -- the end data `Ha p (t) dt` and `J_p(t)`, and lies in the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_endCenter_add_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hp (hL k) (hJe k)
  have hψ (L : ℝ) : (fun w ↦ q.endCenter + q.plumbingFactor L * w) = q.plumbingMap L :=
    funext fun w ↦ (plumbingMap_apply q L w).symm
  refine tendstoUniformlyOn_realChart_add_mul_positiveEndChart_of_forall_tendstoUniformlyOn
    (q := p) (Jq := Jp) hω hH hHs hJp hJpt hJpp he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)] using hnd)
    (c := fun _ ↦ q.endCenter) (a := fun k ↦ q.plumbingFactor (L k))
    (K := fun k ↦ plumbedPerturbation Ha Hb q (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (fun k ↦ q.plumbingFactor_ne_zero (L k)) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ isOpen_plumbedSphere q (L k)) (fun k ↦ (hk k).2.2) hu hfl ?_ ?_ ?_
  -- In the coordinates of the plumbing maps, the readings are `uₖ ∘ ψ_{Lₖ} ∘ φ'_p`.
  · simpa only [hψ] using hux
  · simpa only [hψ, positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)] using hE
  · simpa only [hψ] using hv

end TauCeti.SmoothTwoForm.IsNondegenerate
