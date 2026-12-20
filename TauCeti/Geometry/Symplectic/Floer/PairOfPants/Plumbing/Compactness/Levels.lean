/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Breaking

/-!
# The chains of levels breaking off along the free ends of plumbed four-punctured spheres

Plumb the output end at `∞` of a pair of pants `S'`, with Hamiltonians `Ha`, into the input end
`q ≠ ∞` of a pair of pants `S`, with Hamiltonians `Hb q = Ha ∞`, along a neck of length `L`. The
result is the four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ_L(1)}`, for the plumbing map
`ψ_L = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`, `ψ_L(w) = c_q + f_L w`, with the
plumbed perturbation `TauCeti.Floer.plumbedPerturbation`. As `L → ∞` these domains break into the
two pairs of pants: this is the broken-product end of the one-parameter family of four-punctured
spheres behind the associativity of the pair-of-pants product. Solutions `uₖ` on `Σ_{Lₖ}` of
bounded energy lose energy along a free end of `Σ_{Lₖ}` when a chain of Floer cylinders breaks off
there. The free ends are the ends `r ≠ q` of the receiving pair of pants `S` and the inputs
`p ≠ ∞` of the inserted pair of pants `S'`, at the points `ψ_L(0) = c_q` and `ψ_L(1)`. The first
broken level along each of them is found in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Breaking`. This file selects
the heights of all levels along a free end, at which the energy concentrates: every window there
carries energy at least a fixed `δ > 0`, while every window far out along the end and away from
all heights carries energy less than `δ`. It shows that along a subsequence the translated ends
converge to the whole chain, joined at orbits, from the end orbit of any limit of the ends to the
common end orbit of the solutions, sphere bubbles being allowed. The chain is found along a
subsequence `φ` and persists along `φ ∘ ψ` for every further subsequence `ψ`, at the heights
`σ i (ψ n)`, so one subsequence carries the chains along all four free ends at once.

* **The free ends of the receiving pair of pants.** Read through the identity `w ↦ 0 + 1 w`, the
  plumbed perturbation is `Hb r (t) dt` beyond the height `2` of an end `r ≠ q`, for every
  `L ≥ 0`, and the part `s > 0` of the end lies in `Σ_L`
  (`plumbedPerturbation_zero_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem`, in
  the namespace `TauCeti.Floer`).
  So the chain of levels along ends read through affine maps
  (`exists_pos_forall_exists_strictMono_forall_levels_realChart_add_mul_positiveEndChart`) applies
  to the solutions on `Σ_{Lₖ}`, with the data `H'_r(t) dt` of the positive end chart `φ'_r`
  (`exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart_plumbedPerturbation`).
* **The inputs of the inserted pair of pants.** Read through the plumbing map `ψ_L`, the plumbed
  perturbation is `Ha p (t) dt` beyond the height `2` of an input `p ≠ ∞`, for every `L > 0`, and
  `ψ_L` carries the part `s > 0` of the end into `Σ_L`
  (`plumbedPerturbation_endCenter_add_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem`, in
  the namespace `TauCeti.Floer`).
  These ends move with `Lₖ` and shrink with the plumbing factor `f_{Lₖ}`, but read through `ψ_{Lₖ}`
  the data do not move, so the same theorem applies
  (`exists_pos_forall_exists_strictMono_forall_levels_realChart_plumbingMap_plumbedPerturbation`).
* **All four free ends.** A chain along each free end is found along a subsequence of any given
  subsequence, and persists along all further subsequences, so extracting along the free ends in
  turn gives one subsequence carrying the chains along both free ends of the receiving pair of
  pants, for any inserted Hamiltonians `Ha` and neck lengths `Lₖ ≥ 0`
  (`exists_pos_forall_exists_strictMono_forall_forall_levels_positiveEndChart_plumbedPerturbation`),
  and then one carrying all four chains, each with the constants of its end
  (`exists_pos_forall_exists_strictMono_forall_levels_plumbedPerturbation`).

In each case the constants `δ`, `ℓ` and `κ` depend only on the end data, not on the neck lengths,
the solutions or the height beyond which the structures are cylindrical. The chain of levels along
the neck between the two pieces is
`exists_pos_forall_exists_strictMono_levels_plumbedPerturbation_neck`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`.
The comparison of the chains along the free ends with the limits of the solutions on the two
pieces, whose end orbits start the chains
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.LimitOrbit`), the sphere
bubbles at the bubbling points and the energy accounting between the levels are not treated here:
the theorems bound single windows by the fixed threshold `δ`, and do not show that the total energy
between the heights vanishes in the limit.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart_plumbedPerturbation`: the
  chain of levels along a free end of the receiving pair of pants.
* `exists_pos_forall_exists_strictMono_forall_levels_realChart_plumbingMap_plumbedPerturbation`:
  the chain of levels along an input of the inserted pair of pants.
* `exists_pos_forall_exists_strictMono_forall_forall_levels_positiveEndChart_plumbedPerturbation`:
  the chains of levels along both free ends of the receiving pair of pants, along one subsequence.
* `exists_pos_forall_exists_strictMono_forall_levels_plumbedPerturbation`: the chains of levels
  along all four free ends, along one subsequence.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {q : Puncture}
  {Ha Hb : Puncture → ℝ → M → ℝ} {e : M → F}

/-! ### A free end of the receiving pair of pants -/

/-- **Solutions on plumbed four-punctured spheres converge to a chain of levels along a free end of
the receiving pair of pants.** Let `ω` be a nondegenerate two-form on a closed manifold `M`. Plumb
the output end of a pair of pants with Hamiltonians `Ha` into the input end `q ≠ ∞` of a pair of
pants with Hamiltonians `Hb`, and let `r ≠ q` be one of the other ends of the receiving pair of
pants, with `Hb r` of period one and `C⁴`, and every one-periodic orbit of the Hamiltonian `H'_r`
of the positive end chart `φ'_r` nondegenerate. Let `J'_r(t)` be structures on the tangent spaces of
`M`, of period one, tamed by `ω` and `C³` in the charts of `M`, and let `e : M → F` be an injective
`C¹` map with injective differential into a finite-dimensional normed space. Then there are
`δ > 0`, `ℓ > 0` and `κ > 0` with the following property.

Let `uₖ` be smooth solutions on the plumbed spheres `Σ_{Lₖ} = ℂ ∖ {0, 1, ψ_{Lₖ}(1)}`, `Lₖ ≥ 0`, of
the Floer equation of the plumbed perturbation for structures `Jₖ` equal to `J'_r(t)` beyond the
height `T₀` in `φ'_r`, with energy at most `E₀ ≥ 0`, and let every `e(uₖ(φ'_r(s, 0)))` converge to
`e(x₁(0))` as `s → ∞`, for a one-periodic orbit `x₁` of `H'_r`. Then there is a subsequence `φ`
such that along `φ ∘ ψ`, for every further subsequence `ψ` (written `φ` below), there are heights
`σ i n`, `i < m`, such that:

* the heights drift apart, `σ j n - σ i n → ∞` for `i < j`, and escape along the end, `σ i n → ∞`,
  all of them above `max T₀ 2 + 1`;
* every window `(σ i n, σ i n + ℓ)` of `u_(φ n) ∘ φ'_r` carries energy at least `δ` for the datum
  `H'_r(t) dt`, and for some `D` every window `(s, s + ℓ)` with `s ≥ max T₀ 2 + 1 + D` and `s` more
  than `D` from every height carries energy less than `δ`;

and there are one-periodic orbits `γ 0, γ 1, …, γ m = x₁` of `H'_r`, finite sets `Z i` of the strip
`ℝ × [0, 1)` with `#(Z i) * κ ≤ E₀`, and levels `v i` of period one in `t` such that, writing `G i`
for the complement of the translates `Z i + (0, n)`:

* `v i` is `C¹` on `G i` and solves there the Floer equation of `H'_r(t) dt` and `J'_r(t)`;
* the translated ends `z ↦ u_(φ n)(φ'_r(z + (σ i n, 0)))` converge to `v i` on `G i`, locally
  uniformly after applying `e`;
* the energy density of `v i` is integrable over the strip, with energy at most `E₀`;
* the loops `t ↦ v i (s, t)` converge to `γ i` as `s → -∞` and to `γ (i + 1)` as `s → ∞`,
  pointwise in `M` and uniformly after applying `e`;
* the chain starts at the end orbit of any limit of the ends: along every further subsequence `χ`,
  if `e(u_(φ (χ n))(φ'_r(s, 0)))` converges to `e(g(s, 0))` for all large `s`, and `e(g(s, 0))`
  converges to `e(x(0))` as `s → ∞` for a one-periodic orbit `x` of `H'_r`, then `γ 0 = x`.

With no heights, `γ 0 = x₁`. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q)
    (hH : Periodic (Hb r) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r)))
    {Jr : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJr : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jr) (univ ×ˢ (extChartAt I α).target))
    (hJrt : ∀ t x, (hω.symplecticFormAt x).Tames (Jr t x)) (hJrp : Periodic Jr 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 0 ≤ L k) →
      (∀ k s t x, T₀ ≤ s → J k (positiveEndChart r (s, t)) x = Jr t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x₁ : ℝ → M⦄,
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (positiveEndChart r (s, 0)))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian Hb r w.2) (u (φ (ψ n)) ∘ positiveEndChart r) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb r w.2) (u (φ (ψ n)) ∘ positiveEndChart r) z) <
            ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (positiveEndChart r (z + (σ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jr y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb r w.2)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb r w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb r w.2) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (positiveEndChart r (s, 0))))
              atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄,
            x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t))
              1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  -- The chain of levels along the end `r` read through the identity `w ↦ 0 + 1 w`.
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, h⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_realChart_add_mul_positiveEndChart
      (H := Hb) (q := r) hH hHs hJr hJrt hJrp he he_inj hde hnd
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun T₀ L u J E₀ hL hJe hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `Hb r (t) dt`, the structures are those of the end, and the
  -- end lies in the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_zero_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hrq (hL k) (hJe k)
  have h' := h (T := max T₀ 2) (c := fun _ ↦ 0) (a := fun _ ↦ 1)
    (K := fun k ↦ plumbedPerturbation Ha Hb q (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) (fun _ ↦ one_ne_zero)
    (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1) (fun k ↦ isOpen_plumbedSphere q (L k))
    (fun k ↦ (hk k).2.2) hu hfl hE0 (fun k ↦ (setLIntegral_le_lintegral _ _).trans (hE k)) hx₁
    (by simpa only [TauCeti.Complex.realChart_zero_add_one_mul] using hux₁)
  simpa only [TauCeti.Complex.realChart_zero_add_one_mul_eq_id, Function.comp_id,
    TauCeti.Complex.realChart_zero_add_one_mul] using h'

/-! ### An input of the inserted pair of pants -/

/-- **Solutions on plumbed four-punctured spheres converge to a chain of levels along an input of
the inserted pair of pants.** Let `ω` be a nondegenerate two-form on a closed manifold `M`. Plumb
the output end of a pair of pants with Hamiltonians `Ha` into the input end `q ≠ ∞` of a pair of
pants with Hamiltonians `Hb`, and let `p ≠ ∞` be an input of the inserted pair of pants, with
`Ha p` of period one and `C⁴` and every one-periodic orbit of `Ha p` nondegenerate. Let `J_p(t)` be
structures on the tangent spaces of `M`, of period one, tamed by `ω` and `C³` in the charts of `M`,
and let `e : M → F` be an injective `C¹` map with injective differential into a finite-dimensional
normed space. Then there are `δ > 0`, `ℓ > 0` and `κ > 0` with the following property.

Let `uₖ` be smooth solutions on the plumbed spheres `Σ_{Lₖ}`, `Lₖ > 0`, of the Floer equation of
the plumbed perturbation for structures `Jₖ` equal to `J_p(t)` beyond the height `T₀` in the chart
`ψ_{Lₖ} ∘ φ'_p`, with energy at most `E₀ ≥ 0`, and let every `e(uₖ(ψ_{Lₖ}(φ'_p(s, 0))))` converge
to `e(x₁(0))` as `s → ∞`, for a one-periodic orbit `x₁` of `Ha p`. Then there is a subsequence `φ`
such that along `φ ∘ ψ`, for every further subsequence `ψ` (written `φ` below), there are heights
`σ i n`, `i < m`, such that:

* the heights drift apart, `σ j n - σ i n → ∞` for `i < j`, and escape along the end, `σ i n → ∞`,
  all of them above `max T₀ 2 + 1`;
* every window `(σ i n, σ i n + ℓ)` of `u_(φ n) ∘ ψ_(L_(φ n)) ∘ φ'_p` carries energy at least `δ`
  for the datum `Ha p (t) dt`, and for some `D` every window `(s, s + ℓ)` with
  `s ≥ max T₀ 2 + 1 + D` and `s` more than `D` from every height carries energy less than `δ`;

and there are one-periodic orbits `γ 0, γ 1, …, γ m = x₁` of `Ha p`, finite sets `Z i` of the strip
`ℝ × [0, 1)` with `#(Z i) * κ ≤ E₀`, and levels `v i` of period one in `t` such that, writing `G i`
for the complement of the translates `Z i + (0, n)`:

* `v i` is `C¹` on `G i` and solves there the Floer equation of `Ha p (t) dt` and `J_p(t)`;
* the translated ends `z ↦ u_(φ n)(ψ_(L_(φ n))(φ'_p(z + (σ i n, 0))))` converge to `v i` on `G i`,
  locally uniformly after applying `e`;
* the energy density of `v i` is integrable over the strip, with energy at most `E₀`;
* the loops `t ↦ v i (s, t)` converge to `γ i` as `s → -∞` and to `γ (i + 1)` as `s → ∞`,
  pointwise in `M` and uniformly after applying `e`;
* the chain starts at the end orbit of any limit of the ends: along every further subsequence `χ`,
  if `e(u_(φ (χ n))(ψ_(L_(φ (χ n)))(φ'_p(s, 0))))` converges to `e(g(s, 0))` for all large `s`, and
  `e(g(s, 0))` converges to `e(x(0))` as `s → ∞` for a one-periodic orbit `x` of `Ha p`, then
  `γ 0 = x`.

With no heights, `γ 0 = x₁`. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_realChart_plumbingMap_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {p : Puncture} (hp : p ≠ inf)
    (hH : Periodic (Ha p) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Ha p)))
    {Jp : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJp : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jp) (univ ×ˢ (extChartAt I α).target))
    (hJpt : ∀ t x, (hω.symplecticFormAt x).Tames (Jp t x)) (hJpp : Periodic Jp 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 0 < L k) →
      (∀ k s t x, T₀ ≤ s →
        J k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t))) x = Jp t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (realChart (q.plumbingMap (L k))
        (positiveEndChart p (s, 0))))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2)
            ((u (φ (ψ n)) ∘ realChart (q.plumbingMap (L (φ (ψ n))))) ∘ positiveEndChart p) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2)
              ((u (φ (ψ n)) ∘ realChart (q.plumbingMap (L (φ (ψ n))))) ∘ positiveEndChart p)
                z) <
            ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (realChart (q.plumbingMap (L (φ (ψ n))))
                (positiveEndChart p (z + (σ i n, 0))))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jp y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ Ha p w.2) (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2) (v i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n)))
              (realChart (q.plumbingMap (L (φ (ψ (χ n))))) (positiveEndChart p (s, 0)))))
              atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  -- The input `p` has `p.endSign = 1`, so the Hamiltonian of its positive end chart is `Ha p`.
  have hHe : positiveEndHamiltonian Ha p = Ha p :=
    positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)
  -- The chain of levels along the input `p` read through the plumbing maps `w ↦ c_q + f_{Lₖ} w`.
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, h⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_realChart_add_mul_positiveEndChart
      (H := Ha) (q := p) hH hHs hJp hJpt hJpp he he_inj hde (by rwa [hHe])
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun T₀ L u J E₀ hL hJe hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `Ha p (t) dt` read through the plumbing maps, the structures
  -- are those of the end, and the plumbing maps carry the end into the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_endCenter_add_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hp (hL k) (hJe k)
  have h' := h (T := max T₀ 2) (c := fun _ ↦ q.endCenter) (a := fun k ↦ q.plumbingFactor (L k))
    (K := fun k ↦ plumbedPerturbation Ha Hb q (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (fun k ↦ q.plumbingFactor_ne_zero (L k)) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ isOpen_plumbedSphere q (L k)) (fun k ↦ (hk k).2.2) hu hfl hE0
    (fun k ↦ (setLIntegral_le_lintegral _ _).trans (hE k)) (by rwa [hHe])
    (by simpa only [← plumbingMap_eq_endCenter_add_mul] using hux₁)
  simpa only [← plumbingMap_eq_endCenter_add_mul, hHe] using h'

/-! ### All four free ends along one subsequence -/

section Assembly

variable {Jb : {r : Puncture // r ≠ q} → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Ja : {p : Puncture // p ≠ inf} → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Solutions on plumbed four-punctured spheres converge to chains of levels along both free ends
of the receiving pair of pants at once.** Let `ω` be a nondegenerate two-form on a closed manifold
`M`. Plumb the output end of a pair of pants with Hamiltonians `Ha` into the input end `q ≠ ∞` of a
pair of pants with Hamiltonians `Hb`. Let the Hamiltonians `Hb r` of the free ends `r ≠ q` of the
receiving pair of pants be `C⁴` and of period one, with every one-periodic orbit of every `H'_r`,
the Hamiltonian of `Hb r` in the positive end chart `φ'_r`, nondegenerate, let the end structures
`J'_r(t)` be of period one, tamed by `ω` and `C³` in the charts of `M`, and let `e : M → F` be an
injective `C¹` map with injective differential into a finite-dimensional normed space. Then there
are constants `δ_r, ℓ_r, κ_r > 0` for each free end `r`, depending only on the data of that end,
with the following property.

Let `uₖ` be smooth solutions on the plumbed spheres `Σ_{Lₖ}`, `Lₖ ≥ 0`, of the Floer equation of
the plumbed perturbation for structures `Jₖ` equal to `J'_r(t)` beyond the height `T₀` in `φ'_r`
for every free end `r`, with energy at most `E₀ ≥ 0`, and let every `e(uₖ(φ'_r(s, 0)))` converge to
`e(x_r(0))` as `s → ∞`, for one-periodic orbits `x_r` of `H'_r`. Then there is one subsequence `φ`
such that along `φ ∘ ψ`, for every further subsequence `ψ`, the conclusion of
`exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart_plumbedPerturbation` holds at
every free end `r` with the constants of that end. Nothing here depends on the Hamiltonians `Ha`
of the inserted pair of pants, and the neck lengths need not be positive. -/
theorem
    exists_pos_forall_exists_strictMono_forall_forall_levels_positiveEndChart_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r : {r // r ≠ q}, Periodic (Hb r) 1)
    (hHbs : ∀ r : {r // r ≠ q}, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r)))
    (hJb : ∀ r α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (Jb r))
      (univ ×ˢ (extChartAt I α).target))
    (hJbt : ∀ r t x, (hω.symplecticFormAt x).Tames (Jb r t x)) (hJbp : ∀ r, Periodic (Jb r) 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hndb : ∀ r : {r // r ≠ q}, ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 0 1) (x 0)) :
    ∃ δ ℓ κ : {r : Puncture // r ≠ q} → ℝ, (∀ r, 0 < δ r ∧ 0 < ℓ r ∧ 0 < κ r) ∧
      ∀ ⦃T₀ : ℝ⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 0 ≤ L k) →
      (∀ (r : {r // r ≠ q}) k s t x, T₀ ≤ s → J k (positiveEndChart r (s, t)) x = Jb r t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x : {r : Puncture // r ≠ q} → ℝ → M⦄,
      (∀ r : {r // r ≠ q}, x r ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1) →
      (∀ (r : {r // r ≠ q}) k,
        Tendsto (fun s ↦ e (u k (positiveEndChart r (s, 0)))) atTop (𝓝 (e (x r 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ (r : {r // r ≠ q}) ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
       (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
       (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
       (∀ i n, ENNReal.ofReal (δ r) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ r) ×ˢ Icc 0 1,
         ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
           (fun w ↦ positiveEndHamiltonian Hb r w.2) (u (φ (ψ n)) ∘ positiveEndChart r) z)) ∧
       (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
         ∫⁻ z in Ioo s (s + ℓ r) ×ˢ Icc 0 1,
           ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
             (fun w ↦ positiveEndHamiltonian Hb r w.2) (u (φ (ψ n)) ∘ positiveEndChart r) z) <
           ENNReal.ofReal (δ r)) ∧
       ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
         γ (Fin.last m) = x r ∧
         (∀ j, γ j ∈ periodicSolutions
           (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1) ∧
         (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ r ≤ E₀ ∧
           ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
           (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
           TendstoLocallyUniformlyOn
             (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (positiveEndChart r (z + (σ i n, 0)))) (e ∘ v i)
             atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
           (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
             IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jb r y.2 (v i y))
               (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb r w.2)
                 (v i) y).toLinearMap) ∧
           IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
             (fun w ↦ positiveEndHamiltonian Hb r w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
           ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
             (fun w ↦ positiveEndHamiltonian Hb r w.2) (v i) y ≤ E₀ ∧
           TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
           (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
           TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
           ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
         ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
           (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (positiveEndChart r (s, 0))))
             atTop (𝓝 (e (g (s, 0))))) →
           ∀ ⦃y : ℝ → M⦄,
           y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t))
             1 →
           Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ 0 = y := by
  choose δ hδ ℓ hℓ κ hκ hrec using fun r : {r // r ≠ q} ↦
    hω.exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart_plumbedPerturbation
      (Ha := Ha) hq r.property (hHb r) (hHbs r) (hJb r) (hJbt r) (hJbp r) he he_inj hde (hndb r)
  refine ⟨δ, ℓ, κ, fun r ↦ ⟨hδ r, hℓ r, hκ r⟩, fun T₀ L u J E₀ hL hJe hu hfl hE0 hE x hx hux ↦ ?_⟩
  -- Along a subsequence `θ`, each free end has a chain of levels along a further subsequence,
  -- which persists along every subsequence of that one.
  have hstep (r : {r // r ≠ q}) (θ : ℕ → ℕ) := hrec r (L := fun k ↦ L (θ k))
    (u := fun k ↦ u (θ k)) (J := fun k ↦ J (θ k)) (fun k ↦ hL (θ k)) (fun k ↦ hJe r (θ k))
    (fun k ↦ hu (θ k)) (fun k ↦ hfl (θ k)) hE0 (fun k ↦ hE (θ k)) (hx r) fun k ↦ hux r (θ k)
  -- The receiving pair of pants has two free ends.
  obtain ⟨r₁, r₂, hr⟩ : ∃ r₁ r₂ : {r : Puncture // r ≠ q}, ∀ r, r = r₁ ∨ r = r₂ := by
    cases q
    · exact ⟨⟨one, by decide⟩, ⟨inf, by decide⟩, fun ⟨r, hr⟩ ↦ by
        cases r <;> first | exact (hr rfl).elim | simp⟩
    · exact ⟨⟨zero, by decide⟩, ⟨inf, by decide⟩, fun ⟨r, hr⟩ ↦ by
        cases r <;> first | exact (hr rfl).elim | simp⟩
    · exact absurd rfl hq
  -- Extract along the two free ends in turn; each chain holds along every further subsequence.
  obtain ⟨φ₁, hφ₁, h₁⟩ := hstep r₁ id
  obtain ⟨φ₂, hφ₂, h₂⟩ := hstep r₂ φ₁
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun r ψ hψ ↦ ?_⟩
  rcases hr r with rfl | rfl
  · exact h₁ (hφ₂.comp hψ)
  · exact h₂ hψ

/-- **Solutions on plumbed four-punctured spheres converge to chains of levels along all four free
ends at once.** Let `ω` be a nondegenerate two-form on a closed manifold `M`. Plumb the output end
of a pair of pants with Hamiltonians `Ha` into the input end `q ≠ ∞` of a pair of pants with
Hamiltonians `Hb`. Let the Hamiltonians `Hb r` of the free ends `r ≠ q` of the receiving pair of
pants and `Ha p` of the inputs `p ≠ ∞` of the inserted one be `C⁴` and of period one, with every
one-periodic orbit of every `H'_r`, the Hamiltonian of `Hb r` in the positive end chart `φ'_r`,
and of every `Ha p` nondegenerate, let the end structures `J'_r(t)` and `J_p(t)` be of period one,
tamed by `ω` and `C³` in the charts of `M`, and let `e : M → F` be an injective `C¹` map with
injective differential into a finite-dimensional normed space. Then there are constants
`δ_r, ℓ_r, κ_r > 0` for the free end `r` and `δ'_p, ℓ'_p, κ'_p > 0` for the input `p`, depending
only on the end data, with the following property.

Let `uₖ` be smooth solutions on the plumbed spheres `Σ_{Lₖ}`, `Lₖ > 0`, of the Floer equation of
the plumbed perturbation for structures `Jₖ`, with energy at most `E₀ ≥ 0`, which beyond the
height `T₀` are `J'_r(t)` in `φ'_r` for every free end `r` and `J_p(t)` in `ψ_{Lₖ} ∘ φ'_p` for
every input `p`. Let their free ends converge at `t = 0`, after applying `e`, to one-periodic
orbits: to an orbit `x_r` of `H'_r` along `φ'_r`, and to an orbit `x'_p` of `Ha p` along
`ψ_{Lₖ} ∘ φ'_p`. Then there is one subsequence `φ` such that along `φ ∘ ψ`, for every further
subsequence `ψ`, the conclusions of
`exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart_plumbedPerturbation` at every
free end `r` and of
`exists_pos_forall_exists_strictMono_forall_levels_realChart_plumbingMap_plumbedPerturbation` at
every input `p` hold with the constants of each end: along each free end the solutions break into
a chain of levels, Floer cylinders of the end data between one-periodic orbits ending at the end
orbit of the solutions, at heights above `max T₀ 2 + 1` drifting apart and escaping along the end,
at which windows carry energy at least the `δ` of that end while windows far from all heights
carry less, each chain starting at the end orbit of any limit along that end. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r : {r // r ≠ q}, Periodic (Hb r) 1)
    (hHbs : ∀ r : {r // r ≠ q}, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb r)))
    (hJb : ∀ r α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (Jb r))
      (univ ×ˢ (extChartAt I α).target))
    (hJbt : ∀ r t x, (hω.symplecticFormAt x).Tames (Jb r t x)) (hJbp : ∀ r, Periodic (Jb r) 1)
    (hHa : ∀ p : {p // p ≠ inf}, Periodic (Ha p) 1)
    (hHas : ∀ p : {p // p ≠ inf}, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Ha p)))
    (hJa : ∀ p α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (Ja p))
      (univ ×ˢ (extChartAt I α).target))
    (hJat : ∀ p t x, (hω.symplecticFormAt x).Tames (Ja p t x)) (hJap : ∀ p, Periodic (Ja p) 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hndb : ∀ r : {r // r ≠ q}, ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 0 1) (x 0))
    (hnda : ∀ p : {p // p ≠ inf},
      ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 0 1) (x 0)) :
    ∃ δ ℓ κ : {r : Puncture // r ≠ q} → ℝ, (∀ r, 0 < δ r ∧ 0 < ℓ r ∧ 0 < κ r) ∧
    ∃ δ' ℓ' κ' : {p : Puncture // p ≠ inf} → ℝ, (∀ p, 0 < δ' p ∧ 0 < ℓ' p ∧ 0 < κ' p) ∧
      ∀ ⦃T₀ : ℝ⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 0 < L k) →
      (∀ (r : {r // r ≠ q}) k s t x, T₀ ≤ s → J k (positiveEndChart r (s, t)) x = Jb r t x) →
      (∀ (p : {p // p ≠ inf}) k s t x, T₀ ≤ s →
        J k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t))) x = Ja p t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x : {r : Puncture // r ≠ q} → ℝ → M⦄ ⦃x' : {p : Puncture // p ≠ inf} → ℝ → M⦄,
      (∀ r : {r // r ≠ q}, x r ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1) →
      (∀ p : {p // p ≠ inf},
        x' p ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1) →
      (∀ (r : {r // r ≠ q}) k,
        Tendsto (fun s ↦ e (u k (positiveEndChart r (s, 0)))) atTop (𝓝 (e (x r 0)))) →
      (∀ (p : {p // p ≠ inf}) k, Tendsto (fun s ↦ e (u k (realChart (q.plumbingMap (L k))
        (positiveEndChart p (s, 0))))) atTop (𝓝 (e (x' p 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ (r : {r // r ≠ q}) ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal (δ r) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ r) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian Hb r w.2) (u (φ (ψ n)) ∘ positiveEndChart r) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ r) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb r w.2) (u (φ (ψ n)) ∘ positiveEndChart r) z) <
            ENNReal.ofReal (δ r)) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x r ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ r ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (positiveEndChart r (z + (σ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jb r y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb r w.2)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb r w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb r w.2) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (positiveEndChart r (s, 0))))
              atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃y : ℝ → M⦄,
            y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t))
              1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ 0 = y) ∧
      ∀ (p : {p // p ≠ inf}) ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal (δ' p) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ' p) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2)
            ((u (φ (ψ n)) ∘ realChart (q.plumbingMap (L (φ (ψ n))))) ∘ positiveEndChart p) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ' p) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2)
              ((u (φ (ψ n)) ∘ realChart (q.plumbingMap (L (φ (ψ n))))) ∘ positiveEndChart p)
                z) <
            ENNReal.ofReal (δ' p)) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x' p ∧
          (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ' p ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (realChart (q.plumbingMap (L (φ (ψ n))))
                (positiveEndChart p (z + (σ i n, 0))))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Ja p y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ Ha p w.2) (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2) (v i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n)))
              (realChart (q.plumbingMap (L (φ (ψ (χ n))))) (positiveEndChart p (s, 0)))))
              atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃y : ℝ → M⦄, y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ 0 = y := by
  obtain ⟨δ, ℓ, κ, hpos, hfree⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_forall_levels_positiveEndChart_plumbedPerturbation
      (Ha := Ha) hq hHb hHbs hJb hJbt hJbp he he_inj hde hndb
  choose δ' hδ' ℓ' hℓ' κ' hκ' hin using fun p : {p // p ≠ inf} ↦
    hω.exists_pos_forall_exists_strictMono_forall_levels_realChart_plumbingMap_plumbedPerturbation
      (Hb := Hb) hq p.property (hHa p) (hHas p) (hJa p) (hJat p) (hJap p) he he_inj hde (hnda p)
  refine ⟨δ, ℓ, κ, hpos, δ', ℓ', κ', fun p ↦ ⟨hδ' p, hℓ' p, hκ' p⟩,
    fun T₀ L u J E₀ hL hJe hJe' hu hfl hE0 hE x x' hx hx' hux hux' ↦ ?_⟩
  -- One subsequence `φ₁` carries the chains along the two free ends of the receiving pair of pants.
  obtain ⟨φ₁, hφ₁, h₁⟩ := hfree (fun k ↦ (hL k).le) hJe hu hfl hE0 hE hx hux
  -- Along a subsequence `θ`, each input of the inserted pair of pants has a chain of levels along a
  -- further subsequence, which persists along every subsequence of that one.
  have hstep' (p : {p // p ≠ inf}) (θ : ℕ → ℕ) := hin p (L := fun k ↦ L (θ k))
    (u := fun k ↦ u (θ k)) (J := fun k ↦ J (θ k)) (fun k ↦ hL (θ k)) (fun k ↦ hJe' p (θ k))
    (fun k ↦ hu (θ k)) (fun k ↦ hfl (θ k)) hE0 (fun k ↦ hE (θ k)) (hx' p) fun k ↦ hux' p (θ k)
  -- Extract along the inputs `0` and `1` of the inserted pair of pants.
  obtain ⟨φ₂, hφ₂, h₂⟩ := hstep' ⟨zero, by decide⟩ φ₁
  obtain ⟨φ₃, hφ₃, h₃⟩ := hstep' ⟨one, by decide⟩ (φ₁ ∘ φ₂)
  -- Each chain holds along every further subsequence, here along the rest of the composite.
  refine ⟨φ₁ ∘ φ₂ ∘ φ₃, hφ₁.comp (hφ₂.comp hφ₃), fun r ψ hψ ↦ h₁ r (hφ₂.comp (hφ₃.comp hψ)),
    fun p ψ hψ ↦ ?_⟩
  obtain ⟨p, hp⟩ := p
  cases p
  · exact h₂ (hφ₃.comp hψ)
  · exact h₃ hψ
  · exact absurd rfl hp

end Assembly

end TauCeti.SmoothTwoForm.IsNondegenerate
