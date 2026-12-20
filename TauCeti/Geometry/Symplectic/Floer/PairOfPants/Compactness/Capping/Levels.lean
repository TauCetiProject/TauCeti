/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Defs
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Chains of levels along the ends of the capping family

The unit property of the pair-of-pants product is proved with the capping families: plumbing the
negative PSS plane with Hamiltonian `H_p` into an input end `p ∈ {0, 1}` of the pair of pants
`S = ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L`, gives the datum
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_p) H p L` on the capped cylinder
`S₀ = ℂ ∖ {c_p'}`, where `p'` is the other input; for `p = 1` it is the capped plane `ℂ ∖ {0}`.
Its two free ends are the ends `q ≠ p` of the pair of pants. Beyond the height `2` of each of them,
`K_L` is the cylindrical datum `H_q(t) dt` for every neck length `L ≥ 0`
(`TauCeti.Floer.plumbedPerturbation_eq_smul_endAngularForm_of_ne`): the neck lies in the end at
`p`. When solutions of the family lose energy along a free end, Floer cylinders of `H_q` break off
there; for `p = 1` the first of them is found in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.Breaking`. This file finds the
whole chain of them, at both free ends at once, with no bound on the neck lengths.

* `exists_pos_forall_exists_strictMono_levels_positiveEndChart_capping`: along a subsequence, the
  readings of the solutions in the positive end chart `φ'_q` of a free end `q ≠ p`
  (`TauCeti.Floer.positiveEndChart`) converge to a chain of Floer cylinders of the end Hamiltonian
  `H'_q(t) = ±H_q(±t)` (`TauCeti.Floer.positiveEndHamiltonian`), with sphere bubbles allowed:
  heights at which the energy concentrates, escaping along the end and drifting apart, with no
  energy concentrating far out along the end away from them; levels at these heights joined at
  one-periodic orbits, the last of which is the common end orbit of the solutions; and the chain
  starts at the end orbit of any limit of the solutions far out along the end.
* `exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart_capping`: one subsequence
  carries the chains along both free ends, and so does every further subsequence, so that the
  chains survive the further extractions of Gromov–Floer compactness.

Only the ends of the solutions enter, and the part `S = ℂ ∖ {0, 1}` of the capped cylinder contains
them, so the chain along a free end is the chain of levels along an end of the pair of pants
(`exists_pos_forall_exists_strictMono_levels_positiveEndChart`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`), applied to the restrictions of the solutions to `S`. The
end structures of the capping family are given in the end chart `φ_q`, so in the positive end
chart they are read with the time `±t` of the end. A chain along one end persists along every
further subsequence, with its heights read along it, so the two free ends are extracted in turn
(`TauCeti.extraction_forall_mem_finset`). The constants of each chain depend only on the data of
its end, not on the neck lengths, the solutions or the height beyond which the structures are
cylindrical. The bubbles at the bubbling points of the levels, the limit of the solutions on the
capped cylinder and the long-neck end `L → ∞` are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

/-- **Solutions of a capping family converge to a chain of levels along a free end.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, let `Hb` be period-one Hamiltonians, and let
`K_L` be the datum obtained by plumbing the negative plane with Hamiltonian `Hb p` into an input
end `p ≠ ∞` of the pair of pants with Hamiltonians `Hb`, along a neck of length `L`, on the capped
cylinder `S₀`, the points `z` with `z = c_p` or `z ∉ {0, 1}`. Let `q ≠ p` be one of its two free
ends, with `Hb q` of class `C⁴` and every
one-periodic orbit of the end Hamiltonian `H'_q(t) = ±Hb q (±t)` of the positive end chart `φ'_q`
nondegenerate, and let `J_q(t)` be end structures on the tangent spaces of `M`, of period one,
tamed by `ω` and `C³` in the charts of `M`. Let `e : M → F` be an injective `C¹` map with
injective differential into a finite-dimensional normed space. Then there are `δ > 0`, `ℓ > 0` and
`κ > 0` with the following property.

Let `uₖ` be smooth maps on `S₀` solving the Floer equation of `K_{Lₖ}` there for structures `Jₖ`,
with `Lₖ ≥ 0`, where beyond the height `T₀` of the end `q` the structures `Jₖ` are the end
structures `J_q(t)` in the end chart `φ_q`, with energy over `S₀` at most `E₀ ≥ 0`, and let every
`e(uₖ(φ'_q(s, 0)))` converge to `e(x₁(0))` as `s → ∞`, for a one-periodic orbit `x₁` of `H'_q`.
Write `T₁ = max T₀ 2 + 1`. Then along a subsequence `φ` there are heights `σ i n`, `i < m`, such
that:

* the heights drift apart, `σ j n - σ i n → ∞` for `i < j`, and escape along the end, `σ i n → ∞`,
  all of them above `T₁`;
* every window `(σ i n, σ i n + ℓ)` of `u_(φ n) ∘ φ'_q` carries energy at least `δ` for the datum
  `H'_q(t) dt`, and for some `D` every window `(s, s + ℓ)` with `s ≥ T₁ + D` and `s` more than `D`
  from every height carries energy less than `δ`;

and there are one-periodic orbits `γ 0, γ 1, …, γ m = x₁` of `H'_q`, finite sets `Z i` of the strip
`ℝ × [0, 1)` with `#(Z i) * κ ≤ E₀`, and levels `v i` of period one in `t` such that, writing `G i`
for the complement of the translates `Z i + (0, n)`:

* `v i` is `C¹` on `G i` and solves there the Floer equation of `H'_q(t) dt` and `J_q(±t)`;
* the translated ends `z ↦ u_(φ n)(φ'_q(z + (σ i n, 0)))` converge to `v i` on `G i`, locally
  uniformly after applying `e`;
* the energy density of `v i` is integrable over the strip, with energy at most `E₀`;
* the loops `t ↦ v i (s, t)` converge to `γ i` as `s → -∞` and to `γ (i + 1)` as `s → ∞`,
  pointwise in `M` and uniformly after applying `e`;
* the chain starts at the end orbit of the limit on `S₀`: along every further subsequence `χ`, if
  `e(u_(φ (χ n))(φ'_q(s, 0)))` converges to `e(v(φ'_q(s, 0)))` for all large `s`, and
  `e(v(φ'_q(s, 0)))` converges to `e(x(0))` as `s → ∞` for a one-periodic orbit `x` of `H'_q`,
  then `γ 0 = x`.

With no heights, `γ 0 = x₁`. A level may be stationary, the energy concentrating at its height
having gone into bubbles at the points of `Z i`. -/
theorem exists_pos_forall_exists_strictMono_levels_positiveEndChart_capping
    (hω : ω.IsNondegenerate) {p q : Puncture} (hp : p ≠ inf) (hq : q ≠ p)
    (hH : Periodic (Hb q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 0 ≤ L k) →
      (∀ k s t x, T₀ ≤ s → J k (endChart q (q.endSign * s, t)) x = Jq t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
        {z | equivRealProdCLM.symm z = p.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = p.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb p)) Hb p (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb p)) Hb p (L k)
              (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z = p.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb p)) Hb p (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb p)) Hb p (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ n) ∘ positiveEndChart q) z) <
            ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                (Jq (q.endSign * y.2) (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb q w.2) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃v : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (positiveEndChart q (s, 0)))) atTop
              (𝓝 (e (v (positiveEndChart q (s, 0)))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1 →
            Tendsto (fun s ↦ e (v (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x 0))) →
            γ 0 = x := by
  -- The chain of levels along the end `q` of the pair of pants, for the end structures read in
  -- the positive end chart, `t ↦ J_q(±t)`.
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, hlevels⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_positiveEndChart (q := q)
      (Jq := fun t ↦ Jq (q.endSign * t)) hH hHs
      (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := (q.endSign * ·)) (hJq α)
        (contDiff_const.mul contDiff_id) fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
      (fun t x ↦ hJqt _ x) (periodic_comp_endSign_mul hJqp) he he_inj hde hnd
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun T₀ L u J E₀ hL hJe hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- The pair of pants `S` lies in the capped cylinder `S₀`, so the restrictions of the solutions
  -- to `S` are solutions there, with energy at most `E₀`.
  have hS : thricePuncturedSphereReal ⊆ {z : ℝ × ℝ | equivRealProdCLM.symm z = p.endCenter ∨
      equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1} :=
    fun z hz ↦ Or.inr (mem_thricePuncturedSphereReal_iff.1 hz)
  -- Beyond the height `max T₀ 2` of the end `q ≠ p`, the capping datum is `Hb q (t) dt` and the
  -- structures are `J_q(±t)` in the positive end chart.
  have h := hlevels (T₀ := max T₀ 2)
    (K := fun k ↦ plumbedPerturbation (Pi.single inf (Hb p)) Hb p (L k))
    (fun k w x hw ↦ plumbedPerturbation_eq_smul_endAngularForm_of_ne hp (hL k) hq
      ((le_max_right T₀ 2).trans hw) x)
    (fun k s t x hs ↦ by
      rw [positiveEndChart_mk]
      exact hJe k s _ x ((le_max_left T₀ 2).trans hs))
    (fun k ↦ (hu k).mono hS) (fun k z hz ↦ hfl k z (hS hz)) hE0
    (fun k ↦ (lintegral_mono_set hS).trans (hE k)) hx₁ hux₁
  rwa [max_eq_left (le_max_right T₀ 2)] at h

/-- The chain of levels along the end `q` of the solutions `u` along the extraction `φ`, with the
constants `δ`, `ℓ`, `κ`, as in the conclusion of
`exists_pos_forall_exists_strictMono_levels_positiveEndChart_capping`. -/
private def IsEndChain (ω : SmoothTwoForm I M) (Hb : Puncture → ℝ → M → ℝ)
    (Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (e : M → F) (q : Puncture)
    (δ ℓ κ T₀ E₀ : ℝ) (u : ℕ → ℝ × ℝ → M) (x₁ : ℝ → M) (φ : ℕ → ℕ) : Prop :=
  ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
    (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
    (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
    (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
    (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
      ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ n) ∘ positiveEndChart q) z) <
        ENNReal.ofReal δ) ∧
    ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
      γ (Fin.last m) = x₁ ∧
      (∀ j, γ j ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1) ∧
      (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
        (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ v i)
          atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq (q.endSign * y.2) (v i y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
              (v i) y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian Hb q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian Hb q w.2) (v i) y ≤ E₀ ∧
        TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
        (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
        TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
        ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
      ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃v : ℝ × ℝ → M⦄,
        (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (positiveEndChart q (s, 0)))) atTop
          (𝓝 (e (v (positiveEndChart q (s, 0)))))) →
        ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions
          (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1 →
        Tendsto (fun s ↦ e (v (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x 0))) → γ 0 = x

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- A chain of levels along an end persists along every further subsequence `ψ`, with the heights
`σ i (ψ n)`. -/
private theorem IsEndChain.comp {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {q : Puncture} {δ ℓ κ T₀ E₀ : ℝ} {u : ℕ → ℝ × ℝ → M} {x₁ : ℝ → M} {φ : ℕ → ℕ}
    (h : IsEndChain ω Hb Jq e q δ ℓ κ T₀ E₀ u x₁ φ) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsEndChain ω Hb Jq e q δ ℓ κ T₀ E₀ u x₁ (φ ∘ ψ) := by
  obtain ⟨m, σ, hσ, htop, hb, hheavy, ⟨D, hlight⟩, γ, Z, v, hγm, hγ, hlev, hbase⟩ := h
  refine ⟨m, fun i n ↦ σ i (ψ n), fun i j hij ↦ (hσ i j hij).comp hψ.tendsto_atTop,
    fun i ↦ (htop i).comp hψ.tendsto_atTop, fun i n ↦ hb i (ψ n), fun i n ↦ hheavy i (ψ n),
    ⟨D, fun n s hs hs' ↦ hlight (ψ n) s hs hs'⟩, γ, Z, v, hγm, hγ, fun i ↦ ?_,
    fun χ hχ g hg x hx hgx ↦ hbase (hψ.comp hχ) hg hx hgx⟩
  obtain ⟨hZ, hcard, hvC1, hvper, hconv, hrest⟩ := hlev i
  exact ⟨hZ, hcard, hvC1, hvper, hconv.comp_tendsto hψ.tendsto_atTop, hrest⟩

/-- **Solutions of a capping family converge to chains of levels along both free ends at once.**
Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `Hb` be period-one Hamiltonians,
and let `K_L` be the datum obtained by plumbing the negative plane with Hamiltonian `Hb p` into an
input end `p ≠ ∞` of the pair of pants with Hamiltonians `Hb`, along a neck of length `L`, on the
capped cylinder `S₀`, the points `z` with `z = c_p` or `z ∉ {0, 1}`. Suppose that at each of its
two free ends `q ≠ p` the Hamiltonian `Hb q` is `C⁴`, every one-periodic orbit of the end
Hamiltonian `H'_q` of the positive end chart is nondegenerate, and the end structures `J_q(t)` on
the tangent spaces of `M` are of period one, tamed by `ω` and `C³` in the charts of `M`. Let
`e : M → F` be an injective `C¹` map with injective differential into a finite-dimensional normed
space. Then there are constants `δ q > 0`, `ℓ q > 0` and `κ q > 0`, depending only on the data of
the end `q` (and equal to `1` at `p`), with the following property.

Let `uₖ` be smooth maps on `S₀` solving the Floer equation of `K_{Lₖ}` there for structures `Jₖ`,
with `Lₖ ≥ 0`, where beyond the height `T₀` of each free end `q ≠ p` the structures `Jₖ` are the end
structures `J_q(t)` in the end chart `φ_q`, with energy over `S₀` at most `E₀ ≥ 0`, and let every
`e(uₖ(φ'_q(s, 0)))` converge to `e(x₁ q (0))` as `s → ∞`, for a one-periodic orbit `x₁ q` of
`H'_q`, at each free end `q ≠ p`. Then there is a subsequence `φ` such that along `φ ∘ ψ`, for every
further subsequence `ψ`, the readings of the solutions in the positive end chart of each end
`q ≠ p` converge to a chain of levels along that end, ending at `x₁ q`, with the constants `δ q`,
`ℓ q`, `κ q` and every property listed in
`exists_pos_forall_exists_strictMono_levels_positiveEndChart_capping`. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart_capping
    (hω : ω.IsNondegenerate) {p : Puncture} (hp : p ≠ inf) (hH : ∀ q, q ≠ p → Periodic (Hb q) 1)
    (hHs : ∀ q, q ≠ p → ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb q)))
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ q, q ≠ p → ∀ α,
      ContDiffOn ℝ 3 (almostComplexInChartAt I α (Jq q)) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ q, q ≠ p → ∀ t x, (hω.symplecticFormAt x).Tames (Jq q t x))
    (hJqp : ∀ q, q ≠ p → Periodic (Jq q) 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ q, q ≠ p → ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 0 1) (x 0)) :
    ∃ δ ℓ κ : Puncture → ℝ, (∀ q, 0 < δ q) ∧ (∀ q, 0 < ℓ q) ∧ (∀ q, 0 < κ q) ∧
      ∀ ⦃T₀ : ℝ⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 0 ≤ L k) →
      (∀ q, q ≠ p → ∀ k s t x, T₀ ≤ s → J k (endChart q (q.endSign * s, t)) x = Jq q t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
        {z | equivRealProdCLM.symm z = p.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = p.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb p)) Hb p (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb p)) Hb p (L k)
              (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z = p.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb p)) Hb p (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb p)) Hb p (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x₁ : Puncture → ℝ → M⦄, (∀ q, q ≠ p → x₁ q ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1) →
      (∀ q, q ≠ p → ∀ k,
        Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x₁ q 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∀ q, q ≠ p →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal (δ q) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ q) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ (ψ n)) ∘ positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ (ψ n)) ∘ positiveEndChart q) z) <
            ENNReal.ofReal (δ q)) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ q ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ q ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                (Jq q (q.endSign * y.2) (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb q w.2) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃v : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (positiveEndChart q (s, 0)))) atTop
              (𝓝 (e (v (positiveEndChart q (s, 0)))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1 →
            Tendsto (fun s ↦ e (v (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x 0))) →
            γ 0 = x := by
  -- The constants of the chain along each free end `q ≠ p`; the end `p` gets the constants `1`.
  choose! δ hδ ℓ hℓ κ hκ hlev using fun q (hq : q ≠ p) ↦
    exists_pos_forall_exists_strictMono_levels_positiveEndChart_capping hω hp hq (hH q hq)
      (hHs q hq) (hJq q hq) (hJqt q hq) (hJqp q hq) he he_inj hde (hnd q hq)
  have hpos {a : Puncture → ℝ} (ha : ∀ q, q ≠ p → 0 < a q) (q : Puncture) :
      0 < if q = p then 1 else a q := by
    split_ifs with hq
    exacts [one_pos, ha q hq]
  refine ⟨fun q ↦ if q = p then 1 else δ q, fun q ↦ if q = p then 1 else ℓ q,
    fun q ↦ if q = p then 1 else κ q, hpos hδ, hpos hℓ, hpos hκ,
    fun T₀ L u J E₀ hL hJe hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- Along every subsequence `ψ`, the chain along each free end appears along a further
  -- subsequence, and it persists along every further subsequence, so one extraction serves both
  -- free ends.
  obtain ⟨φ, hφ, hc⟩ := extraction_forall_mem_finset (s := Finset.univ.filter (· ≠ p))
    (P := fun q φ ↦ IsEndChain ω Hb (Jq q) e q (δ q) (ℓ q) (κ q) T₀ E₀ u (x₁ q) φ)
    (fun q hq ψ _ ↦ by
      obtain ⟨-, hq⟩ := Finset.mem_filter.1 hq
      exact hlev q hq (fun n ↦ hL (ψ n)) (fun n ↦ hJe q hq (ψ n)) (fun n ↦ hu (ψ n))
        (fun n ↦ hfl (ψ n)) hE0 (fun n ↦ hE (ψ n)) (hx₁ q hq) fun n ↦ hux₁ q hq (ψ n))
    fun q _ ψ ψ' hψ' h ↦ h.comp hψ'
  refine ⟨φ, hφ, fun ψ hψ q hq ↦ ?_⟩
  simp only [hq, ↓reduceIte]
  exact (hc q (Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩)).comp hψ

end TauCeti.SmoothTwoForm.IsNondegenerate
