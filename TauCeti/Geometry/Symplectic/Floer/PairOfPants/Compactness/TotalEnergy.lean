/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.MovingEnds.TotalEnergy
import TauCeti.Order.Filter.AtTopBot.Cluster

/-!
# The total energy of a broken Floer pair of pants

Floer solutions `uₙ` on the pair of pants `S = ℂ ∖ {0, 1}` in a closed manifold `M`, for data which
are cylindrical on the ends, converge along a subsequence to a broken configuration: a solution
`v` on `S`, a chain of Floer cylinders `w q i` along every end `q`, seen from heights `σ q i n → ∞`
which drift apart, and sphere bubbles at finitely many points `z` of all these pieces, which carry
masses, the energies of the `uₙ` lost there. Each piece with its bubbles carries at most the energy
of the `uₙ`. This file shows that all of them together do:

`∫_S ρ(v) + ∑ m z + ∑_q ∑_i (∫_{ℝ × [0, 1)} ρ(w q i) + ∑ μ q i z) ≤ liminf ∫_S ρ(uₙ)`.

The statement assumes only pointwise convergence to the pieces and the limits defining the masses
(`TauCeti.SmoothTwoForm.IsNondegenerate.eventually_lt_setIntegral_floerEnergyDensity_of_levels`).

The pair of pants is the sphere with input ends centered at `0` and `1`, of scales `1` and `-1`
(`TauCeti.Floer.movingEndsDomain_zero_one`, `TauCeti.Floer.movingEndChart_zero_one`), so this is a
case of the total energy bound on spheres with moving input ends, whose centers and scales here do
not depend on the parameter
(`eventually_lt_setIntegral_floerEnergyDensity_movingEnds_of_levels` in the same namespace, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.MovingEnds.TotalEnergy`).

The opposite inequality, that no energy is lost on the necks between the pieces, is not treated
here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking and bubbling.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Sections 4.6 and 5.3, on the energy of the limits of
  `J`-holomorphic curves and their bubbles.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of pairs of pants up to breaking at
  the ends.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

namespace IsNondegenerate

variable {E G M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {e : M → F}

/-- **The pieces of a broken pair of pants carry at most the energy of the solutions, all
together.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `K_p`, `J_p` be a
family of Floer data on `S = ℂ ∖ {0, 1}`, `C²` in the charts of `M` over an open set `W ⊇ C × S` for
a set `C` of parameters and tamed by `ω` over `C × S`, which beyond the height `T₀` of
every end `q` is `H_q(t) dt` and `J_q(t)`, with `H_q` `C³` and of period one. Let `uₙ` be smooth
solutions on `S`, of integrable energy density, for the data at parameters `pₙ → p₀` in `C`, and
let `e : M → F` be an injective `C¹` map. Suppose that

* `uₙ → v` pointwise on `S` off a finite set `Z`, with `v` of finite energy, and the points
  `z ∈ Z` carry masses `m z`: for arbitrarily small `ε > 0`, the energies of the `uₙ` over `B_ε(z)`
  converge to `m z` plus the energy of `v`;
* along every end `q` there are finitely many heights `σ q i n → ∞`, which drift apart, and maps
  `w q i` of period one in `t` and finite energy over a period, to which the ends translated by the
  heights, `z ↦ uₙ(φ'_q(z + (σ q i n, 0)))`, converge pointwise off the translates of a finite set
  `Zq q i ⊆ ℝ × [0, 1)`, whose points `z` carry masses `μ q i z` in the same sense.

Then the total energy
`∫_S ρ(v) + ∑_{z ∈ Z} m z + ∑_q ∑_i (∫_{ℝ × [0, 1)} ρ(w q i) + ∑_{z ∈ Zq q i} μ q i z)` is at most
the lower limit of the energies of the `uₙ`: every smaller `a` is eventually less than
`∫_S ρ(uₙ)`. The inequality can be strict, since energy may be lost on the necks between the
pieces. -/
theorem eventually_lt_setIntegral_floerEnergyDensity_of_levels
    (hω : ω.IsNondegenerate) {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {H : Puncture → ℝ → M → ℝ}
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {T₀ : ℝ}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)) (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {p : ℕ → P} {p₀ : P} (hpC : ∀ n, p n ∈ C) (hp₀ : p₀ ∈ C) (hp : Tendsto p atTop (𝓝 p₀))
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) thricePuncturedSphereReal)
    (hfl : ∀ n, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p n) z (u n z))
        (ω.perturbedMFDeriv (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x Complex.I) (u n) z).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x Complex.I) (u n)) thricePuncturedSphereReal)
    {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ thricePuncturedSphereReal) {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hlim : ∀ y ∈ thricePuncturedSphereReal \ ↑Z,
      Tendsto (fun n ↦ e (u n y)) atTop (𝓝 (e (v y))))
    (hintv : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v) thricePuncturedSphereReal)
    (hm : ∀ z ∈ Z, ∃ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x Complex.I) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z ε, ω.floerEnergyDensity
        (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y)))
    {k : Puncture → ℕ} {σ : ∀ q, Fin (k q) → ℕ → ℝ} (hσ : ∀ q i, Tendsto (σ q i) atTop atTop)
    (hσd : ∀ q i j, i < j → Tendsto (fun n ↦ σ q j n - σ q i n) atTop atTop)
    {Zq : ∀ q, Fin (k q) → Finset (ℝ × ℝ)}
    (hZq : ∀ q i, (Zq q i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1)
    {w : ∀ q, Fin (k q) → ℝ × ℝ → M} {μ : ∀ q, Fin (k q) → ℝ × ℝ → ℝ}
    (hwper : ∀ q i s t, w q i (s, t + 1) = w q i (s, t))
    (hwlim : ∀ q i, ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq q i},
      Tendsto (fun n ↦ e (u n (positiveEndChart q (y + (σ q i n, 0))))) atTop
        (𝓝 (e (w q i y))))
    (hintw : ∀ q i, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian H q w.2) (w q i)) (univ ×ˢ Ico 0 1))
    (hμ : ∀ q i, ∀ z ∈ Zq q i, ∃ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun w ↦ u n (positiveEndChart q (w + (σ q i n, 0)))) y) atTop
      (𝓝 (μ q i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) y)))
    {a : ℝ} (ha : a < (∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
          (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p₀ (equivRealProdCLM.symm z) x Complex.I) v y) + ∑ z ∈ Z, m z +
        ∑ q, ∑ i, ((∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) (w q i) y) + ∑ z ∈ Zq q i, μ q i z)) :
    ∀ᶠ n in atTop, a < ∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
      (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (p n) (equivRealProdCLM.symm z) x Complex.I) (u n) y := by
  -- The pair of pants is the sphere with input ends at `0` and `1`, of scales `1` and `-1`; its
  -- puncture `q` is the end `r q`.
  set φ : Option (Fin 2) → Puncture := fun o ↦ o.elim inf ![zero, one]
  obtain ⟨r, hr⟩ : ∃ r : Puncture → Option (Fin 2), ∀ q, φ (r q) = q :=
    ⟨fun | zero => some 0 | one => some 1 | inf => none, by rintro (_ | _ | _) <;> rfl⟩
  have hD : movingEndsDomain ![0, 1] = thricePuncturedSphereReal := movingEndsDomain_zero_one
  have hφ (o) : movingEndChart ![0, 1] ![1, -1] o = positiveEndChart (φ o) :=
    movingEndChart_zero_one o
  -- Small discs about the points of `Z` lie in the pair of pants.
  have hm' (z) (hz : z ∈ Z) := (hm z hz).and_eventually
    ((eventually_ball_subset (isOpen_thricePuncturedSphereReal.mem_nhds (hZ hz))).filter_mono
      nhdsWithin_le_nhds)
  have key := hω.eventually_lt_setIntegral_floerEnergyDensity_movingEnds_of_levels
    (c := fun _ : P ↦ ![0, 1]) (a := fun _ ↦ ![1, -1]) (J := J) (T₀ := T₀) (C := C)
    (H := fun o ↦ positiveEndHamiltonian H (φ o)) (Jq := fun o ↦ Jq (φ o))
    continuousOn_const continuousOn_const (fun _ _ i ↦ by fin_cases i <;> simp)
    (fun _ _ i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all <;> norm_num)
    (fun _ _ i ↦ by
      have := Real.add_one_le_exp (2 * Real.pi)
      have := Real.pi_pos
      fin_cases i <;> simp <;> linarith)
    hW (fun q hq z hz ↦ hCW ⟨hq, hD ▸ hz⟩) hJ hXs hXt (fun q hq z hz ↦ hJt q hq z (hD ▸ hz))
    (fun q hq o ζ hζ v ↦ by
      rw [hφ]
      exact funext fun x ↦ (perturbationPullback_positiveEndChart_of_le (hKH q hq (φ o)) (hH _) hζ
        v x).trans (mul_comm _ _))
    (fun o ↦ periodic_positiveEndHamiltonian (hH _))
    (fun o ↦ contMDiff_uncurry_positiveEndHamiltonian (hHs _))
    (fun q hq o s t x hs ↦ by rw [hφ]; exact hJe q hq (φ o) s t x hs) he he_inj hpC hp₀ hp
    (u := u) (by simpa only [hD] using hu) (by simpa only [hD] using hfl)
    (by simpa only [hD] using hint) (Z := Z) (by rwa [hD]) (v := v) (m := m)
    (by simpa only [hD] using hlim) (by simpa only [hD] using hintv)
    (fun z hz ↦ (hm' z hz).mono fun ε hε ↦ by rw [hD, inter_eq_left.2 hε.2]; exact hε.1)
    (κ := Σ q, Fin (k q)) (q := fun i ↦ r i.1) (σ := fun i ↦ σ i.1 i.2) (fun i ↦ hσ i.1 i.2)
    (fun i j hij hq ↦ tendsto_abs_sub_atTop_of_sigma_ne hσd hij
      (by simpa only [hr] using congrArg φ hq))
    (Zq := fun i ↦ Zq i.1 i.2) (fun i ↦ hZq i.1 i.2) (w := fun i ↦ w i.1 i.2)
    (μ := fun i ↦ μ i.1 i.2) (fun i ↦ hwper i.1 i.2)
    (by simpa only [hφ, hr] using fun i : Σ q, Fin (k q) ↦ hwlim i.1 i.2)
    (by simpa only [hr] using fun i : Σ q, Fin (k q) ↦ hintw i.1 i.2)
    (by simpa only [hφ, hr] using fun i : Σ q, Fin (k q) ↦ hμ i.1 i.2) (b := a)
  simp only [hD, hr, Fintype.sum_sigma] at key
  exact key ha

end IsNondegenerate

end TauCeti.SmoothTwoForm
