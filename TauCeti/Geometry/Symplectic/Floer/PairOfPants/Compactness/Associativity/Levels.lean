/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Breaking
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.Separation.Basic

/-!
# The chains of levels breaking off along the ends of the associativity family

The associativity of the pair-of-pants product compares the two compositions `(x₁ x₂) x₃` and
`x₁ (x₂ x₃)` through the one-parameter family of Floer data
`K_{L,τ} = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`, `τ ∈ ℝ`, on spheres with three
input ends at the moving punctures `c τ i = associativityCenter f τ i`, of scales
`a τ i = associativityScale f τ i`, for the plumbing factor `f = e^{-2πL} / 4`, and output end at
`∞`. Solutions `uₖ` of the family with neck lengths `Lₖ > 2`, parameters `τₖ` and bounded energy
lose energy along an end when a chain of Floer cylinders breaks off there. The first broken level
along each end is found in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Breaking`. This file
selects the heights of all levels along an end, at which the energy concentrates: every window
there carries energy at least a fixed `δ > 0`, while every window far out along the end and away
from all heights carries energy less than `δ`. It shows that along a subsequence the translated
ends converge to the whole chain, joined at orbits, from the end orbit of any limit of the ends to
the common end orbit of the solutions, sphere bubbles being allowed. The chain is found along a
subsequence `φ` and persists along `φ ∘ ψ` for every further subsequence `ψ`, at the heights
`σ i (ψ n)`, so one subsequence carries the chains along all four ends at once.

* **The input ends.** Read through the end lift `z ↦ c τ i + a τ i φ₀(z)` of the input end `i`,
  every member of the family with `L > 2` is `H_i(t) dt` beyond the height `2`, and the part
  `s > 0` of the end avoids the punctures (`inputEnd_associativityPerturbation`). The end lift
  moves with `(Lₖ, τₖ)`, but in its coordinates the data do not, so the chain of levels along ends
  read through affine maps
  (`exists_pos_forall_exists_strictMono_forall_levels_realChart_add_mul_positiveEndChart`) applies
  to the solutions on the plane minus the punctures of `(Lₖ, τₖ)`
  (`exists_pos_forall_exists_strictMono_forall_levels_realChart_associativityPerturbation`).
* **The output end.** Read in the positive end chart `ζ ↦ φ_∞(-ζ)` of the output end, every member
  with `L > 2` is `Hout(t) dt` beyond the height `2`, and that part of the end avoids the
  punctures (`outputEnd_associativityPerturbation`). So the same theorem applies, with the
  identity `w ↦ 0 + 1 w`, whose end data are the reversed Hamiltonian `-Hout(-t)` and the
  structures `J_∞(-t)`
  (`exists_pos_forall_exists_strictMono_forall_levels_endChart_associativityPerturbation`).
* **All four ends.** Extracting along the input ends `0`, `1` and `2` in turn, then along the
  output end, one subsequence `φ` carries along `φ ∘ ψ`, for every further subsequence `ψ`, the
  chains along all four ends, each with the constants of its end
  (`exists_pos_forall_exists_strictMono_forall_levels_associativityPerturbation`).
* **Bubble trees on the levels.** When the end structures `J_i(t)` and `J_∞(t)` are smooth almost
  complex structures, every bubbling point `z = (s, t)` of every level carries a mass, the limit of
  the energies of the translated ends over small discs about `z` minus that of the level, and a
  bubble tree of that mass (`TauCeti.SmoothTwoForm.IsBubbleTree`) for the end structure frozen at
  `z`, along the same subsequence as the chain and every further subsequence of it. This is the
  chain of levels with bubble trees along ends read through affine maps
  (`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_realChart_add_mul`), applied
  as above to an input end
  (`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_realChart_associativity`)
  and to the output end, whose frozen structures are `J_∞(-t)`
  (`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_endChart_associativity`),
  and the four ends are again extracted one after the other
  (`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_associativityPerturbation`).

In each case the constants `δ`, `ℓ` and `κ` depend only on the end data, not on the neck lengths,
the parameters, the solutions or the height beyond which the structures are cylindrical. The levels
along the output end are Floer cylinders of `-Hout(-t) dt` and `J_∞(-t)` between orbits of
`-Hout(-t)`; reflected back, `w ↦ v(-w)` is a Floer cylinder of `Hout` and `J_∞(t)`
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`), and the orbits of
`-Hout(-t)`, run backwards, are those of `Hout`
(`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`).

The comparison of the chains with the limit of the solutions on the sphere minus the punctures,
whose end orbits start the chains
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.LimitOrbit`), and the
long-neck ends `L → ∞` of the family are not treated here. Nor is the energy accounting between the
levels: the theorems bound single windows by the fixed threshold `δ`, and do not show that the
total energy between the heights vanishes in the limit.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_exists_strictMono_forall_levels_realChart_associativityPerturbation`: the
  chain of levels along the input end `i`.
* `exists_pos_forall_exists_strictMono_forall_levels_endChart_associativityPerturbation`: the
  chain of levels along the output end.
* `exists_pos_forall_exists_strictMono_forall_levels_associativityPerturbation`: the chains of
  levels along all four ends, along one subsequence.
* `exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_realChart_associativity`,
  `exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_endChart_associativity` and
  `exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_associativityPerturbation`:
  the same, with a mass and a bubble tree at every bubbling point of every level.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through the family of
  four-punctured spheres between its two degenerations.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 4.6 and the proof of Theorem 5.3.1, on bubble trees.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold Real
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E E' M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace E'] {I : ModelWithCorners ℝ E E'} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace E' M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Fin 3 → ℝ → M → ℝ}
  {Hout G G' : ℝ → M → ℝ} {e : M → F}

/-! ### An input end -/

section Input

variable {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Solutions of the associativity family converge to a chain of levels along an input end.**
Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `H_i` be `C⁴` and of period one,
with every one-periodic orbit of `H_i` nondegenerate, let `J_i(t)` be structures on the tangent
spaces of `M`, of period one, tamed by `ω` and `C³` in the charts of `M`, and let `e : M → F` be an
injective `C¹` map with injective differential into a finite-dimensional normed space. Then there
are `δ > 0`, `ℓ > 0` and `κ > 0` with the following property.

Let `uₖ` be smooth solutions on the plane minus the punctures `c τₖ j` of `(Lₖ, τₖ)` of the Floer
equation of `K_{Lₖ,τₖ} = TauCeti.Floer.associativityPerturbation H Hout G G' Lₖ τₖ` for
structures `Jₖ`, with `Lₖ > 2`, equal to `J_i(t)` beyond the height `T₀` of the end lift
`ψₖ(z) = c τₖ i + a τₖ i φ₀(z)` of the input end `i`, with energy over the plane minus the
punctures at most `E₀ ≥ 0`, and let every `e(uₖ(ψₖ(s, 0)))` converge to `e(x₁(0))` as `s → ∞`,
for a one-periodic orbit `x₁` of `H_i`. Then there is a subsequence `φ` such that along `φ ∘ ψ`,
for every further subsequence `ψ` (written `φ` below), there are heights `σ i n`, `i < m`, such
that:

* the heights drift apart, `σ j n - σ i n → ∞` for `i < j`, and escape along the end, `σ i n → ∞`,
  all of them above `max T₀ 2 + 1`;
* every window `(σ i n, σ i n + ℓ)` of `u_(φ n) ∘ ψ_(φ n)` carries energy at least `δ` for the
  datum `H_i(t) dt`, and for some `D` every window `(s, s + ℓ)` with `s ≥ max T₀ 2 + 1 + D` and
  `s` more than `D` from every height carries energy less than `δ`;

and there are one-periodic orbits `γ 0, γ 1, …, γ m = x₁` of `H_i`, finite sets `Z i` of the strip
`ℝ × [0, 1)` with `#(Z i) * κ ≤ E₀`, and levels `v i` of period one in `t` such that, writing `G i`
for the complement of the translates `Z i + (0, n)`:

* `v i` is `C¹` on `G i` and solves there the Floer equation of `H_i(t) dt` and `J_i(t)`;
* the translated ends `z ↦ u_(φ n)(ψ_(φ n)(z + (σ i n, 0)))` converge to `v i` on `G i`, locally
  uniformly after applying `e`;
* the energy density of `v i` is integrable over the strip, with energy at most `E₀`;
* the loops `t ↦ v i (s, t)` converge to `γ i` as `s → -∞` and to `γ (i + 1)` as `s → ∞`,
  pointwise in `M` and uniformly after applying `e`;
* the chain starts at the end orbit of any limit of the ends: along every further subsequence `χ`,
  if `e(u_(φ (χ n))(ψ_(φ (χ n))(s, 0)))` converges to `e(g(s, 0))` for all large `s`, and
  `e(g(s, 0))` converges to `e(x(0))` as `s → ∞` for a one-periodic orbit `x` of `H_i`, then
  `γ 0 = x`.

With no heights, `γ 0 = x₁`. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_realChart_associativityPerturbation
    (hω : ω.IsNondegenerate) {i : Fin 3} (hH : Periodic (H i) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H i)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (H i t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 2 < L k) →
      (∀ k s t x, T₀ ≤ s →
        J k (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L k)) / 4) (τ k) i *
            zero.cylindricalEndLift z) (s, t)) x = Jq t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ j,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
              x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
            x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
            x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L k)) / 4) (τ k) i *
            zero.cylindricalEndLift z) (s, 0)))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i' j', i' < j' → Tendsto (fun n ↦ σ j' n - σ i' n) atTop atTop) ∧
        (∀ i', Tendsto (σ i') atTop atTop) ∧ (∀ i' n, max T₀ 2 + 1 < σ i' n) ∧
        (∀ i' n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i' n) (σ i' n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
            (fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
              associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                  zero.cylindricalEndLift w) z)) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i', D < |s - σ i' n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
              (fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
                associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                  associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                    zero.cylindricalEndLift w) z)) z) < ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1) ∧
          (∀ i', (Z i' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i').card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i') {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i'} ∧
            (∀ s t, v i' (s, t + 1) = v i' (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
                associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                  associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                    zero.cylindricalEndLift w) (z + (σ i' n, 0))))
              (e ∘ v i') atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i'} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i'},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v i' y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H i w.2) (v i') y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) (v i'))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
              (v i') y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i' (s, t))) (e ∘ γ i'.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i' (s, t)) atBot (𝓝 (γ i'.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i' (s, t))) (e ∘ γ i'.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i' (s, t)) atTop (𝓝 (γ i'.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (realChart (fun w ↦
              associativityCenter (Real.exp (-(2 * π * L (φ (ψ (χ n))))) / 4) (τ (φ (ψ (χ n)))) i +
                associativityScale (Real.exp (-(2 * π * L (φ (ψ (χ n))))) / 4) (τ (φ (ψ (χ n))))
                  i * zero.cylindricalEndLift w) (s, 0)))) atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  -- The chain of levels along the input end `i` read through `w ↦ c τₖ i + a τₖ i w`, in the
  -- positive end chart of `0`, whose end data are `H_i(t)` and `J_i(t)`.
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, h⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_realChart_add_mul_positiveEndChart
      (H := fun _ ↦ H i) (q := .zero) hH hHs hJq hJqt hJqp he he_inj hde
      (by simpa only [positiveEndHamiltonian_of_endSign_eq_one (fun _ ↦ H i) Puncture.endSign_zero]
        using hnd)
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun T₀ L τ u J E₀ hL hJe hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `H_i(t) dt` on the moved end, the structures are those of the
  -- end, and the moved end avoids the punctures.
  have hk (k : ℕ) := inputEnd_associativityPerturbation (Hout := Hout) (G := G) (G' := G') hH
    (hL k) (τ k) (hJe k)
  have h' := h (T := max T₀ 2)
    (c := fun k ↦ associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) i)
    (a := fun k ↦ associativityScale (Real.exp (-(2 * π * L k)) / 4) (τ k) i)
    (K := fun k ↦ associativityPerturbation H Hout G G' (L k) (τ k))
    (U := fun k ↦ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j}) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.1)
    (fun _ ↦ isOpen_forall_ne equivRealProdCLM.symm.continuous) (fun k ↦ (hk k).2.2.2) hu hfl
    hE0 hE
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_one (fun _ ↦ H i) Puncture.endSign_zero]
      using hx₁)
    (by simpa only [realChart_add_mul_positiveEndChart_zero] using hux₁)
  simpa only [Function.comp_def, realChart_add_mul_positiveEndChart_zero,
    positiveEndHamiltonian_of_endSign_eq_one (fun _ ↦ H i) Puncture.endSign_zero] using h'

/-- **Solutions of the associativity family converge to a chain of levels along an input end, with
a bubble tree at every bubbling point of every level.** Under the hypotheses of
`exists_pos_forall_exists_strictMono_forall_levels_realChart_associativityPerturbation`, with
moreover every end structure `J_i(t)` a smooth almost complex structure, there are `δ > 0`, `ℓ > 0`
and `κ > 0` such that the chain of levels of that theorem, found along a subsequence `φ` and
persisting along `φ ∘ ψ` for every further subsequence `ψ`, carries masses `μ j` at the bubbling
points of its levels: writing `Z j` for the bubbling points of the level `v j` and
`wₙ(z) = u_(φ (ψ n))(ψ_(φ (ψ n))(z + (σ j n, 0)))` for the translated ends, read through the end
lifts `ψₖ(z) = c τₖ i + a τₖ i φ₀(z)`,

* every point `z ∈ Z j` carries a mass `μ j z ≥ κ`: for small `ε > 0` the energies of `wₙ` over
  `B_ε(z)` for the datum `H_i(t) dt` converge to `μ j z` plus the energy of `v j` over the
  punctured disc, and `∫_{ℝ × [0, 1)} ρ(v j) + ∑ μ j z ≤ E₀`;
* every point `z = (s, t) ∈ Z j` carries a bubble tree of mass `μ j z` along `wₙ`, for the smooth
  structure `J_i(t)` frozen at `z`, with a mass gap `η > 0` (`TauCeti.SmoothTwoForm.IsBubbleTree`).
-/
theorem exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_realChart_associativity
    (hω : ω.IsNondegenerate) {i : Fin 3} (hH : Periodic (H i) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H i)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (hJq₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jq t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (H i t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 2 < L k) →
      (∀ k s t x, T₀ ≤ s →
        J k (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L k)) / 4) (τ k) i *
            zero.cylindricalEndLift z) (s, t)) x = Jq t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ j,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
              x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
            x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
            x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L k)) / 4) (τ k) i *
            zero.cylindricalEndLift z) (s, 0)))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i' j', i' < j' → Tendsto (fun n ↦ σ j' n - σ i' n) atTop atTop) ∧
        (∀ i', Tendsto (σ i') atTop atTop) ∧ (∀ i' n, max T₀ 2 + 1 < σ i' n) ∧
        (∀ i' n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i' n) (σ i' n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
            (fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
              associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                  zero.cylindricalEndLift w) z)) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i', D < |s - σ i' n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
              (fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
                associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                  associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                    zero.cylindricalEndLift w) z)) z) < ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1) ∧
          (∀ i', (Z i' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i').card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i') {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i'} ∧
            (∀ s t, v i' (s, t + 1) = v i' (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
                associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                  associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                    zero.cylindricalEndLift w) (z + (σ i' n, 0))))
              (e ∘ v i') atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i'} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i'},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v i' y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H i w.2) (v i') y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) (v i'))
              (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i', κ ≤ μ i' z) ∧
            (∀ z ∈ Z i', ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in Metric.ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
                  (fun w ↦ u (φ (ψ n)) (realChart (fun w ↦
                    associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                      associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                        zero.cylindricalEndLift w) (w + (σ i' n, 0)))) y) atTop
              (𝓝 (μ i' z + ∫ y in Metric.ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ H i w.2) (v i') y))) ∧
            (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
              (v i') y) + ∑ z ∈ Z i', μ i' z ≤ E₀ ∧
            (∀ z ∈ Z i', ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, Jq z.2 x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ H i w.2) J₀ e η
                (fun n w ↦ u (φ (ψ n)) (realChart (fun w ↦
                  associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                    associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                      zero.cylindricalEndLift w) (w + (σ i' n, 0))))
                (fun _ ↦ 0) (fun _ ↦ 1) z (μ i' z)) ∧
            TendstoUniformly (fun s t ↦ e (v i' (s, t))) (e ∘ γ i'.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i' (s, t)) atBot (𝓝 (γ i'.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i' (s, t))) (e ∘ γ i'.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i' (s, t)) atTop (𝓝 (γ i'.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (realChart (fun w ↦
              associativityCenter (Real.exp (-(2 * π * L (φ (ψ (χ n))))) / 4) (τ (φ (ψ (χ n)))) i +
                associativityScale (Real.exp (-(2 * π * L (φ (ψ (χ n))))) / 4) (τ (φ (ψ (χ n))))
                  i * zero.cylindricalEndLift w) (s, 0)))) atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  -- The chain of levels with its bubble trees along the input end `i` read through
  -- `w ↦ c τₖ i + a τₖ i w`, in the positive end chart of `0`, whose end data are `H_i(t)` and
  -- `J_i(t)`.
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, h⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_realChart_add_mul
      (H := fun _ ↦ H i) (q := .zero) hH hHs hJq hJqt hJqp hJq₀ he he_inj hde
      (by simpa only [positiveEndHamiltonian_of_endSign_eq_one (fun _ ↦ H i) Puncture.endSign_zero]
        using hnd)
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun T₀ L τ u J E₀ hL hJe hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `H_i(t) dt` on the moved end, the structures are those of the
  -- end, and the moved end avoids the punctures.
  have hk (k : ℕ) := inputEnd_associativityPerturbation (Hout := Hout) (G := G) (G' := G') hH
    (hL k) (τ k) (hJe k)
  have h' := h (T := max T₀ 2)
    (c := fun k ↦ associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) i)
    (a := fun k ↦ associativityScale (Real.exp (-(2 * π * L k)) / 4) (τ k) i)
    (K := fun k ↦ associativityPerturbation H Hout G G' (L k) (τ k))
    (U := fun k ↦ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j}) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.1)
    (fun _ ↦ isOpen_forall_ne equivRealProdCLM.symm.continuous) (fun k ↦ (hk k).2.2.2) hu hfl
    hE0 hE
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_one (fun _ ↦ H i) Puncture.endSign_zero]
      using hx₁)
    (by simpa only [realChart_add_mul_positiveEndChart_zero] using hux₁)
  simpa only [Function.comp_def, realChart_add_mul_positiveEndChart_zero,
    positiveEndHamiltonian_of_endSign_eq_one (fun _ ↦ H i) Puncture.endSign_zero] using h'

end Input

/-! ### The output end -/

section Output

variable {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Solutions of the associativity family converge to a chain of levels along the output end.**
Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `Hout` be `C⁴` and of period one,
with every one-periodic orbit of the reversed Hamiltonian `-Hout(-t)` nondegenerate, let `J_∞(t)`
be structures on the tangent spaces of `M`, of period one, tamed by `ω` and `C³` in the charts of
`M`, and let `e : M → F` be an injective `C¹` map with injective differential into a
finite-dimensional normed space. Then there are `δ > 0`, `ℓ > 0` and `κ > 0` with the following
property.

Let `uₖ` be smooth solutions on the plane minus the punctures `c τₖ j` of the Floer equation of
`K_{Lₖ,τₖ} = TauCeti.Floer.associativityPerturbation H Hout G G' Lₖ τₖ` for structures `Jₖ`, with
`Lₖ > 2`, equal to `J_∞(t)` beyond the height `T₀` of the output end read through
`(s, t) ↦ φ_∞(-s, t)`, with energy over the plane minus the punctures at most `E₀ ≥ 0`, and let
every `e(uₖ(φ_∞(-s, 0)))` converge to `e(x₁(0))` as `s → ∞`, for a one-periodic orbit `x₁` of
`-Hout(-t)`. Write `Uₖ(ζ) = uₖ(φ_∞(-ζ))` for the output ends. Then there is a subsequence `φ` such
that along `φ ∘ ψ`, for every further subsequence `ψ` (written `φ` below), there are heights
`σ i n`, `i < m`, such that:

* the heights drift apart, `σ j n - σ i n → ∞` for `i < j`, and escape along the end, `σ i n → ∞`,
  all of them above `max T₀ 2 + 1`;
* every window `(σ i n, σ i n + ℓ)` of `U_(φ n)` carries energy at least `δ` for the datum
  `-Hout(-t) dt`, and for some `D` every window `(s, s + ℓ)` with `s ≥ max T₀ 2 + 1 + D` and `s`
  more than `D` from every height carries energy less than `δ`;

and there are one-periodic orbits `γ 0, γ 1, …, γ m = x₁` of `-Hout(-t)`, finite sets `Z i` of the
strip `ℝ × [0, 1)` with `#(Z i) * κ ≤ E₀`, and levels `v i` of period one in `t` such that, writing
`G i` for the complement of the translates `Z i + (0, n)`:

* `v i` is `C¹` on `G i` and solves there the Floer equation of `-Hout(-t) dt` and `J_∞(-t)`;
* the translated ends `z ↦ U_(φ n)(z + (σ i n, 0))` converge to `v i` on `G i`, locally uniformly
  after applying `e`;
* the energy density of `v i` is integrable over the strip, with energy at most `E₀`;
* the loops `t ↦ v i (s, t)` converge to `γ i` as `s → -∞` and to `γ (i + 1)` as `s → ∞`,
  pointwise in `M` and uniformly after applying `e`;
* the chain starts at the end orbit of any limit of the ends: along every further subsequence `χ`,
  if `e(U_(φ (χ n))(s, 0))` converges to `e(g(s, 0))` for all large `s`, and `e(g(s, 0))` converges
  to `e(x(0))` as `s → ∞` for a one-periodic orbit `x` of `-Hout(-t)`, then `γ 0 = x`.

With no heights, `γ 0 = x₁`. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_endChart_associativityPerturbation
    (hω : ω.IsNondegenerate) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry Hout))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 2 < L k) →
      (∀ k s t x, T₀ ≤ s → J k (endChart .inf (-s, t)) x = Jq t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ j,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
              x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
            x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
            x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x₁ : ℝ → M⦄,
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (endChart .inf (-(s, 0))))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
            (fun ζ ↦ u (φ (ψ n)) (endChart .inf (-ζ))) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
              (fun ζ ↦ u (φ (ψ n)) (endChart .inf (-ζ))) z) < ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (endChart .inf (-(z + (σ i n, 0)))))
              (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq (-y.2) (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (v i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (endChart .inf (-(s, 0)))))
              atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄,
            x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  -- The chain of levels along the output end read through the identity `w ↦ 0 + 1 w`, in its
  -- positive end chart `ζ ↦ φ_∞(-ζ)`, whose end data are `-Hout(-t)` and `J_∞(-t)`.
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, h⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_realChart_add_mul_positiveEndChart
      (H := fun _ ↦ Hout) (q := .inf) (Jq := fun t ↦ Jq (-t)) hHout hHouts
      (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
        fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
      (fun t x ↦ hJqt (-t) x) hJqp.comp_neg he he_inj hde
      (by
        simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one (fun _ ↦ Hout)
          Puncture.endSign_inf] using hnd)
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun T₀ L τ u J E₀ hL hJe hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `Hout(t) dt` on the output end, the structures are those of
  -- the end, and the output end avoids the punctures.
  have hk (k : ℕ) := outputEnd_associativityPerturbation (H := H) (G := G) (G' := G') hHout
    (hL k) (τ k) (hJe k)
  have h' := h (T := max T₀ 2) (c := fun _ ↦ 0) (a := fun _ ↦ 1)
    (K := fun k ↦ associativityPerturbation H Hout G G' (L k) (τ k))
    (U := fun k ↦ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j}) (fun _ ↦ one_ne_zero)
    (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun _ ↦ isOpen_forall_ne equivRealProdCLM.symm.continuous) (fun k ↦ (hk k).2.2) hu hfl
    hE0 hE
    (by
      simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one (fun _ ↦ Hout)
        Puncture.endSign_inf] using hx₁)
    (by
      simpa only [TauCeti.Complex.realChart_zero_add_one_mul, positiveEndChart_apply,
        Puncture.endSign_inf, neg_one_smul] using hux₁)
  simpa only [Function.comp_def, TauCeti.Complex.realChart_zero_add_one_mul,
    positiveEndChart_apply, Puncture.endSign_inf, neg_one_smul,
    positiveEndHamiltonian_of_endSign_eq_neg_one (fun _ ↦ Hout) Puncture.endSign_inf] using h'

/-- **Solutions of the associativity family converge to a chain of levels along the output end,
with a bubble tree at every bubbling point of every level.** Under the hypotheses of
`exists_pos_forall_exists_strictMono_forall_levels_endChart_associativityPerturbation`, with
moreover every end structure `J_∞(t)` a smooth almost complex structure, there are `δ > 0`,
`ℓ > 0` and `κ > 0` such that the chain of levels of that theorem, found along a subsequence `φ`
and persisting along `φ ∘ ψ` for every further subsequence `ψ`, carries masses `μ j` at the
bubbling points of its levels: writing `Z j` for the bubbling points of the level `v j` and
`wₙ(z) = u_(φ (ψ n))(φ_∞(-(z + (σ j n, 0))))` for the translated output ends,

* every point `z ∈ Z j` carries a mass `μ j z ≥ κ`: for small `ε > 0` the energies of `wₙ` over
  `B_ε(z)` for the datum `-Hout(-t) dt` converge to `μ j z` plus the energy of `v j` over the
  punctured disc, and `∫_{ℝ × [0, 1)} ρ(v j) + ∑ μ j z ≤ E₀`;
* every point `z = (s, t) ∈ Z j` carries a bubble tree of mass `μ j z` along `wₙ`, for the smooth
  structure `J_∞(-t)` frozen at `z`, with a mass gap `η > 0` (`TauCeti.SmoothTwoForm.IsBubbleTree`).
-/
theorem exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_endChart_associativity
    (hω : ω.IsNondegenerate) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry Hout))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (hJq₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jq t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 2 < L k) →
      (∀ k s t x, T₀ ≤ s → J k (endChart .inf (-s, t)) x = Jq t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ j,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
              x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
            x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
            x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x₁ : ℝ → M⦄,
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (endChart .inf (-(s, 0))))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
            (fun ζ ↦ u (φ (ψ n)) (endChart .inf (-ζ))) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
              (fun ζ ↦ u (φ (ψ n)) (endChart .inf (-ζ))) z) < ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (endChart .inf (-(z + (σ i n, 0)))))
              (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq (-y.2) (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (v i))
              (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i, κ ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in Metric.ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
                  (fun w ↦ u (φ (ψ n)) (endChart .inf (-(w + (σ i n, 0))))) y) atTop
              (𝓝 (μ i z + ∫ y in Metric.ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w x ↦ -Hout (-w.2) x) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (v i) y) +
                ∑ z ∈ Z i, μ i z ≤ E₀ ∧
            (∀ z ∈ Z i, ∃ J₀ : SmoothAlmostComplexStructure I M,
              (∀ x v, Jq (-z.2) x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w x ↦ -Hout (-w.2) x) J₀ e η
                (fun n w ↦ u (φ (ψ n)) (endChart .inf (-(w + (σ i n, 0))))) (fun _ ↦ 0)
                (fun _ ↦ 1) z (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (endChart .inf (-(s, 0)))))
              atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄,
            x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  -- The chain of levels with its bubble trees along the output end read through the identity
  -- `w ↦ 0 + 1 w`, in its positive end chart `ζ ↦ φ_∞(-ζ)`, whose end data are `-Hout(-t)` and
  -- `J_∞(-t)`.
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, h⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_realChart_add_mul
      (H := fun _ ↦ Hout) (q := .inf) (Jq := fun t ↦ Jq (-t)) hHout hHouts
      (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJq α) contDiff_neg
        fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
      (fun t x ↦ hJqt (-t) x) hJqp.comp_neg (fun t ↦ hJq₀ (-t)) he he_inj hde
      (by
        simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one (fun _ ↦ Hout)
          Puncture.endSign_inf] using hnd)
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun T₀ L τ u J E₀ hL hJe hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- Beyond `max T₀ 2` the data are `Hout(t) dt` on the output end, the structures are those of
  -- the end, and the output end avoids the punctures.
  have hk (k : ℕ) := outputEnd_associativityPerturbation (H := H) (G := G) (G' := G') hHout
    (hL k) (τ k) (hJe k)
  have h' := h (T := max T₀ 2) (c := fun _ ↦ 0) (a := fun _ ↦ 1)
    (K := fun k ↦ associativityPerturbation H Hout G G' (L k) (τ k))
    (U := fun k ↦ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j}) (fun _ ↦ one_ne_zero)
    (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun _ ↦ isOpen_forall_ne equivRealProdCLM.symm.continuous) (fun k ↦ (hk k).2.2) hu hfl
    hE0 hE
    (by
      simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one (fun _ ↦ Hout)
        Puncture.endSign_inf] using hx₁)
    (by
      simpa only [TauCeti.Complex.realChart_zero_add_one_mul, positiveEndChart_apply,
        Puncture.endSign_inf, neg_one_smul] using hux₁)
  simpa only [Function.comp_def, TauCeti.Complex.realChart_zero_add_one_mul,
    positiveEndChart_apply, Puncture.endSign_inf, neg_one_smul,
    positiveEndHamiltonian_of_endSign_eq_neg_one (fun _ ↦ Hout) Puncture.endSign_inf] using h'

end Output

/-! ### All four ends along one subsequence -/

section Assembly

variable {Jin : Fin 3 → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- One extraction for the input ends and the output end. Let `P i` be properties of extractions,
for `i` in a finite type, each preserved by passing to a further extraction, and `Q` one more
property. If every extraction has a further extraction with each `P i`, and one with `Q`, then a
single extraction has every `P i` and `Q`: the ends `i` are served first
(`TauCeti.extraction_forall_of_finite`), and `Q` last. -/
private theorem exists_strictMono_forall_and_of_comp {ι : Type*} [Finite ι]
    {P : ι → (ℕ → ℕ) → Prop} {Q : (ℕ → ℕ) → Prop}
    (hP : ∀ i (θ : ℕ → ℕ), StrictMono θ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ P i (θ ∘ φ))
    (hP' : ∀ i (θ φ : ℕ → ℕ), StrictMono φ → P i θ → P i (θ ∘ φ))
    (hQ : ∀ θ : ℕ → ℕ, StrictMono θ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ Q (θ ∘ φ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ i, P i φ) ∧ Q φ := by
  obtain ⟨θ, hθ, hPθ⟩ := extraction_forall_of_finite hP hP'
  obtain ⟨φ, hφ, hQφ⟩ := hQ θ hθ
  exact ⟨θ ∘ φ, hθ.comp hφ, fun i ↦ hP' i θ φ hφ (hPθ i), hQφ⟩

/-- **Solutions of the associativity family converge to chains of levels along all four ends at
once.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let the Hamiltonians `H_i`
of the input ends and `Hout` of the output end be `C⁴` and of period one, with every one-periodic
orbit of every `H_i` and of the reversed Hamiltonian `-Hout(-t)` nondegenerate, let the end
structures `J_i(t)` and `J_∞(t)` be of period one, tamed by `ω` and `C³` in the charts of `M`, and
let `e : M → F` be an injective `C¹` map with injective differential into a finite-dimensional
normed space. Then there are constants `δ_i, ℓ_i, κ_i > 0` for the input end `i` and
`δ', ℓ', κ' > 0` for the output end, depending only on the end data, with the following property.

Let `uₖ` be smooth solutions on the plane minus the punctures `c τₖ j` of the Floer equation of
`K_{Lₖ,τₖ} = TauCeti.Floer.associativityPerturbation H Hout G G' Lₖ τₖ` for structures `Jₖ`, with
`Lₖ > 2` and energy over the plane minus the punctures at most `E₀ ≥ 0`, which beyond the height
`T₀` are `J_i(t)` on the end lift `z ↦ c τₖ i + a τₖ i φ₀(z)` of every input end `i` and `J_∞(t)`
on the output end read through `(s, t) ↦ φ_∞(-s, t)`. Let their ends converge at `t = 0`, after
applying `e`, to one-periodic orbits: to an orbit `x_i` of `H_i` along the input end `i`, and to an
orbit `x_∞` of `-Hout(-t)` along the output end. Then there is one subsequence `φ` such that along
`φ ∘ ψ`, for every further subsequence `ψ`, the conclusions of
`exists_pos_forall_exists_strictMono_forall_levels_realChart_associativityPerturbation` at every
input end and of
`exists_pos_forall_exists_strictMono_forall_levels_endChart_associativityPerturbation` at the
output end hold with the constants of each end: along each end the solutions break into a chain of
levels, Floer cylinders of the end data between one-periodic orbits ending at the end orbit of the
solutions, at heights above `max T₀ 2 + 1` drifting apart and escaping along the end, at which
windows carry energy at least the `δ` of that end while windows far from all heights carry less,
each chain starting at the end orbit of any limit along that end. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_associativityPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H i)))
    (hJin : ∀ i α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (Jin i))
      (univ ×ˢ (extChartAt I α).target))
    (hJint : ∀ i t x, (hω.symplecticFormAt x).Tames (Jin i t x))
    (hJinp : ∀ i, Periodic (Jin i) 1) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry Hout))
    (hJout : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jout)
      (univ ×ˢ (extChartAt I α).target))
    (hJoutt : ∀ t x, (hω.symplecticFormAt x).Tames (Jout t x)) (hJoutp : Periodic Jout 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ i, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (H i t)) 0 1) (x 0))
    (hndout : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 0 1) (x 0)) :
    ∃ δ ℓ κ : Fin 3 → ℝ, (∀ i, 0 < δ i ∧ 0 < ℓ i ∧ 0 < κ i) ∧ ∃ δ' > 0, ∃ ℓ' > 0, ∃ κ' > 0,
      ∀ ⦃T₀ : ℝ⦄ ⦃L τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 2 < L k) →
      (∀ i k s t x, T₀ ≤ s →
        J k (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L k)) / 4) (τ k) i *
            zero.cylindricalEndLift z) (s, t)) x = Jin i t x) →
      (∀ k s t x, T₀ ≤ s → J k (endChart .inf (-s, t)) x = Jout t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ j,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
              x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
            x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
            x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x : Fin 3 → ℝ → M⦄ ⦃x' : ℝ → M⦄,
      (∀ i, x i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1) →
      x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1 →
      (∀ i k, Tendsto (fun s ↦ e (u k (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L k)) / 4) (τ k) i *
            zero.cylindricalEndLift z) (s, 0)))) atTop (𝓝 (e (x i 0)))) →
      (∀ k, Tendsto (fun s ↦ e (u k (endChart .inf (-(s, 0))))) atTop (𝓝 (e (x' 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ i ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i' j', i' < j' → Tendsto (fun n ↦ σ j' n - σ i' n) atTop atTop) ∧
        (∀ i', Tendsto (σ i') atTop atTop) ∧ (∀ i' n, max T₀ 2 + 1 < σ i' n) ∧
        (∀ i' n, ENNReal.ofReal (δ i) ≤ ∫⁻ z in Ioo (σ i' n) (σ i' n + ℓ i) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
            (fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
              associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                  zero.cylindricalEndLift w) z)) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i', D < |s - σ i' n|) →
          ∫⁻ z in Ioo s (s + ℓ i) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
              (fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
                associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                  associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                    zero.cylindricalEndLift w) z)) z) < ENNReal.ofReal (δ i)) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x i ∧
          (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1) ∧
          (∀ i', (Z i' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i').card * κ i ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i') {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i'} ∧
            (∀ s t, v i' (s, t + 1) = v i' (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
                associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                  associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                    zero.cylindricalEndLift w) (z + (σ i' n, 0))))
              (e ∘ v i') atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i'} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i'},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jin i y.2 (v i' y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H i w.2) (v i') y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) (v i'))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
              (v i') y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i' (s, t))) (e ∘ γ i'.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i' (s, t)) atBot (𝓝 (γ i'.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i' (s, t))) (e ∘ γ i'.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i' (s, t)) atTop (𝓝 (γ i'.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (realChart (fun w ↦
              associativityCenter (Real.exp (-(2 * π * L (φ (ψ (χ n))))) / 4) (τ (φ (ψ (χ n)))) i +
                associativityScale (Real.exp (-(2 * π * L (φ (ψ (χ n))))) / 4) (τ (φ (ψ (χ n))))
                  i * zero.cylindricalEndLift w) (s, 0)))) atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃y : ℝ → M⦄, y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ 0 = y) ∧
      ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ') ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
            (fun ζ ↦ u (φ (ψ n)) (endChart .inf (-ζ))) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ') ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
              (fun ζ ↦ u (φ (ψ n)) (endChart .inf (-ζ))) z) < ENNReal.ofReal δ') ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x' ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ' ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (endChart .inf (-(z + (σ i n, 0)))))
              (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jout (-y.2) (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (v i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (endChart .inf (-(s, 0)))))
              atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃y : ℝ → M⦄,
            y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ 0 = y := by
  choose δ hδ ℓ hℓ κ hκ hin using fun i ↦
    hω.exists_pos_forall_exists_strictMono_forall_levels_realChart_associativityPerturbation
      (Hout := Hout) (G := G) (G' := G') (i := i) (hH i) (hHs i) (hJin i) (hJint i) (hJinp i) he
      he_inj hde (hnd i)
  obtain ⟨δ', hδ', ℓ', hℓ', κ', hκ', hout⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_endChart_associativityPerturbation
      (H := H) (G := G) (G' := G') hHout hHouts hJout hJoutt hJoutp he he_inj hde hndout
  refine ⟨δ, ℓ, κ, fun i ↦ ⟨hδ i, hℓ i, hκ i⟩, δ', hδ', ℓ', hℓ', κ', hκ',
    fun T₀ L τ u J E₀ hL hJe hJe' hu hfl hE0 hE x x' hx hx' hux hux' ↦ ?_⟩
  -- One extraction serves the four ends: along every subsequence `θ`, each end has its chain
  -- along a further subsequence, and the chain persists along every subsequence of that one.
  refine exists_strictMono_forall_and_of_comp (fun i θ _ ↦ ?_)
    (fun i θ φ hφ h ψ hψ ↦ h (hφ.comp hψ)) fun θ _ ↦ ?_
  · exact hin i (L := fun k ↦ L (θ k)) (τ := fun k ↦ τ (θ k)) (u := fun k ↦ u (θ k))
      (J := fun k ↦ J (θ k)) (fun k ↦ hL (θ k)) (fun k ↦ hJe i (θ k)) (fun k ↦ hu (θ k))
      (fun k ↦ hfl (θ k)) hE0 (fun k ↦ hE (θ k)) (hx i) fun k ↦ hux i (θ k)
  · exact hout (L := fun k ↦ L (θ k)) (τ := fun k ↦ τ (θ k)) (u := fun k ↦ u (θ k))
      (J := fun k ↦ J (θ k)) (fun k ↦ hL (θ k)) (fun k ↦ hJe' (θ k)) (fun k ↦ hu (θ k))
      (fun k ↦ hfl (θ k)) hE0 (fun k ↦ hE (θ k)) hx' fun k ↦ hux' (θ k)

/-- **Solutions of the associativity family converge to chains of levels along all four ends at
once, with a bubble tree at every bubbling point of every level.** Under the hypotheses of
`exists_pos_forall_exists_strictMono_forall_levels_associativityPerturbation`, with moreover every
end structure `J_i(t)` and `J_∞(t)` a smooth almost complex structure, there are constants
`δ_i, ℓ_i, κ_i > 0` for the input end `i` and `δ', ℓ', κ' > 0` for the output end, depending only
on the end data, and one subsequence `φ` such that along `φ ∘ ψ`, for every further subsequence
`ψ`, the conclusions of
`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_realChart_associativity` at
every input end and of
`exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_endChart_associativity` at the
output end hold with the constants of each end: along each end the solutions break into a chain of
levels as in `exists_pos_forall_exists_strictMono_forall_levels_associativityPerturbation`, and
every bubbling point `z = (s, t)` of every level carries a mass at least the `κ` of that end, the
energy lost there, with the energy of the level and the masses of its bubbling points together at
most `E₀`, and a bubble tree of that mass for the smooth structure frozen at `z`, `J_i(t)` on the
input end `i` and `J_∞(-t)` on the output end. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_associativityPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H i)))
    (hJin : ∀ i α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (Jin i))
      (univ ×ˢ (extChartAt I α).target))
    (hJint : ∀ i t x, (hω.symplecticFormAt x).Tames (Jin i t x))
    (hJinp : ∀ i, Periodic (Jin i) 1)
    (hJin₀ : ∀ i t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jin i t x v = J₀ x v)
    (hHout : Periodic Hout 1) (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry Hout))
    (hJout : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jout)
      (univ ×ˢ (extChartAt I α).target))
    (hJoutt : ∀ t x, (hω.symplecticFormAt x).Tames (Jout t x)) (hJoutp : Periodic Jout 1)
    (hJout₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jout t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ i, ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (H i t)) 0 1) (x 0))
    (hndout : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 0 1) (x 0)) :
    ∃ δ ℓ κ : Fin 3 → ℝ, (∀ i, 0 < δ i ∧ 0 < ℓ i ∧ 0 < κ i) ∧ ∃ δ' > 0, ∃ ℓ' > 0, ∃ κ' > 0,
      ∀ ⦃T₀ : ℝ⦄ ⦃L τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 2 < L k) →
      (∀ i k s t x, T₀ ≤ s →
        J k (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L k)) / 4) (τ k) i *
            zero.cylindricalEndLift z) (s, t)) x = Jin i t x) →
      (∀ k s t x, T₀ ≤ s → J k (endChart .inf (-s, t)) x = Jout t x) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z : ℝ × ℝ | ∀ j,
        equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
              x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) j},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
            x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' (L k) (τ k) (equivRealProdCLM.symm z)
            x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∀ ⦃x : Fin 3 → ℝ → M⦄ ⦃x' : ℝ → M⦄,
      (∀ i, x i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1) →
      x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1 →
      (∀ i k, Tendsto (fun s ↦ e (u k (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L k)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L k)) / 4) (τ k) i *
            zero.cylindricalEndLift z) (s, 0)))) atTop (𝓝 (e (x i 0)))) →
      (∀ k, Tendsto (fun s ↦ e (u k (endChart .inf (-(s, 0))))) atTop (𝓝 (e (x' 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ i ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i' j', i' < j' → Tendsto (fun n ↦ σ j' n - σ i' n) atTop atTop) ∧
        (∀ i', Tendsto (σ i') atTop atTop) ∧ (∀ i' n, max T₀ 2 + 1 < σ i' n) ∧
        (∀ i' n, ENNReal.ofReal (δ i) ≤ ∫⁻ z in Ioo (σ i' n) (σ i' n + ℓ i) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
            (fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
              associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                  zero.cylindricalEndLift w) z)) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i', D < |s - σ i' n|) →
          ∫⁻ z in Ioo s (s + ℓ i) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
              (fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
                associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                  associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                    zero.cylindricalEndLift w) z)) z) < ENNReal.ofReal (δ i)) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          γ (Fin.last m) = x i ∧
          (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1) ∧
          (∀ i', (Z i' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i').card * κ i ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i') {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i'} ∧
            (∀ s t, v i' (s, t + 1) = v i' (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (realChart (fun w ↦
                associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                  associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                    zero.cylindricalEndLift w) (z + (σ i' n, 0))))
              (e ∘ v i') atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i'} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i'},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jin i y.2 (v i' y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H i w.2) (v i') y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) (v i'))
              (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i', κ i ≤ μ i' z) ∧
            (∀ z ∈ Z i', ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in Metric.ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
                  (fun w ↦ u (φ (ψ n)) (realChart (fun w ↦
                    associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                      associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                        zero.cylindricalEndLift w) (w + (σ i' n, 0)))) y) atTop
              (𝓝 (μ i' z + ∫ y in Metric.ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ H i w.2) (v i') y))) ∧
            (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2)
              (v i') y) + ∑ z ∈ Z i', μ i' z ≤ E₀ ∧
            (∀ z ∈ Z i', ∃ J₀ : SmoothAlmostComplexStructure I M,
              (∀ x v, Jin i z.2 x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ H i w.2) J₀ e η
                (fun n w ↦ u (φ (ψ n)) (realChart (fun w ↦
                  associativityCenter (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i +
                    associativityScale (Real.exp (-(2 * π * L (φ (ψ n)))) / 4) (τ (φ (ψ n))) i *
                      zero.cylindricalEndLift w) (w + (σ i' n, 0))))
                (fun _ ↦ 0) (fun _ ↦ 1) z (μ i' z)) ∧
            TendstoUniformly (fun s t ↦ e (v i' (s, t))) (e ∘ γ i'.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i' (s, t)) atBot (𝓝 (γ i'.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i' (s, t))) (e ∘ γ i'.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i' (s, t)) atTop (𝓝 (γ i'.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (realChart (fun w ↦
              associativityCenter (Real.exp (-(2 * π * L (φ (ψ (χ n))))) / 4) (τ (φ (ψ (χ n)))) i +
                associativityScale (Real.exp (-(2 * π * L (φ (ψ (χ n))))) / 4) (τ (φ (ψ (χ n))))
                  i * zero.cylindricalEndLift w) (s, 0)))) atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃y : ℝ → M⦄, y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ 0 = y) ∧
      ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ' ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ') ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
            (fun ζ ↦ u (φ (ψ n)) (endChart .inf (-ζ))) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ') ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
              (fun ζ ↦ u (φ (ψ n)) (endChart .inf (-ζ))) z) < ENNReal.ofReal δ') ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          γ (Fin.last m) = x' ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ' ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (endChart .inf (-(z + (σ i n, 0)))))
              (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jout (-y.2) (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (v i))
              (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i, κ' ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in Metric.ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
                  (fun w ↦ u (φ (ψ n)) (endChart .inf (-(w + (σ i n, 0))))) y) atTop
              (𝓝 (μ i z + ∫ y in Metric.ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w x ↦ -Hout (-w.2) x) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x) (v i) y) +
                ∑ z ∈ Z i, μ i z ≤ E₀ ∧
            (∀ z ∈ Z i, ∃ J₀ : SmoothAlmostComplexStructure I M,
              (∀ x v, Jout (-z.2) x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w x ↦ -Hout (-w.2) x) J₀ e η
                (fun n w ↦ u (φ (ψ n)) (endChart .inf (-(w + (σ i n, 0))))) (fun _ ↦ 0)
                (fun _ ↦ 1) z (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (endChart .inf (-(s, 0)))))
              atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃y : ℝ → M⦄,
            y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (y 0))) → γ 0 = y := by
  choose δ hδ ℓ hℓ κ hκ hin using fun i ↦
    hω.exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_realChart_associativity
      (Hout := Hout) (G := G) (G' := G') (i := i) (hH i) (hHs i) (hJin i) (hJint i) (hJinp i)
      (hJin₀ i) he he_inj hde (hnd i)
  obtain ⟨δ', hδ', ℓ', hℓ', κ', hκ', hout⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_endChart_associativity
      (H := H) (G := G) (G' := G') hHout hHouts hJout hJoutt hJoutp hJout₀ he he_inj hde hndout
  refine ⟨δ, ℓ, κ, fun i ↦ ⟨hδ i, hℓ i, hκ i⟩, δ', hδ', ℓ', hℓ', κ', hκ',
    fun T₀ L τ u J E₀ hL hJe hJe' hu hfl hE0 hE x x' hx hx' hux hux' ↦ ?_⟩
  -- One extraction serves the four ends: along every subsequence `θ`, each end has its chain with
  -- its trees along a further subsequence, persisting along every subsequence of that one.
  refine exists_strictMono_forall_and_of_comp (fun i θ _ ↦ ?_)
    (fun i θ φ hφ h ψ hψ ↦ h (hφ.comp hψ)) fun θ _ ↦ ?_
  · exact hin i (L := fun k ↦ L (θ k)) (τ := fun k ↦ τ (θ k)) (u := fun k ↦ u (θ k))
      (J := fun k ↦ J (θ k)) (fun k ↦ hL (θ k)) (fun k ↦ hJe i (θ k)) (fun k ↦ hu (θ k))
      (fun k ↦ hfl (θ k)) hE0 (fun k ↦ hE (θ k)) (hx i) fun k ↦ hux i (θ k)
  · exact hout (L := fun k ↦ L (θ k)) (τ := fun k ↦ τ (θ k)) (u := fun k ↦ u (θ k))
      (J := fun k ↦ J (θ k)) (fun k ↦ hL (θ k)) (fun k ↦ hJe' (θ k)) (fun k ↦ hu (θ k))
      (fun k ↦ hfl (θ k)) hE0 (fun k ↦ hE (θ k)) hx' fun k ↦ hux' (θ k)

end Assembly

end TauCeti.SmoothTwoForm.IsNondegenerate
