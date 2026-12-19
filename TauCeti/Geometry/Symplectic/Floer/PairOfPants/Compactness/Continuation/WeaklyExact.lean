/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.Bubble
import TauCeti.Geometry.Symplectic.Floer.Tameness

/-!
# Compactness of the pair-of-pants continuation family in a closed weakly exact manifold

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians, and
the homotopy that proves it counts the pairs of pants with continuation necks on their ends: the
perturbations `K_{L(p)} = TauCeti.Floer.pairOfPantsContinuationPerturbation G H (L p)` on
`S = ℂ ∖ {0, 1}`, with necks at the positions `L(p)` from the inner Hamiltonians `G_q` to the outer
ones `H_q`, for parameters `p` in a finite-dimensional real normed space `P`, with structures
`J_p`. Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, its
integral over every sphere vanishing (`TauCeti.IsWeaklyExact`), as for the symplectic form of a
closed symplectically aspherical manifold.

In general, smooth solutions `uₖ` for parameters `pₖ` in a compact window `C ⊆ P`, of bounded
topological energy, have a subsequence converging in `C¹` off a finite set `Z` of bubbling points,
and every point of `Z` carries a bubble: a plane holomorphic for the structure frozen at the limit
parameter and the bubbling point, whose area lies between a positive quantum and the mass lost
there (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_pantsContinuation`). In a weakly
exact manifold such a plane of finite area has area zero
(`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_eval₂_eq_zero_of_isWeaklyExact`), so `Z` is
empty and no sphere bubbles off. This file draws the consequence, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`.

* **Compactness without bubbling**
  (`exists_tendstoLocallyUniformlyOn_comp_subseq_pantsContinuation_of_isWeaklyExact`). Along a
  subsequence the parameters converge to some `p₀ ∈ C`, the energy densities are bounded on
  compact subsets of `S`, and the solutions converge in `C¹` on compact subsets of the whole pair
  of pants to a `C¹` solution `v` for the limit datum `K_{L(p₀)}`, `J_{p₀}`, whose energy is at
  most the topological energy bound plus the bounds of the end Hamiltonians and their differences.

The energy may still escape along the three ends, where Floer cylinders break off; that breaking
is not treated here, and neither is the limit of neck positions going to infinity, which leaves
every compact window.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E X M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace X M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {G H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- **Compactness of the pair-of-pants continuation family in a closed weakly exact manifold.**
Let `ω` be a nondegenerate two-form on a closed manifold `M` that is weakly exact, let `G_q`, `H_q`
be period-one `C³` Hamiltonians with `|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ Δ_q`, and let the neck
positions `L(p)` depend `C³` on a parameter `p` in a finite-dimensional real normed space `P`. Let
`J_p(z, x)` be structures under the hypotheses of the compactness theorem with bubbles
(`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_pantsContinuation`): `C²` in the
charts of `M` on an open set `W ⊇ C × S` for a compact window `C ⊆ P`, tamed by `ω` at the points of
`W` lying over `S` (uniform tameness over compact subsets follows, `M` being compact), beyond `T₀`
independent of `p` in the end coordinates of each end, with every frozen structure `J_p(z, ·)`,
`p ∈ C`, `z ∈ S`, a smooth almost complex structure; and `e : M → F` is an injective `C¹` map into a
normed space, such as the Whitney embedding. Let `uₖ` be smooth solutions of
`(du - X_{K_{L(pₖ)}})^{0,1} = 0` on `S` for `J_{pₖ}(z, u)` and parameters `pₖ ∈ C`, whose end loops
converge pointwise to loops `xₖ q`, whose symplectic area densities are integrable over `S`, and
whose topological energy `∫_S uₖ^*ω + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt` is at most `A`. Then no bubbling
occurs: there are a subsequence `φ`, a limit parameter `p₀ ∈ C` of the `p_{φ n}` and a map `v` such
that, along `φ`,

* the energy densities are uniformly bounded on every compact subset of `S`;
* `v` is `C¹` on `S`, and the solutions converge to `v` on `S`, locally uniformly after applying
  `e`, and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ u_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `S` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation for `K_{L(p₀)}`, `J_{p₀}` on `S`, with integrable energy density
  and energy at most `A + ∑ q, (B_q + Δ_q)`. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_pantsContinuation_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hωW : IsWeaklyExact ω.val) (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1) (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {L : P → Puncture → ℝ} (hL : ContDiff ℝ 3 L)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ q ∈ W, q.2 ∈ thricePuncturedSphereReal → ∀ x,
      (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJ₀ : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal,
      ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p z x v = J₀ x v)
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {p : ℕ → P} {u : ℕ → ℝ × ℝ → M} {x : ℕ → Puncture → ℝ → M} {A : ℝ} (hpC : ∀ k, p k ∈ C)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
            x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
            x Complex.I)
          (u k) z).toLinearMap)
    (hx : ∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t)))
    (harea : ∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (htop : ∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
      ∃ v : ℝ × ℝ → M,
        (∀ L'', IsCompact L'' → L'' ⊆ thricePuncturedSphereReal → ∃ A', ∀ n, ∀ y ∈ L'',
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v thricePuncturedSphereReal ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          thricePuncturedSphereReal ∧
        (∀ z ∈ thricePuncturedSphereReal, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          (thricePuncturedSphereReal ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ thricePuncturedSphereReal,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
                x 1)
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
                x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x
            Complex.I) v)
          thricePuncturedSphereReal ∧
        ∫ y in thricePuncturedSphereReal, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x
            Complex.I)
          v y ≤ A + ∑ q, (B q + Δ q) := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  -- Uniform tameness over compact subsets of `W` follows from tameness, `M` being compact.
  have hJc (D : Set (P × (ℝ × ℝ))) (hD : IsCompact D) (hDW : D ⊆ W)
      (hDS : ∀ q ∈ D, q.2 ∈ thricePuncturedSphereReal) : ∃ κ > 0, ∀ q ∈ D, ∀ x v,
        κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v) := by
    obtain ⟨κ, hκ, h⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le (J := uncurry J) hD
      isCompact_univ (fun α _ ↦ (hJ α).continuousOn.mono (prod_mono hDW subset_rfl))
      (fun q hq x _ ↦ hJt q (hDW hq) (hDS q hq) x) he
    exact ⟨κ, hκ, fun q hq x ↦ h q hq x (mem_univ x)⟩
  obtain ⟨_, -, κ, hκ, hcomp⟩ :=
    hω.exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_pantsContinuation hG hH hGs
      hHs hGB hHB hΔ hL hW hC hCW hJ hJt hJc hJ₀ hJe he he_inj
  -- The energy densities are integrable, since the solutions have converging end loops and
  -- integrable area densities.
  have hint (k : ℕ) := hω.integrableOn_floerEnergyDensity_pairOfPantsContinuationPerturbation hG hH
    (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num)) hHB
    ((hu k).of_le (by norm_num)) (hx k) (harea k) (J := fun z ↦ J (p k) z (u k z))
    (fun z hz ↦ hJt (p k, z) (hCW ⟨hpC k, hz⟩) hz _) (hfl k)
  obtain ⟨φ, hφ, p₀, hp₀, hpφ, Z, v, m, hZS, -, -, hbd, hv, hconv, hpt, hdconv, hvfl, hint_v, -,
    -, hvE, hbub⟩ := hcomp hpC hu hfl hx hint harea htop
  -- A bubbling point `z` would carry a bubble of area at least the quantum `κ(p₀, z) > 0` and at
  -- most the mass lost at `z`, but a bubble of finite area has area zero in a weakly exact
  -- manifold.
  have hZ : Z = ∅ := Finset.eq_empty_of_forall_notMem fun z hz ↦ by
    obtain ⟨-, -, -, w, -, -, -, -, -, hw, hwhol, hκw, hwm⟩ := hbub z hz
    exact (hκ p₀ hp₀ z (hZS hz)).not_ge (hω.nonpos_of_ofReal_le_lintegral_eval₂_of_isWeaklyExact hωW
      (hJt (p₀, z) (hCW ⟨hp₀, hZS hz⟩) (hZS hz)) (hJ₀ p₀ hp₀ z (hZS hz)) (hw.of_le (by simp)) hwhol
      (hwm.trans_lt ENNReal.ofReal_lt_top).ne hκw)
  subst hZ
  simp only [Finset.coe_empty, sdiff_empty] at hbd hv hconv hpt hdconv hvfl hint_v
  simp only [Finset.coe_empty, sdiff_empty, Finset.sum_empty, add_zero] at hvE
  exact ⟨φ, hφ, p₀, hp₀, hpφ, v, hbd, hv, hconv, hpt, hdconv, hvfl, hint_v, hvE⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
