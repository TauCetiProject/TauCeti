/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.LimitOrbit
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Regularity
import TauCeti.Geometry.Symplectic.Floer.Tameness

/-!
# The Floer cylinder breaking off along a long neck in a closed manifold

When the necks of a family of Floer data on a punctured surface stretch, each neck is a long
finite cylinder `0 ≤ s ≤ Lₖ`, `Lₖ → ∞`, carrying the cylindrical data `H_t dt` and `J_t` of a
Hamiltonian `H` of period one in time. A solution of the family restricts to a Floer solution on the
neck, and read at a height `Rₖ` with `Rₖ → ∞` and `Lₖ - Rₖ → ∞` it is a Floer solution on the band
`σₖ ≤ s ≤ τₖ`, with `σₖ = -Rₖ → -∞` and `τₖ = Lₖ - Rₖ → ∞`. These are the levels of the broken limit
that lie between the pieces of the surface. Some necks carry a continuation homotopy from one
Hamiltonian to another instead, such as the necks on the ends of the pair-of-pants continuation
family; read at the position of the homotopy, they are solutions on such bands of data which are
cylindrical for `s ≤ 0` and for `s ≥ 1`.

This file shows that such solutions break off a cylinder between two orbits. Let `ω` be a
nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed symplectic
manifold, and let `K = K_s ds + K_t dt` and `J(z, x)` be Floer data of period one in `t` which are
the cylindrical data `H₀(t) dt`, `J₀(t)` for `s ≤ a` and `H₁(t) dt`, `J₁(t)` for `s ≥ b`. Let `uₖ`
be smooth maps of period one in `t` solving the Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)`
on the bands `σₖ ≤ s ≤ τₖ`, with Floer energy at most `E` over the rectangles
`[σₖ, τₖ] × [0, 1)`. Fix an injective immersion `e : M → F` into a finite-dimensional normed space,
such as a Whitney embedding. Then a subsequence converges, locally uniformly after applying `e`,
off the translates `Z + (0, n)` of a finite set `Z` of bubbling points, for a threshold `δ > 0`
depending only on the data, to a `C¹` solution `v` of the Floer equation of `K` and `J` on the
whole cylinder off those translates, whose energy plus `#Z * δ` is at most `E`. When the
`1`-periodic orbits of `H₀` and `H₁` are nondegenerate, `v` runs from an orbit `x₋` of `H₀` at
`s → -∞` to an orbit `x₊` of `H₁` at `s → ∞`: the loops `t ↦ v(s, t)` converge to them, pointwise in
`M` and uniformly after applying `e`. In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_of_ends`: the theorem
  for data cylindrical near the two ends;
* `exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_cylindrical`: its case
  `a = b`, `H₀ = H₁ = H`, `J₀ = J₁`, the Floer cylinders breaking off along a neck with the data
  `H_t dt` and `J_t`.

The case of continuation homotopies is
`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Neck`.

No member of the sequence need be a solution on the whole cylinder. The compactness and the energy
of the limit come from the theorem for solutions on bands with data independent of `s` near the
ends, and the orbits at the two ends from the limit-orbit theorems for solutions off the
translates of a finite set with data cylindrical near an end, all in the same namespace:
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc`,
`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates_of_ends` and
`exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates_of_ends`. The end
structures are uniformly tame with respect to `e` by periodicity in `t`
(`exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic`).
The limit may be stationary, when no energy is caught at the chosen heights. Choosing the heights so
that no energy is lost between the levels, and the bubbles at the points of `Z`, are not treated
here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

omit [I.Boundaryless] [FiniteDimensional ℝ F] in
/-- The restriction `J'(t) = J(a, t)` of a family of almost complex structures tamed by `ω` and of
period one in `t` to a circle `s = a`, when it is continuous in the charts of `M`, is uniformly tame
with respect to a `C¹` map `e : M → F`. -/
private theorem exists_pos_forall_mul_norm_mvfderiv_sq_le_of_eq (hω : ω.IsNondegenerate)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    {J' : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ' : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α J')
      (univ ×ˢ (extChartAt I α).target))
    {a : ℝ} (hJa : ∀ t, J (a, t) = J' t) (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ c > 0, ∀ t x (v : TangentSpace I x),
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' t x v) := by
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic one_pos
    (fun t ↦ by rw [← hJa, ← hJa, hJper]) isCompact_univ
    (fun α _ ↦ (hJ' α).continuousOn.mono fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t _ x _ ↦ hJa t ▸ hJt (a, t) x) he
  exact ⟨c, hc, fun t x ↦ hJc t x (mem_univ x)⟩

/-- **Solutions on long necks with data cylindrical near the ends break off a cylinder between two
orbits.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, and let
`K = K_s ds + K_t dt` and `J(z, x)` be Floer data on the cylinder, of period one in `t`, `C³` and
`C²` in the charts of `M`, with every `J(z, ·)` tamed by `ω`. Suppose that for `s ≤ a` they are
the cylindrical data `H₀(t) dt` and `J₀(t)`, and for `s ≥ b` the cylindrical data `H₁(t) dt` and
`J₁(t)`, where `H₀`, `H₁` are `C⁴` Hamiltonians all of whose `1`-periodic orbits are nondegenerate
and `J₀`, `J₁` are `C³` in the charts of `M`. For `a = b` and `H₀ = H₁` these are the data of a
Floer cylinder, and for the continuation homotopy, with `a = 0` and `b = 1`, those of a continuation
cylinder. Let `e : M → F` be a `C¹` injective map with injective differential into a
finite-dimensional normed space, such as a Whitney embedding. There is a threshold `δ > 0` with the
following property. Let `σₖ → -∞` and `τₖ → ∞`, and let `uₖ : ℝ × ℝ → M` be smooth maps of period
one in `t` which solve the Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)` on the bands
`σₖ ≤ s ≤ τₖ`, with integrable Floer energy density over the rectangles `[σₖ, τₖ] × [0, 1)` and
Floer energy over them at most `E₀`. Then there are a subsequence `φ`, a finite set `Z` in the strip
`ℝ × [0, 1)` with `#Z * δ ≤ E₀` and a map `v` of period one in `t` such that, writing `G` for the
complement of the translates `Z + (0, n)` of `Z`,

* `v` is `C¹` on `G` and solves the Floer equation of `K` and `J` there;
* along `φ` the solutions converge to `v` on `G`, locally uniformly after applying `e`;
* the energy density of `v` is integrable over the strip `ℝ × [0, 1)`, and the energy of `v` over
  the strip plus `#Z * δ` is at most `E₀`;
* there are a `1`-periodic orbit `x₋` of `H₀` and a `1`-periodic orbit `x₊` of `H₁` such that the
  loops `t ↦ v(s, t)` converge to `x₋` as `s → -∞` and to `x₊` as `s → ∞`, pointwise in `M` and
  uniformly after applying `e`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_of_ends
    (hω : ω.IsNondegenerate) {Ks Kt : ℝ × ℝ → M → ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) {H₀ H₁ : ℝ → M → ℝ}
    {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₀))
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₁))
    (hJ₀ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α J₀)
      (univ ×ˢ (extChartAt I α).target))
    (hJ₁ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α J₁)
      (univ ×ˢ (extChartAt I α).target))
    {a b : ℝ} (hKsa : ∀ z : ℝ × ℝ, z.1 ≤ a → Ks z = 0)
    (hKta : ∀ z : ℝ × ℝ, z.1 ≤ a → Kt z = H₀ z.2) (hJa : ∀ z : ℝ × ℝ, z.1 ≤ a → J z = J₀ z.2)
    (hKsb : ∀ z : ℝ × ℝ, b ≤ z.1 → Ks z = 0) (hKtb : ∀ z : ℝ × ℝ, b ≤ z.1 → Kt z = H₁ z.2)
    (hJb : ∀ z : ℝ × ℝ, b ≤ z.1 → J z = J₁ z.2) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd₀ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 0 1)
        (x 0))
    (hnd₁ : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 0 1)
        (x 0)) :
    ∃ δ > 0, ∀ ⦃σ τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto σ atTop atBot →
      Tendsto τ atTop atTop → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, z.1 ∈ Icc (σ k) (τ k) → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u k z)) (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (Icc (σ k) (τ k) ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Icc (σ k) (τ k) ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt v y) + Z.card * δ ≤ E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₀ t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc
      hω hKs hKt hJ hJt hKsper hKtper hJper
      (fun s t hs ↦ (hKsa (s, t) hs).trans (hKsa (a, t) le_rfl).symm)
      (fun s t hs ↦ (hKta (s, t) hs).trans (hKta (a, t) le_rfl).symm)
      (fun s t hs ↦ (hJa (s, t) hs).trans (hJa (a, t) le_rfl).symm)
      (fun s t hs ↦ (hKsb (s, t) hs).trans (hKsb (b, t) le_rfl).symm)
      (fun s t hs ↦ (hKtb (s, t) hs).trans (hKtb (b, t) le_rfl).symm)
      (fun s t hs ↦ (hJb (s, t) hs).trans (hJb (b, t) le_rfl).symm) he he_inj
  refine ⟨δ, hδ, fun σ τ u E₀ hσ hτ hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hZ, hcard, -, -, hvC1, hvper, hconv, -, -, hvfl, hvint, hδm, -, hmE⟩ :=
    h1 hσ hτ hu hper hfl hint hE
  -- Every bubbling point carries a mass at least `δ`.
  have hm : Z.card * δ ≤ ∑ z ∈ Z, m z := by
    simpa only [nsmul_eq_mul] using Finset.card_nsmul_le_sum Z m δ hδm
  -- The end data are the restrictions of `K` and `J` to the circles `s = a` and `s = b`, so the
  -- end Hamiltonians have period one in `t` and the end structures are uniformly tame.
  have hH₀per : Periodic H₀ 1 := fun t ↦ by
    simpa only [hKta (a, t + 1) le_rfl, hKta (a, t) le_rfl] using hKtper a t
  have hH₁per : Periodic H₁ 1 := fun t ↦ by
    simpa only [hKtb (b, t + 1) le_rfl, hKtb (b, t) le_rfl] using hKtper b t
  obtain ⟨c₀, hc₀, hJc₀⟩ := exists_pos_forall_mul_norm_mvfderiv_sq_le_of_eq hω hJt hJper hJ₀
    (fun t ↦ hJa (a, t) le_rfl) he
  obtain ⟨c₁, hc₁, hJc₁⟩ := exists_pos_forall_mul_norm_mvfderiv_sq_le_of_eq hω hJt hJper hJ₁
    (fun t ↦ hJb (b, t) le_rfl) he
  -- The limit has finite energy and cylindrical data near its ends, so it has orbits there.
  exact ⟨φ, Z, v, hφ, hZ, hcard, hvC1, hvper, hconv, hvfl, hvint, by linarith,
    hω.exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates_of_ends hH₀
      hH₀per (fun α ↦
        (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
          (n := 3) hH₀ hJ₀ α).1) he he_inj hde hc₀ hJc₀ hnd₀
      hKsa hKta hJa hvC1 hvper hvfl hvint,
    hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates_of_ends hH₁
      hH₁per (fun α ↦
        (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
          (n := 3) hH₁ hJ₁ α).1) he he_inj hde hc₁ hJc₁ hnd₁
      hKsb hKtb hJb hvC1 hvper hvfl hvint⟩

/-- **Floer solutions on long necks in a closed manifold break off a Floer cylinder between two
orbits.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, let `H` be a
`C⁴` Hamiltonian of period one in time all of whose `1`-periodic orbits are nondegenerate, and let
`J_t(x)` be almost complex structures on the tangent spaces of `M`, of period one in `t` and `C³`
in the charts of `M`. Let `e : M → F` be a `C¹` injective map with injective differential into a
finite-dimensional normed space, such as a Whitney embedding, with the structures `J_t` uniformly
tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J_t v)` with `c > 0`; in particular they are tamed by
`ω`. There is a threshold `δ > 0` with the following property. Let `σₖ → -∞` and `τₖ → ∞`, and let
`uₖ : ℝ × ℝ → M` be smooth maps of period one in `t` which solve the Floer equation
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` on the bands `σₖ ≤ s ≤ τₖ`, with integrable Floer energy
density over the rectangles `[σₖ, τₖ] × [0, 1)` and Floer energy over them at most `E₀`. Then there
are a subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀` and a map `v`
of period one in `t` such that, writing `G` for the complement of the translates `Z + (0, n)` of
`Z`,

* `v` is `C¹` on `G` and solves the Floer equation of `H_t dt` and `J_t` there;
* along `φ` the solutions converge to `v` on `G`, locally uniformly after applying `e`;
* the energy density of `v` is integrable over the strip `ℝ × [0, 1)`, with energy at most `E₀`;
* there are `1`-periodic orbits `x₋` and `x₊` of `H` such that the loops `t ↦ v(s, t)` converge to
  `x₋` as `s → -∞` and to `x₊` as `s → ∞`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_cylindrical
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0)) :
    ∃ δ > 0, ∀ ⦃σ τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto σ atTop atBot →
      Tendsto τ atTop atTop → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, z.1 ∈ Icc (σ k) (τ k) → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u k z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
        (Icc (σ k) (τ k) ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Icc (σ k) (τ k) ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- These are the data `H_t dt` and `J_t` at both ends, with `a = b = 0`.
  have hJ' (α : M) :=
    (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 3)
      hH hJ α).1
  obtain ⟨δ, hδ, h⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_of_ends hω
      (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J := fun z ↦ J z.2) contMDiff_const
      ((hH.of_le (by norm_num)).comp
        ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
      (fun α ↦ (hJ' α).of_le (by norm_num))
      (fun z x ↦ hω.tames_of_mul_norm_sq_le (hde x) hc (hJc z.2 x)) (fun _ _ ↦ rfl)
      (fun _ t ↦ hHper t) (fun _ t ↦ hJper t) hH hH hJ hJ (a := 0) (b := 0) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) he he_inj
      hde hnd hnd
  refine ⟨δ, hδ, fun σ τ u E₀ hσ hτ hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hvC1, hvper, hconv, hvfl, hvint, hvE, h₀, h₁⟩ :=
    h hσ hτ hu hper hfl hint hE
  exact ⟨φ, Z, v, hφ, hZ, hcard, hvC1, hvper, hconv, hvfl, hvint,
    by nlinarith [Nat.cast_nonneg (α := ℝ) Z.card], h₀, h₁⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
