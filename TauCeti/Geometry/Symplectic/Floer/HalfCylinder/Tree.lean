/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.BrokenLimit
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Tree
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Bubble trees on the levels breaking off along the end of Floer half-cylinders

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
`H` a Hamiltonian of period one in time and `J_t` almost complex structures of period one in `t`,
tamed by `ω`, with every structure `J_t` a smooth almost complex structure. Let `uₖ` be maps of
period one in `t`, smooth on an open half-cylinder `s > a`, which solve the Floer equation
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` on the half-cylinder `s ≥ b`, `b > a`, with energy at most
`E₀` there: the ends of continuation cylinders, pairs of pants, PSS planes and their families, read
in end coordinates. Along a subsequence the ends break into a chain of levels, Floer cylinders
joined at orbits, each the limit of the ends read at a height escaping along the end, off the
translates `Z + (0, n)` of a finite set `Z` of bubbling points
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_levels_of_floer_Ioi`).
This file attaches to every bubbling point of every level a bubble tree
(`TauCeti.SmoothTwoForm.IsBubbleTree`): a finite tree of spheres, holomorphic for the structure
frozen at the point, found by rescaling the ends there.

All names below are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

* **One height** (`exists_pos_forall_exists_isBubbleTree_off_translates_add_Ici`). Read at heights
  `Rₖ → ∞`, the translates `uₖ(z + (Rₖ, 0))` converge along a subsequence to a Floer cylinder off
  the translates of a finite set `Z`, and every `z ∈ Z` carries a mass `m z ≥ δ`
  (`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_translates_add_Ici`). The
  translates solve the equation on the half-cylinders `s ≥ b - Rₖ`, with `b - Rₖ → -∞`, so the
  bubble trees at all the points of `Z` are those of
  `exists_strictMono_forall_isBubbleTree_comp_of_tendsto_atBot` (in
  `TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Tree`).
* **The chain of levels**
  (`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioi`). Along one
  subsequence, the chain of levels along the end carries at every bubbling point of every level a
  mass and a bubble tree of that mass. For each of the finitely many heights, the translates at that
  height have a limit with masses and trees along a further subsequence, and one subsequence serves
  for all of them. This limit extends across its bubbling points to a solution on the whole plane,
  which is the level at that height off the translates of the two finite sets of bubbling points,
  where both are limits of the same maps, so it agrees with the level far out along both ends, where
  there are no bubbling points, and runs between the same two orbits. It replaces the level in the
  chain. The extraction is that of
  `exists_strictMono_forall_isBubbleTree_comp_add_of_forall_strictMono` (in
  `TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Tree`), shared with the levels along
  long necks, applied to the one-height tree theorem.

As recorded in `TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree`, a bubble tree does not record
that no energy is lost on the necks between its levels, so the energy identity, that the areas of
the spheres of a tree add up to its mass, is not proved here. The energy carried by the necks
between consecutive levels of the chain is estimated in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Neck.Energy`.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking and bubbling.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off at the points where energy
  concentrates) and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

/-! ### The translates at one height -/

/-- **The translates of Floer half-cylinders in a closed manifold converge to a Floer cylinder,
with a bubble tree at every bubbling point.** Let `ω` be a nondegenerate two-form on a compact
boundaryless manifold `M`, `H` a `C³` Hamiltonian of period one in time and `J_t` almost complex
structures on the tangent spaces of `M`, of period one in `t`, tamed by `ω` and `C²` in the charts
of `M`, with every structure `J_t` a smooth almost complex structure. Let `e : M → F` be an
injective `C¹` map into a normed space, such as the Whitney embedding. There is a threshold `δ > 0`
with the following property. Let `uₖ : ℝ × ℝ → M` be maps of period one in `t`, smooth on an open
half-cylinder `s > a`, which solve the Floer equation `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` on the
half-cylinder `s ≥ b`, `b > a`, with integrable energy density over the half-strip
`[b, ∞) × [0, 1)` and energy at most `E₀` there, and let `Rₖ → ∞` be heights. Then there are a
subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀`, a map `v` of period
one in `t` and masses `m` such that, along `φ`, for the translates `vₖ(z) = uₖ(z + (Rₖ, 0))` and
writing `G` for the complement of the translates `Z + (0, n)` of `Z`,

* `v` is `C¹` on `G`, the translates converge to it on `G` locally uniformly after applying `e`, and
  it solves the Floer equation there, with energy density integrable over the strip;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of the translates
  over `B_ε(z)` converge to `m z` plus the energy of `v` over the punctured disc, and
  `∫_{ℝ × [0, 1)} ρ(v) + ∑ m z ≤ E₀`;
* every point `z = (s, t) ∈ Z` carries a bubble tree of mass `m z` along the translates, for the
  smooth structure `J_t` frozen at `z`, with a mass gap `η > 0`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`, for the trivial rescaling `w ↦ v_{φ n}(0 + 1 • w)`). -/
theorem exists_pos_forall_exists_isBubbleTree_off_translates_add_Ici
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (hJper : Periodic J 1)
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃a b : ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      a < b → (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (Ioi a ×ˢ univ)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
        (Ici b ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ici b ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun w ↦ u (φ n) (w + (R (φ n), 0))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v) (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (φ n) (w + (R (φ n), 0))) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v y) +
          ∑ z ∈ Z, m z ≤ E₀ ∧
        ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z.2 x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ H w.2) J₀ e η
            (fun n w ↦ u (φ n) (w + (R (φ n), 0))) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_translates_add_Ici hω hH
      hHper hJ hJt hJper he he_inj
  refine ⟨δ, hδ, fun a b u R E₀ hR hab hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hZ, hcard, -, hvC1, hvper, hconv, -, -, hvfl, hvint, hδm, hm, hmE⟩ :=
    h1 hR hab hu hper hfl hint hE
  -- The translates solve the equation on the half-cylinders `s ≥ b - R (φ k)`, with
  -- `b - R (φ k) → -∞`.
  have hend k := ω.isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_add_right
    (U := {z | b ≤ z.1}) (c := R (φ k)) (hfl (φ k)) (hint (φ k)) (hE (φ k))
  have hpre k : (· + ((R (φ k), 0) : ℝ × ℝ)) ⁻¹' (Ici b ×ˢ Ico 0 1) =
      Ici (b - R (φ k)) ×ˢ Ico 0 1 := by
    ext ⟨s, t⟩
    simp
  obtain ⟨χ, hχ, htree⟩ := hω.exists_strictMono_forall_isBubbleTree_comp_of_tendsto_atBot
    (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ H w.2) (J := fun z ↦ J z.2) contMDiff_const
    (hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (fun α ↦ (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 2) hH hJ α).1) (fun z x ↦ hJt z.2 x) (fun z _ ↦ hJ₀ z.2) (fun _ _ ↦ rfl)
    (fun _ t ↦ hHper t) he he_inj (w := fun n w ↦ u (φ n) (w + (R (φ n), 0))) hZ hvper hvint
    (fun z hz ↦ hδ.trans_le (hδm z hz)) hm (σ := fun k ↦ b - R (φ k))
    (tendsto_atBot_add_const_left _ b
      (tendsto_neg_atTop_atBot.comp (hR.comp hφ.tendsto_atTop)))
    (fun k ↦ (hu (φ k)).comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun y hy ↦
      mem_prod.2 ⟨by simp only [Prod.fst_add, mem_Ioi]; linarith [mem_Ioi.1 hy.1], mem_univ _⟩)
    (fun k s t ↦ by simpa using hper (φ k) (s + R (φ k)) t)
    (fun k y hy ↦ (hend k).1 y (by simp only [mem_preimage, mem_ofPred_eq, Prod.fst_add]; linarith))
    fun k ↦ by rw [← hpre]; exact (hend k).2.1
  exact ⟨φ ∘ χ, Z, v, m, hφ.comp hχ, hZ, hcard, hvC1, hvper, hconv.comp_tendsto hχ.tendsto_atTop,
    hvfl, hvint, hδm, fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχ.tendsto_atTop, hmE, htree⟩

/-! ### The chain of levels along the end -/

variable [FiniteDimensional ℝ F]

/-- **Breaking Floer half-cylinders in a closed manifold converge to a chain of levels with a bubble
tree at every bubbling point of every level.** Under the hypotheses of
`exists_pos_forall_exists_strictMono_levels_of_floer_Ioi`, with moreover every structure `J_t` a
smooth almost complex structure, there are `δ₀ > 0`, `ℓ₀ > 0` and `κ > 0` such that all
`0 < δ ≤ δ₀` and `ℓ ≥ ℓ₀` have the following property. Let `u_k` be maps of period one in `t`,
smooth on an open half-cylinder `s > a`, which solve the Floer equation on the half-cylinder
`s ≥ b`, `b > a`, with energy density integrable over the half-strip `[b, ∞) × [0, 1)` and energy at
most `E₀` there, and which converge at `t = 0` to a `1`-periodic orbit `x₁` as `s → ∞`, measured
through `e`. Then along a subsequence `φ` there are heights `σ i n`, `i < m`, with the properties of
that theorem: they drift apart and escape along the end, all above `b`, the energy concentrates at
each of them and nowhere else away from the base. There are `1`-periodic orbits `γ 0, …, γ m = x₁`,
finite sets `Z i` of the strip `ℝ × [0, 1)` with `#(Z i) * κ ≤ E₀`, levels `v i` of period one in
`t` and masses `μ i` such that, writing `G i` for the complement of the translates `Z i + (0, n)`:

* `v i` is `C³` and solves the Floer equation on the whole plane, with energy density integrable
  over the strip, and the translates `z ↦ u_(φ n)(z + (σ i n, 0))` converge to it on `G i`, locally
  uniformly after applying `e`;
* every point `z ∈ Z i` carries a mass `μ i z ≥ κ`: for small `ε > 0` the energies of the translates
  over `B_ε(z)` converge to `μ i z` plus the energy of `v i` over the disc, and
  `∫_{ℝ × [0, 1)} ρ(v i) + ∑ μ i z ≤ E₀`;
* every point `z = (s, t) ∈ Z i` carries a bubble tree of mass `μ i z` along the translates, for
  the smooth structure `J_t` frozen at `z`, with a mass gap `η > 0`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`);
* the loops `t ↦ v i (s, t)` converge to `γ i` as `s → -∞` and to `γ (i + 1)` as `s → ∞`,
  pointwise in `M` and uniformly after applying `e`;
* the chain starts at the end orbit of the limit on the half-cylinder: along every further
  subsequence `χ`, if the maps `u_(φ (χ n))` converge at `t = 0`, far out along the end, to a map
  `g` whose loops at `t = 0` converge to a `1`-periodic orbit `x` as `s → ∞`, measured through
  `e`, then `γ 0 = x`.

With no heights, `γ 0 = x₁`. A level may be stationary, the energy concentrating at its height
having gone into the bubble trees at the points of `Z i`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioi
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1)
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0)) :
    ∃ δ₀ > 0, ∃ ℓ₀ > 0, ∃ κ > 0, ∀ ⦃δ ℓ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ℓ₀ ≤ ℓ →
      ∀ ⦃a b : ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, a < b →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (Ioi a ×ˢ univ)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
        (Ici b ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ici b ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀) →
      ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (s, 0))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, b < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z)) ∧
        (∃ D : ℝ, ∀ n s, b + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z) <
              ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (v i) ∧ (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (σ i n, 0))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i))
              (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i, κ ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
                  (fun w ↦ u (φ n) (w + (σ i n, 0))) y) atTop
              (𝓝 (μ i z + ∫ y in ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i) y) +
              ∑ z ∈ Z i, μ i z ≤ E₀ ∧
            (∀ z ∈ Z i, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z.2 x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ H w.2) J₀ e η
                (fun n w ↦ u (φ n) (w + (σ i n, 0))) (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (s, 0))) atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  obtain ⟨δ₀, hδ₀, ℓ₀, hℓ₀, _, _, hlev⟩ :=
    exists_pos_forall_exists_strictMono_levels_of_floer_Ioi hω hH hHper hJ hJper he he_inj hde hJt
      hnd
  obtain ⟨κ, hκ, htr⟩ := exists_pos_forall_exists_isBubbleTree_off_translates_add_Ici hω
    (hH.of_le (by norm_num)) hHper (fun α ↦ (hJ α).of_le (by norm_num)) hJt hJper hJ₀ he he_inj
  refine ⟨δ₀, hδ₀, ℓ₀, hℓ₀, κ, hκ, fun δ ℓ hδ hδ' hℓ a b u E₀ hab hu hper hfl hint hE x₁
    hx₁ hux₁ ↦ ?_⟩
  -- The chain of levels along a subsequence `φ`.
  obtain ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, ⟨D, hlight⟩, γ, Z, v, hγm, hγ, hlevi, hbase⟩ :=
    hlev hδ hδ' hℓ hab hu hper hfl hint hE hx₁ hux₁
  -- Along a further subsequence `ψ`, the translates at every height have a limit with masses and
  -- bubble trees, which runs between the orbits of the level at that height.
  obtain ⟨ψ, hψ, htree⟩ := exists_strictMono_forall_isBubbleTree_comp_add_of_forall_strictMono hω
    hH hHper hJ hJt he.continuous he_inj (u := fun n ↦ u (φ n))
    (fun i ↦ by obtain ⟨-, -, -, -, hconvi, -⟩ := hlevi i; exact hconvi)
    (fun i ↦ by obtain ⟨-, -, -, -, -, -, -, -, hendsi⟩ := hlevi i; exact hendsi) fun i ψ hψ ↦
      htr (u := fun n ↦ u (φ (ψ n))) (R := fun n ↦ σ i (ψ n)) ((htop i).comp hψ.tendsto_atTop)
        hab (fun _ ↦ hu _) (fun _ ↦ hper _) (fun _ ↦ hfl _) (fun _ ↦ hint _) fun _ ↦ hE _
  choose Z' v' μ hv' using htree
  exact ⟨φ ∘ ψ, hφ.comp hψ, m, fun i n ↦ σ i (ψ n),
    fun i j hij ↦ (hσ i j hij).comp hψ.tendsto_atTop, fun i ↦ (htop i).comp hψ.tendsto_atTop,
    fun i n ↦ hb i (ψ n), fun i n ↦ hheavy i (ψ n), ⟨D, fun n s ↦ hlight (ψ n) s⟩, γ, Z', v', μ,
    hγm, hγ, hv', fun χ hχ g hg x hx hgx ↦ hbase (hψ.comp hχ) hg hx hgx⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
