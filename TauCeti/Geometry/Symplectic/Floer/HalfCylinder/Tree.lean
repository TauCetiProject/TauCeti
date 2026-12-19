/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.BrokenLimit
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.MeasureTheory.Integral.Bochner.PeriodicStrip
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Order.Filter.AtTopBot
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
  translates solve the equation on a bounded open set about `Z` from some index on, so the bubble
  trees at all the points of `Z` are those of
  `exists_strictMono_forall_mem_exists_isBubbleTree_of_contMDiff`.
* **The chain of levels**
  (`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioi`). Along one
  subsequence, the chain of levels along the end carries at every bubbling point of every level a
  mass and a bubble tree of that mass. For each of the finitely many heights, the translates at
  that height have a limit with masses and trees along a further subsequence, and one subsequence
  serves for all of them
  (`TauCeti.extraction_forall_mem_finset`). This limit is the level at that height off the
  translates of the two finite sets of bubbling points, where both are limits of the same maps, so
  it agrees with the level far out along both ends, where there are no bubbling points, and runs
  between the same two orbits. It replaces the level in the chain.

As recorded in `TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree`, a bubble tree does not record
that no energy is lost on the necks between its levels, so the energy identity, that the areas of
the spheres of a tree add up to its mass, is not proved here; nor is the energy carried by the
necks between consecutive levels of the chain.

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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] in
/-- From some index on, the translates `w ↦ uₖ(w + (Rₖ, 0))`, by heights `Rₖ → ∞`, of maps `uₖ` of
period one in `t`, smooth for `s > a`, which solve the Floer equation for `H_t dt` and `J_t` for
`s ≥ b > a` with energy density integrable there, are smooth and solve the equation on the bounded
set `B_S(0) ∩ ℝ × (-1, 1)`, with energy density integrable there. -/
private theorem eventually_contMDiffOn_and_floer_and_integrableOn_comp_add (hHper : Periodic H 1)
    {a b : ℝ} {u : ℕ → ℝ × ℝ → M} {R : ℕ → ℝ} {E₀ : ℝ} (hR : Tendsto R atTop atTop)
    (hab : a < b) (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (Ioi a ×ˢ univ))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
      (Ici b ×ˢ Ico 0 1))
    (hE : ∀ k, ∫ z in Ici b ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀) (S : ℝ) :
    ∀ᶠ k in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (fun w ↦ u k (w + (R k, 0)))
        (ball 0 S ∩ univ ×ˢ Ioo (-1) 1) ∧
      (∀ y ∈ ball (0 : ℝ × ℝ) S ∩ univ ×ˢ Ioo (-1) 1,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (u k (y + (R k, 0))))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u k (w + (R k, 0)))
            y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
        fun w ↦ u k (w + (R k, 0))) (ball 0 S ∩ univ ×ˢ Ioo (-1) 1) := by
  filter_upwards [hR.eventually (eventually_ge_atTop (b + S))] with k hk
  -- Beyond the height `b + S`, the set lies in the half-cylinder `s ≥ b - Rₖ`.
  have hUb {y : ℝ × ℝ} (hy : y ∈ ball (0 : ℝ × ℝ) S ∩ univ ×ˢ Ioo (-1) 1) : b ≤ y.1 + R k := by
    have h := norm_fst_le y
    rw [Real.norm_eq_abs] at h
    linarith [(abs_lt.1 (h.trans_lt (mem_ball_zero_iff.1 hy.1))).1]
  have hend := ω.isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_add_right
    (U := {z | b ≤ z.1}) (c := R k) (hfl k) (hint k) (hE k)
  have hpre : (· + ((R k, 0) : ℝ × ℝ)) ⁻¹' (Ici b ×ˢ Ico 0 1) = Ici (b - R k) ×ˢ Ico 0 1 := by
    ext ⟨s, t⟩
    simp
  refine ⟨(hu k).comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun y hy ↦
    ⟨show a < y.1 + R k by linarith [hUb hy], mem_univ _⟩,
    fun y hy ↦ hend.1 y (show b ≤ y.1 + R k from hUb hy), ?_⟩
  -- The energy density of the translate, of period one in `t`, is integrable over the half-strip
  -- `[b - Rₖ, ∞) × [-1, 1)`.
  exact (integrableOn_prod_Ico_sub_add_of_periodic (μ := volume)
    (ω.floerEnergyDensity_add_one_of_periodic (fun _ _ ↦ rfl) (fun _ t ↦ hHper t)
      fun s t ↦ by simpa using hper k (s + R k) t)
    (by rw [zero_add, ← hpre]; exact hend.2.1)).mono_set fun y hy ↦
      ⟨show b - R k ≤ y.1 by linarith [hUb hy], by simpa using Ioo_subset_Ico_self hy.2.2⟩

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
          ∃ η > 0, IsBubbleTree ω (fun _ _ ↦ 0) (fun w ↦ H w.2) J₀ e η
            (fun n w ↦ u (φ n) (w + (R (φ n), 0))) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_translates_add_Ici hω hH
      hHper hJ hJt hJper he he_inj
  refine ⟨δ, hδ, fun a b u R E₀ hR hab hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hZ, hcard, -, hvC1, hvper, hconv, -, -, hvfl, hvint, hδm, hm, hmE⟩ :=
    h1 hR hab hu hper hfl hint hE
  -- The trees are built on a bounded open set `U` about `Z`, of height two in `t`, on which the
  -- translates solve the equation from some index `N` on.
  obtain ⟨S, hS⟩ := Z.finite_toSet.isBounded.subset_ball (0 : ℝ × ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_contMDiffOn_and_floer_and_integrableOn_comp_add
    hHper (hR.comp hφ.tendsto_atTop) hab (fun k ↦ hu (φ k)) (fun k ↦ hper (φ k))
    (fun k ↦ hfl (φ k)) (fun k ↦ hint (φ k)) (fun k ↦ hE (φ k)) S)
  have hN' (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
  have hJ' (α : M) :=
    (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 2)
      hH hJ α).1
  -- One subsequence of the translates from the index `N` on carries a tree at every point of `Z`.
  obtain ⟨χ, hχ, htree⟩ := hω.exists_strictMono_forall_mem_exists_isBubbleTree_of_contMDiff
    (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ H w.2) (J := fun z ↦ J z.2) contMDiff_const
    (hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) hJ'
    (fun z x ↦ hJt z.2 x) he he_inj (isOpen_ball.inter (isOpen_univ.prod isOpen_Ioo))
    (u := fun n w ↦ u (φ (n + N)) (w + (R (φ (n + N)), 0))) (fun n ↦ (hN' n).1)
    (fun n ↦ (hN' n).2.1) (fun n ↦ (hN' n).2.2)
    (fun z hz ↦ ⟨hS hz, mem_univ _, by linarith [(hZ hz).2.1], (hZ hz).2.2⟩)
    (fun z _ ↦ hJ₀ z.2)
    ((integrableOn_prod_Ico_sub_add_of_periodic (μ := volume)
      (ω.floerEnergyDensity_add_one_of_periodic (fun _ _ ↦ rfl) (fun _ t ↦ hHper t) hvper)
      (by rwa [zero_add])).mono_set fun y hy ↦
        ⟨mem_univ _, by simpa using Ioo_subset_Ico_self hy.1.2.2⟩)
    (fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp (tendsto_add_atTop_nat N))
    fun z hz ↦ hδ.trans_le (hδm z hz)
  -- The subsequence along which everything holds.
  have hχN : StrictMono fun n ↦ χ n + N := fun _ _ h ↦ Nat.add_lt_add_right (hχ h) N
  exact ⟨φ ∘ fun n ↦ χ n + N, Z, v, m, hφ.comp hχN, hZ, hcard, hvC1, hvper,
    hconv.comp_tendsto hχN.tendsto_atTop, hvfl, hvint, hδm,
    fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχN.tendsto_atTop, hmE, htree⟩

/-! ### The chain of levels along the end -/

variable [FiniteDimensional ℝ F]

variable (ω H J e) in
/-- The maps `w n` converge to `v`, off the translates `Z + (0, ℤ)` of a finite set `Z` of the strip
with `#Z * κ ≤ E₀`, as a Floer cylinder of finite energy with a mass `μ z ≥ κ` and a bubble tree of
that mass at every point `z` of `Z`. -/
private def IsTreeLimit (κ E₀ : ℝ) (w : ℕ → ℝ × ℝ → M) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M)
    (μ : ℝ × ℝ → ℝ) : Prop :=
  (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * κ ≤ E₀ ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
    (∀ s t, v (s, t + 1) = v (s, t)) ∧
    TendstoLocallyUniformlyOn (fun n ↦ e ∘ w n) (e ∘ v) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
    (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v y).toLinearMap) ∧
    IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v) (univ ×ˢ Ico 0 1) ∧
    (∀ z ∈ Z, κ ≤ μ z) ∧
    (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (w n) y) atTop
      (𝓝 (μ z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v y))) ∧
    (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v y) +
      ∑ z ∈ Z, μ z ≤ E₀ ∧
    ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z.2 x v = J₀ x v) ∧
      ∃ η > 0, IsBubbleTree ω (fun _ _ ↦ 0) (fun w ↦ H w.2) J₀ e η w (fun _ ↦ 0) (fun _ ↦ 1) z
        (μ z)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- A tree limit along a sequence is a tree limit along every subsequence. -/
private theorem IsTreeLimit.comp_strictMono {κ E₀ : ℝ} {w : ℕ → ℝ × ℝ → M}
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {μ : ℝ × ℝ → ℝ}
    (h : IsTreeLimit ω H J e κ E₀ w Z v μ) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsTreeLimit ω H J e κ E₀ (w ∘ ψ) Z v μ := by
  unfold IsTreeLimit at h ⊢
  obtain ⟨hZ, hcard, hvC1, hvper, hconv, hvfl, hvint, hκμ, hμ, hμE, htree⟩ := h
  exact ⟨hZ, hcard, hvC1, hvper, hconv.comp_tendsto hψ.tendsto_atTop, hvfl, hvint, hκμ,
    fun z hz ↦ (hμ z hz).mono fun _ h ↦ h.comp hψ.tendsto_atTop, hμE,
    fun z hz ↦ (htree z hz).imp fun _ ⟨hJz, η, hη, hT⟩ ↦ ⟨hJz, η, hη, hT.comp_strictMono hψ⟩⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- If the loops `t ↦ v (s, t)` converge to `γ` along a filter `l` on `ℝ`, uniformly after `e` and
pointwise, so do those of every map `v'` which eventually agrees with `v` on the circles
`{s} × ℝ`. -/
private theorem tendstoUniformly_and_tendsto_of_eventually_forall_eq {v v' : ℝ × ℝ → M}
    {γ : ℝ → M} {l : Filter ℝ} (hvv' : ∀ᶠ s in l, ∀ t, v' (s, t) = v (s, t))
    (hU : TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ γ) l)
    (hp : ∀ t, Tendsto (fun s ↦ v (s, t)) l (𝓝 (γ t))) :
    TendstoUniformly (fun s t ↦ e (v' (s, t))) (e ∘ γ) l ∧
      ∀ t, Tendsto (fun s ↦ v' (s, t)) l (𝓝 (γ t)) :=
  ⟨tendstoUniformlyOn_univ.1 ((tendstoUniformlyOn_univ.2 hU).congr
      (hvv'.mono fun _ h t _ ↦ by simp only [h t])),
    fun t ↦ (hp t).congr' (hvv'.mono fun _ h ↦ (h t).symm)⟩

/-- **Breaking Floer half-cylinders in a closed manifold converge to a chain of levels with a bubble
tree at every bubbling point of every level.** Under the hypotheses of
`exists_pos_forall_exists_strictMono_levels_of_floer_Ioi`, with moreover every structure `J_t` a
smooth almost complex structure, there are `δ > 0`, `ℓ > 0` and `κ > 0` with the following
property. Let `u_k` be maps of period one in `t`, smooth on an open half-cylinder `s > a`, which
solve the Floer equation on the half-cylinder `s ≥ b`, `b > a`, with energy density integrable over
the half-strip `[b, ∞) × [0, 1)` and energy at most `E₀` there, and which converge at `t = 0` to a
`1`-periodic orbit `x₁` as `s → ∞`, measured through `e`. Then along a subsequence `φ` there are
heights `σ i n`, `i < m`, with the properties of that theorem: they drift apart and escape along the
end, all above `b`, the energy concentrates at each of them and nowhere else away from the base.
There are `1`-periodic orbits `γ 0, …, γ m = x₁`, finite sets `Z i` of the strip `ℝ × [0, 1)` with
`#(Z i) * κ ≤ E₀`, levels `v i` of period one in `t` and masses `μ i` such that, writing `G i` for
the complement of the translates `Z i + (0, n)`:

* `v i` is `C¹` on `G i`, the translates `z ↦ u_(φ n)(z + (σ i n, 0))` converge to it on `G i`,
  locally uniformly after applying `e`, and it solves the Floer equation there, with energy density
  integrable over the strip;
* every point `z ∈ Z i` carries a mass `μ i z ≥ κ`: for small `ε > 0` the energies of the
  translates over `B_ε(z)` converge to `μ i z` plus the energy of `v i` over the punctured disc,
  and `∫_{ℝ × [0, 1)} ρ(v i) + ∑ μ i z ≤ E₀`;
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
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃a b : ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, a < b →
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
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (σ i n, 0))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i))
              (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i, κ ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
                  (fun w ↦ u (φ n) (w + (σ i n, 0))) y) atTop
              (𝓝 (μ i z + ∫ y in ball z ε \ {z},
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i) y) +
              ∑ z ∈ Z i, μ i z ≤ E₀ ∧
            (∀ z ∈ Z i, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z.2 x v = J₀ x v) ∧
              ∃ η > 0, IsBubbleTree ω (fun _ _ ↦ 0) (fun w ↦ H w.2) J₀ e η
                (fun n w ↦ u (φ n) (w + (σ i n, 0))) (fun _ ↦ 0) (fun _ ↦ 1) z (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (s, 0))) atTop (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  obtain ⟨δ, hδ, ℓ, hℓ, _, _, hlev⟩ := exists_pos_forall_exists_strictMono_levels_of_floer_Ioi hω
    hH hHper hJ hJper he he_inj hde hJt hnd
  obtain ⟨κ, hκ, htr⟩ := exists_pos_forall_exists_isBubbleTree_off_translates_add_Ici hω
    (hH.of_le (by norm_num)) hHper (fun α ↦ (hJ α).of_le (by norm_num)) hJt hJper hJ₀ he he_inj
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun a b u E₀ hab hu hper hfl hint hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- The chain of levels along a subsequence `φ`.
  obtain ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, ⟨D, hlight⟩, γ, Z, v, hγm, hγ, hlevi, hbase⟩ :=
    hlev hab hu hper hfl hint hE hx₁ hux₁
  -- Along a further subsequence `ψ`, the translates at every height have a limit with masses and
  -- bubble trees.
  obtain ⟨ψ, hψ, htree⟩ := extraction_forall_mem_finset (s := (Finset.univ : Finset (Fin m)))
    (P := fun i ψ ↦ ∃ Z' v' μ, IsTreeLimit ω H J e κ E₀
      (fun n z ↦ u (φ (ψ n)) (z + (σ i (ψ n), 0))) Z' v' μ)
    (fun i _ ψ hψ ↦ by
      obtain ⟨χ, Z', v', μ, hχ, hZ', hcard, hvC1, hvper, hconv, hvfl, hvint, hκμ, hμ, hμE,
          htree⟩ :=
        htr (u := fun n ↦ u (φ (ψ n))) (R := fun n ↦ σ i (ψ n))
          ((htop i).comp hψ.tendsto_atTop) hab (fun _ ↦ hu _) (fun _ ↦ hper _) (fun _ ↦ hfl _)
          (fun _ ↦ hint _) fun _ ↦ hE _
      exact ⟨χ, hχ, Z', v', μ, hZ', hcard, hvC1, hvper, hconv, hvfl, hvint, hκμ, hμ, hμE, htree⟩)
    fun i _ ψ ψ' hψ' ⟨Z', v', μ, h⟩ ↦ ⟨Z', v', μ, h.comp_strictMono hψ'⟩
  choose Z' v' μ hv' using fun i ↦ htree i (Finset.mem_univ i)
  refine ⟨φ ∘ ψ, hφ.comp hψ, m, fun i n ↦ σ i (ψ n),
    fun i j hij ↦ (hσ i j hij).comp hψ.tendsto_atTop, fun i ↦ (htop i).comp hψ.tendsto_atTop,
    fun i n ↦ hb i (ψ n), fun i n ↦ hheavy i (ψ n), ⟨D, fun n s ↦ hlight (ψ n) s⟩, γ, Z', v', μ,
    hγm, hγ, fun i ↦ ?_, fun χ hχ g hg x hx hgx ↦ hbase (hψ.comp hχ) hg hx hgx⟩
  have hvi := hv' i
  unfold IsTreeLimit at hvi
  obtain ⟨hZ', hcard, hvC1, hvper, hconv', hvfl, hvint, hκμ, hμ, hμE, htree⟩ := hvi
  obtain ⟨-, -, -, -, hconv, -, -, -, hUs, hps, hUe, hpe⟩ := hlevi i
  -- Both `v i` and `v' i` are limits of the translates at the height `σ i` along `φ ∘ ψ`, so they
  -- agree far out along both ends, and `v' i` runs between the orbits of the level `v i`.
  have hconvψ := hconv.comp_tendsto hψ.tendsto_atTop
  have hagree {l : Filter ℝ} (hl : ∀ a, ∀ᶠ s in l, s ≠ a) :
      ∀ᶠ s in l, ∀ t, v' i (s, t) = v i (s, t) :=
    (eventually_forall_eq_of_forall_fract_snd_notMem (fun _ hz ↦ hconvψ.tendsto_at hz)
      (fun _ hz ↦ hconv'.tendsto_at hz) hl).mono fun _ h t ↦ he_inj (h t)
  obtain ⟨hUs', hps'⟩ := tendstoUniformly_and_tendsto_of_eventually_forall_eq
    (hagree fun a ↦ eventually_ne_atBot a) hUs hps
  obtain ⟨hUe', hpe'⟩ := tendstoUniformly_and_tendsto_of_eventually_forall_eq
    (hagree fun a ↦ eventually_ne_atTop a) hUe hpe
  exact ⟨hZ', hcard, hvC1, hvper, hconv', hvfl, hvint, hκμ, hμ, hμE, htree, hUs', hps', hUe',
    hpe'⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
