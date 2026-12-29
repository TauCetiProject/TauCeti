/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Regularity
import TauCeti.Geometry.Symplectic.Floer.Compactness.RemovableSingularity.Cylinder
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.MetricSpace.Pseudo.Prod
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Congr

/-!
# A bubble tree at every bubbling point of Floer cylinders in a closed manifold

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold.
Floer cylinders are counted by the Floer differential, and they are the levels that break off
along the ends of pairs of pants, of PSS planes and of their families, where they appear as limits
of the solutions read on the necks at heights moving with the neck length. Gromov–Floer
compactness for Floer solutions of bounded energy on bands `σₖ ≤ s ≤ τₖ` of the cylinder, with
`σₖ → -∞` and `τₖ → ∞` and Floer data of period one in `t` and independent of `s` near both ends,
gives a subsequence converging off the translates `Z + (0, n)` of a finite set `Z` of bubbling
points in the strip `ℝ × [0, 1)`, to a solution `v` on the whole cylinder off those translates, and
a mass `m z ≥ δ` lost at every `z ∈ Z`, with `∫_{ℝ × [0, 1)} ρ(v) + ∑ m z ≤ E₀` (in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc`,
in `TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Regularity`).

This file proves that, when every frozen structure `J(z, ·)` is a smooth almost complex structure,
a further subsequence carries at every bubbling point `z ∈ Z` a bubble tree of mass `m z`
(`TauCeti.SmoothTwoForm.IsBubbleTree`) for the structure `J(z, ·)` frozen at `z`: a finite tree of
`J(z, ·)`-holomorphic spheres of finite area, found by rescaling the solutions at `z` level by
level, with a mass gap. The mass of the tree at `z` is the mass `m z` that the energy theorem finds
lost there, and the tree is built from its concentration at `z`. As recorded in
`TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree`, a bubble tree does not record that no energy is
lost on the necks between its levels, so the energy identity, that the areas of the spheres of the
tree add up to `m z`, is not proved here. All names below are in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`.

* `exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends_Icc`: solutions on
  the bands `σₖ ≤ s ≤ τₖ`, as on the necks of a neck-stretching family read at moving heights.
* `exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends`: solutions on the
  whole cylinder, such as continuation cylinders.
* `exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_cylindrical`: Floer
  cylinders, for the data `H_t dt` and `J_t`.
* `exists_pos_forall_exists_isBubbleTree_subseq_off_finset_comp_add_cylindrical`: solutions of the
  data `H_t dt` and `J_t` on a half-cylinder `s ≥ a`, read at heights `σₖ → ∞`, as the levels
  breaking off the positive end of a continuation cylinder are.
* `exists_pos_forall_exists_strictMono_forall_isBubbleTree_comp_add_cylindrical`: a chain of
  levels read at heights along such a half-cylinder, extracted again with a bubble tree at every
  bubbling point of every level, along one subsequence and between the same orbits.

The convergence, the masses and the trees all pass to a further subsequence
(`tendstoLocallyUniformlyOn_and_forall_tendsto_and_forall_isBubbleTree_comp`), so finitely many
levels read at heights, each extracted again with trees along every subsequence, are extracted again
along one subsequence, between the same orbits, and extended across their bubbling points to
solutions on the whole plane (`exists_strictMono_forall_isBubbleTree_comp_add_of_forall_strictMono`,
also used for the levels along half-cylinders in
`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Tree` and along long necks in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Neck.Tree`).

The trees are those of `exists_strictMono_forall_mem_exists_isBubbleTree_of_contMDiff`, in the
same namespace (in `TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree`), built on a bounded open set
about `Z` of height two in `t`, for any maps which are solutions there from some index on
(`exists_strictMono_forall_isBubbleTree_comp_of_eventually_contMDiffOn`, also used for the levels
along half-cylinders and long necks). The solutions on the bands are solutions there from some index
on, and so are solutions on half-cylinders `s ≥ σₖ` with `σₖ → -∞`, such as the PSS planes of a
neck-stretching family read in the end coordinates of their pole
(`exists_strictMono_forall_isBubbleTree_comp_of_tendsto_atBot`). Their energy densities, of period
one in `t`, are integrable there because they are over one period
(`TauCeti.SmoothTwoForm.integrableOn_floerEnergyDensity_prod_Ico_neg_one_one_of_periodic`, in
`TauCeti.Geometry.Symplectic.Floer.Manifold.Translation`).
Chains of levels are extracted here with their trees along one subsequence; they are
attached, with the trees of the limit, to a continuation cylinder in
`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Tree`, and their assembly into one
stable limit configuration for the other Floer operations is not treated here.

The proof follows the one for Floer pairs of pants,
`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_of_cylindrical` (in the same namespace, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Bubble.Tree`).

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off at the points where energy
  concentrates) and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}

section OfEnds

variable {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **A bubble tree at every bubbling point, from eventual regularity near the bubbling points.**
Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, let
`K = K_s ds + K_t dt` have `C³` components of period one in `t` and let `J(z, x)` be almost complex
structures tamed by `ω` and `C²` in the charts of `M`, with every frozen structure `J(z, ·)` at a
point `z ∈ Z` a smooth almost complex structure. Let `e : M → F` be an injective `C¹` map into a
normed space.

Let maps `wₙ : ℝ × ℝ → M` lose a mass `m z > 0` at every point `z` of a finite set `Z` in the strip
`ℝ × [0, 1)`: for small `ε > 0` the energies of the `wₙ` over `B_ε(z)` converge to `m z` plus the
energy over the punctured disc of a map `v` of period one in `t`, with energy density integrable
over the strip, as for the limits of
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc`.
Let the `wₙ` be, on every bounded set `B_S(0) ∩ ℝ × (-1, 1)` and from some index on, smooth
solutions of the Floer equation with integrable energy density there. Then along a subsequence `χ`
every point `z ∈ Z` carries a bubble tree of mass `m z` along `w ∘ χ`, for the smooth structure
`J(z, ·)` frozen at `z`, with a mass gap `η > 0`. The trees are those of
`exists_strictMono_forall_mem_exists_isBubbleTree_of_contMDiff`, on such a bounded set about `Z`. -/
theorem exists_strictMono_forall_isBubbleTree_comp_of_eventually_contMDiffOn
    (hω : ω.IsNondegenerate) (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {Z : Finset (ℝ × ℝ)}
    (hJ₀ : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {w : ℕ → ℝ × ℝ → M}
    {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ} (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1)
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hint_v : IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1))
    (hm₀ : ∀ z ∈ Z, 0 < m z)
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity Ks Kt (w n) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y)))
    (hreg : ∀ S : ℝ, ∀ᶠ n in atTop,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w n) (ball 0 S ∩ univ ×ˢ Ioo (-1) 1) ∧
      (∀ y ∈ ball (0 : ℝ × ℝ) S ∩ univ ×ˢ Ioo (-1) 1,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (w n y))
          (ω.perturbedMFDeriv Ks Kt (w n) y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity Ks Kt (w n)) (ball 0 S ∩ univ ×ˢ Ioo (-1) 1)) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J z x v = J₀ x v) ∧ ∃ η > 0,
        IsBubbleTree ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e η (w ∘ χ) (fun _ ↦ 0) (fun _ ↦ 1) z
          (m z) := by
  -- The trees are built on a bounded open set about `Z`, of height two in `t`, on which the `wₙ`
  -- are solutions from some index `N` on.
  obtain ⟨S, hS⟩ := Z.finite_toSet.isBounded.subset_ball (0 : ℝ × ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hreg S)
  have hN' (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
  obtain ⟨χ, hχ, htree⟩ := hω.exists_strictMono_forall_mem_exists_isBubbleTree_of_contMDiff hKs
    hKt hJ hJt he he_inj (isOpen_ball.inter (isOpen_univ.prod isOpen_Ioo))
    (u := fun n ↦ w (n + N)) (fun n ↦ (hN' n).1) (fun n ↦ (hN' n).2.1) (fun n ↦ (hN' n).2.2)
    (fun z hz ↦ ⟨hS hz, mem_univ _, by linarith [(hZ hz).2.1], (hZ hz).2.2⟩) hJ₀
    ((ω.integrableOn_floerEnergyDensity_prod_Ico_neg_one_one_of_periodic hKsper hKtper hvper
      hint_v).mono_set fun y hy ↦ ⟨mem_univ _, Ioo_subset_Ico_self hy.1.2.2⟩)
    (fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp (tendsto_add_atTop_nat N)) hm₀
    (θ := fun _ ↦ 1) fun _ _ ↦ one_pos
  exact ⟨fun n ↦ χ n + N, fun _ _ h ↦ Nat.add_lt_add_right (hχ h) N,
    fun z hz ↦ (htree z hz).imp fun _ ⟨hJz, η, hη, _, hT⟩ ↦ ⟨hJz, η, hη, hT⟩⟩

/-- **A bubble tree at every bubbling point, for solutions on half-cylinders exhausting the
cylinder.** Under the hypotheses of
`exists_strictMono_forall_isBubbleTree_comp_of_eventually_contMDiffOn` on the data, the limit `v`
and the masses `m z > 0`, let the `wₙ` be of period one in `t`, smooth on the open half-cylinders
`s > σₙ` and solutions of the Floer equation on the half-cylinders `s ≥ σₙ`, with energy densities
integrable over the half-strips `[σₙ, ∞) × [0, 1)`, where `σₙ → -∞`. This is the form of the PSS
planes of a neck-stretching family read in the end coordinates of their pole, at a height moving
with the neck length. Then along a subsequence `χ` every point `z ∈ Z` carries a bubble tree of
mass `m z` along `w ∘ χ`, for the smooth structure `J(z, ·)` frozen at `z`, with a mass gap
`η > 0`. -/
theorem exists_strictMono_forall_isBubbleTree_comp_of_tendsto_atBot
    (hω : ω.IsNondegenerate) (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {Z : Finset (ℝ × ℝ)}
    (hJ₀ : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {w : ℕ → ℝ × ℝ → M}
    {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ} (hZ : (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1)
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hint_v : IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1))
    (hm₀ : ∀ z ∈ Z, 0 < m z)
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity Ks Kt (w n) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y)))
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop atBot)
    (hw : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (w n) (Ioi (σ n) ×ˢ univ))
    (hper : ∀ n s t, w n (s, t + 1) = w n (s, t))
    (hfl : ∀ n z, σ n ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (w n z))
      (ω.perturbedMFDeriv Ks Kt (w n) z).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity Ks Kt (w n)) (Ici (σ n) ×ˢ Ico 0 1)) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J z x v = J₀ x v) ∧ ∃ η > 0,
        IsBubbleTree ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e η (w ∘ χ) (fun _ ↦ 0) (fun _ ↦ 1) z
          (m z) := by
  refine hω.exists_strictMono_forall_isBubbleTree_comp_of_eventually_contMDiffOn hKs hKt hJ hJt
    hJ₀ hKsper hKtper he he_inj hZ hvper hint_v hm₀ hm fun S ↦ ?_
  filter_upwards [hσ.eventually (eventually_le_atBot (-S))] with n hn
  -- Once `σₙ ≤ -S`, the bounded set `B_S(0) ∩ ℝ × (-1, 1)` lies in the half-cylinder `s > σₙ`.
  have hs {y : ℝ × ℝ} (hy : y ∈ ball (0 : ℝ × ℝ) S ∩ univ ×ˢ Ioo (-1) 1) : σ n < y.1 := by
    have h := norm_fst_le y
    rw [Real.norm_eq_abs] at h
    linarith [(abs_lt.1 (h.trans_lt (mem_ball_zero_iff.1 hy.1))).1]
  refine ⟨(hw n).mono fun y hy ↦ ⟨hs hy, mem_univ _⟩, fun y hy ↦ hfl n y (hs hy).le, ?_⟩
  -- The energy density, of period one in `t`, is integrable over `[σₙ, ∞) × [-1, 1)`.
  exact (ω.integrableOn_floerEnergyDensity_prod_Ico_neg_one_one_of_periodic hKsper hKtper
    (hper n) (hint n)).mono_set fun y hy ↦ ⟨mem_Ici.2 (hs hy).le, Ioo_subset_Ico_self hy.2.2⟩

/-- **Gromov–Floer compactness for Floer solutions on long necks in a closed manifold, with a
bubble tree at every bubbling point.** Let `ω` be a nondegenerate two-form on a compact
boundaryless manifold `M`. Let `K = K_s ds + K_t dt` have `C³` components and let `J(z, x)` be
almost complex structures tamed by `ω` and `C²` in the charts of `M`, all of period one in `t` and
independent of `s` for `s ≤ a` and for `s ≥ b`, with every frozen structure `J(z, ·)` a smooth
almost complex structure. Let `e : M → F` be an injective `C¹` map into a normed space, such as the
Whitney embedding. There is a threshold `δ > 0` with the following property.

Let `σₖ → -∞` and `τₖ → ∞`, and let `uₖ : ℝ × ℝ → M` be smooth maps of period one in `t` which
solve the Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)` on the bands `σₖ ≤ s ≤ τₖ`, with
integrable Floer energy density over the rectangles `[σₖ, τₖ] × [0, 1)` and Floer energy over them
at most `E₀`. Then there are a subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)` with
`#Z * δ ≤ E₀`, a map `v` of period one in `t` and masses `m` such that, writing `G` for the
complement of the translates `Z + (0, n)` of `Z`,

* `v` is `C¹` on `G`, the solutions converge to it on `G` locally uniformly after applying `e`,
  and it solves the Floer equation there, with energy density integrable over the strip;
* every point `z ∈ Z` carries a mass `m z ≥ δ`: for small `ε > 0` the energies of `u_{φ n}` over
  `B_ε(z)` converge to `m z` plus the energy of `v` over the punctured disc, and
  `∫_{ℝ × [0, 1)} ρ(v) + ∑ m z ≤ E₀`;
* every point `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ φ`, for the smooth structure
  `J₀ = J(z, ·)` frozen at `z`, with a mass gap `η > 0`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`, for the trivial rescaling `w ↦ u_{φ n}(0 + 1 • w)`). -/
theorem exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends_Icc
    (hω : ω.IsNondegenerate) (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) {a b : ℝ}
    (hKsa : ∀ s t, s ≤ a → Ks (s, t) = Ks (a, t)) (hKta : ∀ s t, s ≤ a → Kt (s, t) = Kt (a, t))
    (hJa : ∀ s t, s ≤ a → J (s, t) = J (a, t)) (hKsb : ∀ s t, b ≤ s → Ks (s, t) = Ks (b, t))
    (hKtb : ∀ s t, b ≤ s → Kt (s, t) = Kt (b, t)) (hJb : ∀ s t, b ≤ s → J (s, t) = J (b, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃σ τ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto σ atTop atBot →
      Tendsto τ atTop atTop → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, z.1 ∈ Icc (σ k) (τ k) → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u k z)) (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (Icc (σ k) (τ k) ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Icc (σ k) (τ k) ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity Ks Kt (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt v y) + ∑ z ∈ Z, m z ≤ E₀ ∧
        ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e η (u ∘ φ) (fun _ ↦ 0)
            (fun _ ↦ 1) z (m z) := by
  obtain ⟨δ, hδ, hacc⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Icc
      hω hKs hKt hJ hJt hKsper hKtper hJper hKsa hKta hJa hKsb hKtb hJb he he_inj
  refine ⟨δ, hδ, fun σ τ u E₀ hσ hτ hu hper hfl hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hZ, hcard, -, -, hv, hvper, hconv, -, -, hvfl, hint_v, hδm, hm, hmE⟩ :=
    hacc hσ hτ hu hper hfl hint hE
  -- From some index on, every bounded set `B_S(0) ∩ ℝ × (-1, 1)` lies in the bands, on which the
  -- solutions solve the Floer equation, with energy density integrable there by periodicity.
  obtain ⟨χ, hχ, htree⟩ := hω.exists_strictMono_forall_isBubbleTree_comp_of_eventually_contMDiffOn
    hKs hKt hJ hJt (fun z _ ↦ hJ₀ z) hKsper hKtper he he_inj (w := fun n ↦ u (φ n)) hZ hvper
    hint_v (fun z hz ↦ hδ.trans_le (hδm z hz)) hm fun S ↦
      ((hσ.comp hφ.tendsto_atTop).eventually_ball_subset_Icc_prod (hτ.comp hφ.tendsto_atTop)
        (0 : ℝ × ℝ) S).mono fun n hn ↦ ⟨(hu _).contMDiffOn, fun y hy ↦ hfl _ y (hn hy.1).1,
          (ω.integrableOn_floerEnergyDensity_prod_Ico_neg_one_one_of_periodic hKsper hKtper
            (hper _) (hint _)).mono_set fun y hy ↦ ⟨(hn hy.1).1, Ioo_subset_Ico_self hy.2.2⟩⟩
  exact ⟨φ ∘ χ, Z, v, m, hφ.comp hχ, hZ, hcard, hv, hvper, hconv.comp_tendsto hχ.tendsto_atTop,
    hvfl, hint_v, hδm, fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχ.tendsto_atTop, hmE, htree⟩

/-- **Gromov–Floer compactness in a closed manifold for Floer data independent of `s` near the
ends, with a bubble tree at every bubbling point.** Under the hypotheses of
`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends_Icc`, there is a
threshold `δ > 0` with the following property. Let `uₖ : ℝ × ℝ → M` be smooth solutions of the
Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)`, of period one in `t`, with integrable Floer
energy density over the strip `ℝ × [0, 1)` and Floer energy over it at most `E₀`, such as
continuation cylinders. Then there are a subsequence `φ`, a finite set `Z` of bubbling points in the
strip with `#Z * δ ≤ E₀`, a limit `v` and masses `m` with the conclusions of that theorem: `v` is a
solution of finite energy off the translates of `Z`, every `z ∈ Z` carries a mass `m z ≥ δ`, with
`∫_{ℝ × [0, 1)} ρ(v) + ∑ m z ≤ E₀`, and a bubble tree of mass `m z` along `u ∘ φ`, for the smooth
structure `J(z, ·)` frozen at `z`. -/
theorem exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends
    (hω : ω.IsNondegenerate) (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Kt))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) {a b : ℝ}
    (hKsa : ∀ s t, s ≤ a → Ks (s, t) = Ks (a, t)) (hKta : ∀ s t, s ≤ a → Kt (s, t) = Kt (a, t))
    (hJa : ∀ s t, s ≤ a → J (s, t) = J (a, t)) (hKsb : ∀ s t, b ≤ s → Ks (s, t) = Ks (b, t))
    (hKtb : ∀ s t, b ≤ s → Kt (s, t) = Kt (b, t)) (hJb : ∀ s t, b ≤ s → J (s, t) = J (b, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv Ks Kt (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
            (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity Ks Kt (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity Ks Kt v y) + ∑ z ∈ Z, m z ≤ E₀ ∧
        ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e η (u ∘ φ) (fun _ ↦ 0)
            (fun _ ↦ 1) z (m z) := by
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends_Icc hω hKs hKt hJ
      hJt hJ₀ hKsper hKtper hJper hKsa hKta hJa hKsb hKtb hJb he he_inj
  refine ⟨δ, hδ, fun u E₀ hu hper hfl hint hE ↦ ?_⟩
  -- Solutions on the whole cylinder are solutions on the bands `-k ≤ s ≤ k`.
  have hband (k : ℕ) := integrableOn_and_setIntegral_prod_le_of_subset hω
    (fun z _ ↦ hJt z _) MeasurableSet.univ (subset_univ (Icc (-(k : ℝ)) k))
    (fun z _ ↦ hfl k z) (hint k) (hE k)
  exact h1 (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
    hu hper (fun k z _ ↦ hfl k z) (fun k ↦ (hband k).1) fun k ↦ (hband k).2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- The convergence off the translates of a finite set `Z`, that of the energies over small discs
about the points of `Z`, whose limits `L z ε` record the masses there, and the bubble trees there,
as in `exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends`, all pass to a
further subsequence `w ∘ ψ`. -/
theorem tendstoLocallyUniformlyOn_and_forall_tendsto_and_forall_isBubbleTree_comp
    {w : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)} {μ : ℝ × ℝ → ℝ}
    {L : ℝ × ℝ → ℝ → ℝ}
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ w n) (e ∘ v) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hball : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity Ks Kt (w n) y) atTop (𝓝 (L z ε)))
    (htree : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J₀ x v) ∧
      ∃ η > 0, IsBubbleTree ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e η w (fun _ ↦ 0) (fun _ ↦ 1) z (μ z))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    TendstoLocallyUniformlyOn (fun n ↦ e ∘ w (ψ n)) (e ∘ v) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
    (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity Ks Kt (w (ψ n)) y) atTop (𝓝 (L z ε))) ∧
    ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J₀ x v) ∧
      ∃ η > 0, IsBubbleTree ω (fun _ ↦ Ks) (fun _ ↦ Kt) J₀ e η (w ∘ ψ) (fun _ ↦ 0) (fun _ ↦ 1) z
        (μ z) :=
  ⟨hconv.comp_tendsto hψ.tendsto_atTop,
    fun z hz ↦ (hball z hz).mono fun _ h ↦ h.comp hψ.tendsto_atTop,
    fun z hz ↦ (htree z hz).imp fun _ h ↦ ⟨h.1, h.2.imp fun _ h ↦ ⟨h.1, h.2.comp_strictMono hψ⟩⟩⟩

end OfEnds

section Cylindrical

variable {H : ℝ → M → ℝ} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [NormedSpace ℝ F] in
/-- **Levels read at heights, extracted again along one subsequence with a bubble tree at every
bubbling point.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, let
`H` be a `C⁴` Hamiltonian of period one, let `J_t` be structures tamed by `ω`, `C³` in the charts
of `M`, and let `e` be continuous and injective. Let levels `v i`, running from orbits `γ i` to
`γ (i + 1)`, be the limits of the maps `uₖ` read at heights `σ i k`, off the translates of finite
sets `Z i`. Suppose that along every subsequence `ψ`, the maps read at the heights of each level
have along a further subsequence a limit `v'` off the translates of a finite set `Z'`, a Floer
cylinder there of finite energy, with masses `μ` and a bubble tree at every point of `Z'`, as the
one-height theorems
`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_comp_add_cylindrical`,
`exists_pos_forall_exists_isBubbleTree_off_translates_add_Ici` and
`exists_pos_forall_exists_isBubbleTree_off_translates_add_Ioo` give. Then this holds along one
subsequence `ψ` at the heights of every level, with every new limit a `C³` solution on the whole
plane, by removal of singularities, and running between the same orbits as its level: off the
translates of `Z i` and `Z'` both are limits of the same maps, so they agree far out along both
ends. -/
theorem exists_strictMono_forall_isBubbleTree_comp_add_of_forall_strictMono
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (he : Continuous e) (he_inj : Injective e)
    {δ E₀ : ℝ} {u : ℕ → ℝ × ℝ → M} {m : ℕ} {σ : Fin m → ℕ → ℝ} {γ : Fin (m + 1) → ℝ → M}
    {Z : Fin m → Finset (ℝ × ℝ)} {v : Fin m → ℝ × ℝ → M}
    (hconv : ∀ i, TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u n (z + (σ i n, 0))) (e ∘ v i)
      atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i})
    (hends : ∀ i, TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
      (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
      TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
      ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t)))
    (h : ∀ i ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ (φ : ℕ → ℕ) (Z' : Finset (ℝ × ℝ)) (v' : ℝ × ℝ → M)
      (μ : ℝ × ℝ → ℝ), StrictMono φ ∧
      (Z' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z'.card * δ ≤ E₀ ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'} ∧
      (∀ s t, v' (s, t + 1) = v' (s, t)) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (ψ (φ n)) (z + (σ i (ψ (φ n)), 0)))
        (e ∘ v') atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'} ∧
      (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v' y))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v' y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v') (univ ×ˢ Ico 0 1) ∧
      (∀ z ∈ Z', δ ≤ μ z) ∧
      (∀ z ∈ Z', ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
            (fun w ↦ u (ψ (φ n)) (w + (σ i (ψ (φ n)), 0))) y) atTop
        (𝓝 (μ z + ∫ y in ball z ε \ {z},
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v' y))) ∧
      (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v' y) +
        ∑ z ∈ Z', μ z ≤ E₀ ∧
      ∀ z ∈ Z', ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z.2 x v = J₀ x v) ∧
        ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ H w.2) J₀ e η
          (fun n w ↦ u (ψ (φ n)) (w + (σ i (ψ (φ n)), 0))) (fun _ ↦ 0) (fun _ ↦ 1) z (μ z)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i, ∃ (Z' : Finset (ℝ × ℝ)) (v' : ℝ × ℝ → M)
      (μ : ℝ × ℝ → ℝ),
      (Z' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z'.card * δ ≤ E₀ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 v' ∧ (∀ s t, v' (s, t + 1) = v' (s, t)) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (ψ n) (z + (σ i (ψ n), 0))) (e ∘ v')
        atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'} ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v' y))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v' y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v') (univ ×ˢ Ico 0 1) ∧
      (∀ z ∈ Z', δ ≤ μ z) ∧
      (∀ z ∈ Z', ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
            (fun w ↦ u (ψ n) (w + (σ i (ψ n), 0))) y) atTop
        (𝓝 (μ z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v' y))) ∧
      (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v' y) +
        ∑ z ∈ Z', μ z ≤ E₀ ∧
      (∀ z ∈ Z', ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z.2 x v = J₀ x v) ∧
        ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ w ↦ H w.2) J₀ e η
          (fun n w ↦ u (ψ n) (w + (σ i (ψ n), 0))) (fun _ ↦ 0) (fun _ ↦ 1) z (μ z)) ∧
      TendstoUniformly (fun s t ↦ e (v' (s, t))) (e ∘ γ i.castSucc) atBot ∧
      (∀ t, Tendsto (fun s ↦ v' (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
      TendstoUniformly (fun s t ↦ e (v' (s, t))) (e ∘ γ i.succ) atTop ∧
      ∀ t, Tendsto (fun s ↦ v' (s, t)) atTop (𝓝 (γ i.succ t)) := by
  classical
  have : T2Space M := .of_injective_continuous he_inj he
  refine (extraction_forall_mem_finset (s := Finset.univ) (fun i _ ψ hψ ↦ ?_)
    fun i _ ψ ψ' hψ' hP ↦ ?_).imp fun _ hψ ↦ ⟨hψ.1, fun i ↦ hψ.2 i (Finset.mem_univ i)⟩
  · -- The maps read at the heights of the level `i`, along `ψ`, converge with bubble trees.
    obtain ⟨φ, Z', v', μ, hφ, hZ', hcard, hv', hv'per, hconv', hfl', hint', hμ, hball, hsum,
      htree⟩ := h i hψ
    -- Off the translates of `Z i` and `Z'` both are limits of the same maps, so they agree far
    -- out along both ends, and the new limit runs between the orbits of the level.
    have hagree {l : Filter ℝ} (hl : ∀ a, ∀ᶠ s in l, s ≠ a) :
        ∀ᶠ s in l, ∀ t, v' (s, t) = v i (s, t) :=
      (eventually_forall_eq_of_forall_fract_snd_notMem
        (fun _ hz ↦ ((hconv i).tendsto_at hz).comp (hψ.comp hφ).tendsto_atTop)
        (fun _ hz ↦ hconv'.tendsto_at hz) hl).mono fun _ h t ↦ he_inj (h t)
    have htop := hagree fun a ↦ eventually_ne_atTop a
    have hbot := hagree fun a ↦ eventually_ne_atBot a
    obtain ⟨hbotu, hbotp, htopu, htopp⟩ := hends i
    obtain ⟨hbotu', hbotp'⟩ := hbotu.comp_and_tendsto_congr hbotp hbot
    obtain ⟨htopu', htopp'⟩ := htopu.comp_and_tendsto_congr htopp htop
    -- The new limit extends over its bubbling points.
    obtain ⟨w, hw, hwper, hwconv, hwfl, hwint, hwE, hwball, hwends⟩ :=
      hω.exists_contMDiff_level_of_finite_energy_cylindrical (n := 3) le_rfl hH hHper hJ hJt hv'
        hv'per hfl' hint' hconv' hbotu' hbotp' htopu' htopp'
    exact ⟨φ, hφ, Z', w, μ, hZ', hcard, hw, hwper, hwconv, hwfl, hwint, hμ,
      fun z hz ↦ (hball z hz).mono fun r h ↦ hwball z r ▸ h, hwE ▸ hsum, htree, hwends⟩
  · -- Everything passes to a further subsequence.
    obtain ⟨Z', v', μ, hZ', hcard, hv', hv'per, hconv', hfl', hint', hμ, hball, hsum, htree,
      hends'⟩ := hP
    obtain ⟨hconv'', hball', htree'⟩ :=
      tendstoLocallyUniformlyOn_and_forall_tendsto_and_forall_isBubbleTree_comp hconv' hball htree
        hψ'
    exact ⟨Z', v', μ, hZ', hcard, hv', hv'per, hconv'', hfl', hint', hμ, hball', hsum, htree',
      hends'⟩

/-- **Gromov–Floer compactness for Floer cylinders in a closed manifold, with a bubble tree at
every bubbling point.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`,
let `H` be a `C³` Hamiltonian of period one in time, and let `J_t(x)` be almost complex structures
on the tangent spaces of `M`, of period one in `t`, tamed by `ω` and `C²` in the charts of `M`, with
every frozen structure `J_t` a smooth almost complex structure. Let `e : M → F` be an injective `C¹`
map into a normed space, such as the Whitney embedding. There is a threshold `δ > 0` with the
following property. Let `uₖ : ℝ × ℝ → M` be smooth solutions of the Floer equation
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0`, of period one in `t`, with integrable Floer energy density
over the strip `ℝ × [0, 1)` and Floer energy over it at most `E₀`. Then there are a subsequence
`φ`, a finite set `Z` of bubbling points in the strip with `#Z * δ ≤ E₀`, a limit `v` and masses
`m` such that `v` is a Floer cylinder of finite energy off the translates of `Z`, every `z ∈ Z`
carries a mass `m z ≥ δ`, with `∫_{ℝ × [0, 1)} ρ(v) + ∑ m z ≤ E₀`, and every `z = (s, t) ∈ Z`
carries a bubble tree of mass `m z` along `u ∘ φ`, for the smooth structure `J_t` frozen at `z`,
with a mass gap `η > 0`. -/
theorem exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_cylindrical
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v)
          (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y) +
          ∑ z ∈ Z, m z ≤ E₀ ∧
        ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z.2 x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ z ↦ H z.2) J₀ e η (u ∘ φ) (fun _ ↦ 0)
            (fun _ ↦ 1) z (m z) :=
  hω.exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends
    (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J := fun z ↦ J z.2) contMDiff_const
    (hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (fun α ↦ (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 2) hH hJ α).1) (fun z ↦ hJt z.2) (fun z ↦ hJ₀ z.2) (fun _ _ ↦ rfl)
    (fun _ t ↦ hHper t) (fun _ t ↦ hJper t) (a := 0) (b := 0) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) he he_inj

/-- **Floer solutions on a half-cylinder, read at heights escaping along it, converge with a bubble
tree at every bubbling point.** Let `ω`, `H`, `J` and `e` be as in
`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_cylindrical`. There is a
threshold `δ > 0` with the following property. Let `uₖ : ℝ × ℝ → M` be smooth maps of period one in
`t` which solve the Floer equation `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` on the half-cylinder
`s ≥ a`, with integrable Floer energy density over `[a, ∞) × [0, 1)` and Floer energy over it at
most `E₀`, such as the positive ends of continuation cylinders, and let `σₖ → ∞`. Then the
translates `wₖ(z) = uₖ(z + (σₖ, 0))` satisfy the conclusions of that theorem: along a subsequence
`φ` they converge off the translates of a finite set `Z` of bubbling points in the strip, with
`#Z * δ ≤ E₀`, to a Floer cylinder `v` of `H_t dt` and `J_t`, every `z ∈ Z` carries a mass
`m z ≥ δ`, with `∫_{ℝ × [0, 1)} ρ(v) + ∑ m z ≤ E₀`, and every `z = (s, t) ∈ Z` carries a bubble tree
of mass `m z` along `w ∘ φ`, for the smooth structure `J_t` frozen at `z`. -/
theorem exists_pos_forall_exists_isBubbleTree_subseq_off_finset_comp_add_cylindrical
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃a : ℝ⦄ ⦃σ : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto σ atTop atTop →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, a ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
        (Ici a ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ici a ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (σ (φ n), 0))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v)
          (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2)
              (fun w ↦ u (φ n) (w + (σ (φ n), 0))) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z},
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v y) +
          ∑ z ∈ Z, m z ≤ E₀ ∧
        ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z.2 x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ z ↦ H z.2) J₀ e η
            ((fun k w ↦ u k (w + (σ k, 0))) ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_exists_isBubbleTree_subseq_off_finset_translates_of_ends_Icc
      (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J := fun z ↦ J z.2) contMDiff_const
      (hH.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
      (fun α ↦ (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
        (n := 2) hH hJ α).1) (fun z ↦ hJt z.2) (fun z ↦ hJ₀ z.2) (fun _ _ ↦ rfl)
      (fun _ t ↦ hHper t) (fun _ t ↦ hJper t) (a := 0) (b := 0) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      he he_inj
  refine ⟨δ, hδ, fun a σ u E₀ hσ hu hper hfl hint hE ↦ ?_⟩
  -- The translate `wₖ` solves the Floer equation on `s ≥ a - σₖ`, with energy at most `E₀` there,
  -- so on the bands `a - σₖ ≤ s ≤ k`.
  have htr (k : ℕ) := ω.isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_add_right
    (U := {z | a ≤ z.1}) (c := σ k) (fun z hz ↦ hfl k z hz) (hint k) (hE k)
  have hpre (k : ℕ) : (· + ((σ k, 0) : ℝ × ℝ)) ⁻¹' (Ici a ×ˢ Ico 0 1) =
      Ici (a - σ k) ×ˢ Ico 0 1 := by
    ext z
    simp
  have hfl' (k : ℕ) (z : ℝ × ℝ) (hz : z.1 ∈ Ici (a - σ k)) :=
    (htr k).1 z (by simp only [mem_preimage, mem_ofPred_eq, Prod.fst_add]; linarith [mem_Ici.1 hz])
  have hband (k : ℕ) := integrableOn_and_setIntegral_prod_le_of_subset hω (J := fun z ↦ J z.2)
    (S := Icc (a - σ k) k) (T := Ici (a - σ k)) (fun z _ ↦ hJt z.2 _) measurableSet_Ici
    Icc_subset_Ici_self (hfl' k)
    (by simpa only [hpre] using (htr k).2.1) (by simpa only [hpre] using (htr k).2.2)
  exact h (σ := fun k ↦ a - σ k) (τ := fun k ↦ (k : ℝ)) (u := fun k w ↦ u k (w + (σ k, 0)))
    (by simpa only [sub_eq_add_neg, comp_def] using
      tendsto_atBot_add_const_left atTop a (tendsto_neg_atTop_atBot.comp hσ))
    tendsto_natCast_atTop_atTop
    (fun k ↦ (hu k).comp (contDiff_id.add contDiff_const).contMDiff)
    (fun k s t ↦ by simpa only [Prod.mk_add_mk, add_zero] using hper k (s + σ k) t)
    (fun k z hz ↦ hfl' k z hz.1) (fun k ↦ (hband k).1) fun k ↦ (hband k).2

/-- **A chain of levels read at heights along a half-cylinder, with a bubble tree at every bubbling
point of every level.** Let `ω`, `H`, `J` and `e` be as in
`exists_pos_forall_exists_isBubbleTree_subseq_off_finset_comp_add_cylindrical`, except that `H` is
`C⁴` and the structures `J_t` are `C³` in the charts of `M`. There is a threshold `δ > 0` with the
following property. Let `uₖ` be smooth maps of period one in `t` solving the Floer
equation of `H_t dt` and `J_t` on the half-cylinder `s ≥ a`, with energy at most `E₀` there, and let
levels `v i`, running from orbits `γ i` to `γ (i + 1)`, be the limits of the cylinders read at
heights `σ i k → ∞`, off the translates of finite sets `Z i`, as the levels breaking off the
positive end of a continuation cylinder are. Then along one subsequence `ψ`, the cylinders read at
the heights of every level, `z ↦ u_(ψ n)(z + (σ i (ψ n), 0))`, converge, off the translates of a
finite set `Z' i`, to a `C³` Floer cylinder `v' i` on the whole plane, of finite energy, running
between the same orbits `γ i` and `γ (i + 1)`. Every point of `Z' i` carries a mass at least `δ` and
a bubble tree of that mass along the cylinders read at the heights, and the energy of `v' i` and the
masses at `Z' i` together are at most `E₀`. -/
theorem exists_pos_forall_exists_strictMono_forall_isBubbleTree_comp_add_cylindrical
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃a E₀ : ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, a ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k))
        (Ici a ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ici a ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (u k) z ≤ E₀) →
      ∀ ⦃m : ℕ⦄ ⦃σ : Fin m → ℕ → ℝ⦄ ⦃γ : Fin (m + 1) → ℝ → M⦄ ⦃Z : Fin m → Finset (ℝ × ℝ)⦄
        ⦃v : Fin m → ℝ × ℝ → M⦄, (∀ i, Tendsto (σ i) atTop atTop) →
      (∀ i, TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u n (z + (σ i n, 0))) (e ∘ v i)
        atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i}) →
      (∀ i, TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
        (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
        TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
        ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i, ∃ (Z' : Finset (ℝ × ℝ)) (v' : ℝ × ℝ → M)
        (μ : ℝ × ℝ → ℝ),
        (Z' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z'.card * δ ≤ E₀ ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 v' ∧ (∀ s t, v' (s, t + 1) = v' (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (ψ n) (z + (σ i (ψ n), 0))) (e ∘ v')
          atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'} ∧
        (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v' y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v' y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v')
          (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z', δ ≤ μ z) ∧
        (∀ z ∈ Z', ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2)
              (fun w ↦ u (ψ n) (w + (σ i (ψ n), 0))) y) atTop
          (𝓝 (μ z + ∫ y in ball z ε,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v' y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v' y) +
          ∑ z ∈ Z', μ z ≤ E₀ ∧
        (∀ z ∈ Z', ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z.2 x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0) (fun _ z ↦ H z.2) J₀ e η
            ((fun k w ↦ u k (w + (σ i k, 0))) ∘ ψ) (fun _ ↦ 0) (fun _ ↦ 1) z (μ z)) ∧
        TendstoUniformly (fun s t ↦ e (v' (s, t))) (e ∘ γ i.castSucc) atBot ∧
        (∀ t, Tendsto (fun s ↦ v' (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
        TendstoUniformly (fun s t ↦ e (v' (s, t))) (e ∘ γ i.succ) atTop ∧
        ∀ t, Tendsto (fun s ↦ v' (s, t)) atTop (𝓝 (γ i.succ t)) := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_exists_isBubbleTree_subseq_off_finset_comp_add_cylindrical
      (hH.of_le (by norm_num)) hHper (fun α ↦ (hJ α).of_le (by norm_num)) hJper hJt hJ₀ he he_inj
  exact ⟨δ, hδ, fun a E₀ u hu hper hfl hint hE m σ γ Z v hσ hconv hends ↦
    exists_strictMono_forall_isBubbleTree_comp_add_of_forall_strictMono hω hH hHper hJ hJt
      he.continuous he_inj hconv hends fun i ψ hψ ↦
        h (a := a) (σ := σ i ∘ ψ) (u := fun k ↦ u (ψ k)) ((hσ i).comp hψ.tendsto_atTop)
          (fun _ ↦ hu _) (fun _ ↦ hper _) (fun _ ↦ hfl _) (fun _ ↦ hint _) fun _ ↦ hE _⟩

end Cylindrical

end TauCeti.SmoothTwoForm.IsNondegenerate
