/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Geometry.Symplectic.Floer.Compactness.LowerSemicontinuity
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.BrokenLimit
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Tree
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Contractible
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The total energy of a broken Floer trajectory

Let `u_k` be Floer trajectories between fixed contractible orbits in a closed manifold `M`, for a
Hamiltonian all of whose one-periodic orbits are nondegenerate, with energies at most `A`. Along a
subsequence their translates by heights which drift apart converge to a chain of levels, off
finitely many points at which spheres bubble off
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_levels_of_floer`). That
theorem bounds the energy of every single level by `A`. This file bounds the energy of all of them
together with their bubbles, and concludes that bubbles can only appear at the cost of a definite
amount of energy.

* **The total energy**
  (`TauCeti.SmoothTwoForm.IsNondegenerate.eventually_lt_setIntegral_floerEnergyDensity_of_drift`).
  The levels are seen in windows of the cylinder around the heights. As the heights drift apart
  these windows become disjoint, so the energies of `u_k` over them add up to at most the energy of
  `u_k`. By lower semicontinuity, a large window eventually carries almost all of the energy of its
  level and of the bubbles there.
* **No bubbles without loss of energy**
  (`TauCeti.SmoothTwoForm.exists_pos_forall_exists_brokenLimit_isFloerTrajectory`). Every bubble
  carries at least a fixed energy `ε`, which depends only on the data. So if the levels have total
  energy larger than `A - ε`, then there are no bubbles, and the translates converge to the levels
  locally uniformly on the whole plane.

The second statement does not ask that `M` be weakly exact. It reduces the exclusion of bubbles to a
comparison of the energy of the limit with the energies of the `u_k`, which can be made in terms of
the index in a monotone manifold.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of the spaces of connecting trajectories up to breaking and bubbling.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Sections 4.6 and 5.3, on the energy of the limits of
  `J`-holomorphic curves and their bubbles.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.1, on compactness up to breaking and bubbling.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer

section Windows

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M]

/-- **The energies over disjoint windows of a cylinder add up to at most the energy.** Let `u` be a
map with nonnegative integrable energy density, and let `σ i` be finitely many heights at distance
at least `2 R` from each other. Then the energies over `(-R, R) × [0, 1)` of the translates
`z ↦ u (z + (σ i, 0))` add up to at most the energy of `u` over `ℝ × [0, 1)`. -/
theorem sum_setIntegral_floerEnergyDensity_comp_add_le (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ)
    {u : ℝ × ℝ → M} (hnn : ∀ z, 0 ≤ ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) (univ ×ˢ Ico 0 1))
    {ι : Type*} [Fintype ι] {σ : ι → ℝ} {R : ℝ} (hσ : ∀ i j, i ≠ j → 2 * R ≤ |σ i - σ j|) :
    ∑ i, ∫ z in Ioo (-R) R ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (fun w ↦ u (w + (σ i, 0))) z ≤
      ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z := by
  have hpre (i : ι) : Ioo (-R) R ×ˢ Ico (0 : ℝ) 1 =
      (· + ((σ i, 0) : ℝ × ℝ)) ⁻¹' (Ioo (σ i - R) (σ i + R) ×ˢ Ico 0 1) := by
    ext z
    simp only [mem_preimage, mem_prod, Prod.fst_add, Prod.snd_add, add_zero, mem_Ioo]
    exact and_congr_left' ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hdisj : Pairwise (Disjoint on fun i ↦ Ioo (σ i - R) (σ i + R) ×ˢ Ico (0 : ℝ) 1) :=
    fun i j hij ↦ Set.disjoint_left.2 fun z hi hj ↦ (hσ i j hij).not_gt <|
      abs_sub_lt_iff.2 ⟨by linarith [hi.1.1, hj.1.2], by linarith [hi.1.2, hj.1.1]⟩
  have hwin (i : ι) : Ioo (σ i - R) (σ i + R) ×ˢ Ico (0 : ℝ) 1 ⊆ univ ×ˢ Ico 0 1 :=
    prod_mono_left (subset_univ _)
  simp only [fun i ↦ (congrArg (fun S ↦ ∫ z in S, ω.floerEnergyDensity (fun _ _ ↦ 0)
    (fun w ↦ H w.2) (fun w ↦ u (w + (σ i, 0))) z) (hpre i)).trans
      (ω.setIntegral_floerEnergyDensity_cylindrical_comp_add_right H u (σ i) _)]
  rw [← integral_iUnion_fintype (fun i ↦ measurableSet_Ioo.prod measurableSet_Ico) hdisj
    fun i ↦ hint.mono_set (hwin i)]
  exact setIntegral_mono_set hint (.of_forall hnn) (iUnion_subset hwin).eventuallySubset

end Windows

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] {ω : SmoothTwoForm I M}
  {H : ℝ → M → ℝ} {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **The energy bounds the total energy of the levels and their bubbles.** Let `u_n` be smooth
Floer cylinders in a closed manifold, of period one in `t`, and let `σ i n` be finitely many heights
which drift apart. Suppose that the translates of `u_n` by `σ i n` converge pointwise to levels
`v i` of finite energy, off the translates by `(0, k)`, `k ∈ ℤ`, of finite sets
`Z i ⊆ ℝ × [0, 1)`, and that the points `z ∈ Z i` carry masses `μ i z`, the energies of the
translates lost there. Then the energy of `u_n` over `ℝ × [0, 1)` eventually exceeds every number
less than the sum of the energies of all the levels and of all the masses. The maps are compared
through an injective `C¹` map `e` into a normed space. -/
theorem IsNondegenerate.eventually_lt_setIntegral_floerEnergyDensity_of_drift
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ n, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n))
    (hper : ∀ n s t, u n (s, t + 1) = u n (s, t))
    (hfl : ∀ n z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u n z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u n) z).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u n))
      (univ ×ˢ Ico 0 1)) {m : ℕ} {σ : Fin m → ℕ → ℝ}
    (hσ : ∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop)
    {Z : Fin m → Finset (ℝ × ℝ)} (hZ : ∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1)
    {v : Fin m → ℝ × ℝ → M} {μ : Fin m → ℝ × ℝ → ℝ} (hvper : ∀ i s t, v i (s, t + 1) = v i (s, t))
    (hlim : ∀ i, ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
      Tendsto (fun n ↦ e (u n (y + (σ i n, 0)))) atTop (𝓝 (e (v i y))))
    (hintv : ∀ i, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i))
      (univ ×ˢ Ico 0 1))
    (hμ : ∀ i, ∀ z ∈ Z i, ∃ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u n (w + (σ i n, 0))) y) atTop
      (𝓝 (μ i z + ∫ y in ball z ε, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i) y)))
    {a : ℝ} (ha : a < ∑ i, ((∫ y in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i) y) + ∑ z ∈ Z i, μ i z)) :
    ∀ᶠ n in atTop, a < ∫ y in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u n) y := by
  set T : Fin m → ℝ := fun i ↦ (∫ y in univ ×ˢ Ico 0 1,
    ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i) y) + ∑ z ∈ Z i, μ i z
  -- Lower the energy of every level a little, keeping the sum above `a`.
  have hcont : Continuous fun η : ℝ ↦ ∑ i, (T i - η) := by fun_prop
  obtain ⟨η, haη, hη⟩ : ∃ η : ℝ, a < ∑ i, (T i - η) ∧ 0 < η :=
    (((hcont.tendsto' 0 _ (by simp)).eventually (lt_mem_nhds ha)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)) |>.and (eventually_mem_nhdsWithin)).exists
  -- On large windows, eventually every level carries nearly its energy.
  have htr (n : ℕ) (c : ℝ) :=
    (ω.isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_add_right (U := univ) (c := c)
      (fun z _ ↦ hfl n z) (hint n) le_rfl).1
  have hlevel (i : Fin m) := hω.eventually_eventually_lt_setIntegral_floerEnergyDensity_cylindrical
    hH hHper hJ hJt he he_inj (w := fun n z ↦ u n (z + (σ i n, 0)))
    (fun R ↦ .of_forall fun n ↦ ⟨((hu n).comp
      (contDiff_id.add contDiff_const).contMDiff).contMDiffOn, fun y _ ↦ htr n _ y (mem_univ _)⟩)
    (fun n s t ↦ by simpa only [Prod.mk_add_mk, add_zero] using hper n (s + σ i n) t)
    (hZ i) (hvper i) (hlim i) (hintv i) (hμ i) (sub_lt_self (T i) hη)
  obtain ⟨R, hR⟩ := (eventually_all.2 hlevel).exists
  -- Eventually the windows are disjoint.
  have hsep (i j : Fin m) (hij : i ≠ j) : ∀ᶠ n in atTop, 2 * R ≤ |σ i n - σ j n| := by
    rcases lt_or_gt_of_ne hij with h | h
    · simp only [abs_sub_comm (σ i _)]
      exact (tendsto_abs_atTop_atTop.comp (hσ i j h)).eventually_ge_atTop _
    · exact (tendsto_abs_atTop_atTop.comp (hσ j i h)).eventually_ge_atTop _
  filter_upwards [eventually_all.2 hR, eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
    eventually_imp_distrib_left.2 (hsep i j)] with n hl hd
  exact haη.trans_le <| (Finset.sum_le_sum fun i _ ↦ (hl i).le).trans <|
    ω.sum_setIntegral_floerEnergyDensity_comp_add_le H
      (fun z ↦ floerEnergyDensity_nonneg hω (hJt _ _) (hfl n z)) (hint n) hd

section BrokenLimit

variable [T2Space M]

/-- Contractibility passes back along a chain of finite-energy solutions of the Floer equation
ending at a contractible orbit, so the chain consists of Floer trajectories. -/
private theorem forall_isFloerTrajectory_of_chain (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) {m : ℕ}
    {γ : Fin (m + 1) → ℝ → M} {w : Fin m → ℝ × ℝ → M}
    (hw : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (w i)) (hper : ∀ i s t, w i (s, t + 1) = w i (s, t))
    (hfl : ∀ i z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (w i z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (w i) z).toLinearMap)
    (hint : ∀ i, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (w i))
      (univ ×ˢ Ico 0 1))
    (hbot : ∀ i t, Tendsto (w i) (atBot ×ˢ 𝓝 t) (𝓝 (γ i.castSucc t)))
    (htop : ∀ i t, Tendsto (w i) (atTop ×ˢ 𝓝 t) (𝓝 (γ i.succ t)))
    (hγ : γ (Fin.last m) ∈ contractiblePeriodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    (∀ j, γ j ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) ∧
      ∀ i, IsFloerTrajectory ω H J (γ i.castSucc) (γ i.succ) (w i) := by
  have hw' (i : Fin m) := IsFloerTrajectory.of_right_mem_contractiblePeriodicSolutions hω hH hJ
    (hw i) (hper i) (hfl i) (hint i) (hbot i) (htop i)
  have h (j : Fin (m + 1)) :
      γ j ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 := by
    induction j using Fin.reverseInduction with
    | last => exact hγ
    | cast i hi => exact (hw' i hi).left_mem_contractiblePeriodicSolutions hω hH hHper hJ hJper hJt
  exact ⟨h, fun i ↦ hw' i (h _)⟩

/-- Masses of at least `ε > 0` at the points of finitely many finite sets have a nonnegative sum,
and if it is less than `ε` there are no points. -/
private theorem sum_masses_nonneg_and_eq_empty {ε : ℝ} (hε : 0 < ε) {α : Type*} {m : ℕ}
    {Z : Fin m → Finset α} {μ : Fin m → α → ℝ} (hμ : ∀ i, ∀ z ∈ Z i, ε ≤ μ i z) :
    0 ≤ ∑ i, ∑ z ∈ Z i, μ i z ∧ (∑ i, ∑ z ∈ Z i, μ i z < ε → ∀ i, Z i = ∅) := by
  have h (i : Fin m) : 0 ≤ ∑ z ∈ Z i, μ i z :=
    Finset.sum_nonneg fun z hz ↦ hε.le.trans (hμ i z hz)
  refine ⟨Finset.sum_nonneg fun i _ ↦ h i, fun hlt i ↦
    Finset.eq_empty_of_forall_notMem fun z hz ↦ ?_⟩
  linarith [hμ i z hz, Finset.single_le_sum (fun z hz ↦ hε.le.trans (hμ i z hz)) hz,
    Finset.single_le_sum (fun i _ ↦ h i) (Finset.mem_univ i)]

/-- **Heights in a full cylinder can be moved to the positive end.** For finitely many heights
`σ i n` there are shifts `c n` with `σ i n - c n → ∞` for all `i`. -/
private theorem exists_forall_tendsto_sub_atTop {m : ℕ} (σ : Fin m → ℕ → ℝ) :
    ∃ c : ℕ → ℝ, ∀ i, Tendsto (fun n ↦ σ i n - c n) atTop atTop :=
  ⟨fun n ↦ -(∑ i, |σ i n|) - n, fun i ↦ tendsto_atTop_mono (fun n ↦ by
    linarith [neg_abs_le (σ i n), Finset.single_le_sum (f := fun i ↦ |σ i n|)
      (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i)]) tendsto_natCast_atTop_atTop⟩

/-- Uniform convergence of the loops of a map to a continuous loop, tested in an embedding `e`,
gives convergence jointly in the height and the angle. -/
private theorem tendsto_prod_of_tendstoUniformly_comp {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] {e : X → F} (he : IsInducing e) {l : Filter ℝ} {f : ℝ × ℝ → X}
    {c : ℝ → X} (hc : Continuous c)
    (h : TendstoUniformly (fun s t ↦ e (f (s, t))) (e ∘ c) l) (t : ℝ) :
    Tendsto f (l ×ˢ 𝓝 t) (𝓝 (c t)) :=
  he.tendsto_prod_nhds_of_tendstoLocallyUniformly h.tendstoLocallyUniformly hc.continuousAt

omit [T2Space M] in
/-- **Levels at heights of full cylinders, with the masses of their bubbles.** This is
`IsNondegenerate.exists_pos_forall_exists_strictMono_forall_isBubbleTree_comp_add_cylindrical` for
Floer cylinders on all of `ℝ × ℝ`, read at arbitrary heights `σ i n`: a translation along `s` moves
the heights to the positive end. -/
private theorem exists_pos_forall_exists_strictMono_forall_masses (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ ε > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ A) →
      ∀ ⦃m : ℕ⦄ ⦃σ : Fin m → ℕ → ℝ⦄ ⦃γ : Fin (m + 1) → ℝ → M⦄ ⦃Z : Fin m → Finset (ℝ × ℝ)⦄
        ⦃v : Fin m → ℝ × ℝ → M⦄,
      (∀ i, TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u n (z + (σ i n, 0))) (e ∘ v i)
        atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i}) →
      (∀ i, TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
        (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
        TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
        ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i, ∃ (Z' : Finset (ℝ × ℝ)) (w : ℝ × ℝ → M) (μ : ℝ × ℝ → ℝ),
        (Z' : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 w ∧
        (∀ s t, w (s, t + 1) = w (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (ψ n) (z + (σ i (ψ n), 0))) (e ∘ w)
          atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z'} ∧
        (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (w y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) w y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) w) (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z', ε ≤ μ z) ∧
        (∀ z ∈ Z', ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2)
              (fun w ↦ u (ψ n) (w + (σ i (ψ n), 0))) y) atTop
          (𝓝 (μ z + ∫ y in ball z r,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) w y))) ∧
        TendstoUniformly (fun s t ↦ e (w (s, t))) (e ∘ γ i.castSucc) atBot ∧
        TendstoUniformly (fun s t ↦ e (w (s, t))) (e ∘ γ i.succ) atTop := by
  obtain ⟨ε, hε, htree⟩ :=
    hω.exists_pos_forall_exists_strictMono_forall_isBubbleTree_comp_add_cylindrical hH hHper hJ
      hJper hJt hJ₀ he he_inj
  refine ⟨ε, hε, fun u A hu hper hfl hint hE m σ γ Z v hconv hends ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_forall_tendsto_sub_atTop σ
  -- The translates by `c n`, read at the heights `σ i n - c n`, are those of `u n` by `σ i n`.
  have htr (k : ℕ) := ω.isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_add_right
    (U := univ) (c := c k) (fun z _ ↦ hfl k z) (hint k) (hE k)
  have hpre (k : ℕ) : Ici (0 : ℝ) ×ˢ Ico (0 : ℝ) 1 ⊆
      (· + ((c k, 0) : ℝ × ℝ)) ⁻¹' (univ ×ˢ Ico 0 1) := fun z hz ↦ ⟨mem_univ _, by simpa using hz.2⟩
  have hadd (k : ℕ) (i : Fin m) (z : ℝ × ℝ) :
      z + (σ i k - c k, 0) + (c k, 0) = z + (σ i k, 0) :=
    Prod.ext (by simp only [Prod.fst_add]; ring) (by simp)
  obtain ⟨ψ, hψ, h⟩ := htree (a := 0) (u := fun k w ↦ u k (w + (c k, 0)))
    (σ := fun i k ↦ σ i k - c k) (fun k ↦ (hu k).comp (contDiff_id.add contDiff_const).contMDiff)
    (fun k s t ↦ by simpa only [Prod.mk_add_mk, add_zero] using hper k (s + c k) t)
    (fun k z _ ↦ (htr k).1 z (mem_univ _)) (fun k ↦ (htr k).2.1.mono_set (hpre k))
    (fun k ↦ (setIntegral_mono_set (htr k).2.1 (.of_forall fun z ↦
      floerEnergyDensity_nonneg hω (hJt _ _) ((htr k).1 z (mem_univ _)))
        (hpre k).eventuallySubset).trans (htr k).2.2) hc
    (by simpa only [hadd] using hconv) hends
  simp only [hadd] at h
  refine ⟨ψ, hψ, fun i ↦ ?_⟩
  obtain ⟨Z', w, μ, h₁, -, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -, -, h₉, -, h₁₀, -⟩ := h i
  exact ⟨Z', w, μ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩

/-- **Floer trajectories converge to a broken trajectory, without bubbles if no energy is lost.**
Let `ω` be a nondegenerate two-form on a closed manifold `M`, let all one-periodic orbits of `H` be
nondegenerate, and let each `J_t` be a smooth almost complex structure tamed by `ω`. There is
`ε > 0`, depending only on these data, with the following property. Let `u_k` be Floer trajectories
between two contractible orbits `x₀` and `x₁`, of energy at most `A`. Then there are a subsequence
`φ`, heights `σ i n` which drift apart, and Floer trajectories `w i` forming a chain from `x₀` to
`x₁` through contractible orbits, whose energies add up to at most `A`, such that if they add up to
more than `A - ε`, then the translates of `u_(φ n)` by `σ i n` converge to `w i` locally uniformly
on the whole plane, for every `i`.

If the energies add up to at most `A - ε`, the convergence only holds off the points at which
spheres bubble off; see
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_levels_of_floer`. -/
theorem exists_pos_forall_exists_brokenLimit_isFloerTrajectory (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0)) :
    ∃ ε > 0, ∀ ⦃x₀ x₁ : contractiblePeriodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (H t)) 1⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, IsFloerTrajectory ω H J x₀.val x₁.val (u k)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (m : ℕ) (σ : Fin m → ℕ → ℝ) (γ : Fin (m + 1) → contractiblePeriodicSolutions
          (fun t ↦ ω.hamiltonianVectorField (H t)) 1) (w : Fin m → ℝ × ℝ → M),
          γ 0 = x₀ ∧ γ (Fin.last m) = x₁ ∧
          (∀ i, IsFloerTrajectory ω H J (γ i.castSucc).val (γ i.succ).val (w i)) ∧
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          ∑ i, ∫ z in univ ×ˢ Ico 0 1,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (w i) z ≤ A ∧
          (A - ε < ∑ i, ∫ z in univ ×ˢ Ico 0 1,
              ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (w i) z →
            ∀ i z, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u (φ p.1) (p.2 + (σ i p.1, 0)))
              (atTop ×ˢ 𝓝 z) (𝓝 (w i z))) := by
  obtain ⟨N, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e := he.of_le (by simp)
  have hH₄ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H) := hH.of_le (by norm_num)
  have hJ₃ (α : M) := (hJ α).of_le (m := 3) (by norm_num)
  obtain ⟨-, -, ⟨c, hc, hJc⟩, -⟩ :=
    hω.contDiffOn_and_exists_pos_and_eventually_eq_of_isNondegenerateFixedPt
      (hH.of_le (by norm_num)) (fun α ↦ (hJ α).of_le (by norm_num)) hJt hJper he₁ hemb.injective hnd
  obtain ⟨_, _, _, _, _, _, hlevels⟩ := hω.exists_pos_forall_exists_strictMono_levels_of_floer hH₄
    hHper hJ₃ hJper he₁ hemb.injective (fun p ↦ injective_mvfderiv_iff.2 (hde p)) hc hJc hnd
  obtain ⟨ε, hε, hmasses⟩ := exists_pos_forall_exists_strictMono_forall_masses hω hH₄ hHper hJ₃
    hJper hJt hJ₀ he₁ hemb.injective
  refine ⟨ε, hε, fun x₀ x₁ u A hu hA ↦ ?_⟩
  have hsm (k : ℕ) := (hu k).contMDiff hω hH hJ
  obtain ⟨φ, hφ, m, σ, hσ, -, -, γ, Z, v, hγ₀, hγ₁, hγ, hv⟩ := hlevels hsm
    (fun k ↦ (hu k).apply_add_one) (fun k ↦ (hu k).isComplexLinearMap)
    (fun k ↦ (hu k).integrableOn) hA (contractiblePeriodicSolutions_subset x₀.property)
    (contractiblePeriodicSolutions_subset x₁.property)
    (fun k ↦ (hemb.continuous.tendsto _).comp ((hu k).tendsto_apply_atBot 0))
    (fun k ↦ (hemb.continuous.tendsto _).comp ((hu k).tendsto_apply_atTop 0))
  obtain ⟨ψ, hψ, hw⟩ := hmasses (fun n ↦ hsm (φ n)) (fun n ↦ (hu (φ n)).apply_add_one)
    (fun n ↦ (hu (φ n)).isComplexLinearMap) (fun n ↦ (hu (φ n)).integrableOn) (fun n ↦ hA (φ n))
    (fun i ↦ (hv i).2.2.2.2.1) fun i ↦ (hv i).2.2.2.2.2.2.2.2
  choose Z' w μ hZ' hw₃ hwper hconv hwfl hwint hμ hmass hbot htop using hw
  have hend {l i} (j) := tendsto_prod_of_tendstoUniformly_comp hemb.isInducing (l := l) (f := w i)
    (continuous_of_mem_periodicSolutions (hγ j))
  obtain ⟨hγc, hwF⟩ := forall_isFloerTrajectory_of_chain hω hH hHper hJ hJper hJt
    (fun i ↦ (hw₃ i).of_le (by norm_num)) hwper hwfl hwint (fun i ↦ hend _ (hbot i))
    (fun i ↦ hend _ (htop i)) (hγ₁ ▸ x₁.property)
  obtain ⟨hnn, hempty⟩ := sum_masses_nonneg_and_eq_empty hε hμ
  -- The levels and their bubbles together carry at most the energy `A`.
  have htot : ∑ i, ((∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ H w.2) (w i) z) + ∑ z ∈ Z' i, μ i z) ≤ A := by
    refine le_of_forall_lt fun a ha ↦ ?_
    obtain ⟨n, hn⟩ := (hω.eventually_lt_setIntegral_floerEnergyDensity_of_drift
      (hH.of_le (by norm_num)) hHper (fun α ↦ (hJ α).of_le (by norm_num)) hJt he₁ hemb.injective
      (fun n ↦ hsm (φ (ψ n))) (fun n ↦ (hu _).apply_add_one) (fun n ↦ (hu _).isComplexLinearMap)
      (fun n ↦ (hu _).integrableOn) (fun i j hij ↦ (hσ i j hij).comp hψ.tendsto_atTop) hZ' hwper
      (fun i y hy ↦ (hconv i).tendsto_at hy) hwint (fun i z hz ↦ (hmass i z hz).frequently)
      ha).exists
    exact hn.trans_le (hA _)
  rw [Finset.sum_add_distrib] at htot
  refine ⟨φ ∘ ψ, hφ.comp hψ, m, fun i n ↦ σ i (ψ n), fun j ↦ ⟨γ j, hγc j⟩, w, Subtype.ext hγ₀,
    Subtype.ext hγ₁, hwF, fun i j hij ↦ (hσ i j hij).comp hψ.tendsto_atTop, by linarith,
    fun hlt i z ↦ ?_⟩
  -- The bubbles carry energy at least `ε`, which is more than is lost.
  have h := hconv i
  simp only [hempty (by linarith) i, Finset.notMem_empty, not_false_eq_true, ofPred_true,
    tendstoLocallyUniformlyOn_univ] at h
  exact hemb.isInducing.tendsto_prod_nhds_of_tendstoLocallyUniformly h
    (hw₃ i).continuous.continuousAt

end BrokenLimit

end TauCeti.SmoothTwoForm
