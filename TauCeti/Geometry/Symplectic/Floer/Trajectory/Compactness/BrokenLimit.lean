/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Heights
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Neck
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Breaking Floer cylinders in a closed manifold converge to a chain of levels

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, let `H` be a Hamiltonian of period one in time all of whose `1`-periodic
orbits are nondegenerate, and let `J_t` be almost complex structures of period one, uniformly tame
with respect to an injective immersion `e : M → F` into a finite-dimensional normed space, such as
a Whitney embedding. Let `u_k` be Floer cylinders `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` of energy
at most `E₀`, running from an orbit `x₀` at `s → -∞` to an orbit `x₁` at `s → ∞`.

This file proves that along a subsequence the cylinders converge to a chain of levels joined at
orbits, the multi-level breaking limit up to the sphere bubbles
(`exists_pos_forall_exists_strictMono_levels_of_floer`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`). There are finitely many heights `σ_i(n)`, `i < m`,
drifting apart, such that:

* each window `(σ_i(n), σ_i(n) + ℓ) × [0, 1]` carries energy at least `δ`, and every window of
  length `ℓ` far from all heights carries energy less than `δ`;
* the translates `(s, t) ↦ u_n(s + σ_i(n), t)` converge, locally uniformly after `e`, off the
  translates `Z_i + (0, ℤ)` of a finite set `Z_i` of bubbling points of the strip, with
  `#Z_i * κ ≤ E₀` for a quantum `κ > 0` fixed before the sequence, to a level `v_i`: a `C¹` Floer
  cylinder off these points, of energy at most `E₀`;
* there are orbits `x₀ = γ_0, γ_1, …, γ_m = x₁` such that each level `v_i` runs from `γ_i` at
  `s → -∞` to `γ_(i+1)` at `s → ∞`, its loops converging pointwise in `M` and uniformly in time
  after `e`. Without heights, `x₀ = x₁`.

No hypothesis on the topology of `M` is needed: sphere bubbles are allowed, at the points of the
sets `Z_i`. Compare `TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Convergence`, which
in a weakly exact manifold, where no sphere bubbles off, chooses the heights at regular action
values.

**Proof.** The heights are those of
`exists_pos_forall_exists_strictMono_heights_of_floer`, where the energy concentrates. For any
finitely many heights, the translates at each height are Floer cylinders of energy at most `E₀`
(`TauCeti.SmoothTwoForm.isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_add_right`),
so along a further subsequence they converge off finitely many bubbling points to a level which
runs between two orbits
(`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_cylindrical`), and one
subsequence serves for all the heights (`TauCeti.extraction_forall_mem_finset`); this is
`exists_pos_forall_exists_mem_periodicSolutions_subseq_comp_add_off_translates`. The levels
converge at `t = 0` far out along their ends, where there are no bubbling points, so the matching
of the heights theorem applies: the end orbit of each level is the start orbit of the next, the
first level starts at `x₀` and the last one ends at `x₁`.

A level may be stationary, when the energy concentrating at its height goes into bubbles at the
points of `Z_i`; the bubbles are constructed in
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Bubble`. The accounting of the energy of
the necks between the levels is not treated here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking and bubbling.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [TopologicalSpace M] [CompactSpace M]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- If maps converge locally uniformly after `e` to `e ∘ v` off the translates `Z + (0, ℤ)` of a
finite set `Z`, then eventually along any filter `l` on `ℝ` that eventually avoids each point, the
maps converge to `v` at `(s, 0)`. -/
private theorem eventually_tendsto_of_tendstoLocallyUniformlyOn {w : ℕ → ℝ × ℝ → M}
    {σ : ℕ → ℝ} {v : ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)}
    (h : TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ w n (z + (σ n, 0))) (e ∘ v) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    {l : Filter ℝ} (hl : ∀ a, ∀ᶠ s in l, s ≠ a) :
    ∀ᶠ s in l, Tendsto (fun n ↦ e (w n (s + σ n, 0))) atTop (𝓝 (e (v (s, 0)))) := by
  filter_upwards [(Finset.eventually_all Z).2 fun z _ ↦ hl z.1] with s hs
  have hmem : (s, (0 : ℝ)) ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} := fun hz ↦
    hs _ (by simpa using hz) rfl
  simpa [Prod.mk_add_mk] using h.tendsto_at hmem

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ F] in
/-- The translate `w ↦ u(w + (c, 0))` of a smooth Floer cylinder `u` of period one in `t`, with
energy at most `E₀` over the strip, is a smooth Floer cylinder of period one in `t` with energy at
most `E₀` over every band `[-r, r] × [0, 1)`. -/
private theorem translate_of_floer (hω : ω.IsNondegenerate) {c : ℝ} (hc : 0 < c)
    (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u)
    (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) (univ ×ˢ Ico 0 1))
    {E₀ : ℝ} (hE : ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤
      E₀) (a r : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (fun w ↦ u (w + (a, 0))) ∧
      (∀ s t, u ((s, t + 1) + (a, 0)) = u ((s, t) + (a, 0))) ∧
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u (z + (a, 0))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (w + (a, 0))) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) fun w ↦ u (w + (a, 0)))
        (Icc (-r) r ×ˢ Ico 0 1) ∧
      ∫ z in Icc (-r) r ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (w + (a, 0))) z ≤ E₀ := by
  -- The translation by `(a, 0)` preserves the strip, the data and Lebesgue measure.
  have hpre : (· + ((a, 0) : ℝ × ℝ)) ⁻¹' (univ ×ˢ Ico (0 : ℝ) 1) = univ ×ˢ Ico 0 1 := by
    ext ⟨s, t⟩
    simp
  obtain ⟨hw, hwint, hwE⟩ :=
    ω.isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_add_right (c := a)
      (U := univ) (fun z _ ↦ hfl z) hint hE
  rw [hpre] at hwint hwE
  have hfl' (z : ℝ × ℝ) := hw z (mem_univ _)
  obtain ⟨hint', hE'⟩ := integrableOn_and_setIntegral_prod_le_of_subset hω
    (J := fun z ↦ J z.2) (fun z x ↦ hω.tames_of_mul_norm_sq_le (hde x) hc (hJc z.2 x))
    (S := Icc (-r) r) MeasurableSet.univ (subset_univ _) (fun z _ ↦ hfl' z) hwint hwE
  refine ⟨hu.comp (contMDiff_id.add contMDiff_const), fun s t ↦ ?_, hfl', hint', hE'⟩
  simpa only [Prod.mk_add_mk, add_zero] using hper (s + a) t

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ F] in
/-- The energy of a Floer cylinder `u` of period one in `t` over the closed strip `ℝ × [0, 1]`, as a
lower integral, is at most its energy `E₀` over the strip `ℝ × [0, 1)`: the two strips differ by a
null set, and the energy density is nonnegative. -/
private theorem lintegral_floerEnergyDensity_le_ofReal (hω : ω.IsNondegenerate) {c : ℝ}
    (hc : 0 < c) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    {u : ℝ × ℝ → M}
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) (univ ×ˢ Ico 0 1))
    {E₀ : ℝ} (hE : ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤
      E₀) :
    ∫⁻ z in univ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
        ENNReal.ofReal E₀ := by
  have hae : (univ ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] univ ×ˢ Ico 0 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl Ico_ae_eq_Icc.symm
  rw [setLIntegral_congr hae, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z ↦ floerEnergyDensity_nonneg hω
      (hω.tames_of_mul_norm_sq_le (hde _) hc (hJc z.2 _)) (hfl z))]
  exact ENNReal.ofReal_le_ofReal hE

/-- Levels `i < m`, each running from `γs i` to `γe i`, such that each level ends where the next one
starts, the first one starts at `x₀` and the last one ends at `x₁`, and `x₀ = x₁` if there are no
levels, form a chain `x₀ = γ 0, γ 1, …, γ m = x₁` in which the level `i` runs from `γ i` to
`γ (i + 1)`. -/
private theorem exists_chain {α : Type*} {m : ℕ} {x₀ x₁ : α} {γs γe : Fin m → α}
    (h0 : m = 0 → x₀ = x₁) (hfirst : ∀ h : 0 < m, γs ⟨0, h⟩ = x₀)
    (hlast : ∀ i : Fin m, (i : ℕ) + 1 = m → γe i = x₁)
    (hjoin : ∀ (i : Fin m) (h : (i : ℕ) + 1 < m), γe i = γs ⟨i + 1, h⟩) :
    ∃ γ : Fin (m + 1) → α, γ 0 = x₀ ∧ γ (Fin.last m) = x₁ ∧
      ∀ i, γ i.castSucc = γs i ∧ γ i.succ = γe i := by
  refine ⟨Fin.lastCases (motive := fun _ ↦ α) x₁ γs, ?_, Fin.lastCases_last,
    fun i ↦ ⟨Fin.lastCases_castSucc _, ?_⟩⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Fin.lastCases_last.trans (h0 rfl).symm
    · rw [show (0 : Fin (m + 1)) = (⟨0, hm⟩ : Fin m).castSucc from rfl, Fin.lastCases_castSucc,
        hfirst hm]
  · rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with h | h
    · rw [show i.succ = (⟨i + 1, h⟩ : Fin m).castSucc from rfl, Fin.lastCases_castSucc, hjoin i h]
    · rw [show i.succ = Fin.last m from Fin.ext h, Fin.lastCases_last, hlast i h]

/-- **Floer cylinders read at finitely many heights converge to levels between orbits.** Let `ω` be
a nondegenerate two-form on a compact boundaryless manifold `M`, let `H` be a `C⁴` Hamiltonian of
period one in time all of whose `1`-periodic orbits are nondegenerate, and let `J_t(x)` be almost
complex structures of period one in `t`, `C³` in the charts of `M`. Let `e : M → F` be a `C¹`
injective map with injective differential into a finite-dimensional normed space, such as a
Whitney embedding, with the structures `J_t` uniformly tame with respect to `e`,
`c ‖d e v‖² ≤ ω(v, J_t v)` with `c > 0`. There is a threshold `κ > 0` with the following property.
Let `u_k` be smooth Floer cylinders of period one in `t`, with energy density integrable over the
strip `ℝ × [0, 1)` and energy at most `E₀` there, and let `σ i k` be heights, for `i` in a finite
type. Then along one subsequence `ψ` there are, for every `i`, a finite set `Z i` of the strip with
`#(Z i) * κ ≤ E₀`, a level `v i` of period one in `t` and `1`-periodic orbits `γs i` and `γe i`
such that, writing `G i` for the complement of the translates `Z i + (0, n)`:

* `v i` is `C¹` on `G i` and solves the Floer equation there;
* the translates `z ↦ u_(ψ n)(z + (σ i (ψ n), 0))` converge to `v i` on `G i`, locally uniformly
  after applying `e`;
* the energy density of `v i` is integrable over the strip, with energy at most `E₀`;
* the loops `t ↦ v i (s, t)` converge to `γs i` as `s → -∞` and to `γe i` as `s → ∞`, pointwise
  in `M` and uniformly after applying `e`.

The translates are Floer cylinders with the same energy, to which
`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_cylindrical` applies,
and one subsequence serves for the finitely many heights. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_subseq_comp_add_off_translates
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
    ∃ κ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) → (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀) →
      ∀ {ι : Type*} [Fintype ι] (σ : ι → ℕ → ℝ), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ (Z : ι → Finset (ℝ × ℝ)) (v : ι → ℝ × ℝ → M) (γs γe : ι → ℝ → M), ∀ i,
          (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
          (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (ψ n) (z + (σ i (ψ n), 0))) (e ∘ v i)
            atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
          (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
            IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v i y))
              (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i) y).toLinearMap) ∧
          IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i))
            (univ ×ˢ Ico 0 1) ∧
          ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i) y ≤
            E₀ ∧
          γs i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧
          TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γs i) atBot ∧
          (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γs i t))) ∧
          γe i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧
          TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γe i) atTop ∧
          ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γe i t)) := by
  obtain ⟨κ, hκ, hcomp⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_cylindrical hω hH
      hHper hJ hJper he he_inj hde hc hJc hnd
  refine ⟨κ, hκ, fun u E₀ hu hper hfl hint hE ι _ σ ↦ ?_⟩
  obtain ⟨ψ, hψ, hlev⟩ := extraction_forall_mem_finset (s := (Finset.univ : Finset ι))
    (P := fun i ψ ↦ ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (γs γe : ℝ → M),
      (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * κ ≤ E₀ ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
      (∀ s t, v (s, t + 1) = v (s, t)) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (ψ n) (z + (σ i (ψ n), 0))) (e ∘ v)
        atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
      (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v) (univ ×ˢ Ico 0 1)
        volume ∧
      ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v y ≤ E₀ ∧
      γs ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧
      TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ γs) atBot ∧
      (∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (γs t))) ∧
      γe ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧
      TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ γe) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (γe t)))
    (fun i _ ψ _ ↦ by
      -- The translates at the heights `σ i` are Floer cylinders on the bands `[-n, n] × ℝ`.
      have htr (n : ℕ) := translate_of_floer hω hc hde hJc (hu (ψ n)) (hper _) (hfl _) (hint _)
        (hE _) (σ i (ψ n)) n
      obtain ⟨ψ', Z, v, hψ', hZ, hcard, hvC1, hvper, hconv, hvfl, hvint, hvE,
          ⟨γs, hγs, hUs, hps⟩, γe, hγe, hUe, hpe⟩ :=
        hcomp (σ := fun n ↦ -(n : ℝ)) (τ := fun n ↦ (n : ℝ))
          (u := fun n w ↦ u (ψ n) (w + (σ i (ψ n), 0)))
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
          (fun n ↦ (htr n).1) (fun n ↦ (htr n).2.1) (fun n z _ ↦ (htr n).2.2.1 z)
          (fun n ↦ (htr n).2.2.2.1) (fun n ↦ (htr n).2.2.2.2)
      exact ⟨ψ', hψ', Z, v, γs, γe, hZ, hcard, hvC1, hvper, hconv, hvfl, hvint, hvE, hγs, hUs, hps,
        hγe, hUe, hpe⟩)
    fun i _ ψ ψ' hψ' ⟨Z, v, γs, γe, hZ, hcard, hvC1, hvper, hconv, hrest⟩ ↦
      ⟨Z, v, γs, γe, hZ, hcard, hvC1, hvper, hconv.comp_tendsto hψ'.tendsto_atTop, hrest⟩
  choose Z v γs γe hv using fun i ↦ hlev i (Finset.mem_univ i)
  exact ⟨ψ, hψ, Z, v, γs, γe, hv⟩

/-- **Breaking Floer cylinders in a closed manifold converge to a chain of levels.** Let `ω` be a
nondegenerate two-form on a compact boundaryless manifold `M`, let `H` be a `C⁴` Hamiltonian of
period one in time all of whose `1`-periodic orbits are nondegenerate, and let `J_t(x)` be almost
complex structures of period one in `t`, `C³` in the charts of `M`. Let `e : M → F` be a `C¹`
injective map with injective differential into a finite-dimensional normed space, such as a
Whitney embedding, with the structures `J_t` uniformly tame with respect to `e`,
`c ‖d e v‖² ≤ ω(v, J_t v)` with `c > 0`. There are `δ > 0`, `ℓ > 0` and `κ > 0` with the following
property. Let `u_k` be smooth Floer cylinders of period one in `t`, with energy density integrable
over the strip `ℝ × [0, 1)` and energy at most `E₀` there, running at `t = 0` from `x₀` at
`s → -∞` to `x₁` at `s → ∞`, measured through `e`, for `1`-periodic orbits `x₀` and `x₁`. Then
along a subsequence `φ` there are heights `σ i n`, `i < m`, such that:

* the heights drift apart: `σ j n - σ i n → ∞` for `i < j`;
* at every height the energy concentrates: the window `(σ i n, σ i n + ℓ)` of `u_(φ n)` carries
  energy at least `δ`;
* away from the heights no energy concentrates: for some `D`, every window `(s, s + ℓ)` of
  `u_(φ n)` with `s` more than `D` from every height carries energy less than `δ`;

and there are `1`-periodic orbits `x₀ = γ 0, γ 1, …, γ m = x₁`, finite sets `Z i` of the strip
`ℝ × [0, 1)` with `#(Z i) * κ ≤ E₀`, and levels `v i` of period one in `t` such that, writing `G i`
for the complement of the translates `Z i + (0, n)`:

* `v i` is `C¹` on `G i` and solves the Floer equation there;
* the translates `z ↦ u_(φ n)(z + (σ i n, 0))` converge to `v i` on `G i`, locally uniformly after
  applying `e`;
* the energy density of `v i` is integrable over the strip, with energy at most `E₀`;
* the loops `t ↦ v i (s, t)` converge to `γ i` as `s → -∞` and to `γ (i + 1)` as `s → ∞`,
  pointwise in `M` and uniformly after applying `e`.

With no heights, `x₀ = γ 0 = γ m = x₁`. A level may be stationary, the energy concentrating at its
height having gone into bubbles at the points of `Z i`. -/
theorem exists_pos_forall_exists_strictMono_levels_of_floer (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) → (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀) →
      ∀ ⦃x₀ x₁ : ℝ → M⦄, x₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (s, 0))) atBot (𝓝 (e (x₀ 0)))) →
      (∀ k, Tendsto (fun s ↦ e (u k (s, 0))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z)) ∧
        (∃ D : ℝ, ∀ n s, (∀ i, D < |s - σ i n|) → ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ n)) z) <
            ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ 0 = x₀ ∧ γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) ∧
          ∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (σ i n, 0))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i))
              (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i) y ≤
              E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t)) := by
  -- The heights: nondegenerate orbits are finite in number and isolated.
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  have hH2 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry H) := hH.of_le (by norm_num)
  have hdata (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 3)
      hH hJ α
  obtain ⟨δ, hδ, ℓ, hℓ, hheights⟩ := exists_pos_forall_exists_strictMono_heights_of_floer hω hH2
    hHper (fun α ↦ (hdata α).1.of_le (by norm_num)) (fun α ↦ (hdata α).2.of_le (by norm_num)) he
    he_inj hde hc hJc
    (fun x hx ↦ hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq hH2 hx
      (hnd x hx))
    (hω.finite_periodicSolutions_hamiltonianVectorField hH2 hnd)
  obtain ⟨κ, hκ, hlevels⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_subseq_comp_add_off_translates hω hH hHper hJ
      hJper he he_inj hde hc hJc hnd
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun u E₀ hu hper hfl hint hE x₀ x₁ hx₀ hx₁ hux₀ hux₁ ↦ ?_⟩
  obtain ⟨φ, hφ, m, σ, hσ, hheavy, ⟨D, hlight⟩, hm0, hmatch⟩ :=
    hheights ENNReal.ofReal_ne_top (fun k ↦ (hu k).of_le (by simp)) (fun k s t ↦ hper k s t) hfl
      (fun k ↦ lintegral_floerEnergyDensity_le_ofReal hω hc hde hJc (hfl k) (hint k) (hE k)) hx₀
      hx₁ hux₀ hux₁
  -- The levels at the heights, along a further subsequence `ψ`.
  obtain ⟨ψ, hψ, Z, v, γs, γe, hv⟩ := hlevels (u := fun n ↦ u (φ n)) (fun _ ↦ hu _)
    (fun _ ↦ hper _) (fun _ ↦ hfl _) (fun _ ↦ hint _) (fun _ ↦ hE _) fun (i : Fin m) n ↦ σ i n
  simp only [forall_and] at hv
  obtain ⟨hZ, hcard, hvC1, hvper, hconv, hvfl, hvint, hvE, hγs, hUs, hps, hγe, hUe, hpe⟩ := hv
  -- The levels converge at `t = 0` far out along both ends, away from the bubbling points, so the
  -- matching of the heights joins them into a chain from `x₀` to `x₁`.
  have hatTop (i : Fin m) := eventually_tendsto_of_tendstoLocallyUniformlyOn (hconv i)
    (l := atTop) fun a ↦ eventually_ne_atTop a
  have hatBot (i : Fin m) := eventually_tendsto_of_tendstoLocallyUniformlyOn (hconv i)
    (l := atBot) fun a ↦ eventually_ne_atBot a
  obtain ⟨hnext, hfirst, hlast⟩ := hmatch hψ
  obtain ⟨γ, hγ0, hγm, hγ⟩ := exists_chain hm0
    (fun hm ↦ hfirst hm (hatBot _) (hγs _) ((hUs _).tendsto_at 0))
    (fun ⟨i, hi⟩ h ↦ by
      obtain rfl : i = m - 1 := by simp only at h; omega
      exact hlast (by omega) (hatTop _) (hγe _) ((hUe _).tendsto_at 0))
    fun i h ↦ hnext i h (hatTop i) (hatBot _) (hγe i) (hγs _) ((hUe i).tendsto_at 0)
      ((hUs _).tendsto_at 0)
  refine ⟨φ ∘ ψ, hφ.comp hψ, m, fun i n ↦ σ i (ψ n),
    fun i j hij ↦ (hσ i j hij j.isLt).comp hψ.tendsto_atTop, fun i n ↦ hheavy i i.isLt (ψ n),
    ⟨D, fun n s hs ↦ hlight (ψ n) s fun i hi ↦ hs ⟨i, hi⟩⟩, γ, Z, v, hγ0, hγm, fun j ↦ ?_,
    fun i ↦ ?_⟩
  · induction j using Fin.lastCases with
    | last => exact hγm ▸ hx₁
    | cast i => exact (hγ i).1 ▸ hγs i
  · rw [(hγ i).1, (hγ i).2]
    exact ⟨hZ i, hcard i, hvC1 i, hvper i, hconv i, hvfl i, hvint i, hvE i, hUs i, hps i, hUe i,
      hpe i⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
