/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Heights
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Neck
import TauCeti.Data.Fin.Chain
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Breaking Floer cylinders and half-cylinders in a closed manifold converge to chains of levels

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

**Along an end.** The same holds along the end of Floer half-cylinders, as on the ends of
continuation cylinders, pairs of pants and PSS planes read in end coordinates: maps `u_k`, smooth
on a half-cylinder `s > a`, solving the Floer equation for `s ≥ b > a` with energy at most `E₀`
there and converging at `t = 0` to an orbit `x₁` as `s → ∞`
(`exists_pos_forall_exists_strictMono_forall_levels_of_floer_Ioi`). The heights are now those of
`exists_pos_forall_exists_strictMono_heights_of_floer_Ioi`, all above `b` and escaping along the
end, and the translates at each height converge to a level by the breaking of Floer half-cylinders
(`exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici`); this is
`exists_pos_forall_exists_mem_periodicSolutions_subseq_comp_add_off_translates_Ici`. The chain of
orbits `γ_0, …, γ_m = x₁` ends at `x₁`, and starts at the end orbit of the limit on the
half-cylinder: whenever the `u_k` converge at `t = 0` far out along the end, along a further
subsequence, to a map `g` whose loops at `t = 0` converge to an orbit `x`, then `γ_0 = x`. The
chain is found along a subsequence `φ` and persists along `φ ∘ ψ` for every further subsequence
`ψ`, at the heights `σ_i(ψ(n))`, so that chains along several ends can be extracted one after the
other.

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
/-- The energy of a Floer solution `u` on `S × ℝ`, for a measurable `S ⊆ ℝ`, over the closed band
`S × [0, 1]`, as a lower integral, is at most its energy `E₀` over the band `S × [0, 1)`: the two
bands differ by a null set, and the energy density of a solution is nonnegative. -/
private theorem lintegral_floerEnergyDensity_le_ofReal (hω : ω.IsNondegenerate) {c : ℝ}
    (hc : 0 < c) (hde : ∀ x, Injective (mvfderiv I e x))
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    {S : Set ℝ} (hS : MeasurableSet S) {u : ℝ × ℝ → M}
    (hfl : ∀ z : ℝ × ℝ, z.1 ∈ S → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) (S ×ˢ Ico 0 1))
    {E₀ : ℝ} (hE : ∫ z in S ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤
      E₀) :
    ∫⁻ z in S ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
        ENNReal.ofReal E₀ := by
  have hae : (S ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] S ×ˢ Ico 0 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl Ico_ae_eq_Icc.symm
  rw [setLIntegral_congr hae, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem (hS.prod measurableSet_Ico) fun z hz ↦ floerEnergyDensity_nonneg hω
      (hω.tames_of_mul_norm_sq_le (hde _) hc (hJc z.2 _)) (hfl z hz.1))]
  exact ENNReal.ofReal_le_ofReal hE

variable (ω H J e) in
/-- The maps `w n` converge to a level `v` of period one in `t` between the `1`-periodic orbits
`γs` and `γe`, off the translates `Z + (0, ℤ)` of a finite set `Z` of the strip with
`#Z * κ ≤ E₀`: `v` is a `C¹` Floer cylinder there with energy at most `E₀`, the limit of the
`w n` locally uniformly after `e`, and runs from `γs` to `γe`, pointwise in `M` and uniformly
after `e`. -/
private def IsLevelLimit (κ E₀ : ℝ) (w : ℕ → ℝ × ℝ → M) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M)
    (γs γe : ℝ → M) : Prop :=
  (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * κ ≤ E₀ ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
    (∀ s t, v (s, t + 1) = v (s, t)) ∧
    TendstoLocallyUniformlyOn (fun n ↦ e ∘ w n) (e ∘ v) atTop
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
    (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v y).toLinearMap) ∧
    IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v) (univ ×ˢ Ico 0 1) ∧
    ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v y ≤ E₀ ∧
    γs ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧
    TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ γs) atBot ∧
    (∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (γs t))) ∧
    γe ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧
    TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ γe) atTop ∧
    ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (γe t))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- If a chain of orbits `γ` ending at a `1`-periodic orbit `x₁` runs through the end orbits of
levels `v i`, `γ i.castSucc = γs i` and `γ i.succ = γe i`, then all its orbits are `1`-periodic and
each `v i` is a level between `γ i.castSucc` and `γ i.succ`, as in `IsLevelLimit` but without
repeating that its end orbits are `1`-periodic. -/
private theorem forall_mem_periodicSolutions_and_levels_of_isLevelLimit {κ E₀ : ℝ} {m : ℕ}
    {w : Fin m → ℕ → ℝ × ℝ → M} {Z : Fin m → Finset (ℝ × ℝ)} {v : Fin m → ℝ × ℝ → M}
    {γs γe : Fin m → ℝ → M} (hv : ∀ i, IsLevelLimit ω H J e κ E₀ (w i) (Z i) (v i) (γs i) (γe i))
    {x₁ : ℝ → M} (hx₁ : x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    {γ : Fin (m + 1) → ℝ → M} (hγm : γ (Fin.last m) = x₁)
    (hγ : ∀ i, γ i.castSucc = γs i ∧ γ i.succ = γe i) :
    (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) ∧
      ∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
        (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ w i n) (e ∘ v i) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v i y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i) y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (v i) y ≤ E₀ ∧
        TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
        (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
        TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
        ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t)) := by
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · induction j using Fin.lastCases with
    | last => exact hγm ▸ hx₁
    | cast i =>
      obtain ⟨-, -, -, -, -, -, -, -, hγs, -⟩ := hv i
      exact (hγ i).1 ▸ hγs
  · obtain ⟨hZ, hcard, hvC1, hvper, hconv, hvfl, hvint, hvE, -, hUs, hps, -, hUe, hpe⟩ := hv i
    rw [(hγ i).1, (hγ i).2]
    exact ⟨hZ, hcard, hvC1, hvper, hconv, hvfl, hvint, hvE, hUs, hps, hUe, hpe⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- Levels `v i`, the limits of the translates of maps `u n` at heights `σ i n`, are joined into a
chain of orbits `γ 0, …, γ m = x₁` through their end orbits by the matching clauses of the heights
theorems: the end orbit of each level is the start orbit of the next, and the last level ends at
`x₁`. The chain starts at every orbit `y` that the matching clauses identify as the start of the
chain along a subsequence `χ`: `y = x₁` without levels, and otherwise every limit at `t = 0` far
out along the start of the translates of the lowest level ends at `y`. The levels converge at
`t = 0` far out along both ends, away from the bubbling points, which is what the matching clauses
ask for. -/
private theorem exists_chain_of_isLevelLimit {κ E₀ : ℝ} {m : ℕ} {u : ℕ → ℝ × ℝ → M}
    {σ : ℕ → ℕ → ℝ} {Z : Fin m → Finset (ℝ × ℝ)} {v : Fin m → ℝ × ℝ → M} {γs γe : Fin m → ℝ → M}
    (hv : ∀ i : Fin m,
      IsLevelLimit ω H J e κ E₀ (fun n z ↦ u n (z + (σ i n, 0))) (Z i) (v i) (γs i) (γe i))
    {x₁ : ℝ → M} (hnext : ∀ i, i + 1 < m → ∀ ⦃g g' : ℝ × ℝ → M⦄,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (s + σ i n, 0))) atTop (𝓝 (e (g (s, 0))))) →
      (∀ᶠ s in atBot, Tendsto (fun n ↦ e (u n (s + σ (i + 1) n, 0))) atTop
        (𝓝 (e (g' (s, 0))))) →
      ∀ ⦃x x' : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
      x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
      Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) →
      Tendsto (fun s ↦ e (g' (s, 0))) atBot (𝓝 (e (x' 0))) → x = x')
    (hlast : 0 < m → ∀ ⦃g' : ℝ × ℝ → M⦄,
      (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u n (s + σ (m - 1) n, 0))) atTop
        (𝓝 (e (g' (s, 0))))) →
      ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
      Tendsto (fun s ↦ e (g' (s, 0))) atTop (𝓝 (e (x 0))) → x = x₁) :
    ∃ γ : Fin (m + 1) → ℝ → M, γ (Fin.last m) = x₁ ∧
      (∀ i, γ i.castSucc = γs i ∧ γ i.succ = γe i) ∧
      ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃y : ℝ → M⦄, (m = 0 → y = x₁) →
        (0 < m → ∀ ⦃g : ℝ × ℝ → M⦄,
          (∀ᶠ s in atBot, Tendsto (fun n ↦ e (u (χ n) (s + σ 0 (χ n), 0))) atTop
            (𝓝 (e (g (s, 0))))) →
          ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
          Tendsto (fun s ↦ e (g (s, 0))) atBot (𝓝 (e (x 0))) → x = y) → γ 0 = y := by
  choose _ _ _ _ hconv _ _ _ hγs hUs _ hγe hUe _ using fun i ↦ hv i
  have hatTop (i : Fin m) := eventually_tendsto_of_tendstoLocallyUniformlyOn (hconv i)
    (l := atTop) fun a ↦ eventually_ne_atTop a
  have hatBot (i : Fin m) := eventually_tendsto_of_tendstoLocallyUniformlyOn (hconv i)
    (l := atBot) fun a ↦ eventually_ne_atBot a
  -- The chain starts at the start orbit of the lowest level, or at `x₁` without levels.
  obtain ⟨γ, hγ0, hγm, hγ⟩ := Fin.exists_chain_of_endpoints
    (x₀ := if h : 0 < m then γs ⟨0, h⟩ else x₁) (fun hm ↦ dite_eq_right (by omega))
    (fun h ↦ by rw [dite_eq_left h])
    (fun ⟨i, hi⟩ h ↦ by
      obtain rfl : i = m - 1 := by simp only at h; omega
      exact hlast (by omega) (hatTop ⟨m - 1, hi⟩) (hγe _) ((hUe _).tendsto_at 0))
    fun i h ↦ hnext i h (hatTop i) (hatBot ⟨i + 1, h⟩) (hγe i) (hγs _) ((hUe i).tendsto_at 0)
      ((hUs _).tendsto_at 0)
  refine ⟨γ, hγm, hγ, fun χ hχ y h0 hpos ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with hm | hm
  · exact hγ0.trans ((dite_eq_right (by omega)).trans (h0 hm).symm)
  · exact hγ0.trans ((dite_eq_left hm).trans (hpos hm ((hatBot ⟨0, hm⟩).mono fun s hs ↦
      hs.comp hχ.tendsto_atTop) (hγs _) ((hUs _).tendsto_at 0)))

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
    (P := fun i ψ ↦ ∃ Z v γs γe,
      IsLevelLimit ω H J e κ E₀ (fun n z ↦ u (ψ n) (z + (σ i (ψ n), 0))) Z v γs γe)
    (fun i _ ψ _ ↦ by
      -- The translates at the heights `σ i` are Floer cylinders on the bands `[-n, n] × ℝ`.
      choose hwC hwper hwfl hwint hwE using fun n : ℕ ↦ translate_of_floer hω hc hde hJc
        (hu (ψ n)) (hper _) (hfl _) (hint _) (hE _) (σ i (ψ n)) n
      obtain ⟨ψ', Z, v, hψ', hZ, hcard, hvC1, hvper, hconv, hvfl, hvint, hvE,
          ⟨γs, hγs, hUs, hps⟩, γe, hγe, hUe, hpe⟩ :=
        hcomp (σ := fun n ↦ -(n : ℝ)) (τ := fun n ↦ (n : ℝ))
          (u := fun n w ↦ u (ψ n) (w + (σ i (ψ n), 0)))
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
          hwC hwper (fun n z _ ↦ hwfl n z) hwint hwE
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
      (fun k ↦ lintegral_floerEnergyDensity_le_ofReal hω hc hde hJc MeasurableSet.univ
        (fun z _ ↦ hfl k z) (hint k) (hE k)) hx₀
      hx₁ hux₀ hux₁
  -- The levels at the heights, along a further subsequence `ψ`.
  obtain ⟨ψ, hψ, Z, v, γs, γe, hv⟩ := hlevels (u := fun n ↦ u (φ n)) (fun _ ↦ hu _)
    (fun _ ↦ hper _) (fun _ ↦ hfl _) (fun _ ↦ hint _) (fun _ ↦ hE _) fun (i : Fin m) n ↦ σ i n
  -- The matching of the heights joins the levels into a chain from `x₀` to `x₁`.
  obtain ⟨hnext, hfirst, hlast⟩ := hmatch hψ
  obtain ⟨γ, hγm, hγ, hγ0⟩ := exists_chain_of_isLevelLimit (u := fun n ↦ u (φ (ψ n)))
    (σ := fun i n ↦ σ i (ψ n)) hv hnext hlast
  refine ⟨φ ∘ ψ, hφ.comp hψ, m, fun i n ↦ σ i (ψ n),
    fun i j hij ↦ (hσ i j hij j.isLt).comp hψ.tendsto_atTop, fun i n ↦ hheavy i i.isLt (ψ n),
    ⟨D, fun n s hs ↦ hlight (ψ n) s fun i hi ↦ hs ⟨i, hi⟩⟩, γ, Z, v,
    hγ0 strictMono_id hm0 hfirst, hγm,
    forall_mem_periodicSolutions_and_levels_of_isLevelLimit hv hx₁ hγm hγ⟩

/-! ### Along the end of Floer half-cylinders -/

/-- **Floer half-cylinders read at finitely many heights escaping along the end converge to levels
between orbits.** Under the hypotheses of
`exists_pos_forall_exists_mem_periodicSolutions_subseq_comp_add_off_translates`, with the structures
`J_t` only assumed tamed by `ω` (uniform tameness with respect to `e` then follows from their
periodicity in `t`), there is a threshold `κ > 0` with the following property. Let `u_k` be maps of
period one in `t`, smooth on an open half-cylinder `s > a`, which solve the Floer equation on the
half-cylinder `s ≥ b`, `b > a`, with energy density integrable over the half-strip `[b, ∞) × [0, 1)`
and energy at most `E₀` there, as the ends of punctured Floer domains read in end coordinates. Let
`σ i k → ∞` be heights, for `i` in a finite type. Then along one subsequence `ψ` there are, for
every `i`, a finite set `Z i` of the strip with `#(Z i) * κ ≤ E₀`, a level `v i` of period one in
`t` and `1`-periodic orbits `γs i` and `γe i` such that, writing `G i` for the complement of the
translates `Z i + (0, n)`:

* `v i` is `C¹` on `G i` and solves the Floer equation there;
* the translates `z ↦ u_(ψ n)(z + (σ i (ψ n), 0))` converge to `v i` on `G i`, locally uniformly
  after applying `e`;
* the energy density of `v i` is integrable over the strip, with energy at most `E₀`;
* the loops `t ↦ v i (s, t)` converge to `γs i` as `s → -∞` and to `γe i` as `s → ∞`, pointwise
  in `M` and uniformly after applying `e`.

Since the heights escape along the end, the translates at each height solve the Floer equation on
half-cylinders exhausting the cylinder, so
`exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici` applies to them, and one
subsequence serves for the finitely many heights. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_subseq_comp_add_off_translates_Ici
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0)) :
    ∃ κ > 0, ∀ ⦃a b : ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, a < b →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) (Ioi a ×ˢ univ)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
        (Ici b ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in Ici b ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀) →
      ∀ {ι : Type*} [Fintype ι] (σ : ι → ℕ → ℝ), (∀ i, Tendsto (σ i) atTop atTop) →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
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
  obtain ⟨κ, hκ, hcomp⟩ := exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici
    hω hH hHper hJ hJt hJper he he_inj hde hnd
  refine ⟨κ, hκ, fun a b u E₀ hab hu hper hfl hint hE ι _ σ hσ ↦ ?_⟩
  obtain ⟨ψ, hψ, hlev⟩ := extraction_forall_mem_finset (s := (Finset.univ : Finset ι))
    (P := fun i ψ ↦ ∃ Z v γs γe,
      IsLevelLimit ω H J e κ E₀ (fun n z ↦ u (ψ n) (z + (σ i (ψ n), 0))) Z v γs γe)
    (fun i _ ψ hψ ↦ by
      -- The heights along `ψ` still escape along the end.
      obtain ⟨ψ', Z, v, hψ', hZ, hcard, hvC1, hvper, hconv, hvfl, hvint, hvE,
          ⟨γs, hγs, hUs, hps⟩, γe, hγe, hUe, hpe⟩ :=
        hcomp (u := fun n ↦ u (ψ n)) (R := fun n ↦ σ i (ψ n))
          ((hσ i).comp hψ.tendsto_atTop) hab (fun _ ↦ hu _) (fun _ ↦ hper _) (fun _ ↦ hfl _)
          (fun _ ↦ hint _) fun _ ↦ hE _
      exact ⟨ψ', hψ', Z, v, γs, γe, hZ, hcard, hvC1, hvper, hconv, hvfl, hvint, hvE, hγs, hUs, hps,
        hγe, hUe, hpe⟩)
    fun i _ ψ ψ' hψ' ⟨Z, v, γs, γe, hZ, hcard, hvC1, hvper, hconv, hrest⟩ ↦
      ⟨Z, v, γs, γe, hZ, hcard, hvC1, hvper, hconv.comp_tendsto hψ'.tendsto_atTop, hrest⟩
  choose Z v γs γe hv using fun i ↦ hlev i (Finset.mem_univ i)
  exact ⟨ψ, hψ, Z, v, γs, γe, hv⟩

/-- **Breaking Floer half-cylinders in a closed manifold converge to a chain of levels along their
end.** Under the hypotheses of `exists_pos_forall_exists_strictMono_levels_of_floer`, with the
structures `J_t` only assumed tamed by `ω`, there are `δ > 0`, `ℓ > 0` and `κ > 0` with the
following property. Let `u_k` be maps of period one in `t`, smooth on an open half-cylinder `s > a`,
which solve the Floer equation on the half-cylinder `s ≥ b`, `b > a`, with energy density integrable
over the half-strip `[b, ∞) × [0, 1)` and energy at most `E₀` there, and which converge at `t = 0`
to a `1`-periodic orbit `x₁` as `s → ∞`, measured through `e`; these are the ends of punctured Floer
domains read in end coordinates. Then there is a subsequence `φ` such that along `φ ∘ ψ`, for every
further subsequence `ψ` (written `φ` below), there are heights `σ i n`, `i < m`, such that:

* the heights drift apart, `σ j n - σ i n → ∞` for `i < j`, and escape along the end, `σ i n → ∞`,
  all of them above `b`;
* at every height the energy concentrates: the window `(σ i n, σ i n + ℓ)` of `u_(φ n)` carries
  energy at least `δ`;
* away from the heights and from the base no energy concentrates: for some `D`, every window
  `(s, s + ℓ)` of `u_(φ n)` with `s ≥ b + D` and `s` more than `D` from every height carries energy
  less than `δ`;

and there are `1`-periodic orbits `γ 0, γ 1, …, γ m = x₁`, finite sets `Z i` of the strip
`ℝ × [0, 1)` with `#(Z i) * κ ≤ E₀`, and levels `v i` of period one in `t` such that, writing `G i`
for the complement of the translates `Z i + (0, n)`:

* `v i` is `C¹` on `G i` and solves the Floer equation there;
* the translates `z ↦ u_(φ n)(z + (σ i n, 0))` converge to `v i` on `G i`, locally uniformly after
  applying `e`;
* the energy density of `v i` is integrable over the strip, with energy at most `E₀`;
* the loops `t ↦ v i (s, t)` converge to `γ i` as `s → -∞` and to `γ (i + 1)` as `s → ∞`,
  pointwise in `M` and uniformly after applying `e`;
* the chain starts at the end orbit of the limit on the half-cylinder: along every further
  subsequence `χ`, if the maps `u_(φ (χ n))` converge at `t = 0`, far out along the end, to a map
  `g` whose loops at `t = 0` converge to a `1`-periodic orbit `x` as `s → ∞`, measured through
  `e`, then `γ 0 = x`.

With no heights, `γ 0 = x₁`. A level may be stationary, the energy concentrating at its height
having gone into bubbles at the points of `Z i`. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_of_floer_Ioi (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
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
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, b < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ (ψ n))) z)) ∧
        (∃ D : ℝ, ∀ n s, b + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u (φ (ψ n))) z) <
              ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (z + (σ i n, 0)))
              (e ∘ v i) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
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
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (s, 0))) atTop
              (𝓝 (e (g (s, 0))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 →
            Tendsto (fun s ↦ e (g (s, 0))) atTop (𝓝 (e (x 0))) → γ 0 = x := by
  -- The heights: nondegenerate orbits are finite in number and isolated, and the structures `J_t`
  -- are uniformly tame, by periodicity in `t`.
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic one_pos hJper
    isCompact_univ (fun α _ ↦ (hJ α).continuousOn.mono fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t _ x _ ↦ hJt t x) he
  replace hJc (t : ℝ) (x : M) := hJc t x (mem_univ x)
  have hH2 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry H) := hH.of_le (by norm_num)
  have hdata (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 3)
      hH hJ α
  obtain ⟨δ, hδ, ℓ, hℓ, hheights⟩ := exists_pos_forall_exists_strictMono_heights_of_floer_Ioi hω
    hH2 hHper (fun α ↦ (hdata α).1.of_le (by norm_num)) (fun α ↦ (hdata α).2.of_le (by norm_num))
    he he_inj hde hc hJc
    (fun x hx ↦ hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq hH2 hx
      (hnd x hx))
    (hω.finite_periodicSolutions_hamiltonianVectorField hH2 hnd)
  obtain ⟨κ, hκ, hlevels⟩ :=
    exists_pos_forall_exists_mem_periodicSolutions_subseq_comp_add_off_translates_Ici hω hH hHper
      hJ hJper he he_inj hde hJt hnd
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun a b u E₀ hab hu hper hfl hint hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- The heights are chosen on the half-cylinder `s > b`, where the `u_k` solve the equation.
  obtain ⟨φ, hφ, m, σ, hσ, htop, hb, hheavy, ⟨D, hlight⟩, hmatch⟩ :=
    hheights (a := b) ENNReal.ofReal_ne_top
      (fun k ↦ ((hu k).of_le (by simp)).mono (prod_mono (Ioi_subset_Ioi hab.le) subset_rfl))
      (fun k s _ t ↦ hper k s t) (fun k z hz ↦ hfl k z (le_of_lt hz.1))
      (fun k ↦ (lintegral_mono_set (prod_mono Ioi_subset_Ici_self subset_rfl)).trans
        (lintegral_floerEnergyDensity_le_ofReal hω hc hde hJc measurableSet_Ici (hfl k) (hint k)
          (hE k))) hx₁ hux₁
  -- The levels at the heights, along a further subsequence `ψ`.
  obtain ⟨ψ, hψ, Z, v, γs, γe, hv⟩ := hlevels (u := fun n ↦ u (φ n)) hab (fun _ ↦ hu _)
    (fun _ ↦ hper _) (fun _ ↦ hfl _) (fun _ ↦ hint _) (fun _ ↦ hE _)
    (fun (i : Fin m) n ↦ σ i n) fun i ↦ htop i i.isLt
  -- The matching of the heights joins the levels into a chain ending at `x₁`.
  obtain ⟨hnext, -, hlast⟩ := hmatch hψ
  obtain ⟨γ, hγm, hγ, hγ0⟩ := exists_chain_of_isLevelLimit (u := fun n ↦ u (φ (ψ n)))
    (σ := fun i n ↦ σ i (ψ n)) hv hnext hlast
  obtain ⟨hγper, hlev⟩ := forall_mem_periodicSolutions_and_levels_of_isLevelLimit hv hx₁ hγm hγ
  -- The chain persists along every further subsequence `ψ'`, at the heights `σ i (ψ (ψ' n))`.
  refine ⟨φ ∘ ψ, hφ.comp hψ, fun ψ' hψ' ↦ ⟨m, fun i n ↦ σ i (ψ (ψ' n)),
    fun i j hij ↦ (hσ i j hij j.isLt).comp (hψ.comp hψ').tendsto_atTop,
    fun i ↦ (htop i i.isLt).comp (hψ.comp hψ').tendsto_atTop, fun i n ↦ hb i i.isLt (ψ (ψ' n)),
    fun i n ↦ hheavy i i.isLt (ψ (ψ' n)),
    ⟨D, fun n s hs hs' ↦ hlight (ψ (ψ' n)) s hs fun i hi ↦ hs' ⟨i, hi⟩⟩,
    γ, Z, v, hγm, hγper, fun i ↦ ?_, fun χ hχ g hg x hx hgx ↦ ?_⟩⟩
  · obtain ⟨hZ, hcard, hv, hper, hconv, hrest⟩ := hlev i
    exact ⟨hZ, hcard, hv, hper, hconv.comp_tendsto hψ'.tendsto_atTop, hrest⟩
  -- The base limit `g` along `ψ' ∘ χ` ends where the lowest level starts.
  obtain ⟨h0, hpos⟩ := (hmatch (hψ.comp (hψ'.comp hχ))).2.1 hg hx hgx
  exact hγ0 (hψ'.comp hχ) h0 hpos

end TauCeti.SmoothTwoForm.IsNondegenerate
