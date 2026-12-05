/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Closed
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.MeasureTheory.Measure.BubblingSet

/-!
# The limit of Floer cylinders in a closed manifold converges to an orbit at each end

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, let `H` be a Hamiltonian of period one in time all of whose `1`-periodic
orbits are nondegenerate, and let `J_t` be almost complex structures on the tangent spaces of `M`.
A sequence of Floer cylinders `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` of bounded energy has a
subsequence converging in `C¹` off the translates `Z + (0, n)` of a finite set `Z` of bubbling
points in the strip `ℝ × [0, 1)`, and the limit `v` is a `C¹` Floer cylinder of finite energy off
those translates (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_cylindrical`,
in `TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Regularity`).

This file proves that such a limit converges along each of its two whole ends to a single
`1`-periodic orbit: there are orbits `x₋` and `x₊` of `H` such that the loops `t ↦ v(s, t)`
converge to `x₋` as `s → -∞` and to `x₊` as `s → ∞`, pointwise in `M` and uniformly after an
injective immersion `e : M → F` into a finite-dimensional normed space, such as a Whitney embedding
(`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates` and
`exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates`, in the same
namespace). So the limit is a Floer trajectory from `x₋` to `x₊`, the asymptotic condition
under which Floer cylinders are counted and under which the levels of a broken trajectory are
matched along their common orbits.

The same holds for Floer data `K = K_s ds + K_t dt` and structures `J(z, x)` that depend on `s`, as
long as they equal cylindrical data `H_t dt` and `J_t` for `s ≤ a`, respectively for `s ≥ b`: the
limit then converges at that end to a `1`-periodic orbit of that `H`
(`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates_of_ends` and
`exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates_of_ends`). They apply
to the limit given by the compactness theorem
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends` when its
data near the end are cylindrical (`K_s = 0`, `K_t = H_t` and `J = J_t` there), as for the
continuation cylinders between two Hamiltonians
(`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.LimitOrbit`). No regularity of the data
away from the end is needed, and the theorems for cylindrical data above are their case `a = b = 0`.

* **Regularity.** The bubbling points lie in a bounded part of the strip, so for some `a` both
  half-cylinders `|s| > a` avoid the translates of `Z`
  (`TauCeti.exists_forall_lt_abs_fst_notMem`). Far enough along an end the data are cylindrical,
  and there `v` is a `C¹` solution of the Floer equation for them, hence as regular as the data, by
  elliptic regularity
  (`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`): for a `C⁴`
  Hamiltonian and structures `C³` in the charts of `M`, it is `C³`.
* **Energy.** The energy of `v` over the strip is finite, hence so is its energy over each
  half-cylinder.
* **The ends.** A `C³` finite-energy Floer half-cylinder with cylindrical data in a closed manifold
  converges along its whole end to a nondegenerate orbit, as `s → ∞`
  (`exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_cylindrical`) and as `s → -∞`
  (`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_of_cylindrical`, through the
  reflection `(s, t) ↦ (-s, -t)`), both in
  `TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Closed`.

The Floer cylinders that break off between the solutions and their limit along the two ends, and
the bubbles at the points of `Z`, are not treated here.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on the compactness of spaces of connecting trajectories.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  nondegenerate orbits.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- The Hamiltonian vector fields of a `C⁴` Hamiltonian `H_t dt`, read in the charts of `M`, are
`C³`. -/
private theorem contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiff_four
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 4 (uncurry H)) {n : ℕ∞}
    (hn : ((n + 1 : ℕ∞) : WithTop ℕ∞) ≤ 4) (α : M) :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target) :=
  hω.contDiffOn_hamiltonianVectorFieldInChartAt (fun _ _ _ ↦ ((hH.of_le hn).comp
    ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt) α

omit [CompactSpace M] in
/-- **The Floer equation and its regularity on a half-cylinder where the data are cylindrical.**
Let `v` be `C¹` on an open half-cylinder `W`, solving there the Floer equation for data
`K = K_s ds + K_t dt` and structures `J(z, x)` that equal `H_t dt` and `J_t` on `W`. Then `v` solves
the Floer equation for `H_t dt` and `J_t` on `W`, and for a `C⁴` Hamiltonian and structures `C³` in
the charts of `M` it is `C³` there, by elliptic regularity. -/
private theorem contMDiffOn_three_and_floer_of_eqOn (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 4 (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    {Ks Kt : ℝ × ℝ → M → ℝ} {Jz : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hKs : ∀ z ∈ W, Ks z = 0)
    (hKt : ∀ z ∈ W, Kt z = H z.2) (hJz : ∀ z ∈ W, Jz z = J z.2) {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v W)
    (hvfl : ∀ y ∈ W, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jz y (v y))
      (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v W ∧
      ∀ y ∈ W, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap := by
  have hfl (y : ℝ × ℝ) (hy : y ∈ W) :
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap := by
    rw [← ω.perturbedMFDeriv_congr_perturbation v (hKs y hy) (hKt y hy), ← hJz y hy]
    exact hvfl y hy
  exact ⟨ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv hW
    (fun α ↦ (hJ α).mono (prod_mono (subset_univ _) subset_rfl))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α)
    (fun α ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiff_four hω hH (n := 3)
      (by norm_num) α).mono (prod_mono (subset_univ _) subset_rfl)) hv hfl, hfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- A map of the cylinder with integrable Floer energy density over the strip `ℝ × [0, 1)` has
finite energy over `S × [0, 1]` for every `S`, and so for any data agreeing with its data there. -/
private theorem setLIntegral_floerEnergyDensity_ne_top {Ks Kt Ks' Kt' : ℝ × ℝ → M → ℝ}
    {v : ℝ × ℝ → M} (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1))
    {S : Set ℝ} (hS : MeasurableSet S) (hKs : ∀ z ∈ S ×ˢ Icc (0 : ℝ) 1, Ks' z = Ks z)
    (hKt : ∀ z ∈ S ×ˢ Icc (0 : ℝ) 1, Kt' z = Kt z) :
    ∫⁻ z in S ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity Ks' Kt' v z) ≠ ⊤ := by
  rw [setLIntegral_congr_fun (hS.prod measurableSet_Icc) fun z hz ↦ by
    rw [ω.floerEnergyDensity_congr_perturbation v (hKs z hz) (hKt z hz)]]
  refine ((lintegral_mono_set (prod_mono (subset_univ S) subset_rfl)).trans_lt ?_).ne
  rw [setLIntegral_congr (show (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 =ᵐ[volume] univ ×ˢ Ico 0 1 by
    rw [Measure.volume_eq_prod]; exact Measure.set_prod_ae_eq (by rfl) Ico_ae_eq_Icc.symm)]
  exact hint.lintegral_lt_top

/-- **The limit of Floer cylinders converges to an orbit at its negative end, for data independent
of `s` near that end.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`,
`H` a `C⁴` Hamiltonian, `1`-periodic in time, all of whose `1`-periodic orbits are nondegenerate,
and `J_t` almost complex structures, `C³` in the charts of `M`. Let `e : M → F` be a `C¹` injective
map with injective differential into a finite-dimensional normed space, such as a Whitney
embedding, with the structures `J_t` uniformly tame with respect to `e`,
`c ‖d e v‖² ≤ ω(v, J_t v)` with `c > 0`.

Let `K = K_s ds + K_t dt` and `J(z, x)` be Floer data on the cylinder that equal `H_t dt` and `J_t`
for `s ≤ a`, such as the continuation homotopy from `H` to another Hamiltonian, with `a = 0`. Let
`Z` be a finite set and let `v` be `C¹` off the translates `Z + (0, n)` of `Z`, of period one in
`t`, solving the Floer equation `(dv - X_K)^{0,1} = 0` for `J(z, v)` there, with integrable energy
density over the strip `ℝ × [0, 1)`. This is the form of the limit of a sequence of solutions given
by `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends`, when its
data near the end are `H_t dt` and `J_t`, once its regularity is known. Then there is a
`1`-periodic orbit `x₋` of `H` such that the loops `t ↦ v(s, t)` converge to `x₋` as `s → -∞`,
pointwise in `M` and uniformly after applying `e`. No regularity of `K` and `J(z, x)` away from the
end is assumed. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates_of_ends
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 4 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    {Ks Kt : ℝ × ℝ → M → ℝ} {Jz : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {a : ℝ} (hKs : ∀ z : ℝ × ℝ, z.1 ≤ a → Ks z = 0) (hKt : ∀ z : ℝ × ℝ, z.1 ≤ a → Kt z = H z.2)
    (hJz : ∀ z : ℝ × ℝ, z.1 ≤ a → Jz z = J z.2)
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvfl : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jz y (v y))
        (ω.perturbedMFDeriv Ks Kt v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1)) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
        ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t)) := by
  -- The half-cylinder `s < min (-a₀) a` avoids the translates of `Z`, and there the data are
  -- `H_t dt` and `J_t`, so `v` is a `C³` Floer half-cylinder for them.
  obtain ⟨a₀, ha₀⟩ := exists_forall_lt_abs_fst_notMem Z
  have hneg : Iio (min (-a₀) a) ×ˢ (univ : Set ℝ) ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} :=
    fun y hy ↦ ha₀ y (lt_abs.2 (Or.inr (lt_neg_of_lt_neg (hy.1.trans_le (min_le_left _ _)))))
  have ha (z : ℝ × ℝ) (hz : z ∈ Iio (min (-a₀) a) ×ˢ (univ : Set ℝ)) : z.1 ≤ a :=
    (mem_Iio.1 hz.1).le.trans (min_le_right _ _)
  obtain ⟨hv₃, hfl⟩ := contMDiffOn_three_and_floer_of_eqOn hω hH hJ (isOpen_Iio.prod isOpen_univ)
    (fun z hz ↦ hKs z (ha z hz)) (fun z hz ↦ hKt z (ha z hz)) (fun z hz ↦ hJz z (ha z hz))
    (hv.mono hneg) fun y hy ↦ hvfl y (hneg hy)
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_of_cylindrical
    (hH.of_le (by norm_num)) hHper (fun α ↦ (hJ α).of_le (by norm_num))
    (contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiff_four hω hH (n := 2) (by norm_num))
    he he_inj hde hc hJc hnd hv₃ (fun s _ t ↦ hvper s t) hfl
    (setLIntegral_floerEnergyDensity_ne_top hint measurableSet_Iio
      (fun z hz ↦ (hKs z (ha z ⟨hz.1, mem_univ _⟩)).symm)
      fun z hz ↦ (hKt z (ha z ⟨hz.1, mem_univ _⟩)).symm)

/-- **The limit of Floer cylinders converges to an orbit at its positive end, for data independent
of `s` near that end.** Under the hypotheses of
`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates_of_ends` on `H`,
`J_t` and `e`, let the Floer data `K = K_s ds + K_t dt` and `J(z, x)` equal `H_t dt` and `J_t`
for `s ≥ b`, as for the limit given by
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_translates_of_ends` when its
data near this end are cylindrical, and let `v` be a `C¹` solution off the translates of a finite
set `Z`, of period one in `t`, with integrable energy density over the strip `ℝ × [0, 1)`. Then
there is a `1`-periodic orbit `x₊` of `H` such that the loops `t ↦ v(s, t)` converge to `x₊` as
`s → ∞`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates_of_ends
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 4 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    {Ks Kt : ℝ × ℝ → M → ℝ} {Jz : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {b : ℝ} (hKs : ∀ z : ℝ × ℝ, b ≤ z.1 → Ks z = 0) (hKt : ∀ z : ℝ × ℝ, b ≤ z.1 → Kt z = H z.2)
    (hJz : ∀ z : ℝ × ℝ, b ≤ z.1 → Jz z = J z.2)
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvfl : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jz y (v y))
        (ω.perturbedMFDeriv Ks Kt v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity Ks Kt v) (univ ×ˢ Ico 0 1)) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
        ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- The half-cylinder `s > max a₀ b` avoids the translates of `Z`, and there the data are
  -- `H_t dt` and `J_t`, so `v` is a `C³` Floer half-cylinder for them.
  obtain ⟨a₀, ha₀⟩ := exists_forall_lt_abs_fst_notMem Z
  have hpos : Ioi (max a₀ b) ×ˢ (univ : Set ℝ) ⊆ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} :=
    fun y hy ↦ ha₀ y (lt_abs.2 (Or.inl ((le_max_left _ _).trans_lt hy.1)))
  have hb (z : ℝ × ℝ) (hz : z ∈ Ioi (max a₀ b) ×ˢ (univ : Set ℝ)) : b ≤ z.1 :=
    (le_max_right _ _).trans (mem_Ioi.1 hz.1).le
  obtain ⟨hv₃, hfl⟩ := contMDiffOn_three_and_floer_of_eqOn hω hH hJ (isOpen_Ioi.prod isOpen_univ)
    (fun z hz ↦ hKs z (hb z hz)) (fun z hz ↦ hKt z (hb z hz)) (fun z hz ↦ hJz z (hb z hz))
    (hv.mono hpos) fun y hy ↦ hvfl y (hpos hy)
  exact hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_cylindrical
    (hH.of_le (by norm_num)) hHper (fun α ↦ (hJ α).of_le (by norm_num))
    (contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiff_four hω hH (n := 2) (by norm_num))
    he he_inj hde hc hJc hnd hv₃ (fun s _ t ↦ hvper s t) hfl
    (setLIntegral_floerEnergyDensity_ne_top hint measurableSet_Ioi
      (fun z hz ↦ (hKs z (hb z ⟨hz.1, mem_univ _⟩)).symm)
      fun z hz ↦ (hKt z (hb z ⟨hz.1, mem_univ _⟩)).symm)

/-- **The limit of Floer cylinders in a closed manifold converges to an orbit at its negative end.**
Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, `H` a `C⁴` Hamiltonian,
`1`-periodic in time, all of whose `1`-periodic orbits are nondegenerate, and `J_t` almost complex
structures, `C³` in the charts of `M`. Let `e : M → F` be a `C¹` injective map with injective
differential into a finite-dimensional normed space, such as a Whitney embedding, with the
structures uniformly tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J_t v)` with `c > 0`.

Let `Z` be a finite set and let `v` be `C¹` off the translates `Z + (0, n)` of `Z`, of period one
in `t`, solving the Floer equation `∂ₛv + J_t(v) (∂ₜv - X_{H_t}(v)) = 0` there, with integrable
energy density over the strip `ℝ × [0, 1)`. This is the limit of a sequence of Floer cylinders of
bounded energy given by
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_cylindrical`.
Then there is a `1`-periodic orbit `x₋` of `H` such that the loops `t ↦ v(s, t)` converge to `x₋`
as `s → -∞`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 4 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvfl : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v)
      (univ ×ˢ Ico 0 1)) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
        ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t)) :=
  hω.exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates_of_ends hH hHper
    hJ he he_inj hde hc hJc hnd (a := 0) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hv hvper
    hvfl hint

/-- **The limit of Floer cylinders in a closed manifold converges to an orbit at its positive end.**
Under the hypotheses of
`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates` there is a
`1`-periodic orbit `x₊` of `H` such that the loops `t ↦ v(s, t)` converge to `x₊` as `s → ∞`,
pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 4 (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvfl : ∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y.2 (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) v y).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) v)
      (univ ×ˢ Ico 0 1)) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
        ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) :=
  hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates_of_ends hH hHper
    hJ he he_inj hde hc hJc hnd (b := 0) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hv hvper
    hvfl hint

end TauCeti.SmoothTwoForm.IsNondegenerate
