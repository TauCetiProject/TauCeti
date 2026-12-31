/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.LowEnergyNeck.Manifold
import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import TauCeti.MeasureTheory.Measure.Prod.Translation

/-!
# No bubbling along a finite-energy cylindrical end in a closed manifold

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, `H : ℝ → M → ℝ` a Hamiltonian, `1`-periodic in time, and `J_t` almost complex
structures on the tangent spaces of `M`, `1`-periodic in `t`, with `J_t` and the Hamiltonian
vector fields `X_{H_t}` `C²` in the charts of `M`. Let `u` be a finite-energy solution of the Floer
equation

`∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0`

on a half-cylinder `(a, ∞) × ℝ / ℤ`. This is a cylindrical end of a punctured Floer domain, such as
an end of a pair of pants or of a PSS plane, on which the Floer data are cylindrical. Sizes in `M`
are measured through a `C¹` map `e : M → F` into a normed space, injective and with injective
differential, such as a Whitney embedding of `M`
(`TauCeti.SmoothEmbedding.exists_nonempty_euclidean_of_compact`), with respect to which the
structures are uniformly tame: `c ‖d e v‖² ≤ ω(v, J_t v)` with `c > 0`.

The results are in the namespace `TauCeti.SmoothTwoForm`.

* **No bubbling along the end.** The Floer energy density of `u` is bounded on every half-cylinder
  `[b, ∞) × ℝ` with `b > a` (`IsNondegenerate.exists_forall_floerEnergyDensity_le_of_floer`), and
  hence so is the derivative of `e ∘ u`
  (`IsNondegenerate.exists_forall_norm_fderiv_comp_le_of_floer`). Far out along the end, every
  window `(s - 1, s + 1) × [0, 1]` has small energy, because the energy over `(a, ∞) × [0, 1]` is
  finite (`TauCeti.tendsto_setLIntegral_of_eventually_subset`), and small energy over a window
  bounds the energy density at its centre
  (`IsNondegenerate.exists_pos_forall_floerEnergyDensity_le_of_setLIntegral_le`). On the remaining
  compact part of the end the density is continuous, and by periodicity in `t`
  (`floerEnergyDensity_add_one_of_isOpen`) the strip `[b, ∞) × [0, 1]` controls the whole
  half-cylinder.
* **Convergence along the whole end.** If every `1`-periodic orbit of `X_{H_t}` is nondegenerate,
  the loops `t ↦ u(s, t)` converge as `s → ∞` to a single `1`-periodic orbit, uniformly after
  applying `e` and pointwise in `M`
  (`IsNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_cylindrical`).
  For a `C¹` Hamiltonian it suffices that every `1`-periodic orbit is isolated
  (`exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_cylindrical_of_isolated`, in
  the same namespace). The convergence theorem for finite-energy half-cylinders in a manifold
  (`IsNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer`) assumes a bound
  on the derivative of `e ∘ u`; for cylindrical data on a closed manifold the bound above supplies
  it. This is the asymptotic condition under which Floer cylinders and pairs of pants
  are counted, with no assumption on the derivative of the solution.
* **The negative end.** The same holds as `s → -∞` for a finite-energy Floer half-cylinder
  `(-∞, a) × ℝ / ℤ`
  (`IsNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_of_cylindrical`).
  The reflection `v(s, t) = u(-s, -t)` is a finite-energy Floer half-cylinder `(-a, ∞) × ℝ / ℤ` for
  the reflected data `H∨_t = -H_{-t}` and `J∨_t = J_{-t}`
  (`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`,
  `TauCeti.SmoothTwoForm.lintegral_floerEnergyDensity_comp_neg`), whose `1`-periodic orbits are
  the reversed orbits of `H`
  (`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`). The
  reversed orbits are isolated because the orbits of `H` are nondegenerate
  (`TauCeti.SmoothTwoForm.forall_mem_periodicSolutions_hamiltonianVectorField_neg_eventually_eq`),
  which is what the convergence theorem for `v` needs.

In a symplectic vector space the corresponding bound is
`TauCeti.SymplecticForm.exists_forall_norm_fderiv_le_of_floer`, where bubbling cannot occur at
all. In a closed manifold bubbles can form, but each carries a fixed quantum of energy, which the
end of a finite-energy solution does not have.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  nondegenerate orbits.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6,
  on bubbling off finitely many points.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E HM M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {e : M → F}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M} {a : ℝ}

/-- **Finite-energy Floer half-cylinders in a closed manifold have bounded energy density.** Let
`ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, `H` a `C¹` Hamiltonian,
`1`-periodic in time, and `J_t` almost complex structures, with `J_t` and the Hamiltonian vector
fields `X_{H_t}` `C²` in the charts of `M`. Let `e : M → F` be a `C¹` injective map with injective
differential, with the structures uniformly tame with respect to `e`,
`c ‖d e v‖² ≤ ω(v, J_t v)` with `c > 0`.

Let `u` be `C³` on the half-cylinder `(a, ∞) × ℝ`, of period one in `t`, solving the Floer equation
`∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` there, with finite energy over `(a, ∞) × [0, 1]`. Then
for every `b > a` the Floer energy density of `u` is bounded on `[b, ∞) × ℝ`. -/
theorem exists_forall_floerEnergyDensity_le_of_floer (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioi a ×ˢ univ))
    (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1)
    (hfl : ∀ z ∈ Ioi a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    {b : ℝ} (hab : a < b) :
    ∃ A, ∀ z : ℝ × ℝ, b ≤ z.1 → ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ A := by
  set ρ := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u
  obtain ⟨B, hB⟩ := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le hH hHper he
  obtain ⟨δ, hδ, A, hA⟩ := hω.exists_pos_forall_floerEnergyDensity_le_of_setLIntegral_le hHper
    hJ hX (fun _ ↦ he.mdifferentiableAt one_ne_zero) he_inj hde hc hJc hB
  -- Far out along the end the half-strips `(R, ∞) × [0, 1]` have energy at most `δ`.
  have htail : Tendsto (fun R ↦ ∫⁻ z in Ioi R ×ˢ Icc 0 1, ENNReal.ofReal (ρ z)) atTop (𝓝 0) :=
    tendsto_setLIntegral_of_eventually_subset hE fun R ↦ by
      filter_upwards [eventually_ge_atTop (max a R)] with R' hR' z hz
      have hz₁ : max a R < z.1 := hR'.trans_lt hz.1
      exact ⟨⟨(le_max_left _ _).trans_lt hz₁, hz.2⟩,
        ((le_max_right _ _).trans hz₁.le).trans (le_abs_self _)⟩
  obtain ⟨S, hS⟩ := eventually_atTop.1 (htail.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hδ)))
  -- So the density is at most `A` at the centre of every window `(s - 1, s + 1) × ℝ` beyond `S`.
  have hfar (z : ℝ × ℝ) (hz : max S a + 1 ≤ z.1) : ρ z ≤ A := by
    have hsub : Ioo (z.1 - 1) (z.1 + 1) ⊆ Ioi a := fun s hs ↦
      (le_max_right S a).trans_lt (by linarith [hs.1])
    refine hA (hu.mono (prod_mono hsub subset_rfl)) (fun s hs ↦ hper s (hsub hs))
      (fun w hw ↦ hfl w ⟨hsub hw.1, mem_univ _⟩) ?_ z ⟨by linarith, by linarith⟩
    exact (lintegral_mono_set (prod_mono Ioo_subset_Ioi_self subset_rfl)).trans
      (hS _ (by linarith [le_max_left S a]))
  -- On the compact part `[b, max S a + 1] × [0, 1]` of the end the density is continuous.
  have hρc : ContinuousOn ρ (Ioi a ×ˢ univ) :=
    ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt (isOpen_Ioi.prod isOpen_univ)
      (hu.of_le (by norm_num))
      (fun α ↦ (contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α (n := 0)).continuousOn)
      (fun α ↦ (hX α).continuousOn.mono (prod_mono (subset_univ _) le_rfl))
  obtain ⟨A', hA'⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).bddAbove_image
    (hρc.mono (prod_mono (fun s hs ↦ hab.trans_le hs.1) (subset_univ _)) :
      ContinuousOn ρ (Icc b (max S a + 1) ×ˢ Icc 0 1))
  -- By periodicity in `t` the strip `[b, ∞) × [0, 1]` controls the whole half-cylinder.
  refine ⟨max A A', fun z hz ↦ ?_⟩
  obtain ⟨t, ht, hzt⟩ := Periodic.exists_mem_Ico₀ (f := fun t ↦ ρ (z.1, t))
    (fun t ↦ ω.floerEnergyDensity_add_one_of_isOpen hHper isOpen_Ioi hper (hab.trans_le hz) t)
    one_pos z.2
  have hzt' : ρ z = ρ (z.1, t) := by simpa using hzt
  rw [hzt']
  rcases le_or_gt (max S a + 1) z.1 with h | h
  · exact (hfar (z.1, t) h).trans (le_max_left _ _)
  · exact (hA' (mem_image_of_mem ρ (show (z.1, t) ∈ Icc b (max S a + 1) ×ˢ Icc 0 1 from
      ⟨⟨hz, h.le⟩, Ico_subset_Icc_self ht⟩))).trans (le_max_right _ _)

/-- **Finite-energy Floer half-cylinders in a closed manifold have bounded derivative.** Under the
hypotheses of `exists_forall_floerEnergyDensity_le_of_floer`, for every `b > a` the derivative of
`e ∘ u` is bounded on `[b, ∞) × ℝ`. -/
theorem exists_forall_norm_fderiv_comp_le_of_floer (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioi a ×ˢ univ))
    (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1)
    (hfl : ∀ z ∈ Ioi a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    {b : ℝ} (hab : a < b) :
    ∃ C, ∀ z : ℝ × ℝ, b ≤ z.1 → ‖fderiv ℝ (e ∘ u) z‖ ≤ C := by
  obtain ⟨B, hB⟩ := hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le hH hHper he
  obtain ⟨A, hA⟩ := hω.exists_forall_floerEnergyDensity_le_of_floer hH hHper hJ hX he he_inj hde
    hc hJc hu hper hfl hE hab
  refine ⟨2 * (√(A / c) + max B 0), fun z hz ↦ ?_⟩
  have hzU : z ∈ Ioi a ×ˢ (univ : Set ℝ) := ⟨hab.trans_le hz, mem_univ _⟩
  exact hω.norm_fderiv_comp_le_of_floerEnergyDensity_le hc (he.mdifferentiableAt one_ne_zero)
    ((hu.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hzU)).mdifferentiableAt
      (by norm_num)) (hJc z.2 (u z))
    ((norm_mvfderiv_hamiltonianVectorField_zero_le_zero ω e (u z)).trans (le_max_right B 0))
    ((hB z.2 (u z)).trans (le_max_left _ _)) (hfl z hzU) (hA z hz)

/-- **Convergence of a finite-energy Floer half-cylinder in a closed manifold to an isolated orbit,
for cylindrical data.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`,
`H` a `C¹` Hamiltonian, `1`-periodic in time, all of whose `1`-periodic orbits `x` are isolated at
`t = 0`: no other `1`-periodic orbit starts close to `x 0`. Let `J_t` be almost complex structures,
with `J_t` and the Hamiltonian vector fields `X_{H_t}` `C²` in the charts of `M`. Let `e : M → F`
be a `C¹` injective map with injective differential into a finite-dimensional normed space, such as
a Whitney embedding, with the structures uniformly tame with respect to `e`,
`c ‖d e v‖² ≤ ω(v, J_t v)` with `c > 0`.

Let `u` be `C³` on the half-cylinder `(a, ∞) × ℝ`, of period one in `t`, solving the Floer equation
`∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` there, with finite energy over `(a, ∞) × [0, 1]`. Then
the loops `t ↦ u(s, t)` converge, as `s → ∞`, to a single `1`-periodic orbit `x`, pointwise in `M`
and uniformly after applying `e`. No bound on the derivative of `u` is assumed. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_cylindrical_of_isolated
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioi a ×ˢ univ))
    (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1)
    (hfl : ∀ z ∈ Ioi a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      TendstoUniformly (fun s t ↦ e (u (s, t))) (e ∘ x) atTop ∧
      ∀ t, Tendsto (fun s ↦ u (s, t)) atTop (𝓝 (x t)) := by
  -- The derivative of `e ∘ u` is bounded on `[a + 1, ∞) × ℝ`, which is the missing hypothesis of
  -- the convergence theorem for finite-energy half-cylinders.
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_fderiv_comp_le_of_floer hH hHper hJ hX he he_inj hde hc
    hJc hu hper hfl hE (lt_add_one a)
  have hsub : Ioi (a + 1) ⊆ Ioi a := Ioi_subset_Ioi (lt_add_one a).le
  have hfloer (z : ℝ × ℝ) (hz : z ∈ Ioi (a + 1) ×ˢ Icc 0 1) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal + J z.2 (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag - ω.hamiltonianVectorField (H z.2) (u z)) =
        0 := by
    have h := (ω.isComplexLinearMap_perturbedMFDeriv_iff (fun _ _ ↦ 0) (fun w ↦ H w.2) u z
      (J z.2 (u z))).1 (hfl z ⟨hsub hz.1, mem_univ _⟩)
    simpa only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero] using h
  obtain ⟨x, hx, -, h⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_isolated hH hHper he
      isCompact_univ he_inj.injOn (fun p _ ↦ hde p)
      ((hu.of_le (by norm_num)).mono (prod_mono hsub subset_rfl)) (fun s hs ↦ hper s (hsub hs))
      (fun _ _ _ ↦ mem_univ _) (fun z ↦ J z.2 (u z)) hc (fun z _ v ↦ hJc z.2 (u z) v) hfloer
      ((lintegral_mono_set (prod_mono hsub subset_rfl)).trans_lt hE.lt_top).ne
      (fun z hz ↦ hC z (mem_Ioi.1 hz.1).le)
      fun x hx _ ↦ (hiso x hx).mono fun _ hy x' hx' _ ↦ hy x' hx'
  exact ⟨x, hx, h⟩

/-- **Convergence of a finite-energy Floer half-cylinder in a closed manifold to a nondegenerate
orbit, for cylindrical data.** Let `ω` be a nondegenerate two-form on a compact boundaryless
manifold `M`, `H` a `C²` Hamiltonian, `1`-periodic in time, all of whose `1`-periodic orbits are
nondegenerate, and `J_t` almost complex structures, with `J_t` and the Hamiltonian vector fields
`X_{H_t}` `C²` in the charts of `M`. Let `e : M → F` be a `C¹` injective map with injective
differential into a finite-dimensional normed space, such as a Whitney embedding, with the
structures uniformly tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J_t v)` with `c > 0`.

Let `u` be `C³` on the half-cylinder `(a, ∞) × ℝ`, of period one in `t`, solving the Floer equation
`∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` there, with finite energy over `(a, ∞) × [0, 1]`. Then
the loops `t ↦ u(s, t)` converge, as `s → ∞`, to a single `1`-periodic orbit `x`, pointwise in `M`
and uniformly after applying `e`. No bound on the derivative of `u` is assumed. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_cylindrical
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioi a ×ˢ univ))
    (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1)
    (hfl : ∀ z ∈ Ioi a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      TendstoUniformly (fun s t ↦ e (u (s, t))) (e ∘ x) atTop ∧
      ∀ t, Tendsto (fun s ↦ u (s, t)) atTop (𝓝 (x t)) :=
  -- Nondegenerate orbits are isolated.
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_cylindrical_of_isolated
    (hH.of_le one_le_two) hHper hJ hX he he_inj hde hc hJc hu hper hfl hE fun x hx ↦
      hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq hH hx (hnd x hx)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The reflection `v(s, t) = u(-s, -t)` of a `C³` finite-energy Floer half-cylinder
`(-∞, a) × ℝ` for `H_t dt` and `J_t`, of period one in `t`, is a `C³` finite-energy Floer
half-cylinder `(-a, ∞) × ℝ` of period one in `t`, for the reflected data `H∨_t = -H_{-t}` and
`J∨_t = J_{-t}`. -/
private theorem halfCylinder_comp_neg (hHper : Periodic H 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Iio a ×ˢ univ))
    (hper : ∀ s, s < a → Periodic (fun t ↦ u (s, t)) 1)
    (hfl : ∀ z ∈ Iio a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hE : ∫⁻ z in Iio a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (fun w ↦ u (-w)) (Ioi (-a) ×ˢ univ) ∧
      (∀ s, -a < s → Periodic (fun t ↦ u (-(s, t))) 1) ∧
      (∀ z ∈ Ioi (-a) ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (-z.2) (u (-z))) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H (-w.2) x)
          (fun w ↦ u (-w)) z).toLinearMap) ∧
      ∫⁻ z in Ioi (-a) ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w x ↦ -H (-w.2) x) (fun w ↦ u (-w)) z) ≠ ⊤ := by
  have hmem {z : ℝ × ℝ} (hz : z ∈ Ioi (-a) ×ˢ (univ : Set ℝ)) : -z ∈ Iio a ×ˢ (univ : Set ℝ) :=
    ⟨neg_lt.1 hz.1, mem_univ _⟩
  refine ⟨hu.comp contDiff_neg.contMDiff.contMDiffOn fun z hz ↦ hmem hz,
    fun s hs t ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · simp only [Prod.neg_mk, neg_add', (hper (-s) (neg_lt.1 hs)).sub_eq]
  · exact (ω.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff u z _ (fun _ _ ↦ neg_zero.symm)
      fun _ _ ↦ rfl).2 (hfl (-z) (hmem hz))
  -- The reflection carries `(-a, ∞) × [0, 1]` to `(-∞, a) × [-1, 0]`, and by periodicity the
  -- energy over `(-∞, a) × [-1, 0]` is the energy over `(-∞, a) × [0, 1]`.
  have hset : Ioi (-a) ×ˢ Icc (0 : ℝ) 1 =
      (fun w ↦ -w) ⁻¹' (Iio a ×ˢ ((· + (1 : ℝ)) ⁻¹' Icc 0 1)) := by
    ext ⟨s, t⟩
    simp only [mem_prod, mem_Ioi, mem_Icc, mem_preimage, Prod.neg_mk, mem_Iio, neg_lt]
    constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨h₁, by linarith, by linarith⟩
  rw [hset, ω.lintegral_floerEnergyDensity_comp_neg (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ H w.2)
      (Ks' := fun _ _ ↦ 0) (Kt' := fun w x ↦ -H (-w.2) x) u _ (fun _ _ ↦ neg_zero.symm)
      fun _ _ ↦ rfl]
  have h := setLIntegral_prod_preimage_add_eq_of_periodic (μ := volume) (ν := volume) (c := 1)
    (T := Icc 0 1)
    (g := fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z))
    ((ae_restrict_mem (measurableSet_Iio.prod (measurable_add_const 1 measurableSet_Icc))).mono
      fun z hz ↦ by rw [ω.floerEnergyDensity_add_one_of_isOpen hHper isOpen_Iio hper hz.1 z.2])
  rw [← Measure.volume_eq_prod] at h
  rwa [h]

/-- **Convergence of the negative end of a finite-energy Floer cylinder in a closed manifold to a
nondegenerate orbit, for cylindrical data.** Let `ω` be a nondegenerate two-form on a compact
boundaryless manifold `M`, `H` a `C²` Hamiltonian, `1`-periodic in time, all of whose `1`-periodic
orbits are nondegenerate, and `J_t` almost complex structures, with `J_t` and the Hamiltonian
vector fields `X_{H_t}` `C²` in the charts of `M`. Let `e : M → F` be a `C¹` injective map with
injective differential into a finite-dimensional normed space, such as a Whitney embedding, with
the structures uniformly tame with respect to `e`, `c ‖d e v‖² ≤ ω(v, J_t v)` with `c > 0`.

Let `u` be `C³` on the negative half-cylinder `(-∞, a) × ℝ`, of period one in `t`, solving the
Floer equation `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` there, with finite energy over
`(-∞, a) × [0, 1]`. Then the loops `t ↦ u(s, t)` converge, as `s → -∞`, to a single `1`-periodic
orbit `x`, pointwise in `M` and uniformly after applying `e`. No bound on the derivative of `u` is
assumed. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_of_cylindrical
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Iio a ×ˢ univ))
    (hper : ∀ s, s < a → Periodic (fun t ↦ u (s, t)) 1)
    (hfl : ∀ z ∈ Iio a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hE : ∫⁻ z in Iio a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤) :
    ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      TendstoUniformly (fun s t ↦ e (u (s, t))) (e ∘ x) atBot ∧
      ∀ t, Tendsto (fun s ↦ u (s, t)) atBot (𝓝 (x t)) := by
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  obtain ⟨hv, hvper, hvfl, hvE⟩ := halfCylinder_comp_neg hHper hu hper hfl hE
  -- The reflected data `H∨_t = -H_{-t}` and `J∨_t = J_{-t}`, read in the charts of `M`.
  have hH' : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry fun t x ↦ -H (-t) x) :=
    ((hH.of_le one_le_two).comp
      ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).neg
  have hrefl : ContDiff ℝ 2 fun p : (ℝ × ℝ) × E ↦ ((p.1.1, -p.1.2), p.2) :=
    ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_fst).neg).prodMk
      contDiff_snd
  have hmaps (α : M) : MapsTo (fun p : (ℝ × ℝ) × E ↦ ((p.1.1, -p.1.2), p.2))
      (univ ×ˢ (extChartAt I α).target) (univ ×ˢ (extChartAt I α).target) :=
    fun p hp ↦ ⟨mem_univ _, hp.2⟩
  have hJ' (α : M) : ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (-z.2))
      (univ ×ˢ (extChartAt I α).target) :=
    ((hJ α).comp hrefl.contDiffOn (hmaps α)).congr fun p _ ↦
      Floer.almostComplexInChartAt_comp (J := fun z : ℝ × ℝ ↦ J z.2)
        (fun z : ℝ × ℝ ↦ (z.1, -z.2)) p
  have hX' (α : M) : ContDiffOn ℝ 2
      (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ fun x ↦ -H (-z.2) x)
      (univ ×ˢ (extChartAt I α).target) :=
    ((hX α).comp hrefl.contDiffOn (hmaps α)).neg.congr fun p _ ↦
      ω.hamiltonianVectorFieldInChartAt_neg_comp α (fun z : ℝ × ℝ ↦ H z.2)
        (fun z : ℝ × ℝ ↦ (z.1, -z.2)) p.1 p.2
  -- The reversed orbits of `H` are its `1`-periodic orbits run backwards, so they are isolated.
  have hiso := ω.forall_mem_periodicSolutions_hamiltonianVectorField_neg_eventually_eq H
    (hω.forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq hH (K := univ)
      fun x hx _ ↦ hnd x hx)
  obtain ⟨x, hx, hconv, hpt⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_cylindrical_of_isolated
      (J := fun t ↦ J (-t)) hH' (fun t ↦ by simp only [neg_add', hHper.sub_eq]) hJ' hX' he
      he_inj hde hc (fun t ↦ hJc (-t)) hv hvper hvfl hvE fun x hx ↦
        (hiso x hx fun _ ↦ mem_univ _).mono fun _ hy x' hx' ↦ hy x' hx' fun _ ↦ mem_univ _
  -- The loops of `u` at `s` are the reversed loops of the reflection at `-s`.
  refine ⟨fun t ↦ x (-t), (comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff ω H).2 hx,
    fun U hU ↦ (tendsto_neg_atBot_atTop.eventually (hconv U hU)).mono fun s hs t ↦ ?_,
    fun t ↦ ?_⟩
  · simpa only [comp_apply, Prod.neg_mk, neg_neg] using hs (-t)
  · simpa only [comp_def, Prod.neg_mk, neg_neg] using (hpt (-t)).comp tendsto_neg_atBot_atTop

end TauCeti.SmoothTwoForm.IsNondegenerate
