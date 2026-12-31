/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.LimitOrbit
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Geometry.Manifold.MFDeriv.Convergence
import TauCeti.Geometry.Manifold.MFDeriv.Translation
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking
import TauCeti.Geometry.Symplectic.Floer.Stationary
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Finite-energy Floer half-cylinders converge to their orbits in `C¹`

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic manifold,
`H` a Hamiltonian of period one in time and `J_t` almost complex structures of period one in `t`,
tamed by `ω`. Let `u` be a solution of the Floer equation `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` with
finite energy on a half-cylinder `[b, ∞) × ℝ / ℤ`, whose loops `t ↦ u(s, t)` converge pointwise to a
loop `x` as `s → ∞`. This file proves that the convergence holds in `C¹`: the derivatives of `u`
converge in the tangent bundle, locally uniformly in `t`,

`∂ₛu(s, t) → 0`, `∂ₜu(s, t) → X_{H_t}(x(t))`,

and `x` is a one-periodic orbit of `H`. No orbit is assumed nondegenerate, nothing is assumed about
the derivatives of `u`, and `ω` need not be weakly exact.

This is the condition on the ends under which the linearized Floer operator along `u` is studied:
its coefficients converge along the end to those of the asymptotic operator of `x` once `∂ₛu → 0`
in the tangent bundle.

**Proof.** The translates `u(s + Rₖ, t)`, `Rₖ → ∞`, converge in `C¹` along a subsequence off
finitely many bubbling points, each of which takes energy at least `δ > 0`
(`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`).
Beyond a large height `u` has energy less than `δ`, so there are none. The limit is
`(s, t) ↦ x(t)`, a solution of the Floer equation which does not depend on `s`. Every sequence
`(sₖ, tₖ)` with `sₖ → ∞` and `tₖ → t` therefore has a subsequence along which the derivatives of `u`
converge to those of `(s, t) ↦ x(t)`, and this gives the convergence.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `mem_periodicSolutions_of_floer_of_tendsto_atTop`: the limit loop is a one-periodic orbit.
* `tendsto_tangentBundle_mfderiv_atTop_of_floer`: the derivatives of `u` converge in the tangent
  bundle to those of `(s, t) ↦ x(t)`.
* `tendsto_curveVelocity_fst_atTop_of_floer`: `∂ₛu → 0`. The limit of `∂ₜu` follows from it and the
  Floer equation (`TauCeti.SmoothTwoForm.tendsto_curveVelocity_snd_of_floer`).

In the namespace `TauCeti.SmoothTwoForm`:

* `tendsto_tangentBundle_mfderiv_atBot_of_comp_neg`: convergence of the derivatives at a negative
  end follows from that of the reflected map at its positive end.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, Proposition 1.21, on the limits of finite-energy trajectories.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Chapter 6, on the limits of finite-energy trajectories.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

/-- **The derivatives at a negative end, from the reflected end.** Let `v(s, t) = u(-s, -t)` be the
reflection of a map `u`. If the derivatives of `v` converge, as `s → ∞`, to those of the stationary
cylinder over the reversed loop `t ↦ x(-t)` for the reflected Hamiltonian `-H(-t)`, then those of
`u` converge, as `s → -∞`, to those of the stationary cylinder over `x` for `H`. So the convergence
at the positive end of a Floer half-cylinder
(`TauCeti.SmoothTwoForm.IsNondegenerate.tendsto_tangentBundle_mfderiv_atTop_of_floer`), applied to
the reflection, gives that at a negative end. -/
theorem tendsto_tangentBundle_mfderiv_atBot_of_comp_neg {E G M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M]
    [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
    {u : ℝ × ℝ → M} {x : ℝ → M}
    (h : ∀ (t : ℝ) (w : ℝ × ℝ), Tendsto
      (fun z ↦ (⟨u (-z), mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z ↦ u (-z)) z w⟩ : TangentBundle I M))
        (atTop ×ˢ 𝓝 t)
        (𝓝 ⟨x (-t), w.2 • ω.hamiltonianVectorField (fun y ↦ -H (-t) y) (x (-t))⟩))
    (t : ℝ) (w : ℝ × ℝ) :
    Tendsto (fun z ↦ (⟨u z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z w⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝 t) (𝓝 ⟨x t, w.2 • ω.hamiltonianVectorField (H t) (x t)⟩) := by
  have h := (h (-t) (-w)).comp (tendsto_neg_atBot_atTop.prodMap (continuous_neg.tendsto t))
  have hlim : (⟨x (- -t), (-w).2 • ω.hamiltonianVectorField (fun y ↦ -H (- -t) y) (x (- -t))⟩ :
      TangentBundle I M) = ⟨x t, w.2 • ω.hamiltonianVectorField (H t) (x t)⟩ := by
    rw [neg_neg]
    have hX : ω.hamiltonianVectorField (fun y ↦ -H t y) (x t) =
        -ω.hamiltonianVectorField (H t) (x t) := hamiltonianVectorField_neg (f := H t) _
    rw [hX, Prod.snd_neg, neg_smul_neg]
  rw [hlim] at h
  refine h.congr fun z ↦ ?_
  -- The derivative of the reflected map at `-z` on `-w` is that of `u` at `z` on `w`.
  have hz (y : ℝ × ℝ) : (⟨u (-y), mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z ↦ u (-z)) y (-w)⟩ :
      TangentBundle I M) = ⟨u (-y), mfderiv 𝓘(ℝ, ℝ × ℝ) I u (-y) w⟩ := by
    refine congrArg (Bundle.TotalSpace.mk _) ?_
    rw [mfderiv_comp_neg]
    exact neg_eq_iff_eq_neg.2 (map_neg (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (-y)) w)
  refine (hz (-z)).trans ?_
  rw [neg_neg]

end TauCeti.SmoothTwoForm

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer TauCeti.Manifold

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

variable (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
  (hHper : Periodic H 1)
  (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
  (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) (hJper : Periodic J 1)
  {a b : ℝ} {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u (Ioi a ×ˢ univ))
  (hper : ∀ s t, u (s, t + 1) = u (s, t))
  (hfl : ∀ z, b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
    (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
  (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) (Ici b ×ˢ Ico 0 1))
  {x : ℝ → M} (hx : ∀ t, Tendsto (fun s ↦ u (s, t)) atTop (𝓝 (x t)))

include hω hH hHper hJ hJt hJper hu hper hfl hint hx

/-- Along any heights `R k → ∞` a subsequence of the translates of a finite-energy Floer
half-cylinder with limit loop `x` converges, with its derivatives in the tangent bundle, to the
stationary cylinder `(s, t) ↦ x t`, which solves the Floer equation. No energy is left for a bubble
far out on the end. -/
private theorem exists_subseq_tendsto_mfderiv_comp_add {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (fun z : ℝ × ℝ ↦ x z.2) ∧
      (∀ z : ℝ × ℝ, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (x z.2))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun z ↦ x z.2) z).toLinearMap) ∧
      ∀ z₀ w : ℝ × ℝ, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ (⟨u (p.2 + (R (φ p.1), 0)),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I u (p.2 + (R (φ p.1), 0)) w⟩ : TangentBundle I M))
        (atTop ×ˢ 𝓝 z₀) (𝓝 ⟨x z₀.2, mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z ↦ x z.2) z₀ w⟩) := by
  obtain ⟨N, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e := he.of_le (by simp)
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici
    hω hH hHper hJ hJt hJper he₁ hemb.injective
  -- Beyond the height `b'` the energy is less than the threshold `δ`.
  obtain ⟨b', hb', hlt⟩ := ((eventually_ge_atTop (max b (a + 1))).and
    ((tendsto_setIntegral_setOf_le hint measurable_fst).eventually (gt_mem_nhds hδ))).exists
  have hbb' : b ≤ b' := (le_max_left _ _).trans hb'
  have hset : {z : ℝ × ℝ | b' ≤ z.1} ∩ Ici b ×ˢ Ico 0 1 = Ici b' ×ˢ Ico 0 1 := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ici]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hbb'.trans h.1, h.2⟩⟩
  rw [Measure.restrict_restrict (measurableSet_le measurable_const measurable_fst), hset] at hlt
  obtain ⟨φ, Z, v, hφ, -, hcard, -, hv, -, hconv, hpt, hd, hvfl, -, -⟩ :=
    h (u := fun _ ↦ u) hR ((lt_add_one a).trans_le ((le_max_right b _).trans hb')) (fun _ ↦ hu)
      (fun _ ↦ hper) (fun _ z hz ↦ hfl z (hbb'.trans hz))
      (fun _ ↦ hint.mono_set (prod_mono (Ici_subset_Ici.2 hbb') subset_rfl)) (fun _ ↦ le_rfl)
  -- Every bubbling point takes energy `δ`, so there are none.
  have hZ : Z = ∅ := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ Z.card := mod_cast Finset.card_pos.2 (Finset.nonempty_of_ne_empty hne)
    nlinarith
  subst hZ
  have hG : {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ (∅ : Finset (ℝ × ℝ))} = univ := by simp
  rw [hG] at hv hconv hpt hvfl hd
  have hRφ := hR.comp hφ.tendsto_atTop
  -- The limit is the stationary cylinder over `x`.
  obtain rfl : v = fun z : ℝ × ℝ ↦ x z.2 := funext fun z ↦
    tendsto_nhds_unique (hpt z (mem_univ z)) <| by
      simpa [comp_def, Prod.add_def] using (hx z.2).comp (tendsto_atTop_add_const_left _ z.1 hRφ)
  refine ⟨φ, hφ, contMDiffOn_univ.1 hv, fun z ↦ hvfl z (mem_univ z), fun z₀ w ↦ ?_⟩
  -- Near `z₀` the translates are eventually differentiable, and their derivatives converge.
  obtain ⟨r, hr⟩ : ∃ r, r < z₀.1 := exists_lt _
  have hsub : Ioi r ×ˢ univ ⊆ (univ : Set (ℝ × ℝ)) := subset_univ _
  have key := tendsto_tangentBundle_mfderiv_of_tendstoLocallyUniformlyOn hemb.isInducing
    (u := fun n z ↦ u (z + (R (φ n), 0))) (isOpen_Ioi.prod isOpen_univ)
    ((hRφ.eventually_ge_atTop (a - r)).mono fun n hn ↦
      ((hu.mdifferentiableOn (by simp)).comp_add_right _).mono fun z hz ↦
        ⟨(sub_le_iff_le_add'.1 hn).trans_lt (by simpa using hz.1), mem_univ _⟩)
    (hv.mono hsub) (hconv.mono hsub) (z₀ := z₀) ⟨hr, mem_univ _⟩
    ((hd _).mono (inter_subset_inter_left _ hsub)) w
  exact key.congr fun p ↦ congrArg (fun L : ℝ × ℝ →L[ℝ] TangentSpace I _ ↦
    (⟨u (p.2 + (R (φ p.1), 0)), L w⟩ : TangentBundle I M)) (mfderiv_comp_add_right u _ _)

/-- **The limit loop of a finite-energy Floer half-cylinder is an orbit.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, `H` a `C³` Hamiltonian of period one in time and
`J_t` almost complex structures of period one in `t`, tamed by `ω` and `C²` in the charts of `M`.
Let `u` be of period one in `t`, smooth for `s > a`, and solve the Floer equation
`∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` for `s ≥ b` with finite energy. If the loops `t ↦ u(s, t)`
converge pointwise to `x` as `s → ∞`, then `x` is a one-periodic orbit of `H`. The orbits of `H`
need not be nondegenerate. -/
theorem mem_periodicSolutions_of_floer_of_tendsto_atTop :
    x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 := by
  obtain ⟨-, -, hv, hvfl, -⟩ := exists_subseq_tendsto_mfderiv_comp_add hω hH hHper hJ hJt hJper hu
    hper hfl hint hx tendsto_natCast_atTop_atTop
  exact mem_periodicSolutions_of_forall_apply_eq (g := fun z ↦ x z.2)
    (hv.mdifferentiable one_ne_zero)
    (fun _ t ↦ tendsto_nhds_unique (hx (t + 1)) (by simpa only [hper] using hx t)) hvfl
    fun _ _ ↦ rfl

/-- **Finite-energy Floer half-cylinders converge to their orbits in `C¹`.** Under the hypotheses of
`mem_periodicSolutions_of_floer_of_tendsto_atTop`, the derivatives of `u` converge in the tangent
bundle to those of the stationary cylinder `(s, t) ↦ x(t)`, that is `du(s, t) w → w₂ X_{H_t}(x(t))`
for `w = (w₁, w₂)`, jointly as `s → ∞` and in `t`. Nothing is assumed about the derivatives
of `u`. -/
theorem tendsto_tangentBundle_mfderiv_atTop_of_floer (t : ℝ) (w : ℝ × ℝ) :
    Tendsto (fun z ↦ (⟨u z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z w⟩ : TangentBundle I M)) (atTop ×ˢ 𝓝 t)
      (𝓝 ⟨x t, w.2 • ω.hamiltonianVectorField (H t) (x t)⟩) := by
  -- Every sequence `(sₖ, tₖ)` has a subsequence along which the derivatives converge.
  refine tendsto_of_subseq_tendsto fun z hz ↦ ?_
  obtain ⟨φ, hφ, hv, hvfl, hlim⟩ := exists_subseq_tendsto_mfderiv_comp_add hω hH hHper hJ hJt hJper
    hu hper hfl hint hx (tendsto_fst.comp hz)
  have hw : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ x z.2) (0, t) w =
      w.2 • ω.hamiltonianVectorField (H t) (x t) := by
    -- The tangent space of `ℝ × ℝ` is `ℝ × ℝ`; `L` is the derivative as a map on `ℝ × ℝ` itself.
    let L : ℝ × ℝ →L[ℝ] TangentSpace I (x t) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ x z.2) (0, t)
    obtain ⟨h₁, h₂⟩ : L stdComplexLineReal = 0 ∧
        L stdComplexLineImag = ω.hamiltonianVectorField (H t) (x t) :=
      mfderiv_eq_of_isComplexLinearMap_perturbedMFDeriv_of_apply_eq
        (v := fun z ↦ x z.2) (hv.mdifferentiable one_ne_zero (0, t)) (hvfl (0, t)) fun _ ↦ rfl
    exact (L.apply_stdComplexLine w).trans (by rw [h₁, h₂, smul_zero, zero_add])
  have hpts : Tendsto (fun n ↦ (n, ((0 : ℝ), (z (φ n)).2))) atTop (atTop ×ˢ 𝓝 ((0 : ℝ), t)) :=
    tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds
      (tendsto_snd.comp (hz.comp hφ.tendsto_atTop)))
  refine ⟨φ, (hw ▸ (hlim (0, t) w).comp hpts).congr fun n ↦ ?_⟩
  exact congrArg (fun q ↦ (⟨u q, mfderiv 𝓘(ℝ, ℝ × ℝ) I u q w⟩ : TangentBundle I M))
    (by ext <;> simp : ((0 : ℝ), (z (φ n)).2) + ((z (φ n)).1, 0) = z (φ n))

/-- **`∂ₛu → 0` along a finite-energy Floer half-cylinder.** Under the hypotheses of
`mem_periodicSolutions_of_floer_of_tendsto_atTop`, the velocities of the curves `s ↦ u(s, t)`
converge in the tangent bundle to zero over the limit orbit, jointly as `s → ∞` and in `t`. -/
theorem tendsto_curveVelocity_fst_atTop_of_floer (t : ℝ) :
    Tendsto (fun z : ℝ × ℝ ↦ (⟨u z, curveVelocity I (fun s ↦ u (s, z.2)) z.1⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 t) (𝓝 ⟨x t, 0⟩) := by
  have h := tendsto_tangentBundle_mfderiv_atTop_of_floer hω hH hHper hJ hJt hJper hu hper hfl hint
    hx t (1, 0)
  rw [zero_smul] at h
  refine h.congr' ?_
  filter_upwards [(eventually_gt_atTop a).prod_inl _] with z hz
  rw [curveVelocity_eq_mfderiv_fst (f := fun a b ↦ u (a, b))]
  exact (hu.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)).mdifferentiableAt
    (by simp)

end TauCeti.SmoothTwoForm.IsNondegenerate
