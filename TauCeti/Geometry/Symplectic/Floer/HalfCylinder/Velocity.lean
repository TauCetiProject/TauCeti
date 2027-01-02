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
import TauCeti.Geometry.Symplectic.Floer.Compactness.UniformLimit.Manifold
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

If the loops converge to `x` locally uniformly in `t`, and not only pointwise, then finite energy is
not needed: by `TauCeti.Geometry.Symplectic.Floer.Compactness.UniformLimit.Manifold` locally uniform
limits of Floer solutions are limits in `C¹`, which applies to the translates of `u`. This gives
finite energy of maps which are only known to converge along the end.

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

* `mem_periodicSolutions_and_tendsto_tangentBundle_mfderiv_atTop_of_floer_of_forall_tendsto`:
  if the loops converge in `C⁰`, then they converge in `C¹` and the limit is an orbit, without the
  assumption of finite energy.
* `mem_periodicSolutions_of_floer_of_tendsto_atTop`: the limit loop is a one-periodic orbit.
* `tendsto_tangentBundle_mfderiv_atTop_of_floer`: the derivatives of `u` converge in the tangent
  bundle to those of `(s, t) ↦ x(t)`.
* `tendsto_curveVelocity_fst_atTop_of_floer`: `∂ₛu → 0`. The limit of `∂ₜu` follows from it and the
  Floer equation (`TauCeti.SmoothTwoForm.tendsto_curveVelocity_snd_of_floer`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, Proposition 1.21, on the limits of finite-energy trajectories.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Chapter 6, on the limits of finite-energy trajectories.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer TauCeti.Manifold

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The derivative of a `C¹` stationary solution `(s, t) ↦ x(t)` of the Floer equation is
`w ↦ w₂ X_{H_t}(x(t))`. -/
private theorem mfderiv_comp_snd_apply {x : ℝ → M}
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 fun z : ℝ × ℝ ↦ x z.2) {z : ℝ × ℝ}
    (hvfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (x z.2))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun z ↦ x z.2) z).toLinearMap)
    (w : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ x z.2) z w =
      w.2 • ω.hamiltonianVectorField (H z.2) (x z.2) := by
  -- The tangent space of `ℝ × ℝ` is `ℝ × ℝ`; `L` is the derivative as a map on `ℝ × ℝ` itself.
  let L : ℝ × ℝ →L[ℝ] TangentSpace I (x z.2) := mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ x z.2) z
  obtain ⟨h₁, h₂⟩ : L stdComplexLineReal = 0 ∧
      L stdComplexLineImag = ω.hamiltonianVectorField (H z.2) (x z.2) :=
    mfderiv_eq_of_isComplexLinearMap_perturbedMFDeriv_of_apply_eq
      (v := fun z ↦ x z.2) (hv.mdifferentiable one_ne_zero z) hvfl fun _ ↦ rfl
  exact (L.apply_stdComplexLine w).trans (by rw [h₁, h₂, smul_zero, zero_add])

/-- If the loops of a Floer half-cylinder `u` converge to `x`, then its translates by heights
`R k → ∞` converge on `(-1, 1) × ℝ`, with their derivatives in the tangent bundle, to the stationary
cylinder `(s, t) ↦ x(t)`, which solves the Floer equation there. -/
private theorem contMDiffOn_and_tendsto_mfderiv_comp_add_of_forall_tendsto
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ 1 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) {a b : ℝ} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u (Ioi a ×ˢ univ))
    (hfl : ∀ z, b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    {x : ℝ → M} (hx : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (x t))) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (hRb : ∀ k, max a b + 1 ≤ R k) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (fun z : ℝ × ℝ ↦ x z.2) (Ioo (-1) 1 ×ˢ univ) ∧
      (∀ z ∈ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (x z.2))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun z ↦ x z.2) z).toLinearMap) ∧
      ∀ z ∈ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ w : ℝ × ℝ,
        Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ (⟨u (p.2 + (R p.1, 0)),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z ↦ u (z + (R p.1, 0))) p.2 w⟩ : TangentBundle I M))
          (atTop ×ˢ 𝓝 z) (𝓝 ⟨x z.2, mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z ↦ x z.2) z w⟩) := by
  have hm (α : M) : MapsTo (fun q : (ℝ × ℝ) × E ↦ (q.1.2, q.2))
      ((Ioo (-1) 1 ×ˢ univ) ×ˢ (extChartAt I α).target) (univ ×ˢ (extChartAt I α).target) :=
    fun _ hq ↦ ⟨mem_univ _, hq.2⟩
  have hab {k : ℕ} {s : ℝ} (hs : -1 < s) : max a b < s + R k := by linarith [hRb k]
  exact hω.contMDiffOn_and_tendsto_tangentBundle_mfderiv_of_forall_tendsto
    (Ks := fun _ _ ↦ 0) (Kt := fun z ↦ H z.2) (J := fun z ↦ J z.2)
    (u := fun k z ↦ u (z + (R k, 0))) (v := fun z ↦ x z.2) (isOpen_Ioo.prod isOpen_univ)
    (fun α ↦ contDiffOn_almostComplexInChartAt_comp (hJ α) contDiff_snd (hm α))
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_zero ω α)
    (fun α ↦ contDiffOn_hamiltonianVectorFieldInChartAt_comp
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 1) (U := univ)
        (fun _ _ _ ↦ (hH.of_le one_add_one_eq_two.le).contMDiffAt) α) contDiff_snd (hm α))
    (fun z _ ↦ hJt z.2)
    (fun k ↦ hu.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun z hz ↦
      ⟨(le_max_left a b).trans_lt (hab hz.1.1), mem_univ _⟩)
    (fun k z hz ↦ by
      have h := hfl (z + (R k, 0)) ((le_max_right a b).trans (hab hz.1.1).le)
      rw [← ω.perturbedMFDeriv_comp_add_right] at h
      simpa using h)
    fun z _ ↦ ((hx z.2).comp <| (((continuous_fst.tendsto z).comp tendsto_snd).add_atTop
      (hR.comp tendsto_fst)).prodMk ((continuous_snd.tendsto z).comp tendsto_snd)).congr
        fun p ↦ congrArg u (by ext <;> simp)

/-- **Floer half-cylinders with convergent loops converge in `C¹`.** Let `ω` be a nondegenerate
two-form on a closed manifold `M`, `H` a `C²` Hamiltonian and `J_t` almost complex structures, tamed
by `ω` and `C¹` in the charts of `M`. Let `u` be of period one in `t`, smooth for `s > a`, and solve
the Floer equation `∂ₛu + J_t(u) (∂ₜu - X_{H_t}(u)) = 0` for `s ≥ b`. If the loops `t ↦ u(s, t)`
converge to `x` as `s → ∞`, locally uniformly in `t`, then `x` is a one-periodic orbit of `H` and
the derivatives of `u` converge in the tangent bundle to those of the stationary cylinder over `x`:
`du(s, t) w → w₂ X_{H_t}(x(t))`, jointly as `s → ∞` and in `t`. Finite energy is not assumed, in
contrast to `tendsto_tangentBundle_mfderiv_atTop_of_floer`. -/
theorem mem_periodicSolutions_and_tendsto_tangentBundle_mfderiv_atTop_of_floer_of_forall_tendsto
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry H))
    (hJ : ∀ α, ContDiffOn ℝ 1 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) {a b : ℝ} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u (Ioi a ×ˢ univ))
    (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, b ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    {x : ℝ → M} (hx : ∀ t, Tendsto u (atTop ×ˢ 𝓝 t) (𝓝 (x t))) :
    x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧
      ∀ (t : ℝ) (w : ℝ × ℝ),
        Tendsto (fun z ↦ (⟨u z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z w⟩ : TangentBundle I M)) (atTop ×ˢ 𝓝 t)
          (𝓝 ⟨x t, w.2 • ω.hamiltonianVectorField (H t) (x t)⟩) := by
  have key {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hRb : ∀ k, max a b + 1 ≤ R k) :=
    contMDiffOn_and_tendsto_mfderiv_comp_add_of_forall_tendsto hω hH hJ hJt hu hfl hx hR hRb
  have h0 (t : ℝ) : ((0 : ℝ), t) ∈ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ) := by simp
  -- The limit is the stationary cylinder over `x`, for every choice of the heights.
  have hR₀ : Tendsto (fun k : ℕ ↦ (k : ℝ) + (max a b + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨hv, hvfl, -⟩ := key hR₀ fun k ↦ le_add_of_nonneg_left k.cast_nonneg
  have hxc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 fun z : ℝ × ℝ ↦ x z.2 := fun z ↦
    ((hv.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds (h0 z.2))).comp z
      (contDiff_const.prodMk contDiff_snd : ContDiff ℝ 1 fun z : ℝ × ℝ ↦
        ((0 : ℝ), z.2)).contMDiff.contMDiffAt :)
  have hxfl (z : ℝ × ℝ) : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (x z.2))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun z ↦ x z.2) z).toLinearMap := by
    have aux (g : ℝ × ℝ → M) (hg : g = fun w ↦ x w.2)
        (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap) :
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (x z.2))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun z ↦ x z.2) z).toLinearMap := by
      subst hg
      exact h
    have h := hvfl (z + (-z.1, 0)) (by simp)
    rw [← ω.perturbedMFDeriv_comp_add_right] at h
    exact aux (fun w ↦ x (w + (-z.1, 0)).2) (funext fun w ↦ by simp) (by simpa using h)
  refine ⟨mem_periodicSolutions_of_forall_apply_eq (g := fun z ↦ x z.2)
    (hxc.mdifferentiable one_ne_zero)
    (fun _ t ↦ tendsto_nhds_unique ((hx (t + 1)).comp (tendsto_id.prodMk tendsto_const_nhds))
      (by simpa only [comp_def, id, hper] using
        (hx t).comp (tendsto_id.prodMk tendsto_const_nhds))) hxfl fun _ _ ↦ rfl,
    fun t w ↦ tendsto_of_seq_tendsto fun z hz ↦ ?_⟩
  -- Along a sequence `(sₖ, tₖ)`, translate by the heights `sₖ`.
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_fst.comp hz).eventually (eventually_ge_atTop (max a b + 1)))
  rw [← tendsto_add_atTop_iff_nat N]
  have h := ((key ((tendsto_add_atTop_iff_nat N).2 (tendsto_fst.comp hz))
    fun k ↦ hN _ (Nat.le_add_left N k)).2.2 (0, t) (h0 t) w).comp
      (tendsto_id.prodMk ((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds
        ((tendsto_add_atTop_iff_nat N).2 (tendsto_snd.comp hz))))
  rw [mfderiv_comp_snd_apply hxc (hxfl (0, t))] at h
  refine h.congr fun k ↦ ?_
  simp only [comp_apply, id, mfderiv_comp_add_right]
  exact congrArg (fun q ↦ (⟨u q, mfderiv 𝓘(ℝ, ℝ × ℝ) I u q w⟩ : TangentBundle I M))
    (by ext <;> simp : ((0 : ℝ), (z (k + N)).2) + ((z (k + N)).1, 0) = z (k + N))

section FiniteEnergy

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
      w.2 • ω.hamiltonianVectorField (H t) (x t) := mfderiv_comp_snd_apply hv (hvfl (0, t)) w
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

end FiniteEnergy

end TauCeti.SmoothTwoForm.IsNondegenerate
