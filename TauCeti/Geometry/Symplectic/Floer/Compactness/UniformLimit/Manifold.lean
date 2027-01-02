/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.Chart
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Geometry.Manifold.MFDeriv.Convergence
import TauCeti.Geometry.Symplectic.Floer.Compactness.LocallyBounded
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Rescaling.Limit
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Topology.Order.Compact

/-!
# Locally uniform limits of Floer solutions in a closed manifold are limits in `C¹`

Let `u_n` be smooth solutions of the Floer equation `(du - X_K)^{0,1} = 0` on an open set
`U ⊆ ℝ × ℝ`, with values in a closed manifold `M` with a nondegenerate two-form `ω`, for structures
tamed by `ω`. If the `u_n` converge to a map `v` locally uniformly on `U`, then `v` is a `C¹`
solution and the derivatives converge too. No bound on the energy is assumed, although spheres may
bubble off in `M`. This is the manifold version of
`TauCeti.Geometry.Symplectic.Floer.Compactness.UniformLimit`, with the same proof: a bubble is seen
at a single point of the domain, where a locally uniform limit is continuous, so the rescaled maps
converge to a constant.

In a manifold locally uniform convergence is expressed by `u_n(z') → v(z)` as `n → ∞` and
`z' → z`, and convergence of the derivatives by convergence in the tangent bundle.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `contMDiffOn_and_tendsto_tangentBundle_mfderiv_of_forall_tendsto`: the limit is a `C¹` solution
  and the derivatives converge.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 4.2, on rescaling where the derivatives blow up, and
  Appendix B.4, on elliptic bootstrapping.
-/

public section

open Filter Function Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {U : Set (ℝ × ℝ)}
  {u : ℕ → ℝ × ℝ → M} {v : ℝ × ℝ → M}

section

variable (hω : ω.IsNondegenerate) (hU : IsOpen U)
  (hJ : ∀ α, ContDiffOn ℝ 1 (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
  (hXs : ∀ α, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α Ks)
    (U ×ˢ (extChartAt I α).target))
  (hXt : ∀ α, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α Kt)
    (U ×ˢ (extChartAt I α).target))
  (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
  (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) U)
  (hfl : ∀ n, ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u n z))
    (ω.perturbedMFDeriv Ks Kt (u n) z).toLinearMap)
  (hlim : ∀ z ∈ U, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ u p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (v z)))

include hω hU hJ hXs hXt hJt hu hfl hlim

/-- The energy densities of locally uniformly convergent Floer solutions do not blow up at any
point: the bubble would be the constant `v z₀`. -/
private theorem not_tendsto_floerEnergyDensity_atTop {z : ℕ → ℝ × ℝ} {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ U)
    (hz : Tendsto z atTop (𝓝 z₀)) :
    ¬ Tendsto (fun n ↦ ω.floerEnergyDensity Ks Kt (u n) (z n)) atTop atTop := by
  intro hblow
  obtain ⟨N, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e := he.of_le (by simp)
  -- On a closed ball about `z₀` the data satisfy uniform bounds.
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
  have hbU : ball z₀ r ⊆ U := ball_subset_closedBall.trans hrU
  have hm (S : Set (ℝ × ℝ)) (hS : S ⊆ U) (α : M) :
    S ×ˢ (extChartAt I α).target ⊆ U ×ˢ (extChartAt I α).target := prod_mono hS subset_rfl
  obtain ⟨c, hc, B, hJc, hB⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le
    (isCompact_closedBall z₀ r) (isCompact_univ (X := M))
    (fun α _ ↦ (hJ α).continuousOn.mono (hm _ hrU α))
    (fun α _ ↦ (hXs α).continuousOn.mono (hm _ hrU α))
    (fun α _ ↦ (hXt α).continuousOn.mono (hm _ hrU α)) (fun z hz x _ ↦ hJt z (hrU hz) x) he₁
  have hcb := ball_subset_closedBall (x := z₀) (ε := r)
  obtain ⟨φ, c', ε, b, hφ, -, hc', hε0, -, -, hconv, -, -, hb0, -, -⟩ :=
    hω.exists_rescale_tendstoLocallyUniformly_fderiv_extChartAt_comp (isCompact_univ (X := M))
      (fun x _ ↦ he₁.mdifferentiableAt one_ne_zero) hemb.injective.injOn isOpen_ball
      (mem_ball_self hr) (fun α _ ↦ (hJ α).mono (hm _ hbU α)) (fun α _ ↦ (hXs α).mono (hm _ hbU α))
      (fun α _ ↦ (hXt α).mono (hm _ hbU α)) (fun z hz ↦ hJt z (hbU hz)) hc
      (fun y hy ↦ hJc y (hcb hy)) (fun y hy x hx ↦ (hB y (hcb hy) x hx).1)
      (fun y hy x hx ↦ (hB y (hcb hy) x hx).2) (fun n ↦ (hu n).mono hbU)
      (fun _ _ _ ↦ mem_univ _)
      (fun n ↦ (ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hU
        ((hu n).of_le (by simp)) (fun α ↦ (hXs α).continuousOn)
        fun α ↦ (hXt α).continuousOn).mono hbU) (fun n y hy ↦ hfl n y (hbU hy)) hz hblow
  -- The rescaled maps converge to the constant `v z₀`, but their limit is not constant.
  have hconst (w : ℝ × ℝ) : b w = v z₀ := by
    have hw : Tendsto (fun n ↦ c' n + ε n • w) atTop (𝓝 z₀) := by
      simpa using hc'.add (hε0.smul_const w)
    exact hemb.injective (tendsto_nhds_unique (hconv.tendsto_at w)
      ((he.continuous.tendsto _).comp ((hlim z₀ hz₀).comp (hφ.tendsto_atTop.prodMk hw))))
  obtain rfl : b = fun _ ↦ v z₀ := funext hconst
  rw [mfderiv_const, SmoothBundleForm.eval₂_apply] at hb0
  exact zero_ne_one (((ω.val (v z₀)).map_coord_zero 0 rfl).symm.trans hb0)

/-- The energy densities of locally uniformly convergent Floer solutions are bounded on compact
sets. -/
private theorem exists_forall_floerEnergyDensity_le {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hDU : D ⊆ U) : ∃ A, ∀ n, ∀ z ∈ D, ω.floerEnergyDensity Ks Kt (u n) z ≤ A := by
  have htail : ∃ m : ℕ, ∀ n ≥ m, ∀ z ∈ D, ω.floerEnergyDensity Ks Kt (u n) z ≤ m := by
    by_contra! hcon
    choose n hn z hzD hz using hcon
    obtain ⟨z₀, hz₀, ψ, hψ, hzψ⟩ := hD.tendsto_subseq hzD
    have hnψ : Tendsto (fun k ↦ n (ψ k)) atTop atTop :=
      (tendsto_atTop_mono hn tendsto_id).comp hψ.tendsto_atTop
    exact not_tendsto_floerEnergyDensity_atTop hω hU hJ hXs hXt hJt (fun k ↦ hu (n (ψ k)))
      (fun k ↦ hfl (n (ψ k))) (fun z hz ↦ (hlim z hz).comp (hnψ.prodMap tendsto_id)) (hDU hz₀) hzψ
      (tendsto_atTop_mono (fun k ↦ (hz (ψ k)).le)
        (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop))
  obtain ⟨m, hm⟩ := htail
  obtain ⟨A, hA⟩ := hD.exists_forall_le_of_eventually subset_rfl (finite_singleton ())
    (g := fun n _ z ↦ ω.floerEnergyDensity Ks Kt (u n) z)
    (fun n _ _ ↦ (ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hU
      ((hu n).of_le (by simp)) (fun α ↦ (hXs α).continuousOn)
      fun α ↦ (hXt α).continuousOn).mono hDU)
    ⟨m, (eventually_ge_atTop m).mono fun n hn _ _ ↦ hm n hn⟩
  exact ⟨A, fun n ↦ hA n () rfl⟩

/-- **Locally uniform limits of Floer solutions in a closed manifold are limits in `C¹`.** Let `ω`
be a nondegenerate two-form on a closed manifold `M`, and let the perturbation `Ks ds + Kt dt` and
the structures `J(z, x)`, tamed by `ω`, be given over an open set `U ⊆ ℝ × ℝ`, with `J` and the
Hamiltonian vector fields `C¹` in the charts of `M`. Let `u_n` be smooth solutions of the Floer
equation `(du - X_{Ks,Kt})^{0,1} = 0` on `U` converging to `v` locally uniformly:
`u_n(z') → v(z)` as `n → ∞` and `z' → z`, for `z ∈ U`. Then `v` is a `C¹` solution on `U`, and the
derivatives of the `u_n` converge to that of `v` in the tangent bundle, locally uniformly on `U`. No
bound on the energies or on the derivatives of the `u_n` is assumed. -/
theorem contMDiffOn_and_tendsto_tangentBundle_mfderiv_of_forall_tendsto :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U ∧
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedMFDeriv Ks Kt v z).toLinearMap) ∧
      ∀ z ∈ U, ∀ w : ℝ × ℝ, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦
          (⟨u p.1 p.2, mfderiv 𝓘(ℝ, ℝ × ℝ) I (u p.1) p.2 w⟩ : TangentBundle I M))
        (atTop ×ˢ 𝓝 z) (𝓝 ⟨v z, mfderiv 𝓘(ℝ, ℝ × ℝ) I v z w⟩) := by
  obtain ⟨N, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 1 e := he.of_le (by simp)
  -- Along every sequence of indices, the derivatives converge along a subsequence.
  have key (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U ∧
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedMFDeriv Ks Kt v z).toLinearMap) ∧
      ∀ z ∈ U, ∀ w : ℝ × ℝ, Tendsto (fun p : ℕ × (ℝ × ℝ) ↦ (⟨u (n (φ p.1)) p.2,
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (u (n (φ p.1))) p.2 w⟩ : TangentBundle I M))
        (atTop ×ˢ 𝓝 z) (𝓝 ⟨v z, mfderiv 𝓘(ℝ, ℝ × ℝ) I v z w⟩) := by
    obtain ⟨φ, v', hφ, hv', -, hconv, hpt, hd, hfl', -⟩ :=
      hω.exists_tendstoLocallyUniformlyOn_comp_subseq_of_floerEnergyDensity_le
        (isCompact_univ (X := M)) hU (fun α _ ↦ hJ α) (fun α _ ↦ hXs α) (fun α _ ↦ hXt α) hJt he₁
        hemb.injective.injOn (fun k ↦ hu (n k)) (fun _ _ _ ↦ mem_univ _) (fun k ↦ hfl (n k))
        fun C hC hCU ↦ (exists_forall_floerEnergyDensity_le hω hU hJ hXs hXt hJt hu hfl hlim hC
          hCU).imp fun _ hA k ↦ hA (n k)
    have hvv' : EqOn v v' U := fun z hz ↦ tendsto_nhds_unique
      ((hlim z hz).comp ((hn.comp hφ.tendsto_atTop).prodMk tendsto_const_nhds)) (hpt z hz)
    refine ⟨φ, hφ, hv'.congr hvv', fun z hz ↦
      ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _
        (hvv'.eventuallyEq_of_mem (hU.mem_nhds hz)) (hfl' z hz),
      fun z hz w ↦ ?_⟩
    have h : tangentMap 𝓘(ℝ, ℝ × ℝ) I v ⟨z, w⟩ = tangentMap 𝓘(ℝ, ℝ × ℝ) I v' ⟨z, w⟩ := by
      rw [← tangentMapWithin_eq_tangentMap (hU.uniqueMDiffWithinAt hz)
        ((hv'.congr hvv').contMDiffAt (hU.mem_nhds hz) |>.mdifferentiableAt one_ne_zero),
        ← tangentMapWithin_eq_tangentMap (hU.uniqueMDiffWithinAt hz)
        (hv'.contMDiffAt (hU.mem_nhds hz) |>.mdifferentiableAt one_ne_zero)]
      exact tangentMapWithin_congr hvv' ⟨z, w⟩ hz
    exact (tendsto_tangentBundle_mfderiv_of_tendstoLocallyUniformlyOn hemb.isInducing hU
      (.of_forall fun k ↦ (hu (n (φ k))).mdifferentiableOn (by simp)) hv' hconv hz
      (hd _ (mem_univ _)) w).trans_eq (congrArg 𝓝 h.symm)
  obtain ⟨-, -, hv, hvfl, -⟩ := key id tendsto_id
  refine ⟨hv, hvfl, fun z hz w ↦ tendsto_of_subseq_tendsto fun p hp ↦ ?_⟩
  obtain ⟨φ, hφ, -, -, h⟩ := key _ (tendsto_fst.comp hp)
  exact ⟨φ, (h z hz w).comp (tendsto_id.prodMk ((tendsto_snd.comp hp).comp hφ.tendsto_atTop))⟩

end

end TauCeti.SmoothTwoForm.IsNondegenerate
