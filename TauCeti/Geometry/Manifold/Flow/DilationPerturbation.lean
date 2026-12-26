/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.AxisChart
public import TauCeti.Geometry.Manifold.Flow.Monodromy
public import TauCeti.Geometry.Manifold.Flow.Transverse.Dilation
public import TauCeti.LinearAlgebra.Eigenspace.Smul
import TauCeti.Geometry.Manifold.Flow.LeastPeriod
import TauCeti.Geometry.Manifold.Flow.RestPoint
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.VectorField.Chart.PartialDiffeomorph
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RankOneUpdate
import TauCeti.Topology.Algebra.Support

/-!
# Making every cover of a closed orbit nondegenerate by a flow-box dilation

Let `v` be a `C¹` field on a finite-dimensional smooth boundaryless manifold. Suppose `v` is smooth
near a point `p` on a closed orbit of least period `T₀ > 0`. We perturb `v` in any prescribed
neighbourhood of `p` while keeping the orbit fixed. For all but countably many values of the
perturbation parameter, the orbit and all its covers become nondegenerate.

**The perturbation.** A partial diffeomorphism `φ` centred at `p` straightens `v` to a constant
field `u` (`TauCeti.exists_partialDiffeomorph_axis`). Up to a short time `σ` the orbit is the
image under `φ⁻¹` of the axis segment `[0, σ] • u`. Fix `ℓ` with `ℓ u = 1`. The transverse dilation
fields of `TauCeti.Geometry.Manifold.Flow.Transverse.Dilation` give a smooth field `Z` vanishing
on the axis such that `u + a • Z` dilates the directions of `ker ℓ` by `exp a` across the middle
third of the segment.

Since the period is least, the middle third misses the rest of the orbit. Choose a cutoff `χ`
equal to one near this third and supported away from the rest of the orbit. Transplanting
`χ • Z` through `φ` gives a smooth field `W` on the manifold that vanishes along the entire orbit.
Only the local construction requires smoothness of `v`. Its `C¹` regularity elsewhere suffices
to compare time maps along the rest of the orbit.

The derivative of the time-`σ` map of `v + a • W` at `p` is that of `v` composed with the dilation
conjugated by `dφ_p`. Modulo the flow line `ℝ ∙ v p` this is multiplication by `exp a`. The
linearized return map for every transverse section is therefore rescaled by `exp a`
(`TauCeti.returnDerivative_eq_smul_of_eqOn_compl`).

**Nondegeneracy of every cover.** The linearized return map at time `m * T₀` is the `m`-th power of
the one at time `T₀` (`TauCeti.returnDerivative_natCast_mul`), so the `m`-fold cover of the orbit
of `v + a • W` is nondegenerate when `(exp a • DP)ᵐ` has no eigenvalue `1`, for `DP` the linearized
return map of `v`. By `Module.End.countable_setOf_exists_hasEigenvalue_one_pow_smul` this fails
for only countably many `a` (`TauCeti.exists_contMDiff_countable_setOf_hasEigenvalue_one_pow`).

For example, suppose the normal return derivative on a positive-dimensional transverse section
is `-1`. Then `DP` kills the flow direction and acts by `-1` on the tangent space of the section.
The orbit is nondegenerate, but its double cover is degenerate since `(DP)²` fixes every
vector tangent to the section at `p`. For `a ≠ 0`, no positive power of `exp a • DP` has the
eigenvalue `1`.

## Main results

* `TauCeti.exists_contMDiff_returnDerivative_add_smul_eq_exp_smul` constructs the smooth
  perturbation with compact support and computes the new linearized return maps.
* `TauCeti.exists_contMDiff_countable_setOf_hasEigenvalue_one_pow` gives the countable exceptional
  set for the covers of the closed orbit.
* `ContDiff.exists_contDiff_returnDerivative_add_smul_eq_exp_smul` and
  `ContDiff.exists_contDiff_countable_setOf_hasEigenvalue_one_pow` express the same results
  on a finite-dimensional real normed space using `ContDiff`, `HasCompactSupport` and
  `tsupport`.

## References

* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227, §2 (local perturbations of closed orbits in flow boxes).
* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §§3–4
  (the Kupka–Smale theorem).
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T₀ : ℝ} {u : E}

section Manifold

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

-- The middle third lies inside the chart and avoids the closed tail of the orbit.
private theorem middleThird_subset {γ : ℝ → M} {σ : ℝ} (hσ : 0 < σ)
    (hR : IsClosed (γ '' Icc σ T₀))
    (hne : ∀ ⦃s t : ℝ⦄, 0 < s → s < t → t ≤ T₀ → γ s ≠ γ t)
    {n : ℕ∞ω} {φ : PartialDiffeomorph I 𝓘(ℝ, E) M E n} {N : Set M}
    (hseg : ∀ s ∈ Icc 0 σ, s • u ∈ φ.target ∩ φ.symm ⁻¹' interior N)
    (haxis : ∀ s ∈ Icc 0 σ, γ s = φ.symm (s • u)) :
    (fun s : ℝ ↦ s • u) '' Icc (σ / 3) (2 * σ / 3) ⊆
      φ.target ∩ interior (φ.symm ⁻¹' (N \ γ '' Icc σ T₀)) := by
  rintro _ ⟨s, hs, rfl⟩
  have hsσ : s ∈ Icc 0 σ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨hφ, hN⟩ := hseg s hsσ
  refine ⟨hφ, mem_interior_iff_mem_nhds.2 ?_⟩
  apply (φ.symm.contMDiffOn.continuousOn.continuousAt (φ.open_target.mem_nhds hφ)).preimage_mem_nhds
  refine inter_mem (mem_interior_iff_mem_nhds.1 hN) (hR.isOpen_compl.mem_nhds ?_)
  rintro ⟨t, ht, hts⟩
  rw [← haxis s hsσ] at hts
  exact hne (by linarith [hs.1]) (by linarith [hs.2, ht.1]) ht.2 hts.symm

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [IsManifold I ∞ M]

/-- **The flow-box dilation of a closed orbit on a manifold.** Let `v` be a `C¹` vector field on a
finite-dimensional smooth boundaryless manifold, smooth near `p`, with a closed orbit through `p` of
least period `T₀ > 0`. For every neighbourhood `N` of `p` there is a smooth vector field `W`,
vanishing outside a compact subset of `N` and along the orbit, such that for every `a` the closed
orbit of `v` through `p` is a closed orbit of `v + a • W` of the same period, and the linearized
return map of every section `{g = g p}` transverse to `v` is multiplied by `exp a`. -/
theorem exists_contMDiff_returnDerivative_add_smul_eq_exp_smul {v : (x : M) → TangentSpace I x}
    {p : M} (hv : CMDiff 1 (T% v)) {U : Set M}
    (hvU : ContMDiffOn I I.tangent ∞ (T% v) U) (hU : U ∈ 𝓝 p)
    (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p)
    (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ W : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x⟩ : TangentBundle I M)) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧ (∀ t ∈ Icc 0 T₀, W (flowOf v t p) = 0) ∧
      ∀ a : ℝ, (T₀, p) ∈ flowDomain (v + a • W) ∧ flowOf (v + a • W) T₀ p = p ∧
        ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g p → mvfderiv I g p (v p) ≠ 0 →
          returnDerivative (v + a • W) g T₀ p = Real.exp a • returnDerivative v g T₀ p := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hn : ((⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨φ, u, ℓ, r, σ, hpφ, hφp, hℓ, hφv, hrO, hσ, hσT, hball, hv_axis, hv_deriv⟩ :=
    exists_partialDiffeomorph_axis (m := ⊤) (n := ∞) le_top (by simp)
      BoundarylessManifold.isInteriorPoint hvU hU
      (hv.contMDiffAt.apply_ne_zero_of_forall_flowOf_ne hT₀ hmin) hT₀ hN
  obtain ⟨hvσ, hvσ_eq⟩ := hv_axis σ ⟨hσ.le, le_rfl⟩
  obtain ⟨Ψ, hΨ, hΨ₀, hΨ₁, -, Z, hZ, hZout, hZaxis, hZa⟩ :=
    exists_contDiff_hasFDerivAt_flowOf_add_smul hℓ (s₀ := σ / 3) (s₁ := 2 * σ / 3) (by linarith)
  obtain ⟨χ, hχ, -, hχ1, -, -, W, hW, hWφ, hWzero, K, hKU, hK, hWK⟩ :=
    φ.exists_contMDiff_cutoff_transplant (m := ⊤) (by simp)
      (isCompact_Icc.image (continuous_id.smul (continuous_const (y := u))))
      (middleThird_subset hσ
        (isCompact_Icc.image (continuous_flowOf_of_flowOf_eq hv hP hp hT₀.ne')).isClosed
        (fun _ _ ↦ flowOf_ne_flowOf_of_lt hv hmin) (fun s hs ↦ hrO (hball s hs))
        (fun s hs ↦ (hv_axis s hs).2)) hZ.contDiffOn
  have hKN : K ⊆ N \ (fun t ↦ flowOf v t p) '' Icc σ T₀ :=
    hKU.trans (image_preimage_subset _ _)
  have htail (t : ℝ) (ht : t ∈ Icc σ T₀) : flowOf v t p ∉ K :=
    fun h ↦ (hKN h).2 ⟨t, ht, rfl⟩
  refine ⟨W, hW, ⟨K, hKN.trans sdiff_subset, hK, hWK⟩, fun t ht ↦ ?_, fun a ↦ ?_⟩
  · rcases le_or_gt t σ with h | h
    · rw [(hv_axis t ⟨ht.1, h⟩).2]
      exact hWzero _ (hrO (hball t ⟨ht.1, h⟩)).1 (hZaxis t)
    · exact hWK _ (htail t ⟨h.le, ht.2⟩)
  -- In `φ` the perturbed field follows the axis and dilates transverse directions by `exp a`.
  obtain ⟨hF, hF_axis, hF_deriv⟩ :=
    hasFDerivAt_flowOf_add_smul_cutoff hℓ (hΨ.differentiable (by simp)) a
      (by rw [hΨ₁ σ (by linarith), hΨ₀ 0 (by positivity), sub_zero]) (hZ.of_le (by simp))
      hZout (fun z ↦ (congrFun (hZa a).1 z).symm) (hχ.of_le (by simp)) (fun s hs ↦ hχ1 ⟨s, hs, rfl⟩)
  have hw : CMDiff 1 (T% (v + a • W)) := hv.add_section (hW.const_smul_section.of_le (by simp))
  obtain ⟨hw_axis, hw_deriv⟩ := flowOf_eq_symm_smul_of_axis hn φ hpφ hφp (w := v + a • W)
    hF.contMDiffOn (fun y hy ↦ by
      rw [Pi.add_apply, Pi.smul_apply, map_add, map_smul, hφv y hy, hWφ y hy]
      -- The tangent spaces of `E` are definitionally `E`, so the sums agree by `rfl`.
      rfl) (σ := σ) (by rw [uIcc_of_le hσ.le]; exact fun t ht ↦ (hrO (hball t ht)).1)
    (fun t _ ↦ hF_axis t) hF_deriv
  let A : TangentSpace I p →L[ℝ] E := mfderiv I 𝓘(ℝ, E) φ p
  have hA : A.IsInvertible := φ.isInvertible_mfderiv hn hpφ
  -- The tangent space of `E` at `φ p` is definitionally `E`, so `hφv p hpφ` gives `A (v p) = u`.
  have hAu : A.inverse u = v p := hA.inverse_apply_eq.mpr (hφv p hpφ).symm
  simpa only [add_sub_cancel] using returnDerivative_eq_smul_of_eqOn_compl hv hP hp
    hvσ hw (hw_axis σ right_mem_uIcc).1 ((hw_axis σ right_mem_uIcc).2.trans hvσ_eq.symm)
    (fun ξ ↦ Submodule.mem_span_singleton.2 ⟨_, by
      rw [← hAu]
      exact (hA.inverse_dilation_apply_sub_smul ℓ u (Real.exp a) ξ).symm⟩)
    (fun ξ ↦ (hw_deriv ξ).trans
      ((congrArg _ (hA.self_apply_inverse _).symm).trans (hv_deriv _).symm)) hK.isClosed
    (fun x hx ↦ (by simp [hWK x hx] : (v + a • W) x = v x))
    fun t ht ↦ htail t (by rwa [uIcc_of_le hσT.le] at ht)

/-- **Every cover of a closed orbit on a manifold becomes nondegenerate under a flow-box
dilation.** Let `v` be a `C¹` field on a finite-dimensional smooth boundaryless manifold, smooth
near `p`, with a closed orbit through `p` of least period `T₀ > 0`. For every
neighbourhood `N` of `p` there is a smooth vector field `W`, vanishing outside a compact subset of
`N` and along the orbit, such that the closed orbit of `v` through `p` is a closed orbit of every
`v + a • W` of the same period and, for every section `{g = g p}` transverse to `v`, only countably
many `a` give a positive power of the linearized return map of `v + a • W` the eigenvalue `1`.
Since the linearized return map at time `m * T₀` is the `m`-th power of the one at time `T₀`
(`TauCeti.returnDerivative_natCast_mul`), for all other `a` the closed orbit and all its covers are
nondegenerate. -/
theorem exists_contMDiff_countable_setOf_hasEigenvalue_one_pow {v : (x : M) → TangentSpace I x}
    {p : M} (hv : CMDiff 1 (T% v)) {U : Set M}
    (hvU : ContMDiffOn I I.tangent ∞ (T% v) U) (hU : U ∈ 𝓝 p)
    (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p)
    (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ W : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x⟩ : TangentBundle I M)) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧ (∀ t ∈ Icc 0 T₀, W (flowOf v t p) = 0) ∧
      (∀ a : ℝ, (T₀, p) ∈ flowDomain (v + a • W) ∧ flowOf (v + a • W) T₀ p = p) ∧
      ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g p → mvfderiv I g p (v p) ≠ 0 →
        {a : ℝ | ∃ m ≠ 0, (returnDerivative (v + a • W) g T₀ p ^ m).HasEigenvalue 1}.Countable := by
  obtain ⟨W, hW, hWK, hWorb, hWa⟩ :=
    exists_contMDiff_returnDerivative_add_smul_eq_exp_smul hv hvU hU hT₀ hP hp hmin hN
  refine ⟨W, hW, hWK, hWorb, fun a ↦ ⟨(hWa a).1, (hWa a).2.1⟩, fun g hg hgv ↦ ?_⟩
  exact Module.End.countable_setOf_exists_hasEigenvalue_one_pow_of_eq_smul _
    Real.exp_injective fun a ↦ (hWa a).2.2 g hg hgv

end Manifold

variable [FiniteDimensional ℝ E] {v : E → E} {p : E} {U : Set E}

/-- **Flow-box dilation in a finite-dimensional real normed space.** A `C¹` field smooth near a
point `p` of a closed orbit of least period `T₀` admits a smooth perturbation supported in any
prescribed neighbourhood of `p`. It vanishes on the orbit and multiplies every linearized
return map by `exp a`. -/
theorem _root_.ContDiff.exists_contDiff_returnDerivative_add_smul_eq_exp_smul
    (hv : ContDiff ℝ 1 v) (hvU : ContDiffOn ℝ ∞ v U) (hU : U ∈ 𝓝 p)
    (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain (I := 𝓘(ℝ, E)) v)
    (hp : flowOf (I := 𝓘(ℝ, E)) v T₀ p = p)
    (hmin : ∀ t ∈ Ioo 0 T₀, flowOf (I := 𝓘(ℝ, E)) v t p ≠ p) {N : Set E} (hN : N ∈ 𝓝 p) :
    ∃ W : E → E, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ tsupport W ⊆ N ∧
      (∀ t ∈ Icc 0 T₀, W (flowOf (I := 𝓘(ℝ, E)) v t p) = 0) ∧
      ∀ a : ℝ, (T₀, p) ∈ flowDomain (I := 𝓘(ℝ, E)) (v + a • W) ∧
        flowOf (I := 𝓘(ℝ, E)) (v + a • W) T₀ p = p ∧
        ∀ g : E → ℝ, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 g p → mvfderiv 𝓘(ℝ, E) g p (v p) ≠ 0 →
          returnDerivative (I := 𝓘(ℝ, E)) (v + a • W) g T₀ p =
            Real.exp a • returnDerivative (I := 𝓘(ℝ, E)) v g T₀ p := by
  obtain ⟨W, hW, ⟨K, hKN, hK, hWK⟩, hWorb, hWa⟩ :=
    exists_contMDiff_returnDerivative_add_smul_eq_exp_smul (I := 𝓘(ℝ, E)) (v := v)
      (contMDiff_vectorSpace_iff_contDiff.2 hv) (contMDiffOn_vectorSpace_iff_contDiffOn.2 hvU)
      hU hT₀ hP hp hmin hN
  have hsub : tsupport (W : E → E) ⊆ K :=
    hK.isClosed.tsupport_subset_iff.2 hWK
  exact ⟨W, contMDiff_vectorSpace_iff_contDiff.1 hW,
    hK.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hKN, hWorb, hWa⟩

/-- **Nondegeneracy of all covers in a finite-dimensional real normed space.** A `C¹` field
smooth near `p` with a closed orbit of least period `T₀` admits a smooth compactly supported
perturbation near `p` that preserves the orbit. For each transverse section only countably many
parameters give a positive power of the return derivative with eigenvalue one. -/
theorem _root_.ContDiff.exists_contDiff_countable_setOf_hasEigenvalue_one_pow
    (hv : ContDiff ℝ 1 v) (hvU : ContDiffOn ℝ ∞ v U) (hU : U ∈ 𝓝 p)
    (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain (I := 𝓘(ℝ, E)) v)
    (hp : flowOf (I := 𝓘(ℝ, E)) v T₀ p = p)
    (hmin : ∀ t ∈ Ioo 0 T₀, flowOf (I := 𝓘(ℝ, E)) v t p ≠ p) {N : Set E} (hN : N ∈ 𝓝 p) :
    ∃ W : E → E, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ tsupport W ⊆ N ∧
      (∀ t ∈ Icc 0 T₀, W (flowOf (I := 𝓘(ℝ, E)) v t p) = 0) ∧
      (∀ a : ℝ, (T₀, p) ∈ flowDomain (I := 𝓘(ℝ, E)) (v + a • W) ∧
        flowOf (I := 𝓘(ℝ, E)) (v + a • W) T₀ p = p) ∧
      ∀ g : E → ℝ, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 g p → mvfderiv 𝓘(ℝ, E) g p (v p) ≠ 0 →
        {a : ℝ | ∃ m ≠ 0,
          (returnDerivative (I := 𝓘(ℝ, E)) (v + a • W) g T₀ p ^ m).HasEigenvalue 1}.Countable := by
  obtain ⟨W, hW, hWc, hWN, hWorb, hWa⟩ :=
    hv.exists_contDiff_returnDerivative_add_smul_eq_exp_smul hvU hU hT₀ hP hp hmin hN
  refine ⟨W, hW, hWc, hWN, hWorb, fun a ↦ ⟨(hWa a).1, (hWa a).2.1⟩, fun g hg hgv ↦ ?_⟩
  exact Module.End.countable_setOf_exists_hasEigenvalue_one_pow_of_eq_smul _
    Real.exp_injective fun a ↦ (hWa a).2.2 g hg hgv

end TauCeti
