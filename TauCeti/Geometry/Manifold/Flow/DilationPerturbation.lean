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
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Manifold.Flow.LeastPeriod
import TauCeti.Geometry.Manifold.Flow.RestPoint
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.VectorField.Chart.PartialDiffeomorph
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
for only countably many `a` (`TauCeti.exists_contMDiff_countable_setOf_hasEigenvalue_one_pow`). The
resonant case is included: for `DP = -1` the orbit itself is nondegenerate but its double cover is
not, while the rescalings `exp a • DP` with `a ≠ 0` have no power with the eigenvalue `1`.

## Main results

* `TauCeti.exists_contMDiff_returnDerivative_add_smul_eq_exp_smul` constructs the smooth
  perturbation with compact support and computes the new linearized return maps.
* `TauCeti.exists_contMDiff_countable_setOf_hasEigenvalue_one_pow` gives the countable exceptional
  set for the covers of the closed orbit.
* `TauCeti.exists_contDiff_returnDerivative_add_smul_eq_exp_smul` and
  `TauCeti.exists_contDiff_countable_setOf_hasEigenvalue_one_pow` express the same results
  on a normed space using `ContDiff`, `HasCompactSupport` and `tsupport`.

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

/-- **The cut-off dilation along the axis.** Suppose `u + a • Z` is the transverse dilation
field of the profile `s ↦ a * Ψ s` with `Ψ` differentiable and `Ψ σ - Ψ 0 = 1`. Suppose `Z` is `C¹`
and vanishes outside the slab `s₀ < ℓ z < s₁`, and let `χ` be a `C¹` cutoff equal to `1`
near `[s₀, s₁] • u`. Then `u + a • (χ • Z)` is `C¹`, keeps the axis as a trajectory for all
time, and its time-`σ` map has derivative `1 + (exp a - 1) • (1 - ℓ.smulRight u)` at `0`. -/
private theorem axis_add_smul_cutoff {ℓ : StrongDual ℝ E} (hℓ : ℓ u = 1)
    {Ψ : ℝ → ℝ} (hΨ : Differentiable ℝ Ψ) {s₀ s₁ σ : ℝ}
    (a : ℝ) (hstep : Ψ σ - Ψ 0 = 1) {Z : E → E}
    (hZ : ContDiff ℝ 1 Z) (hZout : ∀ z, ℓ z ∉ Ioo s₀ s₁ → Z z = 0)
    (hTDF : ∀ z : E, transverseDilationField u ℓ (fun s ↦ a * Ψ s) z = u + a • Z z)
    {χ : E → ℝ} (hχ : ContDiff ℝ 1 χ) (hχ1 : ∀ s ∈ Icc s₀ s₁, s • u ∈ interior (χ ⁻¹' {1})) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
        (fun z : E ↦ (⟨z, u + a • (χ z • Z z)⟩ : TangentBundle 𝓘(ℝ, E) E)) ∧
      (∀ t : ℝ, (t, (0 : E)) ∈ flowDomain (I := 𝓘(ℝ, E)) (fun z ↦ u + a • (χ z • Z z)) ∧
        flowOf (I := 𝓘(ℝ, E)) (fun z ↦ u + a • (χ z • Z z)) t 0 = t • u) ∧
      HasFDerivAt (flowOf (I := 𝓘(ℝ, E)) (fun z ↦ u + a • (χ z • Z z)) σ)
        (1 + (Real.exp a - 1) • (1 - ℓ.smulRight u)) 0 := by
  have hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun z : E ↦ (⟨z, u + a • (χ z • Z z)⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.2 (contDiff_const.add ((hχ.smul hZ).const_smul a))
  have haΨ : Differentiable ℝ fun s ↦ a * Ψ s :=
    hΨ.const_mul a
  -- The perturbed field is the dilation field of `s ↦ a * Ψ s` near the axis segment.
  set U₁ : Set E := interior (χ ⁻¹' {1}) ∪ ℓ ⁻¹' (Icc s₀ s₁)ᶜ
  have hwU : EqOn (fun z ↦ u + a • (χ z • Z z))
      (transverseDilationField u ℓ fun s ↦ a * Ψ s) U₁ := by
    intro z hz
    simp only [hTDF]
    rcases hz with hz | hz
    · rw [show χ z = 1 from interior_subset hz, one_smul]
    · simp only [hZout z fun h ↦ hz (Ioo_subset_Icc_self h), smul_zero]
  have hU₁ : IsOpen U₁ :=
    isOpen_interior.union (isClosed_Icc.preimage ℓ.continuous).isOpen_compl
  have hseg (τ : ℝ) : (0 + τ) • u ∈ U₁ := by
    rw [zero_add]
    by_cases h : τ ∈ Icc s₀ s₁
    · exact Or.inl (hχ1 τ h)
    · exact Or.inr (by simpa [hℓ] using h)
  refine ⟨hw, fun t ↦ ?_, ?_⟩
  · have h := flowOf_eq_transverseDilation_of_eqOn hℓ (fun _ _ ↦ haΨ _) hU₁ hwU
      (t := t) (z := (0 : ℝ) • u) fun τ _ ↦ by
        rw [transverseDilation_smul hℓ]
        exact hseg τ
    rw [transverseDilation_smul hℓ, zero_add, zero_smul] at h
    exact h
  · have h := hasFDerivAt_flowOf_of_eqOn_transverseDilationField hℓ (fun _ _ ↦ haΨ _) hU₁ hwU
      (t := σ) (fun τ _ ↦ hseg τ)
    rwa [zero_add, zero_smul, ← mul_sub, hstep, mul_one] at h

/-- If `R a = exp a • R₀` for every `a`, only countably many `a` give a positive power of `R a` the
eigenvalue `1`. -/
private theorem countable_setOf_hasEigenvalue_one_pow_of_eq_exp_smul {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {R : ℝ → Module.End ℝ V}
    (R₀ : Module.End ℝ V) (hR : ∀ a, R a = Real.exp a • R₀) :
    {a : ℝ | ∃ m ≠ 0, (R a ^ m).HasEigenvalue 1}.Countable :=
  ((Module.End.countable_setOf_exists_hasEigenvalue_one_pow_smul R₀).preimage
    Real.exp_injective).mono fun a ha ↦ by rwa [Set.mem_ofPred_eq, hR] at ha

/-- Conjugating the transverse dilation `1 + (c - 1) • (1 - ℓ.smulRight u)` by an isomorphism `A`
with `A x = u` gives a map acting as multiplication by `c` modulo the line `ℝ ∙ x`. -/
private theorem inverse_dilation_sub_smul_mem_span {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {A : X →L[ℝ] E} (hA : A.IsInvertible) {x : X} (hx : A x = u)
    (ℓ : StrongDual ℝ E) (c : ℝ) (ξ : X) :
    A.inverse ((1 + (c - 1) • (1 - ℓ.smulRight u)) (A ξ)) - c • ξ ∈ ℝ ∙ x := by
  refine Submodule.mem_span_singleton.2 ⟨(1 - c) * ℓ (A ξ), hA.injective ?_⟩
  rw [map_smul, hx, map_sub, map_smul, hA.self_apply_inverse]
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self]
  module

section Manifold

variable [FiniteDimensional ℝ E] {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- **The cut-off field transplanted to the manifold.** Let `φ` be a smooth partial diffeomorphism
whose target contains a ball `ball 0 r` mapped by `φ⁻¹` into `N`, and let `R` be a compact subset
of `M` avoided by `φ⁻¹ (s • u)` for `s ∈ [s₀, s₁]`, where `[s₀, s₁] • u` lies in the ball. For a
smooth field `Z` on `E` there are a smooth cutoff `χ`, equal to `1` near `[s₀, s₁] • u`, and a
smooth field `W` on `M`, carried by `φ` to `χ • Z` and vanishing outside a compact subset of `N`
which avoids `R`. -/
private theorem exists_contMDiff_cutoff_transplant [IsManifold I ∞ M]
    (φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) {N R : Set M} {r s₀ s₁ : ℝ}
    (hrN : ball (0 : E) r ⊆ φ.target ∩ φ.symm ⁻¹' N) (hR : IsCompact R)
    (hseg : ∀ s ∈ Icc s₀ s₁, s • u ∈ ball (0 : E) r ∧ φ.symm (s • u) ∉ R) {Z : E → E}
    (hZ : ContDiff ℝ ∞ Z) (hZaxis : ∀ s : ℝ, Z (s • u) = 0) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ s ∈ Icc s₀ s₁, s • u ∈ interior (χ ⁻¹' {1})) ∧
      ∃ W : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x⟩ : TangentBundle I M)) ∧
        (∀ y ∈ φ.source, mfderiv I 𝓘(ℝ, E) φ y (W y) = χ (φ y) • Z (φ y)) ∧
        (∀ s : ℝ, s • u ∈ φ.target → W (φ.symm (s • u)) = 0) ∧
        ∃ K ⊆ N, IsCompact K ∧ (∀ x ∉ K, W x = 0) ∧ ∀ x ∈ K, x ∉ R := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  set U : Set E := ball 0 r ∩ (φ.target ∩ φ.symm ⁻¹' Rᶜ)
  have hUo : IsOpen U := isOpen_ball.inter (φ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage
    φ.symm.open_source hR.isClosed.isOpen_compl)
  obtain ⟨χ, hχ, -, hχ1, hχc, hχU⟩ :=
    (isCompact_Icc.image (continuous_id.smul continuous_const)).exists_contDiff_cutoff hUo <| by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨(hseg s hs).1, (hrN (hseg s hs).1).1, (hseg s hs).2⟩
  set W₀ : E → E := fun z ↦ χ z • Z z
  have htsW₀ : tsupport W₀ ⊆ U := (tsupport_smul_subset_left χ Z).trans hχU
  have htsW₀' : tsupport W₀ ⊆ φ.target := htsW₀.trans fun z hz ↦ hz.2.1
  obtain ⟨W, hW, hWK, hWφ⟩ := φ.exists_contMDiff_mfderiv_apply_eq (m := ∞) (W₀ := W₀) (by simp)
    (hχ.smul hZ) hχc.smul_right htsW₀'
  refine ⟨χ, hχ, fun s hs ↦ hχ1 ⟨s, hs, rfl⟩, W, hW, hWφ, fun s hs ↦ ?_, φ.symm '' tsupport W₀,
    ?_, hχc.smul_right.isCompact.image_of_continuousOn
      (φ.symm.contMDiffOn.continuousOn.mono htsW₀'), hWK, ?_⟩
  · -- On the axis `W₀ = χ • Z` vanishes, and the differential of `φ` is injective.
    have hy : φ.symm (s • u) ∈ φ.source := φ.map_target hs
    refine (φ.isInvertible_mfderiv (by simp) hy).injective ?_
    rw [hWφ _ hy, map_zero, PartialDiffeomorph.symm_toPartialEquiv, φ.right_inv hs]
    simp only [W₀, hZaxis, smul_zero]
    -- The zero of `E` is the zero of the tangent space, which is definitionally `E`.
    rfl
  · rintro _ ⟨z, hz, rfl⟩
    exact (hrN (htsW₀ hz).1).2
  · rintro _ ⟨z, hz, rfl⟩
    exact (htsW₀ hz).2.2

variable [BoundarylessManifold I M] [IsManifold I ∞ M]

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
  -- Least period keeps the dilation segment disjoint from this compact tail.
  have hR : IsCompact ((fun t ↦ flowOf v t p) '' Icc σ T₀) :=
    isCompact_Icc.image (continuous_flowOf_of_flowOf_eq hv hP hp hT₀.ne')
  obtain ⟨χ, hχ, hχ1, W, hW, hWφ, hW_axis, K, hKN, hK, hWK, hKR⟩ :=
    exists_contMDiff_cutoff_transplant φ (N := interior N) (s₀ := σ / 3) (s₁ := 2 * σ / 3) hrO hR
      (fun s hs ↦ by
        have hsσ : s ∈ Icc 0 σ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        refine ⟨hball s hsσ, ?_⟩
        rintro ⟨t, ht, hts⟩
        rw [← (hv_axis s hsσ).2] at hts
        exact flowOf_ne_flowOf_of_lt hv hmin (by linarith [hs.1])
          (by linarith [hs.2, ht.1]) ht.2 hts.symm) hZ hZaxis
  have hW_orbit (t : ℝ) (ht : t ∈ Icc 0 T₀) : W (flowOf v t p) = 0 := by
    rcases le_or_gt t σ with h | h
    · rw [(hv_axis t ⟨ht.1, h⟩).2]
      exact hW_axis t (hrO (hball t ⟨ht.1, h⟩)).1
    · exact hWK _ fun hK' ↦ hKR _ hK' ⟨t, ⟨h.le, ht.2⟩, rfl⟩
  refine ⟨W, hW, ⟨K, hKN.trans interior_subset, hK, hWK⟩, hW_orbit, fun a ↦ ?_⟩
  -- In `φ` the perturbed field follows the axis and dilates transverse directions by `exp a`.
  obtain ⟨hF, hF_axis, hF_deriv⟩ := axis_add_smul_cutoff hℓ (hΨ.differentiable (by simp))
    a (by rw [hΨ₁ σ (by linarith), hΨ₀ 0 (by positivity), sub_zero]) (hZ.of_le (by simp))
    hZout (fun z ↦ (congrFun (hZa a).1 z).symm) (hχ.of_le (by simp)) hχ1
  have hw : CMDiff 1 (T% (v + a • W)) := hv.add_section (hW.const_smul_section.of_le (by simp))
  obtain ⟨hw_axis, hw_deriv⟩ := flowOf_eq_symm_smul_of_axis hn φ hpφ hφp (w := v + a • W)
    hF.contMDiffOn (fun y hy ↦ by
      rw [Pi.add_apply, Pi.smul_apply, map_add, map_smul, hφv y hy, hWφ y hy]
      -- The tangent spaces of `E` are definitionally `E`, so the sums agree by `rfl`.
      rfl) (σ := σ) (by rw [uIcc_of_le hσ.le]; exact fun t ht ↦ (hrO (hball t ht)).1)
    (fun t _ ↦ hF_axis t) hF_deriv
  let A : TangentSpace I p →L[ℝ] E := mfderiv I 𝓘(ℝ, E) φ p
  have hA : A.IsInvertible := φ.isInvertible_mfderiv hn hpφ
  simpa only [add_sub_cancel] using returnDerivative_eq_smul_of_eqOn_compl hv hP hp
    hvσ hw (hw_axis σ right_mem_uIcc).1 ((hw_axis σ right_mem_uIcc).2.trans hvσ_eq.symm)
    (inverse_dilation_sub_smul_mem_span hA (hφv p hpφ) ℓ (Real.exp a)) (fun ξ ↦ (hw_deriv ξ).trans
      ((congrArg _ (hA.self_apply_inverse _).symm).trans (hv_deriv _).symm)) hK.isClosed
    (fun x hx ↦ (by simp only [Pi.add_apply, Pi.smul_apply, hWK x hx, smul_zero, add_zero] :
      (v + a • W) x = v x))
    fun t ht hK' ↦ hKR _ hK' ⟨t, by rwa [uIcc_of_le hσT.le] at ht, rfl⟩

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
  exact countable_setOf_hasEigenvalue_one_pow_of_eq_exp_smul _ fun a ↦ (hWa a).2.2 g hg hgv

end Manifold


variable [FiniteDimensional ℝ E] {v : E → E} {p : E} {U : Set E}

/-- **Flow-box dilation in a normed space.** A `C¹` field smooth near a point `p` of a closed
orbit of least period `T₀` admits a smooth perturbation supported in any prescribed neighbourhood
of `p`. It vanishes on the orbit and multiplies every linearized return map by `exp a`. -/
theorem exists_contDiff_returnDerivative_add_smul_eq_exp_smul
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

/-- **Nondegeneracy of all covers in a normed space.** A `C¹` field smooth near `p` with
a closed orbit of least period `T₀` admits a smooth compactly supported perturbation near `p`
that preserves the orbit. For each transverse section only countably many parameters give a
positive power of the return derivative with eigenvalue one. -/
theorem exists_contDiff_countable_setOf_hasEigenvalue_one_pow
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
    exists_contDiff_returnDerivative_add_smul_eq_exp_smul hv hvU hU hT₀ hP hp hmin hN
  refine ⟨W, hW, hWc, hWN, hWorb, fun a ↦ ⟨(hWa a).1, (hWa a).2.1⟩, fun g hg hgv ↦ ?_⟩
  exact countable_setOf_hasEigenvalue_one_pow_of_eq_exp_smul _ fun a ↦ (hWa a).2.2 g hg hgv

end TauCeti
