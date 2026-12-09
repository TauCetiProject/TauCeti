/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearIsometry.SpectralMeasure
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# The pure point and continuous parts of a linear isometry

Let `U` be a linear isometry of an inner product space `H` over `𝕜 = ℝ` or `ℂ`. Its
*pure point subspace* `H_pp` (`LinearIsometry.purePointSubspace`) is the closed linear span of
its eigenvectors. Every eigenvalue of `U` lies on the unit circle
(`LinearIsometry.norm_eq_one_of_hasEigenvalue`), and eigenvectors for distinct eigenvalues are
orthogonal (`LinearIsometry.orthogonalFamily_eigenspaces`).
Both `H_pp` and its orthogonal complement `H_c = H_ppᗮ`, the *continuous subspace*, are invariant
under `U`, so on a Hilbert space `H = H_pp ⊕ H_c` splits `U` into a part with an orthogonal
family of eigenvectors spanning a dense subspace and a part with no eigenvectors at all.

When `H` is complex, the two parts are read off the spectral measures `σ_f` of `U`
(`LinearIsometry.spectralMeasure`).

* `σ_f` is carried by a countable set for every `f ∈ H_pp`
  (`LinearIsometry.exists_countable_spectralMeasure_compl_eq_zero`): on a finite sum of
  eigenvectors it is carried by the finitely many eigenvalues, and the bound
  `σ_(f + g) ≤ 2 (σ_f + σ_g)` (`LinearIsometry.spectralMeasure_add_le`) passes this to limits.
* On a Hilbert space, `σ_f` gives zero mass to every point exactly when `f ∈ H_c`
  (`LinearIsometry.nullSingletonClass_spectralMeasure_iff`), since the mass of `σ_f` at a point of
  the circle is the squared norm of the projection of `f` onto the corresponding eigenspace.
* The spectral measures of the two components of `f` add up to `σ_f`, so they are the atomic part
  and the diffuse part of `σ_f` (`LinearIsometry.atomicPart_spectralMeasure`,
  `LinearIsometry.diffusePart_spectralMeasure`). In particular `f ∈ H_pp` exactly when `σ_f` is
  carried by a countable set (`LinearIsometry.mem_purePointSubspace_iff`).

For the Koopman isometry of a measure-preserving map these are the decomposition of `L²` into the
closed span of the eigenfunctions and its complement, and the characterization of the
complement by atomless spectral measures, through which weak mixing is read off the spectrum.

## References

* O. Sarig, *Lecture notes on ergodic theory* (2023), §3.2, for the spectral measures of the
  Koopman operator and the decomposition into pure point and continuous parts.
-/

public section

open ComplexConjugate Filter MeasureTheory Measure Module.End Set Topology
open scoped ENNReal InnerProductSpace

namespace LinearIsometry

variable {H : Type*} [NormedAddCommGroup H]

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 H] (U : H →ₗᵢ[𝕜] H) {f : H}

/-- The eigenvalue `c` of a nonzero vector of an eigenspace of a linear isometry lies on the unit
circle, so `conj c * c = 1`. -/
private theorem conj_mul_self_eq_one_of_mem_eigenspace {c : 𝕜} {v : H}
    (hv : v ∈ eigenspace U.toLinearMap c) (hv0 : v ≠ 0) : conj c * c = 1 := by
  rw [RCLike.conj_mul,
    U.norm_eq_one_of_hasEigenvalue (hasEigenvalue_of_hasEigenvector ⟨hv, hv0⟩)]
  simp

/-- For a vector `v` in the eigenspace of `U` for `c` and any `w`,
`conj c * ⟪v, U w⟫ = ⟪v, w⟫`. -/
theorem conj_mul_inner_apply_of_mem_eigenspace {c : 𝕜} {v : H}
    (hv : v ∈ eigenspace U.toLinearMap c) (w : H) : conj c * ⟪v, U w⟫_𝕜 = ⟪v, w⟫_𝕜 := by
  rw [← U.inner_map_map v w, ← coe_toLinearMap, mem_eigenspace_iff.1 hv, inner_smul_left]

/-- **Eigenvectors of a linear isometry for distinct eigenvalues are orthogonal.** -/
theorem orthogonalFamily_eigenspaces :
    OrthogonalFamily 𝕜 (fun c : 𝕜 ↦ eigenspace U.toLinearMap c)
      (fun c ↦ (eigenspace U.toLinearMap c).subtypeₗᵢ) := by
  rintro a c hac ⟨v, hv⟩ ⟨w, hw⟩
  simp only [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype]
  by_contra h
  have hv0 : v ≠ 0 := by rintro rfl; simp at h
  have ha := U.conj_mul_self_eq_one_of_mem_eigenspace hv hv0
  have key := U.conj_mul_inner_apply_of_mem_eigenspace hv w
  rw [← coe_toLinearMap, mem_eigenspace_iff.1 hw, inner_smul_right, ← mul_assoc] at key
  have hca : conj a * c = conj a * a := ((mul_eq_right₀ h).1 key).trans ha.symm
  exact hac (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one ha) hca).symm

/-- The **pure point subspace** of a linear isometry `U`: the closed linear span of the
eigenvectors of `U`. Its orthogonal complement is the continuous subspace, of the vectors whose
spectral measures have no atoms (`LinearIsometry.nullSingletonClass_spectralMeasure_iff`). -/
def purePointSubspace : Submodule 𝕜 H :=
  (⨆ c : 𝕜, eigenspace U.toLinearMap c).topologicalClosure

theorem purePointSubspace_def :
    U.purePointSubspace = (⨆ c : 𝕜, eigenspace U.toLinearMap c).topologicalClosure := (rfl)

theorem isClosed_purePointSubspace : IsClosed (U.purePointSubspace : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- Every eigenspace of `U` lies in the pure point subspace. -/
theorem eigenspace_le_purePointSubspace (c : 𝕜) :
    eigenspace U.toLinearMap c ≤ U.purePointSubspace :=
  (le_iSup (fun c ↦ eigenspace U.toLinearMap c) c).trans (Submodule.le_topologicalClosure _)

/-- The pure point subspace is the smallest closed subspace containing every eigenspace. -/
theorem purePointSubspace_le_iff {K : Submodule 𝕜 H} (hK : IsClosed (K : Set H)) :
    U.purePointSubspace ≤ K ↔ ∀ c : 𝕜, eigenspace U.toLinearMap c ≤ K :=
  ⟨fun h c ↦ (U.eigenspace_le_purePointSubspace c).trans h,
    fun h ↦ Submodule.topologicalClosure_minimal _ (iSup_le h) hK⟩

/-- The pure point subspace is the whole space exactly when the eigenvectors of `U` span a dense
subspace. -/
theorem purePointSubspace_eq_top_iff :
    U.purePointSubspace = ⊤ ↔
      Dense ((⨆ c : 𝕜, eigenspace U.toLinearMap c : Submodule 𝕜 H) : Set H) :=
  (Submodule.dense_iff_topologicalClosure_eq_top).symm

/-- A vector is orthogonal to the pure point subspace exactly when it is orthogonal to every
eigenvector. -/
theorem mem_orthogonal_purePointSubspace_iff :
    f ∈ U.purePointSubspaceᗮ ↔ ∀ c : 𝕜, f ∈ (eigenspace U.toLinearMap c)ᗮ := by
  rw [purePointSubspace, Submodule.orthogonal_closure, ← Submodule.iInf_orthogonal,
    Submodule.mem_iInf]

/-- The pure point subspace is invariant under `U`. -/
theorem apply_mem_purePointSubspace (hf : f ∈ U.purePointSubspace) : U f ∈ U.purePointSubspace := by
  have hle : ⨆ c : 𝕜, eigenspace U.toLinearMap c ≤
      (U.purePointSubspace.comap U.toLinearMap) := iSup_le fun c v hv ↦ by
    rw [Submodule.mem_comap, mem_eigenspace_iff.1 hv]
    exact Submodule.smul_mem _ _ (U.eigenspace_le_purePointSubspace c hv)
  exact Submodule.topologicalClosure_minimal _ hle
    (U.isClosed_purePointSubspace.preimage U.continuous) hf

/-- The orthogonal complement of the pure point subspace is invariant under `U`. -/
theorem apply_mem_orthogonal_purePointSubspace (hf : f ∈ U.purePointSubspaceᗮ) :
    U f ∈ U.purePointSubspaceᗮ := by
  rw [mem_orthogonal_purePointSubspace_iff] at hf ⊢
  intro c v hv
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have h := U.conj_mul_inner_apply_of_mem_eigenspace hv f
  rw [hf _ v hv] at h
  exact (mul_eq_zero.1 h).resolve_left
    (left_ne_zero_of_mul_eq_one (U.conj_mul_self_eq_one_of_mem_eigenspace hv hv0))

/-- The pure point subspace is invariant under the powers of `U`. -/
theorem pow_apply_mem_purePointSubspace (hf : f ∈ U.purePointSubspace) (n : ℕ) :
    (U ^ n) f ∈ U.purePointSubspace := by
  induction n with
  | zero => simpa
  | succ n ih => simpa [pow_succ', mul_def] using U.apply_mem_purePointSubspace ih

/-- The orthogonal complement of the pure point subspace is invariant under the powers of `U`. -/
theorem pow_apply_mem_orthogonal_purePointSubspace (hf : f ∈ U.purePointSubspaceᗮ) (n : ℕ) :
    (U ^ n) f ∈ U.purePointSubspaceᗮ := by
  induction n with
  | zero => simpa
  | succ n ih => simpa [pow_succ', mul_def] using U.apply_mem_orthogonal_purePointSubspace ih

instance [CompleteSpace H] : U.purePointSubspace.HasOrthogonalProjection :=
  have := U.isClosed_purePointSubspace.completeSpace_coe
  inferInstance

end RCLike

section Complex

variable [InnerProductSpace ℂ H] (U : H →ₗᵢ[ℂ] H) {f g : H}

/-- A nonzero vector of an eigenspace of a linear isometry has an eigenvalue on the unit circle. -/
private theorem exists_circle_eq_of_mem_eigenspace {c : ℂ} {v : H}
    (hv : v ∈ eigenspace U.toLinearMap c) (hv0 : v ≠ 0) : ∃ a : Circle, (a : ℂ) = c :=
  ⟨⟨c, mem_sphere_zero_iff_norm.2 <|
    U.norm_eq_one_of_hasEigenvalue (hasEigenvalue_of_hasEigenvector ⟨hv, hv0⟩)⟩, rfl⟩

/-- The spectral measure of a vector in the span of the eigenvectors of `U` is carried by a
countable set. -/
private theorem exists_countable_spectralMeasure_compl_eq_zero_of_mem_iSup
    (hf : f ∈ ⨆ c : ℂ, eigenspace U.toLinearMap c) :
    ∃ S : Set Circle, S.Countable ∧ U.spectralMeasure f Sᶜ = 0 := by
  induction hf using Submodule.iSup_induction' with
  | mem c v hv =>
    rcases eq_or_ne v 0 with rfl | hv0
    · exact ⟨∅, countable_empty, by simp⟩
    obtain ⟨a, rfl⟩ := U.exists_circle_eq_of_mem_eigenspace hv hv0
    refine ⟨{a}, countable_singleton a, ?_⟩
    rw [U.spectralMeasure_eq_smul_dirac v (mem_eigenspace_iff.1 hv)]
    simp
  | zero => exact ⟨∅, countable_empty, by simp⟩
  | add g₁ g₂ _ _ h₁ h₂ =>
    obtain ⟨S₁, hS₁, h₁⟩ := h₁
    obtain ⟨S₂, hS₂, h₂⟩ := h₂
    refine ⟨S₁ ∪ S₂, hS₁.union hS₂,
      nonpos_iff_eq_zero.1 ((U.spectralMeasure_add_le g₁ g₂ _).trans ?_)⟩
    simp [measure_mono_null inter_subset_left h₁,
      measure_mono_null inter_subset_right h₂]

/-- **Spectral measures on the pure point subspace are carried by countable sets.** For `f` in
the closed span of the eigenvectors of `U`, the spectral measure `σ_f` vanishes off a countable
subset of the circle. -/
theorem exists_countable_spectralMeasure_compl_eq_zero (hf : f ∈ U.purePointSubspace) :
    ∃ S : Set Circle, S.Countable ∧ U.spectralMeasure f Sᶜ = 0 := by
  rw [← SetLike.mem_coe, purePointSubspace, Submodule.topologicalClosure_coe] at hf
  obtain ⟨g, hg, hgf⟩ := mem_closure_iff_seq_limit.1 hf
  choose S hS hgS using
    fun k ↦ U.exists_countable_spectralMeasure_compl_eq_zero_of_mem_iSup (hg k)
  refine ⟨⋃ k, S k, countable_iUnion hS, nonpos_iff_eq_zero.1 ?_⟩
  -- Writing `f = g k + (f - g k)`, the mass of `σ_f` off `⋃ k, S k` is at most `2 ‖f - g k‖²`.
  have hle (k : ℕ) : U.spectralMeasure f (⋃ k, S k)ᶜ ≤ 2 * ‖f - g k‖ₑ ^ 2 := by
    have hk : U.spectralMeasure (g k) (⋃ k, S k)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.2 (subset_iUnion S k)) (hgS k)
    calc U.spectralMeasure f (⋃ k, S k)ᶜ
        = U.spectralMeasure (g k + (f - g k)) (⋃ k, S k)ᶜ := by rw [add_sub_cancel]
      _ ≤ 2 * U.spectralMeasure (g k) (⋃ k, S k)ᶜ +
          2 * U.spectralMeasure (f - g k) (⋃ k, S k)ᶜ := by
        simpa using U.spectralMeasure_add_le (g k) (f - g k) (⋃ k, S k)ᶜ
      _ ≤ 2 * ‖f - g k‖ₑ ^ 2 := by
        rw [hk, mul_zero, zero_add, ← spectralMeasure_univ U]
        gcongr
        exact subset_univ _
  have hcont : Continuous fun x : H ↦ 2 * ‖f - x‖ₑ ^ 2 :=
    ENNReal.continuous_const_mul (by simp) |>.comp <|
      (ENNReal.continuous_pow 2).comp (continuous_const.sub continuous_id).eNorm
  have ht : Tendsto (fun k ↦ 2 * ‖f - g k‖ₑ ^ 2) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hcont.tendsto f).comp hgf
  exact ge_of_tendsto' ht hle

/-- **The continuous subspace.** On a complex Hilbert space, the spectral measure of `f` gives
zero mass to every point of the circle exactly when `f` is orthogonal to every eigenvector of
`U`, that is, when `f` lies in the orthogonal complement of the pure point subspace. -/
theorem nullSingletonClass_spectralMeasure_iff [CompleteSpace H] :
    NullSingletonClass (U.spectralMeasure f) ↔ f ∈ U.purePointSubspaceᗮ := by
  rw [mem_orthogonal_purePointSubspace_iff]
  refine ⟨fun h c v hv ↦ ?_,
    fun h ↦ ⟨fun a ↦ (U.spectralMeasure_singleton_eq_zero_iff f a).2 (h a)⟩⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  obtain ⟨a, rfl⟩ := U.exists_circle_eq_of_mem_eigenspace hv hv0
  exact (U.spectralMeasure_singleton_eq_zero_iff f a).1 (measure_singleton a) v hv

/-- The spectral measure of the sum of a vector of the pure point subspace and a vector of its
orthogonal complement is the sum of their spectral measures. -/
theorem spectralMeasure_add_of_mem_purePointSubspace (hf : f ∈ U.purePointSubspace)
    (hg : g ∈ U.purePointSubspaceᗮ) :
    U.spectralMeasure (f + g) = U.spectralMeasure f + U.spectralMeasure g :=
  U.spectralMeasure_add_of_forall_inner_pow_apply_eq_zero f
    (fun n ↦ Submodule.inner_right_of_mem_orthogonal hf
      (U.pow_apply_mem_orthogonal_purePointSubspace hg n))
    (fun n ↦ Submodule.inner_left_of_mem_orthogonal (U.pow_apply_mem_purePointSubspace hf n) hg)

/-- The spectral measure of `f` is the sum of the spectral measures of the projections of `f` onto
the pure point subspace and onto its orthogonal complement. -/
private theorem spectralMeasure_eq_add_starProjection [CompleteSpace H] (f : H) :
    U.spectralMeasure f = U.spectralMeasure (U.purePointSubspace.starProjection f) +
      U.spectralMeasure (U.purePointSubspaceᗮ.starProjection f) := by
  conv_lhs => rw [← U.purePointSubspace.starProjection_add_starProjection_orthogonal f]
  exact U.spectralMeasure_add_of_mem_purePointSubspace
    (U.purePointSubspace.starProjection_apply_mem f)
    (U.purePointSubspaceᗮ.starProjection_apply_mem f)

/-- The spectral measures of the projections of `f` onto the pure point subspace and onto its
orthogonal complement are the atomic and the diffuse part of the spectral measure of `f`. -/
private theorem atomicPart_spectralMeasure_and_diffusePart_spectralMeasure [CompleteSpace H]
    (f : H) :
    atomicPart (U.spectralMeasure f) = U.spectralMeasure (U.purePointSubspace.starProjection f) ∧
      diffusePart (U.spectralMeasure f) =
        U.spectralMeasure (U.purePointSubspaceᗮ.starProjection f) := by
  obtain ⟨S, hS, hS0⟩ := U.exists_countable_spectralMeasure_compl_eq_zero
    (U.purePointSubspace.starProjection_apply_mem f)
  have := (U.nullSingletonClass_spectralMeasure_iff).2
    (U.purePointSubspaceᗮ.starProjection_apply_mem f)
  obtain ⟨h₁, h₂⟩ := eq_atomicPart_and_eq_diffusePart_of_eq_add hS hS0
    (U.spectralMeasure_eq_add_starProjection f)
  exact ⟨h₁.symm, h₂.symm⟩

/-- **The atomic part of a spectral measure.** On a complex Hilbert space, the atomic part of the
spectral measure of `f` is the spectral measure of the projection of `f` onto the pure point
subspace. -/
theorem atomicPart_spectralMeasure [CompleteSpace H] (f : H) :
    atomicPart (U.spectralMeasure f) =
      U.spectralMeasure (U.purePointSubspace.starProjection f) :=
  (U.atomicPart_spectralMeasure_and_diffusePart_spectralMeasure f).1

/-- **The diffuse part of a spectral measure.** On a complex Hilbert space, the diffuse part of
the spectral measure of `f` is the spectral measure of the projection of `f` onto the orthogonal
complement of the pure point subspace. -/
theorem diffusePart_spectralMeasure [CompleteSpace H] (f : H) :
    diffusePart (U.spectralMeasure f) =
      U.spectralMeasure (U.purePointSubspaceᗮ.starProjection f) :=
  (U.atomicPart_spectralMeasure_and_diffusePart_spectralMeasure f).2

/-- **The pure point subspace.** On a complex Hilbert space, `f` lies in the closed span of the
eigenvectors of `U` exactly when its spectral measure is carried by a countable subset of the
circle. -/
theorem mem_purePointSubspace_iff [CompleteSpace H] :
    f ∈ U.purePointSubspace ↔ ∃ S : Set Circle, S.Countable ∧ U.spectralMeasure f Sᶜ = 0 := by
  refine ⟨U.exists_countable_spectralMeasure_compl_eq_zero, fun ⟨S, hS, hS0⟩ ↦ ?_⟩
  -- The diffuse part of `σ_f` vanishes, so the projection of `f` onto `H_ppᗮ` has norm `0`.
  have h0 : U.spectralMeasure (U.purePointSubspaceᗮ.starProjection f) = 0 := by
    rw [← diffusePart_spectralMeasure,
      ← (eq_atomicPart_and_eq_diffusePart_of_eq_add hS hS0 (add_zero _).symm).2]
  have hnorm := U.spectralMeasure_univ (U.purePointSubspaceᗮ.starProjection f)
  rw [h0, FunLike.coe_zero, Pi.zero_apply, eq_comm, pow_eq_zero_iff two_ne_zero, eNorm_eq_zero,
    Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at hnorm
  exact hnorm

end Complex

end LinearIsometry
