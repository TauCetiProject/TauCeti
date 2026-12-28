/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Finite Parseval frames of sections

Let `V` be a `C^n` Riemannian vector bundle of finite rank over a finite-dimensional Hausdorff
manifold `M`, and `K` a compact subset of `M`. This file shows that there are finitely many
compactly supported `C^n` sections `sᵢ` of `V` forming a **Parseval frame** of every fibre over
`K`: `y = ∑ᵢ ⟪sᵢ(x), y⟫ sᵢ(x)` for all `x ∈ K` and `y ∈ V x`
(`IsCompact.exists_sum_inner_smul_apply_eq`).

The sections are `gⱼ eⱼₐ`, where the `eⱼₐ` are orthonormal frames near points `cⱼ`
(`TauCeti.exists_nhds_orthonormal_sections`) and the `gⱼ` are smooth functions with compact
supports in their domains such that `∑ⱼ gⱼ² = 1` on `K` (`IsCompact.exists_sum_sq_eq_one`). Then
`∑ⱼ ∑ₐ ⟪gⱼ eⱼₐ, y⟫ gⱼ eⱼₐ = ∑ⱼ gⱼ² y = y`.

Such a frame turns operators between sections of bundles into finite matrices of scalar operators:
every section `u` is the finite sum `∑ᵢ ⟪sᵢ, u⟫ sᵢ` over `K`. Unlike frames read off
trivializations, its coefficients are the pairings with the frame sections themselves, which is
what makes it compatible with adjoints.

A bundle whose fibres are complex vector spaces with real inner products then has, over a compact
set `K`, a finite Parseval frame for the complex pairings: finitely many compactly supported `C^n`
sections `s k` with `y = ∑ₖ ⟪s k x, y⟫_ℂ • s k x` for every vector `y` of every fibre over `K`,
where `⟪v, y⟫_ℂ = ⟪v, y⟫ - i ⟪v, i y⟫` is the complex-linear extension of `⟪v, ·⟫`. These are the
sections `2^{-1/2} sᵢ`, by `TauCeti.sum_extendRCLike_innerₗ_smul_eq`. Every section `u` supported
in `K` is then the finite sum `∑ₖ ⟪s k, u⟫_ℂ • s k` of the frame sections with `C^n` coefficients
(`ContMDiffSection.sum_complexInnerSection_smul_eq_of_tsupport_subset`); over a compact manifold,
taking `K` to be the whole manifold, this reduces operators between bundles to finitely many
operators on complex-valued functions. Likewise the cut-off frame coefficients of a section `r`
(`Bundle.Trivialization.cutoffFrameCoeff`) are, over `K`, finite combinations of the pairings
`⟪s k, r⟫_ℂ` with `C^n` coefficients
(`IsCompact.exists_cutoffFrameCoeff_apply_eq_sum_mul_complexInnerSection`).

## Main results

* `IsCompact.exists_sum_inner_smul_apply_eq`: finite Parseval frames of sections over a compact
  set.
* `IsCompact.exists_sum_extendRCLike_innerₗ_smul_eq`: finite Parseval frames for the complex
  pairings over a compact set.
* `IsCompact.exists_cutoffFrameCoeff_apply_eq_sum_mul_complexInnerSection`: over a compact set, a
  cut-off frame coefficient is a finite combination of pairings with compactly supported sections.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold RealInnerProductSpace

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffVectorBundle n F V I] [IsContMDiffRiemannianBundle I n F V]

/-- **Finite Parseval frames of sections.** Let `V` be a `C^n` Riemannian vector bundle of finite
rank over a finite-dimensional Hausdorff manifold, and `K` a compact subset of the base. There are
finitely many compactly supported `C^n` sections `sᵢ` of `V` such that
`y = ∑ᵢ ⟪sᵢ(x), y⟫ sᵢ(x)` for every `x ∈ K` and every `y ∈ V x`. -/
theorem IsCompact.exists_sum_inner_smul_apply_eq {K : Set M} (hK : IsCompact K) :
    ∃ (N : ℕ) (s : Fin N → Cₛ^n⟮I; F, V⟯), (∀ i, IsCompact (s i).tsupport) ∧
      ∀ x ∈ K, ∀ y : V x, ∑ i, ⟪s i x, y⟫ • s i x = y := by
  choose U hU _ e he using fun x : M ↦
    TauCeti.exists_nhds_orthonormal_sections (I := I) (n := n) (F := F) (V := V) x
  obtain ⟨ι, _, c, g, hg, hg1⟩ := hK.exists_sum_sq_eq_one I (U := U) fun x _ ↦ hU x
  -- The cut-off frames `gⱼ eⱼₐ`, indexed by `ι × Fin (finrank ℝ F)` and then by `Fin N`.
  set g' : ι → C^n⟮I, M; ℝ⟯ := fun j ↦ ⟨g j, (g j).contMDiff.of_le ENat.LEInfty.out⟩
  set t : ι × Fin (Module.finrank ℝ F) → Cₛ^n⟮I; F, V⟯ := fun p ↦ g' p.1 • e (c p.1) p.2
  set σ := Fintype.equivFin (ι × Fin (Module.finrank ℝ F))
  refine ⟨_, t ∘ σ.symm, fun i ↦ ?_, fun x hx y ↦ ?_⟩
  · exact (hg (σ.symm i).1).1.of_isClosed_subset (ContMDiffSection.isClosed_tsupport _)
      ((ContMDiffSection.tsupport_smul_function_subset _ _).trans inter_subset_left)
  -- Each `j` contributes `gⱼ(x)² y`: where `gⱼ(x) ≠ 0`, `x` lies in the domain of the orthonormal
  -- frame `eⱼ`.
  have key (j : ι) : ∑ a, ⟪t (j, a) x, y⟫ • t (j, a) x = (g j x ^ 2) • y := by
    by_cases hj : g j x = 0
    · refine (Finset.sum_eq_zero fun a _ ↦ ?_).trans (by simp [hj])
      rw [ContMDiffSection.smul_apply]
      simp [g', hj]
    obtain ⟨hon, hsp⟩ := he (c j) x ((hg j).2 (subset_tsupport _ hj))
    conv_rhs => rw [← (OrthonormalBasis.mk hon hsp).sum_repr' y, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ContMDiffSection.smul_apply]
    simp only [g', ContMDiffMap.coeFn_mk, inner_smul_left, OrthonormalBasis.coe_mk,
      RCLike.conj_to_real, smul_smul]
    congr 1
    ring
  simp only [Function.comp_apply]
  rw [σ.symm.sum_comp (fun p ↦ ⟪t p x, y⟫ • t p x), Fintype.sum_prod_type,
    Finset.sum_congr rfl fun j _ ↦ key j, ← Finset.sum_smul, hg1 x hx, one_smul]

end Real

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffVectorBundle n F V I] [IsContMDiffRiemannianBundle I n F V]

/-- **Finite Parseval frames for the complex pairings over a compact set.** Let `V` be a `C^n`
vector bundle of finite rank over a finite-dimensional Hausdorff manifold `M`, whose fibres are
complex vector spaces and carry real inner products forming a `C^n` Riemannian bundle, and let `K`
be a compact subset of `M`. There are finitely many compactly supported `C^n` sections `s k` of `V`
such that every vector `y` of every fibre `V x` over `K` is

`y = ∑ₖ ⟪s k x, y⟫_ℂ • s k x`,

for the complex-linear extensions `⟪v, y⟫_ℂ = ⟪v, y⟫ - i ⟪v, i y⟫` of `⟪v, ·⟫`. -/
theorem IsCompact.exists_sum_extendRCLike_innerₗ_smul_eq {K : Set M} (hK : IsCompact K) :
    ∃ (N : ℕ) (s : Fin N → Cₛ^n⟮I; F, V⟯), (∀ k, IsCompact (s k).tsupport) ∧
      ∀ x ∈ K, ∀ y : V x,
        ∑ k, Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (s k x)) y • s k x = y := by
  -- The sections `2^{-1/2} sᵢ` for a real Parseval frame `(sᵢ)` of the fibres over `K`.
  obtain ⟨N, s, hsc, hs⟩ := hK.exists_sum_inner_smul_apply_eq (I := I) (n := n) (F := F) (V := V)
  refine ⟨N, fun k ↦ Real.sqrt 2⁻¹ • s k, fun k ↦ (hsc k).of_isClosed_subset
    (ContMDiffSection.isClosed_tsupport _) (ContMDiffSection.tsupport_smul_subset _ _),
    fun x hx y ↦ ?_⟩
  have h2 : ((Real.sqrt 2⁻¹ : ℝ) : ℂ) ^ 2 = 2⁻¹ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have key (k : Fin N) : Module.Dual.extendRCLike (𝕜 := ℂ)
      (innerₗ _ ((Real.sqrt 2⁻¹ • s k) x)) y • (Real.sqrt 2⁻¹ • s k) x =
        (2⁻¹ : ℂ) • (Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (s k x)) y • s k x) := by
    rw [ContMDiffSection.coe_smul, Pi.smul_apply, TauCeti.extendRCLike_innerₗ_apply,
      TauCeti.extendRCLike_innerₗ_apply, real_inner_smul_left, real_inner_smul_left,
      RCLike.real_smul_eq_coe_smul (K := ℂ) (Real.sqrt 2⁻¹) (s k x), smul_smul, smul_smul]
    congr 1
    push_cast
    linear_combination ((⟪s k x, y⟫ : ℂ) - Complex.I * (⟪s k x, Complex.I • y⟫ : ℂ)) * h2
  rw [Finset.sum_congr rfl fun k _ ↦ key k, ← Finset.smul_sum,
    TauCeti.sum_extendRCLike_innerₗ_smul_eq (hs x hx), smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

end Complex

section CutoffFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffVectorBundle n F V I] [IsContMDiffRiemannianBundle I n F V]

/-- **Cut-off frame coefficients as pairings.** Over a compact set `K`, a cut-off frame coefficient
`χ ℓ(t r)` of the `C^n` sections `r` of `V` is a finite combination `∑ᵢ aᵢ ⟪sᵢ, r⟫_ℂ` of the complex
pairings with compactly supported `C^n` sections `sᵢ`, with `C^n` coefficients `aᵢ`. -/
theorem IsCompact.exists_cutoffFrameCoeff_apply_eq_sum_mul_complexInnerSection
    {K : Set M} (hK : IsCompact K) (t : Trivialization F (π F V)) [MemTrivializationAtlas t]
    (χ : C^n⟮I, M; ℝ⟯) (hχ : tsupport χ ⊆ t.baseSet) (ℓ : F →L[ℂ] ℂ) :
    ∃ (N : ℕ) (s : Fin N → Cₛ^n⟮I; F, V⟯) (a : Fin N → C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯),
      (∀ i, IsCompact (s i).tsupport) ∧
        ∀ r, ∀ x ∈ K, t.cutoffFrameCoeff χ hχ ℓ r x =
          ∑ i, a i x * ContMDiffSection.complexInnerSection (s i) r x := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  -- The coefficients `aᵢ` are the frame coefficients of a Parseval frame `(sᵢ)` over `K`.
  obtain ⟨N, s, hs, hpars⟩ :=
    hK.exists_sum_extendRCLike_innerₗ_smul_eq (I := I) (n := n) (F := F) (V := V)
  refine ⟨N, s, fun i ↦ t.cutoffFrameCoeff χ hχ ℓ (s i), hs, fun r x hx ↦ ?_⟩
  simp only [ContMDiffSection.complexInnerSection_apply,
    Bundle.Trivialization.cutoffFrameCoeff_apply, Complex.real_smul]
  conv_lhs => rw [← hpars x hx (r x)]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end CutoffFrame
