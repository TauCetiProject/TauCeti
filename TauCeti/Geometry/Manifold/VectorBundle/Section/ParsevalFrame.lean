/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Finite Parseval frames over a compact manifold

Over a compact manifold, a complex bundle of finite rank has a finite *Parseval frame*: finitely
many smooth sections `s k` with `y = ∑ₖ ⟪s k x, y⟫_ℂ • s k x` for every vector `y` of every fibre,
where `⟪v, y⟫_ℂ = ⟪v, y⟫ - i ⟪v, i y⟫` is the complex-linear extension of `⟪v, ·⟫`. Every smooth
section `u` is then the finite sum `∑ₖ ⟪s k, u⟫_ℂ • s k` of the frame sections with smooth
coefficients (`ContMDiffSection.sum_complexInnerSection_smul_eq`), which reduces operators between
bundles to finitely many operators on complex-valued functions.

The frame is built from real orthonormal frames near every point
(`TauCeti.exists_nhds_orthonormal_sections`) and functions `gᵢ` with `∑ᵢ gᵢ² = 1`
(`IsCompact.exists_sum_sq_eq_one`): the sections `2^{-1/2} gᵢ eᵢ a` form a Parseval frame, since
every complex-linear functional is expanded in a real orthonormal basis
(`TauCeti.sum_sum_mul_extendRCLike_innerₗ_eq`).

## Main results

* `TauCeti.exists_sum_extendRCLike_innerₗ_smul_eq`: a complex bundle of finite rank over a compact
  manifold has a finite Parseval frame of smooth sections.
-/

public section

open Bundle
open scoped ContDiff Manifold RealInnerProductSpace

section Parseval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]

/-- **Finite Parseval frames.** Let `V` be a smooth vector bundle of finite rank over a compact
Hausdorff finite-dimensional manifold `M`, whose fibres are complex vector spaces and carry smooth
real inner products.
There are finitely many smooth sections `s k` of `V` such that every vector `y` of every fibre
`V x` is

`y = ∑ₖ ⟪s k x, y⟫_ℂ • s k x`,

for the complex-linear extensions `⟪v, y⟫_ℂ = ⟪v, y⟫ - i ⟪v, i y⟫` of `⟪v, ·⟫`. -/
theorem TauCeti.exists_sum_extendRCLike_innerₗ_smul_eq :
    ∃ (N : ℕ) (s : Fin N → Cₛ^∞⟮I; F, V⟯), ∀ x (y : V x),
      ∑ k, Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (s k x)) y • s k x = y := by
  -- Real orthonormal frames `e x` near every point `x`, and functions `gᵢ` supported in finitely
  -- many of these neighbourhoods with `∑ᵢ gᵢ² = 1`. The frame is `(2^{-1/2} gᵢ e (c i) a)`.
  choose N hN _ e he using fun x : M ↦ TauCeti.exists_nhds_orthonormal_sections
    (I := I) (n := ∞) (F := F) (V := V) x
  obtain ⟨ι, _, c, g, hg, hg1⟩ := isCompact_univ.exists_sum_sq_eq_one I (U := N) fun x _ ↦ hN x
  let t : ι × Fin (Module.finrank ℝ F) → Cₛ^∞⟮I; F, V⟯ :=
    fun p ↦ (Real.sqrt 2⁻¹ • g p.1) • e (c p.1) p.2
  refine ⟨Fintype.card (ι × Fin (Module.finrank ℝ F)),
    fun k ↦ t ((Fintype.equivFin _).symm k), fun x y ↦ ?_⟩
  rw [(Fintype.equivFin _).symm.sum_comp
    (fun p ↦ Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (t p x)) y • t p x)]
  -- Both sides have the same image under every complex-linear functional `l`, by the expansion
  -- of `l` in the orthonormal frames.
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l ↦ ?_)
  rw [map_sub, sub_eq_zero, map_sum, Fintype.sum_prod_type,
    ← TauCeti.sum_sum_mul_extendRCLike_innerₗ_eq (hg1 x (Set.mem_univ x))
      (fun i hi ↦ he (c i) x ((hg i).2 (subset_tsupport _ hi))) l y]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : ((Real.sqrt 2⁻¹ : ℝ) : ℂ) ^ 2 = 2⁻¹ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [t, ContMDiffSection.smul_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [TauCeti.extendRCLike_innerₗ_apply, TauCeti.extendRCLike_innerₗ_apply]
  simp only [real_inner_smul_left, LinearMap.map_smul_of_tower, Complex.real_smul]
  push_cast
  linear_combination (g i x : ℂ) ^ 2 * l (e (c i) a x) *
    ((⟪e (c i) a x, y⟫ : ℂ) - Complex.I * (⟪e (c i) a x, Complex.I • y⟫ : ℂ)) * h2

end Parseval
