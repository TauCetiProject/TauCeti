/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.SmallComplex
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.MinMax
import TauCeti.LinearAlgebra.Dimension.RankNullity

/-!
# The rank of the Witten differential on the low-lying eigenforms

Let `f` be a smooth function on a compact oriented Riemannian manifold `M` without boundary,
modelled on `ℝⁿ`, let `Δ_t` be the Witten Laplacian and `d_t` the Witten differential. For `c ≥ 0`
let `E` be the span of the smooth `k`-forms that are eigenforms of `Δ_t` with eigenvalue at most
`c`. This file characterizes the rank of `d_t` on `E`, the number of eigenvalues at most `c` of
`Δ_t` on `d_t`-exact `(k + 1)`-forms, by a condition that involves the metric only through the `L²`
norms: it is the largest dimension of a finite-dimensional space `V` of `d_t`-exact `(k + 1)`-forms
such that

`‖d_t α‖² ≤ c ‖α‖²` for every smooth `k`-form `α` with `d_t α ∈ V`.

* The space `d_t E` has this property
  (`TauCeti.norm_sq_wittenExtDerivₗ_le_of_mem_map_pointSpectralSubspace`). Indeed
  `w = d_t α ∈ d_t E` is a sum of eigenforms with eigenvalue at most `c`, so
  `‖d_t^* w‖² = ⟪Δ_t w, w⟫ ≤ c ‖w‖²`, while `‖w‖² = ⟪α, d_t^* w⟫ ≤ ‖α‖ ‖d_t^* w‖`.
* Every space `V` with this property has dimension at most that of `d_t E`
  (`TauCeti.finrank_le_finrank_map_wittenExtDerivₗ_pointSpectralSubspace`). By the Poisson equation
  every element of `V` is `d_t u` for a unique `u` in the image of `d_t^*`. These `u` form a space
  `U` of the dimension of `V`, orthogonal to the `d_t`-closed forms, on which
  `⟪Δ_t u, u⟫ = ‖d_t u‖² ≤ c ‖u‖²`. The quadratic form of `Δ_t` is then at most `c` on the sum of
  `U` and the `d_t`-closed part of `E`, and the min-max principle bounds the dimension of this sum
  by that of `E`.

Since `d_t` does not depend on the metric, this characterization lets the eigenvalues of `Δ_t` for
two metrics be compared through their `L²` norms. For the Hodge Laplacian, the variational
characterization of the eigenvalues on exact forms is due to Dodziuk.

## References

* J. Dodziuk, *Eigenvalues of the Laplacian on forms*, Proc. Amer. Math. Soc. **85** (1982),
  437–443.
* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

open compactlySupportedForms (toL2Form ofCompactSpace coe_ofCompactSpace
  inner_toL2Form_ofCompactSpace_wittenExtDerivₗ
  integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form
  integralTopForm_inner_self_smul_riemannianVolumeForm_eq_norm_toL2Form_sq)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] [CompactSpace M]
  {m k l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (t : ℝ)

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceWittenExactRank :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

/-- The quadratic form of `Δ_t` is at most `c` on the sums of eigenforms with eigenvalue at
most `c`. -/
private theorem inner_wittenLaplacian_le_of_mem_pointSpectralSubspace (hkl : k + l = m) {c : ℝ}
    {α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k}
    (hα : α ∈ Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) (Iic c)) :
    ⟪toL2Form _ M k (ofCompactSpace _ M k (wittenLaplacian o f t hkl α)),
        toL2Form _ M k (ofCompactSpace _ M k α)⟫_ℝ ≤
      c * ‖toL2Form _ M k (ofCompactSpace _ M k α)‖ ^ 2 := by
  obtain ⟨s, b, lam, -, hb, -, -, -⟩ :=
    L2Form.exists_hilbertBasis_wittenLaplacian_eq_smul o f t hkl
  have hmem : toL2Form _ M k (ofCompactSpace _ M k α) ∈
      (L2Form.wittenLaplacian o f t hkl).pointSpectralSubspace (Iic c) := by
    rw [L2Form.pointSpectralSubspace_wittenLaplacian_eq_map]
    exact Submodule.mem_map_of_mem hα
  have h := (L2Form.isSelfAdjoint_wittenLaplacian o f t hkl).isFormalAdjoint
    |>.re_inner_le_of_mem_pointSpectralSubspace_Iic_of_hilbertBasis b hb
      ⟨_, LinearPMap.pointSpectralSubspace_le_domain hmem⟩ hmem
  rw [L2Form.wittenLaplacian_toL2Form] at h
  have hΔ : ofCompactSpace _ M k (wittenLaplacian o f t hkl α) =
      compactlySupportedForms.wittenLaplacian o f t hkl (ofCompactSpace _ M k α) :=
    Subtype.ext (by simp)
  rw [hΔ]
  exact h

/-- **The Witten differential on the low-lying eigenforms.** Let `E` be the span of the smooth
eigenforms of `Δ_t` in degree `k` with eigenvalue at most `c`, for `c ≥ 0`. If `d_t α ∈ d_t E`, then
`‖d_t α‖² ≤ c ‖α‖²` in `L²`. The form `α` itself need not lie in `E`. -/
theorem norm_sq_wittenExtDerivₗ_le_of_mem_map_pointSpectralSubspace (hkl : k + 1 + l = m)
    (hkl' : k + (l + 1) = m) {c : ℝ} (hc : 0 ≤ c) {α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k}
    (hα : wittenExtDerivₗ f t k α ∈
      (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl') (Iic c)).map
        (wittenExtDerivₗ f t k)) :
    ‖toL2Form _ M (k + 1) (ofCompactSpace _ M (k + 1) (wittenExtDerivₗ f t k α))‖ ^ 2 ≤
      c * ‖toL2Form _ M k (ofCompactSpace _ M k α)‖ ^ 2 := by
  obtain ⟨β, hβ, hβα⟩ := hα
  -- `w = d_t α` is itself a sum of eigenforms with eigenvalue at most `c`.
  have hw := wittenExtDerivₗ_mem_pointSpectralSubspace_wittenLaplacian o f t hkl hkl' hβ
  rw [hβα] at hw
  have h1 := inner_wittenLaplacian_le_of_mem_pointSpectralSubspace o f t hkl hw
  rw [wittenLaplacian_eq_wittenExtDerivₗ_wittenCodifferential_of_wittenExtDerivₗ_eq_zero o f t hkl
      (by simp),
    inner_toL2Form_ofCompactSpace_wittenExtDerivₗ o f t hkl, real_inner_self_eq_norm_sq] at h1
  have h2 := inner_toL2Form_ofCompactSpace_wittenExtDerivₗ o f t hkl α (wittenExtDerivₗ f t k α)
  rw [real_inner_self_eq_norm_sq] at h2
  have h3 := real_inner_le_norm (toL2Form _ M k (ofCompactSpace _ M k α))
    (toL2Form _ M k (ofCompactSpace _ M k
      (wittenCodifferential o f t hkl (wittenExtDerivₗ f t k α))))
  rw [← h2] at h3
  set w := ‖toL2Form _ M (k + 1) (ofCompactSpace _ M (k + 1) (wittenExtDerivₗ f t k α))‖
  set a := ‖toL2Form _ M k (ofCompactSpace _ M k α)‖
  set d := ‖toL2Form _ M k (ofCompactSpace _ M k
      (wittenCodifferential o f t hkl (wittenExtDerivₗ f t k α)))‖
  -- `‖w‖⁴ ≤ ‖α‖² ‖d_t^* w‖² ≤ c ‖α‖² ‖w‖²`.
  by_cases hw0 : w ^ 2 = 0
  · rw [hw0]; positivity
  refine le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (sq_nonneg w) (Ne.symm hw0))
  calc w ^ 2 * w ^ 2 ≤ (a * d) * (a * d) := by gcongr
    _ = a ^ 2 * d ^ 2 := by ring
    _ ≤ a ^ 2 * (c * w ^ 2) := by gcongr
    _ = c * a ^ 2 * w ^ 2 := by ring

/-- **Orthogonality of coexact and closed forms.** Let `u` be in the image of `d_t^*` and let `z` be
`d_t`-closed. If the quadratic form of `Δ_t` is at most `c ‖z‖²` at `z` and `‖d_t u‖² ≤ c ‖u‖²`,
then it is at most `c ‖u + z‖²` at `u + z`. -/
private theorem inner_wittenLaplacian_add_le (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m) {c : ℝ}
    {u z : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k}
    (hu : u ∈ LinearMap.range (wittenCodifferential o f t hkl)) (hz : wittenExtDerivₗ f t k z = 0)
    (huc : ‖toL2Form _ M (k + 1) (ofCompactSpace _ M (k + 1) (wittenExtDerivₗ f t k u))‖ ^ 2 ≤
      c * ‖toL2Form _ M k (ofCompactSpace _ M k u)‖ ^ 2)
    (hzc : ⟪toL2Form _ M k (ofCompactSpace _ M k (wittenLaplacian o f t hkl' z)),
        toL2Form _ M k (ofCompactSpace _ M k z)⟫_ℝ ≤
      c * ‖toL2Form _ M k (ofCompactSpace _ M k z)‖ ^ 2) :
    ⟪toL2Form _ M k (ofCompactSpace _ M k (wittenLaplacian o f t hkl' (u + z))),
        toL2Form _ M k (ofCompactSpace _ M k (u + z))⟫_ℝ ≤
      c * ‖toL2Form _ M k (ofCompactSpace _ M k (u + z))‖ ^ 2 := by
  obtain ⟨β, hβ⟩ := hu
  have hΔu : wittenLaplacian o f t hkl' u =
      wittenCodifferential o f t hkl (wittenExtDerivₗ f t k u) := by
    rw [← hβ,
      wittenLaplacian_wittenCodifferential_eq_wittenCodifferential_wittenExtDerivₗ o f t hkl hkl']
  -- A form in the image of `d_t^*` is orthogonal to the `d_t`-closed forms.
  have horth (z : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) (hz : wittenExtDerivₗ f t k z = 0)
      (γ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
      ⟪toL2Form _ M k (ofCompactSpace _ M k z),
        toL2Form _ M k (ofCompactSpace _ M k (wittenCodifferential o f t hkl γ))⟫_ℝ = 0 := by
    rw [← inner_toL2Form_ofCompactSpace_wittenExtDerivₗ o f t hkl, hz, map_zero, map_zero,
      inner_zero_left]
  have hzu := horth z hz β
  rw [hβ] at hzu
  have huz := (real_inner_comm _ _).trans hzu
  have hΔz : wittenExtDerivₗ f t k (wittenLaplacian o f t hkl' z) = 0 := by
    rw [← wittenLaplacian_wittenExtDerivₗ o f t hkl hkl', hz, map_zero]
  have hΔzu := horth _ hΔz β
  rw [hβ] at hΔzu
  have hΔuz := (real_inner_comm _ _).trans (horth z hz (wittenExtDerivₗ f t k u))
  have hΔuu : ⟪toL2Form _ M k (ofCompactSpace _ M k
        (wittenCodifferential o f t hkl (wittenExtDerivₗ f t k u))),
      toL2Form _ M k (ofCompactSpace _ M k u)⟫_ℝ =
      ‖toL2Form _ M (k + 1) (ofCompactSpace _ M (k + 1) (wittenExtDerivₗ f t k u))‖ ^ 2 :=
    (real_inner_comm _ _).trans <|
      (inner_toL2Form_ofCompactSpace_wittenExtDerivₗ o f t hkl u _).symm.trans
        (real_inner_self_eq_norm_sq _)
  simp only [map_add, hΔu, inner_add_left, inner_add_right, norm_add_sq_real, hΔuu, huz, hΔzu,
    hΔuz]
  linarith

/-- **A lower bound for the rank of the Witten differential on the low-lying eigenforms.** Let `V`
be a finite-dimensional space of `d_t`-exact `(k + 1)`-forms such that `‖d_t α‖² ≤ c ‖α‖²` in `L²`
for every smooth `k`-form `α` with `d_t α ∈ V`. Then the dimension of `V` is at most the rank of
`d_t` on the smooth eigenforms of `Δ_t` in degree `k` with eigenvalue at most `c`. By
`TauCeti.norm_sq_wittenExtDerivₗ_le_of_mem_map_pointSpectralSubspace` equality is attained for
`c ≥ 0`. -/
theorem finrank_le_finrank_map_wittenExtDerivₗ_pointSpectralSubspace (hkl : k + 1 + l = m)
    (hkl' : k + (l + 1) = m) {c : ℝ}
    {V : Submodule ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1))} [FiniteDimensional ℝ V]
    (hV : V ≤ LinearMap.range (wittenExtDerivₗ f t k))
    (hVc : ∀ α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k, wittenExtDerivₗ f t k α ∈ V →
      ‖toL2Form _ M (k + 1) (ofCompactSpace _ M (k + 1) (wittenExtDerivₗ f t k α))‖ ^ 2 ≤
        c * ‖toL2Form _ M k (ofCompactSpace _ M k α)‖ ^ 2) :
    finrank ℝ V ≤
      finrank ℝ ((Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl') (Iic c)).map
        (wittenExtDerivₗ f t k)) := by
  set E := Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl') (Iic c)
  have : FiniteDimensional ℝ E :=
    finiteDimensional_pointSpectralSubspace_wittenLaplacian o f t hkl' bddAbove_Iic
  set d := wittenExtDerivₗ f t k
  -- The forms `u` in the image of `d_t^*` with `d_t u ∈ V`; `d_t` maps them bijectively onto `V`.
  let U := LinearMap.range (wittenCodifferential o f t hkl) ⊓ V.comap d
  have hU : U ⊓ LinearMap.ker d = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro _ ⟨⟨⟨β, rfl⟩, -⟩, hβ⟩
    exact wittenCodifferential_eq_zero_of_wittenExtDerivₗ_wittenCodifferential_eq_zero o f t hkl hβ
  have hUV : U.map d = V := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_right) fun v hv ↦ ?_
    obtain ⟨u, hu, rfl⟩ := (map_wittenExtDerivₗ_range_wittenCodifferential o f t hkl).ge (hV hv)
    exact ⟨u, ⟨hu, hv⟩, rfl⟩
  have : FiniteDimensional ℝ U := by
    refine Module.Finite.of_injective (d.restrict (p := U) (q := V) fun u hu ↦ hu.2) ?_
    refine (injective_iff_map_eq_zero _).2 fun u hu ↦ Subtype.ext ?_
    exact (Submodule.eq_bot_iff _).1 hU u ⟨u.property, congrArg Subtype.val hu⟩
  have hdimU := d.finrank_map_add_finrank_inf_ker U
  have hdimE := d.finrank_map_add_finrank_inf_ker E
  -- `U` meets the `d_t`-closed part `E ⊓ ker d_t` of `E` trivially, and the quadratic form of `Δ_t`
  -- is at most `c` on their sum.
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq U (E ⊓ LinearMap.ker d)
  have hinf : U ⊓ (E ⊓ LinearMap.ker d) = ⊥ :=
    le_bot_iff.1 ((inf_le_inf_left U inf_le_right).trans hU.le)
  have hle : finrank ℝ ↥(U ⊔ E ⊓ LinearMap.ker d) ≤ finrank ℝ E := by
    rw [← L2Form.finrank_pointSpectralSubspace_wittenLaplacian]
    refine L2Form.finrank_le_finrank_pointSpectralSubspace_wittenLaplacian_Iic o f t hkl' ?_
    intro α hα
    obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.1 hα
    have h := inner_wittenLaplacian_add_le o f t hkl hkl' hu.1 hz.2 (hVc u hu.2)
      (inner_wittenLaplacian_le_of_mem_pointSpectralSubspace o f t hkl' hz.1)
    rw [← integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form o,
      ← integralTopForm_inner_self_smul_riemannianVolumeForm_eq_norm_toL2Form_sq o] at h
    simpa only [coe_ofCompactSpace] using h
  rw [hinf, finrank_bot] at hsup
  rw [hU, finrank_bot, hUV] at hdimU
  omega

end TauCeti
