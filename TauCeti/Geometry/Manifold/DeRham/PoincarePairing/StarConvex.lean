/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance
public import TauCeti.Geometry.Manifold.DeRham.Euclidean
public import TauCeti.Geometry.Manifold.DeRham.ExtendByZero
public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.OpensModelSpace

/-!
# Poincaré duality on star-shaped open subsets of `ℝⁿ`

Let `U` be an open subset of a finite-dimensional real normed space `E` of dimension `n`,
star-shaped about a point `a ∈ U`. This file computes the de Rham and compactly supported de Rham
cohomology of `U` and proves Poincaré duality on it: for every orientation of `U` the Poincaré
pairing `H^k_dR(U) → (H^l_c(U))^*`, `k + l = n`, is bijective
(`StarConvex.bijective_poincarePairing`). The convex coordinate domains of a manifold are of this
kind, so this is the base case of Poincaré duality on manifolds by Mayer–Vietoris induction over
convex chart domains (`TauCeti.bijective_poincarePairing`).

* **De Rham cohomology.** The straight-line contraction of `U` onto `a` shows that `H^k_dR(U)`
  vanishes for `k ≠ 0` (`StarConvex.subsingleton_deRhamCohomology`); as `U` is connected,
  `H⁰_dR(U)` is a line.
* **Compactly supported cohomology.** Compact supports are not homotopy invariant, so the
  contraction says nothing about `H^l_c(U)`. Instead, extension by zero `H^l_c(U) → H^l_c(E)` is
  injective (`StarConvex.injective_extendByZeroTop`). Let `θ` be a compactly supported closed form
  on `U` whose extension by zero is `dη` for a compactly supported form `η` on `E`. The
  homotheties `h_T(x) = a + T (x - a)`, `T ≥ 1`, shrink supports towards `a`: for large `T` the
  form `h_T^* η` is supported in a small ball about `a`, inside `U`. On the other hand, the
  homotopy `(x, t) ↦ a + (1 + t (T - 1)) (x - a)` from the identity to `h_T` gives
  `h_T^* θ - θ = dβ`, where `β` is the homotopy operator of the pulled-back form. Since `U` is
  star-shaped about `a` and contains the support `K` of `θ`, the support of `β` lies in the
  compact set of points `a + r (y - a)`, `y ∈ K`, `r ∈ [T⁻¹, 1]`, inside `U`. So
  `θ = d(h_T^* η - β)` is the exterior derivative of a compactly supported form on `U`. As
  `H^l_c(E)` vanishes for `l ≠ n`, so does `H^l_c(U)`
  (`StarConvex.subsingleton_compactlySupportedDeRhamCohomology`); as `U` is connected, `H^n_c(U)`
  is a line, by integration.
* **Duality.** In degrees `(0, n)` the pairing is bijective on every connected manifold
  (`TauCeti.bijective_poincarePairing_zero`), and in all other degrees both sides vanish.

## Main results

* `StarConvex.injective_extendByZeroTop`: extension by zero `H^l_c(U) → H^l_c(E)` is injective.
* `StarConvex.subsingleton_deRhamCohomology`: `H^k_dR(U) = 0` for `k ≠ 0`.
* `StarConvex.subsingleton_compactlySupportedDeRhamCohomology`: `H^l_c(U) = 0` for `l ≠ n`.
* `StarConvex.bijective_poincarePairing`: Poincaré duality on `U`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §4 (the Poincaré
  lemmas) and §5 (Poincaré duality on a good cover).
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 17, Lemma 17.27 (compactly
  supported cohomology of `ℝⁿ`) and Problems 18-6 to 18-8 (Poincaré duality).
-/

public section

noncomputable section

open Set TopologicalSpace Metric Module
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The homotopy `(x, t) ↦ a + (1 + t (T - 1)) • (x - a)` from the identity of `E` to the
homothety of ratio `T` about `a`. -/
private def homothetyHomotopy (a : E) (T : ℝ) (q : E × Icc (0 : ℝ) 1) : E :=
  a + (1 + (q.2 : ℝ) * (T - 1)) • (q.1 - a)

private theorem contMDiff_homothetyHomotopy (a : E) (T : ℝ) :
    ContMDiff (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ (homothetyHomotopy a T) :=
  contMDiff_const.add ((contMDiff_const.add
    (((contMDiff_subtypeVal_Icc).comp contMDiff_snd).mul contMDiff_const)).smul
    (contMDiff_fst.sub contMDiff_const))

/-- Shrinking a compactly supported closed form towards the centre of a star-shaped set containing
its support changes it by the exterior derivative of a compactly supported form supported in that
set. -/
private theorem exists_mextDeriv_eq_mpullback_homothety_sub {a : E}
    {U : Set E} (hU : StarConvex ℝ a U) {k : ℕ} (θ : SmoothForm 𝓘(ℝ, E) E ℝ (k + 1))
    (hθc : IsCompact (tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] ℝ) θ.val))
    (hθU : tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] ℝ) θ.val ⊆ U) (hθ : mextDeriv θ.val = 0)
    {T : ℝ} (hT : 1 ≤ T) :
    ∃ β : SmoothForm 𝓘(ℝ, E) E ℝ k, IsCompact (tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) β.val) ∧
      tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) β.val ⊆ U ∧
      mextDeriv β.val =
        mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x ↦ a + T • (x - a)) θ.val - θ.val := by
  have hΦ := contMDiff_homothetyHomotopy a T
  set β₀ := homotopyOperator (mpullback (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E)
    (homothetyHomotopy a T) θ.val)
  have hβs : IsSmoothForm 𝓘(ℝ, E) ∞ β₀ :=
    (θ.isSmoothForm.mpullback (hΦ.of_le (by simp))).homotopyOperator
  -- The compact set swept by the support of `θ` under the shrinkings of ratio in `[T⁻¹, 1]`.
  set S := (fun p : E × ℝ ↦ a + p.2 • (p.1 - a)) ''
    (tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] ℝ) θ.val ×ˢ Icc T⁻¹ 1)
  have hSc : IsCompact S := (hθc.prod isCompact_Icc).image (by fun_prop)
  have hSU : S ⊆ U := by
    rintro _ ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
    exact hU.add_smul_sub_mem (hθU hy)
      ((inv_nonneg.mpr (zero_le_one.trans hT)).trans hr.1) hr.2
  have hsupp : ∀ x, x ∉ S → β₀ x = 0 := by
    intro x hx
    refine homotopyOperator_apply_eq_zero fun t v ↦ ?_
    rw [mpullback_apply]
    have hmem : homothetyHomotopy a T (x, t) ∉
        tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] ℝ) θ.val := by
      intro hy
      have ht₀ : 0 ≤ (t : ℝ) * (T - 1) := mul_nonneg t.property.1 (by linarith)
      have ht₁ : (t : ℝ) * (T - 1) ≤ T - 1 :=
        mul_le_of_le_one_left (by linarith) t.property.2
      have hs : 0 < 1 + (t : ℝ) * (T - 1) := by linarith
      refine hx ⟨(homothetyHomotopy a T (x, t), (1 + (t : ℝ) * (T - 1))⁻¹), ⟨hy, ?_, ?_⟩, ?_⟩
      · exact inv_anti₀ hs (by linarith)
      · exact inv_le_one_of_one_le₀ (by linarith)
      · simp only [homothetyHomotopy, add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ hs.ne', one_smul, add_sub_cancel]
    rw [image_eq_zero_of_notMem_tsupport hmem]
    rfl
  have hβS : tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) β₀ ⊆ S :=
    closure_minimal (fun x hx ↦ by_contra fun h ↦ (Function.mem_support.mp hx) (hsupp x h))
      hSc.isClosed
  refine ⟨⟨β₀, hβs.mem_smoothBundleForms⟩, hSc.of_isClosed_subset (isClosed_tsupport _) hβS,
    hβS.trans hSU, ?_⟩
  · have h := mextDeriv_homotopyOperator_mpullback (hΦ.of_le (by simp))
      (θ.isSmoothForm.of_le (by simp)) hθ
    have h₁ : (fun x ↦ homothetyHomotopy a T (x, 1)) = fun x ↦ a + T • (x - a) := by
      funext x
      simp [homothetyHomotopy]
    have h₀ : (fun x ↦ homothetyHomotopy a T (x, 0)) = id := by
      funext x
      simp [homothetyHomotopy]
    rw [h₁, h₀, mpullback_id] at h
    exact h

/-- Some homothety of ratio at least one about `a` pulls a compactly supported form back to a
form supported in a given neighbourhood of `a`. -/
private theorem exists_tsupport_mpullback_homothety_subset [FiniteDimensional ℝ E] {a : E}
    {U : Set E} (hU : U ∈ 𝓝 a) {k : ℕ} {η : RoughForm 𝓘(ℝ, E) E ℝ k}
    (hη : IsCompact (tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) η)) :
    ∃ T : ℝ, 1 ≤ T ∧ IsCompact (tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ)
      (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x ↦ a + T • (x - a)) η)) ∧
      tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ)
        (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x ↦ a + T • (x - a)) η) ⊆ U := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨R, hR⟩ := (hη.isBounded.subset_closedBall a)
  refine ⟨max 1 (2 * |R| / r), le_max_left _ _, ?_⟩
  set T := max 1 (2 * |R| / r)
  have hT : 0 < T := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hTr : 2 * |R| ≤ T * r := (div_le_iff₀ hr).mp (le_max_right _ _)
  have hsub : tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ)
      (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x ↦ a + T • (x - a)) η) ⊆ ball a r := by
    refine (RoughForm.tsupport_mpullback_subset_preimage (by fun_prop) η).trans fun x hx ↦ ?_
    have h := hR hx
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hT.le]
      at h
    rw [mem_ball, dist_eq_norm]
    by_contra hxr
    nlinarith [le_abs_self R, abs_nonneg R]
  exact ⟨(isCompact_closedBall a r).of_isClosed_subset (isClosed_tsupport _)
    (hsub.trans ball_subset_closedBall), hsub.trans hrU⟩

/-- A closed form on `E` supported in a compact subset of an open set `U`, star-shaped about a
point `a` of `U`, which is the exterior derivative of a compactly supported form `η` on `E`, is the
exterior derivative of a form supported in a compact subset of `U`: shrink `η` into `U` by a
homothety about `a`, and correct the resulting change of the form. -/
private theorem exists_mextDeriv_eq_of_tsupport_subset [FiniteDimensional ℝ E] {a : E}
    {U : Set E} (hU : StarConvex ℝ a U) (ha : U ∈ 𝓝 a) {j : ℕ} (θ : SmoothForm 𝓘(ℝ, E) E ℝ (j + 1))
    (hθc : IsCompact (tsupport (α := E [⋀^Fin (j + 1)]→L[ℝ] ℝ) θ.val))
    (hθU : tsupport (α := E [⋀^Fin (j + 1)]→L[ℝ] ℝ) θ.val ⊆ U) (hθd : mextDeriv θ.val = 0)
    (η : SmoothForm 𝓘(ℝ, E) E ℝ j) (hηc : IsCompact (tsupport (α := E [⋀^Fin j]→L[ℝ] ℝ) η.val))
    (hη : mextDeriv η.val = θ.val) :
    ∃ γ : SmoothForm 𝓘(ℝ, E) E ℝ j, IsCompact (tsupport (α := E [⋀^Fin j]→L[ℝ] ℝ) γ.val) ∧
      tsupport (α := E [⋀^Fin j]→L[ℝ] ℝ) γ.val ⊆ U ∧ mextDeriv γ.val = θ.val := by
  -- Shrink the primitive `η` into `U`, and correct the change of `θ` under the shrinking.
  obtain ⟨T, hT, hTc, hTU⟩ := exists_tsupport_mpullback_homothety_subset ha hηc
  obtain ⟨β, hβc, hβU, hβ⟩ := exists_mextDeriv_eq_mpullback_homothety_sub hU θ hθc hθU hθd hT
  have hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun x : E ↦ a + T • (x - a) :=
    (contDiff_const.add (contDiff_const.smul (contDiff_id.sub contDiff_const))).contMDiff
  set γ := SmoothForm.mpullback _ hh η - β with hγ
  have hγd : mextDeriv γ.val = θ.val := by
    have h := congrArg Subtype.val (SmoothForm.mextDerivₗ_mpullback _ hh j η)
    rw [SmoothForm.coe_mpullback, mextDerivₗ_apply, SmoothForm.coe_mpullback, mextDerivₗ_apply,
      hη] at h
    have h' : mextDeriv γ.val =
        mextDeriv (SmoothForm.mpullback _ hh η).val - mextDeriv β.val := by
      have := congrArg Subtype.val (map_sub (mextDerivₗ 𝓘(ℝ, E) (F := ℝ) j)
        (SmoothForm.mpullback _ hh η) β)
      simpa only [mextDerivₗ_apply, Submodule.coe_sub, hγ] using this
    rw [h', SmoothForm.coe_mpullback, h, hβ]
    abel
  have hγsupp : tsupport (α := E [⋀^Fin j]→L[ℝ] ℝ) γ.val ⊆
      tsupport (α := E [⋀^Fin j]→L[ℝ] ℝ)
        (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x ↦ a + T • (x - a)) η.val) ∪
        tsupport (α := E [⋀^Fin j]→L[ℝ] ℝ) β.val := by
    rw [hγ, Submodule.coe_sub, SmoothForm.coe_mpullback]
    exact tsupport_sub _ _
  have hγc : IsCompact (tsupport (α := E [⋀^Fin j]→L[ℝ] ℝ) γ.val) :=
    (hTc.union hβc).of_isClosed_subset (isClosed_tsupport _) hγsupp
  have hγU : tsupport (α := E [⋀^Fin j]→L[ℝ] ℝ) γ.val ⊆ U :=
    hγsupp.trans (union_subset hTU hβU)
  exact ⟨γ, hγc, hγU, hγd⟩

/-- The extension by zero of a compactly supported closed form `φ` on an open subset `U` of `E`,
read on `E`, restricts back to `φ` on `U`, and is supported in `U`. -/
private theorem mpullback_subtypeVal_eq_and_tsupport_subset {U : Opens E} {k : ℕ}
    (φ : compactlySupportedClosedForms 𝓘(ℝ, E) U k)
    (θ : compactlySupportedClosedForms 𝓘(ℝ, E) E k)
    (hθ : θ = compactlySupportedClosedForms.mpullback (Diffeomorph.ofTop (⊤ : Opens E) rfl).symm
      (Diffeomorph.ofTop (⊤ : Opens E) rfl).symm.contMDiff
      (Diffeomorph.ofTop (⊤ : Opens E) rfl).symm.toHomeomorph.isProperMap k
      (compactlySupportedClosedForms.extendByZero le_top k φ)) :
    mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) θ.val.val = φ.val.val ∧
      tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) θ.val.val ⊆ U := by
  set Φ : (⊤ : Opens E) ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := Diffeomorph.ofTop ⊤ rfl with hΦ
  have hθv : θ.val.val = mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm
      (RoughForm.extendByZero ⊤ (φ : SmoothForm 𝓘(ℝ, E) U ℝ k).val) := by
    rw [hθ]
    refine (compactlySupportedClosedForms.coe_coe_mpullback _ _ _ k _).trans ?_
    rw [compactlySupportedClosedForms.coe_extendByZero]
  have hφc := (mem_compactlySupportedForms 𝓘(ℝ, E)).mp
    (compactlySupportedClosedForms_le_compactlySupportedForms 𝓘(ℝ, E) k φ.property)
  refine ⟨?_, ?_⟩
  · rw [hθv, ← mpullback_comp ((contMDiff_subtypeVal (n := 1)).mdifferentiable one_ne_zero)
      (Φ.symm.mdifferentiable (by simp))]
    have h : (Φ.symm ∘ (Subtype.val : U → E)) = Opens.inclusion (le_top : U ≤ ⊤) :=
      funext fun y ↦ Subtype.ext (by simp [hΦ, Diffeomorph.coe_ofTop_symm_apply])
    rw [h, RoughForm.mpullback_inclusion_extendByZero]
  · rw [hθv]
    refine (RoughForm.tsupport_mpullback_subset_preimage Φ.symm.continuous _).trans
      fun x hx ↦ ?_
    obtain ⟨y, -, hy⟩ := RoughForm.tsupport_extendByZero_subset (le_top : U ≤ ⊤) hφc hx
    have : (y : E) = x := by
      simpa [hΦ, Diffeomorph.coe_ofTop_symm_apply] using congrArg Subtype.val hy
    exact this ▸ y.property

/-- The restriction to an open subset `U` of `E` of a form supported in a compact subset of `U` is
compactly supported. -/
private theorem mpullback_subtypeVal_mem_compactlySupportedForms {U : Opens E} {j : ℕ}
    {γ : SmoothForm 𝓘(ℝ, E) E ℝ j} (hγc : IsCompact (tsupport (α := E [⋀^Fin j]→L[ℝ] ℝ) γ.val))
    (hγU : tsupport (α := E [⋀^Fin j]→L[ℝ] ℝ) γ.val ⊆ U) :
    SmoothForm.mpullback (Subtype.val : U → E) contMDiff_subtypeVal γ ∈
      compactlySupportedForms 𝓘(ℝ, E) U j := by
  rw [mem_compactlySupportedForms, SmoothForm.coe_mpullback]
  exact (Topology.IsInducing.isCompact_preimage' Topology.IsInducing.subtypeVal hγc
    fun x hx ↦ ⟨⟨x, hγU hx⟩, rfl⟩).of_isClosed_subset (isClosed_tsupport _)
    (RoughForm.tsupport_mpullback_subset_preimage continuous_subtypeVal _)

/-- **Extension by zero from a star-shaped open subset of `ℝⁿ` is injective on compactly
supported cohomology.** Let `U` be an open subset of a finite-dimensional real normed space `E`,
star-shaped about a point `a ∈ U`. Then extension by zero `H^k_c(U) → H^k_c(E)` is injective in
every degree: a compactly supported closed form on `U` which is the exterior derivative of a
compactly supported form on `E` is already the exterior derivative of a compactly supported form
on `U`. -/
theorem _root_.StarConvex.injective_extendByZeroTop [FiniteDimensional ℝ E] {U : Opens E} {a : E}
    (hU : StarConvex ℝ a (U : Set E)) (ha : a ∈ U) (k : ℕ) :
    Function.Injective
      (compactlySupportedDeRhamCohomology.extendByZeroTop (I := 𝓘(ℝ, E)) U k) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨φ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective 𝓘(ℝ, E) k x
  rw [compactlySupportedDeRhamCohomology.extendByZeroTop_mk,
    compactlySupportedDeRhamCohomology.mk_eq_zero_iff] at hx
  obtain ⟨hres, hθU⟩ := mpullback_subtypeVal_eq_and_tsupport_subset φ _ rfl
  set θ := compactlySupportedClosedForms.mpullback (Diffeomorph.ofTop (⊤ : Opens E) rfl).symm
    (Diffeomorph.ofTop (⊤ : Opens E) rfl).symm.contMDiff
    (Diffeomorph.ofTop (⊤ : Opens E) rfl).symm.toHomeomorph.isProperMap k
    (compactlySupportedClosedForms.extendByZero le_top k φ)
  cases k with
  | zero =>
    -- In degree zero the extension of `φ` vanishes, so `φ` does.
    rw [exactCompactlySupportedForms_zero, Submodule.mem_bot] at hx
    have h0 : φ.val.val = 0 := by
      rw [← hres, hx, ZeroMemClass.coe_zero, map_zero]
    have : φ = 0 := Subtype.ext (Subtype.ext h0)
    rw [this, map_zero]
  | succ j =>
    rw [compactlySupportedDeRhamCohomology.mk_eq_zero_iff, exactCompactlySupportedForms_succ,
      Submodule.mem_map]
    rw [exactCompactlySupportedForms_succ, Submodule.mem_map] at hx
    obtain ⟨η, hηc, hη⟩ := hx
    have hθc := (mem_compactlySupportedForms 𝓘(ℝ, E)).mp
      (compactlySupportedClosedForms_le_compactlySupportedForms 𝓘(ℝ, E) _ θ.property)
    have hθd : mextDeriv θ.val.val = 0 := by
      have h := (mem_closedForms_iff_mextDerivₗ_eq_zero 𝓘(ℝ, E) θ.val).mp
        (compactlySupportedClosedForms_le_closedForms 𝓘(ℝ, E) _ θ.property)
      simpa using congrArg Subtype.val h
    obtain ⟨γ, hγc, hγU, hγd⟩ := exists_mextDeriv_eq_of_tsupport_subset hU
      (U.isOpen.mem_nhds ha) θ.val hθc hθU hθd η ((mem_compactlySupportedForms 𝓘(ℝ, E)).mp hηc)
      (by rw [← mextDerivₗ_apply, hη])
    -- The restriction of `γ` to `U` is a compactly supported primitive of `φ`.
    refine ⟨_, mpullback_subtypeVal_mem_compactlySupportedForms hγc hγU, Subtype.ext ?_⟩
    rw [SmoothForm.mextDerivₗ_mpullback, SmoothForm.coe_mpullback, mextDerivₗ_apply, hγd, hres]

variable [FiniteDimensional ℝ E] {U : Opens E} {a : E}

omit [FiniteDimensional ℝ E] in
/-- **The Poincaré lemma on a star-shaped open subset of `ℝⁿ`.** Its de Rham cohomology vanishes
in every positive degree: the straight-line contraction to the centre is a smooth homotopy from
the constant map to the identity. -/
theorem _root_.StarConvex.subsingleton_deRhamCohomology (hU : StarConvex ℝ a (U : Set E))
    (ha : a ∈ U) {k : ℕ} (hk : k ≠ 0) : Subsingleton (deRhamCohomology 𝓘(ℝ, E) U k) := by
  have h := deRhamCohomology.map_eq_of_homotopy (contMDiff_const (c := (⟨a, ha⟩ : U)))
    contMDiff_id hU.contMDiff_opensContraction (fun p ↦ hU.opensContraction_zero ha p)
    (fun p ↦ hU.opensContraction_one p) k
  rw [deRhamCohomology.map_id, deRhamCohomology.map_const_eq_zero hk] at h
  exact subsingleton_of_forall_eq 0 fun c ↦ by simpa using (LinearMap.congr_fun h c).symm

/-- **The compactly supported cohomology of a star-shaped open subset of `ℝⁿ`** vanishes in every
degree other than `n = dim E`, since it injects into that of `E`
(`StarConvex.injective_extendByZeroTop`). -/
theorem _root_.StarConvex.subsingleton_compactlySupportedDeRhamCohomology
    (hU : StarConvex ℝ a (U : Set E)) (ha : a ∈ U) {l : ℕ} (hl : l ≠ finrank ℝ E) :
    Subsingleton (compactlySupportedDeRhamCohomology 𝓘(ℝ, E) U l) :=
  have := subsingleton_compactlySupportedDeRhamCohomology_normedSpace E hl
  (hU.injective_extendByZeroTop ha l).subsingleton

/-- **Poincaré duality on a star-shaped open subset of `ℝⁿ`.** For an open subset `U` of a
finite-dimensional real normed space, star-shaped about a point of `U`, and every orientation of
`U`, the Poincaré pairing `H^k_dR(U) → (H^l_c(U))^*` is bijective in all complementary degrees:
in degrees `(0, n)` both sides are lines and the pairing is integration, and in all other degrees
both sides vanish. -/
theorem _root_.StarConvex.bijective_poincarePairing (hU : StarConvex ℝ a (U : Set E)) (ha : a ∈ U)
    {k l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, E) U (Fin (k + l))) :
    Function.Bijective (poincarePairing 𝓘(ℝ, E) U o) := by
  cases k with
  | zero =>
    have : ConnectedSpace U := isConnected_iff_connectedSpace.mp
      (hU.isPathConnected ha).isConnected
    exact bijective_poincarePairing_zero o
  | succ k =>
    have hn : k + 1 + l = finrank ℝ E := by simpa using o.card_eq
    have := hU.subsingleton_deRhamCohomology ha k.succ_ne_zero
    have := hU.subsingleton_compactlySupportedDeRhamCohomology ha (l := l) (by omega)
    refine ⟨fun x y _ ↦ Subsingleton.elim x y, fun f ↦ ⟨0, LinearMap.ext fun y ↦ ?_⟩⟩
    rw [Subsingleton.elim y 0, map_zero, map_zero]

end TauCeti
