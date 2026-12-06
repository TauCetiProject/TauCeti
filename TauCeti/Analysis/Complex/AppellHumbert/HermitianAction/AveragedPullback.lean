/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction
import TauCeti.Analysis.Complex.AppellHumbert.Frobenius

/-!
# Averaged pull-backs along multiplications on a Hermitian torus

For a commutative Hermitian action `h : TauCeti.IsHermitianAction L F B β` on `V`, write
`D := h.appellHumbertData` and `N_x := D.normalizedTranslate (F β) x`. Given `c ∈ R` and a
continuous linear equivalence `e : V ≃L[ℂ] V` representing `F (star c)`, the **averaged pull-back**
`TauCeti.IsHermitianAction.averagedPullback` sends
`t ↦ ∑ᶠ z : (star c)⁻¹ L ⧸ L, N_{F (star c) z.out} (t ∘ F c ∘ e⁻¹)`. It preserves `D.thetaSpace`
(`averagedPullback_mem_thetaSpace`) and, when `F c` and `F (star c)` act trivially on `L^⊥ ⧸ L`,
commutes with `N_a` for `a ∈ L^⊥` (`averagedPullback_normalizedTranslate_of_mem_dualSubmodule`),
so Schur's lemma (`IsPositive.exists_eq_smul_one_of_commute`) forces it to act as a scalar on
`D.thetaSpace` (`exists_averagedPullback_eq_smul`).

## Provenance

Adapted from `New.ThetaTori.IsHermitianAction.normShift_comp_inverse_eq`, `averagedPullback`,
`averagedPullback_mem_thetaSpace`, `averagedPullback_normShift_of_mem_dualLattice`, and
`exists_averagedPullback_eq_smul` in `grh/src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean` of
grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), parameterized by an explicit equivalence `e : V ≃L[ℂ] V` for `F (star c)`.
-/

public section

noncomputable section

open Complex Function Submodule TauCeti.AppellHumbertData
open scoped Real

namespace TauCeti.IsHermitianAction

variable {V R : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  [CommRing R] [StarRing R] {F : R →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ} {β : R}
  (h : IsHermitianAction L F B β)

include h

local notation "N" => h.appellHumbertData.normalizedTranslate (F β)

/-- Translating `f ∘ F c ∘ e⁻¹` by `F (star c) w` (where `e` represents `F (star c)`) gives the
translate of `f` by `F c w`, composed with `F c ∘ e⁻¹`. -/
theorem normalizedTranslate_comp_equiv {c : R} {e : V ≃L[ℂ] V} (he : ∀ x, e x = F (star c) x)
    (w : V) (f : V → ℂ) :
    N (F (star c) w) (f ∘ F c ∘ e.symm) = N (F c w) f ∘ F c ∘ e.symm := by
  have he_symm (x : V) : e.symm (F (star c) x) = x := by rw [← he, e.symm_apply_apply]
  have hcomm (r s : R) (x : V) : F r (F s x) = F s (F r x) := by
    simpa only [mul_apply_eq_comp] using DFunLike.congr_fun ((Commute.all r s).map F).eq x
  have hB (u v : V) : B (F (star c) u) (F (star c) v) = B (F c u) (F c v) := by
    rw [h.apply_map, h.apply_map, star_star, hcomm c (star c)]
  have hE (u v : V) : h.appellHumbertData.riemannForm (F (star c) u) (F (star c) v) =
      h.appellHumbertData.riemannForm (F c u) (F c v) := by
    simp [riemannForm_appellHumbertData_apply, hB]
  ext z
  have hadd : F c (e.symm (z + F (star c) w)) = F c (e.symm z) + F c w := by
    rw [map_add, he_symm, map_add]
  have hBz : B (F (star c) w) z = B (F c w) (F c (e.symm z)) := by
    conv_lhs => rw [← e.apply_symm_apply z, he]; exact hB w (e.symm z)
  have hEβ : h.appellHumbertData.riemannForm (F (star c) w) (F β (F (star c) w)) =
      h.appellHumbertData.riemannForm (F c w) (F β (F c w)) := by
    rw [hcomm β (star c), hcomm β c, hE]
  simp only [normalizedTranslate_apply, Pi.smul_apply, smul_eq_mul, twistedTranslate_apply,
    form_appellHumbertData, Function.comp_apply, hadd, hBz, hB w w, hEβ]

/-- The **averaged pull-back** along `c` and `e` (representing `F (star c)`): the linear operator
sending `t : V → ℂ` to `∑ᶠ z : (star c)⁻¹ L ⧸ L, N_{F (star c) z.out} (t ∘ F c ∘ e⁻¹)`. -/
def averagedPullback (c : R) (e : V ≃L[ℂ] V) : (V → ℂ) →ₗ[ℂ] V → ℂ :=
  (∑ᶠ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
    N (F (star c) z.out)) ∘ₗ LinearMap.funLeft ℂ ℂ (F c ∘ e.symm)

/-- Entry formula for `averagedPullback` when `(star c)⁻¹ L ⧸ L` is finite. -/
theorem averagedPullback_apply (c : R) (e : V ≃L[ℂ] V)
    [Fintype (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)))] (t : V → ℂ) :
    h.averagedPullback c e t =
      ∑ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
          L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
        N (F (star c) z.out) (t ∘ F c ∘ e.symm) := by
  simp only [averagedPullback, LinearMap.comp_apply, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    LinearMap.funLeft, LinearMap.coe_mk, AddHom.coe_mk]

/-- When `e : V ≃L[ℂ] V` represents `F (star c)`, the quotient `(star c)⁻¹ L ⧸ L` is finite. -/
theorem finite_quotient_comap_star [Module.Finite ℤ L] {c : R} {e : V ≃L[ℂ] V}
    (he : ∀ x, e x = F (star c) x) :
    Finite (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V))) :=
  h.finite_quotient fun x y hxy ↦ e.injective (by rw [he, he, hxy])

/-- The averaged pull-back preserves `h.appellHumbertData.thetaSpace`. -/
theorem averagedPullback_mem_thetaSpace [Module.Finite ℤ L] {c : R} {e : V ≃L[ℂ] V}
    (he : ∀ x, e x = F (star c) x) {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace) :
    h.averagedPullback c e t ∈ h.appellHumbertData.thetaSpace := by
  set M := ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)
  have _ : Finite (M ⧸ L.submoduleOf M) := h.finite_quotient_comap_star he
  let _ : Fintype (M ⧸ L.submoduleOf M) := Fintype.ofFinite _
  have hpull_fixed (l : V) (hl : l ∈ L) :
      N (F (star c) l) (t ∘ F c ∘ e.symm) = t ∘ F c ∘ e.symm := by
    rw [h.normalizedTranslate_comp_equiv he l t,
      (h.mem_thetaSpace_appellHumbertData_iff.mp ht).2 ⟨F c l, h.map_mem c hl⟩]
  have hdiff : Differentiable ℂ (h.averagedPullback c e t) := by
    rw [averagedPullback_apply]
    exact Differentiable.sum fun z _ ↦ h.appellHumbertData.differentiable_normalizedTranslate (F β)
      _ ((differentiable_of_mem_thetaSpace ht).comp
        ((F c).differentiable.comp e.symm.differentiable))
  have hinv (l : L) : N l (h.averagedPullback c e t) = h.averagedPullback c e t := by
    have hl : F (star c) (e.symm l) = l := by rw [← he, e.apply_symm_apply]
    have hmem : e.symm l ∈ M := by
      rw [← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage]
      simp [hl]
    have hfs := h.normalizedTranslate_finsum_eq_smul hpull_fixed (1 : AddChar _ ℂ)
      Quotient.out Quotient.out_eq' ⟨e.symm l, hmem⟩
    -- With `ξ = 1`, each `ξ (-z) • _` simplifies by `one_apply` and `one_smul`.
    simp only [one_apply, one_smul, finsum_eq_sum_of_fintype, hl] at hfs
    rwa [averagedPullback_apply]
  exact (h.mem_thetaSpace_appellHumbertData_iff).mpr ⟨hdiff, hinv⟩

/-- When `F c` and `F (star c)` act trivially on `L^⊥ ⧸ L`, the averaged pull-back commutes with
normalised translations by `a ∈ L^⊥` on `h.appellHumbertData.thetaSpace`. -/
theorem averagedPullback_normalizedTranslate_of_mem_dualSubmodule [Module.Finite ℤ L]
    {c : R} {e : V ≃L[ℂ] V} (he : ∀ x, e x = F (star c) x)
    (hc_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F c a - a ∈ L)
    (hstar_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F (star c) a - a ∈ L)
    {a : V} (ha : a ∈ h.appellHumbertData.riemannForm.dualSubmodule L)
    {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace) :
    h.averagedPullback c e (N a t) = N a (h.averagedPullback c e t) := by
  set M := ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)
  have _ : Finite (M ⧸ L.submoduleOf M) := h.finite_quotient_comap_star he
  let _ : Fintype (M ⧸ L.submoduleOf M) := Fintype.ofFinite _
  have hcomm_term (z : M ⧸ L.submoduleOf M) (s : V → ℂ) :
      N (F (star c) z.out) (N (F (star c) a) s) = N (F (star c) a) (N (F (star c) z.out) s) := by
    refine h.appellHumbertData.normalizedTranslate_comm_of_exp_riemannForm_eq_one (F β) ?_ s
    have hE' : h.appellHumbertData.riemannForm (F (star c) a) (F (star c) z.out) =
        h.appellHumbertData.riemannForm a (F c (F (star c) z.out)) := by
      simp only [riemannForm_appellHumbertData_apply, h.apply_map, star_star]
    rw [hE']
    exact h.appellHumbertData.exp_riemannForm_eq_one_of_mem_dualSubmodule ha
      (h.map_mem c z.out.property)
  calc h.averagedPullback c e (N a t)
      = h.averagedPullback c e (N (F c a) t) := by
          rw [h.normalizedTranslate_eq_of_sub_mem_of_mem_thetaSpace ha (hc_dual a ha) ht]
    _ = N (F (star c) a) (h.averagedPullback c e t) := by
          rw [averagedPullback_apply, averagedPullback_apply, map_sum]
          exact Finset.sum_congr rfl fun z _ ↦ by
            rw [← h.normalizedTranslate_comp_equiv he a t, hcomm_term]
    _ = N a (h.averagedPullback c e t) :=
          h.normalizedTranslate_eq_of_sub_mem_of_mem_thetaSpace ha (hstar_dual a ha)
            (h.averagedPullback_mem_thetaSpace he ht)

/-- **Schur's lemma for the averaged pull-back**: on a finite-dimensional Hermitian torus `V ⧸ L`,
when `F c` and `F (star c)` act trivially on `L^⊥ ⧸ L`, the averaged pull-back acts on
`h.appellHumbertData.thetaSpace` as a scalar `μ : ℂ`. -/
theorem exists_averagedPullback_eq_smul [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] {c : R} {e : V ≃L[ℂ] V} (he : ∀ x, e x = F (star c) x)
    (hc_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F c a - a ∈ L)
    (hstar_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F (star c) a - a ∈ L) :
    ∃ μ : ℂ, ∀ t ∈ h.appellHumbertData.thetaSpace, h.averagedPullback c e t = μ • t := by
  let Q : Module.End ℂ h.appellHumbertData.thetaSpace :=
    (h.averagedPullback c e).restrict fun _ ht ↦ h.averagedPullback_mem_thetaSpace he ht
  have hQ_comm (a : h.appellHumbertData.riemannForm.dualSubmodule L) :
      Commute (h.appellHumbertData.twistedTranslateEnd a) Q := by
    refine LinearMap.ext fun t ↦ Subtype.ext ?_
    have htw := h.appellHumbertData.twistedTranslate_comp_of_normalizedTranslate_comm (F β) a
      (h.averagedPullback_normalizedTranslate_of_mem_dualSubmodule he hc_dual hstar_dual
        a.property t.property)
    simp only [mul_apply_eq_comp, Q, LinearMap.restrict_apply, coe_twistedTranslateEnd_apply]
    exact htw
  obtain ⟨μ, hμ⟩ := h.isPositive.exists_eq_smul_one_of_commute hQ_comm
  exact ⟨μ, fun t ht ↦ by
    have hval := congrArg Subtype.val (LinearMap.congr_fun hμ ⟨t, ht⟩)
    simp only [Q, LinearMap.restrict_apply, LinearMap.smul_apply, one_apply_eq_self,
      Submodule.coe_smul_of_tower] at hval
    exact hval⟩

end TauCeti.IsHermitianAction
