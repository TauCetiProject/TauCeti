/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction
import TauCeti.Algebra.Module.ZLattice.ComapIndex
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
`D.thetaSpace` (`exists_averagedPullback_eq_smul`). Translates by `F (star c) w` of an averaged
pull-back are computed term by term (`normalizedTranslate_averagedPullback`), and a scalar averaged
pull-back satisfies the difference identity
`mul_normalizedTranslate_eq_mul_normalizedTranslate_sub_sum`.

When `c` and `star c` are coprime and `F (star c)` acts trivially on `L^⊥ ⧸ L`, the scalars `μ` of
the averaged pull-back along `c` and `ν` of the one along `star c` satisfy
`ν μ = |det F c|² = #(c⁻¹ L ⧸ L)` (`mul_eq_normSq_det_of_averagedPullback_eq_smul`): composing the
two pull-backs gives a double sum of translates in which only the zero class of `(star c)⁻¹ L ⧸ L`
contributes (`sum_normalizedTranslate_eq_zero`).

## Provenance

Adapted from `New.ThetaTori.IsHermitianAction.averagedPullback`,
`averagedPullback_mem_thetaSpace`, `averagedPullback_normShift_of_mem_dualLattice`, and
`exists_averagedPullback_eq_smul` in `grh/src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean` of
grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), parameterized by an explicit equivalence `e : V ≃L[ℂ] V` for `F (star c)`.
`mul_normalizedTranslate_eq_mul_normalizedTranslate_sub_sum` is adapted from
`New.ThetaTori.IsHermitianAction.mul_normShift_eq_mul_normShift_sub_sum` in the same file.
`mul_eq_normSq_det_of_averagedPullback_eq_smul` is adapted from the composition step of
`New.ThetaTori.IsHermitianAction.exists_theta_identity` in the same file, and from
TauCetiProject/TauCeti#50483 by righi, rephrased with `averagedPullback`.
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
  have hfun : LinearMap.funLeft ℂ ℂ (F c ∘ e.symm) t = t ∘ F c ∘ e.symm :=
    funext fun x ↦ LinearMap.funLeft_apply ℂ ℂ (F c ∘ e.symm) t x
  simp only [averagedPullback, LinearMap.comp_apply, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    hfun]

private theorem averagedPullback_eq_zero_of_infinite (c : R) (e : V ≃L[ℂ] V)
    (hinf : Infinite (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)))) :
    h.averagedPullback c e = 0 := by
  have hne (z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V))) :
      N (F (star c) z.out) ≠ 0 := by
    intro h0
    have := congrFun (congrArg (fun f : (V → ℂ) →ₗ[ℂ] V → ℂ ↦ f (fun _ ↦ 1)) h0) 0
    simp [normalizedTranslate_apply, Complex.exp_ne_zero] at this
  have hsupp : (Function.support fun z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)) ↦
        N (F (star c) z.out)).Infinite := by
    rw [Set.eq_univ_of_forall fun z ↦ Function.mem_support.mpr (hne z)]
    exact Set.infinite_univ
  rw [averagedPullback, finsum_of_infinite_support hsupp, LinearMap.zero_comp]

/-- The averaged pull-back preserves `h.appellHumbertData.thetaSpace`. -/
theorem averagedPullback_mem_thetaSpace {c : R} {e : V ≃L[ℂ] V}
    (he : ∀ x, e x = F (star c) x) {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace) :
    h.averagedPullback c e t ∈ h.appellHumbertData.thetaSpace := by
  set M := ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)
  rcases finite_or_infinite (M ⧸ L.submoduleOf M) with _ | hinf
  · let _ : Fintype (M ⧸ L.submoduleOf M) := Fintype.ofFinite _
    have hpull_fixed (l : V) (hl : l ∈ L) :
        N (F (star c) l) (t ∘ F c ∘ e.symm) = t ∘ F c ∘ e.symm := by
      rw [h.normalizedTranslate_map_star_comp_symm he l t,
        (h.mem_thetaSpace_appellHumbertData_iff.mp ht).2 ⟨F c l, h.map_mem c hl⟩]
    have hdiff : Differentiable ℂ (h.averagedPullback c e t) := by
      rw [averagedPullback_apply]
      exact Differentiable.sum fun z _ ↦
        h.appellHumbertData.differentiable_normalizedTranslate (F β) _
          ((differentiable_of_mem_thetaSpace ht).comp
            ((F c).differentiable.comp e.symm.differentiable))
    have hinv (l : L) : N l (h.averagedPullback c e t) = h.averagedPullback c e t := by
      have hl : F (star c) (e.symm l) = l := by rw [← he, e.apply_symm_apply]
      have hfs := h.normalizedTranslate_sum_normalizedTranslate_eq hpull_fixed (hl ▸ l.property)
      rwa [hl, ← averagedPullback_apply] at hfs
    exact (h.mem_thetaSpace_appellHumbertData_iff).mpr ⟨hdiff, hinv⟩
  · rw [h.averagedPullback_eq_zero_of_infinite c e hinf, LinearMap.zero_apply]
    exact zero_mem _

/-- When `F c` and `F (star c)` fix the class of `a ∈ L^⊥` in `L^⊥ ⧸ L`, the averaged pull-back
commutes with the normalised translation by `a` on `h.appellHumbertData.thetaSpace`. -/
theorem averagedPullback_normalizedTranslate_of_mem_dualSubmodule
    {c : R} {e : V ≃L[ℂ] V} (he : ∀ x, e x = F (star c) x)
    {a : V} (ha : a ∈ h.appellHumbertData.riemannForm.dualSubmodule L)
    (hc_a : F c a - a ∈ L) (hstar_a : F (star c) a - a ∈ L)
    {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace) :
    h.averagedPullback c e (N a t) = N a (h.averagedPullback c e t) := by
  set M := ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)
  rcases finite_or_infinite (M ⧸ L.submoduleOf M) with _ | hinf
  · let _ : Fintype (M ⧸ L.submoduleOf M) := Fintype.ofFinite _
    have hcomm_term (z : M ⧸ L.submoduleOf M) (s : V → ℂ) :
        N (F (star c) z.out) (N (F (star c) a) s) =
          N (F (star c) a) (N (F (star c) z.out) s) := by
      refine h.appellHumbertData.normalizedTranslate_comm_of_exp_riemannForm_eq_one (F β) ?_ s
      rw [h.riemannForm_apply_map, star_star]
      exact h.appellHumbertData.exp_riemannForm_eq_one_of_mem_dualSubmodule ha
        (h.map_mem c z.out.property)
    calc h.averagedPullback c e (N a t)
        = h.averagedPullback c e (N (F c a) t) := by
            rw [h.normalizedTranslate_eq_of_sub_mem_of_mem_thetaSpace ha hc_a ht]
      _ = N (F (star c) a) (h.averagedPullback c e t) := by
            rw [averagedPullback_apply, averagedPullback_apply, map_sum]
            exact Finset.sum_congr rfl fun z _ ↦ by
              rw [← h.normalizedTranslate_map_star_comp_symm he a t, hcomm_term]
      _ = N a (h.averagedPullback c e t) :=
            h.normalizedTranslate_eq_of_sub_mem_of_mem_thetaSpace ha hstar_a
              (h.averagedPullback_mem_thetaSpace he ht)
  · simp [h.averagedPullback_eq_zero_of_infinite c e hinf]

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
    have htw := h.appellHumbertData.twistedTranslate_comm_of_normalizedTranslate_comm (F β) a
      (h.averagedPullback_normalizedTranslate_of_mem_dualSubmodule he a.property
        (hc_dual a a.property) (hstar_dual a a.property) t.property)
    simp only [mul_apply_eq_comp, Q, LinearMap.restrict_apply, coe_twistedTranslateEnd_apply]
    exact htw
  obtain ⟨μ, hμ⟩ := h.isPositive.exists_eq_smul_one_of_commute hQ_comm
  exact ⟨μ, fun t ht ↦ by
    have hval := congrArg Subtype.val (LinearMap.congr_fun hμ ⟨t, ht⟩)
    simp only [Q, LinearMap.restrict_apply, LinearMap.smul_apply, one_apply_eq_self,
      Submodule.coe_smul_of_tower] at hval
    exact hval⟩

/-- A normalised translation by `F (star c) w` of an averaged pull-back, term by term: with `e`
representing `F (star c)`, it is `∑ z, N_{F c w} (N_{F c z.out} s) ∘ F c ∘ e⁻¹`. -/
theorem normalizedTranslate_averagedPullback {c : R} {e : V ≃L[ℂ] V}
    (he : ∀ x, e x = F (star c) x)
    [Fintype (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)))] (w : V) (s : V → ℂ) :
    N (F (star c) w) (h.averagedPullback c e s) =
      ∑ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
          L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
        N (F c w) (N (F c z.out) s) ∘ F c ∘ e.symm := by
  rw [averagedPullback_apply, map_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [h.normalizedTranslate_map_star_comp_symm he, h.normalizedTranslate_map_star_comp_symm he]

/-- **Difference formula for a scalar averaged pull-back**: given
`h.averagedPullback c e f = μ • f` on `f ∈ h.appellHumbertData.thetaSpace` (with `e` representing
`F (star c)`), for any `g` with `F c g ∈ L` and any `q : V`,
`μ * N_{F (star c) q} f 0` differs from `μ * N_{F (star c) q} (N_{F (star c) g} f) 0` by the
sum over `z ∈ (star c)⁻¹ L ⧸ L` of
`(exp (2πi E (F c z.out, F c g)) - 1) * N_{F c q} (N_{F c z.out} f) 0`. -/
theorem mul_normalizedTranslate_eq_mul_normalizedTranslate_sub_sum {c : R} {e : V ≃L[ℂ] V}
    (he : ∀ x, e x = F (star c) x)
    [Fintype (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)))]
    {μ : ℂ} {f : V → ℂ} (hf : f ∈ h.appellHumbertData.thetaSpace)
    (hid : h.averagedPullback c e f = μ • f) {g : V} (hg : F c g ∈ L) (q : V) :
    μ * N (F (star c) q) f 0 =
      μ * N (F (star c) q) (N (F (star c) g) f) 0 -
        ∑ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
            L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
          ((Circle.exp (2 * π *
              h.appellHumbertData.riemannForm (F c z.out) (F c g)) : ℂ) - 1) *
            N (F c q) (N (F c z.out) f) 0 := by
  -- Translate `hid` by `F (star c) q`, and by `F (star c) q` after `F (star c) g`; evaluate at `0`.
  have hplain := congrFun (congrArg (N (F (star c) q)) hid) 0
  have hmoved := congrFun (congrArg (fun s ↦ N (F (star c) q) (N (F (star c) g) s)) hid) 0
  simp only [h.normalizedTranslate_averagedPullback he,
    h.normalizedTranslate_normalizedTranslate_of_mem_thetaSpace hf hg, map_sum, map_smul,
    h.normalizedTranslate_map_star_comp_symm he, Finset.sum_apply, comp_apply, map_zero,
    Pi.smul_apply, smul_eq_mul] at hplain hmoved
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  linear_combination hmoved - hplain

/-- With `e'` representing `F c`, the averaged pull-back along `star c` is the sum over
`k ∈ c⁻¹ L ⧸ L` of `N_{F c k.out} (t ∘ F (star c) ∘ e'⁻¹)`. -/
private theorem averagedPullback_star_apply (c : R) (e' : V ≃L[ℂ] V)
    [Fintype (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))] (t : V → ℂ) :
    h.averagedPullback (star c) e' t =
      ∑ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
          L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)),
        N (F c k.out) (t ∘ F (star c) ∘ e'.symm) := by
  -- `star (star c)` is only propositionally `c`, so generalise it before unfolding.
  have key : ∀ d : R, d = star (star c) →
      ∀ [Fintype (ZLattice.comap ℂ L (F d : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F d : V →ₗ[ℂ] V)))],
      h.averagedPullback (star c) e' t =
        ∑ k : ZLattice.comap ℂ L (F d : V →ₗ[ℂ] V) ⧸
            L.submoduleOf (ZLattice.comap ℂ L (F d : V →ₗ[ℂ] V)),
          N (F d k.out) (t ∘ F (star c) ∘ e'.symm) := by
    rintro d rfl _
    exact h.averagedPullback_apply (star c) e' t
  exact key c (star_star c).symm

/-- On a theta function `t`, the double sum over `z ∈ (star c)⁻¹ L ⧸ L` and `k ∈ c⁻¹ L ⧸ L` of
`N_{F c k.out} (N_{F c z.out} t)` is `#(c⁻¹ L ⧸ L) • t`: only `z = 0` contributes. -/
private theorem sum_sum_normalizedTranslate_eq_card_smul {c : R}
    (hsurj : ∀ l ∈ L, ∃ v, F c v = l)
    (hstar_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F (star c) a - a ∈ L)
    (hcop : IsCoprime c (star c))
    [Fintype (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))]
    [Fintype (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)))]
    {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace) :
    ∑ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
      ∑ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
          L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)),
        N (F c k.out) (N (F c z.out) t) =
      (Fintype.card (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))) : ℂ) • t := by
  have hfix {l : V} (hl : l ∈ L) : N l t = t :=
    (h.mem_thetaSpace_appellHumbertData_iff.mp ht).2 ⟨l, hl⟩
  rw [Finset.sum_eq_single 0 (fun z _ hz ↦ funext fun x ↦ by
      simpa only [Finset.sum_apply, Pi.zero_apply] using
        h.sum_normalizedTranslate_eq_zero hsurj hstar_dual hcop ht hz x)
    (fun h0 ↦ absurd (Finset.mem_univ _) h0)]
  have h0 : ((0 : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V))).out : V) ∈ L :=
    Submodule.mem_comap.mp <| (Submodule.Quotient.mk_eq_zero _).mp <|
      Submodule.Quotient.mk_out (0 : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)))
  rw [hfix (h.map_mem c h0),
    Finset.sum_congr rfl fun k _ ↦ hfix k.out.property,
    Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

/-- **The scalars of the averaged pull-backs along `c` and `star c`**: on a finite-dimensional
Hermitian torus `V ⧸ L`, let `c` and `star c` be coprime and let `F (star c)` act trivially on
`L^⊥ ⧸ L`. If the averaged pull-back along `c` (with `e` representing `F (star c)`) acts on
`h.appellHumbertData.thetaSpace` as `μ`, and the one along `star c` (with `e'` representing `F c`)
acts as `ν`, then `ν μ = |det F c|²`, which is `#(c⁻¹ L ⧸ L)`. -/
theorem mul_eq_normSq_det_of_averagedPullback_eq_smul [FiniteDimensional ℂ V]
    [DiscreteTopology L] [IsZLattice ℝ L] {c : R} {e e' : V ≃L[ℂ] V}
    (he : ∀ x, e x = F (star c) x) (he' : ∀ x, e' x = F c x) (hcop : IsCoprime c (star c))
    (hstar_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F (star c) a - a ∈ L)
    {μ ν : ℂ} (hμ : ∀ t ∈ h.appellHumbertData.thetaSpace, h.averagedPullback c e t = μ • t)
    (hν : ∀ t ∈ h.appellHumbertData.thetaSpace, h.averagedPullback (star c) e' t = ν • t) :
    ν * μ = Complex.normSq (LinearMap.det (F c : V →ₗ[ℂ] V)) := by
  set M := ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)
  set K := ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)
  have he_symm (x : V) : e.symm (F (star c) x) = x := by rw [← he, e.symm_apply_apply]
  have he'_apply (x : V) : F c (e'.symm x) = x := by rw [← he', e'.apply_symm_apply]
  have _ : Finite (M ⧸ L.submoduleOf M) :=
    h.finite_quotient fun x y hxy ↦ e.injective (by rw [he, he, hxy])
  have _ : Finite (K ⧸ L.submoduleOf K) :=
    h.finite_quotient fun x y hxy ↦ e'.injective (by rw [he', he', hxy])
  let _ : Fintype (M ⧸ L.submoduleOf M) := Fintype.ofFinite _
  let _ : Fintype (K ⧸ L.submoduleOf K) := Fintype.ofFinite _
  obtain ⟨t, ht, ht0⟩ := h.isPositive.exists_mem_thetaSpace_ne_zero
  -- Pulled back along `F (star c) ∘ e'⁻¹`, the terms of the `μ`-sum become `N_{F c z.out} t`.
  have hpull : h.averagedPullback c e t ∘ F (star c) ∘ e'.symm =
      ∑ z : M ⧸ L.submoduleOf M, N (F c z.out) t := by
    funext x
    simp only [averagedPullback_apply, Finset.sum_apply, Function.comp_apply,
      h.normalizedTranslate_map_star_comp_symm he, he_symm, he'_apply]
    -- One sum is indexed through the `set` abbreviation `M`, the other through its unfolding.
    rfl
  -- Apply the `ν`-identity to `μ • t`, written as the averaged pull-back of `t` along `c`.
  have hsum : (Fintype.card (K ⧸ L.submoduleOf K) : ℂ) • t = (ν * μ) • t := by
    rw [mul_smul, ← hμ t ht, ← hν _ (h.averagedPullback_mem_thetaSpace he ht),
      h.averagedPullback_star_apply, hpull]
    simp only [map_sum]
    rw [Finset.sum_comm, h.sum_sum_normalizedTranslate_eq_card_smul
      (fun l _ ↦ ⟨e'.symm l, he'_apply l⟩) hstar_dual hcop ht]
  have hcard := ZLattice.natCard_quotient_comap_eq_normSq_det L (f := (F c : V →ₗ[ℂ] V))
    fun _ hl ↦ h.map_mem c hl
  rw [← hcard, Nat.card_eq_fintype_card, Complex.ofReal_natCast]
  exact (smul_left_injective ℂ ht0 hsum).symm

end TauCeti.IsHermitianAction
