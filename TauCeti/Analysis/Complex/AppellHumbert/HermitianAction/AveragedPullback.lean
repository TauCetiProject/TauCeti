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
`mul_normalizedTranslate_eq_mul_normalizedTranslate_sub_sum`. When `c` and `star c` are coprime
and `F (star c)` acts trivially on `L^⊥ ⧸ L`, the scalars `μ` and `ν` of the averaged pull-backs
along `c` and `star c` satisfy `ν μ = |det F c|²`, the order of `c⁻¹ L ⧸ L`
(`mul_eq_normSq_det_of_averagedPullback_eq_smul`): the composite of the two averaged pull-backs is
the double sum of `TauCeti.IsHermitianAction.sum_normalizedTranslate_eq_zero`, in which only the
zero class survives.

## Provenance

Adapted from `New.ThetaTori.IsHermitianAction.averagedPullback`,
`averagedPullback_mem_thetaSpace`, `averagedPullback_normShift_of_mem_dualLattice`, and
`exists_averagedPullback_eq_smul` in `grh/src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean` of
grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), parameterized by an explicit equivalence `e : V ≃L[ℂ] V` for `F (star c)`.
`mul_normalizedTranslate_eq_mul_normalizedTranslate_sub_sum` is adapted from
`New.ThetaTori.IsHermitianAction.mul_normShift_eq_mul_normShift_sub_sum` in the same file, and
`mul_eq_normSq_det_of_averagedPullback_eq_smul` from the composition step of
`New.ThetaTori.IsHermitianAction.exists_theta_identity` there, where the composite is evaluated
pointwise inside the proof of the theta identity.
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

/-- The averaged pull-back along `star c`, with `e` representing `F c`, as a sum over
`c⁻¹ L ⧸ L`: `∑ k, N_{F c k.out} (s ∘ F (star c) ∘ e⁻¹)`. -/
private theorem averagedPullback_star_apply (c : R) (e : V ≃L[ℂ] V)
    [Fintype (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))] (s : V → ℂ) :
    h.averagedPullback (star c) e s =
      ∑ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
          L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)),
        N (F c k.out) (s ∘ F (star c) ∘ e.symm) := by
  have hfun : LinearMap.funLeft ℂ ℂ (F (star c) ∘ e.symm) s = s ∘ F (star c) ∘ e.symm :=
    funext fun x ↦ LinearMap.funLeft_apply ℂ ℂ (F (star c) ∘ e.symm) s x
  -- `averagedPullback_apply` cannot be used directly: its index type `(star (star c))⁻¹ L ⧸ L`
  -- must first be rewritten by `star_star`, so unfold `averagedPullback` to the `finsum` form.
  have key : h.averagedPullback (star c) e s =
      (∑ᶠ k : ZLattice.comap ℂ L (F (star (star c)) : V →ₗ[ℂ] V) ⧸
          L.submoduleOf (ZLattice.comap ℂ L (F (star (star c)) : V →ₗ[ℂ] V)),
        N (F (star (star c)) k.out)) (s ∘ F (star c) ∘ e.symm) := by
    simp only [averagedPullback, LinearMap.comp_apply, hfun]
  rw [star_star] at key
  rw [key, finsum_eq_sum_of_fintype, LinearMap.sum_apply]

/-- **The averaged pull-backs along `c` and `star c` compose to `|det F c|²`.** On a
finite-dimensional Hermitian torus `V ⧸ L`, let `c` and `star c` be coprime, with `F (star c)`
acting trivially on `L^⊥ ⧸ L`, and let `e`, `e'` represent `F (star c)` and `F c`. If the averaged
pull-backs along `c` and `star c` act on `h.appellHumbertData.thetaSpace` as the scalars `μ` and
`ν`, then `ν μ = |det F c|²`, the order of `c⁻¹ L ⧸ L`. -/
theorem mul_eq_normSq_det_of_averagedPullback_eq_smul [FiniteDimensional ℂ V]
    [DiscreteTopology L] [IsZLattice ℝ L] {c : R} {e e' : V ≃L[ℂ] V}
    (he : ∀ x, e x = F (star c) x) (he' : ∀ x, e' x = F c x) (hcop : IsCoprime c (star c))
    (hstar_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F (star c) a - a ∈ L)
    {μ ν : ℂ} (hμ : ∀ t ∈ h.appellHumbertData.thetaSpace, h.averagedPullback c e t = μ • t)
    (hν : ∀ t ∈ h.appellHumbertData.thetaSpace, h.averagedPullback (star c) e' t = ν • t) :
    ν * μ = Complex.normSq (LinearMap.det (F c : V →ₗ[ℂ] V)) := by
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have hinj {a : R} {f : V ≃L[ℂ] V} (hf : ∀ x, f x = F a x) : Function.Injective (F a) :=
    fun x y hxy ↦ f.injective (by rw [hf, hf, hxy])
  have := h.finite_quotient (hinj he)
  have := h.finite_quotient (hinj he')
  let _ := Fintype.ofFinite (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
    L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))
  let _ := Fintype.ofFinite (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
    L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)))
  obtain ⟨t, ht, ht0⟩ := h.isPositive.exists_mem_thetaSpace_ne_zero
  have hfix {u : V} (hu : u ∈ L) : N u t = t :=
    (h.mem_thetaSpace_appellHumbertData_iff.mp ht).2 ⟨u, hu⟩
  -- Pulled back along `F (star c) ∘ e'⁻¹`, the terms of the averaged pull-back along `c` become
  -- the translates `N_{F c z.out} t`.
  have hcomp : (∑ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
      N (F (star c) z.out) (t ∘ F c ∘ e.symm)) ∘ F (star c) ∘ e'.symm =
      ∑ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
          L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)), N (F c z.out) t := by
    funext x
    simp only [Function.comp_apply, Finset.sum_apply, h.normalizedTranslate_map_star_comp_symm he]
    have he_symm (y : V) : e.symm (F (star c) y) = y := by rw [← he, e.symm_apply_apply]
    have he'_symm (y : V) : F c (e'.symm y) = y := by rw [← he', e'.apply_symm_apply]
    simp only [he_symm, he'_symm]
  -- The composite is the double sum `∑ z, ∑ k, N_{F c k.out} (N_{F c z.out} t)`, in which only the
  -- zero class `z` survives.
  have hcomposite : h.averagedPullback (star c) e' (h.averagedPullback c e t) =
      ((Fintype.card (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))) : ℕ) : ℂ) • t := by
    rw [averagedPullback_star_apply, averagedPullback_apply, hcomp]
    simp only [map_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single 0
      (fun z _ hz ↦ funext fun x ↦ by
        rw [Finset.sum_apply]
        exact h.sum_normalizedTranslate_eq_zero
          (fun l _ ↦ ⟨e'.symm l, by rw [← he', e'.apply_symm_apply]⟩) hstar_dual hcop ht hz x)
      (fun h0 ↦ absurd (Finset.mem_univ _) h0)]
    have h0 : ((0 : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V))).out : V) ∈ L :=
      (Submodule.Quotient.mk_eq_zero
        (L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)))).mp
        (Submodule.Quotient.mk_out 0)
    rw [hfix (h.map_mem c h0), Finset.sum_congr rfl fun k _ ↦ hfix k.out.property,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hμ t ht, map_smul, hν t ht, smul_smul] at hcomposite
  have hcard := ZLattice.natCard_quotient_comap_eq_normSq_det L (f := (F c : V →ₗ[ℂ] V))
    (fun _ hl ↦ h.map_mem c hl)
  rw [mul_comm, smul_left_injective ℂ ht0 hcomposite, ← Nat.card_eq_fintype_card, ← hcard,
    Complex.ofReal_natCast]

end TauCeti.IsHermitianAction
