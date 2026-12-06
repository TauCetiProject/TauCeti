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
`D.thetaSpace` (`exists_averagedPullback_eq_smul`). For coprime `c` and `star c`, off-diagonal
double sums vanish (`mem_dualSubmodule_of_sum_normalizedTranslate_ne_zero`,
`sum_normalizedTranslate_eq_zero`), and a scalar averaged pull-back satisfies the difference
identity `mul_normalizedTranslate_eq_mul_normalizedTranslate_sub_sum`.

## Provenance

Adapted from `New.ThetaTori.IsHermitianAction.averagedPullback`,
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
      have hmem : e.symm l ∈ M := by
        rw [← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage]
        simp [hl]
      have hfs := h.normalizedTranslate_finsum_eq_smul hpull_fixed (1 : AddChar _ ℂ)
        Quotient.out Quotient.out_eq' ⟨e.symm l, hmem⟩
      -- With `ξ = 1`, each `ξ (-z) • _` simplifies by `one_apply` and `one_smul`.
      simp only [one_apply, one_smul, finsum_eq_sum_of_fintype, hl] at hfs
      rwa [averagedPullback_apply]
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

/-- On `t ∈ h.appellHumbertData.thetaSpace`, averaging `N_{F c k.out}` over `k ∈ c⁻¹ L ⧸ L`
applied to `N_w t` scales `N_w t` by the character sum `∑ k, exp (2πi E (w, F c k.out))`. -/
theorem sum_normalizedTranslate_eq_smul (c : R) (w : V)
    {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace)
    [Fintype (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))] :
    ∑ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)), N (F c k.out) (N w t) =
      (∑ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)),
        (Circle.exp (2 * π * h.appellHumbertData.riemannForm w (F c k.out)) : ℂ)) • N w t := by
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h.appellHumbertData.normalizedTranslate_normalizedTranslate_eq_smul_swap,
    (h.mem_thetaSpace_appellHumbertData_iff.mp ht).2 ⟨F c k.out, k.out.property⟩]

/-- If `e : V ≃L[ℂ] V` represents `F c`, `F (star c) w ∈ L`, and the character sum
`∑ k : c⁻¹ L ⧸ L, N_{F c k.out} (N_w t) x` is nonzero for some `t ∈ h.appellHumbertData.thetaSpace`
and `x : V`, then `w` lies in the dual lattice `L^⊥`. -/
theorem mem_dualSubmodule_of_sum_normalizedTranslate_ne_zero {c : R} {e : V ≃L[ℂ] V}
    (he : ∀ x, e x = F c x) {w : V} (hkilled : F (star c) w ∈ L)
    {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace)
    [Fintype (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))]
    {x : V}
    (hne : ∑ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)),
      N (F c k.out) (N w t) x ≠ 0) :
    w ∈ h.appellHumbertData.riemannForm.dualSubmodule L := by
  have hfixed (l : V) (hl : l ∈ L) : N (F c l) (N w t) = N w t := by
    have hE : h.appellHumbertData.riemannForm w (F c l) =
        h.appellHumbertData.riemannForm (F (star c) w) l := by
      simp only [riemannForm_appellHumbertData_apply, h.apply_map, star_star]
    obtain ⟨n, hn⟩ := h.appellHumbertData.exists_riemannForm_eq_intCast ⟨_, hkilled⟩ ⟨l, hl⟩
    have hph : Circle.exp (2 * π * h.appellHumbertData.riemannForm w (F c l)) = 1 := by
      rw [hE, hn, Circle.exp_eq_one]; exact ⟨n, by ring⟩
    rw [h.appellHumbertData.normalizedTranslate_comm_of_exp_riemannForm_eq_one (F β) hph,
      (h.mem_thetaSpace_appellHumbertData_iff.mp ht).2 ⟨F c l, h.map_mem c hl⟩]
  have hsum_eq := h.sum_normalizedTranslate_eq_smul c w ht
  rw [← h.appellHumbertData.riemannChar_eq_one_iff]
  ext ⟨l, hl⟩
  have hl_eq : F c (e.symm l) = l := by rw [← he, e.apply_symm_apply]
  have hmem : e.symm l ∈ ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) := by
    rw [← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage]; simp [hl_eq, hl]
  have hfs := h.normalizedTranslate_finsum_eq_smul hfixed (1 : AddChar _ ℂ)
    Quotient.out Quotient.out_eq' ⟨e.symm l, hmem⟩
  simp only [one_apply, one_smul, finsum_eq_sum_of_fintype, hl_eq] at hfs
  rw [hsum_eq, map_smul, h.appellHumbertData.normalizedTranslate_normalizedTranslate_eq_smul_swap,
    (h.mem_thetaSpace_appellHumbertData_iff.mp ht).2 ⟨l, hl⟩] at hfs
  have hval := congrFun hfs x
  have hne' : (∑ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)),
      (Circle.exp (2 * π * h.appellHumbertData.riemannForm w (F c k.out)) : ℂ)) * N w t x ≠ 0 := by
    have hx := congrFun hsum_eq x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx; exact hx ▸ hne
  simp only [Pi.smul_apply, smul_eq_mul] at hval
  have hcoe : (Circle.exp (2 * π * h.appellHumbertData.riemannForm w l) : ℂ) = 1 :=
    (mul_eq_right₀ hne').mp (by linear_combination hval)
  rw [AppellHumbertData.riemannChar_apply, one_apply]
  exact hcoe.trans Circle.coe_one.symm

/-- **Vanishing of off-diagonal double sums**: when `c` and `star c` are coprime, `e : V ≃L[ℂ] V`
represents `F c`, `F (star c)` acts trivially on `L^⊥ ⧸ L`, and `z ≠ 0` lies in
`(star c)⁻¹ L ⧸ L`, the sum over `k ∈ c⁻¹ L ⧸ L` of `N_{F c k.out} (N_{F c z.out} t) x` vanishes
for every `t ∈ h.appellHumbertData.thetaSpace` and `x : V`. -/
theorem sum_normalizedTranslate_eq_zero {c : R} {e : V ≃L[ℂ] V}
    (he : ∀ x, e x = F c x)
    (hstar_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F (star c) a - a ∈ L)
    (hc : IsCoprime c (star c)) {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace)
    [Fintype (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))]
    {z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V))}
    (hz : z ≠ 0) (x : V) :
    ∑ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)),
      N (F c k.out) (N (F c z.out) t) x = 0 := by
  by_contra hne
  have hkilled : F (star c) (F c z.out) ∈ L := by
    have hcomm : F (star c) (F c z.out) = F c (F (star c) z.out) := by
      simpa only [mul_apply_eq_comp] using DFunLike.congr_fun ((Commute.all (star c) c).map F).eq _
    rw [hcomm]; exact h.map_mem c z.out.property
  have hdual := h.mem_dualSubmodule_of_sum_normalizedTranslate_ne_zero he hkilled ht hne
  have hcz : F c z.out ∈ L := (L.sub_mem_iff_right hkilled).mp (hstar_dual _ hdual)
  obtain ⟨a, b, hab⟩ := hc
  have hz_mem : (z.out : V) ∈ L := by
    have hcomb : F (a * c + b * star c) z.out ∈ L := by
      simp only [map_add, map_mul, add_apply, mul_apply_eq_comp]
      exact add_mem (h.map_mem a hcz) (h.map_mem b z.out.property)
    simpa only [hab, map_one, one_apply_eq_self] using hcomb
  exact hz (by
    rw [← Submodule.Quotient.mk_out z]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hz_mem)

/-- **Difference formula for a scalar averaged pull-back**: given
`h.averagedPullback c e f = μ • f` on `f ∈ h.appellHumbertData.thetaSpace` (with `e` representing
`F (star c)`), for any `g` with `F c g ∈ L` and any `q : V`,
`μ * N_{F (star c) q} f 0` differs from `μ * N_{F (star c) q} (N_{F (star c) g} f) 0` by the
sum over `z ∈ (star c)⁻¹ L ⧸ L` of
`(exp (2πi E (F c g, F c z.out)) - 1) * N_{F c q} (N_{F c z.out} f) 0`. -/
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
  have hplain : ∑ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
      N (F c q) (N (F c z.out) f) 0 = μ * N (F (star c) q) f 0 := by
    have h0 := congrArg (fun s : V → ℂ ↦ N (F (star c) q) s 0) hid
    rw [averagedPullback_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [h.normalizedTranslate_map_star_comp_symm he z.out f,
      h.normalizedTranslate_map_star_comp_symm he q,
      Function.comp_apply, Function.comp_apply, map_zero, map_zero]
  have hmoved : ∑ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
      (Circle.exp (2 * π * h.appellHumbertData.riemannForm (F c z.out) (F c g)) : ℂ) *
        N (F c q) (N (F c z.out) f) 0 =
      μ * N (F (star c) q) (N (F (star c) g) f) 0 := by
    have h0 := congrArg (fun s : V → ℂ ↦ N (F (star c) q) (N (F (star c) g) s) 0) hid
    rw [averagedPullback_apply, map_sum, map_sum, map_smul, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [h.normalizedTranslate_map_star_comp_symm he z.out f,
      h.normalizedTranslate_map_star_comp_symm he g,
      h.normalizedTranslate_map_star_comp_symm he q,
      h.appellHumbertData.normalizedTranslate_normalizedTranslate_eq_smul_swap (F β) (F c g),
      (h.mem_thetaSpace_appellHumbertData_iff.mp hf).2 ⟨F c g, hg⟩, map_smul, Function.comp_apply,
      Function.comp_apply, map_zero, map_zero, Pi.smul_apply, smul_eq_mul]
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hmoved, hplain, sub_sub_cancel]

end TauCeti.IsHermitianAction
