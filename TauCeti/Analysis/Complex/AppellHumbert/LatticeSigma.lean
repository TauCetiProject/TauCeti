/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.ComplexLattice
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.ReducedSigma
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.GroupTheory.IndexNSmul
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Complex.AppellHumbert.BasePoints
import TauCeti.Analysis.Complex.AppellHumbert.Frobenius
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair

/-!
# Theta functions of one variable and the sigma function of a lattice

Let `Λ ⊂ ℂ` be a lattice with Hermitian form `H` and Riemann form `E = Im H`
(`ZLattice.hermitianForm`), and let `χ` be an Appell–Humbert multiplier for `H`. The theta
functions of degree `m` for `χ` are the elements of `Th_m(Λ, χ)`, the theta space of the datum
`m • ZLattice.appellHumbertData Λ χ hχ`.

* **Dimension.** The lattice is its own dual for `E`
  (`ZLattice.mem_of_forall_im_hermitianForm_eq_intCast`), so the dual of `Λ` for `m E` is
  `m⁻¹ Λ` (`ZLattice.mem_dualSubmodule_riemannForm_nsmul_appellHumbertData_iff`), of index `m²`.
  Frobenius' dimension formula then gives `dim Th_m(Λ, χ) = m` for `m ≥ 1`
  (`ZLattice.finrank_thetaSpace_nsmul_appellHumbertData`).
* **Zeros.** For a period pair `L` with lattice `Λ` and a nonzero `f ∈ Th_1(Λ, χ)` with
  `f (0) = 0`, the function `℘ f²`, extended to `Λ` by `f′ (l)²` (`PeriodPair.weierstrassPMulSq`),
  is entire and lies in `Th_2(Λ, χ)`; with `f²` it spans that space of dimension two
  (`PeriodPair.thetaSpace_two_eq_span_weierstrassPMulSq`). Since `Th_2(Λ, χ)` has no base
  point, the zeros of `f` are exactly the points of `Λ`
  (`ZLattice.apply_eq_zero_iff_mem_of_mem_thetaSpace`) and they are simple
  (`ZLattice.deriv_ne_zero_of_mem_thetaSpace`).
* **The sigma function.** The sigma function `σ_Λ` of the lattice is the reduced sigma function
  `PeriodPair.reducedSigma`, an element of `Th_1(Λ, ε)` with derivative `1` at `0`
  (`PeriodPair.reducedSigma_mem_thetaSpace_sigmaSignData`, `PeriodPair.deriv_reducedSigma_zero`).
  As `Th_1(Λ, ε)` is a line (`ZLattice.finrank_thetaSpace_sigmaSignData`), every element of it is
  a multiple of `σ_Λ` (`PeriodPair.eq_deriv_smul_reducedSigma_of_mem_thetaSpace_sigmaSignData`),
  so `σ_Λ` is the only element with derivative `1` at `0`
  (`PeriodPair.eq_reducedSigma_of_mem_thetaSpace_sigmaSignData`), and every element is odd
  (`ZLattice.apply_neg_of_mem_thetaSpace_sigmaSignData`). The Weierstrass product also belongs to
  `Th_1(Λ, ε)` exactly when the sigma correction `s₂` vanishes
  (`PeriodPair.weierstrassSigma_mem_thetaSpace_sigmaSignData_iff`). The addition and duplication
  formulas of `σ_Λ` are `PeriodPair.reducedSigma_add_mul_reducedSigma_sub` and
  `PeriodPair.reducedSigma_two_mul`.

## Main results

* `ZLattice.finrank_thetaSpace_nsmul_appellHumbertData`: `dim Th_m(Λ, χ) = m` for `m ≠ 0`.
* `PeriodPair.weierstrassPMulSq_mem_thetaSpace`,
  `PeriodPair.thetaSpace_two_eq_span_weierstrassPMulSq`: `Th_2(Λ, χ)` is spanned by `℘ f²`
  and `f²`.
* `ZLattice.apply_eq_zero_iff_mem_of_mem_thetaSpace`,
  `ZLattice.deriv_ne_zero_of_mem_thetaSpace`: the zeros of `f` are the points of `Λ`, all simple.
* `PeriodPair.eq_reducedSigma_of_mem_thetaSpace_sigmaSignData`,
  `ZLattice.exists_mem_thetaSpace_sigmaSignData_deriv_eq_one`,
  `ZLattice.eq_of_mem_thetaSpace_sigmaSignData_of_deriv_eq_one`,
  `ZLattice.apply_neg_of_mem_thetaSpace_sigmaSignData`: the sigma function is the only
  normalised element of `Th_1(Λ, ε)`, and every element of `Th_1(Λ, ε)` is odd.
* `PeriodPair.weierstrassSigma_mem_thetaSpace_sigmaSignData_iff` characterises membership of
  the Weierstrass product in `Th_1(Λ, ε)` by `s₂ = 0`.
* `PeriodPair.eq_deriv_smul_weierstrassSigma`: an entire function with the quasi-periodicity of
  the Weierstrass `σ` function at both periods of a period pair is `F′(0) σ`.

## Provenance

Adapted from `New.addSubgroupOf_dualLattice_nsmul_eq_range`,
`New.IsAppellHumbert.finrank_thetaSpace_nsmul`, `PeriodPair.weierstrassPMulSq`,
`New.differentiable_weierstrassPMulSq`, `New.weierstrassPMulSq_mem_thetaSpace`,
`New.linearIndependent_sq_weierstrassPMulSq`, `New.IsAppellHumbert.thetaSpace_two_eq_span_pair`,
`New.IsAppellHumbert.theta_eq_zero_iff_mem_lattice`, `New.IsAppellHumbert.deriv_theta_ne_zero`
and `New.exists_odd_mem_thetaSpace_deriv_eq_one` (file `src/Lib/CM/Sigma/Basic.lean`) in
grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). There the sigma function is a chosen odd normalised theta function; here it is
Tau Ceti's reduced sigma function, the data are the Appell–Humbert data of
`TauCeti.AppellHumbertData`, the dimension formula comes from Tau Ceti's
`TauCeti.AppellHumbertData.IsPositive.finrank_thetaSpace_sq` and the absence of base points from
`TauCeti.AppellHumbertData.exists_mem_thetaSpace_nsmul_apply_ne_zero`.

## References

* A. Weil, *Elliptic Functions according to Eisenstein and Kronecker*, Springer, 1976.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009, VI;
  *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, Springer, 1994, I.5.
* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, 2nd ed., Springer, 2004, Chapter 3.
-/

public section

open Complex Module Set Submodule TauCeti ZLattice
open scoped Real ComplexConjugate

namespace ZLattice

variable {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ]

variable {χ : Λ → Circle} (hχ : IsAppellHumbertMultiplier Λ χ)

/-! ### The dimension of the theta spaces -/

/-- The Riemann form of `m • (H, χ)` is `E (m x, y)`. -/
private theorem riemannForm_nsmul_appellHumbertData (m : ℕ) (x y : ℂ) :
    (m • appellHumbertData Λ χ hχ).riemannForm x y = (hermitianForm Λ ((m : ℂ) * x) y).im := by
  rw [map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply,
    riemannForm_appellHumbertData_apply, im_hermitianForm]
  simp [mul_assoc, mul_div_assoc]

/-- **The dual lattice of degree `m`**: the dual of `Λ` for the Riemann form of `m • (H, χ)` is
`{x | m x ∈ Λ}`, that is `m⁻¹ Λ` for `m ≠ 0`. -/
theorem mem_dualSubmodule_riemannForm_nsmul_appellHumbertData_iff {m : ℕ} {x : ℂ} :
    x ∈ (m • appellHumbertData Λ χ hχ).riemannForm.dualSubmodule Λ ↔ (m : ℂ) * x ∈ Λ := by
  simp only [LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_one,
    riemannForm_nsmul_appellHumbertData, algebraMap_int_eq, eq_intCast]
  refine ⟨fun h ↦ mem_of_forall_im_hermitianForm_eq_intCast fun l hl ↦ ?_, fun h l hl ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h l hl
    exact ⟨n, hn.symm⟩
  · obtain ⟨n, hn⟩ := exists_im_hermitianForm_eq_intCast Λ ⟨_, h⟩ ⟨l, hl⟩
    exact ⟨n, hn.symm⟩

/-- **The dimension of the theta spaces in one variable**: for `m ≠ 0`, the theta functions of
degree `m` for an Appell–Humbert multiplier `χ` form a space of dimension `m`. This is Frobenius'
dimension formula `(dim Θ)² = [Λ^⊥ : Λ]` for `m • (H, χ)`, whose dual lattice is `m⁻¹ Λ`. -/
theorem finrank_thetaSpace_nsmul_appellHumbertData {m : ℕ} (hm : m ≠ 0) :
    finrank ℂ (m • appellHumbertData Λ χ hχ).thetaSpace = m := by
  set D := m • appellHumbertData Λ χ hχ
  have hD : D.IsPositive := (isPositive_appellHumbertData hχ).nsmul hm
  set Λ' := D.riemannForm.dualSubmodule Λ
  have hmem (x : Λ') : (m : ℂ) * x ∈ Λ :=
    (mem_dualSubmodule_riemannForm_nsmul_appellHumbertData_iff hχ).mp x.property
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  -- Multiplication by `m` is an isomorphism `Λ' ≃ Λ`, so `Λ'` is free of rank two.
  let e : Λ' ≃ₗ[ℤ] Λ := LinearEquiv.ofBijective
    { toFun x := ⟨(m : ℂ) * x, hmem x⟩
      map_add' x y := by ext; simp [mul_add]
      map_smul' c x := by ext; simp [mul_left_comm] }
    ⟨fun x y hxy ↦ Subtype.ext (mul_left_cancel₀ hm' (congrArg Subtype.val hxy)), fun y ↦
      ⟨⟨(m : ℂ)⁻¹ * y, (mem_dualSubmodule_riemannForm_nsmul_appellHumbertData_iff hχ).mpr
        (by simp [mul_inv_cancel_left₀ hm'])⟩,
        Subtype.ext (mul_inv_cancel_left₀ hm' _)⟩⟩
  have : Module.Free ℤ Λ' := Module.Free.of_equiv e.symm
  have : Module.Finite ℤ Λ' := Module.Finite.equiv e.symm
  have hrank : finrank ℤ Λ' = 2 := by
    rw [e.finrank_eq, ZLattice.rank ℝ Λ, Complex.finrank_real_complex]
  -- `Λ = m Λ'` inside `Λ'`.
  have hsub : Λ.toAddSubgroup.addSubgroupOf Λ'.toAddSubgroup =
      (nsmulAddMonoidHom (α := Λ') m).range := by
    ext x
    simp only [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply,
      Submodule.mem_toAddSubgroup]
    refine ⟨fun hx ↦ ⟨e.symm ⟨x, hx⟩, Subtype.ext ?_⟩, ?_⟩
    · have h : (m : ℂ) * (e.symm ⟨x, hx⟩ : ℂ) = x :=
        congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      rw [Submodule.coe_smul_of_tower, nsmul_eq_mul]
      exact h
    · rintro ⟨y, rfl⟩
      simpa [nsmul_eq_mul] using hmem y
  have hidx : (nsmulAddMonoidHom (α := Λ') m).range.index = m ^ 2 := by
    rw [AddSubgroup.index_range_nsmul, hrank]
  exact Nat.pow_left_injective two_ne_zero <| hD.finrank_thetaSpace_sq.trans <| by
    rw [AddSubgroup.relIndex, hsub]
    exact hidx

variable (Λ) in
/-- The theta functions of degree one for the sign `ε` form a line. -/
theorem finrank_thetaSpace_sigmaSignData : finrank ℂ (sigmaSignData Λ).thetaSpace = 1 := by
  have := finrank_thetaSpace_nsmul_appellHumbertData
    (isAppellHumbertMultiplier_sigmaSign Λ) one_ne_zero
  rwa [one_nsmul, ← sigmaSignData_def] at this

end ZLattice

namespace PeriodPair

variable (L : PeriodPair)

/-! ### The function `℘ f²` -/

open Classical in
/-- The function `℘ f²` for the lattice of `L`, extended to the lattice by the value `f′ (l)²`.
For an entire `f` vanishing on the lattice it is entire
(`PeriodPair.differentiable_weierstrassPMulSq`). -/
noncomputable def weierstrassPMulSq (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z ∈ L.lattice then deriv f z ^ 2 else ℘[L] z * f z ^ 2

variable {L}

/-- On the lattice, `℘ f²` takes the value `f′ (l)²`. -/
theorem weierstrassPMulSq_of_mem {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ L.lattice) :
    L.weierstrassPMulSq f z = deriv f z ^ 2 := by
  simp [weierstrassPMulSq, hz]

/-- Off the lattice, `℘ f²` is the product of `℘` and `f²`. -/
theorem weierstrassPMulSq_of_notMem {f : ℂ → ℂ} {z : ℂ} (hz : z ∉ L.lattice) :
    L.weierstrassPMulSq f z = ℘[L] z * f z ^ 2 := by
  simp [weierstrassPMulSq, hz]

/-- For an entire `f` vanishing on the lattice, `℘ f²`, extended to the lattice by `f′ (l)²`, is
entire. -/
theorem differentiable_weierstrassPMulSq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h_zero : ∀ l ∈ L.lattice, f l = 0) : Differentiable ℂ (L.weierstrassPMulSq f) := by
  intro z
  by_cases hz : z ∈ L.lattice
  · -- Near `z`, `℘ (w) = 1 / (w - z)² - 1 / z² + ℘_z (w)` with `℘_z` analytic at `z`, and
    -- `f (w) / (w - z)` is the slope `dslope f z w`.
    have h_slope : AnalyticAt ℂ (dslope f z) z :=
      let ⟨_, hp⟩ := Differentiable.analyticAt hf z
      hp.dslope_fslope.analyticAt
    have h_except : AnalyticAt ℂ ℘[L - z] z := L.analyticAt_weierstrassPExcept z
    have near : L.weierstrassPMulSq f =ᶠ[nhds z]
        dslope f z ^ 2 - (z⁻¹ • f) ^ 2 + ℘[L - z] * f ^ 2 := by
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds z] with w hw
      obtain rfl | hwz := eq_or_ne w z
      · simp [weierstrassPMulSq_of_mem hz, h_zero w hz]
      · have hw' : w ∉ L.lattice := fun hw_mem ↦ hw ⟨hw_mem, hwz⟩
        have h_eq : dslope f z w = f w / (w - z) := by
          simp [dslope_of_ne f hwz, slope_def_field, h_zero z hz]
        simp only [weierstrassPMulSq_of_notMem hw', Pi.add_apply, Pi.sub_apply, Pi.pow_apply,
          Pi.mul_apply, Pi.smul_apply, smul_eq_mul, h_eq, ← L.weierstrassPExcept_add ⟨z, hz⟩ w]
        have : w - z ≠ 0 := sub_ne_zero.mpr hwz
        field_simp
        ring
    have hfz := Differentiable.analyticAt hf z
    exact ((h_slope.pow 2).sub ((analyticAt_const.smul hfz).pow 2) |>.add
      (h_except.mul (hfz.pow 2))).differentiableAt.congr_of_eventuallyEq near
  · have h_wp : AnalyticAt ℂ ℘[L] z := L.analyticOnNhd_weierstrassP z hz
    have near : L.weierstrassPMulSq f =ᶠ[nhds z] ℘[L] * f ^ 2 := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      exact weierstrassPMulSq_of_notMem hw
    exact (h_wp.mul ((Differentiable.analyticAt hf z).pow 2)).differentiableAt.congr_of_eventuallyEq
      near

/-! ### Theta functions vanishing at the origin -/

variable {χ : L.lattice → Circle} {hχ : IsAppellHumbertMultiplier L.lattice χ} {f : ℂ → ℂ}

/-- **`℘ f²` is a theta function of degree two**: for a theta function `f` of an Appell–Humbert
datum `D` on the lattice with `f (0) = 0`, the function `℘ f²`, extended to the lattice by
`f′ (l)²`, is a theta function of `2 • D`. In particular `f ∈ Th_1(Λ, χ)` gives `℘ f² ∈ Th_2(Λ, χ)`.
-/
theorem weierstrassPMulSq_mem_thetaSpace {D : AppellHumbertData L.lattice}
    (hf : f ∈ D.thetaSpace) (hf0 : f 0 = 0) :
    L.weierstrassPMulSq f ∈ (2 • D).thetaSpace := by
  have entire : Differentiable ℂ (L.weierstrassPMulSq f) :=
    differentiable_weierstrassPMulSq (AppellHumbertData.differentiable_of_mem_thetaSpace hf)
      fun _ hl ↦ AppellHumbertData.apply_coe_eq_zero_of_mem_thetaSpace hf hf0 ⟨_, hl⟩
  refine (AppellHumbertData.mem_thetaSpace_iff _).mpr ⟨entire, fun l ↦ ?_⟩
  have h_factor : Differentiable ℂ fun z ↦ (2 • D).factor l z := by
    simp only [AppellHumbertData.factor_def]
    fun_prop
  -- Both sides are entire in `z`, so it suffices to compare them off the lattice, where this is
  -- the square of the functional equation of `f` times the periodic `℘`.
  refine congrFun (L.eq_of_eqOn_compl_lattice
    (entire.comp (differentiable_id.add_const _)).continuous (h_factor.mul entire).continuous
    fun z hz ↦ ?_)
  have hzl : z + l ∉ L.lattice := by rwa [add_mem_cancel_right l.property]
  simp only [weierstrassPMulSq_of_notMem hzl,
    weierstrassPMulSq_of_notMem hz, L.weierstrassP_add_coe,
    AppellHumbertData.apply_add_of_mem_thetaSpace hf, AppellHumbertData.factor_nsmul]
  ring

/-- For an entire `f ≠ 0`, the functions `f²` and `℘ f²` (extended to the lattice by `f′ (l)²`)
are linearly independent. -/
theorem linearIndependent_sq_weierstrassPMulSq (hf : Differentiable ℂ f) (hf_ne : f ≠ 0) :
    LinearIndependent ℂ ![f ^ 2, L.weierstrassPMulSq f] := by
  -- If `℘ f² = c f²`, then `f` vanishes off the lattice wherever `℘ ≠ c`, so near the pole `0`;
  -- hence `f = 0`.
  rw [LinearIndependent.pair_iff' (pow_ne_zero 2 hf_ne)]
  intro c hc
  have vanishes (z : ℂ) (hz : z ∉ L.lattice) (hz_ne : ℘[L] z ≠ c) : f z = 0 := by
    have := congrFun hc z
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, weierstrassPMulSq_of_notMem hz] at this
    exact pow_eq_zero_iff two_ne_zero |>.mp
      ((mul_eq_mul_right_iff.mp this).resolve_left (Ne.symm hz_ne))
  have pole : Filter.Tendsto ℘[L] (nhdsWithin 0 {0}ᶜ) (Bornology.cobounded ℂ) :=
    tendsto_cobounded_of_meromorphicOrderAt_neg
      (by simp +decide [L.order_weierstrassP 0 (zero_mem _)])
  have frequently_zero : ∃ᶠ z in nhdsWithin 0 {0}ᶜ, f z = 0 :=
    ((pole.eventually_ne_cobounded c).and (L.eventually_notMem_lattice 0)).frequently.mono
      fun z hz ↦ vanishes z hz.2 hz.1
  exact hf_ne ((Differentiable.contDiff hf).analyticOnNhd.eq_of_frequently_eq analyticOnNhd_const
    frequently_zero)

/-- **The theta functions of degree two**: for a nonzero `f ∈ Th_1(Λ, χ)` with `f (0) = 0`,
`Th_2(Λ, χ)` is spanned by `℘ f²` (extended to the lattice by `f′ (l)²`) and `f²`. -/
theorem thetaSpace_two_eq_span_weierstrassPMulSq
    (hf : f ∈ (appellHumbertData L.lattice χ hχ).thetaSpace) (hf_ne : f ≠ 0) (hf0 : f 0 = 0) :
    (2 • appellHumbertData L.lattice χ hχ).thetaSpace = span ℂ {L.weierstrassPMulSq f, f ^ 2} := by
  -- `f²` and `℘ f²` are independent elements of a space of dimension two.
  set Θ₂ := (2 • appellHumbertData L.lattice χ hχ).thetaSpace
  have h_dim : finrank ℂ Θ₂ = 2 := finrank_thetaSpace_nsmul_appellHumbertData hχ two_ne_zero
  have : FiniteDimensional ℂ Θ₂ := .of_finrank_pos (by omega)
  have h_le : span ℂ {L.weierstrassPMulSq f, f ^ 2} ≤ Θ₂ := span_le.mpr <|
    pair_subset (weierstrassPMulSq_mem_thetaSpace hf hf0)
      (by simpa using AppellHumbertData.pow_mem_thetaSpace_nsmul hf 2)
  have h_ind := linearIndependent_sq_weierstrassPMulSq (L := L)
    (AppellHumbertData.differentiable_of_mem_thetaSpace hf) hf_ne
  have h_span : finrank ℂ (span ℂ {L.weierstrassPMulSq f, f ^ 2}) = 2 := by
    rw [pair_comm, ← Matrix.range_cons_cons_empty (f ^ 2) (L.weierstrassPMulSq f) ![],
      finrank_span_eq_card h_ind, Fintype.card_fin]
  exact (eq_of_le_of_finrank_le h_le (by omega)).symm

/-- `℘ f²` (extended to the lattice by `f′ (l)²`) does not vanish where `f` does. -/
private theorem weierstrassPMulSq_ne_zero (hf : f ∈ (appellHumbertData L.lattice χ hχ).thetaSpace)
    (hf_ne : f ≠ 0) (hf0 : f 0 = 0) {z : ℂ} (hz : f z = 0) : L.weierstrassPMulSq f z ≠ 0 := by
  -- `Th_2(Λ, χ)` has no base point: some `a ℘ f² + b f²` does not vanish at `z`.
  obtain ⟨g, hg, hg_ne⟩ :=
    AppellHumbertData.exists_mem_thetaSpace_nsmul_apply_ne_zero hf hf_ne le_rfl z
  obtain ⟨a, b, rfl⟩ :=
    mem_span_pair.mp ((thetaSpace_two_eq_span_weierstrassPMulSq hf hf_ne hf0).le hg)
  exact fun h ↦ hg_ne (by simp [h, hz])

/-! ### The sigma function of a lattice -/

/-- **Theta functions of `(H, ε)` are multiples of the sigma function**: every
`f ∈ Th_1(Λ, ε)` is `f′ (0) σ_Λ`, as `Th_1(Λ, ε)` is a line containing the reduced sigma function
`σ_Λ`, whose derivative at `0` is `1`. -/
theorem eq_deriv_smul_reducedSigma_of_mem_thetaSpace_sigmaSignData
    (hf : f ∈ (sigmaSignData L.lattice).thetaSpace) : f = deriv f 0 • L.reducedSigma := by
  have hσ_ne : (⟨L.reducedSigma, L.reducedSigma_mem_thetaSpace_sigmaSignData⟩ :
      (sigmaSignData L.lattice).thetaSpace) ≠ 0 := fun h ↦ by
    simpa [L.deriv_reducedSigma_zero] using
      congrArg (fun g : (sigmaSignData L.lattice).thetaSpace ↦ deriv (g : ℂ → ℂ) 0) h
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hσ_ne).mp
    (finrank_thetaSpace_sigmaSignData L.lattice) ⟨f, hf⟩
  have hc' : f = c • L.reducedSigma := by simpa using (congrArg Subtype.val hc).symm
  have hc1 : deriv f 0 = c := by
    rw [hc', deriv_const_smul_field, L.deriv_reducedSigma_zero, smul_eq_mul, mul_one]
  rwa [hc1]

/-- **The sigma function is the only normalised theta function of `(H, ε)`**: an element of
`Th_1(Λ, ε)` with derivative `1` at `0` is the reduced sigma function. So the reduced sigma
function is the sigma function `σ_Λ` of the lattice, characterised as the normalised odd theta
function of degree one for `(H, ε)`. -/
theorem eq_reducedSigma_of_mem_thetaSpace_sigmaSignData
    (hf : f ∈ (sigmaSignData L.lattice).thetaSpace) (hf1 : deriv f 0 = 1) :
    f = L.reducedSigma := by
  simpa [hf1] using PeriodPair.eq_deriv_smul_reducedSigma_of_mem_thetaSpace_sigmaSignData hf

variable (L) in
/-- The Weierstrass product is a theta function of degree one for the lattice sign datum exactly
when the sigma correction vanishes. -/
@[simp]
theorem weierstrassSigma_mem_thetaSpace_sigmaSignData_iff :
    L.weierstrassSigma ∈ (sigmaSignData L.lattice).thetaSpace ↔ L.sigmaCorrection = 0 := by
  rw [← L.reducedSigma_eq_weierstrassSigma_iff]
  constructor
  · intro h
    exact (eq_reducedSigma_of_mem_thetaSpace_sigmaSignData h L.deriv_weierstrassSigma_zero).symm
  · intro h
    rw [← h]
    exact L.reducedSigma_mem_thetaSpace_sigmaSignData

/-- If `F` has the quasi-periodicity factor of the Weierstrass `σ` function at a period `l` with
`l / 2 ∉ Λ`, then `F / σ` is periodic with period `l`. -/
private theorem periodic_div_weierstrassSigma {F : ℂ → ℂ} {l : L.lattice}
    (hl : (l : ℂ) / 2 ∉ L.lattice)
    (hF : ∀ z, F (z + l) = -exp (L.quasiPeriod l * (z + l / 2)) * F z) :
    Function.Periodic (F / L.weierstrassSigma) l := fun z ↦ by
  simp only [Pi.div_apply, hF, L.weierstrassSigma_add_coe_of_div_two_notMem z hl]
  exact mul_div_mul_left _ _ (neg_ne_zero.mpr (exp_ne_zero _))

open scoped Topology in
/-- If `F` is entire and `F / σ` is `Λ`-periodic, then `e^{-s₂ z² / 2} F(z)` lies in
`Th_1(Λ, ε)`: off the lattice it is `(F / σ) σ_Λ`, so it has the factor of automorphy of `σ_Λ`
there, and by continuity everywhere. -/
private theorem exp_mul_mem_thetaSpace_sigmaSignData {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hper : ∀ l ∈ L.lattice, Function.Periodic (F / L.weierstrassSigma) l) :
    (fun z ↦ exp (-(L.sigmaCorrection * z ^ 2 / 2)) * F z) ∈
      (sigmaSignData L.lattice).thetaSpace := by
  set G : ℂ → ℂ := fun z ↦ exp (-(L.sigmaCorrection * z ^ 2 / 2)) * F z
  have hG : Differentiable ℂ G :=
    (by fun_prop : Differentiable ℂ fun z : ℂ ↦ exp (-(L.sigmaCorrection * z ^ 2 / 2))).mul hF
  have hGσ {z : ℂ} (hz : z ∉ L.lattice) :
      G z = (F / L.weierstrassSigma) z * L.reducedSigma z := by
    simp only [G, Pi.div_apply, reducedSigma_def]
    field_simp [L.weierstrassSigma_ne_zero hz]
  refine (AppellHumbertData.mem_thetaSpace_iff _).mpr ⟨hG, fun l z ↦ ?_⟩
  have hfac := ((AppellHumbertData.mem_thetaSpace_iff _).mp
    L.reducedSigma_mem_thetaSpace_sigmaSignData).2 l
  have hGc := hG.continuous
  have hcont : Continuous fun w ↦ (sigmaSignData L.lattice).factor l w * G w := by
    simp only [factor_sigmaSignData]
    fun_prop
  have hev : (fun w ↦ G (w + l)) =ᶠ[𝓝[≠] z]
      fun w ↦ (sigmaSignData L.lattice).factor l w * G w := by
    filter_upwards [L.eventually_notMem_lattice z] with w hw
    have hwl : w + l ∉ L.lattice := fun h ↦ hw (by simpa using L.lattice.sub_mem h l.property)
    rw [hGσ hwl, hGσ hw, hper l l.property w, hfac w, mul_left_comm]
  have hshift : Continuous fun w ↦ G (w + l) := by fun_prop
  exact (hshift.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hcont.continuousAt).mp hev |>.eq_of_nhds

variable (L) in
/-- **The Weierstrass `σ` function is characterised by its quasi-periodicity.** An entire
function `F` with `F(z + ωᵢ) = -exp(η(ωᵢ) (z + ωᵢ / 2)) F(z)` for both periods `ω₁`, `ω₂` is
`F′(0) σ`. In particular such an `F` vanishes on the lattice. -/
theorem eq_deriv_smul_weierstrassSigma {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h₁ : ∀ z, F (z + L.ω₁) =
      -exp (L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩ * (z + L.ω₁ / 2)) * F z)
    (h₂ : ∀ z, F (z + L.ω₂) =
      -exp (L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ * (z + L.ω₂ / 2)) * F z) :
    F = deriv F 0 • L.weierstrassSigma := by
  have hper (l : ℂ) (hl : l ∈ L.lattice) : Function.Periodic (F / L.weierstrassSigma) l := by
    obtain ⟨m, n, rfl⟩ := mem_lattice.mp hl
    have hp₁ : Function.Periodic (F / L.weierstrassSigma) L.ω₁ :=
      periodic_div_weierstrassSigma (l := ⟨_, L.ω₁_mem_lattice⟩) L.ω₁_div_two_notMem_lattice h₁
    have hp₂ : Function.Periodic (F / L.weierstrassSigma) L.ω₂ :=
      periodic_div_weierstrassSigma (l := ⟨_, L.ω₂_mem_lattice⟩) L.ω₂_div_two_notMem_lattice h₂
    exact hp₁.int_mul_add_int_mul hp₂ m n
  -- `e^{-s₂ z² / 2} F` is a multiple of `σ_Λ = e^{-s₂ z² / 2} σ`
  obtain ⟨c, hc⟩ : ∃ c : ℂ, F = c • L.weierstrassSigma := ⟨_, funext fun z ↦ by
    have h := congrFun (eq_deriv_smul_reducedSigma_of_mem_thetaSpace_sigmaSignData
      (exp_mul_mem_thetaSpace_sigmaSignData hF hper)) z
    simp only [Pi.smul_apply, smul_eq_mul, reducedSigma_def, mul_left_comm _ (exp _)] at h ⊢
    exact mul_left_cancel₀ (exp_ne_zero _) h⟩
  rw [hc, deriv_const_smul_field, L.deriv_weierstrassSigma_zero, smul_eq_mul, mul_one]

end PeriodPair

namespace ZLattice

variable {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  {χ : Λ → Circle} {hχ : IsAppellHumbertMultiplier Λ χ} {f : ℂ → ℂ}

/-! ### The zeros of theta functions of degree one -/

/-- **The zeros of a theta function**: a nonzero `f ∈ Th_1(Λ, χ)` with `f (0) = 0` vanishes
exactly on the lattice. -/
theorem apply_eq_zero_iff_mem_of_mem_thetaSpace
    (hf : f ∈ (appellHumbertData Λ χ hχ).thetaSpace) (hf_ne : f ≠ 0) (hf0 : f 0 = 0)
    {z : ℂ} : f z = 0 ↔ z ∈ Λ := by
  obtain ⟨L, rfl⟩ := Submodule.exists_periodPair_lattice_eq_of_isZLattice Λ
  refine ⟨fun hz ↦ by_contra fun hz' ↦ ?_,
    fun hz ↦ AppellHumbertData.apply_coe_eq_zero_of_mem_thetaSpace hf hf0 ⟨z, hz⟩⟩
  exact PeriodPair.weierstrassPMulSq_ne_zero hf hf_ne hf0 hz
    (by simp [PeriodPair.weierstrassPMulSq_of_notMem hz', hz])

/-- **The zeros are simple**: a nonzero `f ∈ Th_1(Λ, χ)` with `f (0) = 0` has nonzero
derivative at every point of the lattice. -/
theorem deriv_ne_zero_of_mem_thetaSpace (hf : f ∈ (appellHumbertData Λ χ hχ).thetaSpace)
    (hf_ne : f ≠ 0) (hf0 : f 0 = 0) {z : ℂ} (hz : z ∈ Λ) : deriv f z ≠ 0 := by
  obtain ⟨L, rfl⟩ := Submodule.exists_periodPair_lattice_eq_of_isZLattice Λ
  simpa [PeriodPair.weierstrassPMulSq_of_mem hz] using
    PeriodPair.weierstrassPMulSq_ne_zero hf hf_ne hf0
    (AppellHumbertData.apply_coe_eq_zero_of_mem_thetaSpace hf hf0 ⟨z, hz⟩)

/-! ### Oddness, existence and uniqueness of the sigma function -/

/-- **Theta functions of `(H, ε)` are odd**: every `f ∈ Th_1(Λ, ε)` satisfies
`f (-z) = -f (z)`, as it is a multiple of the odd sigma function. -/
theorem apply_neg_of_mem_thetaSpace_sigmaSignData (hf : f ∈ (sigmaSignData Λ).thetaSpace)
    (z : ℂ) : f (-z) = -f z := by
  obtain ⟨L, rfl⟩ := Submodule.exists_periodPair_lattice_eq_of_isZLattice Λ
  rw [PeriodPair.eq_deriv_smul_reducedSigma_of_mem_thetaSpace_sigmaSignData hf]
  simp [L.reducedSigma_neg]

/-- Every `f ∈ Th_1(Λ, ε)` vanishes at `0`, as it is odd. -/
theorem apply_zero_of_mem_thetaSpace_sigmaSignData (hf : f ∈ (sigmaSignData Λ).thetaSpace) :
    f 0 = 0 :=
  self_eq_neg.mp (by simpa using apply_neg_of_mem_thetaSpace_sigmaSignData hf 0)

variable (Λ) in
/-- **Existence of the sigma function**: some theta function of degree one for `(H, ε)` has
derivative `1` at `0`, namely the reduced sigma function of any period pair with lattice `Λ`. -/
theorem exists_mem_thetaSpace_sigmaSignData_deriv_eq_one :
    ∃ f ∈ (sigmaSignData Λ).thetaSpace, deriv f 0 = 1 := by
  obtain ⟨L, rfl⟩ := Submodule.exists_periodPair_lattice_eq_of_isZLattice Λ
  exact ⟨L.reducedSigma, L.reducedSigma_mem_thetaSpace_sigmaSignData, L.deriv_reducedSigma_zero⟩

/-- **Uniqueness of the sigma function**: two theta functions of degree one for `(H, ε)` with
derivative `1` at `0` are equal; both are the sigma function `σ_Λ`. -/
theorem eq_of_mem_thetaSpace_sigmaSignData_of_deriv_eq_one {g : ℂ → ℂ}
    (hf : f ∈ (sigmaSignData Λ).thetaSpace) (hg : g ∈ (sigmaSignData Λ).thetaSpace)
    (hf1 : deriv f 0 = 1) (hg1 : deriv g 0 = 1) : f = g := by
  obtain ⟨L, rfl⟩ := Submodule.exists_periodPair_lattice_eq_of_isZLattice Λ
  rw [PeriodPair.eq_reducedSigma_of_mem_thetaSpace_sigmaSignData hf hf1,
    PeriodPair.eq_reducedSigma_of_mem_thetaSpace_sigmaSignData hg hg1]

end ZLattice
