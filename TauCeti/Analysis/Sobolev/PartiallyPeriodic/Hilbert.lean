/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.FundamentalDomain
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant

/-!
# The Hilbert space of partially periodic Sobolev functions

Let `Λ` be a discrete additive subgroup of `EuclideanSpace ℝ (Fin n)`, of any rank. The mixed
Sobolev space `Hᵏ_Λ` consists of the almost everywhere classes of `Λ`-periodic, locally square
integrable functions whose weak derivatives through order `k` exist on the whole space and are
square integrable over a fundamental domain of `Λ`. For `Λ = 0` this is the Sobolev space of the
Euclidean space, for a lattice that of a torus, and in between that of a cylinder.

The squared norm `sobolevNormSq F k` does not depend on the fundamental domain `F`
(`MeasureTheory.IsAddFundamentalDomain.sobolevNormSq_eq`), so the space, its norm and its inner
product are defined without choosing one. Every statement about them holds for an arbitrary
fundamental domain.

## Main definitions

* `TauCeti.PartiallyPeriodicSobolev.sobolevSpace Λ k`: the space `Hᵏ_Λ` of real-valued functions, a
  submodule of the almost everywhere classes on the covering space, with its inner product.
* `TauCeti.PartiallyPeriodicSobolev.MemSobolev.toSobolevSpace`: the element of `Hᵏ_Λ` given by a
  mixed Sobolev function.
* `TauCeti.PartiallyPeriodicSobolev.sobolevSpaceVec Λ k N`: the space of maps to `ℝᴺ`.

## Main results

* `TauCeti.PartiallyPeriodicSobolev.mem_sobolevSpace_iff_ae`: membership is almost everywhere
  periodicity and finiteness of the norm; local square integrability is a consequence.
* `TauCeti.PartiallyPeriodicSobolev.eNorm_sq_eq_sobolevNormSq`,
  `TauCeti.PartiallyPeriodicSobolev.inner_eq_sum_setIntegral`: the norm and the inner product, in
  terms of any families of weak derivatives and any fundamental domain.
* `TauCeti.PartiallyPeriodicSobolev.instCompleteSpaceSobolevSpace`: `Hᵏ_Λ` is complete.

The completeness proof uses that a compact set meets each orbit of `Λ` in boundedly many points, so
that convergence in `L²` over a fundamental domain, which may be unbounded, implies convergence in
`L²` over compact sets.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace TauCeti.PartiallyPeriodicSobolev

variable {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} {k : ℕ}
  {F F' : Set (EuclideanSpace ℝ (Fin n))} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
  {g h : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ}

/-! ### Periodicity of weak derivatives and independence of the fundamental domain -/

/-- The weak derivatives of a function that is almost everywhere invariant under a translation are
almost everywhere invariant under it. -/
theorem _root_.TauCeti.IsWeakDerivFamily.comp_add_right_ae_eq (hg : IsWeakDerivFamily k u g)
    {a : EuclideanSpace ℝ (Fin n)} (hu : (fun x ↦ u (x + a)) =ᵐ[volume] u) {α : Fin n → ℕ}
    (hα : ∑ j, α j ≤ k) : (fun x ↦ g α (x + a)) =ᵐ[volume] g α := by
  have h := ((hg.comp_add_right a).update_zero hu).ae_eq hg α hα
  rcases eq_or_ne α 0 with rfl | h0
  · simpa only [hg.zero_eq] using hu
  · simpa only [ne_eq, h0, not_false_eq_true, update_of_ne] using h

/-- Almost everywhere periodicity in the form used by `MeasureTheory.IsAddFundamentalDomain`. -/
private theorem vadd_ae_eq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ a ∈ Λ, (fun x ↦ f (x + a)) =ᵐ[volume] f) (a : Λ) :
    (fun x ↦ f (a +ᵥ x)) =ᵐ[volume] f := by
  simpa only [AddSubgroup.vadd_def, vadd_eq_add, add_comm] using hf a a.property

variable [DiscreteTopology Λ]

/-- **The mixed Sobolev norm of a periodic function does not depend on the fundamental domain.** -/
theorem _root_.MeasureTheory.IsAddFundamentalDomain.sobolevNormSq_eq
    (hF : IsAddFundamentalDomain Λ F volume) (hF' : IsAddFundamentalDomain Λ F' volume)
    (hu : ∀ a ∈ Λ, (fun x ↦ u (x + a)) =ᵐ[volume] u) :
    sobolevNormSq F k u = sobolevNormSq F' k u := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  by_cases h : ∃ g, IsWeakDerivFamily k u g
  · obtain ⟨g, hg⟩ := h
    rw [hg.sobolevNormSq_eq, hg.sobolevNormSq_eq, derivativeFamilyNormSq_def,
      derivativeFamilyNormSq_def]
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun α hα ↦ ?_
    have hα' : ∑ j, α j ≤ k :=
      (Finset.Nat.mem_antidiagonalTuple.1 hα).trans_le (Nat.le_of_lt_succ (Finset.mem_range.1 hm))
    exact hF.setLIntegral_eq_of_ae hF' fun a ↦
      (vadd_ae_eq (fun b hb ↦ hg.comp_add_right_ae_eq (hu b hb) hα') a).fun_comp fun y ↦ ‖y‖ₑ ^ 2
  · rw [sobolevNormSq_eq_top_of_not_exists h, sobolevNormSq_eq_top_of_not_exists h]

/-- The `Lᵖ` seminorm of a periodic function over a compact set is bounded by its `L²` seminorm over
a fundamental domain, with a constant that does not depend on the function. -/
private theorem exists_eLpNorm_restrict_le (hF : IsAddFundamentalDomain Λ F volume)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≤ 2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, AEStronglyMeasurable f →
      (∀ a ∈ Λ, (fun x ↦ f (x + a)) =ᵐ[volume] f) →
      eLpNorm f p (volume.restrict K) ≤ C * eLpNorm f 2 (volume.restrict F) := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  obtain ⟨N, hN⟩ := Λ.exists_forall_encard_vadd_mem_le hK
  refine ⟨(N : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal) *
    volume K ^ (1 / p.toReal - 1 / (2 : ℝ≥0∞).toReal), ?_, fun f hf hper ↦ ?_⟩
  · have hexp : 0 ≤ 1 / p.toReal - 1 / (2 : ℝ≥0∞).toReal := by
      have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 (hp.trans_lt ENNReal.ofNat_lt_top).ne
      exact sub_nonneg.2 (one_div_le_one_div_of_le hp'
        (ENNReal.toReal_mono ENNReal.ofNat_ne_top hp))
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.natCast_ne_top N)) (ENNReal.rpow_ne_top_of_nonneg hexp hK.measure_lt_top.ne)
  · calc eLpNorm f p (volume.restrict K)
        ≤ eLpNorm f 2 (volume.restrict K) *
            volume K ^ (1 / p.toReal - 1 / (2 : ℝ≥0∞).toReal) := by
          simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf.restrict
      _ ≤ ((N : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal) * eLpNorm f 2 (volume.restrict F)) *
            volume K ^ (1 / p.toReal - 1 / (2 : ℝ≥0∞).toReal) := by
          gcongr
          exact hF.eLpNorm_restrict_le_of_encard_le (vadd_ae_eq hper) hf hK.measurableSet hN
            two_ne_zero ENNReal.ofNat_ne_top
      _ = _ := by ring

/-- A periodic function that is square integrable over a fundamental domain is locally square
integrable. -/
theorem _root_.MeasureTheory.IsAddFundamentalDomain.memLpLoc_two
    (hF : IsAddFundamentalDomain Λ F volume) (hu : AEStronglyMeasurable u)
    (hper : ∀ a ∈ Λ, (fun x ↦ u (x + a)) =ᵐ[volume] u) (h : MemLp u 2 (volume.restrict F)) :
    MemLpLoc 2 univ u := by
  refine memLpLoc_iff.2 fun K _ hK ↦ ?_
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_restrict_le hF hK two_ne_zero le_rfl
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((hle u hu hper).trans_lt (ENNReal.mul_lt_top hC.lt_top h.eLpNorm_lt_top))

/-! ### The space -/

variable (Λ) in
/-- A fundamental domain of `Λ`, used to define the norm. -/
private noncomputable def fundamentalDomain : Set (EuclideanSpace ℝ (Fin n)) :=
  (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain.choose

variable (Λ) in
private theorem isAddFundamentalDomain_fundamentalDomain :
    IsAddFundamentalDomain Λ (fundamentalDomain Λ) volume :=
  (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain.choose_spec

variable (Λ k) in
/-- **The mixed Sobolev space** `Hᵏ_Λ` of a discrete subgroup `Λ` of a Euclidean space: the classes
of the functions `u` that are periodic under `Λ`, locally square integrable, and have finite mixed
Sobolev norm `sobolevNormSq F k u` over a fundamental domain `F` of `Λ`. The domain does not matter,
see `mem_sobolevSpace_iff`. -/
def sobolevSpace : Submodule ℝ (EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) where
  carrier := {x | (∀ a ∈ Λ, (fun y ↦ x (y + a)) =ᵐ[volume] x) ∧
    sobolevNormSq (fundamentalDomain Λ) k x < ⊤}
  zero_mem' := by
    have h0 : ⇑(0 : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume] 0 := AEEqFun.coeFn_zero
    refine ⟨fun a _ ↦ ?_, ?_⟩
    · filter_upwards [h0, (measurePreserving_add_right volume a).quasiMeasurePreserving.ae h0]
        with y h₁ h₂
      rw [h₁, h₂, Pi.zero_apply, Pi.zero_apply]
    · rw [sobolevNormSq_congr_ae h0, isWeakDerivFamily_zero.sobolevNormSq_eq]
      simp [derivativeFamilyNormSq_def]
  add_mem' {x y} hx hy := by
    have hadd : ⇑(x + y) =ᵐ[volume] ⇑x + ⇑y := AEEqFun.coeFn_add x y
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · filter_upwards [hadd, (measurePreserving_add_right volume a).quasiMeasurePreserving.ae hadd,
        hx.1 a ha, hy.1 a ha] with z h₁ h₂ h₃ h₄
      rw [h₁, h₂, Pi.add_apply, Pi.add_apply, h₃, h₄]
    · obtain ⟨g, hg, hgn⟩ := sobolevNormSq_lt_top_iff.1 hx.2
      obtain ⟨h, hh, hhn⟩ := sobolevNormSq_lt_top_iff.1 hy.2
      rw [hg.derivativeFamilyNormSq_lt_top_iff x.aestronglyMeasurable] at hgn
      rw [hh.derivativeFamilyNormSq_lt_top_iff y.aestronglyMeasurable] at hhn
      rw [sobolevNormSq_congr_ae hadd]
      exact sobolevNormSq_lt_top_iff.2 ⟨g + h, hg.add hh,
        ((hg.add hh).derivativeFamilyNormSq_lt_top_iff
          (x.aestronglyMeasurable.add y.aestronglyMeasurable)).2
          fun α hα ↦ (hgn α hα).add (hhn α hα)⟩
  smul_mem' c x hx := by
    have hsmul : ⇑(c • x) =ᵐ[volume] fun z ↦ c * x z := AEEqFun.coeFn_smul c x
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · filter_upwards [hsmul,
        (measurePreserving_add_right volume a).quasiMeasurePreserving.ae hsmul, hx.1 a ha]
        with z h₁ h₂ h₃
      rw [h₁, h₂, h₃]
    · rw [sobolevNormSq_congr_ae hsmul, sobolevNormSq_const_mul]
      exact ENNReal.mul_lt_top (by finiteness) hx.2

/-- **Membership in `Hᵏ_Λ`**, for any fundamental domain: almost everywhere periodicity and
finiteness of the mixed Sobolev norm. -/
theorem mem_sobolevSpace_iff_ae (hF : IsAddFundamentalDomain Λ F volume)
    {x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ} :
    x ∈ sobolevSpace Λ k ↔
      (∀ a ∈ Λ, (fun y ↦ x (y + a)) =ᵐ[volume] x) ∧ sobolevNormSq F k x < ⊤ :=
  and_congr_right fun h ↦ by
    rw [(isAddFundamentalDomain_fundamentalDomain Λ).sobolevNormSq_eq hF h]

/-- An element of `Hᵏ_Λ` is almost everywhere periodic. -/
theorem ae_periodic (x : sobolevSpace Λ k) {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Λ) :
    (fun y ↦ (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) (y + a)) =ᵐ[volume]
      (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) :=
  x.property.1 a ha

/-- An element of `Hᵏ_Λ` has weak derivatives through order `k` on the whole covering space. -/
theorem exists_isWeakDerivFamily (x : sobolevSpace Λ k) :
    ∃ g, IsWeakDerivFamily k (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) g :=
  (sobolevNormSq_lt_top_iff.1 x.property.2).imp fun _ ↦ And.left

/-- The weak derivatives through order `k` of an element of `Hᵏ_Λ` are square integrable over every
fundamental domain. -/
theorem memLp_of_isWeakDerivFamily (hF : IsAddFundamentalDomain Λ F volume) (x : sobolevSpace Λ k)
    (hg : IsWeakDerivFamily k (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) g) {α : Fin n → ℕ}
    (hα : ∑ j, α j ≤ k) : MemLp (g α) 2 (volume.restrict F) := by
  refine (hg.derivativeFamilyNormSq_lt_top_iff (AEEqFun.aestronglyMeasurable _)).1 ?_ α hα
  rw [← hg.sobolevNormSq_eq]
  exact ((mem_sobolevSpace_iff_ae hF).1 x.property).2

/-- The class of a function in `Hᵏ_Λ`: it is enough to have almost everywhere periodicity and
finite mixed Sobolev norm over some fundamental domain. -/
theorem mk_mem_sobolevSpace (hF : IsAddFundamentalDomain Λ F volume)
    (hu : AEStronglyMeasurable u volume) (hper : ∀ a ∈ Λ, (fun x ↦ u (x + a)) =ᵐ[volume] u)
    (hn : sobolevNormSq F k u < ⊤) : AEEqFun.mk u hu ∈ sobolevSpace Λ k := by
  have hmk : ⇑(AEEqFun.mk u hu) =ᵐ[volume] u := AEEqFun.coeFn_mk u hu
  refine (mem_sobolevSpace_iff_ae hF).2 ⟨fun a ha ↦ ?_, by rwa [sobolevNormSq_congr_ae hmk]⟩
  exact ((measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp hmk).trans
    ((hper a ha).trans hmk.symm)

/-- The element of `Hᵏ_Λ` given by a mixed Sobolev function. -/
noncomputable def MemSobolev.toSobolevSpace (hF : IsAddFundamentalDomain Λ F volume)
    (hu : MemSobolev Λ (sobolevNormSq F k) u) : sobolevSpace Λ k :=
  ⟨AEEqFun.mk u hu.aestronglyMeasurable,
    mk_mem_sobolevSpace hF hu.aestronglyMeasurable (fun _ ha ↦ .of_forall (hu.periodic ha))
      hu.lt_top⟩

/-- The element of `Hᵏ_Λ` given by `u` is the class of `u`. -/
theorem MemSobolev.coeFn_toSobolevSpace (hF : IsAddFundamentalDomain Λ F volume)
    (hu : MemSobolev Λ (sobolevNormSq F k) u) :
    ((hu.toSobolevSpace hF : sobolevSpace Λ k) : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
      =ᵐ[volume] u :=
  AEEqFun.coeFn_mk _ _

/-- **Every element of `Hᵏ_Λ` is the class of a mixed Sobolev function**, periodic at every
point. -/
theorem exists_memSobolev_toSobolevSpace_eq (hF : IsAddFundamentalDomain Λ F volume)
    (x : sobolevSpace Λ k) :
    ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : MemSobolev Λ (sobolevNormSq F k) u),
      hu.toSobolevSpace hF = x := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  obtain ⟨u, hinv, hu⟩ := hF.exists_invariant_ae_eq (vadd_ae_eq fun _ ha ↦ ae_periodic x ha)
  have hper (a) (ha : a ∈ Λ) : Periodic u a := fun y ↦ by
    simpa only [AddSubgroup.vadd_def, vadd_eq_add, add_comm] using hinv ⟨a, ha⟩ y
  have hum : AEStronglyMeasurable u :=
    (AEEqFun.aestronglyMeasurable (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)).congr hu.symm
  have hL2 : MemLp u 2 (volume.restrict F) := by
    obtain ⟨g, hg⟩ := exists_isWeakDerivFamily x
    have h0 := memLp_of_isWeakDerivFamily hF x hg (α := 0) (by simp)
    rw [hg.zero_eq] at h0
    exact h0.ae_eq (ae_restrict_of_ae hu.symm)
  have hmem : MemSobolev Λ (sobolevNormSq F k) u :=
    .intro hper (hF.memLpLoc_two hum (fun a ha ↦ .of_forall (hper a ha)) hL2)
      (by rw [sobolevNormSq_congr_ae hu]; exact ((mem_sobolevSpace_iff_ae hF).1 x.property).2)
  exact ⟨u, hmem, Subtype.ext (AEEqFun.ext ((hmem.coeFn_toSobolevSpace hF).trans hu))⟩

/-- **Membership in `Hᵏ_Λ`**, for any fundamental domain: the space consists of the classes of mixed
Sobolev functions. -/
theorem mem_sobolevSpace_iff (hF : IsAddFundamentalDomain Λ F volume)
    {x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ} :
    x ∈ sobolevSpace Λ k ↔ ∃ u, MemSobolev Λ (sobolevNormSq F k) u ∧ u =ᵐ[volume] x := by
  constructor
  · intro hx
    obtain ⟨u, hu, h⟩ := exists_memSobolev_toSobolevSpace_eq hF ⟨x, hx⟩
    exact ⟨u, hu, (hu.coeFn_toSobolevSpace hF).symm.trans (.of_eq (by rw [h]))⟩
  · rintro ⟨u, hu, h⟩
    have hx : x = hu.toSobolevSpace hF :=
      AEEqFun.ext (h.symm.trans (hu.coeFn_toSobolevSpace hF).symm)
    exact hx ▸ (hu.toSobolevSpace hF).property

/-! ### The inner product -/

variable (n k) in
/-- The multi-indices of order at most `k`. -/
private def multiIndices : Finset (Fin n → ℕ) :=
  (Finset.range (k + 1)).biUnion (Finset.Nat.antidiagonalTuple n)

private theorem mem_multiIndices {α : Fin n → ℕ} : α ∈ multiIndices n k ↔ ∑ j, α j ≤ k := by
  simp [multiIndices, Finset.Nat.mem_antidiagonalTuple]

private theorem sum_multiIndices {M : Type*} [AddCommMonoid M] (f : (Fin n → ℕ) → M) :
    ∑ α : multiIndices n k, f α =
      ∑ m ∈ Finset.range (k + 1), ∑ α ∈ Finset.Nat.antidiagonalTuple n m, f α := by
  rw [Finset.sum_coe_sort (multiIndices n k) f, multiIndices, Finset.sum_biUnion]
  intro m _ m' _ hne
  refine Finset.disjoint_left.2 fun α h h' ↦ hne ?_
  rw [← Finset.Nat.mem_antidiagonalTuple.1 h, ← Finset.Nat.mem_antidiagonalTuple.1 h']

variable (Λ k) in
/-- The Hilbert space of families of square integrable functions on the chosen fundamental domain,
indexed by the multi-indices of order at most `k`. -/
private abbrev Jet : Type :=
  PiLp 2 fun _ : multiIndices n k ↦ Lp ℝ 2 (volume.restrict (fundamentalDomain Λ))

private noncomputable def jetFun (x : sobolevSpace Λ k) : Jet Λ k :=
  WithLp.toLp 2 fun α ↦ (memLp_of_isWeakDerivFamily (isAddFundamentalDomain_fundamentalDomain Λ) x
    (exists_isWeakDerivFamily x).choose_spec (mem_multiIndices.1 α.property)).toLp

/-- The components of `jetFun x` are given by any family of weak derivatives of any representative
of `x`. -/
private theorem jetFun_ae_eq {x : sobolevSpace Λ k} (hg : IsWeakDerivFamily k u g)
    (hu : u =ᵐ[volume] (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)) (α : multiIndices n k) :
    jetFun x α =ᵐ[volume.restrict (fundamentalDomain Λ)] g α := by
  refine (MemLp.coeFn_toLp (memLp_of_isWeakDerivFamily
    (isAddFundamentalDomain_fundamentalDomain Λ) x (exists_isWeakDerivFamily x).choose_spec
    (mem_multiIndices.1 α.property))).trans (ae_restrict_of_ae ?_)
  refine ((exists_isWeakDerivFamily x).choose_spec.ae_eq (hg.update_zero hu) α
    (mem_multiIndices.1 α.property)).trans ?_
  rcases eq_or_ne (α : Fin n → ℕ) 0 with h0 | h0
  · simpa only [h0, update_self, hg.zero_eq] using hu.symm
  · simp only [ne_eq, h0, not_false_eq_true, update_of_ne, EventuallyEq.rfl]

variable (Λ k) in
/-- The weak derivatives of an element of `Hᵏ_Λ`, restricted to the chosen fundamental domain. -/
private noncomputable def jet : sobolevSpace Λ k →ₗ[ℝ] Jet Λ k where
  toFun := jetFun
  map_add' x y := by
    obtain ⟨g, hg⟩ := exists_isWeakDerivFamily x
    obtain ⟨h, hh⟩ := exists_isWeakDerivFamily y
    refine PiLp.ext fun α ↦ Lp.ext ?_
    filter_upwards [jetFun_ae_eq (x := x + y) (hg.add hh) (AEEqFun.coeFn_add x.val y.val).symm α,
      jetFun_ae_eq hg .rfl α, jetFun_ae_eq hh .rfl α, Lp.coeFn_add (jetFun x α) (jetFun y α)]
      with z h₁ h₂ h₃ h₄
    rw [h₁, PiLp.add_apply, h₄, Pi.add_apply, Pi.add_apply, Pi.add_apply, h₂, h₃]
  map_smul' c x := by
    obtain ⟨g, hg⟩ := exists_isWeakDerivFamily x
    refine PiLp.ext fun α ↦ Lp.ext ?_
    filter_upwards [jetFun_ae_eq (x := c • x) (hg.const_mul c) (AEEqFun.coeFn_smul c x.val).symm α,
      jetFun_ae_eq hg .rfl α, Lp.coeFn_smul c (jetFun x α)] with z h₁ h₂ h₃
    rw [h₁, RingHom.id_apply, PiLp.smul_apply, h₃, Pi.smul_apply, h₂, smul_eq_mul]

private theorem jet_ae_eq {x : sobolevSpace Λ k} (hg : IsWeakDerivFamily k u g)
    (hu : u =ᵐ[volume] (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)) (α : multiIndices n k) :
    jet Λ k x α =ᵐ[volume.restrict (fundamentalDomain Λ)] g α :=
  jetFun_ae_eq hg hu α

private theorem jet_injective : Injective (jet Λ k) := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext (AEEqFun.ext ?_)
  obtain ⟨g, hg⟩ := exists_isWeakDerivFamily x
  have h0 := jet_ae_eq hg .rfl ⟨0, mem_multiIndices.2 (by simp)⟩
  rw [hx] at h0
  have hzero : (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
      =ᵐ[volume.restrict (fundamentalDomain Λ)] fun _ ↦ 0 := by
    filter_upwards [h0, Lp.coeFn_zero ℝ 2 (volume.restrict (fundamentalDomain Λ))] with z h₁ h₂
    rw [← hg.zero_eq, ← h₁, PiLp.zero_apply, h₂, Pi.zero_apply]
  exact ((isAddFundamentalDomain_fundamentalDomain Λ).ae_eq_of_ae_eq_restrict
    (vadd_ae_eq fun _ ha ↦ ae_periodic x ha) (fun _ ↦ .rfl) hzero).trans AEEqFun.coeFn_zero.symm

variable (Λ k) in
/-- The inner product of `Hᵏ_Λ`: the sum over the multi-indices `α` of order at most `k` of the `L²`
inner products of the derivatives `∂^α` over a fundamental domain, see
`inner_eq_sum_setIntegral`. -/
@[instance_reducible]
noncomputable def innerProductCore : InnerProductSpace.Core ℝ (sobolevSpace Λ k) where
  inner x y := ⟪jet Λ k x, jet Λ k y⟫_ℝ
  conj_inner_symm x y := inner_conj_symm (jet Λ k x) (jet Λ k y)
  re_inner_nonneg x := inner_self_nonneg (x := jet Λ k x)
  add_left x y z := by rw [map_add, inner_add_left]
  smul_left x y c := by rw [map_smul, inner_smul_left]
  definite x hx := (map_eq_zero_iff _ jet_injective).1 (inner_self_eq_zero.1 hx)

noncomputable instance instNormedAddCommGroupSobolevSpace : NormedAddCommGroup (sobolevSpace Λ k) :=
  (innerProductCore Λ k).toNormedAddCommGroup

noncomputable instance instInnerProductSpaceSobolevSpace :
    InnerProductSpace ℝ (sobolevSpace Λ k) :=
  .ofCore (innerProductCore Λ k).toCore

private theorem inner_jet (x y : sobolevSpace Λ k) : ⟪jet Λ k x, jet Λ k y⟫_ℝ = ⟪x, y⟫_ℝ := rfl

private theorem norm_jet (x : sobolevSpace Λ k) : ‖jet Λ k x‖ = ‖x‖ := by
  rw [@norm_eq_sqrt_real_inner, @norm_eq_sqrt_real_inner (x := x), inner_jet]

/-- **The inner product of `Hᵏ_Λ`**, for any weak derivative families and any fundamental domain. -/
theorem inner_eq_sum_setIntegral (hF : IsAddFundamentalDomain Λ F volume) {x y : sobolevSpace Λ k}
    (hg : IsWeakDerivFamily k (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) g)
    (hh : IsWeakDerivFamily k (y : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) h) :
    ⟪x, y⟫_ℝ = ∑ m ∈ Finset.range (k + 1), ∑ α ∈ Finset.Nat.antidiagonalTuple n m,
      ∫ z in F, g α z * h α z := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  rw [← inner_jet, PiLp.inner_apply, ← sum_multiIndices fun α ↦ ∫ z in F, g α z * h α z]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hα := mem_multiIndices.1 α.property
  rw [L2.inner_def, ← (isAddFundamentalDomain_fundamentalDomain Λ).setIntegral_eq_of_ae hF
    (f := fun z ↦ g α z * h α z)]
  · refine integral_congr_ae ?_
    filter_upwards [jet_ae_eq hg .rfl α, jet_ae_eq hh .rfl α] with z h₁ h₂
    rw [h₁, h₂, Real.inner_apply]
  · exact fun a ↦ (vadd_ae_eq (fun _ hb ↦ hg.comp_add_right_ae_eq (ae_periodic x hb) hα) a).mul
      (vadd_ae_eq (fun _ hb ↦ hh.comp_add_right_ae_eq (ae_periodic y hb) hα) a)

/-- **The norm of `Hᵏ_Λ`** is the mixed Sobolev norm over any fundamental domain. -/
theorem eNorm_sq_eq_sobolevNormSq (hF : IsAddFundamentalDomain Λ F volume) (x : sobolevSpace Λ k) :
    ‖x‖ₑ ^ 2 = sobolevNormSq F k (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) := by
  obtain ⟨g, hg⟩ := exists_isWeakDerivFamily x
  rw [(isAddFundamentalDomain_fundamentalDomain Λ).sobolevNormSq_eq hF
    (fun _ ha ↦ ae_periodic x ha) |>.symm, hg.sobolevNormSq_eq, derivativeFamilyNormSq_def,
    ← sum_multiIndices fun α ↦ ∫⁻ z in fundamentalDomain Λ, ‖g α z‖ₑ ^ 2]
  have hsum : ‖x‖ₑ ^ 2 = ∑ α : multiIndices n k, ‖jet Λ k x α‖ₑ ^ 2 := by
    rw [← ofReal_norm, ← norm_jet, ← ENNReal.ofReal_pow (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hsum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Lp.eNorm_def, eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable _)]
  refine lintegral_congr_ae ?_
  filter_upwards [jet_ae_eq hg .rfl α] with z hz
  rw [hz]

/-- The real form of `eNorm_sq_eq_sobolevNormSq`. -/
theorem norm_sq_eq_toReal_sobolevNormSq (hF : IsAddFundamentalDomain Λ F volume)
    (x : sobolevSpace Λ k) :
    ‖x‖ ^ 2 = (sobolevNormSq F k (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)).toReal := by
  rw [← eNorm_sq_eq_sobolevNormSq hF, ENNReal.toReal_pow, toReal_eNorm]

/-- The norm of the element of `Hᵏ_Λ` given by a mixed Sobolev function `u`. -/
@[simp]
theorem MemSobolev.eNorm_toSobolevSpace_sq (hF : IsAddFundamentalDomain Λ F volume)
    (hu : MemSobolev Λ (sobolevNormSq F k) u) :
    ‖(hu.toSobolevSpace hF : sobolevSpace Λ k)‖ₑ ^ 2 = sobolevNormSq F k u := by
  rw [eNorm_sq_eq_sobolevNormSq hF, sobolevNormSq_congr_ae (hu.coeFn_toSobolevSpace hF)]

/-! ### Completeness -/

/-- If the restrictions to the fundamental domain of the weak derivatives of `x m` converge in `L²`,
then the derivatives themselves converge in `L¹` on compact sets to any periodic extension of the
limit. -/
private theorem tendsto_lintegral_enorm_sub {x : ℕ → sobolevSpace Λ k} {H : Jet Λ k}
    (hx : Tendsto (fun m ↦ jet Λ k (x m)) atTop (𝓝 H))
    {g : ℕ → (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ m, IsWeakDerivFamily k (x m : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) (g m))
    (α : multiIndices n k) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hfm : AEStronglyMeasurable f)
    (hper : ∀ a ∈ Λ, (fun y ↦ f (y + a)) =ᵐ[volume] f)
    (hfH : f =ᵐ[volume.restrict (fundamentalDomain Λ)] H α)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) :
    Tendsto (fun m ↦ ∫⁻ z in K, ‖g m α z - f z‖ₑ) atTop (𝓝 0) := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_restrict_le (isAddFundamentalDomain_fundamentalDomain Λ) hK
    one_ne_zero one_le_two
  have hgm (m) : AEStronglyMeasurable (g m α) :=
    (hg m).aestronglyMeasurable (AEEqFun.aestronglyMeasurable _) α (mem_multiIndices.1 α.property)
  have hnorm (m) : eLpNorm (g m α - f) 2 (volume.restrict (fundamentalDomain Λ)) =
      ‖jet Λ k (x m) α - H α‖ₑ := by
    rw [Lp.eNorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [jet_ae_eq (hg m) .rfl α, hfH, Lp.coeFn_sub (jet Λ k (x m) α) (H α)]
      with z h₁ h₂ h₃
    rw [h₃, Pi.sub_apply, Pi.sub_apply, h₁, h₂]
  have hlim : Tendsto (fun m ↦ C * ‖jet Λ k (x m) α - H α‖ₑ) atTop (𝓝 0) := by
    have h := tendsto_iff_eNorm_sub_tendsto_zero.1
      (((PiLp.continuous_apply 2 _ α).tendsto H).comp hx)
    simpa using ENNReal.Tendsto.const_mul h (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) fun m ↦ ?_
  refine lintegral_eNorm_le_eLpNorm_one.trans ((hle _ ((hgm m).sub hfm) fun a ha ↦ ?_).trans
    (by rw [hnorm]))
  exact ((hg m).comp_add_right_ae_eq (ae_periodic (x m) ha) (mem_multiIndices.1 α.property)).sub
    (hper a ha)

/-- Weak derivatives pass to limits in `L¹` on compact sets. -/
private theorem isWeakDerivFamily_of_tendsto {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : ℕ → (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ m, IsWeakDerivFamily k (u m) (g m))
    {f : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ α : Fin n → ℕ, ∑ j, α j ≤ k → LocallyIntegrable (f α))
    (h : ∀ α : Fin n → ℕ, ∑ j, α j ≤ k → ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      Tendsto (fun m ↦ ∫⁻ z in K, ‖g m α z - f α z‖ₑ) atTop (𝓝 0)) :
    IsWeakDerivFamily k (f 0) f := by
  refine .intro rfl fun α i hα ↦ ?_
  have hα' : ∑ j, (α + Pi.single i 1 : Fin n → ℕ) j ≤ k := by
    simpa [Finset.sum_add_distrib] using hα
  refine hasWeakLineDerivOn_iff_forall_isCompact_closure.2 fun V hV _ ↦ ?_
  have hmono (β : Fin n → ℕ) (hβ : ∑ j, β j ≤ k) :
      Tendsto (fun m ↦ ∫⁻ z in (V : Set _), ‖g m β z - f β z‖ₑ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h β hβ _ hV) (fun _ ↦ zero_le)
      fun m ↦ lintegral_mono_set subset_closure
  exact hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub ((hf _ hα.le).locallyIntegrableOn _)
    ((hf _ hα').locallyIntegrableOn _) (fun m ↦ ((hg m).hasWeakLineDerivOn α i hα).mono le_top)
    (hmono _ hα.le) (hmono _ hα')

/-- The range of `jet` is sequentially closed. -/
private theorem exists_jet_eq_of_tendsto {x : ℕ → sobolevSpace Λ k} {H : Jet Λ k}
    (hx : Tendsto (fun m ↦ jet Λ k (x m)) atTop (𝓝 H)) : ∃ y, jet Λ k y = H := by
  classical
  have : Countable Λ := countable_of_Lindelof_of_discrete
  have hD := isAddFundamentalDomain_fundamentalDomain Λ
  -- Extend the components of the limit to periodic functions `f α` on the covering space.
  have hex (α : Fin n → ℕ) : ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ (a : Λ) y, f (a +ᵥ y) = f y) ∧ MemLp f 2 (volume.restrict (fundamentalDomain Λ)) ∧
        ∀ hα : α ∈ multiIndices n k, f =ᵐ[volume.restrict (fundamentalDomain Λ)] H ⟨α, hα⟩ := by
    by_cases hα : α ∈ multiIndices n k
    · obtain ⟨f, hinv, hf⟩ := hD.exists_invariant_ae_eq_restrict (H ⟨α, hα⟩)
      exact ⟨f, hinv, (Lp.memLp (H ⟨α, hα⟩)).ae_eq hf.symm, fun _ ↦ hf⟩
    · exact ⟨0, fun _ _ ↦ rfl, .zero, fun h ↦ absurd h hα⟩
  choose f hinv hfL hfH using hex
  have hper (α) (a) (ha : a ∈ Λ) : (fun y ↦ f α (y + a)) =ᵐ[volume] f α := .of_forall fun y ↦ by
    simpa only [AddSubgroup.vadd_def, vadd_eq_add, add_comm] using hinv α ⟨a, ha⟩ y
  have hfm (α) : AEStronglyMeasurable (f α) :=
    hD.aestronglyMeasurable_of_restrict (hinv α) (hfL α).aestronglyMeasurable
  have hfint (α) : LocallyIntegrable (f α) := locallyIntegrableOn_univ.1
    ((hD.memLpLoc_two (hfm α) (hper α) (hfL α)).locallyIntegrableOn one_le_two
      isOpen_univ.isLocallyClosed)
  choose g hg using fun m ↦ exists_isWeakDerivFamily (x m)
  -- The derivatives converge on compact sets, so the `f α` are the weak derivatives of `f 0`.
  have hfam : IsWeakDerivFamily k (f 0) f := isWeakDerivFamily_of_tendsto hg (fun α _ ↦ hfint α)
    fun α hα K hK ↦ tendsto_lintegral_enorm_sub hx hg ⟨α, mem_multiIndices.2 hα⟩ (hfm α) (hper α)
      (hfH α _) hK
  have hn : sobolevNormSq (fundamentalDomain Λ) k (f 0) < ⊤ := by
    rw [hfam.sobolevNormSq_eq, hfam.derivativeFamilyNormSq_lt_top_iff (hfm 0)]
    exact fun α _ ↦ hfL α
  exact ⟨⟨_, mk_mem_sobolevSpace hD (hfm 0) (hper 0) hn⟩, PiLp.ext fun α ↦ Lp.ext <|
    (jet_ae_eq hfam (AEEqFun.coeFn_mk _ _).symm α).trans (hfH α α.property)⟩

/-- **`Hᵏ_Λ` is complete**, so it is a real Hilbert space. -/
instance instCompleteSpaceSobolevSpace : CompleteSpace (sobolevSpace Λ k) := by
  have hiso : Isometry (jet Λ k) := AddMonoidHomClass.isometry_of_norm _ norm_jet
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  obtain ⟨H, hH⟩ := cauchySeq_tendsto_of_complete (hiso.uniformContinuous.comp_cauchySeq hx)
  obtain ⟨y, rfl⟩ := exists_jet_eq_of_tendsto hH
  exact ⟨y, hiso.isEmbedding.tendsto_nhds_iff.2 hH⟩

/-! ### Vector-valued functions -/

variable (Λ k) in
/-- **The mixed Sobolev space of maps to `ℝᴺ`**, whose norm is the Euclidean norm of the norms of
the coordinates. -/
abbrev sobolevSpaceVec (N : ℕ) : Type :=
  PiLp 2 fun _ : Fin N ↦ sobolevSpace Λ k

/-- The norm of `sobolevSpaceVec` is the mixed Sobolev norm `sobolevNormSqVec` over any fundamental
domain. -/
theorem eNorm_sq_eq_sobolevNormSqVec {N : ℕ} (hF : IsAddFundamentalDomain Λ F volume)
    (x : sobolevSpaceVec Λ k N) :
    ‖x‖ₑ ^ 2 = sobolevNormSqVec F k
      fun z j ↦ (x j : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z := by
  rw [sobolevNormSqVec_def, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, eNorm_sq_eq_sobolevNormSq hF]

end TauCeti.PartiallyPeriodicSobolev
