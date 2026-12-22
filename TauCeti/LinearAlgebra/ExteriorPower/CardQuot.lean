/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Length
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Invertible
import TauCeti.RingTheory.Ideal.Quotient.LinearEquiv
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.PruferDomain.Dedekind
import TauCeti.RingTheory.PruferDomain.Projective
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-!
# The index of a top exterior power

Let `R` be a Dedekind domain, `F` a finite projective `R`-module of rank `n` and `N` a submodule
such that `F ⧸ N` is torsion. The top exterior power `⋀[R]^n N` has in `⋀[R]^n F` the same index
as `N` has in `F`, both as a cardinality and as a length. So taking determinants does not change
the index.

The proof enlarges `N` by one element `e` which a maximal ideal `𝔭` maps into `N`. Then both
`N + R e` modulo `N` and the corresponding quotient of top exterior powers are isomorphic to
`R ⧸ 𝔭`.

## Main results

* `Submodule.cardQuot_range_exteriorPower_map_subtype`: the index of the image of `⋀[R]^n N`.
* `Submodule.length_quotient_range_exteriorPower_map_subtype`: the same for lengths.
* `LinearMap.cardQuot_range_exteriorPower_map_of_isTorsion`,
  `LinearMap.length_quotient_range_exteriorPower_map_of_isTorsion`: the same for
  the range of a linear map with torsion cokernel.
-/

public section

open Module TensorProduct exteriorPower
open Ideal (quotientEquivOfIsMaximal quotientEquivOfIsMaximal_apply_mk)

variable {R : Type*} [CommRing R]
variable {E F : Type*} [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- If `A` has rank at most one, `𝔭 A ≤ B` and `A` is not contained in `B`, then the image of `A`
modulo `B` is `R ⧸ 𝔭`. -/
private theorem nonempty_quotient_equiv_map_mkQ [IsDomain R] {X : Type*} [AddCommGroup X]
    [Module R X] (p : Ideal R) [p.IsMaximal] (A B : Submodule R X) [Module.Finite R A]
    [Module.Projective R A] (hA : finrank R A ≤ 1) (hpA : p • A ≤ B) (hAB : ¬ A ≤ B) :
    Nonempty ((R ⧸ p) ≃ₗ[R] A.map B.mkQ) := by
  let := Ideal.Quotient.field p
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1
    ((finrank_quotient_tensorProduct_eq_finrank A p).trans_le hA)
  obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective _ (quotTensorEquivQuotSMul A p v)
  have hgen (a : A) : ∃ r : R, a - r • g ∈ p • (⊤ : Submodule R A) := by
    obtain ⟨c, hc⟩ := hv (1 ⊗ₜ a)
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨r, (Submodule.Quotient.eq (p • (⊤ : Submodule R A))).1 ?_⟩
    have h := congrArg (quotTensorEquivQuotSMul A p) hc
    rw [← hr, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul, map_smul, ← hg] at h
    rw [quotTensorEquivQuotSMul_mk_one_tmul] at h
    exact h.symm
  have hsmall (z : A) (hz : z ∈ p • (⊤ : Submodule R A)) : (z : X) ∈ B := by
    refine Submodule.smul_induction_on hz (fun a ha w _ ↦ ?_) fun v w hv hw ↦ ?_
    · exact hpA (Submodule.smul_mem_smul ha w.property)
    · exact add_mem hv hw
  have hsub (a : A) : ∃ r : R, r • B.mkQ g = B.mkQ a := by
    obtain ⟨r, hr⟩ := hgen a
    refine ⟨r, ?_⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply]
    exact ((Submodule.Quotient.eq B).2
      (by simpa only [AddSubgroupClass.coe_sub, SetLike.val_smul] using hsmall _ hr)).symm
  refine ⟨quotientEquivOfIsMaximal p (⟨B.mkQ g, g, g.property, rfl⟩ : A.map B.mkQ)
    (fun h ↦ hAB fun a ha ↦ ?_) (fun a ha ↦ Subtype.ext ?_) fun ⟨q, a, ha, hq⟩ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := hsub ⟨a, ha⟩
    have h0 : B.mkQ g = 0 := by simpa only [ZeroMemClass.coe_zero] using congrArg Subtype.val h
    rw [h0, smul_zero, eq_comm, Submodule.mkQ_apply] at hr
    exact (Submodule.Quotient.mk_eq_zero B).1 hr
  · rw [SetLike.val_smul, ZeroMemClass.coe_zero, ← map_smul, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero B).2 (hpA (Submodule.smul_mem_smul ha g.property))
  · obtain ⟨r, hr⟩ := hsub ⟨a, ha⟩
    exact ⟨r, Subtype.ext (hr.trans hq)⟩

variable [IsDedekindDomain R]

namespace Submodule

omit [IsDedekindDomain R] in
/-- If `n` elements of `N` are linearly dependent modulo `𝔭 M`, then their wedge lies in `𝔭`
times the image of the top exterior power of `M`. -/
private theorem ιMulti_mem_smul_range {p : Ideal R} [p.IsMaximal] {n : ℕ} (x : Fin n → F)
    (c : Fin n → R) (j : Fin n) (hj : c j ∉ p) (M : Submodule R F) (hx : ∀ i, x i ∈ M)
    (hc : ∑ i, c i • (⟨x i, hx i⟩ : M) ∈ p • (⊤ : Submodule R M)) :
    ιMulti R n x ∈ p • LinearMap.range (exteriorPower.map n M.subtype) := by
  set y : Fin n → M := fun i ↦ ⟨x i, hx i⟩
  let φ := (ιMulti R n (M := F)).compLinearMap M.subtype
  have hφ (z : Fin n → M) : φ z ∈ LinearMap.range (exteriorPower.map n M.subtype) :=
    ⟨ιMulti R n z, map_apply_ιMulti _ _⟩
  have key : ∀ z ∈ p • (⊤ : Submodule R M),
      φ (Function.update y j z) ∈ p • LinearMap.range (exteriorPower.map n M.subtype) := by
    intro z hz
    refine Submodule.smul_induction_on hz (fun a ha w _ ↦ ?_) fun v w hv hw ↦ ?_
    · rw [φ.map_update_smul]
      exact smul_mem_smul ha (hφ _)
    · rw [φ.map_update_add]
      exact add_mem hv hw
  have hsum : φ (Function.update y j (∑ i, c i • y i)) = c j • φ y := by
    rw [φ.map_update_sum, Finset.sum_eq_single j]
    · rw [φ.map_update_smul, Function.update_eq_self]
    · intro i _ hij
      rw [φ.map_update_smul, φ.map_update_self _ hij.symm, smul_zero]
    · simp
  have hmem : c j • φ y ∈ p • LinearMap.range (exteriorPower.map n M.subtype) := hsum ▸ key _ hc
  obtain ⟨d, i, hi, hd⟩ := Ideal.IsMaximal.exists_inv ‹p.IsMaximal› hj
  have : φ y = d • c j • φ y + i • φ y := by rw [smul_smul, ← add_smul, hd, one_smul]
  have hy : φ y ∈ p • LinearMap.range (exteriorPower.map n M.subtype) := by
    rw [this]
    exact add_mem (smul_mem _ _ hmem) (smul_mem_smul hi (hφ _))
  exact hy

omit [IsDedekindDomain R] in
/-- If `𝔭 e ⊆ N`, then `𝔭` maps the top exterior power of `N + R e` into that of `N`. -/
private theorem smul_range_le_range {p : Ideal R} {n : ℕ} (N : Submodule R F) (e : F)
    (hp : ∀ a ∈ p, a • e ∈ N) :
    p • LinearMap.range (exteriorPower.map n (N ⊔ span R {e}).subtype) ≤
      LinearMap.range (exteriorPower.map n N.subtype) := by
  have hN (z : Fin n → F) (hz : ∀ i, z i ∈ N) :
      ιMulti R n z ∈ LinearMap.range (exteriorPower.map n N.subtype) :=
    ⟨ιMulti R n fun i ↦ ⟨z i, hz i⟩, map_apply_ιMulti _ _⟩
  rw [smul_le]
  rintro a ha _ ⟨w, rfl⟩
  have hw : w ∈ span R (Set.range (ιMulti R n (M := ↥(N ⊔ span R {e})))) := by
    rw [ιMulti_span]; trivial
  induction hw using span_induction with
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, smul_add]; exact add_mem hv hw
  | smul b v _ hv => rw [map_smul, smul_comm]; exact smul_mem _ b hv
  | mem w hw =>
    obtain ⟨x, rfl⟩ := hw
    have hx i : ∃ y ∈ N, ∃ r : R, y + r • e = x i := by
      obtain ⟨y, hy, z, hz, h⟩ := mem_sup.1 (x i).property
      obtain ⟨r, rfl⟩ := mem_span_singleton.1 hz
      exact ⟨y, hy, r, h⟩
    choose y hy r hr using hx
    have : (N ⊔ span R {e}).subtype ∘ x = (fun i ↦ r i • e) + y := by
      funext i; simp [← hr i, add_comm]
    rw [map_apply_ιMulti, this, ← AlternatingMap.coe_multilinearMap,
      MultilinearMap.map_add_univ, Finset.smul_sum]
    refine sum_mem fun s _ ↦ ?_
    have : s.piecewise (fun i ↦ r i • e) y = s.piecewise (fun i ↦ r i • s.piecewise
        (fun _ ↦ e) y i) (s.piecewise (fun _ ↦ e) y) := by
      funext i; by_cases hi : i ∈ s <;> simp [hi]
    rw [this, MultilinearMap.map_piecewise_smul, AlternatingMap.coe_multilinearMap, smul_comm]
    refine smul_mem _ _ ?_
    set z := s.piecewise (fun _ ↦ e) y with hzdef
    rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact smul_mem _ a (hN _ fun i ↦ by simp [hzdef, hy])
    have hzj : z j = e := by simp [hzdef, hj]
    by_cases h : ∃ k ∈ s, k ≠ j
    · obtain ⟨k, hk, hkj⟩ := h
      rw [(ιMulti R n).map_eq_zero_of_eq z (by simp [hzdef, hj, hk]) hkj, smul_zero]
      exact zero_mem _
    rw [← Function.update_eq_self j z, ← (ιMulti R n).map_update_smul, hzj]
    refine hN _ fun i ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · simpa using hp a ha
    have hi : i ∉ s := fun hi ↦ h ⟨i, hi, hij⟩
    simp [hij, hzdef, hi, hy]

variable [Module.Finite R F] [Module.Projective R F]

/-- Elements of a submodule `N` of `M` with `𝔭 M ⊆ N ≠ M` are linearly dependent modulo `𝔭 M`
if there are at least `rank M` of them. -/
private theorem exists_sum_smul_mem_smul_top {p : Ideal R} [p.IsMaximal] {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] {n : ℕ}
    (hn : finrank R M ≤ n) (N : Submodule R M) (hpN : p • ⊤ ≤ N) (e : M) (he : e ∉ N)
    (x : Fin n → M) (hx : ∀ i, x i ∈ N) :
    ∃ (c : Fin n → R) (j : Fin n), c j ∉ p ∧ ∑ i, c i • x i ∈ p • (⊤ : Submodule R M) := by
  let := Ideal.Quotient.field p
  have h0 (m : M) : (1 : R ⧸ p) ⊗ₜ[R] m = 0 ↔ m ∈ p • (⊤ : Submodule R M) := by
    rw [← (quotTensorEquivQuotSMul M p).map_eq_zero_iff, quotTensorEquivQuotSMul_mk_one_tmul,
      Submodule.Quotient.mk_eq_zero]
  have hsum (c : Fin n → R) : ∑ i, Ideal.Quotient.mk p (c i) • (1 : R ⧸ p) ⊗ₜ[R] x i =
      (1 : R ⧸ p) ⊗ₜ[R] ∑ i, c i • x i := by
    rw [tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul, tmul_smul]
  have hdep : ¬ LinearIndependent (R ⧸ p) fun i ↦ (1 : R ⧸ p) ⊗ₜ[R] x i := by
    intro hli
    have hdim := finrank_quotient_tensorProduct_eq_finrank M p
    have htop := hli.span_eq_top_of_card_eq_finrank' <| le_antisymm
      hli.fintype_card_le_finrank (by rw [hdim, Fintype.card_fin]; exact hn)
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun (R ⧸ p)).1
      (htop ▸ mem_top : (1 : R ⧸ p) ⊗ₜ[R] e ∈ _)
    choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (c i)
    simp_rw [← hr, hsum] at hc
    rw [eq_comm, ← sub_eq_zero, ← tmul_sub, h0] at hc
    exact he <| (N.sub_mem_iff_left (sum_mem fun i _ ↦ N.smul_mem _ (hx i))).1 (hpN hc)
  obtain ⟨c, hc, j, hj⟩ := Fintype.not_linearIndependent_iff.1 hdep
  choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (c i)
  simp_rw [← hr, hsum, h0] at hc
  exact ⟨r, j, fun h ↦ hj <| by rw [← hr, Ideal.Quotient.eq_zero_iff_mem.2 h], hc⟩

/-- The image of the top exterior power of a submodule with torsion quotient is not zero. -/
private theorem range_exteriorPower_map_subtype_ne_bot {n : ℕ} (hn : finrank R F = n)
    (N : Submodule R F) (htor : Module.IsTorsion R (F ⧸ N)) :
    LinearMap.range (exteriorPower.map n N.subtype) ≠ ⊥ := by
  have : Nontrivial (⋀[R]^n F) :=
    nontrivial_of_finrank_eq_succ (n := 0) (by rw [finrank_eq_choose, hn, Nat.choose_self])
  obtain ⟨r, hr, hr0⟩ := annihilator_top_inter_nonZeroDivisors htor
  have hrN (y : F) : r • y ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact mem_annihilator.1 hr _ mem_top
  intro hB
  have h0 (x : Fin n → F) : ιMulti R n x = 0 := by
    have hmem : ιMulti R n (fun i ↦ r • x i) ∈ LinearMap.range (exteriorPower.map n N.subtype) :=
      ⟨ιMulti R n fun i ↦ ⟨r • x i, hrN _⟩, map_apply_ιMulti _ _⟩
    rw [hB, mem_bot, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_smul_univ] at hmem
    exact (smul_eq_zero.1 hmem).resolve_left
      (Finset.prod_ne_zero_iff.2 fun _ _ ↦ nonZeroDivisors.ne_zero hr0)
  have : Subsingleton (⋀[R]^n F) := by
    refine subsingleton_of_forall_eq 0 fun w ↦ ?_
    have hw : w ∈ span R (Set.range (ιMulti R n (M := F))) := by
      rw [ιMulti_span]; trivial
    exact (mem_bot R).1 (span_le.2 (by rintro _ ⟨x, rfl⟩; simp [h0 x]) hw)
  exact not_subsingleton (⋀[R]^n F) this

/-- If `e ∉ N` and `𝔭 e ⊆ N`, the top exterior power of `N + R e` is not contained in that
of `N`. -/
private theorem not_range_le_range {p : Ideal R} [p.IsMaximal] {n : ℕ} (hn : finrank R F = n)
    (N : Submodule R F) (htor : Module.IsTorsion R (F ⧸ N)) (e : F) (he : e ∉ N)
    (hp : ∀ a ∈ p, a • e ∈ N) :
    ¬ LinearMap.range (exteriorPower.map n (N ⊔ span R {e}).subtype) ≤
      LinearMap.range (exteriorPower.map n N.subtype) := by
  set M := N ⊔ span R {e}
  intro hAB
  have hpN : p • (⊤ : Submodule R M) ≤ N.submoduleOf M := by
    rw [smul_le]
    rintro a ha ⟨m, hm⟩ _
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 hm
    obtain ⟨b, rfl⟩ := mem_span_singleton.1 hz
    simp only [submoduleOf, mem_comap, subtype_apply, SetLike.val_smul]
    rw [smul_add, smul_comm a b]
    exact add_mem (N.smul_mem _ hy) (N.smul_mem _ (hp a ha))
  have hBp : LinearMap.range (exteriorPower.map n N.subtype) ≤
      p • LinearMap.range (exteriorPower.map n M.subtype) := by
    rw [LinearMap.range_eq_map, ← ιMulti_span, map_span_le]
    rintro _ ⟨x, rfl⟩
    rw [map_apply_ιMulti]
    have hxM i : (x i : F) ∈ M := mem_sup_left (x i).property
    obtain ⟨c, j, hj, hc⟩ := exists_sum_smul_mem_smul_top (p := p)
      (hn ▸ M.finrank_le : finrank R M ≤ n) (N.submoduleOf M) hpN
      ⟨e, mem_sup_right (mem_span_singleton_self e)⟩ he (fun i ↦ ⟨x i, hxM i⟩)
      fun i ↦ (x i).property
    exact ιMulti_mem_smul_range _ c j hj M hxM hc
  obtain ⟨r, hr, h0⟩ := exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul p _
    (Module.Finite.iff_fg.1 inferInstance) (hAB.trans hBp)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact Ideal.IsMaximal.ne_top ‹p.IsMaximal› (p.eq_top_iff_one.2 (by simpa using hr))
  refine range_exteriorPower_map_subtype_ne_bot hn N htor (le_bot_iff.1 fun w hw ↦ ?_)
  have := invertible_of_finrank_eq hn
  have hw0 : r • w = 0 := h0 w <| by
    exact range_map_le_range_map (by simp only [range_subtype, M, le_sup_left]) hw
  exact (mem_bot R).2 ((smul_eq_zero.1 hw0).resolve_left hr0)

/-- One step: if `e ∉ N` and a maximal ideal `𝔭` maps `e` into `N`, then enlarging `N` by `e`
changes the top exterior power by the same quotient as it changes `N`. -/
private theorem nonempty_quotient_equiv {p : Ideal R} [p.IsMaximal] {n : ℕ} (hn : finrank R F = n)
    (N : Submodule R F) (htor : Module.IsTorsion R (F ⧸ N)) (e : F) (he : e ∉ N)
    (hp : ∀ a ∈ p, a • e ∈ N) :
    Nonempty ((N ⊔ span R {e}).map N.mkQ ≃ₗ[R]
      (LinearMap.range (exteriorPower.map n (N ⊔ span R {e}).subtype)).map
        (LinearMap.range (exteriorPower.map n N.subtype)).mkQ) := by
  have hAB := not_range_le_range hn N htor e he hp
  have hpA := smul_range_le_range (n := n) N e hp
  set M := N ⊔ span R {e}
  set A := LinearMap.range (exteriorPower.map n M.subtype)
  set B := LinearMap.range (exteriorPower.map n N.subtype)
  -- `A` has rank at most one, so it is generated by one element `g` modulo `𝔭 A`
  have hA : finrank R A ≤ 1 :=
    A.finrank_le.trans_eq (by rw [finrank_eq_choose, hn, Nat.choose_self])
  have := invertible_of_finrank_eq hn
  obtain ⟨eA⟩ := nonempty_quotient_equiv_map_mkQ p A B hA hpA hAB
  -- the same for the image of `M` modulo `N`, generated by `e`
  have heM : e ∈ M := mem_sup_right (mem_span_singleton_self e)
  have h0 : (⟨N.mkQ e, mem_map_of_mem heM⟩ : M.map N.mkQ) ≠ 0 := fun h ↦ he <| by
    simpa only [ZeroMemClass.coe_zero, mkQ_apply, Submodule.Quotient.mk_eq_zero]
      using congrArg Subtype.val h
  have hp0 (a : R) (ha : a ∈ p) : a • (⟨N.mkQ e, mem_map_of_mem heM⟩ : M.map N.mkQ) = 0 :=
    Subtype.ext <| by
      rw [SetLike.val_smul, ZeroMemClass.coe_zero, ← map_smul, mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero N).2 (hp a ha)
  have eM := quotientEquivOfIsMaximal p _ h0 hp0
    fun ⟨q, m, hm, hq⟩ ↦ by
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 hm
      obtain ⟨b, rfl⟩ := mem_span_singleton.1 hz
      refine ⟨b, Subtype.ext <| Eq.trans ?_ hq⟩
      rw [LinearMap.toSpanSingleton_apply, SetLike.val_smul, map_add, map_smul]
      rw [mkQ_apply N y,
        (Submodule.Quotient.mk_eq_zero N).2 hy, zero_add]
  exact ⟨eM.symm.trans eA⟩

/-- Index and length of the image of `⋀[R]^n N`, proved by one induction on `N`. -/
private theorem cardQuot_and_length {n : ℕ} (hn : finrank R F = n) (N : Submodule R F)
    (htor : Module.IsTorsion R (F ⧸ N)) :
    (LinearMap.range (exteriorPower.map n N.subtype)).cardQuot = N.cardQuot ∧
      length R (⋀[R]^n F ⧸ LinearMap.range (exteriorPower.map n N.subtype)) =
        length R (F ⧸ N) := by
  induction N using IsNoetherian.induction with
  | hgt N ih =>
    by_cases hN : N = ⊤
    · subst hN
      have : LinearMap.range (exteriorPower.map n (⊤ : Submodule R F).subtype) = ⊤ :=
        LinearMap.range_eq_top.2 <| map_surjective fun y ↦ ⟨⟨y, mem_top⟩, rfl⟩
      rw [this, cardQuot_top, cardQuot_top, length_eq_zero, length_eq_zero]
      exact ⟨rfl, rfl⟩
    have : Nontrivial (F ⧸ N) := Submodule.Quotient.nontrivial_iff.2 hN
    obtain ⟨p, hpr, x, hx⟩ := (associatedPrimes.nonempty R (F ⧸ N)).imp
      fun p hp ↦ (isAssociatedPrime_iff (R := R)).1 hp
    obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hp (a : R) (ha : a ∈ p) : a • e ∈ N := by
      rw [hx, mem_colon_singleton, mem_bot] at ha
      exact (Submodule.Quotient.mk_eq_zero _).1 ha
    have he : e ∉ N := fun h ↦ hpr.ne_top <| by
      rw [hx, (Submodule.Quotient.mk_eq_zero _).2 h, colon_singleton_zero]
    have hp0 : p ≠ ⊥ := by
      obtain ⟨a, ha⟩ := @htor (Submodule.Quotient.mk e)
      refine fun h ↦ nonZeroDivisors.ne_zero a.property <| (mem_bot R).1 <| h ▸ ?_
      rw [hx, mem_colon_singleton, mem_bot]
      exact ha
    have : p.IsMaximal := hpr.isMaximal hp0
    have hlt : N < N ⊔ span R {e} :=
      left_lt_sup.2 fun h ↦ he (h (mem_span_singleton_self e))
    have htor' : Module.IsTorsion R (F ⧸ N ⊔ span R {e}) := fun y ↦ by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨a, ha⟩ := @htor (Submodule.Quotient.mk y)
      exact ⟨a, (Submodule.Quotient.mk_eq_zero _).2 <|
        mem_sup_left ((Submodule.Quotient.mk_eq_zero N).1 ha)⟩
    obtain ⟨hcard, hlength⟩ := ih _ hlt htor'
    obtain ⟨φ⟩ := nonempty_quotient_equiv hn N htor e he hp
    set A := LinearMap.range (exteriorPower.map n (N ⊔ span R {e}).subtype)
    set B := LinearMap.range (exteriorPower.map n N.subtype)
    have hBA : B ≤ A := range_map_le_range_map (by simp only [range_subtype, le_sup_left])
    constructor
    · rw [cardQuot_apply, cardQuot_apply, ← card_quotient_mul_card_quotient A B hBA,
        ← card_quotient_mul_card_quotient _ _ hlt.le, ← cardQuot_apply A,
        ← cardQuot_apply (N ⊔ span R {e}), hcard, Nat.card_congr φ.toEquiv]
    · rw [TauCeti.length_quotient_eq_length_map_add_length_quotient_sup A B,
        TauCeti.length_quotient_eq_length_map_add_length_quotient_sup (N ⊔ span R {e}) N,
        sup_eq_right.2 hBA, sup_eq_right.2 hlt.le, hlength, φ.length_eq]

/-- Over a Dedekind domain, let `F` be a finite projective module of rank `n` and `N` a submodule
with torsion quotient. The image of `⋀[R]^n N` in `⋀[R]^n F` has the same index as `N` in `F`. -/
theorem cardQuot_range_exteriorPower_map_subtype {n : ℕ} (hn : finrank R F = n)
    (N : Submodule R F) (htor : Module.IsTorsion R (F ⧸ N)) :
    (LinearMap.range (exteriorPower.map n N.subtype)).cardQuot = N.cardQuot :=
  (cardQuot_and_length hn N htor).1

/-- Over a Dedekind domain, let `F` be a finite projective module of rank `n` and `N` a submodule
with torsion quotient. The quotient of `⋀[R]^n F` by the image of `⋀[R]^n N` has the same length
as `F ⧸ N`. -/
theorem length_quotient_range_exteriorPower_map_subtype {n : ℕ} (hn : finrank R F = n)
    (N : Submodule R F) (htor : Module.IsTorsion R (F ⧸ N)) :
    length R (⋀[R]^n F ⧸ LinearMap.range (exteriorPower.map n N.subtype)) = length R (F ⧸ N) :=
  (cardQuot_and_length hn N htor).2

end Submodule

namespace LinearMap

variable [Module.Finite R F] [Module.Projective R F]

/-- Over a Dedekind domain, let `f` be a linear map with torsion cokernel into a finite
projective module of rank `n`. Then `⋀[R]^n f` has the same index as `f`. -/
theorem cardQuot_range_exteriorPower_map_of_isTorsion {n : ℕ} (hn : finrank R F = n) (f : E →ₗ[R] F)
    (htor : Module.IsTorsion R (F ⧸ range f)) :
    (range (exteriorPower.map n f)).cardQuot = (range f).cardQuot := by
  rw [range_map_eq_range_map_subtype, Submodule.cardQuot_range_exteriorPower_map_subtype hn _ htor]

/-- Over a Dedekind domain, let `f` be a linear map with torsion cokernel into a finite
projective module of rank `n`. Then the cokernels of `⋀[R]^n f` and `f` have the same length. -/
theorem length_quotient_range_exteriorPower_map_of_isTorsion {n : ℕ} (hn : finrank R F = n)
    (f : E →ₗ[R] F) (htor : Module.IsTorsion R (F ⧸ range f)) :
    length R (⋀[R]^n F ⧸ range (exteriorPower.map n f)) = length R (F ⧸ range f) := by
  rw [range_map_eq_range_map_subtype,
    Submodule.length_quotient_range_exteriorPower_map_subtype hn _ htor]

end LinearMap
