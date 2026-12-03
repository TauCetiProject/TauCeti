/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Adjunction
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.DetTwist.Basic

import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Hyperplane-fixer averages in the Hall algebra of `GL_n(k)`

For a finite field `k`, a finite-dimensional `k`-vector space `V`, and a nonzero linear functional
`φ : Module.Dual k V` with kernel `H = LinearMap.ker φ`, the pointwise fixer
`N = fixingSubgroup (Module.End k V)ˣ (H : Set V)` is parametrized bijectively by
`(Module.End k k)ˣ × (k →ₗ[k] H)` via block upper triangular automorphisms on `H × k ≃ₗ[k] V`.
Averaging `F (ofEnd g) * χ⁻¹ (LinearMap.det g)` over `g ∈ N` evaluates the rank-`1` multiplication
adjoint `mulAdjoint 1 χ.detChar F` at `ofEnd (1 : Module.End k H)`.

## Main results

* `TauCeti.HallAlgebra.isCuspidal_rankPart_one`: every rank-`1` Hall algebra function is cuspidal.
* `TauCeti.HallAlgebra.mulAdjoint_one_mul`: `mulAdjoint 1 f` is a derivation of `HallAlgebra k`.
* `TauCeti.HallAlgebra.mulAdjoint_one_multiset_prod_eq_zero`: `mulAdjoint 1 f` annihilates any
  Hall-algebra product of elements in its kernel.
* `TauCeti.HallAlgebra.fixingSubgroupEquivProd` and `det_fixingSubgroupEquivProd`: parametrization
  and determinant formula for `fixingSubgroup (Module.End k V)ˣ (H : Set V)` given
  a splitting `e : V ≃ₗ[k] H × W`.
* `TauCeti.HallAlgebra.expect_ofEnd_mul_inv_det_fixingSubgroup`: the average of
  `F (ofEnd g) * χ⁻¹ (LinearMap.det g)` over `fixingSubgroup (Module.End k V)ˣ (ker φ)` equals
  `mulAdjoint 1 χ.detChar F (ofEnd (1 : Module.End k (ker φ)))`.
* `TauCeti.HallAlgebra.expect_ofEnd_mul_inv_det_fixingSubgroup_eq_zero_of_isCuspidal` and
  `TauCeti.HallAlgebra.expect_ofEnd_mul_inv_det_fixingSubgroup_multiset_prod_eq_zero`: vanishing
  corollaries for cuspidal functions (when `2 ≤ finrank k V`) and products of cuspidal functions
  orthogonal to `χ.detChar` in rank `1`.

## References

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic PBC),
  `src/Lib/LocalGL/Green/LabelCharacters.lean` (`New.finMean_labelChar_mul_inv_det_hyperplaneGroup`,
  `New.skew_detChar_labelChar_eq_zero`).
-/

public section

open Module TauCeti.SimilarityClass ComplexConjugate
open scoped BigOperators

namespace TauCeti.HallAlgebra

/-- Every Hall algebra function supported in rank `1` is cuspidal, since `a.dim + b.dim = 1`
cannot hold with both `a.dim ≠ 0` and `b.dim ≠ 0`. -/
theorem isCuspidal_rankPart_one {k : Type*} [Field k] [Fintype k] (F : HallAlgebra k) :
    (rankPart 1 F).IsCuspidal := by
  refine isCuspidal_iff.mpr fun a b ha hb ↦ ?_
  rw [blockAverage_rankPart]
  have hne : a.dim + b.dim ≠ 1 := by omega
  simp [hne]

/-- For every `f : HallAlgebra k`, the rank-`1` multiplication adjoint `mulAdjoint 1 f` is a
derivation of `HallAlgebra k`: `∂_{1, f}(F ∗ H) = ∂_{1, f} F ∗ H + F ∗ ∂_{1, f} H`. -/
theorem mulAdjoint_one_mul {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    (f F H : HallAlgebra k) :
    mulAdjoint 1 f (F * H) = mulAdjoint 1 f F * H + F * mulAdjoint 1 f H := by
  have h : mulAdjoint 1 (rankPart 1 f) = mulAdjoint 1 f := funext fun _ ↦ by simp
  rw [← h]
  exact mulAdjoint_mul (isCuspidal_rankPart_one f) one_ne_zero F H

/-- If `mulAdjoint 1 f` annihilates every factor in a multiset `s`, then it annihilates their
Hall-algebra product. -/
theorem mulAdjoint_one_multiset_prod_eq_zero {k ι : Type*} [Field k] [Fintype k] [DecidableEq k]
    (f : HallAlgebra k) {s : Multiset ι} {g : ι → HallAlgebra k}
    (hg : ∀ i ∈ s, mulAdjoint 1 f (g i) = 0) :
    mulAdjoint 1 f (s.map g).prod = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mulAdjoint_one_mul,
      hg a (Multiset.mem_cons_self a s), ih fun i hi ↦ hg i (Multiset.mem_cons_of_mem hi),
      zero_mul, mul_zero, add_zero]

/-- Given a linear equivalence `e : V ≃ₗ[k] H × W` identifying a submodule `H ≤ V` with the first
factor, the pointwise fixer `fixingSubgroup (Module.End k V)ˣ (H : Set V)` is parametrized
bijectively by `(Module.End k W)ˣ × (W →ₗ[k] H)` via block upper triangular automorphisms. -/
def fixingSubgroupEquivProd {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {H : Submodule k V} (e : V ≃ₗ[k] H × W)
    (he : ∀ h : H, e h = (h, 0)) :
    ((Module.End k W)ˣ × (W →ₗ[k] H)) ≃ fixingSubgroup (Module.End k V)ˣ (H : Set V) where
  toFun p :=
    ⟨{ val := e.symm.conj (Module.End.blockTriangular (1 : Module.End k H) p.fst.val p.snd)
       inv := e.symm.conj (Module.End.blockTriangular (1 : Module.End k H) p.fst⁻¹.val
         (-p.snd.comp p.fst⁻¹.val))
       val_inv := LinearMap.ext fun v ↦ by
         have h1 : p.fst.val (p.fst⁻¹.val (e v).snd) = (e v).snd :=
           LinearMap.congr_fun p.fst.mul_inv (e v).snd
         simp [LinearEquiv.conj_apply, h1, -Units.val_inv_eq_inv_val]
       inv_val := LinearMap.ext fun v ↦ by
         have h1 : p.fst⁻¹.val (p.fst.val (e v).snd) = (e v).snd :=
           LinearMap.congr_fun p.fst.inv_mul (e v).snd
         simp [LinearEquiv.conj_apply, h1, -Units.val_inv_eq_inv_val] },
     (mem_fixingSubgroup_iff _).mpr fun v hv ↦ by
       have he_symm : e.symm (⟨v, hv⟩, 0) = v := by rw [← he ⟨v, hv⟩, e.symm_apply_apply]
       simp [LinearEquiv.conj_apply, he ⟨v, hv⟩, he_symm]⟩
  invFun u :=
    ({ val := (LinearMap.snd k H W).comp ((e.conj u.val.val).comp (LinearMap.inr k H W))
       inv := (LinearMap.snd k H W).comp ((e.conj u.val⁻¹.val).comp (LinearMap.inr k H W))
       val_inv := LinearMap.ext fun c ↦ by
         set z := e.conj u.val⁻¹.val (0, c)
         have h1 : u.val.val (u.val⁻¹.val (e.symm (0, c))) = e.symm (0, c) :=
           LinearMap.congr_fun u.val.mul_inv _
         have h2 : (e.conj u.val.val z).snd = c := by simp [z, LinearEquiv.conj_apply, h1]
         have hw : u.val.val z.fst = z.fst :=
           (mem_fixingSubgroup_iff _).mp u.property z.fst z.fst.property
         have hs : e.symm (z.fst, 0) = z.fst := by rw [← he z.fst, e.symm_apply_apply]
         have hz : z = (z.fst, 0) + (0, z.snd) := by ext <;> simp
         have h0 : (e.conj u.val.val (z.fst, 0)).snd = 0 := by
           simp [LinearEquiv.conj_apply, hs, hw, he]
         rw [hz, map_add, Prod.snd_add, h0, zero_add] at h2
         exact h2
       inv_val := LinearMap.ext fun c ↦ by
         set z := e.conj u.val.val (0, c)
         have h1 : u.val⁻¹.val (u.val.val (e.symm (0, c))) = e.symm (0, c) :=
           LinearMap.congr_fun u.val.inv_mul _
         have h2 : (e.conj u.val⁻¹.val z).snd = c := by simp [z, LinearEquiv.conj_apply, h1]
         have hw : u.val⁻¹.val z.fst = z.fst :=
           (mem_fixingSubgroup_iff _).mp (inv_mem u.property) z.fst z.fst.property
         have hs : e.symm (z.fst, 0) = z.fst := by rw [← he z.fst, e.symm_apply_apply]
         have hz : z = (z.fst, 0) + (0, z.snd) := by ext <;> simp
         have h0 : (e.conj u.val⁻¹.val (z.fst, 0)).snd = 0 := by
           simp [LinearEquiv.conj_apply, hs, hw, he]
         rw [hz, map_add, Prod.snd_add, h0, zero_add] at h2
         exact h2 },
     (LinearMap.fst k H W).comp ((e.conj u.val.val).comp (LinearMap.inr k H W)))
  left_inv p := by
    refine Prod.ext (Units.ext (LinearMap.ext fun c ↦ ?_)) (LinearMap.ext fun c ↦ ?_) <;>
      simp [LinearEquiv.conj_apply]
  right_inv u := Subtype.ext <| Units.ext <| LinearMap.ext fun v ↦ by
    have hv : e v = ((e v).fst, 0) + (0, (e v).snd) := by ext <;> simp
    have hfix : u.val.val (e v).fst = (e v).fst :=
      (mem_fixingSubgroup_iff _).mp u.property (e v).fst (e v).fst.property
    have hs : e.symm ((e v).fst, 0) = (e v).fst := by rw [← he (e v).fst, e.symm_apply_apply]
    have hblock : e.conj u.val.val (e v) =
        ((e v).fst + (e.conj u.val.val (0, (e v).snd)).fst,
          (e.conj u.val.val (0, (e v).snd)).snd) := by
      rw [hv, map_add]; ext <;> simp [LinearEquiv.conj_apply, hs, hfix, he]
    simpa [LinearEquiv.conj_apply] using congrArg e.symm hblock.symm

/-- The determinant of `fixingSubgroupEquivProd e he (g, x)` equals the determinant of its
quotient-block automorphism `g : (Module.End k W)ˣ`. -/
theorem det_fixingSubgroupEquivProd {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] [AddCommGroup W] [Module k W] {H : Submodule k V}
    (e : V ≃ₗ[k] H × W) (he : ∀ h : H, e h = (h, 0)) (g : (Module.End k W)ˣ) (x : W →ₗ[k] H) :
    LinearMap.det ((fixingSubgroupEquivProd e he (g, x)).val : Module.End k V) =
      LinearMap.det (g : Module.End k W) := by
  have hH_inv : ∀ v ∈ H, ((fixingSubgroupEquivProd e he (g, x)).val : Module.End k V) v ∈ H :=
    fun v hv ↦ by
      have hfix : ((fixingSubgroupEquivProd e he (g, x)).val : Module.End k V) v = v :=
        (mem_fixingSubgroup_iff _).mp (fixingSubgroupEquivProd e he (g, x)).property v hv
      rwa [hfix]
  rw [LinearMap.det_eq_det_mul_det H _ hH_inv]
  have hres : ((fixingSubgroupEquivProd e he (g, x)).val : Module.End k V).restrict hH_inv = 1 :=
    LinearMap.ext fun h ↦ Subtype.ext <|
      (mem_fixingSubgroup_iff _).mp (fixingSubgroupEquivProd e he (g, x)).property h.val h.property
  let π : V →ₗ[k] W := (LinearMap.snd k H W).comp e.toLinearMap
  have hker : LinearMap.ker π = H := by
    ext v
    refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [π, he ⟨v, hv⟩]⟩
    have hev : e v = e (e v).fst := by rw [he]; exact Prod.ext rfl hv
    rw [e.injective hev]; exact (e v).fst.property
  have hsurj : Function.Surjective π := fun w ↦ ⟨e.symm (0, w), by simp [π]⟩
  let q : (V ⧸ H) ≃ₗ[k] W :=
    (Submodule.quotEquivOfEq H _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective π hsurj)
  have hquot : H.mapQ H ((fixingSubgroupEquivProd e he (g, x)).val : Module.End k V)
      (fun v hv ↦ hH_inv v hv) =
      q.symm.toLinearMap ∘ₗ (g : Module.End k W) ∘ₗ q.symm.symm.toLinearMap := by
    refine Submodule.linearMap_qext H (LinearMap.ext fun v ↦ q.injective ?_)
    simp [q, π, fixingSubgroupEquivProd, LinearEquiv.conj_apply]
  rw [hres, map_one LinearMap.det, one_mul, hquot, LinearMap.det_conj]

/-- For a nonzero linear functional `φ : Module.Dual k V`, the average of
`F (ofEnd g) * χ⁻¹ (LinearMap.det g)` over the pointwise fixer
`fixingSubgroup (Module.End k V)ˣ (LinearMap.ker φ : Set V)` equals the rank-`1` multiplication
adjoint `mulAdjoint 1 χ.detChar F` evaluated at the identity on `LinearMap.ker φ`. -/
theorem expect_ofEnd_mul_inv_det_fixingSubgroup
    {k V : Type*} [Field k] [Fintype k] [DecidableEq k]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    {φ : Module.Dual k V} (hφ : φ ≠ 0)
    [Fintype (fixingSubgroup (Module.End k V)ˣ (LinearMap.ker φ : Set V))]
    (χ : MulChar k ℂ) (F : HallAlgebra k) :
    𝔼 g : fixingSubgroup (Module.End k V)ˣ (LinearMap.ker φ : Set V),
        F (ofEnd (g.val : Module.End k V)) * χ⁻¹ (LinearMap.det (g.val : Module.End k V)) =
      mulAdjoint 1 χ.detChar F (ofEnd (1 : Module.End k (LinearMap.ker φ))) := by
  classical
  have : Finite (Module.End k k) := Module.finite_of_finite k
  have : Finite (k →ₗ[k] LinearMap.ker φ) := Module.finite_of_finite k
  let : Fintype (Module.End k k)ˣ := Fintype.ofFinite _
  let : Fintype (k →ₗ[k] LinearMap.ker φ) := Fintype.ofFinite _
  let H : Submodule k V := LinearMap.ker φ
  obtain ⟨L, hL⟩ := H.exists_isCompl
  have hφ_surj : Function.Surjective φ := fun c ↦ by
    obtain ⟨v, hv⟩ := not_forall.mp (mt LinearMap.ext hφ)
    have hv' : φ v ≠ 0 := by simpa using hv
    exact ⟨(c * (φ v)⁻¹) • v, by simp [hv']⟩
  let e : V ≃ₗ[k] H × k := ((Submodule.prodEquivOfIsCompl H L hL).symm).trans <|
    (LinearEquiv.refl k H).prodCongr (LinearEquiv.ofBijective (φ.domRestrict L)
      ⟨fun x y hxy ↦ Subtype.ext (sub_eq_zero.mp <| (Submodule.disjoint_def.mp hL.disjoint) _
          (by simpa [H, LinearMap.mem_ker, map_sub, sub_eq_zero] using hxy)
          (L.sub_mem x.property y.property)),
      fun c ↦ by
        obtain ⟨v, hv⟩ := hφ_surj c
        obtain ⟨⟨h, l⟩, hhl⟩ := (Submodule.prodEquivOfIsCompl H L hL).surjective v
        have hφh : φ h = 0 := h.property
        exact ⟨l, by simpa [← hhl, hφh] using hv⟩⟩)
  have he_mem (h : H) : e h = (h, 0) := by
    have hpre : (Submodule.prodEquivOfIsCompl H L hL).symm (h : V) = (h, 0) :=
      (Submodule.prodEquivOfIsCompl H L hL).symm_apply_eq.mpr (by simp)
    simp [e, hpre]
  let param := fixingSubgroupEquivProd e he_mem
  have hcls (g : (Module.End k k)ˣ) (x : k →ₗ[k] H) :
      ofEnd ((param (g, x)).val : Module.End k V) =
        ofEnd (Module.End.blockTriangular (1 : Module.End k H) (g : Module.End k k) x) :=
    ofEnd_eq_of_apply_eq e fun v ↦ by simp [param, fixingSubgroupEquivProd, LinearEquiv.conj_apply]
  rw [← Fintype.expect_equiv param _ _ (fun _ ↦ rfl), ← Finset.univ_product_univ,
    Finset.expect_product, mulAdjoint_apply, ← Module.finrank_self k, rankInner_finrank_eq_expect]
  refine Finset.expect_congr rfl fun g _ ↦ ?_
  simp only [param, det_fixingSubgroupEquivProd, hcls, MulChar.detChar_ofEnd, ← Complex.star_def,
    MulChar.star_apply', blockAverage_ofEnd, Finset.mul_expect]
  exact Finset.expect_congr rfl fun _ _ ↦ mul_comm _ _

/-- If `F : HallAlgebra k` is cuspidal and `2 ≤ Module.finrank k V`, then the average of
`F (ofEnd g) * χ⁻¹ (LinearMap.det g)` over the pointwise fixer of any hyperplane `LinearMap.ker φ`
(`φ ≠ 0`) vanishes. -/
theorem expect_ofEnd_mul_inv_det_fixingSubgroup_eq_zero_of_isCuspidal
    {k V : Type*} [Field k] [Fintype k]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    {φ : Module.Dual k V} (hφ : φ ≠ 0) (hdim : 2 ≤ Module.finrank k V)
    [Fintype (fixingSubgroup (Module.End k V)ˣ (LinearMap.ker φ : Set V))]
    (χ : MulChar k ℂ) {F : HallAlgebra k} (hF : F.IsCuspidal) :
    𝔼 g : fixingSubgroup (Module.End k V)ˣ (LinearMap.ker φ : Set V),
        F (ofEnd (g.val : Module.End k V)) * χ⁻¹ (LinearMap.det (g.val : Module.End k V)) = 0 := by
  classical
  rw [expect_ofEnd_mul_inv_det_fixingSubgroup hφ χ F,
    mulAdjoint_of_isCuspidal hF one_ne_zero χ.detChar, smul_apply, one_apply, dim_ofEnd]
  have hker : Module.finrank k (LinearMap.ker φ) ≠ 0 := by
    have hφ_surj : Function.Surjective φ := fun c ↦ by
      obtain ⟨v, hv⟩ := not_forall.mp (mt LinearMap.ext hφ)
      have hv' : φ v ≠ 0 := by simpa using hv
      exact ⟨(c * (φ v)⁻¹) • v, by simp [hv']⟩
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self] at h
    omega
  simp [hker]

/-- If `g : ι → HallAlgebra k` is a family of cuspidal functions each orthogonal to `χ.detChar` in
rank `1`, then the average of `(s.map g).prod (ofEnd u) * χ⁻¹ (LinearMap.det u)` over the pointwise
fixer of any hyperplane `LinearMap.ker φ` (`φ ≠ 0`) vanishes. -/
theorem expect_ofEnd_mul_inv_det_fixingSubgroup_multiset_prod_eq_zero
    {k ι V : Type*} [Field k] [Fintype k] [DecidableEq k]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    {φ : Module.Dual k V} (hφ : φ ≠ 0)
    [Fintype (fixingSubgroup (Module.End k V)ˣ (LinearMap.ker φ : Set V))]
    (χ : MulChar k ℂ) {s : Multiset ι} {g : ι → HallAlgebra k}
    (hcusp : ∀ i ∈ s, (g i).IsCuspidal) (horth : ∀ i ∈ s, rankInner 1 χ.detChar (g i) = 0) :
    𝔼 u : fixingSubgroup (Module.End k V)ˣ (LinearMap.ker φ : Set V),
        (s.map g).prod (ofEnd (u.val : Module.End k V)) *
          χ⁻¹ (LinearMap.det (u.val : Module.End k V)) = 0 := by
  rw [expect_ofEnd_mul_inv_det_fixingSubgroup hφ χ (s.map g).prod,
    mulAdjoint_one_multiset_prod_eq_zero χ.detChar fun i hi ↦ ?_, zero_apply]
  rw [mulAdjoint_of_isCuspidal (hcusp i hi) one_ne_zero χ.detChar, horth i hi, zero_smul]

end TauCeti.HallAlgebra
