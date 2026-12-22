/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Unitization
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.Quasicentral
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Limit
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commutator
import TauCeti.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.Lift

/-!
# Completely positive liftings from approximate liftings

Let `q : B → C` be a `⋆`-homomorphism of (possibly nonunital) C⋆-algebras, for instance the quotient
map by a closed ideal. This file shows that a map `φ : A → C` out of a separable C⋆-algebra has a
completely positive contractive lifting `ψ : A → B` as soon as it has approximate ones on finite
sets. This is the limit step in the Choi–Effros lifting theorem.

The main tool is a perturbation lemma. Suppose that `q ∘ ψ` and `q ∘ φ` are close on a finite set.
Choose `e` far along a quasicentral approximate unit of `ker q` and put `v = √(1 - e)` and `w = √e`
in the unitization of `B`. Then `ψ' a = v ψ(a) v + w φ(a) w` is a completely positive contraction,
since `v² + w² = 1`, and `q ∘ ψ' = q ∘ ψ`, since `q` sends `v` to `1` and `w` to `0`. As `v` and `w`
asymptotically commute with every element of `B`, `ψ'` is close to `φ` on the finite set.

Given approximate liftings, the perturbation lemma allows them to be chosen successively close to
each other on an increasing sequence of finite sets with dense union, so that they converge.

## Main statements

* `CompletelyPositiveMap.exists_map_eq_norm_sub_lt`: the perturbation lemma.
* `CompletelyPositiveMap.exists_lift_of_forall_finset`: liftings from approximate liftings on
  finite sets, for separable `A`.

## References

* B. Blackadar, *Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras*,
  Encyclopaedia of Mathematical Sciences 122, Springer (2006), IV.3.2.13.
-/

public section

open Filter Topology
open scoped CStarAlgebra ComplexOrder

namespace CompletelyPositiveMap

open TauCeti

variable {A B C F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [NonUnitalCStarAlgebra C]
  [FunLike F B C] [NonUnitalAlgHomClass F ℂ B C] [StarHomClass F B C]

section Sqrt

variable {I : TwoSidedIdeal B} {l : Filter B}

private theorem eventually_inr_nonneg_and_le_one (hl : I.IsQuasicentralApproximateUnit l) :
    ∀ᶠ e : B in l, 0 ≤ (e : B⁺¹) ∧ 0 ≤ 1 - (e : B⁺¹) := by
  filter_upwards [hl.eventually_nonneg, hl.eventually_norm] with e he0 he1
  have h0 : 0 ≤ (e : B⁺¹) := Unitization.inr_nonneg_iff ℂ |>.mpr he0
  exact ⟨h0, sub_nonneg.mpr <| (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).mp <| by
    rwa [Unitization.norm_inr]⟩

private theorem star_sqrt (a : B⁺¹) : star (CFC.sqrt a) = CFC.sqrt a :=
  (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq

/-- The square root of a positive contraction is a contraction. -/
private theorem norm_sqrt_le_one {a : B⁺¹} (h0 : 0 ≤ a) (h1 : a ≤ 1) : ‖CFC.sqrt a‖ ≤ 1 := by
  rw [CFC.norm_sqrt a h0]
  exact Real.sqrt_le_one.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg a h0).mpr h1)

private theorem tendsto_sqrt_inr_commutator (hl : I.IsQuasicentralApproximateUnit l) (x : B) :
    Tendsto (fun e : B => CFC.sqrt (e : B⁺¹) * (x : B⁺¹) - x * CFC.sqrt (e : B⁺¹)) l (𝓝 0) ∧
      Tendsto (fun e : B => CFC.sqrt (1 - (e : B⁺¹)) * (x : B⁺¹) - x * CFC.sqrt (1 - (e : B⁺¹)))
        l (𝓝 0) := by
  have h := eventually_inr_nonneg_and_le_one hl
  have hc : Tendsto (fun e : B => (e : B⁺¹) * (x : B⁺¹) - x * (e : B⁺¹)) l (𝓝 0) := by
    simpa [Function.comp_def, Unitization.inr_sub] using
      ((Unitization.continuous_inr (𝕜 := ℂ) (A := B)).tendsto 0).comp (hl.tendsto_commutator x)
  refine ⟨tendsto_sqrt_commutator (M := 1) (h.mono fun _ h => h.1) (h.mono fun e h => ?_) hc,
    tendsto_sqrt_commutator (M := 1) (h.mono fun _ h => h.2) (h.mono fun e h => ?_) ?_⟩
  · exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ h.1).mpr (sub_nonneg.mp h.2)
  · exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ h.2).mpr (sub_le_self _ h.1)
  · refine (by simpa using hc.neg : Tendsto _ l (𝓝 (0 : B⁺¹))).congr fun e => ?_
    noncomm_ring

/-- A `⋆`-homomorphism sends the square root of a positive element to the function `√` of its
image. -/
private theorem map_sqrt_starMap (q : F) {a : B⁺¹} (ha : 0 ≤ a) :
    Unitization.starMap (NonUnitalStarAlgHom.ofClass q : B →⋆ₙₐ[ℂ] C) (CFC.sqrt a) =
      cfc Real.sqrt
        (Unitization.starMap (NonUnitalStarAlgHom.ofClass q : B →⋆ₙₐ[ℂ] C) a) := by
  set Q := Unitization.starMap (NonUnitalStarAlgHom.ofClass q : B →⋆ₙₐ[ℂ] C)
  rw [CFC.sqrt_eq_real_sqrt a ha, cfcₙ_eq_cfc]
  exact StarAlgHomClass.map_cfc Q _ _ (by fun_prop) (map_continuous Q) ha.isSelfAdjoint
    (ha.isSelfAdjoint.map Q)

/-- If `q e = 0`, then `q` extended to the unitizations maps `√e` to `0`. -/
private theorem map_sqrt_of_map_eq_zero (q : F) {e : B} (he : q e = 0) (h0 : 0 ≤ (e : B⁺¹)) :
    Unitization.starMap (NonUnitalStarAlgHom.ofClass q : B →⋆ₙₐ[ℂ] C) (CFC.sqrt (e : B⁺¹)) = 0 := by
  simp [map_sqrt_starMap q h0, he]

/-- If `q e = 0`, then `q` extended to the unitizations maps `√(1 - e)` to `1`. -/
private theorem map_sqrt_one_sub_of_map_eq_zero (q : F) {e : B} (he : q e = 0)
    (h1 : 0 ≤ 1 - (e : B⁺¹)) :
    Unitization.starMap (NonUnitalStarAlgHom.ofClass q : B →⋆ₙₐ[ℂ] C)
      (CFC.sqrt (1 - (e : B⁺¹))) = 1 := by
  simp [map_sqrt_starMap q h1, he]

end Sqrt

omit [PartialOrder B] [StarOrderedRing B] in
private theorem map_conjStar_add_conjStar (q : F) {v w : B⁺¹}
    (hv : Unitization.starMap (NonUnitalStarAlgHom.ofClass q : B →⋆ₙₐ[ℂ] C) v = 1)
    (hw : Unitization.starMap (NonUnitalStarAlgHom.ofClass q : B →⋆ₙₐ[ℂ] C) w = 0) (x y : B) :
    q (v.conjStar x + w.conjStar y) = q x := by
  set Q := Unitization.starMap (NonUnitalStarAlgHom.ofClass q : B →⋆ₙₐ[ℂ] C) with hQ
  apply Unitization.inr_injective (R := ℂ)
  have : Q ((v.conjStar x + w.conjStar y : B) : B⁺¹) = Q (x : B⁺¹) := by
    rw [Unitization.inr_add, map_add, Unitization.inr_conjStar, Unitization.inr_conjStar]
    simp only [map_mul, map_star, hv, hw]
    simp
  simpa only [hQ, Unitization.starMap_inr, NonUnitalStarAlgHom.coe_ofClass] using this

omit [PartialOrder B] [StarOrderedRing B] in
/-- If `v` and `w` are asymptotically central with `v² = 1 - e` and `w² = e`, and `e j → j`, then
`v j v + (v y v + w y w - y)` tends to `0`. -/
private theorem tendsto_conj_sub {l : Filter B} {v w : B → B⁺¹} (hv : ∀ᶠ e in l, ‖v e‖ ≤ 1)
    (hw : ∀ᶠ e in l, ‖w e‖ ≤ 1) (hvv : ∀ᶠ e in l, v e * v e = 1 - (e : B⁺¹))
    (hww : ∀ᶠ e in l, w e * w e = (e : B⁺¹))
    (hvc : ∀ x : B, Tendsto (fun e => v e * (x : B⁺¹) - x * v e) l (𝓝 0))
    (hwc : ∀ x : B, Tendsto (fun e => w e * (x : B⁺¹) - x * w e) l (𝓝 0))
    {j : B} (hj : Tendsto (· * j) l (𝓝 j)) (y : B) :
    Tendsto (fun e => v e * (j : B⁺¹) * v e + (v e * (y : B⁺¹) * v e + w e * y * w e - y)) l
      (𝓝 0) := by
  have hbv : IsBoundedUnder (· ≤ ·) l (norm ∘ v) := isBoundedUnder_of_eventually_le hv
  have hbw : IsBoundedUnder (· ≤ ·) l (norm ∘ w) := isBoundedUnder_of_eventually_le hw
  have h1 := isBoundedUnder_le_mul_tendsto_zero hbv (hvc j)
  have h2 := isBoundedUnder_le_mul_tendsto_zero hbv (hvc y)
  have h3 := isBoundedUnder_le_mul_tendsto_zero hbw (hwc y)
  have h4 : Tendsto (fun e : B => (j : B⁺¹) - (e : B⁺¹) * j) l (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := (j : B⁺¹))).sub
        (((Unitization.continuous_inr (𝕜 := ℂ) (A := B)).tendsto j).comp hj)
  refine (by simpa using ((h4.sub h1).sub h2).sub h3 : Tendsto _ l (𝓝 (0 : B⁺¹))).congr' ?_
  filter_upwards [hvv, hww] with e h5 h6
  have e1 : (j : B⁺¹) - e * j = v e * v e * j := by rw [h5]; noncomm_ring
  have e2 : (y : B⁺¹) = v e * v e * y + w e * w e * y := by rw [h5, h6]; noncomm_ring
  have e3 : v e * (j : B⁺¹) * v e + (v e * (y : B⁺¹) * v e + w e * y * w e - y) =
      v e * (j : B⁺¹) * v e + (v e * (y : B⁺¹) * v e + w e * y * w e -
        (v e * v e * y + w e * w e * y)) := by
    rw [← e2]
  rw [e1, e3]
  noncomm_ring

/-- If `q x` and `q y` differ by less than `ε`, then `v x v + w y w` is within `ε` of `y`, for
`v = √(1 - e)` and `w = √e` and `e` far along a quasicentral approximate unit of the kernel. -/
private theorem eventually_norm_conjStar_add_sub_lt (q : F) {l : Filter B}
    (hl : (TwoSidedIdeal.ker q).IsQuasicentralApproximateUnit l) {x y : B} {ε : ℝ}
    (h : ‖q x - q y‖ < ε) :
    ∀ᶠ e : B in l, ‖(CFC.sqrt (1 - (e : B⁺¹))).conjStar x +
      (CFC.sqrt (e : B⁺¹)).conjStar y - y‖ < ε := by
  have h01 := eventually_inr_nonneg_and_le_one hl
  -- split `x - y = c + j` with `‖c‖ < ε` and `j` in the kernel
  obtain ⟨c, hc, hcn⟩ := NonUnitalStarAlgHom.exists_apply_eq_norm_eq q (b := q (x - y)) ⟨_, rfl⟩
  have hj : x - y - c ∈ TwoSidedIdeal.ker q :=
    (TwoSidedIdeal.mem_ker q).mpr (by rw [map_sub, hc, sub_self])
  obtain ⟨j, hjdef⟩ : ∃ j, j = x - y - c := ⟨_, rfl⟩
  have hx : x = c + j + y := by rw [hjdef]; abel
  have hcε : ‖c‖ < ε := by rwa [hcn, map_sub]
  have hv1 : ∀ᶠ e : B in l, ‖CFC.sqrt (1 - (e : B⁺¹))‖ ≤ 1 :=
    h01.mono fun e h => norm_sqrt_le_one h.2 (sub_le_self _ h.1)
  have hlim := tendsto_conj_sub hv1 (h01.mono fun e h => norm_sqrt_le_one h.1 (sub_nonneg.mp h.2))
    (h01.mono fun e h => CFC.sqrt_mul_sqrt_self _ h.2)
    (h01.mono fun e h => CFC.sqrt_mul_sqrt_self _ h.1)
    (fun x => (tendsto_sqrt_inr_commutator hl x).2) (fun x => (tendsto_sqrt_inr_commutator hl x).1)
    (hl.tendsto_mul_right (hjdef ▸ hj)) y
  filter_upwards [hv1, Metric.tendsto_nhds.mp hlim (ε - ‖c‖) (sub_pos.mpr hcε)] with e hv hr
  rw [dist_zero_right] at hr
  set v := CFC.sqrt (1 - (e : B⁺¹))
  set w := CFC.sqrt (e : B⁺¹)
  have hcv : ‖v * (c : B⁺¹) * v‖ ≤ ‖c‖ := by
    calc _ ≤ ‖v‖ * ‖(c : B⁺¹)‖ * ‖v‖ := norm_mul₃_le
      _ ≤ 1 * ‖(c : B⁺¹)‖ * 1 := by gcongr
      _ = ‖c‖ := by rw [one_mul, mul_one, Unitization.norm_inr]
  have key : ((v.conjStar x + w.conjStar y - y : B) : B⁺¹) =
      v * (c : B⁺¹) * v + (v * (j : B⁺¹) * v + (v * (y : B⁺¹) * v + w * y * w - y)) := by
    simp only [Unitization.inr_sub, Unitization.inr_add, Unitization.inr_conjStar,
      star_sqrt (1 - (e : B⁺¹)), star_sqrt (e : B⁺¹), v, w]
    rw [hx, Unitization.inr_add, Unitization.inr_add]
    noncomm_ring
  rw [← Unitization.norm_inr (𝕜 := ℂ), key]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Perturbation of completely positive liftings.** Let `q : B → C` be a `⋆`-homomorphism and let
`ψ, φ : A → B` be completely positive contractions with `‖q (ψ a) - q (φ a)‖ < ε` for `a` in a
finite set. Then `ψ` can be replaced by a completely positive contraction with the same composite
with `q` which is within `ε` of `φ` on that finite set. -/
theorem exists_map_eq_norm_sub_lt (q : F) {ψ φ : A →CP B} (hψ : ∀ a, ‖ψ a‖ ≤ ‖a‖)
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) {s : Finset A} {ε : ℝ} (h : ∀ a ∈ s, ‖q (ψ a) - q (φ a)‖ < ε) :
    ∃ ψ' : A →CP B, (∀ a, ‖ψ' a‖ ≤ ‖a‖) ∧ (∀ a, q (ψ' a) = q (ψ a)) ∧
      ∀ a ∈ s, ‖ψ' a - φ a‖ < ε := by
  have hl := (TwoSidedIdeal.ker q).isQuasicentralApproximateUnit_quasicentralApproximateUnit
  have := hl.neBot
  obtain ⟨e, h01, heI, he⟩ := ((eventually_inr_nonneg_and_le_one hl).and (hl.eventually_mem.and
    ((Filter.eventually_all_finset s).mpr fun a ha =>
      eventually_norm_conjStar_add_sub_lt q hl (h a ha)))).exists
  have he0 : q e = 0 := (TwoSidedIdeal.mem_ker q).mp heI
  refine ⟨(unitizationConjStar (CFC.sqrt (1 - (e : B⁺¹)))).comp ψ +
    (unitizationConjStar (CFC.sqrt (e : B⁺¹))).comp φ,
    norm_unitizationConjStar_comp_add_apply_le ?_ hψ hφ, fun a => ?_, fun a ha => by
      simpa using he a ha⟩
  · rw [star_sqrt, star_sqrt, CFC.sqrt_mul_sqrt_self _ h01.1, CFC.sqrt_mul_sqrt_self _ h01.2,
      sub_add_cancel]
  · simp only [add_apply, comp_apply, unitizationConjStar_apply]
    exact map_conjStar_add_conjStar q (map_sqrt_one_sub_of_map_eq_zero q he0 h01.2)
      (map_sqrt_of_map_eq_zero q he0 h01.1) (ψ a) (φ a)

/-- One step of the recursion: an approximate lifting on `t ⊇ s` can be chosen close on `s` to a
given approximate lifting on `s`. -/
private theorem exists_approx_lift_succ {φ : A → C} {q : F} {s t : Finset A} (hst : s ⊆ t)
    {δ ε : ℝ} (hδε : δ ≤ ε)
    (h : ∃ ψ : A →CP B, (∀ a, ‖ψ a‖ ≤ ‖a‖) ∧ ∀ a ∈ t, ‖q (ψ a) - φ a‖ < δ)
    {ψ : A →CP B} (hψ : ∀ a, ‖ψ a‖ ≤ ‖a‖) (hs : ∀ a ∈ s, ‖q (ψ a) - φ a‖ < ε) :
    ∃ ψ' : A →CP B, ((∀ a, ‖ψ' a‖ ≤ ‖a‖) ∧ ∀ a ∈ t, ‖q (ψ' a) - φ a‖ < δ) ∧
      ∀ a ∈ s, ‖ψ' a - ψ a‖ < 2 * ε := by
  obtain ⟨χ, hχ, hχt⟩ := h
  obtain ⟨ψ', h1, h2, h3⟩ := exists_map_eq_norm_sub_lt q hχ hψ (s := s) (ε := 2 * ε) fun a ha => by
    rw [← sub_sub_sub_cancel_right _ _ (φ a)]
    linarith [norm_sub_le (q (χ a) - φ a) (q (ψ a) - φ a), hχt a (hst ha), hs a ha]
  exact ⟨ψ', ⟨h1, fun a ha => by rw [h2]; exact hχt a ha⟩, h3⟩

/-- A map that is approximated on finite sets by the maps `q ∘ ψ`, for completely positive
contractions `ψ`, is `1`-Lipschitz. -/
private theorem lipschitzWith_of_forall_finset {φ : A → C} {q : F}
    (h : ∀ (s : Finset A) (ε : ℝ), 0 < ε →
      ∃ ψ : A →CP B, (∀ a, ‖ψ a‖ ≤ ‖a‖) ∧ ∀ a ∈ s, ‖q (ψ a) - φ a‖ < ε) : LipschitzWith 1 φ := by
  classical
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨χ, hχ, hχs⟩ := h {a, b} (ε / 2) (half_pos hε)
  have h1 := hχs a (by simp)
  have h2 := hχs b (by simp)
  have h3 : ‖q (χ a) - q (χ b)‖ ≤ ‖a - b‖ := by
    rw [← map_sub, ← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le q _).trans (hχ _)
  rw [← dist_eq_norm] at h1 h2 h3
  rw [dist_eq_norm a b, NNReal.coe_one, one_mul]
  linarith [dist_triangle4 (φ a) (q (χ a)) (q (χ b)) (φ b), dist_comm (φ a) (q (χ a))]

/-- **Liftings from approximate liftings.** Let `A` be separable, `q : B → C` a `⋆`-homomorphism and
`φ : A → C` a map. If for every finite subset of `A` and every `ε > 0` there is a completely
positive contraction `ψ : A → B` with `‖q (ψ a) - φ a‖ < ε` on that subset, then there is a
completely positive contraction `ψ` with `q ∘ ψ = φ`. -/
theorem exists_lift_of_forall_finset [TopologicalSpace.SeparableSpace A] {φ : A → C} {q : F}
    (h : ∀ (s : Finset A) (ε : ℝ), 0 < ε →
      ∃ ψ : A →CP B, (∀ a, ‖ψ a‖ ≤ ‖a‖) ∧ ∀ a ∈ s, ‖q (ψ a) - φ a‖ < ε) :
    ∃ ψ : A →CP B, (∀ a, ‖ψ a‖ ≤ ‖a‖) ∧ ∀ a, q (ψ a) = φ a := by
  classical
  let d := TopologicalSpace.denseSeq A
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq A
  let s (n : ℕ) : Finset A := (Finset.range (n + 1)).image d
  have hmem {k n : ℕ} (hkn : k ≤ n) : d k ∈ s n :=
    Finset.mem_image_of_mem d (Finset.mem_range.mpr (by lia))
  let P (n : ℕ) (ψ : A →CP B) : Prop :=
    (∀ a, ‖ψ a‖ ≤ ‖a‖) ∧ ∀ a ∈ s n, ‖q (ψ a) - φ a‖ < (1 / 2) ^ n
  have step (n : ℕ) (ψ : {ψ // P n ψ}) :
      ∃ ψ' : {ψ // P (n + 1) ψ}, ∀ a ∈ s n, ‖ψ'.val a - ψ.val a‖ < 2 * (1 / 2) ^ n := by
    obtain ⟨ψ', h1, h2⟩ := exists_approx_lift_succ (δ := (1 / 2) ^ (n + 1))
      (Finset.image_subset_image (f := d) (Finset.range_subset_range.mpr (n + 1).le_succ))
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ)
      (h (s (n + 1)) _ (by positivity)) ψ.property.1 ψ.property.2
    exact ⟨⟨ψ', h1⟩, h2⟩
  let Ψ (n : ℕ) : {ψ // P n ψ} :=
    Nat.rec ⟨_, (h (s 0) ((1 / 2) ^ 0) (by simp)).choose_spec⟩ (fun n ψ => (step n ψ).choose) n
  have hΨ (n : ℕ) : ∀ a ∈ s n, ‖(Ψ (n + 1)).val a - (Ψ n).val a‖ < 2 * (1 / 2) ^ n :=
    (step n (Ψ n)).choose_spec
  obtain ⟨ψ, hψ, hlim⟩ := exists_tendsto_of_cauchySeq_denseRange hd
    (ψ := fun n => (Ψ n).val) (fun n => (Ψ n).property.1) fun k => by
      rw [← cauchySeq_shift k]
      refine cauchySeq_of_le_geometric (1 / 2) (2 * (1 / 2) ^ k) (by norm_num) fun n => ?_
      rw [dist_comm, dist_eq_norm, Nat.add_right_comm]
      exact (hΨ (n + k) (d k) (hmem (by lia))).le.trans_eq (by ring)
  refine ⟨ψ, hψ, congrFun <| hd.equalizer ((map_continuous q).comp (map_continuous ψ))
    (lipschitzWith_of_forall_finset h).continuous <| funext fun k => ?_⟩
  refine tendsto_nhds_unique (((map_continuous q).tendsto _).comp (hlim (d k))) ?_
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  filter_upwards [eventually_ge_atTop k] with n hn
  exact ((Ψ n).property.2 _ (hmem hn)).le

end CompletelyPositiveMap
