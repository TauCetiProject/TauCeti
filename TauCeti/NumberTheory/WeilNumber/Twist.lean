/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.Mixed

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.LinearAlgebra.Charpoly.Inverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul

/-!
# Weights of twists and Tate twists

Let `V` be a finite-dimensional vector space over a field `K` of characteristic zero, with an
endomorphism `F` (a geometric Frobenius). For a nonzero scalar `b : K`, Deligne's *twist*
`V^{(b)}` is `V` with `F` replaced by `b • F`; it is the tensor product of `V` with the line
`K^{(b)}` on which Frobenius acts by `b`. With the geometric Frobenius convention the Tate line
`ℚ_ℓ(1)` is `K^{(q⁻¹)}`, so for `r : ℤ` the Tate twist `V(r)` is the twist by `q ^ (-r)`.

The characteristic roots of `b • F` are the products `b * α` with the characteristic roots `α` of
`F` (`LinearMap.aroots_charpoly_smul`), so twisting by `b` translates all weights by the weight
of `b`:

* if `b` is a Weil `q`-number of weight `m`, then `b • F` is pure of weight `m + n` exactly when
  `F` is pure of weight `n`; in particular, for rational `q > 1`, the Tate twist by `q ^ (-r)`
  turns weight `n` into weight `n - 2 * r`;
* the line `K^{(b)}`, that is `b • 1` on a nonzero space, is pure of weight `m` exactly when `b`
  is a Weil `q`-number of weight `m`;
* if `b` is a Weil `q`-number of weight `m`, the weight decomposition is translated: the
  weight-`(m + n)` part of `b • F` is the weight-`n` part of `F`, `b • F` is mixed exactly when
  `F` is, and for mixed `F` the weight multiset of `b • F` is that of `F` translated by `m`;
* for a field embedding `ι` into `ℂ`, the `ι`-weights of the characteristic roots of an
  invertible `F` are translated by the `ι`-weight of `b`, with multiplicity, and likewise for
  `ι`-purity; the line `K^{(b)}` is `ι`-pure of weight `β` exactly when `b` is.

Invertibility is needed for the translation of the `ι`-weight multiset: for the zero endomorphism
of a line the multiset of `ι`-weights is `{0}`, and so is that of `2 • 0 = 0`, although the
`ι`-weight of `2` relative to `2` is `2`. The `ι`-purity statement needs no invertibility, since
an element `ι`-pure of some weight is nonzero.

The algebraic compatibilities of twisting are already available: successive twists compose by
`smul_smul`, twists of tensor factors multiply by `TensorProduct.map_smul_left` and
`TensorProduct.map_smul_right`, and the twist by `b⁻¹` of an inverse `G` of `F` is inverse to
the twist of `F` by `b`, so that the contragredient of `V^{(b)}` is the twist by `b⁻¹` of the
contragredient of `V`. The examples at the end of the file record these, the Tate lines, and the
dependence of the half Tate twist on the choice of a square root of `q`, and a twist of
non-integral `ι`-weight that is not pure in the sense of Weil numbers.

## Main results

* `TauCeti.isPure_smul_iff`, `TauCeti.IsPure.smul`: twisting by a Weil number of weight `m` adds
  `m` to the weight.
* `TauCeti.IsPure.isWeilNumber_zero_div_of_smul`: if some twist of `F` is pure, then the ratio of
  two eigenvalues of `F` is a Weil number of weight `0`.
* `TauCeti.isPure_zpow_smul_iff`: the Tate twist by `q ^ (-r)` turns weight `n` into `n - 2 * r`.
* `TauCeti.isPure_smul_one_iff`: the line `K^{(b)}` is pure of weight `m` exactly when `b` is a
  Weil `q`-number of weight `m`.
* `TauCeti.isMixed_smul_one_iff`: the line `K^{(b)}` is mixed exactly when `b` is a Weil `q`-number
  of some integer weight.
* `TauCeti.IsMixed.isMixed_smul_iff_exists_isWeilNumber`: the twist by `b` of a mixed endomorphism
  of a nonzero space is mixed exactly when `b` is a Weil `q`-number of some integer weight.
* `TauCeti.weightPart_smul`: the weight decomposition of `b • F` is that of `F`, translated.
* `TauCeti.isMixed_smul_iff`, `TauCeti.weightMultiset_smul`: mixedness and the weight multiset.
* `TauCeti.map_iotaWeight_aroots_charpoly_smul`: the `ι`-weights of the characteristic roots of
  an invertible endomorphism are translated by the `ι`-weight of `b`.
* `TauCeti.forall_isIotaPure_aroots_charpoly_smul_iff`: `ι`-purity of weight `β` of `F` is
  `ι`-purity of weight `γ + β` of `b • F`, for `b` `ι`-pure of weight `γ`.
* `TauCeti.forall_isIotaPure_aroots_charpoly_smul_one_iff`: the line `K^{(b)}` is `ι`-pure of
  weight `β` exactly when `b` is.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2, (1.2.7) and
  Stabilités (1.2.5)(iv).
-/

public section

open Module Polynomial

namespace TauCeti

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {F : End K V} {b : K}

section Pure

variable [Algebra ℚ K] {q : ℝ} {n m : ℤ}

/-- **Twisting adds weights.** If `b` is a Weil `q`-number of weight `m`, then the twist `b • F`
is pure of weight `m + n` exactly when `F` is pure of weight `n`. -/
theorem isPure_smul_iff (hb : IsWeilNumber q m b) : IsPure q (m + n) (b • F) ↔ IsPure q n F := by
  have hb' := (isWeilNumber_map_iff (algebraMap K (AlgebraicClosure K))).2 hb
  simp only [isPure_iff_forall_mem_aroots (AlgebraicClosure K),
    LinearMap.aroots_charpoly_smul F hb'.ne_zero.isUnit, Multiset.forall_mem_map_iff,
    hb'.mul_left_iff]

/-- If `F` is pure of weight `n` and `b` is a Weil `q`-number of weight `m`, then the twist
`b • F` is pure of weight `m + n`. -/
theorem IsPure.smul (hF : IsPure q n F) (hb : IsWeilNumber q m b) : IsPure q (m + n) (b • F) :=
  (isPure_smul_iff hb).2 hF

/-- If some twist `b • F` is pure, then the ratio of any two eigenvalues of `F` is a Weil `q`-number
of weight `0`. The scalar `b` need not be a Weil number. -/
theorem IsPure.isWeilNumber_zero_div_of_smul (h : IsPure q n (b • F)) {α β : K}
    (hα : F.HasEigenvalue α) (hβ : F.HasEigenvalue β) : IsWeilNumber q 0 (α / β) := by
  have hb {γ : K} (hγ : F.HasEigenvalue γ) : IsWeilNumber q n (b * γ) :=
    h.isWeilNumber_of_hasEigenvalue
      (ne_bot_of_le_ne_bot hγ (End.genEigenspace_le_smul F γ b 1))
  have h' := (hb hα).mul (hb hβ).inv
  rwa [add_neg_cancel, ← div_eq_mul_inv, mul_div_mul_left _ _ (left_ne_zero_of_mul (hb hα).ne_zero)]
    at h'

/-- **Tate twists.** For rational `q` and `r : ℤ`, the Tate twist `(q : K) ^ (-r) • F` of `F` is
pure of weight `n - 2 * r` exactly when `F` is pure of weight `n`. For `q ≤ 1` both sides hold
only on the zero space, since there are no Weil `q`-numbers. -/
theorem isPure_zpow_smul_iff {q : ℚ} (r : ℤ) :
    IsPure (q : ℝ) (n - 2 * r) ((q : K) ^ (-r) • F) ↔ IsPure (q : ℝ) n F := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · simp
  by_cases hq : 1 < q
  · have h := isPure_smul_iff (F := F) (n := n) (isWeilNumber_ratCast_zpow (K := K) hq (-r))
    rwa [mul_neg, neg_add_eq_sub] at h
  · exact iff_of_false (fun h ↦ hq (mod_cast h.isMixed.one_lt))
      (fun h ↦ hq (mod_cast h.isMixed.one_lt))

/-- **Weil lines.** On a nonzero space, multiplication by `b` is pure of weight `m` exactly when
`b` is a Weil `q`-number of weight `m`. -/
@[simp]
theorem isPure_smul_one_iff [Nontrivial V] :
    IsPure q m (b • (1 : End K V)) ↔ IsWeilNumber q m b := by
  rw [isPure_iff_forall_mem_aroots (AlgebraicClosure K), LinearMap.aroots_charpoly_smul_one]
  simp [Multiset.mem_nsmul_of_ne_zero finrank_pos.ne', isWeilNumber_map_iff]

/-- **Mixed lines.** On a nonzero space, multiplication by `b` is mixed exactly when `b` is a Weil
`q`-number of some integer weight. -/
@[simp]
theorem isMixed_smul_one_iff [Nontrivial V] :
    IsMixed q (b • (1 : End K V)) ↔ ∃ m : ℤ, IsWeilNumber q m b := by
  rw [isMixed_iff_forall_mem_aroots (AlgebraicClosure K), LinearMap.aroots_charpoly_smul_one]
  simp [Multiset.mem_nsmul_of_ne_zero finrank_pos.ne', isWeilNumber_map_iff]

/-- Twisting by a Weil number `b` of weight `m` carries the weight-`n` part of `F` into the
weight-`(m + n)` part of `b • F`. -/
private theorem weightPart_le_weightPart_smul (hb : IsWeilNumber q m b) :
    weightPart q n F ≤ weightPart q (m + n) (b • F) := by
  have hU : weightPart q n F ≤ (weightPart q n F).comap (b • F) := fun x hx ↦
    (weightPart q n F).smul_mem b (weightPart_le_comap hx)
  refine le_weightPart_of_isPure hU ?_
  have hres : (b • F).restrict hU = b • F.restrict weightPart_le_comap := by
    ext
    simp
  rw [hres]
  exact isPure_restrict_weightPart.smul hb

/-- **The weight decomposition of a twist.** If `b` is a Weil `q`-number of weight `m`, then the
weight-`(m + n)` part of `b • F` is the weight-`n` part of `F`. -/
theorem weightPart_smul (hb : IsWeilNumber q m b) :
    weightPart q (m + n) (b • F) = weightPart q n F := by
  refine le_antisymm ?_ (weightPart_le_weightPart_smul hb)
  simpa [smul_smul, hb.ne_zero] using
    weightPart_le_weightPart_smul (n := m + n) (F := b • F) hb.inv

/-- If `b` is a Weil `q`-number, then the twist `b • F` is mixed exactly when `F` is. -/
theorem isMixed_smul_iff (hb : IsWeilNumber q m b) : IsMixed q (b • F) ↔ IsMixed q F := by
  have hb' := (isWeilNumber_map_iff (algebraMap K (AlgebraicClosure K))).2 hb
  rw [isMixed_iff_forall_mem_aroots (AlgebraicClosure K),
    isMixed_iff_forall_mem_aroots (AlgebraicClosure K),
    LinearMap.aroots_charpoly_smul F hb'.ne_zero.isUnit, Multiset.forall_mem_map_iff]
  refine forall₂_congr fun α _ ↦ ⟨fun ⟨k, hk⟩ ↦ ⟨k - m, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨m + k, hb'.mul hk⟩⟩
  rwa [← hb'.mul_left_iff, add_sub_cancel]

/-- On a nonzero space, the twist `b • F` of a mixed endomorphism `F` is mixed exactly when `b` is a
Weil `q`-number of some integer weight. -/
theorem IsMixed.isMixed_smul_iff_exists_isWeilNumber [Nontrivial V] (hF : IsMixed q F) :
    IsMixed q (b • F) ↔ ∃ m : ℤ, IsWeilNumber q m b := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ (isMixed_smul_iff hm).2 hF⟩
  rcases eq_or_ne b 0 with rfl | hb
  · rwa [zero_smul, ← zero_smul K (1 : End K V), isMixed_smul_one_iff] at h
  -- For a characteristic root `α` of `F`, both `α` and `b * α` are Weil numbers.
  obtain ⟨α, hα⟩ := Multiset.card_pos_iff_exists_mem.1
    ((F.card_aroots_charpoly (AlgebraicClosure K)).symm ▸ finrank_pos)
  have hb' : IsUnit (algebraMap K (AlgebraicClosure K) b) := by simpa using hb
  obtain ⟨m, hm⟩ := h.exists_isWeilNumber_of_mem_aroots (α := algebraMap K _ b * α) <| by
    rw [LinearMap.aroots_charpoly_smul F hb']
    exact Multiset.mem_map_of_mem _ hα
  obtain ⟨n, hn⟩ := hF.exists_isWeilNumber_of_mem_aroots hα
  refine ⟨m + -n, (isWeilNumber_map_iff (algebraMap K (AlgebraicClosure K))).1 ?_⟩
  simpa only [mul_inv_cancel_right₀ hn.ne_zero] using hm.mul hn.inv

/-- If `F` is mixed and `b` is a Weil `q`-number of weight `m`, then the weight multiset of the
twist `b • F` is that of `F` translated by `m`. Mixedness is needed: a characteristic root that is
not a Weil number contributes `0` to both weight multisets. -/
theorem weightMultiset_smul (hF : IsMixed q F) (hb : IsWeilNumber q m b) :
    weightMultiset q (b • F) = (weightMultiset q F).map (m + ·) := by
  have hb' := (isWeilNumber_map_iff (algebraMap K (AlgebraicClosure K))).2 hb
  rw [weightMultiset_def, LinearMap.aroots_charpoly_smul F hb'.ne_zero.isUnit,
    weightMultiset_def, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun α hα ↦ ?_
  obtain ⟨k, hk⟩ := hF.exists_isWeilNumber_of_mem_aroots hα
  simp [(hb'.mul hk).weilWeight_eq, hk.weilWeight_eq]

end Pure

section IotaWeight

variable {Ω : Type*} [Field Ω] [Algebra K Ω] (ι : Ω →+* ℂ)

/-- **Twisting translates `ι`-weights.** If `F` is invertible and `b ≠ 0`, then for every field
embedding `ι : Ω → ℂ` the `ι`-weights of the characteristic roots of `b • F` in `Ω` are those of
`F` translated by the `ι`-weight of `b`, with multiplicity. Invertibility cannot be dropped: see
the module docstring. -/
theorem map_iotaWeight_aroots_charpoly_smul (hF : IsUnit F) (hb : b ≠ 0) (q : ℝ) :
    ((b • F).charpoly.aroots Ω).map (iotaWeight ι q) =
      (F.charpoly.aroots Ω).map (iotaWeight ι q (algebraMap K Ω b) + iotaWeight ι q ·) := by
  have hb' : algebraMap K Ω b ≠ 0 := (_root_.map_ne_zero _).2 hb
  rw [LinearMap.aroots_charpoly_smul F hb'.isUnit, Multiset.map_map]
  exact Multiset.map_congr rfl fun α hα ↦ iotaWeight_mul hb'
    fun h ↦ LinearMap.zero_notMem_aroots_charpoly hF Ω (h ▸ hα)

variable {ι}

/-- If `b` is `ι`-pure of weight `γ` relative to `q`, then the characteristic roots of `b • F` in
`Ω` are all `ι`-pure of weight `γ + β` exactly when those of `F` are all `ι`-pure of weight `β`.
No invertibility of `F` is needed. -/
theorem forall_isIotaPure_aroots_charpoly_smul_iff {q β γ : ℝ}
    (hb : IsIotaPure ι q γ (algebraMap K Ω b)) :
    (∀ μ ∈ (b • F).charpoly.aroots Ω, IsIotaPure ι q (γ + β) μ) ↔
      ∀ μ ∈ F.charpoly.aroots Ω, IsIotaPure ι q β μ := by
  simp only [LinearMap.aroots_charpoly_smul F hb.ne_zero.isUnit, Multiset.forall_mem_map_iff,
    hb.mul_left_iff]

/-- **`ι`-weights of lines.** On a nonzero space, the characteristic roots in `Ω` of
multiplication by `b` are all `ι`-pure of weight `β` relative to `q` exactly when `b` is. -/
theorem forall_isIotaPure_aroots_charpoly_smul_one_iff [Nontrivial V] {q β : ℝ} :
    (∀ μ ∈ (b • (1 : End K V)).charpoly.aroots Ω, IsIotaPure ι q β μ) ↔
      IsIotaPure ι q β (algebraMap K Ω b) := by
  simp [LinearMap.aroots_charpoly_smul_one, Multiset.mem_nsmul_of_ne_zero finrank_pos.ne']

end IotaWeight

/-! ### Examples -/

section Examples

/- The Tate line `ℚ(r)`, on which geometric Frobenius acts by `q ^ (-r)`, is pure of weight
`-2 * r` relative to `q`. -/
example {q : ℚ} (hq : 1 < q) (r : ℤ) : IsPure (q : ℝ) (-2 * r) (q ^ (-r) • (1 : End ℚ ℚ)) := by
  rw [isPure_smul_one_iff, neg_mul, ← mul_neg]
  exact isWeilNumber_ratCast_zpow hq (-r)

/- Twists of tensor factors multiply: `V^{(b)} ⊗ W^{(c)} = (V ⊗ W)^{(b c)}`. -/
example {W : Type*} [AddCommGroup W] [Module K W] (G : End K W) (c : K) :
    TensorProduct.map (b • F) (c • G) = (b * c) • TensorProduct.map F G := by
  rw [TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul]

/- Twisting the contragredient: if `G` is inverse to `F`, then `b⁻¹ • G` is inverse to
`b • F`. -/
example (hb : b ≠ 0) {G : End K V} (h : G * F = 1) : (b⁻¹ • G) * (b • F) = 1 := by
  rw [smul_mul_smul_comm, inv_mul_cancel₀ hb, h, one_smul]

/- The half Tate twist depends on the choice of a square root of `q`. On the line `ℝ` with
`F = 1` and `q = 2`, twisting by `(√2)⁻¹` and by `(-√2)⁻¹` gives two Frobenius modules pure of
weight `-1`, between which every equivariant map is zero. -/
example :
    IsPure 2 (-1) ((√2)⁻¹ • (1 : End ℝ ℝ)) ∧ IsPure 2 (-1) ((-√2)⁻¹ • (1 : End ℝ ℝ)) ∧
      ∀ u : End ℝ ℝ, u ∘ₗ ((√2)⁻¹ • 1) = ((-√2)⁻¹ • 1) ∘ₗ u → u = 0 := by
  -- Both `√2` and `-√2` square to the Weil `4`-number `2` of weight `1`.
  have h4 : IsWeilNumber (2 ^ 2) 1 (2 : ℝ) := by
    rw [← Rat.cast_ofNat, isWeilNumber_ratCast_iff, Int.cast_one, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hs {s : ℝ} (hs : s ^ 2 = 2) : IsPure 2 (-1) (s⁻¹ • (1 : End ℝ ℝ)) := by
    rw [isPure_smul_one_iff, isWeilNumber_inv_iff, neg_neg,
      ← isWeilNumber_pow_iff two_ne_zero zero_le_two, hs]
    exact h4
  refine ⟨hs (Real.sq_sqrt zero_le_two), hs (by rw [neg_sq, Real.sq_sqrt zero_le_two]),
    fun u hu ↦ ?_⟩
  -- Evaluating at `1`, `u` intertwines multiplication by `(√2)⁻¹` and by `-(√2)⁻¹`.
  have hu1 (x : ℝ) : u x = x * u 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h1 := LinearMap.congr_fun hu 1
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, one_apply_eq_self, smul_eq_mul, inv_neg,
    neg_mul, mul_one] at h1
  rw [hu1 (√2)⁻¹] at h1
  have h0 : (√2)⁻¹ * u 1 = 0 := by linarith
  exact LinearMap.ext_ring (by simpa using h0)

/- A twist of non-integral `ι`-weight. On the line `ℚ(t)`, let `ι` send `t` to a transcendental
complex number of absolute value `2 ^ (1 / 4)`. Multiplication by `t` is `ι`-pure of weight `1 / 2`
relative to `2`, and it is pure of no integer weight, since `t` is not algebraic. -/
example (z : ℂ) (hz : Transcendental ℚ z) (hz2 : ‖z‖ = 2 ^ (1 / 4 : ℝ)) :
    ∃ ι : RatFunc ℚ →+* ℂ,
      (∀ μ ∈ ((RatFunc.X : RatFunc ℚ) • (1 : End (RatFunc ℚ) (RatFunc ℚ))).charpoly.aroots
        (RatFunc ℚ), IsIotaPure ι 2 (1 / 2) μ) ∧
      ∀ n : ℤ, ¬IsPure 2 n ((RatFunc.X : RatFunc ℚ) • (1 : End (RatFunc ℚ) (RatFunc ℚ))) := by
  have hinj : Function.Injective (aeval z : ℚ[X] →ₐ[ℚ] ℂ) := transcendental_iff_injective.mp hz
  let ι : RatFunc ℚ →+* ℂ := RatFunc.liftRingHom (aeval z).toRingHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj)
  have hb : IsIotaPure ι 2 (1 / 2) (algebraMap (RatFunc ℚ) (RatFunc ℚ) RatFunc.X) := by
    rw [isIotaPure_iff_norm_apply_eq two_pos (by norm_num), Algebra.algebraMap_self,
      RingHom.id_apply, RatFunc.liftRingHom_X]
    simpa [ι] using hz2.trans (by norm_num)
  refine ⟨ι, forall_isIotaPure_aroots_charpoly_smul_one_iff.2 hb, fun n h ↦ ?_⟩
  -- If `t` were algebraic over `ℚ`, so would be its image `z`.
  have hint := (isPure_smul_one_iff.1 h).isIntegral.map ι.toRatAlgHom
  rw [RingHom.toRatAlgHom_apply, RatFunc.liftRingHom_X] at hint
  exact hz (by simpa using hint.isAlgebraic)

end Examples

end TauCeti
