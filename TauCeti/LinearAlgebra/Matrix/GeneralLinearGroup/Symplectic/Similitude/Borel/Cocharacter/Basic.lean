/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Borel.KlingenLevel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Cocharacter
-- Non-public, used only in the proofs: membership in a conjugate subgroup, and products of
-- similitudes acting on vectors.
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulVec

/-!
# The Klingen cocharacters, the Borel subgroup and the Klingen level

Let `R` be a commutative ring that embeds into a field `K`, let `ϖ : R` have nonzero image `π` in
`K`, and let `f` be a local homomorphism from `R` to a field, for instance the reduction
`ℤ_p → 𝔽_p` with `ϖ = p` and `K = ℚ_p`. Let `B` be the Borel subgroup of `GSp(l ⊕ l, K)`, let `Π`
be the image in `GSp(l ⊕ l, K)` of the Klingen level at `i : l`, the similitudes over `R` whose
reduction along `f` stabilises the line of `e_i`, and let `t = μ_{inl i}(π)` for the Klingen
cocharacter `μ_{inl i}`. For `GSp₄(ℚ_p)` this is `t = diag(p², p, p, 1)`.

Every element of `Π` is a product `n · t g t⁻¹` with `n, g ∈ Π`, where `n` lies in the Klingen
parabolic subgroup of `GSp(l ⊕ l, K)`
(`TauCeti.GSp.exists_mem_klingenLevel_map_mul_klingenCocharacter_eq`). If `i` is the least index,
then `n` can be taken in `B`, so
```
Π = (B ∩ Π) · (Π ∩ t Π t⁻¹).
```

The double cosets `B x_j Π` of similitudes `x_j` over `R` with `x_j e_i = e_j` are different for
different basis vectors `e_j`, and they cover `GSp(l ⊕ l, K)` if `R` is a valuation ring with field
of fractions `K` (`TauCeti.GSp.bijective_mk_borel_map_klingenLevel`). This file describes the ones
that meet `x_j Π t`. If `B x_m Π` does, then `e_m` does not come after `e_j` in flag order. Suppose
also that `x_j` maps the paired basis vector `f_i` to a multiple of `e_{j.swap}`. If
`x_j k t ∈ B x_j Π` for some `k ∈ Π`, then `k ∈ (Π ∩ x_j⁻¹ B x_j) · t Π t⁻¹`. These two statements
are the combinatorial input for the eigenvalues of the double coset `Π t Π` on the `Π`-invariants of
the representations induced from `B`.

## Main results

* `TauCeti.GSp.klingenCocharacter_mem_borel`: the cocharacters take values in the Borel subgroup.
* `TauCeti.GSp.coe_map_klingenLevel_subset_mul`: the factorization `Π ⊆ (B ∩ Π) · t Π t⁻¹` for the
  least index `i`.
* `TauCeti.GSp.flagRank_le_of_mk_eq_mk_mul_klingenCocharacter` and
  `TauCeti.GSp.exists_mem_map_klingenLevel_of_mk_eq_mk_mul_klingenCocharacter`: the double cosets
  `B x_m Π` that meet `x_j Π t`.

## References

* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular weights*, Duke
  Math. J. 169 (2020), no. 9, 1647–1807, §5.1.
-/

public section

open Matrix
open scoped Pointwise

namespace TauCeti

namespace GSp

/-! ### The Klingen parabolic subgroup -/

section KlingenParabolic

variable {l R K F : Type*} [Fintype l] [DecidableEq l] [CommRing R] [Field K] [Algebra R K]
  [Field F] {f : R →+* F} {ϖ : R} {π : Kˣ} {i : l}

/-- `μ_{inl i}(c)` stabilises the line of `e_i`. -/
theorem klingenCocharacter_mem_klingenParabolic (i : l) (c : Kˣ) :
    klingenCocharacter l K (Sum.inl i) c ∈ klingenParabolic l K i :=
  mem_klingenParabolic_iff.2 fun k hk ↦ by simp [hk]

/-- If a similitude `q` over `R` stabilises the line of `e_i` over `K`, then `t q t⁻¹` lies in the
Klingen level for `t = μ_{inl i}(π)`. -/
theorem exists_mem_klingenLevel_map_mul_klingenCocharacter_eq_of_mem_klingenParabolic
    (hinj : Function.Injective (algebraMap R K)) (hπ : algebraMap R K ϖ = π) {q : GSp l R}
    (hq : map l (algebraMap R K) q ∈ klingenParabolic l K i) :
    ∃ g ∈ klingenLevel l f i, map l (algebraMap R K) g * klingenCocharacter l K (Sum.inl i) π =
      klingenCocharacter l K (Sum.inl i) π * map l (algebraMap R K) q := by
  have hq₀ (d : l ⊕ l) (hd : d ≠ Sum.inl i) : (q : GL (l ⊕ l) R).val d (Sum.inl i) = 0 :=
    hinj (by simpa using mem_klingenParabolic_iff.1 hq d hd)
  obtain ⟨g, hg⟩ := (exists_map_mul_klingenCocharacter_eq_iff (a := Sum.inl i) (h := q)
    hinj hπ).2 fun d ↦ by
      by_cases hd : d = Sum.inl i
      · simp [hd, klingenWeight_def]
      · simp [hq₀ d hd]
  -- `t q t⁻¹` stabilises the line of `e_i`, because `t` and `q` do.
  have hgP : map l (algebraMap R K) g ∈ klingenParabolic l K i := by
    rw [eq_mul_inv_of_mul_eq hg]
    have ht := klingenCocharacter_mem_klingenParabolic i π
    exact mul_mem (mul_mem ht hq) (inv_mem ht)
  refine ⟨g, mem_klingenLevel_iff.2 fun d hd ↦ ?_, hg⟩
  rw [hinj (a₁ := (g : GL (l ⊕ l) R).val d (Sum.inl i)) (a₂ := 0)
    (by simpa using mem_klingenParabolic_iff.1 hgP d hd), map_zero]

end KlingenParabolic

/-! ### The Borel subgroup -/

variable {l : Type*} [Fintype l] [LinearOrder l] {R : Type*} [CommRing R]

/-- The Klingen cocharacters take values in the Borel subgroup. -/
theorem klingenCocharacter_mem_borel (a : l ⊕ l) (c : Rˣ) :
    klingenCocharacter l R a c ∈ borel l R := by
  rw [mem_borel_iff_blockTriangular, coe_klingenCocharacter]
  exact blockTriangular_diagonal _

/-- The diagonal of `μ_a(c)`, as an element of the Borel subgroup. -/
@[simp]
theorem borelDiag_klingenCocharacter (a : l ⊕ l) (c : Rˣ) :
    borelDiag l R ⟨klingenCocharacter l R a c, klingenCocharacter_mem_borel a c⟩ =
      fun b ↦ c ^ klingenWeight a b := by
  ext b
  simp

variable {K F : Type*} [Field K] [Algebra R K] [Field F] {f : R →+* F} {ϖ : R} {π : Kˣ} {i : l}

/-! ### The factorization of the Klingen level -/

/-- **A factorization of the Klingen level.** Let `t = μ_{inl i}(π)`. Every `k` in the Klingen level
is a product `n · t g t⁻¹`, where `n` and `g` lie in the Klingen level and `n` stabilises the line
of `e_i` over `K`, not only after reduction. If `i` is the least index, then `n` can be taken in the
Borel subgroup. -/
theorem exists_mem_klingenLevel_map_mul_klingenCocharacter_eq [IsLocalHom f]
    (hinj : Function.Injective (algebraMap R K)) (hπ : algebraMap R K ϖ = π)
    {k : GSp l R} (hk : k ∈ klingenLevel l f i) :
    ∃ n ∈ klingenLevel l f i, ∃ g ∈ klingenLevel l f i,
      map l (algebraMap R K) n ∈ klingenParabolic l K i ∧ (IsBot i → n ∈ borel l R) ∧
      map l (algebraMap R K) k * klingenCocharacter l K (Sum.inl i) π =
        map l (algebraMap R K) n * klingenCocharacter l K (Sum.inl i) π *
          map l (algebraMap R K) g := by
  -- `n` has the `inr i`-th column of `k`, whose entry at `inr i` is a unit.
  obtain ⟨u, hu⟩ := isUnit_apply_inr_of_mem_klingenLevel hk
  obtain ⟨n, hn, hn', hnB⟩ := exists_mulVec_single_inr_eq
    (x := (k : GL (l ⊕ l) R).val.col (Sum.inr i)) u hu.symm
  have hn₀ (d) (hd : d ≠ Sum.inl i) : (n : GL (l ⊕ l) R).val d (Sum.inl i) = 0 := by
    rw [mulVec_single_one] at hn'
    simpa [hd] using congrFun hn' d
  have hnk : n ∈ klingenLevel l f i :=
    mem_klingenLevel_iff.2 fun d hd ↦ by rw [hn₀ d hd, map_zero]
  -- So `n⁻¹ k` fixes `f_i`, and its conjugate by `t⁻¹` has entries in `R`.
  have h₁ : ((n⁻¹ * k : GSp l R) : GL (l ⊕ l) R).val *ᵥ Pi.single (Sum.inr i) 1 =
      Pi.single (Sum.inr i) 1 := by
    rw [GeneralLinearGroup.coe_subgroup_mul_mulVec, mulVec_single_one (k : GL (l ⊕ l) R).val, ← hn,
      ← GeneralLinearGroup.coe_subgroup_mul_mulVec, inv_mul_cancel]
    simp only [OneMemClass.coe_one, Units.val_one, one_mulVec]
  obtain ⟨g, hg⟩ := (exists_klingenCocharacter_mul_map_eq_iff (a := Sum.inl i) (h := n⁻¹ * k)
    hinj hπ).2 fun d ↦ by
      rw [mulVec_single_one] at h₁
      rw [Sum.swap_inl, ← col_apply (n⁻¹ * k : GSp l R).val.val, h₁]
      by_cases hd : d = Sum.inr i
      · simp [hd, klingenWeight_def]
      · simp [hd]
  refine ⟨n, hnk, g, mem_klingenLevel_iff.2 fun d hd ↦ ?_,
    mem_klingenParabolic_iff.2 fun d hd ↦ by simp [hn₀ d hd], fun hi ↦ hnB fun d hd ↦ ?_, ?_⟩
  · rw [apply_eq_mul_pow_klingenWeight hinj hπ hg, map_mul,
      mem_klingenLevel_iff.1 (mul_mem (inv_mem hnk) hk) d hd, zero_mul]
  · -- `inr i` is the last index in flag order.
    rcases d with d | d
    · exact absurd hd (not_flagRank_inr_lt_inl _ _)
    · exact absurd (flagRank_inr_lt_inr_iff.1 hd) (hi d).not_gt
  · rw [mul_assoc, hg, map_mul, map_inv, ← mul_assoc, mul_inv_cancel_left]

/-- **The factorization `Π = (B ∩ Π) · (Π ∩ t Π t⁻¹)` of the Klingen level.** Let `R` be a
commutative ring that embeds into a field `K`, let `ϖ : R` have nonzero image `π` in `K`, and let
`f` be a local homomorphism from `R` to a field. If `i` is the least index, `Π` is the image in
`GSp(l ⊕ l, K)` of the Klingen level at `i`, `B` is the Borel subgroup and `t = μ_{inl i}(π)`, then
`Π ⊆ (B ∩ Π) · t Π t⁻¹`. -/
theorem coe_map_klingenLevel_subset_mul [IsLocalHom f] (hi : IsBot i)
    (hinj : Function.Injective (algebraMap R K)) (hπ : algebraMap R K ϖ = π) :
    ((klingenLevel l f i).map (map l (algebraMap R K)) : Set (GSp l K)) ⊆
      ((borel l K ⊓ (klingenLevel l f i).map (map l (algebraMap R K)) : Subgroup (GSp l K)) :
        Set (GSp l K)) *
        (ConjAct.toConjAct (klingenCocharacter l K (Sum.inl i) π) •
          (klingenLevel l f i).map (map l (algebraMap R K)) : Subgroup (GSp l K)) := by
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨n, hn, g, hg, -, hnB, h⟩ :=
    exists_mem_klingenLevel_map_mul_klingenCocharacter_eq hinj hπ hk
  refine ⟨map l (algebraMap R K) n, ⟨map_mem_borel _ (hnB hi), n, hn, rfl⟩,
    ConjAct.toConjAct (klingenCocharacter l K (Sum.inl i) π) • map l (algebraMap R K) g,
    Subgroup.smul_mem_pointwise_smul _ _ _ ⟨g, hg, rfl⟩, ?_⟩
  rw [ConjAct.toConjAct_smul, eq_mul_inv_of_mul_eq h]
  group

/-! ### The double cosets that meet `x Π t` -/

section DoubleCoset

variable {j m : l ⊕ l} {x y : GSp l R} {k : GSp l K}

/-- **The double cosets that meet `x Π t`, off the diagonal.** Let `x e_i = e_j` and `y e_i = e_m`
for similitudes `x` and `y` over `R`. If the double coset `B y Π` meets `x Π t`, for
`t = μ_{inl i}(π)`, then `e_m` does not come after `e_j` in flag order. -/
theorem flagRank_le_of_mk_eq_mk_mul_klingenCocharacter
    (hinj : Function.Injective (algebraMap R K)) (hπ : algebraMap R K ϖ = π)
    (hx : ((x : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inl i) 1 =
      Pi.single j 1)
    (hy : ((y : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inl i) 1 =
      Pi.single m 1)
    (hk : k ∈ (klingenLevel l f i).map (map l (algebraMap R K)))
    (h : DoubleCoset.mk (borel l K) ((klingenLevel l f i).map (map l (algebraMap R K)))
        (map l (algebraMap R K) y) =
      DoubleCoset.mk (borel l K) ((klingenLevel l f i).map (map l (algebraMap R K)))
        (map l (algebraMap R K) x * k * klingenCocharacter l K (Sum.inl i) π)) :
    flagRank l m ≤ flagRank l j := by
  obtain ⟨k, hk, rfl⟩ := hk
  obtain ⟨b, hb, _, ⟨k', hk', rfl⟩, h⟩ := DoubleCoset.eq.1 h
  refine not_lt.1 fun hjm ↦ ?_
  rw [mulVec_single_one] at hx hy
  have hxd (d) (hd : d ≠ j) : (x : GL (l ⊕ l) R).val d (Sum.inl i) = 0 := by
    simpa [hd] using congrFun hx d
  have hym : (y : GL (l ⊕ l) R).val m (Sum.inl i) = 1 := by simpa using congrFun hy m
  -- For `t' = μ_{inr i}(π)`, the product `t t'` is central, so `y k' t' k⁻¹ = (t t' b⁻¹) x`.
  have h₁ : map l (algebraMap R K) (y * k') * klingenCocharacter l K (Sum.inr i) π *
      map l (algebraMap R K) k⁻¹ = klingenCocharacter l K (Sum.inl i) π *
        klingenCocharacter l K (Sum.inr i) π * b⁻¹ * map l (algebraMap R K) x := by
    have hs := klingenCocharacter_mul_klingenCocharacter_swap (l := l) (Sum.inl i) π
    rw [Sum.swap_inl] at hs
    calc _ = b⁻¹ * (b * map l (algebraMap R K) y * map l (algebraMap R K) k') *
            klingenCocharacter l K (Sum.inr i) π * map l (algebraMap R K) k⁻¹ := by
          rw [map_mul]; group
      _ = b⁻¹ * map l (algebraMap R K) x * map l (algebraMap R K) k *
            scalar (π ^ 2) * map l (algebraMap R K) k⁻¹ := by rw [← h, ← hs]; group
      _ = _ := by rw [← scalar_commute, hs, map_inv]; group
  -- The `i`-th column of `(t t' b⁻¹) x` is the `j`-th one of `t t' b⁻¹ ∈ B`, so it vanishes at `m`.
  have h₂ : ∑ d, ((y * k' : GSp l R) : GL (l ⊕ l) R).val m d * ϖ ^ klingenWeight (Sum.inr i) d *
      ((k⁻¹ : GSp l R) : GL (l ⊕ l) R).val d (Sum.inl i) = 0 := hinj <| by
    have hb' := mul_mem (mul_mem (klingenCocharacter_mem_borel (Sum.inl i) π)
      (klingenCocharacter_mem_borel (Sum.inr i) π)) (inv_mem hb)
    rw [← map_mul_klingenCocharacter_mul_map_apply hπ, h₁, map_zero, Subgroup.coe_mul,
      Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    by_cases hd : d = j
    · rw [hd, mem_borel_iff_blockTriangular.1 hb' hjm, zero_mul]
    · simp [hxd d hd]
  -- Modulo the kernel of `f`, `k'` and `k⁻¹` stabilise the line of `e_i`, so it does not.
  have hu {M : GSp l R} (hM : M ∈ klingenLevel l f i) :
      f ((M : GL (l ⊕ l) R).val (Sum.inl i) (Sum.inl i)) ≠ 0 := by
    simpa using (klingenLevel.character l f i ⟨M, hM⟩).ne_zero
  have hk'' : GeneralLinearGroup.map f (k' : GL (l ⊕ l) R) ∈ lineStabilizer F (Sum.inl i) :=
    mem_lineStabilizer_iff.2 (by simpa using mem_klingenLevel_iff.1 hk')
  have hyk : f (((y * k' : GSp l R) : GL (l ⊕ l) R).val m (Sum.inl i)) =
      f ((k' : GL (l ⊕ l) R).val (Sum.inl i) (Sum.inl i)) := by
    simpa only [← map_mul, ← Subgroup.coe_mul, GeneralLinearGroup.map_apply, hym, one_mul,
      map_one] using
      coe_mul_apply_of_mem_lineStabilizer (GeneralLinearGroup.map f (y : GL (l ⊕ l) R)) hk'' m
  have hw : klingenWeight (Sum.inr i) (Sum.inl i) = 0 := by simp
  have h₄ := congrArg f h₂
  rw [map_sum, Finset.sum_eq_single (Sum.inl i) (fun d _ hd ↦ by
    rw [map_mul, mem_klingenLevel_iff.1 (inv_mem hk) d hd, mul_zero]) (by simp), hw, pow_zero,
    mul_one, map_mul, hyk, map_zero] at h₄
  exact mul_ne_zero (hu hk') (hu (inv_mem hk)) h₄

variable [IsLocalHom f]

/-- Let `x e_i = e_j`. If `x k t ∈ B x Π` for some `k ∈ Π`, then `x n t = b (x k')` with
`k ∈ n · t Π t⁻¹`, `b ∈ B` and `k' ∈ Π`, where `n ∈ Π` stabilises the line of `e_i` over `K`. In the
`i`-th column of `x k'`, the entry at `j` has nonzero reduction and the entries after `j` in flag
order vanish. -/
private theorem exists_map_mul_klingenCocharacter_eq_mul_map
    (hinj : Function.Injective (algebraMap R K)) (hπ : algebraMap R K ϖ = π)
    (hx : ((x : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inl i) 1 =
      Pi.single j 1)
    (hk : k ∈ (klingenLevel l f i).map (map l (algebraMap R K)))
    (h : DoubleCoset.mk (borel l K) ((klingenLevel l f i).map (map l (algebraMap R K)))
        (map l (algebraMap R K) x) =
      DoubleCoset.mk (borel l K) ((klingenLevel l f i).map (map l (algebraMap R K)))
        (map l (algebraMap R K) x * k * klingenCocharacter l K (Sum.inl i) π)) :
    ∃ n ∈ klingenLevel l f i, ∃ g ∈ klingenLevel l f i, ∃ b ∈ borel l K,
      ∃ k' ∈ klingenLevel l f i,
        k * klingenCocharacter l K (Sum.inl i) π = map l (algebraMap R K) n *
          klingenCocharacter l K (Sum.inl i) π * map l (algebraMap R K) g ∧
        map l (algebraMap R K) x * (map l (algebraMap R K) n *
          klingenCocharacter l K (Sum.inl i) π) = b * map l (algebraMap R K) (x * k') ∧
        f (((x * k' : GSp l R) : GL (l ⊕ l) R).val j (Sum.inl i)) ≠ 0 ∧
        ∀ d, flagRank l j < flagRank l d →
          ((x * k' : GSp l R) : GL (l ⊕ l) R).val d (Sum.inl i) = 0 := by
  obtain ⟨k, hk, rfl⟩ := hk
  obtain ⟨n, hn, g, hg, hnP, -, hng⟩ :=
    exists_mem_klingenLevel_map_mul_klingenCocharacter_eq hinj hπ hk
  obtain ⟨b, hb, _, ⟨k', hk', rfl⟩, h⟩ := DoubleCoset.eq.1 h
  have h₁ : map l (algebraMap R K) x * (map l (algebraMap R K) n *
      klingenCocharacter l K (Sum.inl i) π) = b * map l (algebraMap R K) (x * (k' * g⁻¹)) := by
    refine mul_right_cancel (b := map l (algebraMap R K) g) ?_
    rw [map_mul, map_mul, map_inv, mul_assoc _ _ (map l _ g), ← hng, ← mul_assoc, h]
    group
  have hk'' : k' * g⁻¹ ∈ klingenLevel l f i := mul_mem hk' (inv_mem hg)
  refine ⟨n, hn, g, hg, b, hb, k' * g⁻¹, hk'', hng, h₁, ((mk_borel_klingenLevel_eq_iff hx).1
    (DoubleCoset.eq.2 ⟨1, one_mem _, _, hk'', by simp⟩)).1, fun d hd ↦ hinj ?_⟩
  -- Over `K`, `x k'` lies in the double coset of `x` for `B` and the Klingen parabolic subgroup,
  -- which is the Klingen level for the identity of `K`.
  have hX : (map l (algebraMap R K) x : GL (l ⊕ l) K).val *ᵥ Pi.single (Sum.inl i) 1 =
      Pi.single j 1 := by
    rw [mulVec_single_one] at hx ⊢
    ext d
    simpa [Pi.single_apply, apply_ite] using congrArg (algebraMap R K) (congrFun hx d)
  have hp : map l (algebraMap R K) n * klingenCocharacter l K (Sum.inl i) π ∈
      klingenLevel l (RingHom.id K) i := by
    rw [mem_klingenLevel_iff_map_mem, map_id]
    exact mul_mem hnP (klingenCocharacter_mem_klingenParabolic i π)
  have h₂ := ((mk_borel_klingenLevel_eq_iff hX).1 (DoubleCoset.eq.2 ⟨b⁻¹, inv_mem hb, _, hp, by
    rw [mul_assoc, h₁, inv_mul_cancel_left]⟩)).2 d hd
  rwa [RingHom.id_apply, coe_map, GeneralLinearGroup.map_apply, ← map_zero (algebraMap R K)] at h₂

/-- **The double cosets that meet `x Π t`, on the diagonal.** Let `x` be a similitude over `R` that
maps `e_i` to `e_j` and `f_i` to a multiple of `e_{j.swap}`, and let `t = μ_{inl i}(π)`. If
`x k t ∈ B x Π` for some `k ∈ Π`, then `k ∈ (Π ∩ x⁻¹ B x) · t Π t⁻¹`. -/
theorem exists_mem_map_klingenLevel_of_mk_eq_mk_mul_klingenCocharacter
    (hinj : Function.Injective (algebraMap R K)) (hπ : algebraMap R K ϖ = π)
    (hx : ((x : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inl i) 1 =
      Pi.single j 1) {u : R}
    (hx' : ((x : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inr i) 1 =
      Pi.single j.swap u)
    (hk : k ∈ (klingenLevel l f i).map (map l (algebraMap R K)))
    (h : DoubleCoset.mk (borel l K) ((klingenLevel l f i).map (map l (algebraMap R K)))
        (map l (algebraMap R K) x) =
      DoubleCoset.mk (borel l K) ((klingenLevel l f i).map (map l (algebraMap R K)))
        (map l (algebraMap R K) x * k * klingenCocharacter l K (Sum.inl i) π)) :
    ∃ p ∈ (klingenLevel l f i).map (map l (algebraMap R K)),
      map l (algebraMap R K) x * p * (map l (algebraMap R K) x)⁻¹ ∈ borel l K ∧
      p⁻¹ * k ∈ ConjAct.toConjAct (klingenCocharacter l K (Sum.inl i) π) •
        (klingenLevel l f i).map (map l (algebraMap R K)) := by
  obtain ⟨n, hn, g, hg, b, hb, k', -, hng, h₁, h₂, h₃⟩ :=
    exists_map_mul_klingenCocharacter_eq_mul_map hinj hπ hx hk h
  have hxμ := map_mul_klingenCocharacter_eq (algebraMap R K) (a := Sum.inl i) hx hx' π
  -- Some `β ∈ B` over `R` maps `e_j` to the `i`-th column of `x k'`, so `q = (x k')⁻¹ β x` fixes
  -- `e_i` and `t q t⁻¹` comes from an element `g'` of the Klingen level.
  obtain ⟨β, hβ, hβx⟩ := exists_mem_borel_mulVec_single_eq_iff
    (x := ((x * k' : GSp l R) : GL (l ⊕ l) R).val.col (Sum.inl i)) (j := j).2
    ⟨(isUnit_iff_ne_zero.2 h₂).of_map f, h₃⟩
  set q : GSp l R := (x * k')⁻¹ * (β * x) with hq
  have hqe : (q : GL (l ⊕ l) R).val *ᵥ Pi.single (Sum.inl i) 1 = Pi.single (Sum.inl i) 1 := by
    have h₄ : ((β * x : GSp l R) : GL (l ⊕ l) R).val *ᵥ Pi.single (Sum.inl i) 1 =
        ((x * k' : GSp l R) : GL (l ⊕ l) R).val *ᵥ Pi.single (Sum.inl i) 1 := by
      rw [GeneralLinearGroup.coe_subgroup_mul_mulVec, hx, hβx, mulVec_single_one]
    rw [hq, GeneralLinearGroup.coe_subgroup_mul_mulVec, h₄,
      ← GeneralLinearGroup.coe_subgroup_mul_mulVec, inv_mul_cancel]
    simp only [OneMemClass.coe_one, Units.val_one, one_mulVec]
  have hqd (d) (hd : d ≠ Sum.inl i) : (q : GL (l ⊕ l) R).val d (Sum.inl i) = 0 := by
    rw [mulVec_single_one] at hqe
    simpa [hd] using congrFun hqe d
  have hqP : map l (algebraMap R K) q ∈ klingenParabolic l K i :=
    mem_klingenParabolic_iff.2 fun d hd ↦ by simp [hqd d hd]
  obtain ⟨g', hg', hq'⟩ :=
    exists_mem_klingenLevel_map_mul_klingenCocharacter_eq_of_mem_klingenParabolic (f := f) hinj hπ
      hqP
  have hqm : q ∈ klingenLevel l f i :=
    mem_klingenLevel_iff.2 fun d hd ↦ by rw [hqd d hd, map_zero]
  set X := map l (algebraMap R K) x with hX
  set t := klingenCocharacter l K (Sum.inl i) π
  refine ⟨map l (algebraMap R K) (n * g'), ⟨_, mul_mem hn hg', rfl⟩, ?_, ?_⟩
  · have h₄ : X * map l (algebraMap R K) (n * g') * X⁻¹ =
        b * map l (algebraMap R K) β * (klingenCocharacter l K j π)⁻¹ := by
      calc X * map l (algebraMap R K) (n * g') * X⁻¹
          = X * (map l (algebraMap R K) n * t) * t⁻¹ * (map l (algebraMap R K) g' * t) *
              (X * t)⁻¹ := by rw [map_mul]; group
        _ = b * map l (algebraMap R K) (x * k' * q) * X⁻¹ * (klingenCocharacter l K j π)⁻¹ := by
            rw [h₁, hq', hxμ, map_mul _ (x * k')]; group
        _ = _ := by rw [hq, mul_inv_cancel_left, map_mul, ← hX, ← mul_assoc, mul_inv_cancel_right]
    rw [h₄]
    exact mul_mem (mul_mem hb (map_mem_borel _ hβ)) (inv_mem (klingenCocharacter_mem_borel j π))
  · rw [Subgroup.mem_conjAct_smul_iff]
    refine ⟨q⁻¹ * g, mul_mem (inv_mem hqm) hg, ?_⟩
    calc map l (algebraMap R K) (q⁻¹ * g)
        = (map l (algebraMap R K) n * (map l (algebraMap R K) g' * t))⁻¹ *
            (map l (algebraMap R K) n * t * map l (algebraMap R K) g) := by
          rw [hq', map_mul, map_inv]; group
      _ = _ := by rw [← hng, map_mul]; group

end DoubleCoset

end GSp

end TauCeti
