/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.LinearAlgebra.Graded.ExtendByZero
public import TauCeti.LinearAlgebra.Graded.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Submodule.Independent

/-!
# Primitive decomposition and pairings for a graded hard-Lefschetz operator

Let `𝒱 : ℤ → Submodule R V` be a `ℤ`-graded family of submodules supported in degrees `0 ≤ j ≤ 2 n`
and let `lam : V →ₗ[R] V` be a degree-`2` homogeneous endomorphism satisfying the hard-Lefschetz
bijectivity condition: `lam ^ r` maps `𝒱 (n - r)` bijectively onto `𝒱 (n + r)` for all
`0 ≤ r ≤ n`. Over an arbitrary ring `R`, the *primitive piece* in degree `n - r` is

`primitivePiece 𝒱 lam n r = 𝒱 (n - r) ⊓ ker (lam ^ (r + 1))`.

Without any characteristic-zero, semisimplicity, or ambient direct-sum assumption, each graded piece
`𝒱 (n - r)` splits into `primitivePiece 𝒱 lam n r` and the image of `𝒱 (n - r - 2)` under `lam`,
yielding the two independent primitive decompositions

* `𝒱 (n - r) = ⨁_{k ≥ 0} (lam ^ k)(primitivePiece 𝒱 lam n (r + 2 * k))`,
* `𝒱 (n + r) = ⨁_{k ≥ 0} (lam ^ (r + k))(primitivePiece 𝒱 lam n (r + 2 * k))`,

on which the primitive maps `lam ^ k` and `lam ^ (r + k)` are injective, and giving the dimension
formula `dim P^{n - r} = dim V^{n - r} - dim V^{n - r - 2}` over any division ring once `𝒱 (n - r)`
is finite-dimensional.

For any `lam`-adjoint bilinear form `B` on `V`, the Lefschetz pairing `ψ_r(x, y) = B (lam ^ r x) y`
makes the primitive decomposition of `𝒱 (n - r)` pairwise orthogonal and inherits the graded
symmetry `(-1) ^ (n - r)` of `B`. When `𝒱` spans `V` (`⨆ j, 𝒱 j = ⊤`), `B` is nondegenerate, and
`B (𝒱 a, 𝒱 b) = 0` for `a + b ≠ 2 n`, the pairing `ψ_r` is nondegenerate on `𝒱 (n - r)` and on
`primitivePiece 𝒱 lam n r`.

Every `ℕ`-indexed grading `𝒱_nat` enters this integer-indexed API through `TauCeti.Graded.`
`extendByZero`, which preserves internal direct sums, homogeneity of degree `2`, support in
`[0, 2n]`, hard-Lefschetz bijections, graded orthogonality and symmetry of bilinear forms, and
identifies `𝒱_nat j ⊓ ker (lam ^ (n - j + 1))` with
`primitivePiece (extendByZero 𝒱_nat) lam n (n - j)` for `0 ≤ j ≤ n`.

## Main definitions

* `TauCeti.primitivePiece`: the primitive submodule `𝒱 (n - r) ⊓ ker (lam ^ (r + 1))`.

## Main results

* `TauCeti.lefschetz_disjoint_primitivePiece_map`, `TauCeti.lefschetz_sup_primitivePiece_map`:
  one-step complementary splitting `𝒱 (n - r) = primitivePiece 𝒱 lam n r ⊕ lam (𝒱 (n - r - 2))`.
* `TauCeti.lefschetz_iSupIndep_lower`, `TauCeti.lefschetz_iSup_lower`,
  `TauCeti.lefschetz_iSupIndep_upper`, `TauCeti.lefschetz_iSup_upper`,
  `TauCeti.lefschetz_injOn_pow_of_le`, `TauCeti.lefschetz_finrank_primitivePiece`:
  the individual components of the primitive decomposition, injectivity, and dimension formula.
* `TauCeti.lefschetzDecomposition`: the combined primitive decomposition and dimension formula.
* `TauCeti.lefschetz_primitivePiece_orthogonal`, `TauCeti.lefschetz_pairing_negOnePow_symm`,
  `TauCeti.lefschetz_nondegenerate_grade`, `TauCeti.lefschetz_nondegenerate_primitivePiece`,
  `TauCeti.lefschetzPairings`: orthogonality, graded symmetry, and nondegeneracy of the
  Lefschetz pairings `ψ_r(x, y) = B (lam ^ r x) y`.
* `TauCeti.lefschetzDecomposition_nat`, `TauCeti.lefschetzPairings_nat`: transport to an
  `ℕ`-indexed grading via `TauCeti.Graded.extendByZero`.

## References

* P. Deligne, *Théorème de Lefschetz et critères de dégénérescence de suites spectrales*,
  Publ. Math. IHÉS 35 (1968), (1.5)–(1.6), p. 108.
* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §4, Corollaire (4.1.5),
  p. 218.
-/

public section

open Module

namespace TauCeti

/-! ### The primitive submodule -/

section PrimitivePiece

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- The **primitive submodule** in degree `n - r` for an endomorphism `lam` of degree `2`:
the intersection of the graded piece `𝒱 (n - r)` with `ker (lam ^ (r + 1))`. -/
def primitivePiece (𝒱 : ℤ → Submodule R V) (lam : V →ₗ[R] V) (n : ℤ) (r : ℕ) :
    Submodule R V :=
  𝒱 (n - r) ⊓ LinearMap.ker (lam ^ (r + 1))

/-- Unfolds the primitive submodule definition. -/
theorem primitivePiece_def (𝒱 : ℤ → Submodule R V) (lam : V →ₗ[R] V) (n : ℤ) (r : ℕ) :
    primitivePiece 𝒱 lam n r = 𝒱 (n - r) ⊓ LinearMap.ker (lam ^ (r + 1)) :=
  (rfl)

/-- An element belongs to the primitive piece in degree `n - r` if and only if it belongs to
`𝒱 (n - r)` and is killed by `lam ^ (r + 1)`. -/
@[simp]
theorem mem_primitivePiece {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V} {n : ℤ} {r : ℕ} {x : V} :
    x ∈ primitivePiece 𝒱 lam n r ↔ x ∈ 𝒱 (n - r) ∧ (lam ^ (r + 1)) x = 0 := by
  simp [primitivePiece_def, LinearMap.mem_ker]

/-- Every primitive piece is contained in its ambient graded piece. -/
theorem primitivePiece_le (𝒱 : ℤ → Submodule R V) (lam : V →ₗ[R] V) (n : ℤ) (r : ℕ) :
    primitivePiece 𝒱 lam n r ≤ 𝒱 (n - r) :=
  inf_le_left

/-- Every primitive piece is contained in `ker (lam ^ (r + 1))`. -/
theorem primitivePiece_le_ker (𝒱 : ℤ → Submodule R V) (lam : V →ₗ[R] V) (n : ℤ) (r : ℕ) :
    primitivePiece 𝒱 lam n r ≤ LinearMap.ker (lam ^ (r + 1)) :=
  inf_le_right

/-- If the graded piece `𝒱 (n - r)` vanishes, then so does `primitivePiece 𝒱 lam n r`. -/
theorem primitivePiece_eq_bot_of_eq_bot {𝒱 : ℤ → Submodule R V} (lam : V →ₗ[R] V) {n : ℤ}
    {r : ℕ} (h : 𝒱 (n - r) = ⊥) : primitivePiece 𝒱 lam n r = ⊥ := by
  simp [primitivePiece_def, h]

/-- Any power of `lam` of exponent at least `r + 1` annihilates `primitivePiece 𝒱 lam n r`. -/
theorem map_pow_primitivePiece_eq_bot {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V} {n : ℤ}
    {r s : ℕ} (hrs : r + 1 ≤ s) :
    (primitivePiece 𝒱 lam n r).map (lam ^ s) = ⊥ := by
  rw [eq_bot_iff, Submodule.map_le_iff_le_comap]
  intro x hx
  rw [Submodule.mem_comap, Submodule.mem_bot, ← Nat.sub_add_cancel hrs, pow_add, mul_apply_eq_comp,
    (mem_primitivePiece.mp hx).2, map_zero]

/-- If `lam` is homogeneous of degree `2`, then `lam ^ s` maps `primitivePiece 𝒱 lam n r` into
`𝒱 (n - r + 2 * s)`. -/
theorem map_pow_primitivePiece_le {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2) (n : ℤ) (r s : ℕ) :
    (primitivePiece 𝒱 lam n r).map (lam ^ s) ≤ 𝒱 (n - r + 2 * s) := by
  refine Submodule.map_le_iff_le_comap.mpr fun x hx ↦ ?_
  rw [Submodule.mem_comap]
  have hpow := (hlam.pow s).map_mem (primitivePiece_le 𝒱 lam n r hx)
  simpa only [nsmul_eq_mul, mul_comm (s : ℤ) 2] using hpow

/-- If `lam` is homogeneous of degree `2`, then `(lam ^ k)(primitivePiece 𝒱 lam n (r + 2 * k))`
lies in `𝒱 (n - r)`. -/
theorem map_pow_primitivePiece_add_two_mul_le {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2) (n : ℤ) (r k : ℕ) :
    (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ k) ≤ 𝒱 (n - r) := by
  have h := map_pow_primitivePiece_le hlam n (r + 2 * k) k
  rwa [show n - ((r + 2 * k : ℕ) : ℤ) + 2 * (k : ℤ) = n - r by push_cast; ring] at h

/-- If `lam` is homogeneous of degree `2`, then
`(lam ^ (r + k))(primitivePiece 𝒱 lam n (r + 2 * k))` lies in `𝒱 (n + r)`. -/
theorem map_pow_add_primitivePiece_add_two_mul_le {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2) (n : ℤ) (r k : ℕ) :
    (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ (r + k)) ≤ 𝒱 (n + r) := by
  have h := map_pow_primitivePiece_le hlam n (r + 2 * k) (r + k)
  rwa [show n - ((r + 2 * k : ℕ) : ℤ) + 2 * ((r + k : ℕ) : ℤ) = n + r by push_cast; ring] at h

end PrimitivePiece

/-! ### Primitive decomposition over arbitrary rings and division rings -/

section Decomposition

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

private theorem injOn_pow_of_le (lam : V →ₗ[R] V) {S : Set V} {a b : ℕ} (hab : a ≤ b)
    (hinj : Set.InjOn (lam ^ b) S) : Set.InjOn (lam ^ a) S := by
  intro x hx y hy hxy
  refine hinj hx hy ?_
  have hcomp : lam ^ b = (lam ^ (b - a)) * (lam ^ a) := by
    rw [← pow_add, Nat.sub_add_cancel hab]
  rw [hcomp, mul_apply_eq_comp, mul_apply_eq_comp, hxy]

/-- Extending the hard-Lefschetz bijection by two steps: for every `r ≤ n`, `lam ^ (r + 2)` maps
`𝒱 (n - r - 2)` bijectively onto `𝒱 (n + r + 2)` (both pieces vanish when `n < r + 2`). -/
theorem lefschetz_bijOn_add_two {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    {r : ℕ} (hr : r ≤ n) :
    Set.BijOn (lam ^ (r + 2)) (𝒱 ((n : ℤ) - r - 2)) (𝒱 ((n : ℤ) + r + 2)) := by
  have hsub : (n : ℤ) - r - 2 = (n : ℤ) - (r + 2 : ℕ) := by push_cast; ring
  have hadd : (n : ℤ) + r + 2 = (n : ℤ) + (r + 2 : ℕ) := by push_cast; ring
  rw [hsub, hadd]
  by_cases hr2 : r + 2 ≤ n
  · exact hHL (r + 2) hr2
  · have hbot₁ : 𝒱 ((n : ℤ) - (r + 2 : ℕ)) = ⊥ := hout _ (Or.inl (by omega))
    have hbot₂ : 𝒱 ((n : ℤ) + (r + 2 : ℕ)) = ⊥ := hout _ (Or.inr (by omega))
    rw [hbot₁, hbot₂]
    refine ⟨fun x hx ↦ ?_, fun x hx y hy _ ↦ ?_, fun y hy ↦ ?_⟩
    · simp only [SetLike.mem_coe, Submodule.mem_bot] at hx ⊢
      simp [hx]
    · simp only [SetLike.mem_coe, Submodule.mem_bot] at hx hy
      exact hx.trans hy.symm
    · simp only [SetLike.mem_coe, Submodule.mem_bot] at hy ⊢
      exact ⟨0, rfl, by simp [hy]⟩

/-- For every `r ≤ n`, `lam` is injective on `𝒱 (n - r - 2)`. -/
theorem lefschetz_injOn_step {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    {r : ℕ} (hr : r ≤ n) : Set.InjOn lam (𝒱 ((n : ℤ) - r - 2)) := by
  simpa using injOn_pow_of_le lam (a := 1) (b := r + 2) (by omega)
    (lefschetz_bijOn_add_two hout hHL hr).injOn

/-- The primitive piece in degree `n - r` is disjoint from the image of `𝒱 (n - r - 2)` under
`lam`. -/
theorem lefschetz_disjoint_primitivePiece_map {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    {r : ℕ} (hr : r ≤ n) :
    Disjoint (primitivePiece 𝒱 lam n r) ((𝒱 ((n : ℤ) - r - 2)).map lam) := by
  rw [Submodule.disjoint_def]
  intro x hxp hxmap
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hxmap
  have hz0 : (lam ^ (r + 2)) z = (lam ^ (r + 2)) 0 := by
    rw [map_zero, pow_succ, mul_apply_eq_comp, (mem_primitivePiece.mp hxp).2]
  have hz_eq := (lefschetz_bijOn_add_two hout hHL hr).injOn hz (Submodule.zero_mem _) hz0
  simp [hz_eq]

/-- For every `r ≤ n`, `𝒱 (n - r)` is spanned by `primitivePiece 𝒱 lam n r` and the image of
`𝒱 (n - r - 2)` under `lam`. -/
theorem lefschetz_sup_primitivePiece_map {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    {r : ℕ} (hr : r ≤ n) :
    primitivePiece 𝒱 lam n r ⊔ (𝒱 ((n : ℤ) - r - 2)).map lam = 𝒱 ((n : ℤ) - r) := by
  refine le_antisymm (sup_le (primitivePiece_le 𝒱 lam n r) ?_) fun x hx ↦ ?_
  · refine Submodule.map_le_iff_le_comap.mpr fun z hz ↦ ?_
    simpa [show (n : ℤ) - r - 2 + 2 = n - r by ring] using hlam.map_mem hz
  · have hpow : (lam ^ (r + 1)) x ∈ 𝒱 ((n : ℤ) + r + 2) := by
      have hm := (hlam.pow (r + 1)).map_mem hx
      simpa only [nsmul_eq_mul, show (n : ℤ) - r + (r + 1 : ℕ) * 2 = n + r + 2 by push_cast; ring]
        using hm
    obtain ⟨z, hz, hzx⟩ := (lefschetz_bijOn_add_two hout hHL hr).surjOn hpow
    have hlamz : lam z ∈ 𝒱 ((n : ℤ) - r) := by
      simpa [show (n : ℤ) - r - 2 + 2 = n - r by ring] using hlam.map_mem hz
    have hprim : x - lam z ∈ primitivePiece 𝒱 lam n r := by
      rw [mem_primitivePiece]
      refine ⟨(𝒱 ((n : ℤ) - r)).sub_mem hx hlamz, ?_⟩
      rw [map_sub, ← mul_apply_eq_comp, ← pow_succ, hzx, sub_self]
    rw [← sub_add_cancel x (lam z)]
    exact Submodule.add_mem_sup hprim (Submodule.mem_map_of_mem hz)

/-- Any power `lam ^ m` with `m ≤ r + 2 * k` is injective on
`primitivePiece 𝒱 lam n (r + 2 * k)`. -/
theorem lefschetz_injOn_pow_of_le {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    {r k m : ℕ} (hm : m ≤ r + 2 * k) :
    Set.InjOn (lam ^ m) (primitivePiece 𝒱 lam n (r + 2 * k)) := by
  by_cases hle : r + 2 * k ≤ n
  · exact injOn_pow_of_le lam hm
      ((hHL (r + 2 * k) hle).injOn.mono (primitivePiece_le 𝒱 lam n (r + 2 * k)))
  · have hbot : primitivePiece 𝒱 lam n (r + 2 * k) = ⊥ :=
      primitivePiece_eq_bot_of_eq_bot lam (hout _ (Or.inl (by omega)))
    rw [hbot]
    intro x hx y hy _
    simp only [SetLike.mem_coe, Submodule.mem_bot] at hx hy
    exact hx.trans hy.symm

private theorem iSupIndep_nat_cons {f : ℕ → Submodule R V}
    (h0 : Disjoint (f 0) (⨆ k : ℕ, f (k + 1)))
    (htail : iSupIndep (fun k : ℕ ↦ f (k + 1))) : iSupIndep f := by
  intro i
  cases i with
  | zero =>
    have hrest : (⨆ j : ℕ, ⨆ (_ : j ≠ 0), f j) = ⨆ k : ℕ, f (k + 1) := by
      refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (iSup_le fun k ↦ ?_)
      · cases j with
        | zero => exact absurd rfl hj
        | succ k => exact le_iSup (fun m ↦ f (m + 1)) k
      · exact le_iSup₂ (f := fun j (_ : j ≠ 0) ↦ f j) (k + 1) (Nat.succ_ne_zero k)
    rwa [hrest]
  | succ m =>
    rw [Submodule.disjoint_def]
    intro x hxm hxother
    have hx_tail : x ∈ ⨆ k : ℕ, f (k + 1) := le_iSup (fun k ↦ f (k + 1)) m hxm
    have hother_le : (⨆ j : ℕ, ⨆ (_ : j ≠ m + 1), f j) ≤
        f 0 ⊔ ⨆ k : ℕ, ⨆ (_ : k ≠ m), f (k + 1) := by
      refine iSup₂_le fun j hj ↦ ?_
      cases j with
      | zero => exact le_sup_left
      | succ k =>
        exact le_trans (le_iSup₂ (f := fun k (_ : k ≠ m) ↦ f (k + 1)) k
          (fun hkm ↦ hj (congrArg Nat.succ hkm))) le_sup_right
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hother_le hxother)
    have hb_tail : b ∈ ⨆ k : ℕ, f (k + 1) :=
      (iSup₂_le (fun k (_ : k ≠ m) ↦ le_iSup (fun k ↦ f (k + 1)) k)) hb
    have ha_tail : a ∈ ⨆ k : ℕ, f (k + 1) := by
      rw [eq_sub_of_add_eq hab]
      exact Submodule.sub_mem _ hx_tail hb_tail
    have ha0 : a = 0 := Submodule.disjoint_def.mp h0 a ha ha_tail
    rw [ha0, zero_add] at hab
    exact Submodule.disjoint_def.mp (htail m) x hxm (hab ▸ hb)

private theorem lefschetz_iSupIndep_and_iSup_step {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    {r : ℕ} (hrn : r ≤ n)
    (hind_next : iSupIndep (fun k : ℕ ↦ (primitivePiece 𝒱 lam n (r + 2 + 2 * k)).map (lam ^ k)))
    (hsup_next :
      (⨆ k : ℕ, (primitivePiece 𝒱 lam n (r + 2 + 2 * k)).map (lam ^ k)) =
        𝒱 ((n : ℤ) - (r + 2 : ℕ))) :
    iSupIndep (fun k : ℕ ↦ (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ k)) ∧
      (⨆ k : ℕ, (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ k)) = 𝒱 ((n : ℤ) - r) := by
  have hsub_eq : (n : ℤ) - r - 2 = (n : ℤ) - (r + 2 : ℕ) := by push_cast; ring
  have hmap_shift (k : ℕ) :
      ((primitivePiece 𝒱 lam n (r + 2 + 2 * k)).map (lam ^ k)).map lam =
        (primitivePiece 𝒱 lam n (r + 2 * (k + 1))).map (lam ^ (k + 1)) := by
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← pow_succ',
      show r + 2 + 2 * k = r + 2 * (k + 1) by ring]
  have hmap_sup : (⨆ k : ℕ, (primitivePiece 𝒱 lam n (r + 2 * (k + 1))).map (lam ^ (k + 1))) =
      (𝒱 ((n : ℤ) - r - 2)).map lam := by
    simp_rw [← hmap_shift, ← Submodule.map_iSup, hsup_next, ← hsub_eq]
  have hmap_ind :
      iSupIndep (fun k : ℕ ↦ (primitivePiece 𝒱 lam n (r + 2 * (k + 1))).map (lam ^ (k + 1))) := by
    simp_rw [← hmap_shift]
    refine hind_next.map_of_ker_inf_iSup_le lam ?_
    rintro x ⟨hxker, hxsup⟩
    rw [hsup_next, ← hsub_eq] at hxsup
    have hx0 : x = 0 :=
      (lefschetz_injOn_step hout hHL hrn) hxsup (Submodule.zero_mem _) (by simpa using hxker)
    simp [hx0]
  have h0 : (primitivePiece 𝒱 lam n (r + 2 * 0)).map (lam ^ 0) = primitivePiece 𝒱 lam n r := by
    rw [mul_zero, add_zero, pow_zero, Module.End.one_eq_id, Submodule.map_id]
  refine ⟨iSupIndep_nat_cons ?_ hmap_ind, ?_⟩
  · rw [h0, hmap_sup]
    exact lefschetz_disjoint_primitivePiece_map hout hHL hrn
  · rw [← lefschetz_sup_primitivePiece_map hout hlam hHL hrn, ← hmap_sup, ← h0]
    refine le_antisymm (iSup_le fun k ↦ ?_)
      (sup_le (le_iSup (fun k ↦ (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ k)) 0)
        (iSup_le fun k ↦
          le_iSup (fun j ↦ (primitivePiece 𝒱 lam n (r + 2 * j)).map (lam ^ j)) (k + 1)))
    cases k with
    | zero => exact le_sup_left
    | succ k =>
      exact le_trans
        (le_iSup (fun j ↦ (primitivePiece 𝒱 lam n (r + 2 * (j + 1))).map (lam ^ (j + 1))) k)
        le_sup_right

/-- For every `r : ℕ`, the subspaces `(lam ^ k)(primitivePiece 𝒱 lam n (r + 2 * k))` are independent
and span `𝒱 (n - r)`. -/
theorem lefschetz_iSupIndep_and_iSup_lower {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (r : ℕ) :
    iSupIndep (fun k : ℕ ↦ (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ k)) ∧
      (⨆ k : ℕ, (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ k)) = 𝒱 ((n : ℤ) - r) := by
  suffices h : ∀ d r : ℕ, n + 1 - r ≤ d →
      iSupIndep (fun k : ℕ ↦ (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ k)) ∧
        (⨆ k : ℕ, (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ k)) = 𝒱 ((n : ℤ) - r) from
    h (n + 1 - r) r le_rfl
  intro d
  induction d with
  | zero =>
    intro r hr
    have hlt : n < r := by omega
    have hv : 𝒱 ((n : ℤ) - r) = ⊥ := hout _ (Or.inl (by omega))
    have hpiece : ∀ k : ℕ, primitivePiece 𝒱 lam n (r + 2 * k) = ⊥ := fun k ↦
      primitivePiece_eq_bot_of_eq_bot lam (hout _ (Or.inl (by omega)))
    simp [hpiece, hv, iSupIndep_def]
  | succ d ih =>
    intro r hdr
    by_cases hrn : r ≤ n
    · obtain ⟨hind_next, hsup_next⟩ := ih (r + 2) (by omega)
      exact lefschetz_iSupIndep_and_iSup_step hout hlam hHL hrn hind_next hsup_next
    · exact ih r (by omega)

/-- The primitive summands `(lam ^ k)(primitivePiece 𝒱 lam n (r + 2 * k))` in `𝒱 (n - r)` are
independent. -/
theorem lefschetz_iSupIndep_lower {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (r : ℕ) :
    iSupIndep (fun k : ℕ ↦ (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ k)) :=
  (lefschetz_iSupIndep_and_iSup_lower hout hlam hHL r).1

/-- The primitive summands `(lam ^ k)(primitivePiece 𝒱 lam n (r + 2 * k))` span `𝒱 (n - r)`. -/
theorem lefschetz_iSup_lower {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (r : ℕ) :
    (⨆ k : ℕ, (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ k)) = 𝒱 ((n : ℤ) - r) :=
  (lefschetz_iSupIndep_and_iSup_lower hout hlam hHL r).2

/-- For every `r ≤ n`, the primitive summands `(lam ^ (r + k))(primitivePiece 𝒱 lam n (r + 2 * k))`
in `𝒱 (n + r)` are independent. -/
theorem lefschetz_iSupIndep_upper {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    {r : ℕ} (hr : r ≤ n) :
    iSupIndep (fun k : ℕ ↦ (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ (r + k))) := by
  have hmap (k : ℕ) :
      ((primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ k)).map (lam ^ r) =
        (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ (r + k)) := by
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← pow_add]
  simp_rw [← hmap]
  refine (lefschetz_iSupIndep_lower hout hlam hHL r).map_of_ker_inf_iSup_le (lam ^ r) ?_
  rintro x ⟨hxker, hxsup⟩
  rw [lefschetz_iSup_lower hout hlam hHL r] at hxsup
  have hx0 : x = 0 := (hHL r hr).injOn hxsup (Submodule.zero_mem _) (by simpa using hxker)
  simp [hx0]

/-- For every `r ≤ n`, the primitive summands `(lam ^ (r + k))(primitivePiece 𝒱 lam n (r + 2 * k))`
span `𝒱 (n + r)`. -/
theorem lefschetz_iSup_upper {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    {r : ℕ} (hr : r ≤ n) :
    (⨆ k : ℕ, (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ (r + k))) = 𝒱 ((n : ℤ) + r) := by
  have hmap (k : ℕ) :
      ((primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ k)).map (lam ^ r) =
        (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ (r + k)) := by
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← pow_add]
  simp_rw [← hmap, ← Submodule.map_iSup, lefschetz_iSup_lower hout hlam hHL r]
  ext x
  simp only [Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (hHL r hr).mapsTo hy, fun hx ↦ (hHL r hr).surjOn hx⟩

end Decomposition

section Finrank

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- **Primitive dimension formula.** For `r ≤ n`, when `𝒱 (n - r)` is finite-dimensional over `K`,
`dim P^{n - r} = dim V^{n - r} - dim V^{n - r - 2}`. -/
theorem lefschetz_finrank_primitivePiece {𝒱 : ℤ → Submodule K V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[K] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    {r : ℕ} (hr : r ≤ n) [FiniteDimensional K ↥(𝒱 ((n : ℤ) - r))] :
    (finrank K (primitivePiece 𝒱 lam n r) : ℤ) =
      finrank K (𝒱 ((n : ℤ) - r)) - finrank K (𝒱 ((n : ℤ) - r - 2)) := by
  have hdisj := lefschetz_disjoint_primitivePiece_map hout hHL hr
  have hsup := lefschetz_sup_primitivePiece_map hout hlam hHL hr
  have hinj := lefschetz_injOn_step hout hHL hr
  have hle_prim : primitivePiece 𝒱 lam n r ≤ 𝒱 ((n : ℤ) - r) := primitivePiece_le _ _ _ _
  have hle_img : (𝒱 ((n : ℤ) - r - 2)).map lam ≤ 𝒱 ((n : ℤ) - r) :=
    hsup ▸ le_sup_right
  have : FiniteDimensional K ↥(primitivePiece 𝒱 lam n r) :=
    FiniteDimensional.of_injective (Submodule.inclusion hle_prim) (Submodule.inclusion_injective _)
  have : FiniteDimensional K ↥((𝒱 ((n : ℤ) - r - 2)).map lam) :=
    FiniteDimensional.of_injective (Submodule.inclusion hle_img) (Submodule.inclusion_injective _)
  -- `lam` restricts to a linear equivalence between `𝒱 (n - r - 2)` and its image.
  set f : 𝒱 ((n : ℤ) - r - 2) →ₗ[K] (𝒱 ((n : ℤ) - r - 2)).map lam :=
    lam.restrict fun x hx ↦ Submodule.mem_map_of_mem hx
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (hinj x.property y.property (congrArg Subtype.val hxy))
  have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have e : 𝒱 ((n : ℤ) - r - 2) ≃ₗ[K] (𝒱 ((n : ℤ) - r - 2)).map lam :=
    LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have : FiniteDimensional K ↥(𝒱 ((n : ℤ) - r - 2)) := e.symm.finiteDimensional
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (primitivePiece 𝒱 lam n r) ((𝒱 ((n : ℤ) - r - 2)).map lam)
  rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, ← e.finrank_eq] at hsum
  omega

/-- **Primitive decomposition for a graded hard-Lefschetz operator.** For `0 ≤ r ≤ n`:
the primitive pieces `(lam ^ k)(P^{n - r - 2k})` decompose `𝒱 (n - r)` as an internal direct sum,
`(lam ^ (r + k))(P^{n - r - 2k})` decompose `𝒱 (n + r)`, the maps `lam ^ k` and `lam ^ (r + k)`
are injective on `P^{n - r - 2k}`, and `dim P^{n - r} = dim V^{n - r} - dim V^{n - r - 2}`. -/
theorem lefschetzDecomposition (𝒱 : ℤ → Submodule K V)
    (n : ℕ) (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) (lam : V →ₗ[K] V)
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (r : ℕ) (hr : r ≤ n) [FiniteDimensional K ↥(𝒱 ((n : ℤ) - r))] :
    iSupIndep (fun k : ℕ ↦ (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ k)) ∧
      (⨆ k : ℕ, (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ k)) = 𝒱 ((n : ℤ) - r) ∧
      iSupIndep (fun k : ℕ ↦ (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ (r + k))) ∧
      (⨆ k : ℕ, (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ (r + k))) = 𝒱 ((n : ℤ) + r) ∧
      (∀ k : ℕ, Set.InjOn (lam ^ k) (primitivePiece 𝒱 lam n (r + 2 * k)) ∧
        Set.InjOn (lam ^ (r + k)) (primitivePiece 𝒱 lam n (r + 2 * k))) ∧
      (finrank K (primitivePiece 𝒱 lam n r) : ℤ) =
        finrank K (𝒱 ((n : ℤ) - r)) - finrank K (𝒱 ((n : ℤ) - r - 2)) :=
  ⟨lefschetz_iSupIndep_lower hout hlam hHL r, lefschetz_iSup_lower hout hlam hHL r,
    lefschetz_iSupIndep_upper hout hlam hHL hr, lefschetz_iSup_upper hout hlam hHL hr,
    fun k ↦ ⟨lefschetz_injOn_pow_of_le hout hHL (by omega),
      lefschetz_injOn_pow_of_le hout hHL (by omega)⟩,
    lefschetz_finrank_primitivePiece hout hlam hHL hr⟩

end Finrank

/-! ### Lefschetz pairings -/

section Pairings

private theorem apply_pow_left_eq_right {R V : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] {B : LinearMap.BilinForm R V} {lam : V →ₗ[R] V}
    (hadj : ∀ x y, B (lam x) y = B x (lam y)) :
    ∀ (k : ℕ) (x y : V), B ((lam ^ k) x) y = B x ((lam ^ k) y)
  | 0, _, _ => rfl
  | k + 1, x, y =>
    calc
      B ((lam ^ (k + 1)) x) y = B (lam ((lam ^ k) x)) y := by
        rw [pow_succ', mul_apply_eq_comp]
      _ = B ((lam ^ k) x) (lam y) := hadj _ _
      _ = B x ((lam ^ k) (lam y)) := apply_pow_left_eq_right hadj k _ _
      _ = B x ((lam ^ (k + 1)) y) := by
        rw [← mul_apply_eq_comp, ← pow_succ]

/-- **Orthogonality of primitive summands.** For any `lam`-adjoint bilinear form `B`, distinct
primitive summands `(lam ^ k)(P^{n - r - 2k})` and `(lam ^ l)(P^{n - r - 2l})` (`k ≠ l`) are
orthogonal with respect to `ψ_r(x, y) = B (lam ^ r x) y`. -/
theorem lefschetz_primitivePiece_orthogonal {R V : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V} (B : LinearMap.BilinForm R V)
    (hadj : ∀ x y, B (lam x) y = B x (lam y)) {n : ℤ} {r k l : ℕ} (hkl : k ≠ l)
    {x y : V} (hx : x ∈ (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ k))
    (hy : y ∈ (primitivePiece 𝒱 lam n (r + 2 * l)).map (lam ^ l)) :
    B ((lam ^ r) x) y = 0 := by
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hy
  rw [← mul_apply_eq_comp, ← pow_add, apply_pow_left_eq_right hadj, ← mul_apply_eq_comp, ← pow_add]
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · have hexp : r + 2 * k + 1 ≤ r + k + l := by omega
    rw [← apply_pow_left_eq_right hadj, ← Nat.sub_add_cancel hexp, pow_add, mul_apply_eq_comp,
      (mem_primitivePiece.mp hp).2, map_zero, map_zero, LinearMap.zero_apply]
  · have hexp : r + 2 * l + 1 ≤ r + k + l := by omega
    rw [← Nat.sub_add_cancel hexp, pow_add, mul_apply_eq_comp, (mem_primitivePiece.mp hq).2,
      map_zero, map_zero]

/-- **Graded symmetry of Lefschetz pairings (ring form).** If `lam` is `B`-self-adjoint and
`B y x = a.negOnePow * B x y` on `𝒱 a`, then `B (lam ^ r y) x = (n - r).negOnePow * B (lam ^ r x) y`
for `x ∈ 𝒱 (n - r)`. -/
theorem lefschetz_pairing_negOnePow_symm {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V} (B : LinearMap.BilinForm R V)
    (hadj : ∀ x y, B (lam x) y = B x (lam y))
    (hsymm : ∀ a : ℤ, ∀ x ∈ 𝒱 a, ∀ y : V, B y x = ((a.negOnePow : ℤ) : R) * B x y)
    {n : ℤ} {r : ℕ} {x : V} (hx : x ∈ 𝒱 (n - r)) (y : V) :
    B ((lam ^ r) y) x = (((n - r).negOnePow : ℤ) : R) * B ((lam ^ r) x) y := by
  rw [hsymm (n - r) x hx ((lam ^ r) y), apply_pow_left_eq_right hadj]

/-- **Nondegeneracy on `𝒱 (n - r)`.** If `𝒱` spans `V`, `B` is nondegenerate, `B` pairs `𝒱 a`
only with `𝒱 (2n - a)`, and `lam ^ r : 𝒱 (n - r) → 𝒱 (n + r)` is bijective, then
`ψ_r(x, y) = B (lam ^ r x) y` restricts to a nondegenerate form on `𝒱 (n - r)`. -/
theorem lefschetz_nondegenerate_grade {R V : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] {𝒱 : ℤ → Submodule R V} (h𝒱top : ⨆ j : ℤ, 𝒱 j = ⊤) {lam : V →ₗ[R] V}
    {B : LinearMap.BilinForm R V} (hB : B.Nondegenerate) {n : ℤ} {r : ℕ}
    (hgrad : ∀ a b : ℤ, a + b ≠ 2 * n → ∀ x ∈ 𝒱 a, ∀ y ∈ 𝒱 b, B x y = 0)
    (hbij : Set.BijOn (lam ^ r) (𝒱 (n - r)) (𝒱 (n + r))) :
    ((B.comp (lam ^ r) LinearMap.id).restrict (𝒱 (n - r))).Nondegenerate := by
  constructor
  · intro ⟨x, hx⟩ hxy
    have hker : (⊤ : Submodule R V) ≤ LinearMap.ker (B ((lam ^ r) x)) := by
      rw [← h𝒱top]
      refine iSup_le fun b y hy ↦ ?_
      rw [LinearMap.mem_ker]
      by_cases hb : b = n - r
      · subst hb
        exact hxy ⟨y, hy⟩
      · exact hgrad (n + r) b (by omega) ((lam ^ r) x) (hbij.mapsTo hx) y hy
    have hzero : (lam ^ r) x = (lam ^ r) 0 := by
      rw [map_zero]
      exact hB.1 _ fun v ↦ hker (Submodule.mem_top : v ∈ ⊤)
    exact Subtype.ext (hbij.injOn hx (Submodule.zero_mem _) hzero)
  · intro ⟨y, hy⟩ hxy
    have hker : (⊤ : Submodule R V) ≤ LinearMap.ker (B.flip y) := by
      rw [← h𝒱top]
      refine iSup_le fun a x hx ↦ ?_
      rw [LinearMap.mem_ker, LinearMap.BilinForm.flip_apply]
      by_cases ha : a = n + r
      · subst ha
        obtain ⟨x₀, hx₀, rfl⟩ := hbij.surjOn hx
        exact hxy ⟨x₀, hx₀⟩
      · exact hgrad a (n - r) (by omega) x hx y hy
    exact Subtype.ext (hB.2 _ fun v ↦ hker (Submodule.mem_top : v ∈ ⊤))

/-- **Nondegeneracy on `primitivePiece 𝒱 lam n r`.** Under the graded compatibility and
nondegeneracy hypotheses for `B` and the hard-Lefschetz hypothesis for `lam`, `ψ_r` restricts to a
nondegenerate form on `primitivePiece 𝒱 lam n r`. -/
theorem lefschetz_nondegenerate_primitivePiece {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {𝒱 : ℤ → Submodule R V} (h𝒱top : ⨆ j : ℤ, 𝒱 j = ⊤) {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ s : ℕ, s ≤ n → Set.BijOn (lam ^ s) (𝒱 ((n : ℤ) - s)) (𝒱 ((n : ℤ) + s)))
    {B : LinearMap.BilinForm R V} (hadj : ∀ x y, B (lam x) y = B x (lam y))
    (hB : B.Nondegenerate)
    (hgrad : ∀ a b : ℤ, a + b ≠ 2 * (n : ℤ) → ∀ x ∈ 𝒱 a, ∀ y ∈ 𝒱 b, B x y = 0)
    {r : ℕ} (hr : r ≤ n) :
    ((B.comp (lam ^ r) LinearMap.id).restrict (primitivePiece 𝒱 lam n r)).Nondegenerate := by
  set ψ := B.comp (lam ^ r) LinearMap.id
  have hnondeg := lefschetz_nondegenerate_grade h𝒱top hB hgrad (hHL r hr)
  have hspan := lefschetz_iSup_lower hout hlam hHL r
  have hp0 (x : V) (hx : x ∈ primitivePiece 𝒱 lam n r) :
      x ∈ (primitivePiece 𝒱 lam n (r + 2 * 0)).map (lam ^ 0) := by
    simpa using hx
  constructor
  · intro ⟨x, hx⟩ hxy
    have hker : 𝒱 ((n : ℤ) - r) ≤ LinearMap.ker (ψ x) := by
      rw [← hspan]
      refine iSup_le fun k y hy ↦ ?_
      rw [LinearMap.mem_ker]
      cases k with
      | zero =>
        have hy' : y ∈ primitivePiece 𝒱 lam n r := by simpa using hy
        exact hxy ⟨y, hy'⟩
      | succ k =>
        exact lefschetz_primitivePiece_orthogonal B hadj (Nat.zero_ne_add_one k) (hp0 x hx) hy
    exact Subtype.ext (by
      simpa using congrArg Subtype.val
        (hnondeg.1 ⟨x, primitivePiece_le _ _ _ _ hx⟩ fun ⟨y, hy⟩ ↦ hker hy))
  · intro ⟨y, hy⟩ hxy
    have hker : 𝒱 ((n : ℤ) - r) ≤ LinearMap.ker (ψ.flip y) := by
      rw [← hspan]
      refine iSup_le fun k x hx ↦ ?_
      rw [LinearMap.mem_ker, LinearMap.BilinForm.flip_apply]
      cases k with
      | zero =>
        have hx' : x ∈ primitivePiece 𝒱 lam n r := by simpa using hx
        exact hxy ⟨x, hx'⟩
      | succ k =>
        exact lefschetz_primitivePiece_orthogonal B hadj (Nat.add_one_ne_zero k) hx (hp0 y hy)
    exact Subtype.ext (by
      simpa using congrArg Subtype.val
        (hnondeg.2 ⟨y, primitivePiece_le _ _ _ _ hy⟩ fun ⟨x, hx⟩ ↦ hker hx))

/-- **Lefschetz pairings `ψ_r(x, y) = B (lam ^ r x) y`.** For any `lam`-adjoint bilinear form `B`:
1. If `B` is nondegenerate and pairs `𝒱 a` only with `𝒱 (2n - a)` (with `𝒱` spanning `V`), then
   `ψ_r` is nondegenerate on `𝒱 (n - r)` and on `primitivePiece 𝒱 lam n r`.
2. The primitive summands of `𝒱 (n - r)` are pairwise `ψ_r`-orthogonal.
3. If `B` has graded symmetry `(-1) ^ a` on `𝒱 a`, then `ψ_r` is `(-1) ^ (n - r)`-symmetric on
   `𝒱 (n - r)`.

Neither characteristic zero nor semisimplicity of `lam` is assumed; an internal direct-sum
decomposition `h𝒱 : DirectSum.IsInternal 𝒱` supplies `h𝒱top` through
`DirectSum.IsInternal.submodule_iSup_eq_top`. -/
theorem lefschetzPairings {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (𝒱 : ℤ → Submodule K V) (h𝒱top : ⨆ j : ℤ, 𝒱 j = ⊤)
    (n : ℕ) (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) (lam : V →ₗ[K] V)
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (B : LinearMap.BilinForm K V)
    (hadj : ∀ x y, B (lam x) y = B x (lam y)) (r : ℕ) (hr : r ≤ n) :
    (B.Nondegenerate →
      (∀ a b : ℤ, a + b ≠ 2 * (n : ℤ) → ∀ x ∈ 𝒱 a, ∀ y ∈ 𝒱 b, B x y = 0) →
      ((B.comp (lam ^ r) LinearMap.id).restrict (𝒱 ((n : ℤ) - r))).Nondegenerate ∧
        ((B.comp (lam ^ r) LinearMap.id).restrict (primitivePiece 𝒱 lam n r)).Nondegenerate) ∧
      (∀ k l : ℕ, k ≠ l →
        ∀ x ∈ (primitivePiece 𝒱 lam n (r + 2 * k)).map (lam ^ k),
        ∀ y ∈ (primitivePiece 𝒱 lam n (r + 2 * l)).map (lam ^ l), B ((lam ^ r) x) y = 0) ∧
      ((∀ a : ℤ, ∀ x ∈ 𝒱 a, ∀ y : V, B y x = (-1 : K) ^ a * B x y) →
        ∀ x ∈ 𝒱 ((n : ℤ) - r), ∀ y ∈ 𝒱 ((n : ℤ) - r),
          B ((lam ^ r) y) x = (-1 : K) ^ ((n : ℤ) - r) * B ((lam ^ r) x) y) := by
  have hneg (a : ℤ) : ((a.negOnePow : ℤ) : K) = (-1 : K) ^ a := by
    obtain h | h := Int.even_or_odd a
    · simp [Int.negOnePow_even a h, h.neg_one_zpow]
    · simp [Int.negOnePow_odd a h, h.neg_one_zpow]
  refine ⟨fun hB hgrad ↦ ⟨lefschetz_nondegenerate_grade h𝒱top hB hgrad (hHL r hr),
      lefschetz_nondegenerate_primitivePiece h𝒱top hout hlam hHL hadj hB hgrad hr⟩,
    fun k l hkl x hx y hy ↦ lefschetz_primitivePiece_orthogonal B hadj hkl hx hy,
    fun hsymm x hx y _ ↦ ?_⟩
  have hsymm' : ∀ a : ℤ, ∀ x ∈ 𝒱 a, ∀ y : V, B y x = ((a.negOnePow : ℤ) : K) * B x y := by
    intro a x hx y
    rw [hneg a]
    exact hsymm a x hx y
  rw [← hneg ((n : ℤ) - r)]
  exact lefschetz_pairing_negOnePow_symm B hadj hsymm' hx y

end Pairings

/-! ### Transport from an `ℕ`-indexed grading -/

namespace Graded

/-- Extending `ℕ`-indexed families by zero preserves homogeneity of a linear map in any
nonnegative degree `d`. -/
@[simp]
theorem isHomogeneous_extendByZero_iff {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (f : M →ₗ[R] N)
    (𝒜 : ℕ → Submodule R M) (ℬ : ℕ → Submodule R N) (d : ℕ) :
    f.IsHomogeneous (extendByZero 𝒜) (extendByZero ℬ) d ↔ f.IsHomogeneous 𝒜 ℬ d := by
  rw [LinearMap.isHomogeneous_def, LinearMap.isHomogeneous_def]
  refine ⟨fun hf m x hx ↦ ?_, fun hf j x hx ↦ ?_⟩
  · have hx' : x ∈ extendByZero 𝒜 (m : ℤ) := by
      rw [extendByZero_natCast]
      exact hx
    have hm := hf (m : ℤ) x hx'
    rwa [← Nat.cast_add, extendByZero_natCast] at hm
  · rcases lt_or_ge j 0 with hj | hj
    · rw [extendByZero_of_neg 𝒜 hj, Submodule.mem_bot] at hx
      simp [hx]
    · lift j to ℕ using hj
      rw [extendByZero_natCast] at hx
      rw [← Nat.cast_add, extendByZero_natCast]
      exact hf j x hx

/-- The extension by zero of an `ℕ`-graded family is supported in `[0, 2n]` if and only if the
original family vanishes above `2n`. -/
theorem extendByZero_eq_bot_of_lt_zero_or_gt_iff {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] (𝒱 : ℕ → Submodule R V) (n : ℕ) :
    (∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → extendByZero 𝒱 j = ⊥) ↔
      ∀ j : ℕ, 2 * n < j → 𝒱 j = ⊥ := by
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · have := h (j : ℤ) (Or.inr (by exact_mod_cast hj))
    simpa [extendByZero_natCast] using this
  · rcases lt_or_ge j 0 with hj₀ | hj₀
    · exact extendByZero_of_neg 𝒱 hj₀
    · lift j to ℕ using hj₀
      have hgt : 2 * n < j := by
        rcases hj with hneg | hgt
        · exact absurd (Nat.cast_nonneg j) (not_le_of_gt hneg)
        · exact_mod_cast hgt
      rw [extendByZero_natCast]
      exact h j hgt

/-- The hard-Lefschetz bijectivity condition transports equivalently through `extendByZero`. -/
theorem bijOn_pow_extendByZero_iff {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (𝒱 : ℕ → Submodule R V) (lam : V →ₗ[R] V) (n : ℕ) :
    (∀ r : ℕ, r ≤ n →
        Set.BijOn (lam ^ r) (extendByZero 𝒱 ((n : ℤ) - r) : Submodule R V)
          (extendByZero 𝒱 ((n : ℤ) + r) : Submodule R V)) ↔
      ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 (n - r)) (𝒱 (n + r)) := by
  refine forall₂_congr fun r hr ↦ ?_
  have hsub : (n : ℤ) - r = ((n - r : ℕ) : ℤ) := by omega
  have hadd : (n : ℤ) + r = ((n + r : ℕ) : ℤ) := by push_cast; ring
  rw [hsub, hadd, extendByZero_natCast, extendByZero_natCast]

/-- Graded complementarity-vanishing for a bilinear form transports equivalently through
`extendByZero`. -/
theorem forall_mem_extendByZero_eq_zero_of_add_ne_iff {R V : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] (𝒱 : ℕ → Submodule R V) (B : LinearMap.BilinForm R V)
    (n : ℕ) :
    (∀ a b : ℤ, a + b ≠ 2 * (n : ℤ) →
        ∀ x ∈ extendByZero 𝒱 a, ∀ y ∈ extendByZero 𝒱 b, B x y = 0) ↔
      ∀ a b : ℕ, a + b ≠ 2 * n → ∀ x ∈ 𝒱 a, ∀ y ∈ 𝒱 b, B x y = 0 := by
  refine ⟨fun h a b hab x hx y hy ↦ ?_, fun h a b hab x hx y hy ↦ ?_⟩
  · refine h a b (by exact_mod_cast hab) x ?_ y ?_
    · rwa [extendByZero_natCast]
    · rwa [extendByZero_natCast]
  · rcases lt_or_ge a 0 with ha | ha
    · rw [extendByZero_of_neg 𝒱 ha, Submodule.mem_bot] at hx
      simp [hx]
    rcases lt_or_ge b 0 with hb | hb
    · rw [extendByZero_of_neg 𝒱 hb, Submodule.mem_bot] at hy
      simp [hy]
    lift a to ℕ using ha
    lift b to ℕ using hb
    rw [extendByZero_natCast] at hx hy
    exact h a b (by exact_mod_cast hab) x hx y hy

/-- Graded symmetry with `Int.negOnePow` for a bilinear form transports equivalently through
`extendByZero`. -/
theorem forall_mem_extendByZero_negOnePow_symm_iff {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (𝒱 : ℕ → Submodule R V) (B : LinearMap.BilinForm R V) :
    (∀ a : ℤ, ∀ x ∈ extendByZero 𝒱 a, ∀ y : V,
        B y x = ((a.negOnePow : ℤ) : R) * B x y) ↔
      ∀ a : ℕ, ∀ x ∈ 𝒱 a, ∀ y : V, B y x = (((a : ℤ).negOnePow : ℤ) : R) * B x y := by
  refine ⟨fun h a x hx y ↦ ?_, fun h a x hx y ↦ ?_⟩
  · refine h a x ?_ y
    rwa [extendByZero_natCast]
  · rcases lt_or_ge a 0 with ha | ha
    · rw [extendByZero_of_neg 𝒱 ha, Submodule.mem_bot] at hx
      simp [hx]
    · lift a to ℕ using ha
      rw [extendByZero_natCast] at hx
      exact h a x hx y

/-- Graded symmetry with `(-1 : K) ^ a` for a bilinear form over a field transports equivalently
through `extendByZero`. -/
theorem forall_mem_extendByZero_gradedSymm_iff {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (𝒱 : ℕ → Submodule K V) (B : LinearMap.BilinForm K V) :
    (∀ a : ℤ, ∀ x ∈ extendByZero 𝒱 a, ∀ y : V, B y x = (-1 : K) ^ a * B x y) ↔
      ∀ a : ℕ, ∀ x ∈ 𝒱 a, ∀ y : V, B y x = (-1 : K) ^ a * B x y := by
  refine ⟨fun h a x hx y ↦ ?_, fun h a x hx y ↦ ?_⟩
  · have hx' : x ∈ extendByZero 𝒱 (a : ℤ) := by rwa [extendByZero_natCast]
    simpa using h a x hx' y
  · rcases lt_or_ge a 0 with ha | ha
    · rw [extendByZero_of_neg 𝒱 ha, Submodule.mem_bot] at hx
      simp [hx]
    · lift a to ℕ using ha
      rw [extendByZero_natCast] at hx
      simpa using h a x hx y

end Graded

section NaturalGrading

open Graded

/-- On an `ℕ`-indexed grading extended by zero, `primitivePiece (extendByZero 𝒱) lam n r` agrees
with `𝒱 (n - r) ⊓ ker (lam ^ (r + 1))` for every `r ≤ n`. -/
@[simp]
theorem primitivePiece_extendByZero {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (𝒱 : ℕ → Submodule R V) (lam : V →ₗ[R] V) {n r : ℕ} (hr : r ≤ n) :
    primitivePiece (extendByZero 𝒱) lam n r = 𝒱 (n - r) ⊓ LinearMap.ker (lam ^ (r + 1)) := by
  have hsub : (n : ℤ) - r = ((n - r : ℕ) : ℤ) := by omega
  rw [primitivePiece_def, hsub, extendByZero_natCast]

/-- For `0 ≤ j ≤ n`, the degree-`j` primitive space `𝒱 j ⊓ ker (lam ^ (n - j + 1))` of an
`ℕ`-indexed grading equals `primitivePiece (extendByZero 𝒱) lam n (n - j)`. -/
theorem primitivePiece_extendByZero_sub {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (𝒱 : ℕ → Submodule R V) (lam : V →ₗ[R] V) {n j : ℕ} (hj : j ≤ n) :
    primitivePiece (extendByZero 𝒱) lam n (n - j) =
      𝒱 j ⊓ LinearMap.ker (lam ^ (n - j + 1)) := by
  simp [Nat.sub_sub_self hj, Nat.sub_le n j]

/-- **Primitive decomposition for an `ℕ`-indexed grading.** Transports
`TauCeti.lefschetzDecomposition` through `TauCeti.Graded.extendByZero`. -/
theorem lefschetzDecomposition_nat {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (𝒱 : ℕ → Submodule K V) (n : ℕ) (hout : ∀ j : ℕ, 2 * n < j → 𝒱 j = ⊥)
    (lam : V →ₗ[K] V) (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 (n - r)) (𝒱 (n + r)))
    (r : ℕ) (hr : r ≤ n) [FiniteDimensional K ↥(𝒱 (n - r))] :
    iSupIndep (fun k : ℕ ↦
        (primitivePiece (extendByZero 𝒱) lam n (r + 2 * k)).map (lam ^ k)) ∧
      (⨆ k : ℕ, (primitivePiece (extendByZero 𝒱) lam n (r + 2 * k)).map (lam ^ k)) = 𝒱 (n - r) ∧
      iSupIndep (fun k : ℕ ↦
        (primitivePiece (extendByZero 𝒱) lam n (r + 2 * k)).map (lam ^ (r + k))) ∧
      (⨆ k : ℕ, (primitivePiece (extendByZero 𝒱) lam n (r + 2 * k)).map (lam ^ (r + k))) =
        𝒱 (n + r) ∧
      (∀ k : ℕ, Set.InjOn (lam ^ k) (primitivePiece (extendByZero 𝒱) lam n (r + 2 * k)) ∧
        Set.InjOn (lam ^ (r + k)) (primitivePiece (extendByZero 𝒱) lam n (r + 2 * k))) ∧
      (finrank K ↥(𝒱 (n - r) ⊓ LinearMap.ker (lam ^ (r + 1))) : ℤ) =
        (finrank K ↥(𝒱 (n - r)) : ℤ) -
          if r + 2 ≤ n then (finrank K ↥(𝒱 (n - (r + 2))) : ℤ) else 0 := by
  have hout' := (extendByZero_eq_bot_of_lt_zero_or_gt_iff 𝒱 n).mpr hout
  have hlam' : lam.IsHomogeneous (extendByZero 𝒱) (extendByZero 𝒱) (2 : ℕ) :=
    (isHomogeneous_extendByZero_iff lam 𝒱 𝒱 2).mpr hlam
  have hHL' := (bijOn_pow_extendByZero_iff 𝒱 lam n).mpr hHL
  have hsub : ((n : ℤ) - r) = ((n - r : ℕ) : ℤ) := by omega
  have hadd : ((n : ℤ) + r) = ((n + r : ℕ) : ℤ) := by push_cast; ring
  have : FiniteDimensional K ↥(extendByZero 𝒱 ((n : ℤ) - r)) := by
    rwa [hsub, extendByZero_natCast]
  have h := lefschetzDecomposition (extendByZero 𝒱) n hout' lam hlam' hHL' r hr
  rw [hsub, hadd, extendByZero_natCast, extendByZero_natCast,
    primitivePiece_extendByZero 𝒱 lam hr] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rw [h6]
  by_cases hr2 : r + 2 ≤ n
  · simp only [hr2, ↓reduceIte]
    rw [show ((n - r : ℕ) : ℤ) - 2 = ((n - (r + 2) : ℕ) : ℤ) by omega, extendByZero_natCast]
  · simp only [hr2, ↓reduceIte]
    rw [extendByZero_of_neg 𝒱 (by omega : ((n - r : ℕ) : ℤ) - 2 < 0), finrank_bot, Nat.cast_zero]

/-- **Lefschetz pairings for an `ℕ`-indexed grading.** Transports `TauCeti.lefschetzPairings`
through `TauCeti.Graded.extendByZero`. -/
theorem lefschetzPairings_nat {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (𝒱 : ℕ → Submodule K V) (h𝒱top : ⨆ j : ℕ, 𝒱 j = ⊤) (n : ℕ)
    (hout : ∀ j : ℕ, 2 * n < j → 𝒱 j = ⊥) (lam : V →ₗ[K] V) (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 (n - r)) (𝒱 (n + r)))
    (B : LinearMap.BilinForm K V) (hadj : ∀ x y, B (lam x) y = B x (lam y))
    (r : ℕ) (hr : r ≤ n) :
    (B.Nondegenerate →
      (∀ a b : ℕ, a + b ≠ 2 * n → ∀ x ∈ 𝒱 a, ∀ y ∈ 𝒱 b, B x y = 0) →
      ((B.comp (lam ^ r) LinearMap.id).restrict (𝒱 (n - r))).Nondegenerate ∧
        ((B.comp (lam ^ r) LinearMap.id).restrict
          (𝒱 (n - r) ⊓ LinearMap.ker (lam ^ (r + 1)))).Nondegenerate) ∧
      (∀ k l : ℕ, k ≠ l →
        ∀ x ∈ (primitivePiece (extendByZero 𝒱) lam n (r + 2 * k)).map (lam ^ k),
        ∀ y ∈ (primitivePiece (extendByZero 𝒱) lam n (r + 2 * l)).map (lam ^ l),
          B ((lam ^ r) x) y = 0) ∧
      ((∀ a : ℕ, ∀ x ∈ 𝒱 a, ∀ y : V, B y x = (-1 : K) ^ a * B x y) →
        ∀ x ∈ 𝒱 (n - r), ∀ y ∈ 𝒱 (n - r),
          B ((lam ^ r) y) x = (-1 : K) ^ (n - r) * B ((lam ^ r) x) y) := by
  have h𝒱top' : (⨆ j : ℤ, extendByZero 𝒱 j) = ⊤ := by simp [h𝒱top]
  have hout' := (extendByZero_eq_bot_of_lt_zero_or_gt_iff 𝒱 n).mpr hout
  have hlam' : lam.IsHomogeneous (extendByZero 𝒱) (extendByZero 𝒱) (2 : ℕ) :=
    (isHomogeneous_extendByZero_iff lam 𝒱 𝒱 2).mpr hlam
  have hHL' := (bijOn_pow_extendByZero_iff 𝒱 lam n).mpr hHL
  have h := lefschetzPairings (extendByZero 𝒱) h𝒱top' n hout' lam hlam' hHL' B hadj r hr
  have hsub : ((n : ℤ) - r) = ((n - r : ℕ) : ℤ) := by omega
  refine ⟨fun hB hgrad ↦ ?_, h.2.1, fun hsymm x hx y hy ↦ ?_⟩
  · have hgrad' := (forall_mem_extendByZero_eq_zero_of_add_ne_iff 𝒱 B n).mpr hgrad
    have res := h.1 hB hgrad'
    rw [hsub, extendByZero_natCast] at res
    rwa [primitivePiece_extendByZero 𝒱 lam hr] at res
  · have hsymm' := (forall_mem_extendByZero_gradedSymm_iff 𝒱 B).mpr hsymm
    have hx' : x ∈ extendByZero 𝒱 ((n : ℤ) - r) := by rwa [hsub, extendByZero_natCast]
    have hy' : y ∈ extendByZero 𝒱 ((n : ℤ) - r) := by rwa [hsub, extendByZero_natCast]
    have res := h.2.2 hsymm' x hx' y hy'
    rwa [hsub, zpow_natCast] at res

end NaturalGrading

end TauCeti
