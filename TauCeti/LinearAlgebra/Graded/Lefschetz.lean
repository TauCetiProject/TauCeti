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
import Mathlib.Algebra.Field.NegOnePow
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair
import TauCeti.LinearAlgebra.Submodule.Independent
import TauCeti.Order.SupIndep

/-!
# Primitive decomposition and pairings for a graded hard-Lefschetz operator

Let `𝒱 : ℤ → Submodule R V` be a `ℤ`-graded family of submodules supported in degrees `0 ≤ j ≤ 2 n`
and let `lam : V →ₗ[R] V` be a degree-`2` homogeneous endomorphism satisfying the hard-Lefschetz
bijectivity condition: `lam ^ r` maps `𝒱 (n - r)` bijectively onto `𝒱 (n + r)` for all
`0 ≤ r ≤ n`. Over an arbitrary ring `R`, the *primitive part* in degree `n - r` is

`primitivePart 𝒱 lam n r = 𝒱 (n - r) ⊓ ker (lam ^ (r + 1))`.

Without any characteristic-zero, semisimplicity, or ambient direct-sum assumption, each graded piece
`𝒱 (n - r)` splits into `primitivePart 𝒱 lam n r` and the image of `𝒱 (n - r - 2)` under `lam`,
yielding the two independent primitive decompositions

* `𝒱 (n - r) = ⨁_{k ≥ 0} (lam ^ k)(primitivePart 𝒱 lam n (r + 2 * k))`,
* `𝒱 (n + r) = ⨁_{k ≥ 0} (lam ^ (r + k))(primitivePart 𝒱 lam n (r + 2 * k))`,

on which the primitive maps `lam ^ k` and `lam ^ (r + k)` are injective, and giving the dimension
formula `dim P^{n - r} = dim V^{n - r} - dim V^{n - r - 2}` over any division ring once `𝒱 (n - r)`
is finite-dimensional.

For any `lam`-adjoint bilinear form `B` on `V`, the Lefschetz pairing `ψ_r(x, y) = B (lam ^ r x) y`
makes the primitive decomposition of `𝒱 (n - r)` pairwise orthogonal and inherits the graded
symmetry `(-1) ^ (n - r)` of `B`. When `𝒱` spans `V` (`⨆ j, 𝒱 j = ⊤`), `B` is nondegenerate, and
`B (𝒱 a, 𝒱 b) = 0` for `a + b ≠ 2 n`, the pairing `ψ_r` is nondegenerate on `𝒱 (n - r)` and on
`primitivePart 𝒱 lam n r`.

Every `ℕ`-indexed grading `𝒱_nat` enters this integer-indexed API via
`TauCeti.Graded.extendByZero` (`TauCeti.LinearAlgebra.Graded.ExtendByZero`), which preserves
internal direct sums, homogeneity of degree `2`, support in `[0, 2n]`, and identifies
`primitivePart (extendByZero 𝒱_nat) lam n r` with `𝒱_nat (n - r) ⊓ ker (lam ^ (r + 1))` for
`0 ≤ r ≤ n`.

## Main definitions

* `TauCeti.primitivePart`: the primitive submodule `𝒱 (n - r) ⊓ ker (lam ^ (r + 1))`.

## Main results

* `TauCeti.lefschetz_disjoint_primitivePart_map`, `TauCeti.lefschetz_sup_primitivePart_map`:
  one-step complementary splitting `𝒱 (n - r) = primitivePart 𝒱 lam n r ⊕ lam (𝒱 (n - r - 2))`.
* `TauCeti.lefschetz_iSupIndep_lower`, `TauCeti.lefschetz_iSup_lower`,
  `TauCeti.lefschetz_iSupIndep_upper`, `TauCeti.lefschetz_iSup_upper`,
  `TauCeti.lefschetz_injOn_pow_of_le`, `TauCeti.lefschetz_finrank_primitivePart`:
  the individual components of the primitive decomposition, injectivity, and dimension formula.
* `TauCeti.lefschetz_decomposition`: the combined primitive decomposition and dimension formula.
* `TauCeti.lefschetz_primitivePart_orthogonal`, `TauCeti.lefschetz_pairing_negOnePow_symm`,
  `TauCeti.lefschetz_nondegenerate_grade`, `TauCeti.lefschetz_nondegenerate_primitivePart`,
  `TauCeti.lefschetz_pairings`: orthogonality, graded symmetry, and nondegeneracy of the
  Lefschetz pairings `ψ_r(x, y) = B (lam ^ r x) y`.
* `TauCeti.bijOn_pow_extendByZero_iff`,
  `TauCeti.forall_mem_extendByZero_eq_zero_of_add_ne_iff`,
  `TauCeti.forall_mem_extendByZero_negOnePow_symm_iff`, `TauCeti.primitivePart_extendByZero`,
  `TauCeti.lefschetz_decomposition_nat`, `TauCeti.lefschetz_pairings_nat`: transport to an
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

section PrimitivePart

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- The **primitive submodule** in degree `n - r` for an endomorphism `lam` of degree `2`:
the intersection of the graded piece `𝒱 (n - r)` with `ker (lam ^ (r + 1))`. -/
def primitivePart (𝒱 : ℤ → Submodule R V) (lam : V →ₗ[R] V) (n : ℤ) (r : ℕ) :
    Submodule R V :=
  𝒱 (n - r) ⊓ LinearMap.ker (lam ^ (r + 1))

/-- Unfolds the primitive submodule definition. -/
theorem primitivePart_def (𝒱 : ℤ → Submodule R V) (lam : V →ₗ[R] V) (n : ℤ) (r : ℕ) :
    primitivePart 𝒱 lam n r = 𝒱 (n - r) ⊓ LinearMap.ker (lam ^ (r + 1)) :=
  (rfl)

/-- An element belongs to the primitive part in degree `n - r` if and only if it belongs to
`𝒱 (n - r)` and is killed by `lam ^ (r + 1)`. -/
@[simp]
theorem mem_primitivePart {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V} {n : ℤ} {r : ℕ} {x : V} :
    x ∈ primitivePart 𝒱 lam n r ↔ x ∈ 𝒱 (n - r) ∧ (lam ^ (r + 1)) x = 0 := by
  simp [primitivePart_def, LinearMap.mem_ker]

/-- Every primitive part is contained in its ambient graded piece. -/
theorem primitivePart_le (𝒱 : ℤ → Submodule R V) (lam : V →ₗ[R] V) (n : ℤ) (r : ℕ) :
    primitivePart 𝒱 lam n r ≤ 𝒱 (n - r) :=
  inf_le_left

/-- Every primitive part is contained in `ker (lam ^ (r + 1))`. -/
theorem primitivePart_le_ker (𝒱 : ℤ → Submodule R V) (lam : V →ₗ[R] V) (n : ℤ) (r : ℕ) :
    primitivePart 𝒱 lam n r ≤ LinearMap.ker (lam ^ (r + 1)) :=
  inf_le_right

/-- If the graded piece `𝒱 (n - r)` vanishes, then so does `primitivePart 𝒱 lam n r`. -/
theorem primitivePart_eq_bot_of_eq_bot {𝒱 : ℤ → Submodule R V} (lam : V →ₗ[R] V) {n : ℤ}
    {r : ℕ} (h : 𝒱 (n - r) = ⊥) : primitivePart 𝒱 lam n r = ⊥ := by
  simp [primitivePart_def, h]

/-- Any power of `lam` of exponent at least `r + 1` annihilates `primitivePart 𝒱 lam n r`. -/
theorem map_pow_primitivePart_eq_bot {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V} {n : ℤ}
    {r s : ℕ} (hrs : r + 1 ≤ s) :
    (primitivePart 𝒱 lam n r).map (lam ^ s) = ⊥ := by
  rw [eq_bot_iff, Submodule.map_le_iff_le_comap]
  intro x hx
  rw [Submodule.mem_comap, Submodule.mem_bot, ← Nat.sub_add_cancel hrs, pow_add, mul_apply_eq_comp,
    (mem_primitivePart.mp hx).2, map_zero]

/-- If `lam` is homogeneous of degree `2`, then `lam ^ s` maps `primitivePart 𝒱 lam n r` into
`𝒱 (n - r + 2 * s)`. -/
theorem map_pow_primitivePart_le {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2) (n : ℤ) (r s : ℕ) :
    (primitivePart 𝒱 lam n r).map (lam ^ s) ≤ 𝒱 (n - r + 2 * s) := by
  refine Submodule.map_le_iff_le_comap.mpr fun x hx ↦ ?_
  rw [Submodule.mem_comap]
  have hpow := (hlam.pow s).map_mem (primitivePart_le 𝒱 lam n r hx)
  simpa only [nsmul_eq_mul, mul_comm (s : ℤ) 2] using hpow

/-- If `lam` is homogeneous of degree `2`, then `(lam ^ k)(primitivePart 𝒱 lam n (r + 2 * k))`
lies in `𝒱 (n - r)`. -/
theorem map_pow_primitivePart_add_two_mul_le {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2) (n : ℤ) (r k : ℕ) :
    (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ k) ≤ 𝒱 (n - r) := by
  have h := map_pow_primitivePart_le hlam n (r + 2 * k) k
  rwa [show n - ((r + 2 * k : ℕ) : ℤ) + 2 * (k : ℤ) = n - r by push_cast; ring] at h

/-- If `lam` is homogeneous of degree `2`, then
`(lam ^ (r + k))(primitivePart 𝒱 lam n (r + 2 * k))` lies in `𝒱 (n + r)`. -/
theorem map_pow_add_primitivePart_add_two_mul_le {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2) (n : ℤ) (r k : ℕ) :
    (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ (r + k)) ≤ 𝒱 (n + r) := by
  have h := map_pow_primitivePart_le hlam n (r + 2 * k) (r + k)
  rwa [show n - ((r + 2 * k : ℕ) : ℤ) + 2 * ((r + k : ℕ) : ℤ) = n + r by push_cast; ring] at h

end PrimitivePart

/-! ### Primitive decomposition over arbitrary rings and division rings -/

section Decomposition

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- Extending the hard-Lefschetz bijection by two steps: for every `r : ℕ`, `lam ^ (r + 2)` maps
`𝒱 (n - r - 2)` bijectively onto `𝒱 (n + r + 2)` (both pieces vanish when `n < r + 2`). -/
theorem lefschetz_bijOn_add_two {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (r : ℕ) :
    Set.BijOn (lam ^ (r + 2)) (𝒱 ((n : ℤ) - r - 2)) (𝒱 ((n : ℤ) + r + 2)) := by
  have hsub : (n : ℤ) - r - 2 = (n : ℤ) - (r + 2 : ℕ) := by push_cast; ring
  have hadd : (n : ℤ) + r + 2 = (n : ℤ) + (r + 2 : ℕ) := by push_cast; ring
  rw [hsub, hadd]
  by_cases hr2 : r + 2 ≤ n
  · exact hHL (r + 2) hr2
  · have hbot₁ : 𝒱 ((n : ℤ) - (r + 2 : ℕ)) = ⊥ := hout _ (Or.inl (by omega))
    have hbot₂ : 𝒱 ((n : ℤ) + (r + 2 : ℕ)) = ⊥ := hout _ (Or.inr (by omega))
    rw [hbot₁, hbot₂, Submodule.bot_coe, Set.bijOn_singleton, map_zero]

/-- For every `r : ℕ`, `lam` is injective on `𝒱 (n - r - 2)`. -/
theorem lefschetz_injOn_sub_two {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (r : ℕ) : Set.InjOn lam (𝒱 ((n : ℤ) - r - 2)) := by
  have hinj : Set.InjOn (⇑(lam ^ (r + 1)) ∘ ⇑lam) (𝒱 ((n : ℤ) - r - 2)) := by
    rw [← LinearMap.coe_comp, ← Module.End.mul_eq_comp, ← pow_succ]
    exact (lefschetz_bijOn_add_two hout hHL r).injOn
  exact hinj.of_comp

/-- The primitive part in degree `n - r` is disjoint from the image of `𝒱 (n - r - 2)` under
`lam`. -/
theorem lefschetz_disjoint_primitivePart_map {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (r : ℕ) :
    Disjoint (primitivePart 𝒱 lam n r) ((𝒱 ((n : ℤ) - r - 2)).map lam) := by
  rw [Submodule.disjoint_def]
  intro x hxp hxmap
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hxmap
  have hz0 : (lam ^ (r + 2)) z = (lam ^ (r + 2)) 0 := by
    rw [map_zero, pow_succ, mul_apply_eq_comp, (mem_primitivePart.mp hxp).2]
  have hz_eq := (lefschetz_bijOn_add_two hout hHL r).injOn hz (Submodule.zero_mem _) hz0
  simp [hz_eq]

/-- For every `r : ℕ`, `𝒱 (n - r)` is spanned by `primitivePart 𝒱 lam n r` and the image of
`𝒱 (n - r - 2)` under `lam`. -/
theorem lefschetz_sup_primitivePart_map {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (r : ℕ) :
    primitivePart 𝒱 lam n r ⊔ (𝒱 ((n : ℤ) - r - 2)).map lam = 𝒱 ((n : ℤ) - r) := by
  refine le_antisymm (sup_le (primitivePart_le 𝒱 lam n r) ?_) fun x hx ↦ ?_
  · refine Submodule.map_le_iff_le_comap.mpr fun z hz ↦ ?_
    simpa [show (n : ℤ) - r - 2 + 2 = n - r by ring] using hlam.map_mem hz
  · have hpow : (lam ^ (r + 1)) x ∈ 𝒱 ((n : ℤ) + r + 2) := by
      have hm := (hlam.pow (r + 1)).map_mem hx
      simpa only [nsmul_eq_mul, show (n : ℤ) - r + (r + 1 : ℕ) * 2 = n + r + 2 by push_cast; ring]
        using hm
    obtain ⟨z, hz, hzx⟩ := (lefschetz_bijOn_add_two hout hHL r).surjOn hpow
    have hlamz : lam z ∈ 𝒱 ((n : ℤ) - r) := by
      simpa [show (n : ℤ) - r - 2 + 2 = n - r by ring] using hlam.map_mem hz
    have hprim : x - lam z ∈ primitivePart 𝒱 lam n r := by
      rw [mem_primitivePart]
      refine ⟨(𝒱 ((n : ℤ) - r)).sub_mem hx hlamz, ?_⟩
      rw [map_sub, ← mul_apply_eq_comp, ← pow_succ, hzx, sub_self]
    rw [← sub_add_cancel x (lam z)]
    exact Submodule.add_mem_sup hprim (Submodule.mem_map_of_mem hz)

/-- Any power `lam ^ m` with `m ≤ r + 2 * k` is injective on
`primitivePart 𝒱 lam n (r + 2 * k)`. -/
theorem lefschetz_injOn_pow_of_le {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    {r k m : ℕ} (hm : m ≤ r + 2 * k) :
    Set.InjOn (lam ^ m) (primitivePart 𝒱 lam n (r + 2 * k)) := by
  by_cases hle : r + 2 * k ≤ n
  · have hinj : Set.InjOn (⇑(lam ^ (r + 2 * k - m)) ∘ ⇑(lam ^ m))
        (primitivePart 𝒱 lam n (r + 2 * k)) := by
      rw [← LinearMap.coe_comp, ← Module.End.mul_eq_comp, ← pow_add, Nat.sub_add_cancel hm]
      exact (hHL (r + 2 * k) hle).injOn.mono (primitivePart_le 𝒱 lam n (r + 2 * k))
    exact hinj.of_comp
  · have hbot : primitivePart 𝒱 lam n (r + 2 * k) = ⊥ :=
      primitivePart_eq_bot_of_eq_bot lam (hout _ (Or.inl (by omega)))
    rw [hbot, Submodule.bot_coe]
    exact Set.injOn_singleton _ _

private theorem map_pow_primitivePart_map_pow (𝒱 : ℤ → Submodule R V) (lam : V →ₗ[R] V)
    (n : ℤ) (m a b : ℕ) :
    ((primitivePart 𝒱 lam n m).map (lam ^ b)).map (lam ^ a) =
      (primitivePart 𝒱 lam n m).map (lam ^ (a + b)) := by
  rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← pow_add]

private theorem lefschetz_iSupIndep_and_iSup_step {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (r : ℕ)
    (hind_next : iSupIndep (fun k : ℕ ↦ (primitivePart 𝒱 lam n (r + 2 + 2 * k)).map (lam ^ k)))
    (hsup_next :
      (⨆ k : ℕ, (primitivePart 𝒱 lam n (r + 2 + 2 * k)).map (lam ^ k)) =
        𝒱 ((n : ℤ) - (r + 2 : ℕ))) :
    iSupIndep (fun k : ℕ ↦ (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ k)) ∧
      (⨆ k : ℕ, (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ k)) = 𝒱 ((n : ℤ) - r) := by
  have hsub_eq : (n : ℤ) - r - 2 = (n : ℤ) - (r + 2 : ℕ) := by push_cast; ring
  have hmap_shift (k : ℕ) :
      ((primitivePart 𝒱 lam n (r + 2 + 2 * k)).map (lam ^ k)).map lam =
        (primitivePart 𝒱 lam n (r + 2 * (k + 1))).map (lam ^ (k + 1)) := by
    rw [show r + 2 + 2 * k = r + 2 * (k + 1) by ring]
    simpa [pow_one, add_comm 1 k] using map_pow_primitivePart_map_pow 𝒱 lam n (r + 2 * (k + 1)) 1 k
  have hmap_sup : (⨆ k : ℕ, (primitivePart 𝒱 lam n (r + 2 * (k + 1))).map (lam ^ (k + 1))) =
      (𝒱 ((n : ℤ) - r - 2)).map lam := by
    simp_rw [← hmap_shift, ← Submodule.map_iSup, hsup_next, ← hsub_eq]
  have hmap_ind :
      iSupIndep (fun k : ℕ ↦ (primitivePart 𝒱 lam n (r + 2 * (k + 1))).map (lam ^ (k + 1))) := by
    simp_rw [← hmap_shift]
    refine hind_next.map_of_ker_inf_iSup_le lam ?_
    rintro x ⟨hxker, hxsup⟩
    rw [hsup_next, ← hsub_eq] at hxsup
    have hx0 : x = 0 :=
      (lefschetz_injOn_sub_two hout hHL r) hxsup (Submodule.zero_mem _) (by simpa using hxker)
    simp [hx0]
  have h0 : (primitivePart 𝒱 lam n (r + 2 * 0)).map (lam ^ 0) = primitivePart 𝒱 lam n r := by
    rw [mul_zero, add_zero, pow_zero, Module.End.one_eq_id, Submodule.map_id]
  refine ⟨iSupIndep_of_disjoint_iSup_succ
    (by rw [h0, hmap_sup]; exact lefschetz_disjoint_primitivePart_map hout hHL r) hmap_ind, ?_⟩
  rw [← sup_iSup_nat_succ, h0, hmap_sup, lefschetz_sup_primitivePart_map hout hlam hHL r]

private theorem lefschetz_iSupIndep_and_iSup_lower {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (r : ℕ) :
    iSupIndep (fun k : ℕ ↦ (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ k)) ∧
      (⨆ k : ℕ, (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ k)) = 𝒱 ((n : ℤ) - r) := by
  suffices h : ∀ d r : ℕ, n + 1 - r ≤ d →
      iSupIndep (fun k : ℕ ↦ (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ k)) ∧
        (⨆ k : ℕ, (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ k)) = 𝒱 ((n : ℤ) - r) from
    h (n + 1 - r) r le_rfl
  intro d
  induction d with
  | zero =>
    intro r hr
    have hlt : n < r := by omega
    have hv : 𝒱 ((n : ℤ) - r) = ⊥ := hout _ (Or.inl (by omega))
    have hpiece : ∀ k : ℕ, primitivePart 𝒱 lam n (r + 2 * k) = ⊥ := fun k ↦
      primitivePart_eq_bot_of_eq_bot lam (hout _ (Or.inl (by omega)))
    simp [hpiece, hv, iSupIndep_def]
  | succ d ih =>
    intro r hdr
    by_cases hrn : r ≤ n
    · obtain ⟨hind_next, hsup_next⟩ := ih (r + 2) (by omega)
      exact lefschetz_iSupIndep_and_iSup_step hout hlam hHL r hind_next hsup_next
    · exact ih r (by omega)

/-- The primitive summands `(lam ^ k)(primitivePart 𝒱 lam n (r + 2 * k))` in `𝒱 (n - r)` are
independent. -/
theorem lefschetz_iSupIndep_lower {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (r : ℕ) :
    iSupIndep (fun k : ℕ ↦ (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ k)) :=
  (lefschetz_iSupIndep_and_iSup_lower hout hlam hHL r).1

/-- The primitive summands `(lam ^ k)(primitivePart 𝒱 lam n (r + 2 * k))` span `𝒱 (n - r)`. -/
theorem lefschetz_iSup_lower {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (r : ℕ) :
    (⨆ k : ℕ, (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ k)) = 𝒱 ((n : ℤ) - r) :=
  (lefschetz_iSupIndep_and_iSup_lower hout hlam hHL r).2

private theorem lefschetz_iSupIndep_and_iSup_upper {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (r : ℕ) :
    iSupIndep (fun k : ℕ ↦ (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ (r + k))) ∧
      (⨆ k : ℕ, (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ (r + k))) = 𝒱 ((n : ℤ) + r) := by
  simp_rw [← map_pow_primitivePart_map_pow 𝒱 lam n _ r]
  by_cases hr : r ≤ n
  · constructor
    · refine (lefschetz_iSupIndep_lower hout hlam hHL r).map_of_ker_inf_iSup_le (lam ^ r) ?_
      rintro x ⟨hxker, hxsup⟩
      rw [lefschetz_iSup_lower hout hlam hHL r] at hxsup
      have hx0 : x = 0 := (hHL r hr).injOn hxsup (Submodule.zero_mem _) (by simpa using hxker)
      simp [hx0]
    · rw [← Submodule.map_iSup, lefschetz_iSup_lower hout hlam hHL r]
      exact SetLike.coe_injective (by rw [Submodule.map_coe, (hHL r hr).image_eq])
  · have hbot : 𝒱 ((n : ℤ) + r) = ⊥ := hout _ (Or.inr (by omega))
    have hpiece : ∀ k : ℕ, primitivePart 𝒱 lam n (r + 2 * k) = ⊥ := fun k ↦
      primitivePart_eq_bot_of_eq_bot lam (hout _ (Or.inl (by omega)))
    simp [hpiece, hbot, iSupIndep_def]

/-- For every `r : ℕ`, the primitive summands `(lam ^ (r + k))(primitivePart 𝒱 lam n (r + 2 * k))`
in `𝒱 (n + r)` are independent. -/
theorem lefschetz_iSupIndep_upper {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (r : ℕ) :
    iSupIndep (fun k : ℕ ↦ (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ (r + k))) :=
  (lefschetz_iSupIndep_and_iSup_upper hout hlam hHL r).1

/-- For every `r : ℕ`, the primitive summands `(lam ^ (r + k))(primitivePart 𝒱 lam n (r + 2 * k))`
span `𝒱 (n + r)`. -/
theorem lefschetz_iSup_upper {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (r : ℕ) :
    (⨆ k : ℕ, (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ (r + k))) = 𝒱 ((n : ℤ) + r) :=
  (lefschetz_iSupIndep_and_iSup_upper hout hlam hHL r).2

end Decomposition

section Finrank

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- **Primitive dimension formula.** For every `r : ℕ`, when `𝒱 (n - r)` is finite-dimensional
over `K`, `dim P^{n - r} = dim V^{n - r} - dim V^{n - r - 2}`. -/
theorem lefschetz_finrank_primitivePart {𝒱 : ℤ → Submodule K V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[K] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (r : ℕ) [FiniteDimensional K ↥(𝒱 ((n : ℤ) - r))] :
    (finrank K (primitivePart 𝒱 lam n r) : ℤ) =
      finrank K (𝒱 ((n : ℤ) - r)) - finrank K (𝒱 ((n : ℤ) - r - 2)) := by
  have hdisj := lefschetz_disjoint_primitivePart_map hout hHL r
  have hsup := lefschetz_sup_primitivePart_map hout hlam hHL r
  have hinj : Function.Injective (lam.domRestrict (𝒱 ((n : ℤ) - r - 2))) :=
    fun x y hxy ↦ Subtype.ext ((lefschetz_injOn_sub_two hout hHL r) x.property y.property hxy)
  have : FiniteDimensional K ↥(primitivePart 𝒱 lam n r) :=
    Submodule.finiteDimensional_of_le (primitivePart_le _ _ _ _)
  have : FiniteDimensional K ↥((𝒱 ((n : ℤ) - r - 2)).map lam) :=
    Submodule.finiteDimensional_of_le (hsup ▸ le_sup_right)
  have : FiniteDimensional K ↥(LinearMap.range (lam.domRestrict (𝒱 ((n : ℤ) - r - 2)))) := by
    rwa [LinearMap.range_domRestrict]
  have : FiniteDimensional K ↥(𝒱 ((n : ℤ) - r - 2)) :=
    (LinearEquiv.ofInjective _ hinj).symm.finiteDimensional
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (primitivePart 𝒱 lam n r) ((𝒱 ((n : ℤ) - r - 2)).map lam)
  rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, ← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj hinj] at hsum
  omega

/-- **Primitive decomposition for a graded hard-Lefschetz operator.** For every `r : ℕ`:
the primitive parts `(lam ^ k)(P^{n - r - 2k})` decompose `𝒱 (n - r)` as an internal direct sum,
`(lam ^ (r + k))(P^{n - r - 2k})` decompose `𝒱 (n + r)`, the maps `lam ^ k` and `lam ^ (r + k)`
are injective on `P^{n - r - 2k}`, and `dim P^{n - r} = dim V^{n - r} - dim V^{n - r - 2}`. -/
theorem lefschetz_decomposition (𝒱 : ℤ → Submodule K V)
    (n : ℕ) (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) (lam : V →ₗ[K] V)
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (r : ℕ) [FiniteDimensional K ↥(𝒱 ((n : ℤ) - r))] :
    iSupIndep (fun k : ℕ ↦ (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ k)) ∧
      (⨆ k : ℕ, (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ k)) = 𝒱 ((n : ℤ) - r) ∧
      iSupIndep (fun k : ℕ ↦ (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ (r + k))) ∧
      (⨆ k : ℕ, (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ (r + k))) = 𝒱 ((n : ℤ) + r) ∧
      (∀ k : ℕ, Set.InjOn (lam ^ k) (primitivePart 𝒱 lam n (r + 2 * k)) ∧
        Set.InjOn (lam ^ (r + k)) (primitivePart 𝒱 lam n (r + 2 * k))) ∧
      (finrank K (primitivePart 𝒱 lam n r) : ℤ) =
        finrank K (𝒱 ((n : ℤ) - r)) - finrank K (𝒱 ((n : ℤ) - r - 2)) :=
  ⟨lefschetz_iSupIndep_lower hout hlam hHL r, lefschetz_iSup_lower hout hlam hHL r,
    lefschetz_iSupIndep_upper hout hlam hHL r, lefschetz_iSup_upper hout hlam hHL r,
    fun k ↦ ⟨lefschetz_injOn_pow_of_le hout hHL (by omega),
      lefschetz_injOn_pow_of_le hout hHL (by omega)⟩,
    lefschetz_finrank_primitivePart hout hlam hHL r⟩

end Finrank

/-! ### Lefschetz pairings -/

section Pairings

/-- **Orthogonality of primitive summands.** For any `lam`-adjoint bilinear form `B`, distinct
primitive summands `(lam ^ k)(P^{n - r - 2k})` and `(lam ^ l)(P^{n - r - 2l})` (`k ≠ l`) are
orthogonal with respect to `ψ_r(x, y) = B (lam ^ r x) y`. -/
theorem lefschetz_primitivePart_orthogonal {R V : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V} (B : LinearMap.BilinForm R V)
    (hadj : LinearMap.IsAdjointPair B B lam lam) {n : ℤ} {r k l : ℕ} (hkl : k ≠ l)
    {x y : V} (hx : x ∈ (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ k))
    (hy : y ∈ (primitivePart 𝒱 lam n (r + 2 * l)).map (lam ^ l)) :
    B ((lam ^ r) x) y = 0 := by
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hy
  rw [← mul_apply_eq_comp, ← pow_add, (hadj.pow _), ← mul_apply_eq_comp, ← pow_add]
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · have hexp : r + 2 * k + 1 ≤ r + k + l := by omega
    rw [← (hadj.pow _), ← Nat.sub_add_cancel hexp, pow_add, mul_apply_eq_comp,
      (mem_primitivePart.mp hp).2, map_zero, map_zero, LinearMap.zero_apply]
  · have hexp : r + 2 * l + 1 ≤ r + k + l := by omega
    rw [← Nat.sub_add_cancel hexp, pow_add, mul_apply_eq_comp, (mem_primitivePart.mp hq).2,
      map_zero, map_zero]

/-- **Graded symmetry of Lefschetz pairings (ring form).** If `lam` is `B`-self-adjoint and
`B y x = (n - r).negOnePow * B x y` on `𝒱 (n - r)`, then
`B (lam ^ r y) x = (n - r).negOnePow * B (lam ^ r x) y` for `x ∈ 𝒱 (n - r)`. -/
theorem lefschetz_pairing_negOnePow_symm {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V} (B : LinearMap.BilinForm R V)
    (hadj : LinearMap.IsAdjointPair B B lam lam) {n : ℤ} {r : ℕ}
    (hsymm : ∀ x ∈ 𝒱 (n - r), ∀ y : V, B y x = (((n - r).negOnePow : ℤ) : R) * B x y)
    {x : V} (hx : x ∈ 𝒱 (n - r)) (y : V) :
    B ((lam ^ r) y) x = (((n - r).negOnePow : ℤ) : R) * B ((lam ^ r) x) y := by
  rw [hsymm x hx ((lam ^ r) y), (hadj.pow r)]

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

/-- **Nondegeneracy on `primitivePart 𝒱 lam n r`.** Under the graded compatibility and
nondegeneracy hypotheses for `B` and the hard-Lefschetz hypothesis for `lam`, `ψ_r` restricts to a
nondegenerate form on `primitivePart 𝒱 lam n r`. -/
theorem lefschetz_nondegenerate_primitivePart {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {𝒱 : ℤ → Submodule R V} (h𝒱top : ⨆ j : ℤ, 𝒱 j = ⊤) {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ s : ℕ, s ≤ n → Set.BijOn (lam ^ s) (𝒱 ((n : ℤ) - s)) (𝒱 ((n : ℤ) + s)))
    {B : LinearMap.BilinForm R V} (hadj : LinearMap.IsAdjointPair B B lam lam)
    (hB : B.Nondegenerate)
    (hgrad : ∀ a b : ℤ, a + b ≠ 2 * (n : ℤ) → ∀ x ∈ 𝒱 a, ∀ y ∈ 𝒱 b, B x y = 0)
    (r : ℕ) :
    ((B.comp (lam ^ r) LinearMap.id).restrict (primitivePart 𝒱 lam n r)).Nondegenerate := by
  by_cases hr : r ≤ n
  · set ψ := B.comp (lam ^ r) LinearMap.id
    have hnondeg := lefschetz_nondegenerate_grade h𝒱top hB hgrad (hHL r hr)
    have hspan := lefschetz_iSup_lower hout hlam hHL r
    have hp0 (x : V) (hx : x ∈ primitivePart 𝒱 lam n r) :
        x ∈ (primitivePart 𝒱 lam n (r + 2 * 0)).map (lam ^ 0) := by
      simpa using hx
    constructor
    · intro ⟨x, hx⟩ hxy
      have hker : 𝒱 ((n : ℤ) - r) ≤ LinearMap.ker (ψ x) := by
        rw [← hspan]
        refine iSup_le fun k y hy ↦ ?_
        rw [LinearMap.mem_ker]
        cases k with
        | zero =>
          have hy' : y ∈ primitivePart 𝒱 lam n r := by simpa using hy
          exact hxy ⟨y, hy'⟩
        | succ k =>
          exact lefschetz_primitivePart_orthogonal B hadj (Nat.zero_ne_add_one k) (hp0 x hx) hy
      exact Subtype.ext (by
        simpa using congrArg Subtype.val
          (hnondeg.1 ⟨x, primitivePart_le _ _ _ _ hx⟩ fun ⟨y, hy⟩ ↦ hker hy))
    · intro ⟨y, hy⟩ hxy
      have hker : 𝒱 ((n : ℤ) - r) ≤ LinearMap.ker (ψ.flip y) := by
        rw [← hspan]
        refine iSup_le fun k x hx ↦ ?_
        rw [LinearMap.mem_ker, LinearMap.BilinForm.flip_apply]
        cases k with
        | zero =>
          have hx' : x ∈ primitivePart 𝒱 lam n r := by simpa using hx
          exact hxy ⟨x, hx'⟩
        | succ k =>
          exact lefschetz_primitivePart_orthogonal B hadj (Nat.add_one_ne_zero k) hx (hp0 y hy)
      exact Subtype.ext (by
        simpa using congrArg Subtype.val
          (hnondeg.2 ⟨y, primitivePart_le _ _ _ _ hy⟩ fun ⟨x, hx⟩ ↦ hker hx))
  · have hbot : primitivePart 𝒱 lam n r = ⊥ :=
      primitivePart_eq_bot_of_eq_bot lam (hout _ (Or.inl (by omega)))
    constructor <;> intro ⟨x, hx⟩ _ <;> exact Subtype.ext (by simp [hbot] at hx; simp [hx])

/-- **Lefschetz pairings `ψ_r(x, y) = B (lam ^ r x) y`.** For any `lam`-adjoint bilinear form `B`:
1. If `B` is nondegenerate and pairs `𝒱 a` only with `𝒱 (2n - a)` (with `𝒱` spanning `V`), then
   `ψ_r` is nondegenerate on `𝒱 (n - r)` and on `primitivePart 𝒱 lam n r`.
2. The primitive summands of `𝒱 (n - r)` are pairwise `ψ_r`-orthogonal.
3. If `B` has graded symmetry `(-1) ^ a` on `𝒱 a`, then `ψ_r` is `(-1) ^ (n - r)`-symmetric on
   `𝒱 (n - r)`.

Neither characteristic zero nor semisimplicity of `lam` is assumed; an internal direct-sum
decomposition `h𝒱 : DirectSum.IsInternal 𝒱` supplies `h𝒱top` through
`DirectSum.IsInternal.submodule_iSup_eq_top`. -/
theorem lefschetz_pairings {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (𝒱 : ℤ → Submodule K V) (h𝒱top : ⨆ j : ℤ, 𝒱 j = ⊤)
    (n : ℕ) (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) (lam : V →ₗ[K] V)
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (B : LinearMap.BilinForm K V)
    (hadj : LinearMap.IsAdjointPair B B lam lam) (r : ℕ) (hr : r ≤ n) :
    (B.Nondegenerate →
      (∀ a b : ℤ, a + b ≠ 2 * (n : ℤ) → ∀ x ∈ 𝒱 a, ∀ y ∈ 𝒱 b, B x y = 0) →
      ((B.comp (lam ^ r) LinearMap.id).restrict (𝒱 ((n : ℤ) - r))).Nondegenerate ∧
        ((B.comp (lam ^ r) LinearMap.id).restrict (primitivePart 𝒱 lam n r)).Nondegenerate) ∧
      (∀ k l : ℕ, k ≠ l →
        ∀ x ∈ (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ k),
        ∀ y ∈ (primitivePart 𝒱 lam n (r + 2 * l)).map (lam ^ l), B ((lam ^ r) x) y = 0) ∧
      ((∀ a : ℤ, ∀ x ∈ 𝒱 a, ∀ y : V, B y x = (-1 : K) ^ a * B x y) →
        ∀ x ∈ 𝒱 ((n : ℤ) - r), ∀ y ∈ 𝒱 ((n : ℤ) - r),
          B ((lam ^ r) y) x = (-1 : K) ^ ((n : ℤ) - r) * B ((lam ^ r) x) y) := by
  refine ⟨fun hB hgrad ↦ ⟨lefschetz_nondegenerate_grade h𝒱top hB hgrad (hHL r hr),
      lefschetz_nondegenerate_primitivePart h𝒱top hout hlam hHL hadj hB hgrad r⟩,
    fun k l hkl x hx y hy ↦ lefschetz_primitivePart_orthogonal B hadj hkl hx hy,
    fun hsymm x hx y _ ↦ ?_⟩
  have hsymm' : ∀ x' ∈ 𝒱 ((n : ℤ) - r), ∀ y : V,
      B y x' = ((((n : ℤ) - r).negOnePow : ℤ) : K) * B x' y := by
    intro x' hx' y
    simpa only [Int.cast_negOnePow] using hsymm ((n : ℤ) - r) x' hx' y
  simpa only [Int.cast_negOnePow] using lefschetz_pairing_negOnePow_symm B hadj hsymm' hx y

end Pairings

/-! ### Transport from an `ℕ`-indexed grading -/

section NaturalGrading

open Graded

/-- The `n ± r` power-bijectivity condition transports equivalently through `extendByZero`. -/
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

/-- Graded complementarity-vanishing for a bilinear map transports equivalently through
`extendByZero`. -/
theorem forall_mem_extendByZero_eq_zero_of_add_ne_iff {R V M₂ : Type*} [CommSemiring R]
    [AddCommMonoid V] [AddCommMonoid M₂] [Module R V] [Module R M₂]
    (𝒱 : ℕ → Submodule R V) (B : V →ₗ[R] V →ₗ[R] M₂) (m : ℕ) :
    (∀ a b : ℤ, a + b ≠ (m : ℤ) →
        ∀ x ∈ extendByZero 𝒱 a, ∀ y ∈ extendByZero 𝒱 b, B x y = 0) ↔
      ∀ a b : ℕ, a + b ≠ m → ∀ x ∈ 𝒱 a, ∀ y ∈ 𝒱 b, B x y = 0 := by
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

/-- On an `ℕ`-indexed grading extended by zero, `primitivePart (extendByZero 𝒱) lam n r` agrees
with `𝒱 (n - r) ⊓ ker (lam ^ (r + 1))` for every `r ≤ n`. -/
theorem primitivePart_extendByZero {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (𝒱 : ℕ → Submodule R V) (lam : V →ₗ[R] V) {n r : ℕ} (hr : r ≤ n) :
    primitivePart (extendByZero 𝒱) lam n r = 𝒱 (n - r) ⊓ LinearMap.ker (lam ^ (r + 1)) := by
  have hsub : (n : ℤ) - r = ((n - r : ℕ) : ℤ) := by omega
  rw [primitivePart_def, hsub, extendByZero_natCast]

private theorem extendByZero_lefschetz_hyps {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] {𝒱 : ℕ → Submodule R V} {n : ℕ} (hout : ∀ j : ℕ, 2 * n < j → 𝒱 j = ⊥)
    {lam : V →ₗ[R] V} (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 (n - r)) (𝒱 (n + r))) :
    (∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → extendByZero 𝒱 j = ⊥) ∧
      lam.IsHomogeneous (extendByZero 𝒱) (extendByZero 𝒱) 2 ∧
      (∀ r : ℕ, r ≤ n →
        Set.BijOn (lam ^ r) (extendByZero 𝒱 ((n : ℤ) - r) : Submodule R V)
          (extendByZero 𝒱 ((n : ℤ) + r) : Submodule R V)) :=
  ⟨by simpa [Nat.cast_mul] using (extendByZero_eq_bot_of_lt_zero_or_gt_iff 𝒱 (2 * n)).mpr hout,
    (LinearMap.isHomogeneous_extendByZero_iff lam 𝒱 𝒱 2).mpr hlam,
    (bijOn_pow_extendByZero_iff 𝒱 lam n).mpr hHL⟩

/-- **Primitive decomposition for an `ℕ`-indexed grading.** Transports
`TauCeti.lefschetz_decomposition` through `TauCeti.Graded.extendByZero`. -/
theorem lefschetz_decomposition_nat {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (𝒱 : ℕ → Submodule K V) (n : ℕ) (hout : ∀ j : ℕ, 2 * n < j → 𝒱 j = ⊥)
    (lam : V →ₗ[K] V) (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 (n - r)) (𝒱 (n + r)))
    (r : ℕ) (hr : r ≤ n) [FiniteDimensional K ↥(𝒱 (n - r))] :
    iSupIndep (fun k : ℕ ↦
        (primitivePart (extendByZero 𝒱) lam n (r + 2 * k)).map (lam ^ k)) ∧
      (⨆ k : ℕ, (primitivePart (extendByZero 𝒱) lam n (r + 2 * k)).map (lam ^ k)) = 𝒱 (n - r) ∧
      iSupIndep (fun k : ℕ ↦
        (primitivePart (extendByZero 𝒱) lam n (r + 2 * k)).map (lam ^ (r + k))) ∧
      (⨆ k : ℕ, (primitivePart (extendByZero 𝒱) lam n (r + 2 * k)).map (lam ^ (r + k))) =
        𝒱 (n + r) ∧
      (∀ k : ℕ, Set.InjOn (lam ^ k) (primitivePart (extendByZero 𝒱) lam n (r + 2 * k)) ∧
        Set.InjOn (lam ^ (r + k)) (primitivePart (extendByZero 𝒱) lam n (r + 2 * k))) ∧
      (finrank K (primitivePart (extendByZero 𝒱) lam n r) : ℤ) =
        (finrank K ↥(𝒱 (n - r)) : ℤ) -
          if r + 2 ≤ n then (finrank K ↥(𝒱 (n - (r + 2))) : ℤ) else 0 := by
  obtain ⟨hout', hlam', hHL'⟩ := extendByZero_lefschetz_hyps hout hlam hHL
  have hsub : ((n : ℤ) - r) = ((n - r : ℕ) : ℤ) := by omega
  have hadd : ((n : ℤ) + r) = ((n + r : ℕ) : ℤ) := by push_cast; ring
  have : FiniteDimensional K ↥(extendByZero 𝒱 ((n : ℤ) - r)) := by
    rwa [hsub, extendByZero_natCast]
  have h := lefschetz_decomposition (extendByZero 𝒱) n hout' lam hlam' hHL' r
  rw [hsub, hadd, extendByZero_natCast, extendByZero_natCast] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rw [h6]
  by_cases hr2 : r + 2 ≤ n
  · simp only [hr2, ↓reduceIte]
    rw [show ((n - r : ℕ) : ℤ) - 2 = ((n - (r + 2) : ℕ) : ℤ) by omega, extendByZero_natCast]
  · simp only [hr2, ↓reduceIte]
    rw [extendByZero_of_neg 𝒱 (by omega : ((n - r : ℕ) : ℤ) - 2 < 0), finrank_bot, Nat.cast_zero]

/-- **Lefschetz pairings for an `ℕ`-indexed grading.** Transports `TauCeti.lefschetz_pairings`
through `TauCeti.Graded.extendByZero`. -/
theorem lefschetz_pairings_nat {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (𝒱 : ℕ → Submodule K V) (h𝒱top : ⨆ j : ℕ, 𝒱 j = ⊤) (n : ℕ)
    (hout : ∀ j : ℕ, 2 * n < j → 𝒱 j = ⊥) (lam : V →ₗ[K] V) (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 (n - r)) (𝒱 (n + r)))
    (B : LinearMap.BilinForm K V) (hadj : LinearMap.IsAdjointPair B B lam lam)
    (r : ℕ) (hr : r ≤ n) :
    (B.Nondegenerate →
      (∀ a b : ℕ, a + b ≠ 2 * n → ∀ x ∈ 𝒱 a, ∀ y ∈ 𝒱 b, B x y = 0) →
      ((B.comp (lam ^ r) LinearMap.id).restrict (𝒱 (n - r))).Nondegenerate ∧
        ((B.comp (lam ^ r) LinearMap.id).restrict
          (primitivePart (extendByZero 𝒱) lam n r)).Nondegenerate) ∧
      (∀ k l : ℕ, k ≠ l →
        ∀ x ∈ (primitivePart (extendByZero 𝒱) lam n (r + 2 * k)).map (lam ^ k),
        ∀ y ∈ (primitivePart (extendByZero 𝒱) lam n (r + 2 * l)).map (lam ^ l),
          B ((lam ^ r) x) y = 0) ∧
      ((∀ a : ℕ, ∀ x ∈ 𝒱 a, ∀ y : V, B y x = (-1 : K) ^ a * B x y) →
        ∀ x ∈ 𝒱 (n - r), ∀ y ∈ 𝒱 (n - r),
          B ((lam ^ r) y) x = (-1 : K) ^ (n - r) * B ((lam ^ r) x) y) := by
  have h𝒱top' : (⨆ j : ℤ, extendByZero 𝒱 j) = ⊤ := by simp [h𝒱top]
  obtain ⟨hout', hlam', hHL'⟩ := extendByZero_lefschetz_hyps hout hlam hHL
  have h := lefschetz_pairings (extendByZero 𝒱) h𝒱top' n hout' lam hlam' hHL' B hadj r hr
  have hsub : ((n : ℤ) - r) = ((n - r : ℕ) : ℤ) := by omega
  refine ⟨fun hB hgrad ↦ ?_, h.2.1, fun hsymm x hx y hy ↦ ?_⟩
  · have hgrad' : ∀ a b : ℤ, a + b ≠ 2 * (n : ℤ) →
        ∀ x ∈ extendByZero 𝒱 a, ∀ y ∈ extendByZero 𝒱 b, B x y = 0 := by
      simpa [Nat.cast_mul] using
        (forall_mem_extendByZero_eq_zero_of_add_ne_iff 𝒱 B (2 * n)).mpr hgrad
    have res := h.1 hB hgrad'
    rwa [hsub, extendByZero_natCast] at res
  · have hsymm' := (forall_mem_extendByZero_negOnePow_symm_iff 𝒱 B).mpr
      (by simpa only [Int.cast_negOnePow, zpow_natCast] using hsymm)
    have hx' : x ∈ extendByZero 𝒱 ((n : ℤ) - r) := by rwa [hsub, extendByZero_natCast]
    have hy' : y ∈ extendByZero 𝒱 ((n : ℤ) - r) := by rwa [hsub, extendByZero_natCast]
    have res := h.2.2 (by simpa only [Int.cast_negOnePow] using hsymm') x hx' y hy'
    rwa [hsub, zpow_natCast] at res

end NaturalGrading

end TauCeti
