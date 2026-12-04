/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.LinearAlgebra.Graded.ExtendByZero
import TauCeti.Algebra.Module.Submodule.LinearMap
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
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

* `TauCeti.lefschetz_bijOn_pow`, `TauCeti.lefschetz_injOn_pow`: bijectivity of `lam ^ s` from
  `𝒱 (n - s)` to `𝒱 (n + s)` and injectivity of `lam ^ m` on `𝒱 (n - s)` for `m ≤ s`.
* `TauCeti.lefschetz_disjoint_primitivePart_map`, `TauCeti.lefschetz_sup_primitivePart_map`:
  one-step complementary splitting `𝒱 (n - r) = primitivePart 𝒱 lam n r ⊕ lam (𝒱 (n - r - 2))`.
* `TauCeti.lefschetz_iSupIndep_lower`, `TauCeti.lefschetz_iSup_lower`,
  `TauCeti.lefschetz_iSupIndep_upper`, `TauCeti.lefschetz_iSup_upper`,
  `TauCeti.lefschetz_finrank_primitivePart`:
  the individual components of the primitive decomposition and dimension formula.
* `TauCeti.lefschetz_decomposition`: the combined primitive decomposition and dimension formula.
* `LinearMap.BilinForm.lefschetz_primitive_summands_orthogonal`,
  `LinearMap.BilinForm.lefschetz_pairing_negOnePow_symm`,
  `TauCeti.lefschetz_nondegenerate_restrict_grade`,
  `TauCeti.lefschetz_nondegenerate_restrict_primitivePart_of_sup`,
  `TauCeti.lefschetz_nondegenerate_restrict_primitivePart`,
  `TauCeti.lefschetz_pairings`: orthogonality, graded symmetry, and nondegeneracy of the
  Lefschetz pairings `ψ_r(x, y) = B (lam ^ r x) y`.
* `TauCeti.bijOn_pow_extendByZero_iff`, `TauCeti.primitivePart_extendByZero`,
  `TauCeti.primitivePart_extendByZero_sub`, `TauCeti.primitivePart_extendByZero_eq_bot_of_lt`,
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
@[simp, grind =]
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

/-- A submodule is contained in `primitivePart 𝒱 lam n r` if and only if it is contained in
`𝒱 (n - r)` and in `ker (lam ^ (r + 1))`. -/
theorem le_primitivePart_iff {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V} {n : ℤ} {r : ℕ}
    {S : Submodule R V} :
    S ≤ primitivePart 𝒱 lam n r ↔ S ≤ 𝒱 (n - r) ∧ S ≤ LinearMap.ker (lam ^ (r + 1)) :=
  le_inf_iff

/-- If the graded piece `𝒱 (n - r)` vanishes, then so does `primitivePart 𝒱 lam n r`. -/
theorem primitivePart_eq_bot_of_eq_bot {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V} {n : ℤ}
    {r : ℕ} (h : 𝒱 (n - r) = ⊥) : primitivePart 𝒱 lam n r = ⊥ := by
  simp [primitivePart_def, h]

/-- Any power of `lam` of exponent at least `r + 1` kills every element of
`primitivePart 𝒱 lam n r`. -/
theorem pow_apply_eq_zero_of_mem_primitivePart {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V}
    {n : ℤ} {r s : ℕ} (hrs : r + 1 ≤ s) {x : V} (hx : x ∈ primitivePart 𝒱 lam n r) :
    (lam ^ s) x = 0 :=
  Module.End.pow_map_zero_of_le hrs (mem_primitivePart.mp hx).2

/-- Any power of `lam` of exponent at least `r + 1` annihilates `primitivePart 𝒱 lam n r`. -/
theorem map_pow_primitivePart_eq_bot {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V} {n : ℤ}
    {r s : ℕ} (hrs : r + 1 ≤ s) :
    (primitivePart 𝒱 lam n r).map (lam ^ s) = ⊥ :=
  LinearMap.le_ker_iff_map.mp
    ((primitivePart_le_ker 𝒱 lam n r).trans ((LinearMap.iterateKer lam).monotone hrs))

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
  have hdeg : n - ((r + 2 * k : ℕ) : ℤ) + 2 * (k : ℤ) = n - r := by push_cast; ring
  rwa [hdeg] at h

/-- If `lam` is homogeneous of degree `2`, then
`(lam ^ (r + k))(primitivePart 𝒱 lam n (r + 2 * k))` lies in `𝒱 (n + r)`. -/
theorem map_pow_add_primitivePart_add_two_mul_le {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2) (n : ℤ) (r k : ℕ) :
    (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ (r + k)) ≤ 𝒱 (n + r) := by
  have h := map_pow_primitivePart_le hlam n (r + 2 * k) (r + k)
  have hdeg : n - ((r + 2 * k : ℕ) : ℤ) + 2 * ((r + k : ℕ) : ℤ) = n + r := by push_cast; ring
  rwa [hdeg] at h

/-- Extending the hard-Lefschetz bijection to all offsets `s : ℕ`: `lam ^ s` maps `𝒱 (n - s)`
bijectively onto `𝒱 (n + s)` (both pieces vanish when `n < s`). -/
theorem lefschetz_bijOn_pow {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (s : ℕ) :
    Set.BijOn (lam ^ s) (𝒱 ((n : ℤ) - s)) (𝒱 ((n : ℤ) + s)) := by
  by_cases hs : s ≤ n
  · exact hHL s hs
  · have hbot₁ : 𝒱 ((n : ℤ) - s) = ⊥ := hout _ (Or.inl (by omega))
    have hbot₂ : 𝒱 ((n : ℤ) + s) = ⊥ := hout _ (Or.inr (by omega))
    rw [hbot₁, hbot₂, Submodule.bot_coe, Set.bijOn_singleton, map_zero]

/-- Any power `lam ^ m` with `m ≤ s` is injective on `𝒱 (n - s)`. -/
theorem lefschetz_injOn_pow {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    {s m : ℕ} (hm : m ≤ s) :
    Set.InjOn (lam ^ m) (𝒱 ((n : ℤ) - s)) := by
  have hinj : Set.InjOn (⇑(lam ^ (s - m)) ∘ ⇑(lam ^ m)) (𝒱 ((n : ℤ) - s)) := by
    rw [← LinearMap.coe_comp, ← Module.End.mul_eq_comp, ← pow_add, Nat.sub_add_cancel hm]
    exact (lefschetz_bijOn_pow hout hHL s).injOn
  exact hinj.of_comp

end PrimitivePart

/-! ### Primitive decomposition over arbitrary rings and division rings -/

section Decomposition

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- The primitive part in degree `n - r` is disjoint from the image of `𝒱 (n - r - 2)` under
`lam`. -/
theorem lefschetz_disjoint_primitivePart_map {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (r : ℕ) :
    Disjoint (primitivePart 𝒱 lam n r) ((𝒱 ((n : ℤ) - r - 2)).map lam) := by
  have hsub : (n : ℤ) - r - 2 = (n : ℤ) - (r + 2 : ℕ) := by push_cast; ring
  rw [Submodule.disjoint_def]
  intro x hxp hxmap
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hxmap
  rw [hsub] at hz
  have hz0 : (lam ^ (r + 2)) z = (lam ^ (r + 2)) 0 := by
    rw [map_zero, pow_succ, mul_apply_eq_comp, (mem_primitivePart.mp hxp).2]
  have hz_eq := (lefschetz_bijOn_pow hout hHL (r + 2)).injOn hz (Submodule.zero_mem _) hz0
  simp [hz_eq]

/-- For every `r : ℕ`, `𝒱 (n - r)` is spanned by `primitivePart 𝒱 lam n r` and the image of
`𝒱 (n - r - 2)` under `lam`. -/
theorem lefschetz_sup_primitivePart_map {𝒱 : ℤ → Submodule R V} {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (r : ℕ) :
    primitivePart 𝒱 lam n r ⊔ (𝒱 ((n : ℤ) - r - 2)).map lam = 𝒱 ((n : ℤ) - r) := by
  have hdeg_step : (n : ℤ) - r - 2 + 2 = n - r := by ring
  have hsub : (n : ℤ) - r - 2 = (n : ℤ) - (r + 2 : ℕ) := by push_cast; ring
  have hadd : (n : ℤ) + r + 2 = (n : ℤ) + (r + 2 : ℕ) := by push_cast; ring
  have hdeg_pow : (n : ℤ) - r + (r + 1 : ℕ) * 2 = n + r + 2 := by push_cast; ring
  refine le_antisymm (sup_le (primitivePart_le 𝒱 lam n r) ?_) fun x hx ↦ ?_
  · refine Submodule.map_le_iff_le_comap.mpr fun z hz ↦ ?_
    simpa [hdeg_step] using hlam.map_mem hz
  · have hpow : (lam ^ (r + 1)) x ∈ 𝒱 ((n : ℤ) + (r + 2 : ℕ)) := by
      have hm := (hlam.pow (r + 1)).map_mem hx
      simpa only [nsmul_eq_mul, hdeg_pow, hadd] using hm
    obtain ⟨z, hz, hzx⟩ := (lefschetz_bijOn_pow hout hHL (r + 2)).surjOn hpow
    rw [← hsub] at hz
    have hlamz : lam z ∈ 𝒱 ((n : ℤ) - r) := by
      simpa [hdeg_step] using hlam.map_mem hz
    have hprim : x - lam z ∈ primitivePart 𝒱 lam n r := by
      rw [mem_primitivePart]
      refine ⟨(𝒱 ((n : ℤ) - r)).sub_mem hx hlamz, ?_⟩
      rw [map_sub, ← mul_apply_eq_comp, ← pow_succ, hzx, sub_self]
    rw [← sub_add_cancel x (lam z)]
    exact Submodule.add_mem_sup hprim (Submodule.mem_map_of_mem hz)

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
    have hdeg : r + 2 + 2 * k = r + 2 * (k + 1) := by ring
    rw [hdeg]
    simpa only [pow_one, add_comm 1 k] using
      Submodule.map_pow_map_pow (primitivePart 𝒱 lam n (r + 2 * (k + 1))) lam 1 k
  have hmap_sup : (⨆ k : ℕ, (primitivePart 𝒱 lam n (r + 2 * (k + 1))).map (lam ^ (k + 1))) =
      (𝒱 ((n : ℤ) - r - 2)).map lam := by
    simp_rw [← hmap_shift, ← Submodule.map_iSup, hsup_next, ← hsub_eq]
  have hmap_ind :
      iSupIndep (fun k : ℕ ↦ (primitivePart 𝒱 lam n (r + 2 * (k + 1))).map (lam ^ (k + 1))) := by
    simp_rw [← hmap_shift]
    refine hind_next.map_of_ker_inf_iSup_le lam ?_
    have hinj : Set.InjOn lam (𝒱 ((n : ℤ) - (r + 2 : ℕ))) := by
      simpa only [pow_one] using lefschetz_injOn_pow hout hHL (by omega : 1 ≤ r + 2)
    have hdisj : Disjoint (LinearMap.ker lam) (𝒱 ((n : ℤ) - (r + 2 : ℕ))) :=
      (LinearMap.disjoint_ker_iff_injOn.mpr hinj).symm
    rw [hsup_next]
    exact hdisj.le_bot.trans bot_le
  have h0 : (primitivePart 𝒱 lam n (r + 2 * 0)).map (lam ^ 0) = primitivePart 𝒱 lam n r := by
    rw [mul_zero, add_zero, pow_zero, Module.End.one_eq_id, Submodule.map_id]
  refine ⟨hmap_ind.of_disjoint_iSup_succ
    (by rw [h0, hmap_sup]; exact lefschetz_disjoint_primitivePart_map hout hHL r), ?_⟩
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
      primitivePart_eq_bot_of_eq_bot (hout _ (Or.inl (by omega)))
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
  simp_rw [← Submodule.map_pow_map_pow _ lam r]
  by_cases hr : r ≤ n
  · constructor
    · refine (lefschetz_iSupIndep_lower hout hlam hHL r).map_of_ker_inf_iSup_le (lam ^ r) ?_
      rw [lefschetz_iSup_lower hout hlam hHL r]
      exact (LinearMap.disjoint_ker_iff_injOn.mpr (hHL r hr).injOn).symm.le_bot.trans bot_le
    · rw [← Submodule.map_iSup, lefschetz_iSup_lower hout hlam hHL r]
      exact SetLike.coe_injective (by rw [Submodule.map_coe, (hHL r hr).image_eq])
  · have hbot : 𝒱 ((n : ℤ) + r) = ⊥ := hout _ (Or.inr (by omega))
    have hpiece : ∀ k : ℕ, primitivePart 𝒱 lam n (r + 2 * k) = ⊥ := fun k ↦
      primitivePart_eq_bot_of_eq_bot (hout _ (Or.inl (by omega)))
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
  have hsub : (n : ℤ) - r - 2 = (n : ℤ) - (r + 2 : ℕ) := by push_cast; ring
  have hinj1 : Set.InjOn lam (𝒱 ((n : ℤ) - r - 2)) := by
    simpa only [pow_one, ← hsub] using lefschetz_injOn_pow hout hHL (by omega : 1 ≤ r + 2)
  have hinj : Function.Injective (lam.domRestrict (𝒱 ((n : ℤ) - r - 2))) :=
    LinearMap.injective_domRestrict_iff.mpr (LinearMap.disjoint_ker_iff_injOn.mpr hinj1)
  have : FiniteDimensional K ↥(primitivePart 𝒱 lam n r) :=
    Submodule.finiteDimensional_of_le (primitivePart_le _ _ _ _)
  have : FiniteDimensional K ↥((𝒱 ((n : ℤ) - r - 2)).map lam) :=
    Submodule.finiteDimensional_of_le (hsup ▸ le_sup_right)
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
    fun k ↦ ⟨(lefschetz_injOn_pow hout hHL (by omega : k ≤ r + 2 * k)).mono
        (primitivePart_le 𝒱 lam n (r + 2 * k)),
      (lefschetz_injOn_pow hout hHL (by omega : r + k ≤ r + 2 * k)).mono
        (primitivePart_le 𝒱 lam n (r + 2 * k))⟩,
    lefschetz_finrank_primitivePart hout hlam hHL r⟩

end Finrank

/-! ### Lefschetz pairings -/

end TauCeti

namespace LinearMap.BilinForm

/-- **Orthogonality of primitive summands.** For any `lam`-adjoint bilinear form `B`, distinct
primitive summands `(lam ^ k)(P^{n - r - 2k})` and `(lam ^ l)(P^{n - r - 2l})` (`k ≠ l`) are
orthogonal with respect to `ψ_r(x, y) = B (lam ^ r x) y`. -/
theorem lefschetz_primitive_summands_orthogonal {R V : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] (B : LinearMap.BilinForm R V) {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V}
    (hadj : LinearMap.IsAdjointPair B B lam lam) {n : ℤ} {r k l : ℕ} (hkl : k ≠ l) {x y : V}
    (hx : x ∈ (TauCeti.primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ k))
    (hy : y ∈ (TauCeti.primitivePart 𝒱 lam n (r + 2 * l)).map (lam ^ l)) :
    B ((lam ^ r) x) y = 0 := by
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hy
  rw [← mul_apply_eq_comp, ← pow_add]
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · rw [← hadj.pow l, ← mul_apply_eq_comp, ← pow_add,
      TauCeti.pow_apply_eq_zero_of_mem_primitivePart (by omega) hp, map_zero,
      LinearMap.zero_apply]
  · rw [hadj.pow (r + k), ← mul_apply_eq_comp, ← pow_add,
      TauCeti.pow_apply_eq_zero_of_mem_primitivePart (by omega) hq, map_zero]

/-- **Graded symmetry of Lefschetz pairings (ring form).** If `lam` is `B`-self-adjoint and
`B y x = (n - r).negOnePow * B x y` on `𝒱 (n - r)`, then
`B (lam ^ r y) x = (n - r).negOnePow * B (lam ^ r x) y` for `x ∈ 𝒱 (n - r)`. -/
theorem lefschetz_pairing_negOnePow_symm {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (B : LinearMap.BilinForm R V) {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V}
    (hadj : LinearMap.IsAdjointPair B B lam lam) {n : ℤ} {r : ℕ}
    (hsymm : ∀ x ∈ 𝒱 (n - r), ∀ y : V, B y x = (((n - r).negOnePow : ℤ) : R) * B x y)
    {x : V} (hx : x ∈ 𝒱 (n - r)) (y : V) :
    B ((lam ^ r) y) x = (((n - r).negOnePow : ℤ) : R) * B ((lam ^ r) x) y := by
  rw [hsymm x hx ((lam ^ r) y), hadj.pow r]

end LinearMap.BilinForm

namespace TauCeti

section Pairings

/-- **Nondegeneracy on `𝒱 (n - r)`.** If `𝒱` spans `V`, `B` is nondegenerate, `B` pairs `𝒱 a`
only with `𝒱 (2n - a)`, and `lam ^ r : 𝒱 (n - r) → 𝒱 (n + r)` is bijective, then
`ψ_r(x, y) = B (lam ^ r x) y` restricts to a nondegenerate form on `𝒱 (n - r)`. -/
theorem lefschetz_nondegenerate_restrict_grade {R V : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] {𝒱 : ℤ → Submodule R V} (h𝒱top : ⨆ j : ℤ, 𝒱 j = ⊤) {lam : V →ₗ[R] V}
    {B : LinearMap.BilinForm R V} (hB : B.Nondegenerate) {n : ℤ} {r : ℕ}
    (hgrad : ∀ a b : ℤ, a + b ≠ 2 * n → ∀ x ∈ 𝒱 a, ∀ y ∈ 𝒱 b, B x y = 0)
    (hbij : Set.BijOn (lam ^ r) (𝒱 (n - r)) (𝒱 (n + r))) :
    ((B.comp (lam ^ r) LinearMap.id).restrict (𝒱 (n - r))).Nondegenerate := by
  have hσ : Function.Involutive (fun j : ℤ ↦ 2 * n - j) := fun j ↦ by ring
  have horth : ∀ a b : ℤ, b ≠ 2 * n - a → ∀ v ∈ 𝒱 a, ∀ w ∈ 𝒱 b, B v w = 0 :=
    fun a b hab v hv w hw ↦ hgrad a b (by omega) v hv w hw
  have hdeg₁ : 2 * n - (n + r) = n - r := by ring
  have hdeg₂ : 2 * n - (n - r) = n + r := by ring
  constructor
  · intro ⟨x, hx⟩ hxy
    by_contra hx0
    have hne : (lam ^ r) x ≠ 0 := by
      intro hzero
      exact hx0 (Subtype.ext (hbij.injOn hx (Submodule.zero_mem _)
        (by simpa [map_zero] using hzero)))
    obtain ⟨y, hy, hne'⟩ :=
      hB.flip.exists_mem_apply_ne_zero_of_iSup_eq_top hσ h𝒱top
        (fun a b hab v hv w hw ↦ horth b a (by omega) w hw v hv) (hbij.mapsTo hx) hne
    rw [hdeg₁] at hy
    have hzero : ((B.comp (lam ^ r) LinearMap.id).restrict (𝒱 (n - r))) ⟨x, hx⟩ ⟨y, hy⟩ = 0 :=
      hxy ⟨y, hy⟩
    rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
      LinearMap.BilinForm.comp_apply, LinearMap.id_apply] at hzero
    exact hne' hzero
  · intro ⟨y, hy⟩ hxy
    by_contra hy0
    obtain ⟨w, hw, hne⟩ := hB.exists_mem_apply_ne_zero_of_iSup_eq_top hσ h𝒱top horth hy
      (fun h ↦ hy0 (Subtype.ext h))
    rw [hdeg₂] at hw
    obtain ⟨x₀, hx₀, rfl⟩ := hbij.surjOn hw
    have hzero : ((B.comp (lam ^ r) LinearMap.id).restrict (𝒱 (n - r))) ⟨x₀, hx₀⟩ ⟨y, hy⟩ = 0 :=
      hxy ⟨x₀, hx₀⟩
    rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
      LinearMap.BilinForm.comp_apply, LinearMap.id_apply] at hzero
    exact hne hzero

/-- **Nondegeneracy on `primitivePart 𝒱 lam n r` from a one-step splitting.** If
`ψ_r(x, y) = B (lam ^ r x) y` is nondegenerate on `𝒱 (n - r)`, `lam` is `B`-self-adjoint, and
`𝒱 (n - r) = primitivePart 𝒱 lam n r ⊔ lam (𝒱 (n - r - 2))`, then `ψ_r` restricts to a
nondegenerate form on `primitivePart 𝒱 lam n r`. -/
theorem lefschetz_nondegenerate_restrict_primitivePart_of_sup {R V : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] {𝒱 : ℤ → Submodule R V} {lam : V →ₗ[R] V}
    {B : LinearMap.BilinForm R V} (hadj : LinearMap.IsAdjointPair B B lam lam) {n : ℤ} {r : ℕ}
    (hnondeg : ((B.comp (lam ^ r) LinearMap.id).restrict (𝒱 (n - r))).Nondegenerate)
    (hsup : primitivePart 𝒱 lam n r ⊔ (𝒱 (n - r - 2)).map lam = 𝒱 (n - r)) :
    ((B.comp (lam ^ r) LinearMap.id).restrict (primitivePart 𝒱 lam n r)).Nondegenerate := by
  refine hnondeg.restrict_of_sup_eq hsup (fun x hx y hy ↦ ?_) (fun x hx y hy ↦ ?_)
  · obtain ⟨z, _, rfl⟩ := Submodule.mem_map.mp hy
    rw [LinearMap.BilinForm.comp_apply, LinearMap.id_apply, ← hadj, ← mul_apply_eq_comp,
      ← pow_succ', pow_apply_eq_zero_of_mem_primitivePart le_rfl hx, map_zero, LinearMap.zero_apply]
  · obtain ⟨z, _, rfl⟩ := Submodule.mem_map.mp hx
    rw [LinearMap.BilinForm.comp_apply, LinearMap.id_apply, ← mul_apply_eq_comp, ← pow_succ,
      hadj.pow (r + 1), pow_apply_eq_zero_of_mem_primitivePart le_rfl hy, map_zero]

/-- **Nondegeneracy on `primitivePart 𝒱 lam n r`.** Under the graded compatibility and
nondegeneracy hypotheses for `B` and the hard-Lefschetz hypothesis for `lam`, `ψ_r` restricts to a
nondegenerate form on `primitivePart 𝒱 lam n r`. -/
theorem lefschetz_nondegenerate_restrict_primitivePart {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {𝒱 : ℤ → Submodule R V} (h𝒱top : ⨆ j : ℤ, 𝒱 j = ⊤) {n : ℕ}
    (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) {lam : V →ₗ[R] V}
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ s : ℕ, s ≤ n → Set.BijOn (lam ^ s) (𝒱 ((n : ℤ) - s)) (𝒱 ((n : ℤ) + s)))
    {B : LinearMap.BilinForm R V} (hadj : LinearMap.IsAdjointPair B B lam lam)
    (hB : B.Nondegenerate)
    (hgrad : ∀ a b : ℤ, a + b ≠ 2 * (n : ℤ) → ∀ x ∈ 𝒱 a, ∀ y ∈ 𝒱 b, B x y = 0)
    (r : ℕ) :
    ((B.comp (lam ^ r) LinearMap.id).restrict (primitivePart 𝒱 lam n r)).Nondegenerate :=
  lefschetz_nondegenerate_restrict_primitivePart_of_sup hadj
    (lefschetz_nondegenerate_restrict_grade h𝒱top hB hgrad (lefschetz_bijOn_pow hout hHL r))
    (lefschetz_sup_primitivePart_map hout hlam hHL r)

/-- **Lefschetz pairings `ψ_r(x, y) = B (lam ^ r x) y`.** For any `lam`-adjoint bilinear form `B`:
1. If `B` is nondegenerate and pairs `𝒱 a` only with `𝒱 (2n - a)` (with `𝒱` spanning `V`), then
   `ψ_r` is nondegenerate on `𝒱 (n - r)` and on `primitivePart 𝒱 lam n r`.
2. The primitive summands of `𝒱 (n - r)` are pairwise `ψ_r`-orthogonal.
3. If `B` has graded symmetry `(-1) ^ (n - r)` on `𝒱 (n - r)`, then `ψ_r` is
   `(-1) ^ (n - r)`-symmetric on `𝒱 (n - r)`.

Neither characteristic zero nor semisimplicity of `lam` is assumed; an internal direct-sum
decomposition `h𝒱 : DirectSum.IsInternal 𝒱` supplies `h𝒱top` through
`DirectSum.IsInternal.submodule_iSup_eq_top`. -/
theorem lefschetz_pairings {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (𝒱 : ℤ → Submodule R V) (h𝒱top : ⨆ j : ℤ, 𝒱 j = ⊤)
    (n : ℕ) (hout : ∀ j : ℤ, (j < 0 ∨ 2 * (n : ℤ) < j) → 𝒱 j = ⊥) (lam : V →ₗ[R] V)
    (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 ((n : ℤ) - r)) (𝒱 ((n : ℤ) + r)))
    (B : LinearMap.BilinForm R V)
    (hadj : LinearMap.IsAdjointPair B B lam lam) (r : ℕ) :
    (B.Nondegenerate →
      (∀ a b : ℤ, a + b ≠ 2 * (n : ℤ) → ∀ x ∈ 𝒱 a, ∀ y ∈ 𝒱 b, B x y = 0) →
      ((B.comp (lam ^ r) LinearMap.id).restrict (𝒱 ((n : ℤ) - r))).Nondegenerate ∧
        ((B.comp (lam ^ r) LinearMap.id).restrict (primitivePart 𝒱 lam n r)).Nondegenerate) ∧
      (∀ k l : ℕ, k ≠ l →
        ∀ x ∈ (primitivePart 𝒱 lam n (r + 2 * k)).map (lam ^ k),
        ∀ y ∈ (primitivePart 𝒱 lam n (r + 2 * l)).map (lam ^ l), B ((lam ^ r) x) y = 0) ∧
      ((∀ x ∈ 𝒱 ((n : ℤ) - r), ∀ y : V,
          B y x = ((((n : ℤ) - r).negOnePow : ℤ) : R) * B x y) →
        ∀ x ∈ 𝒱 ((n : ℤ) - r), ∀ y : V,
          B ((lam ^ r) y) x = ((((n : ℤ) - r).negOnePow : ℤ) : R) * B ((lam ^ r) x) y) :=
  ⟨fun hB hgrad ↦ ⟨lefschetz_nondegenerate_restrict_grade h𝒱top hB hgrad
      (lefschetz_bijOn_pow hout hHL r),
      lefschetz_nondegenerate_restrict_primitivePart h𝒱top hout hlam hHL hadj hB hgrad r⟩,
    fun _ _ hkl _ hx _ hy ↦ B.lefschetz_primitive_summands_orthogonal hadj hkl hx hy,
    fun hsymm _ hx y ↦ B.lefschetz_pairing_negOnePow_symm hadj hsymm hx y⟩

end Pairings

/-! ### Transport from an `ℕ`-indexed grading -/

section NaturalGrading

open Graded

/-- The `n ± r` power-bijectivity condition transports equivalently through `extendByZero`. -/
@[simp]
theorem bijOn_pow_extendByZero_iff {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (𝒱 : ℕ → Submodule R V) (lam : V →ₗ[R] V) (n : ℕ) :
    (∀ r : ℕ, r ≤ n →
        Set.BijOn (lam ^ r) (extendByZero 𝒱 ((n : ℤ) - r) : Submodule R V)
          (extendByZero 𝒱 ((n : ℤ) + r) : Submodule R V)) ↔
      ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 (n - r)) (𝒱 (n + r)) := by
  refine forall₂_congr fun r hr ↦ ?_
  have hadd : (n : ℤ) + r = ((n + r : ℕ) : ℤ) := by push_cast; ring
  rw [extendByZero_sub_natCast 𝒱 hr, hadd, extendByZero_natCast]

/-- On an `ℕ`-indexed grading extended by zero, `primitivePart (extendByZero 𝒱) lam n r` agrees
with `𝒱 (n - r) ⊓ ker (lam ^ (r + 1))` for every `r ≤ n`. -/
theorem primitivePart_extendByZero {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (𝒱 : ℕ → Submodule R V) (lam : V →ₗ[R] V) {n r : ℕ} (hr : r ≤ n) :
    primitivePart (extendByZero 𝒱) lam n r = 𝒱 (n - r) ⊓ LinearMap.ker (lam ^ (r + 1)) := by
  rw [primitivePart_def, extendByZero_sub_natCast 𝒱 hr]

/-- For `j ≤ n`, the degree-`j` primitive part of an `ℕ`-indexed grading extended by zero equals
`𝒱 j ⊓ ker (lam ^ (n - j + 1))`. -/
theorem primitivePart_extendByZero_sub {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (𝒱 : ℕ → Submodule R V) (lam : V →ₗ[R] V) {n j : ℕ} (hj : j ≤ n) :
    primitivePart (extendByZero 𝒱) lam n (n - j) =
      𝒱 j ⊓ LinearMap.ker (lam ^ (n - j + 1)) := by
  rw [primitivePart_extendByZero 𝒱 lam (Nat.sub_le n j), Nat.sub_sub_self hj]

/-- Above degree `n`, the primitive part of an `ℕ`-indexed grading extended by zero vanishes. -/
@[simp]
theorem primitivePart_extendByZero_eq_bot_of_lt {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] (𝒱 : ℕ → Submodule R V) (lam : V →ₗ[R] V) {n r : ℕ} (hr : n < r) :
    primitivePart (extendByZero 𝒱) lam n r = ⊥ :=
  primitivePart_eq_bot_of_eq_bot (extendByZero_of_neg 𝒱 (by omega))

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
  have hadd : ((n : ℤ) + r) = ((n + r : ℕ) : ℤ) := by push_cast; ring
  have : FiniteDimensional K ↥(extendByZero 𝒱 ((n : ℤ) - r)) := by
    rwa [extendByZero_sub_natCast 𝒱 hr]
  have h := lefschetz_decomposition (extendByZero 𝒱) n hout' lam hlam' hHL' r
  rw [extendByZero_sub_natCast 𝒱 hr, hadd, extendByZero_natCast] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rw [h6]
  by_cases hr2 : r + 2 ≤ n
  · have hdeg2 : (n : ℤ) - r - 2 = (n : ℤ) - (r + 2 : ℕ) := by push_cast; ring
    have hnat2 : n - (r + 2) = n - r - 2 := by omega
    simp only [hr2, ↓reduceIte]
    rw [hdeg2, extendByZero_sub_natCast 𝒱 hr2, hnat2]
  · simp only [hr2, ↓reduceIte]
    rw [extendByZero_of_neg 𝒱 (by omega : (n : ℤ) - r - 2 < 0), finrank_bot, Nat.cast_zero]

/-- **Lefschetz pairings for an `ℕ`-indexed grading.** Transports `TauCeti.lefschetz_pairings`
through `TauCeti.Graded.extendByZero`. -/
theorem lefschetz_pairings_nat {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (𝒱 : ℕ → Submodule R V) (h𝒱top : ⨆ j : ℕ, 𝒱 j = ⊤) (n : ℕ)
    (hout : ∀ j : ℕ, 2 * n < j → 𝒱 j = ⊥) (lam : V →ₗ[R] V) (hlam : lam.IsHomogeneous 𝒱 𝒱 2)
    (hHL : ∀ r : ℕ, r ≤ n → Set.BijOn (lam ^ r) (𝒱 (n - r)) (𝒱 (n + r)))
    (B : LinearMap.BilinForm R V) (hadj : LinearMap.IsAdjointPair B B lam lam)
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
      ((∀ x ∈ 𝒱 (n - r), ∀ y : V, B y x = (-1 : R) ^ (n - r) * B x y) →
        ∀ x ∈ 𝒱 (n - r), ∀ y : V,
          B ((lam ^ r) y) x = (-1 : R) ^ (n - r) * B ((lam ^ r) x) y) := by
  have h𝒱top' : (⨆ j : ℤ, extendByZero 𝒱 j) = ⊤ := by simp [h𝒱top]
  obtain ⟨hout', hlam', hHL'⟩ := extendByZero_lefschetz_hyps hout hlam hHL
  have h := lefschetz_pairings (extendByZero 𝒱) h𝒱top' n hout' lam hlam' hHL' B hadj r
  have hsub : ((n : ℤ) - r) = ((n - r : ℕ) : ℤ) := by omega
  refine ⟨fun hB hgrad ↦ ?_, h.2.1, fun hsymm x hx y ↦ ?_⟩
  · have hgrad' : ∀ a b : ℤ, a + b ≠ 2 * (n : ℤ) →
        ∀ x ∈ extendByZero 𝒱 a, ∀ y ∈ extendByZero 𝒱 b, B x y = 0 := by
      simpa [Nat.cast_mul] using
        (forall_mem_extendByZero_eq_zero_of_add_ne_iff 𝒱 B (2 * n)).mpr hgrad
    have res := h.1 hB hgrad'
    rwa [extendByZero_sub_natCast 𝒱 hr] at res
  · have hsign : ((((n : ℤ) - r).negOnePow : ℤ) : R) = (-1 : R) ^ (n - r) := by
      rw [hsub, Int.coe_negOnePow_natCast]
      push_cast
      rfl
    have hsymm' : ∀ x' ∈ extendByZero 𝒱 ((n : ℤ) - r), ∀ y : V,
        B y x' = ((((n : ℤ) - r).negOnePow : ℤ) : R) * B x' y := by
      intro x' hx' y
      rw [extendByZero_sub_natCast 𝒱 hr] at hx'
      simpa only [hsign] using hsymm x' hx' y
    have hx' : x ∈ extendByZero 𝒱 ((n : ℤ) - r) := by rwa [extendByZero_sub_natCast 𝒱 hr]
    have res := h.2.2 hsymm' x hx' y
    rwa [hsign] at res

end NaturalGrading

end TauCeti
