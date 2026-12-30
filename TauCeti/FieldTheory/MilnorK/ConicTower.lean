/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.ConicTower
public import TauCeti.RingTheory.MilnorK.Transfer.Tower
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.Cyclic
import TauCeti.FieldTheory.MilnorK.Hilbert90
import TauCeti.RingTheory.Norm.Quadratic

/-!
# The norm obstruction of a quadratic extension over towers of conics

Let `E = F(√a)` be a quadratic extension of a field of characteristic different from two, with
non-trivial automorphism `σ`. Hilbert's Theorem 90 for `K_nᴹ` says that the kernel of the transfer
`N : K_nᴹ(E) → K_nᴹ(F)` is the image of `σ - 1`. This file proves that it holds after a base change:
if `N x = 0`, then `x` lies in the image of `σ - 1` over the end of a finite tower of function
fields of conics `x² = a y² + b`.

This is one of the two parts of Merkurjev's proof of Hilbert's Theorem 90 for `K₂` of a quadratic
extension. The other part is that the norm obstruction for `K₂`, the kernel of `N` modulo the image
of `σ - 1`, injects under passage to the function field of one conic `x² = a y² + b`. Applied to the
steps of the tower, it shows that a class `x` as above lies in the image of `σ - 1` over `F`.

## Main results

* `TauCeti.MilnorK.exists_isConicTower_forall_degreeMap_sub_eq`: a class of transfer zero lies in
  the image of `σ - 1` over a finite tower of function fields of conics.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  AMS Colloquium Publications 56 (2008), §47.
-/

public section

open IntermediateField Module

universe u

namespace TauCeti.MilnorK

variable {F E : Type u} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- **The norm obstruction of a quadratic extension vanishes over a tower of conics.** Let `E / F`
be a quadratic extension with an automorphism `σ` that moves a square root `s` of `a ∈ F`, so that
`F` has characteristic different from two and `E = F(√a)`. Let `x ∈ K_nᴹ(E)` have transfer zero.
There is a finite tower `K / F` of function fields of conics `x² = a y² + b` such that `x` becomes
of the form `τ y - y` in `K_nᴹ(L)` for every quadratic extension `L / K` that contains `E` and every
automorphism `τ` of `L / K` that extends `σ`.

The element `a` is not a square in `K` (`TauCeti.IsConicTower.not_isSquare`), so `L = K(√a)` is such
an extension. -/
theorem exists_isConicTower_forall_degreeMap_sub_eq (hE : finrank F E = 2) {a : F} {s : E}
    (hs : s ^ 2 = algebraMap F E a) {σ : E ≃ₐ[F] E} (hσ : σ s ≠ s) {l : List E}
    (h : adjoin F {b | b ∈ l} = ⊤) {n : ℕ} {x : degree E n} (hx : towerTransfer h n x = 0) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra F K), IsConicTower a K ∧
      ∀ {L : Type u} [Field L] [Algebra K L] [Algebra E L] [Algebra F L] [IsScalarTower F K L]
        [IsScalarTower F E L] (τ : L ≃ₐ[K] L), finrank K L = 2 →
          Function.Semiconj (algebraMap E L) σ τ →
            ∃ y : degree L n, degreeMap (τ : L →+* L) n y - y = degreeMap (algebraMap E L) n x := by
  have : Algebra.IsQuadraticExtension F E := ⟨hE⟩
  have hσ1 : σ ≠ 1 := fun h ↦ hσ (by simp [h])
  have := Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one F E hσ1
  have hp : (finrank F E).Prime := hE ▸ Nat.prime_two
  have hneg : σ s = -s := (sq_eq_sq_iff_eq_or_eq_neg.1
    (by rw [← map_pow, hs, σ.commutes])).resolve_left hσ
  obtain ⟨T, hT⟩ := exists_finset_forall_degreeMap_sub_eq.{u, u}
    (σ.mem_zpowers_of_prime_finrank hp hσ1) hp
    (fun f hf ↦ .of_natDegree_le_one (by omega)) h hx
  obtain ⟨K, _, _, hK, hTK⟩ := exists_isConicTower_forall_exists_eq_sq_sub_mul_sq a T
  refine ⟨K, inferInstance, inferInstance, hK, fun {L} _ _ _ _ _ _ τ hL hτ ↦
    hT τ (hL.trans hE.symm) hτ fun c hc ↦ ?_⟩
  -- The element `u + v √a` has norm `u² - a v²`.
  obtain ⟨u, v, huv⟩ := hTK c hc
  have : Algebra.IsQuadraticExtension K L := ⟨hL⟩
  have hτs : τ (algebraMap E L s) = -algebraMap E L s := by rw [← hτ, hneg, map_neg]
  have hτ1 : τ ≠ 1 := fun h ↦ hσ <| (algebraMap E L).injective (by rw [hτ, h, AlgEquiv.one_apply])
  refine ⟨algebraMap K L u + algebraMap K L v * algebraMap E L s, (algebraMap K L).injective ?_⟩
  have hsL : algebraMap E L s ^ 2 = algebraMap K L (algebraMap F K a) := by
    rw [← map_pow, hs, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul K L hτ1, huv]
  simp only [map_add, map_mul, map_sub, map_pow, AlgEquiv.commutes, hτs]
  linear_combination -algebraMap K L v ^ 2 * hsL

end TauCeti.MilnorK
