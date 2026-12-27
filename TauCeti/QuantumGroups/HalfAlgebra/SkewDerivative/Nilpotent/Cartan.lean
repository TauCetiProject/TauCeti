/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Kernel
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Generator

import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Nilpotent.Basic

/-!
# Local nilpotence of the skew commutators for a Cartan datum

Let `f` be Lusztig's half algebra of a Cartan datum at `q ≠ 0`, with bicharacter `χᵢⱼ = qᵢ^(aᵢⱼ)`,
and let `σᵢ` be the scaling `θⱼ ↦ χᵢⱼ θⱼ`. The skew commutator `x ↦ θᵢ x - σᵢ(x) θᵢ` is locally
nilpotent on the kernel of the right skew derivative `Rᵢ`, and `x ↦ x θᵢ - θᵢ σᵢ(x)` is locally
nilpotent on the kernel of the left skew derivative `Lᵢ`. Here `q` may be a root of unity.

## Main results

* `TauCeti.cartanBraiding_self_pow_mul_sq`: `χᵢᵢⁿ χᵢⱼ² = 1` for `j ≠ i` and `n = -aᵢⱼ`.
* `TauCeti.exists_iterate_halfAd_cartanBraiding_eq_zero`: local nilpotence on `ker Rᵢ`.
* `TauCeti.exists_iterate_mul_halfGenerator_sub_cartanBraiding_eq_zero`: local nilpotence on
  `ker Lᵢ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 38.
-/

public section

noncomputable section

namespace TauCeti

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]

/-- For a Cartan datum at `q ≠ 0`, the bicharacter `χᵢⱼ = qᵢ^(aᵢⱼ)` satisfies `χᵢᵢⁿ χᵢⱼ² = 1` for
`j ≠ i` and `n = -aᵢⱼ`. -/
theorem cartanBraiding_self_pow_mul_sq (D : CartanDatum ι X Y) {q : K} (hq : q ≠ 0) {i j : ι}
    (hij : i ≠ j) :
    cartanBraiding D q i i ^ (-D.cartan i j).toNat * cartanBraiding D q i j ^ 2 = 1 := by
  have h : D.cartan i j ≤ 0 := D.cartan_nonpos hij
  have ht : q ^ D.symmetrizer i ≠ 0 := pow_ne_zero _ hq
  rw [cartanBraiding_self, cartanBraiding_apply]
  generalize q ^ D.symmetrizer i = t at ht ⊢
  rw [← pow_mul, ← zpow_natCast, ← zpow_natCast (t ^ _), ← zpow_mul, ← zpow_add₀ ht]
  convert zpow_zero t using 2
  push_cast
  rw [Int.toNat_of_nonneg (by omega)]
  ring

variable [DecidableEq ι] {D : CartanDatum ι X Y} {q : K} {i : ι}
  {x : Half (cartanBraiding D q) (cartanBraiding_symm D q)}

/-- **The skew commutator is locally nilpotent on the kernel of the right skew derivative**, for a
Cartan datum at `q ≠ 0`: some power of `x ↦ θᵢ x - σᵢ(x) θᵢ`, where `σᵢ` is the scaling
`θⱼ ↦ qᵢ^(aᵢⱼ) θⱼ`, kills `x ∈ ker Rᵢ`. -/
theorem exists_iterate_halfAd_cartanBraiding_eq_zero (hq : q ≠ 0)
    (hx : x ∈ halfRemoveRightKer (cartanBraiding D q) (cartanBraiding_symm D q) i) :
    ∃ n, (halfAd (cartanBraiding D q) (cartanBraiding_symm D q) i)^[n] x = 0 :=
  exists_iterate_halfAd_eq_zero (fun _ hij => ⟨_, cartanBraiding_self_pow_mul_sq D hq hij⟩) hx

/-- **The mirrored skew commutator is locally nilpotent on the kernel of the left skew derivative**,
for a Cartan datum at `q ≠ 0`: some power of `x ↦ x θᵢ - θᵢ σᵢ(x)`, where `σᵢ` is the scaling
`θⱼ ↦ qᵢ^(aᵢⱼ) θⱼ`, kills `x ∈ ker Lᵢ`. -/
theorem exists_iterate_mul_halfGenerator_sub_cartanBraiding_eq_zero (hq : q ≠ 0)
    (hx : x ∈ halfRemoveKer (cartanBraiding D q) (cartanBraiding_symm D q) i) :
    ∃ n, (fun y => y * halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) i -
      halfGenerator (cartanBraiding D q) (cartanBraiding_symm D q) i *
        halfScale (cartanBraiding D q) (cartanBraiding_symm D q) (cartanBraiding D q i) y)^[n] x =
      0 :=
  exists_iterate_mul_halfGenerator_sub_eq_zero
    (fun _ hij => ⟨_, cartanBraiding_self_pow_mul_sq D hq hij⟩) hx

end TauCeti
