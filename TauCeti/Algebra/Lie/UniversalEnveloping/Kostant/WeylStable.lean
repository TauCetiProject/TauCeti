/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.RingTheory.DividedPowers.Associative
import TauCeti.LinearAlgebra.End.ExpMul
import TauCeti.RingTheory.Derivation.LocallyNilpotent
import Mathlib.Tactic.NoncommRing

/-!
# Subrings of the enveloping algebra stable under inner automorphisms

Let `L` be a Lie algebra over `ℚ`, let `x` be an element of `L` with locally nilpotent adjoint
action, and let `S` be a subring of the enveloping algebra `U(L)` which contains every divided
power `x⁽ⁿ⁾ = xⁿ / n!`. The automorphism of `U(L)` induced by `exp (ad x)` is given by the finite
sums

```text
u ↦ ∑ₙ ∑_{i + j = n} (-1)ʲ x⁽ⁱ⁾ u x⁽ʲ⁾,
```

so it maps `S` into itself. The same then holds for the Weyl automorphism of an `sl₂` triple
`(h, e, f)` when `S` contains the divided powers of `e` and `f`. In particular, if `S` contains
the divided powers of an element `y`, it contains those of its Weyl transform.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.map_expAd_apply_eq_sum`: the formula above.
* `TauCeti.UniversalEnvelopingAlgebra.map_expAd_mem`: `exp (ad x)` maps `S` into itself.
* `TauCeti.UniversalEnvelopingAlgebra.map_weylAut_mem`: the Weyl automorphism maps `S` into
  itself.
* `TauCeti.UniversalEnvelopingAlgebra.dividedPower_ι_weylAut_mem`: `S` contains the divided powers
  of the Weyl transform of `y` when it contains those of `y`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §§25–26.
* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016),
  Chapters 2 and 3.
-/

public section

open LieAlgebra Finset Module.End TauCeti.Associative

namespace TauCeti.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

local notation "U" => _root_.UniversalEnvelopingAlgebra ℚ L
local notation "ιU" => _root_.UniversalEnvelopingAlgebra.ι ℚ

/-- The commutator with `a`, as a linear endomorphism of `U(L)`. -/
private noncomputable abbrev commutator (a : U) : Module.End ℚ U :=
  LinearMap.mulLeft ℚ a - LinearMap.mulRight ℚ a

private theorem commutator_mul (a u v : U) :
    commutator a (u * v) = u * commutator a v + commutator a u * v := by
  simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  noncomm_ring

private theorem dividedPower_commutator_apply (a u : U) (n : ℕ) :
    dividedPower n (commutator a) u =
      ∑ p ∈ antidiagonal n, (-1 : ℤ) ^ p.2 • (dividedPower p.1 a * u * dividedPower p.2 a) := by
  have hl (k : ℕ) : dividedPower k (LinearMap.mulLeft ℚ a) =
      LinearMap.mulLeft ℚ (dividedPower k a) := by
    ext; simp [dividedPower_def, LinearMap.pow_mulLeft]
  have hr (k : ℕ) : dividedPower k (LinearMap.mulRight ℚ a) =
      LinearMap.mulRight ℚ (dividedPower k a) := by
    ext; simp [dividedPower_def, LinearMap.pow_mulRight]
  rw [dividedPower_sub (LinearMap.commute_mulLeft_right a a), LinearMap.sum_apply]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [hl, hr, ← Int.cast_smul_eq_zsmul ℚ]
  simp [mul_assoc]

private theorem commutator_ι_pow_apply_ι (x y : L) (n : ℕ) :
    (commutator (ιU x) ^ n) (ιU y) = ιU ((ad ℚ L x ^ n) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', _root_.mul_apply_eq_comp, ih, pow_succ', _root_.mul_apply_eq_comp, ad_apply,
      LieHom.map_lie, Ring.lie_def]
    rfl

variable {x : L} (hx : ∀ y, ∃ k, (ad ℚ L x ^ k) y = 0)

include hx in
private theorem exists_commutator_ι_pow_apply_eq_zero (u : U) :
    ∃ n, (commutator (ιU x) ^ n) u = 0 := by
  induction u using induction_ι with
  | ι y => exact (hx y).imp fun n hn ↦ by rw [commutator_ι_pow_apply_ι, hn, map_zero]
  | algebraMap r => exact ⟨1, by simp [Algebra.commutes]⟩
  | add u v hu hv =>
    obtain ⟨n, hn⟩ := hu
    obtain ⟨m, hm⟩ := hv
    exact ⟨max n m, by rw [map_add, pow_map_zero_of_le (le_max_left n m) hn,
      pow_map_zero_of_le (le_max_right n m) hm, add_zero]⟩
  | mul u v hu hv =>
    obtain ⟨n, hn⟩ := hu
    obtain ⟨m, hm⟩ := hv
    exact ⟨n + m, pow_apply_mul_eq_zero_of_leibniz
      (fun u v ↦ (commutator_mul _ u v).trans (add_comm _ _)) hn hm⟩

/-- On `U(L)`, the automorphism induced by `exp (ad x)` is the exponential of the commutator
with `x`. -/
private theorem map_expAd_eq_locallyNilpotentExp (u : U) :
    map ℚ (expAd x hx).toLieHom u =
      locallyNilpotentExp (commutator (ιU x)) (exists_commutator_ι_pow_apply_eq_zero hx) u := by
  induction u using induction_ι with
  | ι y =>
    obtain ⟨k, hk⟩ := hx y
    rw [map_ι, LieEquiv.coe_toLieHom, expAd_apply_eq_sum hx hk, locallyNilpotentExp_apply_eq_sum
      _ _ (k := k) (by rw [commutator_ι_pow_apply_ι, hk, map_zero]), map_sum]
    exact sum_congr rfl fun i _ ↦ by rw [commutator_ι_pow_apply_ι, map_smul]
  | algebraMap r =>
    rw [AlgHom.commutes, locallyNilpotentExp_apply_eq_sum _ _ (k := 1)
      (by simp [Algebra.commutes])]
    simp
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | mul u v hu hv =>
    rw [map_mul, hu, hv, locallyNilpotentExp_mul_of_leibniz (commutator_mul _)]

/-- **The inner automorphism `exp (ad x)` on the enveloping algebra**: for every `u` there is a
bound beyond which the truncations of `∑ₙ ∑_{i + j = n} (-1)ʲ x⁽ⁱ⁾ u x⁽ʲ⁾` equal its value at
`u`. -/
theorem map_expAd_apply_eq_sum (u : U) :
    ∃ N, ∀ k ≥ N, map ℚ (expAd x hx).toLieHom u = ∑ n ∈ range k, ∑ p ∈ antidiagonal n,
      (-1 : ℤ) ^ p.2 • (dividedPower p.1 (ιU x) * u * dividedPower p.2 (ιU x)) := by
  obtain ⟨N, hN⟩ := exists_commutator_ι_pow_apply_eq_zero hx u
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [map_expAd_eq_locallyNilpotentExp,
    locallyNilpotentExp_apply_eq_sum _ _ (pow_map_zero_of_le hk hN)]
  exact sum_congr rfl fun n _ ↦ by
    rw [← dividedPower_commutator_apply, dividedPower_def, LinearMap.smul_apply]

/-- **A subring containing the divided powers of `x` is stable under `exp (ad x)`.** -/
theorem map_expAd_mem {S : Subring U} (hS : ∀ n, dividedPower n (ιU x) ∈ S) {u : U} (hu : u ∈ S) :
    map ℚ (expAd x hx).toLieHom u ∈ S := by
  obtain ⟨N, hN⟩ := map_expAd_apply_eq_sum hx u
  rw [hN N le_rfl]
  exact sum_mem fun n _ ↦ sum_mem fun p _ ↦
    zsmul_mem (S.mul_mem (S.mul_mem (hS _) hu) (hS _)) _

variable {h e f : L} (t : IsSl2Triple h e f) (he : ∀ y, ∃ k, (ad ℚ L e ^ k) y = 0)
  (hf : ∀ y, ∃ k, (ad ℚ L f ^ k) y = 0)

/-- **A subring containing the divided powers of `e` and `f` is stable under the Weyl
automorphism** of the `sl₂` triple `(h, e, f)`. -/
theorem map_weylAut_mem {S : Subring U} (hSe : ∀ n, dividedPower n (ιU e) ∈ S)
    (hSf : ∀ n, dividedPower n (ιU f) ∈ S) {u : U} (hu : u ∈ S) :
    map ℚ (weylAut t he hf).toLieHom u ∈ S := by
  have hf' : ∀ y, ∃ k, (ad ℚ L (-f) ^ k) y = 0 := fun y ↦
    (hf y).imp fun _ ↦ ad_neg_pow_apply_eq_zero_iff.mpr
  have hSf' (n : ℕ) : dividedPower n (ιU (-f)) ∈ S := by
    rw [map_neg, ← neg_one_zsmul, dividedPower_zsmul]
    exact zsmul_mem (hSf n) _
  have hw : (weylAut t he hf).toLieHom =
      (expAd e he).toLieHom.comp ((expAd (-f) hf').toLieHom.comp (expAd e he).toLieHom) :=
    LieHom.ext fun y ↦ weylAut_apply he hf t y
  rw [hw, map_comp, map_comp]
  exact map_expAd_mem he hSe (map_expAd_mem hf' hSf' (map_expAd_mem he hSe hu))

/-- **Divided powers of Weyl transforms.** A subring containing the divided powers of `e` and `f`
and the `n`-th divided power of `y` contains the `n`-th divided power of the image of `y` under
the Weyl automorphism of the `sl₂` triple `(h, e, f)`. -/
theorem dividedPower_ι_weylAut_mem {S : Subring U} (hSe : ∀ n, dividedPower n (ιU e) ∈ S)
    (hSf : ∀ n, dividedPower n (ιU f) ∈ S) {y : L} {n : ℕ} (hy : dividedPower n (ιU y) ∈ S) :
    dividedPower n (ιU (weylAut t he hf y)) ∈ S := by
  have := map_weylAut_mem t he hf hSe hSf hy
  rwa [map_dividedPower, map_ι] at this

end TauCeti.UniversalEnvelopingAlgebra
