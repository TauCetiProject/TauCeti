/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
import TauCeti.Algebra.Lie.AdjointAction.AssociativeDividedPower
import TauCeti.Algebra.Lie.UniversalEnveloping.InnerAutomorphism

/-!
# Subrings of the enveloping algebra stable under inner automorphisms of the Lie algebra

Let `L` be a Lie algebra over `ℚ`, let `x` be an element of `L` with locally nilpotent adjoint
action, and let `S` be a subring of the enveloping algebra `U(L)` which contains every divided
power `x⁽ⁿ⁾ = xⁿ / n!`. The automorphism of `U(L)` induced by the inner automorphism `exp (ad x)`
of `L` is given by the finite sums

```text
u ↦ ∑ₙ ∑_{i + j = n} (-1)ʲ x⁽ⁱ⁾ u x⁽ʲ⁾,
```

so it maps `S` into itself. The same then holds for the Weyl automorphism of an `sl₂` triple
`(h, e, f)` when `S` contains the divided powers of `e` and `f`. In particular, if `S` contains
the divided powers of an element `y`, it contains those of its Weyl transform.

The statements take `S` in any `NonUnitalSubringClass`, for instance a `Subring` or a `Subalgebra`.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.exists_map_expAd_apply_eq_sum`: the formula above.
* `TauCeti.UniversalEnvelopingAlgebra.map_expAd_mem`: `exp (ad x)` maps `S` into itself.
* `IsSl2Triple.map_weylAut_mem`: the Weyl automorphism maps `S` into itself.
* `IsSl2Triple.dividedPower_ι_weylAut_mem`: `S` contains the divided powers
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

variable {x : L} (hx : ∀ y, ∃ k, (ad ℚ L x ^ k) y = 0)

/-- **The automorphism of `U(L)` induced by the inner automorphism `exp (ad x)` of `L`**: for every
`u` there is a bound beyond which the truncations of `∑ₙ ∑_{i + j = n} (-1)ʲ x⁽ⁱ⁾ u x⁽ʲ⁾` equal its
value at `u`. -/
theorem exists_map_expAd_apply_eq_sum (u : U) :
    ∃ N, ∀ k ≥ N, map ℚ (expAd x hx).toLieHom u = ∑ n ∈ range k, ∑ p ∈ antidiagonal n,
      (-1 : ℤ) ^ p.2 • (dividedPower p.1 (ιU x) * u * dividedPower p.2 (ιU x)) := by
  obtain ⟨N, hN⟩ := exists_ad_ι_pow_apply_eq_zero hx u
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [map_expAd_eq_locallyNilpotentExp,
    locallyNilpotentExp_apply_eq_sum _ _ (pow_map_zero_of_le hk hN)]
  exact sum_congr rfl fun n _ ↦ by
    rw [← dividedPower_ad_apply, dividedPower_def, LinearMap.smul_apply]

variable {σ : Type*} [SetLike σ (_root_.UniversalEnvelopingAlgebra ℚ L)]
  [NonUnitalSubringClass σ (_root_.UniversalEnvelopingAlgebra ℚ L)]

/-- **A subring containing the divided powers of `x` is stable under `exp (ad x)`.** -/
theorem map_expAd_mem {S : σ} (hS : ∀ n, dividedPower n (ιU x) ∈ S) {u : U} (hu : u ∈ S) :
    map ℚ (expAd x hx).toLieHom u ∈ S := by
  obtain ⟨N, hN⟩ := exists_map_expAd_apply_eq_sum hx u
  rw [hN N le_rfl]
  exact sum_mem fun n _ ↦ sum_mem fun p _ ↦
    zsmul_mem (mul_mem (mul_mem (hS _) hu) (hS _)) _

variable {h e f : L} (t : IsSl2Triple h e f) (he : ∀ y, ∃ k, (ad ℚ L e ^ k) y = 0)
  (hf : ∀ y, ∃ k, (ad ℚ L f ^ k) y = 0)

/-- **A subring containing the divided powers of `e` and `f` is stable under the Weyl
automorphism** of the `sl₂` triple `(h, e, f)`. -/
theorem _root_.IsSl2Triple.map_weylAut_mem {S : σ} (hSe : ∀ n, dividedPower n (ιU e) ∈ S)
    (hSf : ∀ n, dividedPower n (ιU f) ∈ S) {u : U} (hu : u ∈ S) :
    map ℚ (weylAut t he hf).toLieHom u ∈ S := by
  have hf' : ∀ y, ∃ k, (ad ℚ L (-f) ^ k) y = 0 := fun y ↦
    (hf y).imp fun _ ↦ ad_neg_pow_apply_eq_zero_iff.mpr
  have hSf' (n : ℕ) : dividedPower n (ιU (-f)) ∈ S := by
    rw [map_neg, dividedPower_neg_mem_iff]
    exact hSf n
  have hw : (weylAut t he hf).toLieHom =
      (expAd e he).toLieHom.comp ((expAd (-f) hf').toLieHom.comp (expAd e he).toLieHom) :=
    LieHom.ext fun y ↦ weylAut_apply he hf t y
  rw [hw, map_comp, map_comp]
  exact map_expAd_mem he hSe (map_expAd_mem hf' hSf' (map_expAd_mem he hSe hu))

/-- **Divided powers of Weyl transforms.** A subring containing the divided powers of `e` and `f`
and the `n`-th divided power of `y` contains the `n`-th divided power of the image of `y` under
the Weyl automorphism of the `sl₂` triple `(h, e, f)`. -/
theorem _root_.IsSl2Triple.dividedPower_ι_weylAut_mem {S : σ}
    (hSe : ∀ n, dividedPower n (ιU e) ∈ S) (hSf : ∀ n, dividedPower n (ιU f) ∈ S)
    {y : L} {n : ℕ} (hy : dividedPower n (ιU y) ∈ S) :
    dividedPower n (ιU (weylAut t he hf y)) ∈ S := by
  have := t.map_weylAut_mem he hf hSe hSf hy
  rwa [map_dividedPower, map_ι] at this

end TauCeti.UniversalEnvelopingAlgebra
