/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EulerProduct.SymPower
public import TauCeti.NumberTheory.ModularForms.Newforms.Satake

/-!
# Symmetric power Euler factors of newforms

For a newform `f` of level `N`, weight `k` and nebentypus `χ` with Satake parameters
`{α_p, β_p}` at `p` (`HeckeRing.GL2.Newform.satakeParameters`), the Euler factor of the `n`-th
symmetric power at a prime `p ∤ N` is `TauCeti.symPowerEulerFactor n α_p β_p (p ^ (-s))`; at every
`p` this file uses the factor built from the Satake parameters, without identifying it with the
local factor of the `n`-th symmetric power at primes dividing `N`. Since the Satake
parameters have sum `a_p` and product `χ(p) p ^ (k - 1)`, this factor is a polynomial in these two
numbers and does not depend on the order of the parameters
(`TauCeti.symPowerEulerFactor_eq_of_pair_eq`). This file records it for `n = 1` and `n = 2`, and
identifies the Euler product of the first symmetric power with the `L`-series of `f`.

## Main results

* `HeckeRing.GL2.Newform.symPowerEulerFactor_one_of_satakeParameters_eq_pair`: for `n = 1` the
  factor is the Euler factor `1 - a_p x + χ(p) p ^ (k - 1) x ^ 2` of `L(s, f)`.
* `HeckeRing.GL2.Newform.symPowerEulerFactor_two_of_satakeParameters_eq_pair`: the symmetric
  square factor in terms of `a_p` and `χ(p) p ^ (k - 1)`.
* `HeckeRing.GL2.Newform.LSeries_eulerProduct_hasProd_symPowerEulerFactor_one`: the Euler product
  of the first symmetric power factors is `L(s, f)` for `Re s > (k + 1) / 2`.

## References

* J. Newton, J. A. Thorne, *Symmetric power functoriality for holomorphic modular forms*,
  Publ. Math. IHÉS **134** (2021), 1–116, p. 2.
-/

public section

open UpperHalfPlane TauCeti

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **The first symmetric power Euler factor of a newform** is its `GL₂` Euler factor:
if `{α, β}` are the Satake parameters of `f` at `p`, then
`symPowerEulerFactor 1 α β x = 1 - a_p x + χ(p) p ^ (k - 1) x ^ 2`. -/
theorem symPowerEulerFactor_one_of_satakeParameters_eq_pair (f : Newform N k) {p : ℕ}
    {α β : ℂ} (h : f.satakeParameters p = {α, β}) (x : ℂ) :
    symPowerEulerFactor 1 α β x =
      1 - (qExpansion 1 f.toCuspForm).coeff p * x +
        f.dirichletLift p * (p : ℂ) ^ (k - 1) * x ^ 2 := by
  obtain ⟨hs, hp⟩ := (f.satakeParameters_eq_pair_iff p).1 h
  rw [symPowerEulerFactor_one, hs, hp]

/-- **The symmetric square Euler factor of a newform**: if `{α, β}` are the Satake parameters of
`f` at `p`, then with `c = χ(p) p ^ (k - 1)`,
`symPowerEulerFactor 2 α β x = 1 - (a_p ^ 2 - c) x + c (a_p ^ 2 - c) x ^ 2 - c ^ 3 x ^ 3`. -/
theorem symPowerEulerFactor_two_of_satakeParameters_eq_pair (f : Newform N k) {p : ℕ}
    {α β : ℂ} (h : f.satakeParameters p = {α, β}) (x : ℂ) :
    symPowerEulerFactor 2 α β x =
      1 - ((qExpansion 1 f.toCuspForm).coeff p ^ 2 - f.dirichletLift p * (p : ℂ) ^ (k - 1)) * x +
        f.dirichletLift p * (p : ℂ) ^ (k - 1) *
          ((qExpansion 1 f.toCuspForm).coeff p ^ 2 - f.dirichletLift p * (p : ℂ) ^ (k - 1)) *
            x ^ 2 -
        (f.dirichletLift p * (p : ℂ) ^ (k - 1)) ^ 3 * x ^ 3 := by
  obtain ⟨hs, hp⟩ := (f.satakeParameters_eq_pair_iff p).1 h
  rw [symPowerEulerFactor_two, hs, hp]

/-- **The Euler product of the first symmetric power is `L(s, f)`**: for any choice of the
Satake parameters `{α p, β p}` of `f` at every prime `p`,
`∏_p symPowerEulerFactor 1 (α p) (β p) (p ^ (-s))⁻¹ = L(s, f)` for `Re s > (k + 1) / 2`. -/
theorem LSeries_eulerProduct_hasProd_symPowerEulerFactor_one (f : Newform N k)
    (α β : ℕ → ℂ) (hαβ : ∀ p : ℕ, p.Prime → f.satakeParameters p = {α p, β p}) {s : ℂ}
    (hs : ((k : ℝ) + 1) / 2 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (symPowerEulerFactor 1 (α p) (β p) ((p : ℂ) ^ (-s)))⁻¹)
      (LSeries (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) s) := by
  convert f.LSeries_eulerProduct_hasProd_satakeParameters hs using 3 with p
  rw [prod_map_one_sub_mul_satakeParameters,
    symPowerEulerFactor_one_of_satakeParameters_eq_pair f (hαβ p p.prop)]

end HeckeRing.GL2.Newform
