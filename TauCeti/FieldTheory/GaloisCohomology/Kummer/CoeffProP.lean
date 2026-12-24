/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Coefficients
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ProP.FixedPoints

/-!
# Pro-`ℓ` subgroups of the absolute Galois group fix the `ℓ`-th roots of unity

Let `K` be a field and `ℓ` a prime. A pro-`ℓ` subgroup `P` of the absolute Galois group
`G_K = Gal(Kˢ/K)` acts trivially on the `ℓ`-th roots of unity `μ_ℓ(Kˢ)`
(`TauCeti.smul_kummerCoeff_eq_self_of_isProP`): if `ℓ` is invertible in `K`, then `μ_ℓ` has order
`ℓ`, and a pro-`ℓ` group acts trivially on a discrete group of order `ℓ`; if `ℓ = 0` in `K`, then
`μ_ℓ` is trivial. In particular a Sylow pro-`ℓ` subgroup of `G_K` fixes `μ_ℓ`, so for `ℓ`
invertible in `K` it is a trivial coefficient module of order `ℓ` for it; this is how the
`ℓ`-cohomological dimension of `G_K` is computed on `μ_ℓ`.

## Main results

* `TauCeti.smul_kummerCoeff_eq_self_of_isProP`: a pro-`ℓ` subgroup of `G_K` fixes `μ_ℓ(Kˢ)`.

## References

* J.-P. Serre, *Galois Cohomology*, Ch. II, §5.3, proof of Prop. 12.
-/

public section

namespace TauCeti

variable {K : Type*} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]

/-- **A pro-`ℓ` subgroup of `G_K` fixes the `ℓ`-th roots of unity**, for a prime `ℓ`. If `ℓ` is
invertible in `K`, they form a group of order `ℓ`, on which a pro-`ℓ` group acts trivially; if
`ℓ = 0` in `K`, the only `ℓ`-th root of unity is `1`. -/
theorem smul_kummerCoeff_eq_self_of_isProP {P : Subgroup (AbsoluteGaloisGroup K)}
    (hP : IsProP ℓ P) (g : P) (x : KummerCoeff K ℓ) : g • x = x := by
  rcases eq_or_ne (ℓ : K) 0 with h0 | h0
  · have : CharP K ℓ := (CharP.charP_iff_prime_eq_zero Fact.out).2 h0
    exact (subsingleton_kummerCoeff_of_charP (K := K) (n := ℓ)).elim _ _
  exact hP.smul_eq_self_of_natCard_eq (natCard_kummerCoeff (isUnit_iff_ne_zero.2 h0)) g x

end TauCeti
