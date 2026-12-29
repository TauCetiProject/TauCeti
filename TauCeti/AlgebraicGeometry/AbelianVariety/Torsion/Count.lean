/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Degree
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Etale
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.SeparablePoints
import TauCeti.GroupTheory.FiniteAbelian.InvariantFactors

/-!
# Counting the geometric torsion points of an abelian variety

Let `A` be an abelian variety over a field `K` and `n` an integer which is nonzero in `K`. The
scheme-theoretic kernel `A[n]` of multiplication by `n` is finite étale over `K`, so its points
over any separably closed extension `Ω` of `K`, such as the separable closure `K^sep`, are as many
as its rank (`TauCeti.GroupScheme.natCard_ker_zpowGroupHom_of_isSepClosed`), which is the degree of
`[n]`. Thus the group `A(Ω)[n]` has exactly `deg [n]` elements
(`AbelianVariety.natCard_torsionBy_geometricPoints`).

Applying this count at every divisor `d` of `n`, the structure criterion for `n`-torsion groups
(`TauCeti.AddCommGroup.nonempty_torsionBy_addEquiv_pi_zmod_iff`) shows that `A(Ω)[n]` is free
of rank `r` over `ℤ/n` exactly when `deg [d] = d ^ r` for every `d ∣ n`
(`AbelianVariety.nonempty_torsionBy_addEquiv_iff_deg_mulBy`).
Since `deg [d] = |d| ^ (2 dim A)` (`TauCeti.AlgebraicGeometry.AbelianVariety.deg_mulBy_of_dim_eq`),
this gives the classical structure `A(Ω)[n] ≅ (ℤ/n)^{2 dim A}` in every characteristic not
dividing `n` (`AbelianVariety.nonempty_torsionBy_geometricPoints_addEquiv_pi_zmod`). At a prime
`ℓ` nonzero in `K` the rank is that of the Tate module,
`TauCeti.AlgebraicGeometry.AbelianVariety.pow_finrank_tateModule`.

## Main results

* `AbelianVariety.natCard_torsionBy_geometricPoints`: `#A(Ω)[n] = deg [n]` when `(n : K) ≠ 0` and
  `Ω` is a separably closed extension of `K`.
* `AbelianVariety.nonempty_torsionBy_addEquiv_iff_deg_mulBy`: `A(Ω)[n] ≅ (ℤ/n)^r` if and only
  if `deg [d] = d ^ r` for every divisor `d` of `n`.
* `AbelianVariety.nonempty_torsionBy_geometricPoints_addEquiv_pi_zmod`: `A(Ω)[n] ≅ (ℤ/n)^{2g}`
  when `A` has dimension `g` and `(n : K) ≠ 0`.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, Remark 7.3.
* The Stacks Project, Tag 03RP (5)–(7).
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] (A : AbelianVariety K) (Ω : Type u) [Field Ω] [Algebra K Ω]
  [IsSepClosed Ω]

/-- **The number of geometric `n`-torsion points is the degree of `[n]`.** For an integer `n`
nonzero in `K`, the group of points of `A` over a separably closed extension `Ω` of `K` (for
instance the separable closure) killed by `n` has exactly `deg [n]` elements, since the
scheme-theoretic kernel of `[n]` is finite étale of that rank. -/
theorem natCard_torsionBy_geometricPoints {n : ℤ} (hn : (n : K) ≠ 0) :
    Nat.card (AddSubgroup.torsionBy (A.Points Ω) n) = deg (mulBy A n) := by
  let G := CommGrp.mk A.toOver
  have hn₀ : n ≠ 0 := by rintro rfl; exact hn Int.cast_zero
  have := A.isFinite_torsion_hom hn₀
  have := GroupScheme.etale_torsion_hom_of_intCast_ne_zero G hn
  -- The `n`-torsion of the geometric points is the kernel of the `n`-th power map on the points
  -- of `A` above `x`, which has as many elements as the rank of the finite étale `A[n]`.
  let x := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  have hpoints := GroupScheme.natCard_ker_zpowGroupHom_of_isSepClosed G n x
  rw [ker_zpowGroupHom_eq_torsionBy] at hpoints
  -- `A[n]` is the kernel of `[n]`, so its rank is `deg [n]`.
  rw [← A.finrank_torsion_eq_deg_mulBy hn₀ (x default)]
  -- The subtype of `S.toSubgroup'` is that of `S = torsionBy (A.Points Ω) n`
  -- up to unfolding `Additive`, so the two cardinalities agree definitionally.
  exact hpoints

/-- **The torsion of the geometric points is free over `ℤ/n` exactly when the degrees of
multiplication by the divisors of `n` are the right powers.** For a natural number `n` nonzero
in `K` and a separably closed extension `Ω` of `K`, `A(Ω)[n] ≅ (ℤ/n)^r` if and only if
`deg [d] = d ^ r` for every divisor `d` of `n`. -/
theorem nonempty_torsionBy_addEquiv_iff_deg_mulBy {n : ℕ} (hn : (n : K) ≠ 0) (r : ℕ) :
    Nonempty (AddSubgroup.torsionBy (A.Points Ω) (n : ℤ) ≃+ (Fin r → ZMod n)) ↔
      ∀ d : ℕ, d ∣ n → deg (mulBy A d) = d ^ r := by
  have hn₀ : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  rw [TauCeti.AddCommGroup.nonempty_torsionBy_addEquiv_pi_zmod_iff hn₀]
  refine forall₂_congr fun d hd ↦ ?_
  have hd : ((d : ℤ) : K) ≠ 0 := by
    rw [Int.cast_natCast]
    exact ne_zero_of_dvd_ne_zero hn (Nat.cast_dvd_cast hd)
  rw [A.natCard_torsionBy_geometricPoints Ω hd]

/-- **The geometric torsion of an abelian variety.** If `A` has dimension `g`, then for every
separably closed extension `Ω` of `K` and every natural number `n` nonzero in `K`, the group
`A(Ω)[n]` is isomorphic to `(ℤ/n)^{2g}`. -/
theorem nonempty_torsionBy_geometricPoints_addEquiv_pi_zmod {g : ℕ} (hg : A.dim = g) {n : ℕ}
    (hn : (n : K) ≠ 0) :
    Nonempty (AddSubgroup.torsionBy (A.Points Ω) (n : ℤ) ≃+ (Fin (2 * g) → ZMod n)) := by
  rw [A.nonempty_torsionBy_addEquiv_iff_deg_mulBy Ω hn]
  intro d _
  rw [A.deg_mulBy_of_dim_eq hg, Int.natAbs_natCast]

end TauCeti.AlgebraicGeometry.AbelianVariety
