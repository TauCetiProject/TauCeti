/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.TangentSpace
import TauCeti.AlgebraicGeometry.FiniteEtale.Splitting
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.GroupTheory.FiniteAbelian.InvariantFactors

/-!
# Counting the geometric torsion points of an abelian variety

Let `A` be an abelian variety over a field `K` and `n` an integer which is nonzero in `K`. The
scheme-theoretic kernel `A[n]` of multiplication by `n` is finite étale over `K`, so its points
over the separable closure `K^sep` are as many as its rank, which is the degree of `[n]`. Thus
the group `A(K^sep)[n]` has exactly `deg [n]` elements
(`AbelianVariety.natCard_torsionBy_geometricPoints`).

Since the degree is multiplicative, `deg [m n] = deg [m] · deg [n]`, the count at every divisor of
`n` decides the structure of `A(K^sep)[n]`: it is free of rank `r` over `ℤ/n` exactly when
`deg [d] = d ^ r` for every `d ∣ n` (`AbelianVariety.nonempty_torsionBy_addEquiv_iff_deg_mulBy`).
Once `deg [n] = n ^ (2 dim A)` is known, this gives the classical rank `2 dim A`; the count here
does not use the theorem of the cube. At a prime `ℓ` nonzero in `K` the rank is that of the Tate
module, `TauCeti.AlgebraicGeometry.AbelianVariety.pow_finrank_tateModule`.

## Main results

* `AbelianVariety.deg_mulBy_mul`, `AbelianVariety.deg_mulBy_pow`: the degree of
  multiplication is multiplicative.
* `AbelianVariety.natCard_torsionBy_geometricPoints`: `#A(K^sep)[n] = deg [n]` when `(n : K) ≠ 0`.
* `AbelianVariety.nonempty_torsionBy_addEquiv_iff_deg_mulBy`: `A(K^sep)[n] ≅ (ℤ/n)^r` if and only
  if `deg [d] = d ^ r` for every divisor `d` of `n`.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, Remark 7.3.
* The Stacks Project, Tag 03RP (5)–(7).
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] (A : AbelianVariety K)

/-! ### Multiplicativity of the degree of `[n]` -/

/-- The degree of multiplication is multiplicative: `deg [m n] = deg [m] · deg [n]`. -/
theorem deg_mulBy_mul (m n : ℤ) :
    deg (mulBy A (m * n)) = deg (mulBy A m) * deg (mulBy A n) := by
  rw [mulBy_mul, deg_comp _ _ le_rfl, mul_comm]

/-- The degree of multiplication by a power is the power of the degree. -/
theorem deg_mulBy_pow (n : ℤ) (k : ℕ) : deg (mulBy A (n ^ k)) = deg (mulBy A n) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, deg_mulBy_mul, ih, pow_succ]

/-! ### Counting torsion points -/

/-- **The number of geometric `n`-torsion points is the degree of `[n]`.** For an integer `n`
nonzero in `K`, the group of points of `A` over the separable closure killed by `n` has exactly
`deg [n]` elements, since the scheme-theoretic kernel of `[n]` is finite étale of that rank. -/
theorem natCard_torsionBy_geometricPoints {n : ℤ} (hn : (n : K) ≠ 0) :
    Nat.card (AddSubgroup.torsionBy A.geometricPoints n) = deg (mulBy A n) := by
  let G := CommGrp.mk A.toOver
  have := A.isFinite_torsion_hom_of_intCast_ne_zero hn
  have := GroupScheme.etale_torsion_hom_of_intCast_ne_zero G hn
  -- The geometric points of `A[n]` are the `n`-torsion of the geometric points of `A`.
  have hpoints := Nat.card_congr (GroupScheme.torsionPointsMulEquiv G n
    (Over.mk (Spec.algebraMap K (SeparableClosure K)))).toEquiv
  rw [ker_zpowGroupHom_eq_torsionBy] at hpoints
  -- `A[n]` is the kernel of `[n]`, a finite étale scheme whose rank is `deg [n]`.
  have hdeg := deg_eq_finrank_kernel (A.isIsogeny_mulBy_of_ne_zero hn)
  rw [← intCast_asHom_eq_mulBy_hom, ← GroupScheme.torsion_eq_kernel] at hdeg
  exact hpoints.symm.trans (((GroupScheme.torsion G n).X.hom.natCard_hom_eq_finrank_of_isSepClosed
    (SeparableClosure K) (IsLocalRing.closedPoint K)).trans hdeg.symm)

/-- **The torsion of the geometric points is free over `ℤ/n` exactly when the degrees of
multiplication by the divisors of `n` are the right powers.** For a natural number `n` nonzero
in `K`, `A(K^sep)[n] ≅ (ℤ/n)^r` if and only if `deg [d] = d ^ r` for every divisor `d` of `n`. -/
theorem nonempty_torsionBy_addEquiv_iff_deg_mulBy {n : ℕ} (hn : (n : K) ≠ 0) (r : ℕ) :
    Nonempty (AddSubgroup.torsionBy A.geometricPoints (n : ℤ) ≃+ (Fin r → ZMod n)) ↔
      ∀ d : ℕ, d ∣ n → deg (mulBy A d) = d ^ r := by
  have hn₀ : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  rw [TauCeti.AddCommGroup.nonempty_torsionBy_addEquiv_pi_zmod_iff hn₀]
  refine forall₂_congr fun d hd ↦ ?_
  have hd : ((d : ℤ) : K) ≠ 0 := by
    rw [Int.cast_natCast]
    exact fun h ↦ hn (by obtain ⟨c, rfl⟩ := hd; rw [Nat.cast_mul, h, zero_mul])
  rw [A.natCard_torsionBy_geometricPoints hd]

end TauCeti.AlgebraicGeometry.AbelianVariety
