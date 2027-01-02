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
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Points
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Etale
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.SeparablePoints
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections
import TauCeti.GroupTheory.FiniteAbelian.InvariantFactors

/-!
# Counting the geometric torsion points of an abelian variety

Let `A` be an abelian variety over a field `K` and `n` an integer which is nonzero in `K`. The
scheme-theoretic kernel `A[n]` of multiplication by `n` is finite étale over `K`, so its points
over any separably closed extension `Ω` of `K`, such as the separable closure `K^sep`, are as many
as its rank (`TauCeti.GroupScheme.natCard_ker_zpowGroupHom_of_isSepClosed`), which is the degree of
`[n]`. Thus the group `A(Ω)[n]` has exactly `deg [n]` elements
(`AbelianVariety.natCard_torsionBy_geometricPoints`).

If `A` has dimension `g`, then `deg [n] = |n|^{2g}`
(`TauCeti.AlgebraicGeometry.AbelianVariety.deg_mulBy_of_dim_eq`), so `A(Ω)[n]` has `|n|^{2g}`
elements. Applying this count at every divisor of `n`, the structure criterion for `n`-torsion
groups (`TauCeti.AddCommGroup.nonempty_torsionBy_addEquiv_pi_zmod_iff`) shows that `A(Ω)[n]` is free
of rank `2g` over `ℤ/n`. Invertibility of `n` in `K` cannot be dropped: in characteristic `p` the
group `E(Ω)[p]` of an elliptic curve has order `1` or `p`, although `E[p]` has rank `p²`.

## Main results

* `AbelianVariety.finite_torsionBy_points`: `A(Ω)[n]` is finite for `n ≠ 0` and every field `Ω` over
  `K`, in any characteristic.
* `AbelianVariety.natCard_torsionBy_geometricPoints`: `#A(Ω)[n] = deg [n]` when `(n : K) ≠ 0` and
  `Ω` is a separably closed extension of `K`.
* `AbelianVariety.natCard_torsionBy_geometricPoints_of_dim_eq`: `#A(Ω)[n] = |n|^{2g}` for such
  `n` and `Ω`, if `A` has dimension `g`.
* `AbelianVariety.natCard_ker_zpowGroupHom_of_dim_eq`: the same count for the rational points of `A`
  over a separably closed field.
* `AbelianVariety.nonempty_torsionBy_geometricPoints_addEquiv_pi_zmod`: `A(Ω)[n] ≅ (ℤ/n)^{2g}`.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, Remark 7.3.
* The Stacks Project, Tag 03RP (5)–(7).
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] (A : AbelianVariety K) (Ω : Type u) [Field Ω] [Algebra K Ω]
  [IsSepClosed Ω]

omit [IsSepClosed Ω] in
/-- **For each nonzero `n`, the `n`-torsion points of an abelian variety are finite in number.** For
`n ≠ 0` and every field `Ω` over `K`, in any characteristic, the group `A(Ω)[n]` is finite. -/
theorem finite_torsionBy_points {n : ℤ} (hn : n ≠ 0) :
    Finite (AddSubgroup.torsionBy (A.Points Ω) n) := by
  have hf : GroupScheme.IsIsogeny (n : CategoryTheory.End (CommGrp.mk A.toOver)).asHom.hom := by
    rw [intCast_asHom_eq_mulBy_hom]
    exact (isIsogeny_mulBy A hn).isogenyOfDegree_deg.isIsogeny
  have := hf.isFinite
  have h := GroupScheme.finite_ker_monoidHom
    (n : CategoryTheory.End (CommGrp.mk A.toOver)).asHom.hom
    (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
  rw [CommGrp.monoidHom_intCast_hom_hom_hom, ker_zpowGroupHom_eq_torsionBy] at h
  -- `A.Points Ω` is the additive group of the points of `A` above `Spec Ω ⟶ Spec K`
  exact h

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

/-- **The number of geometric `n`-torsion points.** If `A` has dimension `g` and `n` is an integer
nonzero in `K`, then `A(Ω)[n]` has `|n|^{2g}` elements for every separably closed extension `Ω`
of `K`. -/
theorem natCard_torsionBy_geometricPoints_of_dim_eq {g : ℕ} (hg : A.dim = g) {n : ℤ}
    (hn : (n : K) ≠ 0) :
    Nat.card (AddSubgroup.torsionBy (A.Points Ω) n) = n.natAbs ^ (2 * g) := by
  rw [A.natCard_torsionBy_geometricPoints Ω hn, A.deg_mulBy_of_dim_eq hg]

/-- **The number of rational `n`-torsion points.** If `A` has dimension `g` over a separably closed
field `K` and `n` is an integer nonzero in `K`, then `A` has `|n|^{2g}` rational points killed by
`n`. This is `natCard_torsionBy_geometricPoints_of_dim_eq` for `Ω = K`, stated for the sections of
`A` over `Spec K`. -/
theorem natCard_ker_zpowGroupHom_of_dim_eq [IsSepClosed K] {g : ℕ} (hg : A.dim = g) {n : ℤ}
    (hn : (n : K) ≠ 0) :
    Nat.card (zpowGroupHom n :
      (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) →* (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver)).ker =
        n.natAbs ^ (2 * g) := by
  rw [ker_zpowGroupHom_eq_torsionBy, ← A.natCard_torsionBy_geometricPoints_of_dim_eq K hg hn]
  exact Nat.card_congr ((specSectionsMulEquiv K A.toOver).toAdditive.torsionByCongr n).toEquiv

/-- **The geometric torsion of an abelian variety.** If `A` has dimension `g` and `n` is a natural
number nonzero in `K`, then `A(Ω)[n]` is isomorphic to `(ℤ/n)^{2g}` for every separably closed
extension `Ω` of `K`, such as the separable closure. -/
theorem nonempty_torsionBy_geometricPoints_addEquiv_pi_zmod {g : ℕ} (hg : A.dim = g) {n : ℕ}
    (hn : (n : K) ≠ 0) :
    Nonempty (AddSubgroup.torsionBy (A.Points Ω) (n : ℤ) ≃+ (Fin (2 * g) → ZMod n)) := by
  have hn₀ : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  rw [TauCeti.AddCommGroup.nonempty_torsionBy_addEquiv_pi_zmod_iff hn₀]
  intro d hd
  have hd : ((d : ℤ) : K) ≠ 0 := by
    rw [Int.cast_natCast]
    exact ne_zero_of_dvd_ne_zero hn (Nat.cast_dvd_cast hd)
  rw [A.natCard_torsionBy_geometricPoints_of_dim_eq Ω hg hd, Int.natAbs_natCast]

end TauCeti.AlgebraicGeometry.AbelianVariety
