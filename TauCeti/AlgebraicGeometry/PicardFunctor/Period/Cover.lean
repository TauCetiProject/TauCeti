/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Period
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# The index of a finite flat cover of a curve

Let `X` and `Y` be proper schemes of dimension at most one over a field `k`, and let
`π : X ⟶ Y` be a finite flat morphism over `k` of constant rank `n`. The inverse image `π⁻¹ D` of
an effective Cartier divisor `D` on `Y` is an effective Cartier divisor on `X`, because `π` is
flat, and it has degree `n · deg D` over `k`, because `π⁻¹ D ⟶ D` is finite flat of rank `n`
(`AlgebraicGeometry.Scheme.IdealSheafData.finrank_comap_subschemeι_comp`). So the degrees of the
`k`-rational divisors on `Y`, multiplied by `n`, are degrees of `k`-rational divisors on `X`, and

`index(X) ∣ n · index(Y)`

(`TauCeti.AlgebraicGeometry.curveIndex_dvd_mul_curveIndex_of_finrank_eq`).

In particular, a cover of degree `n` of a curve of index one, such as `ℙ¹_k` or any smooth curve
with a rational point (`TauCeti.AlgebraicGeometry.curveIndex_eq_one_of_comp_eq_id`), has index
dividing `n`. If such a cover also carries a `k`-rational divisor whose degree is prime to `n`, it
has index one (`TauCeti.AlgebraicGeometry.curveIndex_eq_one_of_finrank_eq_of_coprime`). For a
hyperelliptic curve, a double cover `π : X ⟶ ℙ¹_k`, this says that a rational divisor of odd
degree forces index one: the fibres of `π` over rational points are rational divisors of degree
two.

## References

* B. Poonen, M. Stoll, *The Cassels–Tate pairing on polarized abelian varieties*, Ann. of Math.
  150 (1999), Section 8, for the index of a curve.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 7.3, for the degree of the inverse
  image of a divisor along a finite morphism of curves.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
  [IsProper f] [RelativeDimensionLE 1 f] [IsProper g] [RelativeDimensionLE 1 g]
  (π : X ⟶ Y) [IsFinite π] [Flat π]

/-- **The index of a finite flat cover.** Let `π : X ⟶ Y` be a finite flat morphism of constant
rank `n` between proper curves over `k`. Then the index of `X` divides `n` times the index of `Y`:
the inverse image of a `k`-rational divisor of degree `d` on `Y` is a `k`-rational divisor of
degree `n * d` on `X`. -/
theorem curveIndex_dvd_mul_curveIndex_of_finrank_eq (hπ : π ≫ g = f) {n : ℕ}
    (hn : ∀ y, π.finrank y = n) : curveIndex f ∣ n * curveIndex g := by
  have hle : curveIndexSubgroup g ≤
      (curveIndexSubgroup f).comap (AddMonoidHom.mulLeft (n : ℤ)) := by
    rw [curveIndexSubgroup_le_iff]
    intro d hd
    obtain ⟨I, hI, rfl⟩ := (nonempty_relativeEffectiveCartierDegreeSubfunctor_obj_id_iff g).1 hd
    have : IsFinite (I.subschemeι ≫ g) := hI.isFinite_subschemeι_comp
    rw [AddSubgroup.mem_comap, AddMonoidHom.coe_mulLeft, ← Nat.cast_mul,
      ← I.finrank_comap_subschemeι_comp g π hn default, hπ]
    exact natCast_mem_curveIndexSubgroup f
      ((nonempty_relativeEffectiveCartierDegreeSubfunctor_obj_id_iff f).2 ⟨_, hI.comap π, rfl⟩)
  have h := hle ((curveIndex_dvd_iff g).1 dvd_rfl)
  rw [AddSubgroup.mem_comap, AddMonoidHom.coe_mulLeft, ← Nat.cast_mul,
    ← curveIndex_dvd_iff] at h
  exact Int.natCast_dvd_natCast.mp h

/-- **A cover with a divisor of degree prime to its rank has index one.** Let `π : X ⟶ Y` be a
finite flat morphism of constant rank `n` between proper curves over `k`, where `Y` has index one,
for instance `Y = ℙ¹_k`. If `X` carries an effective Cartier divisor whose degree over `k` is prime
to `n`, then `X` has index one. For a double cover of `ℙ¹_k`, a rational divisor of odd degree
suffices. -/
theorem curveIndex_eq_one_of_finrank_eq_of_coprime (hπ : π ≫ g = f) {n : ℕ}
    (hn : ∀ y, π.finrank y = n) (hg : curveIndex g = 1) {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hd : ((I.subschemeι ≫ f).finrank default).Coprime n) :
    curveIndex f = 1 := by
  have h := curveIndex_dvd_mul_curveIndex_of_finrank_eq f g π hπ hn
  rw [hg, mul_one] at h
  exact Nat.dvd_one.mp
    (hd.gcd_eq_one ▸ Nat.dvd_gcd (curveIndex_dvd_finrank_of_isEffectiveCartier f hI) h)

end

end TauCeti.AlgebraicGeometry
