/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Existence
public import TauCeti.Algebra.AlgebraicGroup.Torus.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.Solvable.MaximalTorus

/-!
# Conjugacy of maximal tori

Over an algebraically closed field `k` of characteristic zero, any two maximal tori of an affine
group `G` of finite type are conjugate by a rational point (Milne, Theorem 17.10). The group may
be disconnected and need not be reduced. Applied to a closed subgroup `B` of `G`, which is again
such a group, this says that two maximal tori of `G` contained in `B` are conjugate by a rational
point of `B`.

The argument is Milne's. A maximal torus `T` lies in a Borel subgroup `B`
(`TauCeti.HopfIdeal.IsMaximalTorus.exists_isBorelOverAlgClosed_le`), any two Borel subgroups are
conjugate (`TauCeti.HopfIdeal.IsBorelOverAlgClosed.exists_conjugate_eq`), and a maximal torus of
`G` contained in `B` is a maximal torus of `B` (`TauCeti.HopfIdeal.IsMaximalTorus.map_of_le`).
The maximal tori of the connected solvable group `B` are conjugate by a rational point of `B`
(`TauCeti.HopfIdeal.IsMaximalTorus.exists_eq_conjugate`).

Two consequences describe the rational points `N_G(T)(k)` of the normalizer of a maximal torus
`T`: the rational points fixing the Hopf ideal of `T` under conjugation, that is, its stabilizer
for the action `TauCeti.HopfIdeal.instMulAction`.

* `N_G(T)(k)` permutes transitively the Borel subgroups that contain `T`.
* For a closed subgroup `B`, for example a Borel subgroup, `N_G(T)(k)` permutes transitively the
  cosets `gB(k)` in `G(k)/B(k)` fixed by `T`. The coset `gB` is fixed by `T` exactly when
  `g⁻¹Tg ⊆ B` (`CommHopfAlgCat.smul_comp_representedQuotientProjection_eq_iff_conjugate_le`), and
  over an algebraically closed field the rational points of a scheme representing `G/B` are the
  cosets `G(k)/B(k)` (`CommHopfAlgCat.representedQuotientRationalPointsEquiv`).

That the `T`-fixed cosets correspond bijectively to the Borel subgroups containing `T` needs
`N_G(B) = B` (Milne, Theorem 17.48) and is not proved here.

Coordinate rings reverse arrows: a closed subgroup is cut out by a Hopf ideal, a larger subgroup
has a smaller ideal, and `I.conjugate g` cuts out `g T g⁻¹` when `I` cuts out `T`.

## Main declarations

* `TauCeti.HopfIdeal.IsMaximalTorus.exists_conjugate_eq`: any two maximal tori are conjugate.
* `TauCeti.HopfIdeal.IsMaximalTorus.exists_mem_quotientPointsSubgroup_conjugate_eq`: two maximal
  tori of `G` inside a closed subgroup are conjugate by one of its rational points.
* `TauCeti.HopfIdeal.IsMaximalTorus.isMaximalTorus_iff_exists_eq_conjugate`: the maximal tori are
  exactly the conjugates of any one of them.
* `TauCeti.HopfIdeal.IsMaximalTorus.exists_mem_stabilizer_conjugate_eq`: the normalizer of a
  maximal torus permutes transitively the Borel subgroups containing it.
* `TauCeti.HopfIdeal.IsMaximalTorus.exists_mem_stabilizer_smul_mk_eq`: the normalizer of a
  maximal torus `T` permutes transitively the cosets of a closed subgroup fixed by `T`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 16.33(d) and Theorem 17.10.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Corollary 11.3.
-/

public section

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
variable {H : FiniteTypeCommHopfAlgCat.{u, u} k} {B C I J : HopfIdeal k H}

omit [IsAlgClosed k] in
/-- The maximal tori of `G` contained in a Borel subgroup are conjugate: they are maximal tori of
the connected solvable Borel subgroup, where the decomposition theorem applies. -/
private theorem IsBorelOverAlgClosed.exists_conjugate_eq_of_isMaximalTorus
    (hB : IsBorelOverAlgClosed k H B) (hI : IsMaximalTorus k H.obj I)
    (hJ : IsMaximalTorus k H.obj J) (hBI : B ≤ I) (hBJ : B ≤ J) :
    ∃ g : WithConv (H →ₐ[k] k), I.conjugate g = J := by
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff k H B).mp hB).1
  have hB' := ((isBorelOverAlgClosed_iff k H B).mp hB).2.prop
  have := geometricallyConnectedCommHopfAlgProperty.connectedSpace hB'.geometricallyConnected
  have := hB'.geometricallySolvable.isSolvable
  obtain ⟨b, -, hb⟩ := (hI.map_of_le hBI).exists_eq_conjugate (hJ.map_of_le hBJ)
  simpa only [comapOfSurjective_map_mkBialgHom hBI, comapOfSurjective_map_mkBialgHom hBJ] using
    exists_conjugate_eq_comapOfSurjective _ _ _
      (Bialgebra.Quotient.mkBialgHom_surjective B.toIdeal) ⟨b, hb.symm⟩

/-- **Conjugacy of maximal tori** (Milne, Theorem 17.10). Over an algebraically closed field of
characteristic zero, any two maximal tori of an affine group of finite type are conjugate by a
rational point. The group need not be connected or reduced. -/
theorem IsMaximalTorus.exists_conjugate_eq (hI : IsMaximalTorus k H.obj I)
    (hJ : IsMaximalTorus k H.obj J) : ∃ g : WithConv (H →ₐ[k] k), I.conjugate g = J := by
  obtain ⟨B, hBI, hB⟩ := hI.exists_isBorelOverAlgClosed_le
  obtain ⟨C, hCJ, hC⟩ := hJ.exists_isBorelOverAlgClosed_le
  obtain ⟨g, rfl⟩ := hB.exists_conjugate_eq hC
  -- `g⁻¹ J g` is a maximal torus in `B`, as `J` is one in `g B g⁻¹`.
  have hBJ : B ≤ J.conjugate g⁻¹ := (conjugate_le_iff_le_conjugate_inv B J g).mp hCJ
  obtain ⟨b, hb⟩ := hB.exists_conjugate_eq_of_isMaximalTorus hI (hJ.conjugate g⁻¹) hBI hBJ
  exact ⟨g * b, by rw [conjugate_mul, hb, conjugate_conjugate_inv]⟩

/-- **Maximal tori in a closed subgroup are conjugate by one of its points.** Over an
algebraically closed field of characteristic zero, two maximal tori of `G` contained in a closed
subgroup `B`, for example a Borel subgroup, are conjugate by a rational point of `B`. In Hopf ideal
order, `B ≤ I` says that the subgroup cut out by `B` contains the torus cut out by `I`. -/
theorem IsMaximalTorus.exists_mem_quotientPointsSubgroup_conjugate_eq
    (hI : IsMaximalTorus k H.obj I) (hJ : IsMaximalTorus k H.obj J) (hBI : B ≤ I) (hBJ : B ≤ J) :
    ∃ b ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k),
      I.conjugate b = J := by
  let π := Bialgebra.Quotient.mkBialgHom (R := k) B.toIdeal
  obtain ⟨b, hb⟩ := (hI.map_of_le hBI).exists_conjugate_eq (hJ.map_of_le hBJ)
  refine ⟨CommHopfAlgCat.quotientPointsHom H.obj B (CommAlgCat.of k k) b,
    CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup H.obj B (CommAlgCat.of k k) b, ?_⟩
  -- Pull the conjugacy in `B` back to `G` along the quotient map.
  have h := congrArg
    (fun K : HopfIdeal k (FiniteTypeCommHopfAlgCat.quotient H B) ↦
      K.comapOfSurjective π (CommHopfAlgCat.mkQuotient_surjective H.obj B)) hb
  rw [← conjugate_comapOfSurjective, comapOfSurjective_map_mkBialgHom hBI,
    comapOfSurjective_map_mkBialgHom hBJ] at h
  rw [CommHopfAlgCat.quotientPointsHom_apply H.obj B (CommAlgCat.of k k) b]
  exact h

/-- **The maximal tori are exactly the conjugates of any one of them.** Over an algebraically
closed field of characteristic zero, once `I` cuts out a maximal torus of an affine group of finite
type, a Hopf ideal cuts out a maximal torus exactly when it is a conjugate of `I` by a rational
point. -/
theorem IsMaximalTorus.isMaximalTorus_iff_exists_eq_conjugate (hI : IsMaximalTorus k H.obj I)
    (J : HopfIdeal k H) :
    IsMaximalTorus k H.obj J ↔ ∃ g : WithConv (H →ₐ[k] k), J = I.conjugate g :=
  ⟨fun hJ ↦ (hI.exists_conjugate_eq hJ).imp fun _ hg ↦ hg.symm,
    fun ⟨g, hg⟩ ↦ hg ▸ hI.conjugate g⟩

omit [IsAlgClosed k] in
/-- **The normalizer of a maximal torus permutes transitively the Borel subgroups containing it.**
Over an algebraically closed field of characteristic zero, let `I` cut out a maximal torus `T` and
let `B` and `C` be Borel subgroups containing `T`. Then there exists a rational point `n` of the
normalizer of `T`, that is, a point fixing `I` under conjugation, with `n B n⁻¹ = C`. -/
theorem IsMaximalTorus.exists_mem_stabilizer_conjugate_eq (hI : IsMaximalTorus k H.obj I)
    (hB : IsBorelOverAlgClosed k H B) (hC : IsBorelOverAlgClosed k H C) (hBI : B ≤ I)
    (hCI : C ≤ I) :
    ∃ n ∈ MulAction.stabilizer (WithConv (H →ₐ[k] k)) I, B.conjugate n = C := by
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff k H B).mp hB).1
  obtain ⟨g, rfl⟩ := hB.exists_conjugate_eq hC
  -- `g T g⁻¹` and `T` are maximal tori of `g B g⁻¹`, conjugate by one of its points `c`.
  obtain ⟨c, hc, hcI⟩ := (hI.conjugate g).exists_mem_quotientPointsSubgroup_conjugate_eq hI
    (conjugate_mono g hBI) hCI
  refine ⟨c * g, ?_, ?_⟩
  · rw [MulAction.mem_stabilizer_iff, smul_eq_conjugate, conjugate_mul, hcI]
  · rw [conjugate_mul, conjugate_eq_self_of_mem_quotientPointsSubgroup _ hc]

/-- **The normalizer of a maximal torus permutes transitively the fixed cosets.** Over an
algebraically closed field of characteristic zero, let `I` cut out a maximal torus `T` of `G`, and
let `B` be a closed subgroup, for example a Borel subgroup. The coset `gB(k)` is fixed by `T`
exactly when `g⁻¹ T g ⊆ B`, which in Hopf ideal order is `B.conjugate g ≤ I`. Any two such cosets
in `G(k) ⧸ B(k)` are carried onto each other by a rational point of the normalizer of `T`, a point
fixing `I` under conjugation. -/
theorem IsMaximalTorus.exists_mem_stabilizer_smul_mk_eq
    (hI : IsMaximalTorus k H.obj I) {g₁ g₂ : WithConv (H →ₐ[k] k)}
    (h₁ : B.conjugate g₁ ≤ I) (h₂ : B.conjugate g₂ ≤ I) :
    ∃ n ∈ MulAction.stabilizer (WithConv (H →ₐ[k] k)) I,
      n • (QuotientGroup.mk g₁ : WithConv (H →ₐ[k] k) ⧸
          CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k)) =
        QuotientGroup.mk g₂ := by
  -- `g₁⁻¹ T g₁` and `g₂⁻¹ T g₂` are maximal tori of `B`, conjugate by one of its points `b`.
  have hB₁ : B ≤ I.conjugate g₁⁻¹ := (conjugate_le_iff_le_conjugate_inv B I g₁).mp h₁
  have hB₂ : B ≤ I.conjugate g₂⁻¹ := (conjugate_le_iff_le_conjugate_inv B I g₂).mp h₂
  obtain ⟨b, hb, hbI⟩ := (hI.conjugate g₁⁻¹).exists_mem_quotientPointsSubgroup_conjugate_eq
    (hI.conjugate g₂⁻¹) hB₁ hB₂
  refine ⟨g₂ * b * g₁⁻¹, ?_, ?_⟩
  · rw [MulAction.mem_stabilizer_iff, smul_eq_conjugate, conjugate_mul, conjugate_mul, hbI,
      conjugate_conjugate_inv]
  · rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul, inv_mul_cancel_right,
      mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem hb

end TauCeti.HopfIdeal
