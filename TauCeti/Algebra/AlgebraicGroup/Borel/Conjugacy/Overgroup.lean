/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pi
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Existence
import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order

/-!
# Borel conjugacy inside a closed overgroup

Over an algebraically closed field, two Borel subgroups of a finite-type affine group
contained in the same closed subgroup are conjugate by a rational point of that subgroup.
Consequently, a conjugator between two closed subgroups containing a chosen Borel can be
multiplied on the left by a point of the target subgroup so as to normalize the chosen Borel,
without changing the conjugate of the source subgroup.

This is the reduction from conjugacy of subgroups containing a Borel to its normalizer. All
conjugation equalities are equalities of Hopf ideals, hence of subgroup schemes, not just of
rational-point subgroups. Neither the ambient group nor the overgroup needs to be connected,
smooth, or reduced.

The Borel-conjugacy result `exists_mem_quotientPointsSubgroup_conjugate_eq` uses
`IsBorelOverAlgClosed.map_of_le` to restrict the ambient group,
`IsBorelOverAlgClosed.exists_conjugate_eq` for conjugacy there, and
`HopfIdeal.conjugate_comapOfSurjective` to transport the equality back to the ambient group.

When the Borel subgroup `B` is its own normalizer on rational points, the reduction completes:
for closed subgroups `P` and `Q` containing `B`, a rational point `g` satisfies `g⁻¹ P g ⊆ Q`
exactly when `P ⊆ Q` and `g ∈ Q(k)`, and `g P g⁻¹ = Q` exactly when `P = Q` and `g ∈ P(k)`.
These are the scheme-theoretic forms of the corresponding facts about parabolic subgroups of a
Tits system, `TauCeti.TitsSystem.conj_smul_le_iff_of_subgroupB_le` and
`TauCeti.TitsSystem.conj_smul_eq_iff_of_subgroupB_le`, whose statements and proof plan these
follow. The self-normalizing hypothesis holds for connected groups (Chevalley's normalizer
theorem); for the upper-triangular subgroup of `GLₙ₊₁` it is
`GeneralLinear.UpperTriangular.conjugate_eq_self_iff`.

## Main declarations

* `HopfIdeal.IsBorelOverAlgClosed.exists_mem_quotientPointsSubgroup_conjugate_eq`: two Borel
  subgroups in a closed subgroup are conjugate by one of its rational points.
* `HopfIdeal.IsBorelOverAlgClosed.mem_quotientPointsSubgroup_of_conjugate_le`: for a
  self-normalizing Borel `B ⊆ Q`, `g⁻¹ B g ⊆ Q` forces `g ∈ Q(k)`.
* `HopfIdeal.IsBorelOverAlgClosed.conjugate_le_iff` and
  `HopfIdeal.IsBorelOverAlgClosed.conjugate_eq_iff`: conjugation between overgroups of a
  self-normalizing Borel.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.9(b), and the Borel-conjugacy argument
  in the proof of Theorem 21.91.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §23.1 (the normalizer theorem).
-/

public section

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k]
variable {H : FiniteTypeCommHopfAlgCat.{u, u} k} {B C P Q : HopfIdeal k H}

/-- Two ambient Borel subgroups contained in a closed subgroup are conjugate by a rational
point of that closed subgroup. In Hopf ideal order, `Q ≤ B` means that the subgroup defined
by `Q` contains the subgroup defined by `B`. No reducedness of `Q` is required. -/
theorem IsBorelOverAlgClosed.exists_mem_quotientPointsSubgroup_conjugate_eq
    (hB : IsBorelOverAlgClosed k H B) (hC : IsBorelOverAlgClosed k H C)
    (hQB : Q ≤ B) (hQC : Q ≤ C) :
    ∃ q ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj Q (CommAlgCat.of k k),
      B.conjugate q = C := by
  let π := Bialgebra.Quotient.mkBialgHom (R := k) Q.toIdeal
  obtain ⟨q, hq⟩ := (hB.map_of_le hQB).exists_conjugate_eq (hC.map_of_le hQC)
  refine ⟨CommHopfAlgCat.quotientPointsHom H.obj Q (CommAlgCat.of k k) q,
    CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup
      H.obj Q (CommAlgCat.of k k) q, ?_⟩
  have h := congrArg
    (fun I : HopfIdeal k (FiniteTypeCommHopfAlgCat.quotient H Q) ↦
      I.comapOfSurjective π (CommHopfAlgCat.mkQuotient_surjective H.obj Q)) hq
  rw [← conjugate_comapOfSurjective,
    comapOfSurjective_map_mkBialgHom hQB,
    comapOfSurjective_map_mkBialgHom hQC] at h
  rw [CommHopfAlgCat.quotientPointsHom_apply H.obj Q (CommAlgCat.of k k) q]
  exact h

/-- A conjugator between closed subgroups containing the same Borel can be adjusted by a
point of the target subgroup to normalize that Borel. The adjusted point is `q * g`, not
`g * q`: the convention is that `I.conjugate g` cuts out `g I g⁻¹`. The target subgroup is
unchanged by this adjustment, including when it is nonreduced. -/
theorem IsBorelOverAlgClosed.exists_mem_quotientPointsSubgroup_conjugate_mul_eq
    (hB : IsBorelOverAlgClosed k H B) (hPB : P ≤ B) (hQB : Q ≤ B)
    (g : WithConv (H →ₐ[k] k)) (hg : P.conjugate g = Q) :
    ∃ q ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj Q (CommAlgCat.of k k),
      B.conjugate (q * g) = B ∧ P.conjugate (q * g) = Q := by
  have hQBg : Q ≤ B.conjugate g := hg ▸ conjugate_mono g hPB
  obtain ⟨q, hq, hBq⟩ := (hB.conjugate g).exists_mem_quotientPointsSubgroup_conjugate_eq
    hB hQBg hQB
  refine ⟨q, hq, ?_, ?_⟩
  · simpa only [conjugate_mul] using hBq
  · rw [conjugate_mul, hg]
    exact conjugate_eq_self_of_mem_quotientPointsSubgroup Q hq

section SelfNormalizing

variable (hB : IsBorelOverAlgClosed k H B)
  (hN : ∀ g : WithConv (H →ₐ[k] k), B.conjugate g = B →
    g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k))
include hB hN

/-- **Conjugating a self-normalizing Borel into an overgroup.** Let the Borel subgroup `B` be
its own normalizer on rational points, and let the closed subgroup `Q` contain `B`. If a rational
point `g` satisfies `g⁻¹ B g ⊆ Q`, that is `B ⊆ g Q g⁻¹`, then `g` is a rational point of `Q`. -/
theorem IsBorelOverAlgClosed.mem_quotientPointsSubgroup_of_conjugate_le (hQB : Q ≤ B)
    {g : WithConv (H →ₐ[k] k)} (hg : Q.conjugate g ≤ B) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj Q (CommAlgCat.of k k) := by
  -- Both `B` and `g⁻¹ B g` are Borel subgroups of `Q`, so a point `q` of `Q` conjugates one
  -- onto the other, and `g q` normalizes `B`.
  have hQBg : Q ≤ B.conjugate g⁻¹ := by
    simpa only [conjugate_inv_conjugate] using conjugate_mono g⁻¹ hg
  obtain ⟨q, hq, hBq⟩ :=
    hB.exists_mem_quotientPointsSubgroup_conjugate_eq (hB.conjugate g⁻¹) hQB hQBg
  have hgq : g * q ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj Q (CommAlgCat.of k k) :=
    CommHopfAlgCat.quotientPointsSubgroup_le_of_le H.obj hQB _
      (hN _ (by rw [conjugate_mul, hBq, conjugate_conjugate_inv]))
  simpa only [mul_inv_cancel_right] using mul_mem hgq (inv_mem hq)

/-- **Conjugation into an overgroup of a self-normalizing Borel.** Let the Borel subgroup `B` be
its own normalizer on rational points, and let the closed subgroups `P` and `Q` contain `B`. Then
`g⁻¹ P g ⊆ Q` exactly when `P ⊆ Q` and `g ∈ Q(k)`. In Hopf ideal order the inclusion
`g⁻¹ P g ⊆ Q` is `Q.conjugate g ≤ P`. This is the scheme-theoretic form of
`TauCeti.TitsSystem.conj_smul_le_iff_of_subgroupB_le`. -/
theorem IsBorelOverAlgClosed.conjugate_le_iff (hPB : P ≤ B) (hQB : Q ≤ B)
    {g : WithConv (H →ₐ[k] k)} :
    Q.conjugate g ≤ P ↔
      Q ≤ P ∧ g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj Q (CommAlgCat.of k k) := by
  refine ⟨fun h ↦ ?_, fun ⟨hQP, hg⟩ ↦ by rwa [conjugate_eq_self_of_mem_quotientPointsSubgroup Q hg]⟩
  have hg := hB.mem_quotientPointsSubgroup_of_conjugate_le hN hQB (h.trans hPB)
  rw [conjugate_eq_self_of_mem_quotientPointsSubgroup Q hg] at h
  exact ⟨h, hg⟩

/-- **Conjugate overgroups of a self-normalizing Borel are equal.** Let the Borel subgroup `B` be
its own normalizer on rational points, and let the closed subgroups `P` and `Q` contain `B`. Then
`g P g⁻¹ = Q` exactly when `P = Q` and `g ∈ P(k)`. In particular `P` is its own normalizer on
rational points. This is the scheme-theoretic form of
`TauCeti.TitsSystem.conj_smul_eq_iff_of_subgroupB_le`. -/
theorem IsBorelOverAlgClosed.conjugate_eq_iff (hPB : P ≤ B) (hQB : Q ≤ B)
    {g : WithConv (H →ₐ[k] k)} :
    P.conjugate g = Q ↔
      P = Q ∧ g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k) := by
  refine ⟨fun h ↦ ?_, fun ⟨hPQ, hg⟩ ↦ hPQ ▸ conjugate_eq_self_of_mem_quotientPointsSubgroup P hg⟩
  obtain ⟨hPQ, hg⟩ := (hB.conjugate_le_iff hN hQB hPB).mp h.le
  rw [conjugate_eq_self_of_mem_quotientPointsSubgroup P hg] at h
  exact ⟨h, hg⟩

end SelfNormalizing

end TauCeti.HopfIdeal
