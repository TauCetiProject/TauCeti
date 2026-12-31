/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pi
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.AutAction
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Existence
import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Normalizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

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
`HopfIdeal.exists_mem_quotientPointsSubgroup_conjugate_eq_of_map` to transport the equality
back to the ambient group.

When the Borel subgroup `B` is its own normalizer on rational points, the reduction completes:
for closed subgroups `P` and `Q` containing `B`, a rational point `g` satisfies `g⁻¹ P g ⊆ Q`
exactly when `P ⊆ Q` and `g ∈ Q(k)`, and `g P g⁻¹ = Q` exactly when `P = Q` and `g ∈ P(k)`.
These are the scheme-theoretic forms of the corresponding facts about parabolic subgroups of a
Tits system, `TauCeti.TitsSystem.conj_smul_le_iff_of_subgroupB_le` and
`TauCeti.TitsSystem.conj_smul_eq_iff_of_subgroupB_le`, whose statements and proof plan these
follow. The self-normalizing hypothesis holds for connected groups (Chevalley's normalizer
theorem). For reductive groups in characteristic zero it is
`TauCeti.reductiveCommHopfAlgProperty.mem_quotientPointsSubgroup_of_conjugate_eq_self`; for
the upper-triangular subgroup of `GLₙ₊₁` it is
`GeneralLinear.UpperTriangular.conjugate_eq_self_iff`.

Self-normalization of one Borel subgroup passes to all of them, since they are conjugate. Hence
every closed subgroup `P` containing some Borel subgroup, in particular every parabolic subgroup,
is its own normalizer on rational points: `g P g⁻¹ = P` exactly when `g ∈ P(k)`. Its conjugates
`g P g⁻¹` are therefore indexed by the cosets `g P(k)`, and its rational points form a
self-normalizing subgroup of `G(k)`.

## Main declarations

* `HopfIdeal.IsBorelOverAlgClosed.exists_mem_quotientPointsSubgroup_conjugate_eq`: two Borel
  subgroups in a closed subgroup are conjugate by one of its rational points.
* `HopfIdeal.IsBorelOverAlgClosed.mem_quotientPointsSubgroup_of_conjugate_le`: for a
  self-normalizing Borel `B ⊆ Q`, `g⁻¹ B g ⊆ Q` forces `g ∈ Q(k)`.
* `HopfIdeal.IsBorelOverAlgClosed.conjugate_le_iff` and
  `HopfIdeal.IsBorelOverAlgClosed.conjugate_eq_iff`: conjugation between overgroups of a
  self-normalizing Borel.
* `HopfIdeal.IsBorelOverAlgClosed.exists_conjugate_aut_smul_eq_iff`: an automorphism of the ambient
  group that preserves a self-normalizing Borel preserves an overgroup of it as soon as it preserves
  the conjugacy class of this overgroup.
* `HopfIdeal.IsBorelOverAlgClosed.mem_quotientPointsSubgroup_of_conjugate_eq_self`: if one Borel
  subgroup is self-normalizing, so is every Borel subgroup.
* `HopfIdeal.IsBorelOverAlgClosed.conjugate_eq_self_iff_of_le`,
  `HopfIdeal.IsBorelOverAlgClosed.stabilizer_eq_quotientPointsSubgroup_of_le`,
  `HopfIdeal.IsBorelOverAlgClosed.conjugate_eq_conjugate_iff_of_le` and
  `HopfIdeal.IsBorelOverAlgClosed.normalizer_quotientPointsSubgroup_of_le`: closed subgroups
  containing a Borel subgroup are self-normalizing.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.9(b), and the Borel-conjugacy argument
  in the proof of Theorem 21.91.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §23.1 (the normalizer theorem).
* J. S. Milne, *Algebraic Groups* (2017), Corollary 17.49 (parabolic subgroups are
  self-normalizing).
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
  exact exists_mem_quotientPointsSubgroup_conjugate_eq_of_map hQB hQC
    ((hB.map_of_le hQB).exists_conjugate_eq (hC.map_of_le hQC))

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
  have hQBg : Q ≤ B.conjugate g⁻¹ := (conjugate_le_iff_le_conjugate_inv Q B g).mp hg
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

/-- Let the Borel subgroup `B` be its own normalizer on rational points, and let `e` be an
automorphism of the ambient group that preserves `B`. If `Q` is a closed subgroup containing `B`,
then its image under `e` is conjugate to `Q` by a rational point exactly when `e` preserves `Q`. -/
theorem IsBorelOverAlgClosed.exists_conjugate_aut_smul_eq_iff {e : CategoryTheory.Aut H.obj}
    (he : e • B = B) (hQB : Q ≤ B) :
    (∃ g : WithConv (H →ₐ[k] k), (e • Q).conjugate g = Q) ↔ e • Q = Q := by
  refine ⟨fun ⟨g, hg⟩ ↦ ((hB.conjugate_eq_iff hN ?_ hQB).mp hg).1, fun h ↦ ⟨1, by simp [h]⟩⟩
  exact ((TauCeti.smul_le_smul_iff e).mpr hQB).trans_eq he

/-- **Self-normalization passes to every Borel subgroup.** If the Borel subgroup `B` is its own
normalizer on rational points, then so is every Borel subgroup `C`: a rational point `g` with
`g C g⁻¹ = C` is a rational point of `C`. -/
theorem IsBorelOverAlgClosed.mem_quotientPointsSubgroup_of_conjugate_eq_self
    (hC : IsBorelOverAlgClosed k H C) {g : WithConv (H →ₐ[k] k)} (hg : C.conjugate g = C) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj C (CommAlgCat.of k k) := by
  -- Write `C = h B h⁻¹`; then `h⁻¹ g h` normalizes `B`, so it is a point of `B`.
  obtain ⟨h, rfl⟩ := hB.exists_conjugate_eq hC
  have hmem := hN (h⁻¹ * g * h) (by rw [conjugate_mul, conjugate_mul, hg, conjugate_inv_conjugate])
  have hg' := (CommHopfAlgCat.mul_mul_inv_mem_conjugate_iff B h (h⁻¹ * g * h)).mpr hmem
  simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at hg'
  exact hg'

/-- **Closed overgroups of Borel subgroups are self-normalizing.** If some Borel subgroup `B` is
its own normalizer on rational points, then every closed subgroup `P` containing a Borel subgroup
`C`, for instance every parabolic subgroup, is its own normalizer on rational points: a rational
point fixes `P` under conjugation exactly when it is a rational point of `P`. The subgroup `C` need
not be `B`, and `P` need not be reduced. -/
theorem IsBorelOverAlgClosed.conjugate_eq_self_iff_of_le (hC : IsBorelOverAlgClosed k H C)
    (hPC : P ≤ C) (g : WithConv (H →ₐ[k] k)) :
    P.conjugate g = P ↔ g ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k) :=
  ((hC.conjugate_eq_iff (fun _ ↦ hB.mem_quotientPointsSubgroup_of_conjugate_eq_self hN hC)
    hPC hPC).trans (and_iff_right rfl))

/-- If some Borel subgroup is self-normalizing on rational points, the stabilizer of a closed
subgroup containing a Borel subgroup, under conjugation by rational points, is its group of
rational points. -/
theorem IsBorelOverAlgClosed.stabilizer_eq_quotientPointsSubgroup_of_le
    (hC : IsBorelOverAlgClosed k H C) (hPC : P ≤ C) :
    MulAction.stabilizer (WithConv (H →ₐ[k] k)) P =
      CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k) := by
  ext g
  rw [MulAction.mem_stabilizer_iff, smul_eq_conjugate, hB.conjugate_eq_self_iff_of_le hN hC hPC]

/-- **Conjugates of a parabolic subgroup are indexed by cosets.** If some Borel subgroup is
self-normalizing on rational points, two rational conjugates `g P g⁻¹` and `h P h⁻¹` of a closed
subgroup `P` containing a Borel subgroup coincide exactly when `g⁻¹ h ∈ P(k)`. -/
theorem IsBorelOverAlgClosed.conjugate_eq_conjugate_iff_of_le (hC : IsBorelOverAlgClosed k H C)
    (hPC : P ≤ C) (g h : WithConv (H →ₐ[k] k)) :
    P.conjugate g = P.conjugate h ↔
      g⁻¹ * h ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k) := by
  rw [← smul_eq_conjugate, ← smul_eq_conjugate, TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer,
    hB.stabilizer_eq_quotientPointsSubgroup_of_le hN hC hPC]

/-- **Pointwise self-normalization of overgroups of Borel subgroups.** If some Borel subgroup is
self-normalizing on rational points, a closed subgroup `P` containing a Borel subgroup, for instance
a parabolic subgroup, satisfies `N_{G(k)}(P(k)) = P(k)`. This is a statement about the abstract
group `G(k)`; `P` need not be reduced. -/
theorem IsBorelOverAlgClosed.normalizer_quotientPointsSubgroup_of_le
    (hC : IsBorelOverAlgClosed k H C) (hPC : P ≤ C) :
    Subgroup.normalizer
        (CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k) : Set _) =
      CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k) := by
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff k H B).mp hB).1
  have : IsReduced (CommHopfAlgCat.quotient H.obj C) :=
    ((smoothCommHopfAlgProperty_iff_geometricallyReduced k _).mp
      ((isBorelOverAlgClosed_iff k H C).mp hC).2.prop.smooth).isReduced
  -- Replace `P` by the Zariski closure `Q` of `P(k)`: it is reduced, has the same rational points,
  -- and still contains the reduced subgroup `C`, whose points lie in `P(k)`.
  let Q := vanishingIdeal (CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k))
  have hQ : CommHopfAlgCat.quotientPointsSubgroup H.obj Q (CommAlgCat.of k k) =
      CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k) :=
    le_antisymm (CommHopfAlgCat.quotientPointsSubgroup_le_of_le H.obj
      ((le_vanishingIdeal_iff _ P).mpr le_rfl) _) (le_quotientPointsSubgroup_vanishingIdeal _)
  have hQC : Q ≤ C := le_of_quotientPointsSubgroup_le (K := k)
    (hQ ▸ CommHopfAlgCat.quotientPointsSubgroup_le_of_le H.obj hPC _)
  rw [← hQ, ← stabilizer_eq_normalizer_quotientPointsSubgroup,
    hB.stabilizer_eq_quotientPointsSubgroup_of_le hN hC hQC]

end SelfNormalizing

end TauCeti.HopfIdeal
