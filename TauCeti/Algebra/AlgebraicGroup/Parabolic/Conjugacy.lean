/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Existence
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Overgroup
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Representatives

/-!
# Conjugacy classes of parabolic subgroups

Let `G` be an affine group of finite type over an algebraically closed field `k`, and let `B` be
a Borel subgroup of `G` that is its own normalizer on rational points: a rational point `g` with
`g B g⁻¹ = B` lies in `B(k)`. Chevalley's normalizer theorem says that this holds whenever `G` is
smooth and connected
(`TauCeti.HopfIdeal.IsBorelOverAlgClosed.conjugate_eq_self_iff_of_smooth_of_connectedSpace`);
for the upper-triangular subgroup of `GLₙ₊₁` it is
`TauCeti.GeneralLinear.UpperTriangular.conjugate_eq_self_iff`.

Under this hypothesis, a parabolic subgroup `P` of `G` is conjugate under `G(k)` to exactly one
closed subgroup containing `B`, its standard representative. Existence is the conjugacy of
Borel subgroups; uniqueness holds because two closed subgroups containing `B` that are conjugate
under `G(k)` are equal (`TauCeti.HopfIdeal.IsBorelOverAlgClosed.conjugate_eq_iff`). Hence
`Q ↦ [Q]` is a bijection from the parabolic subgroups containing `B` to the conjugacy classes of
parabolic subgroups. Composing it with a classification of the parabolic subgroups containing
`B`, such as the labelling by subsets of the simple reflections, labels the conjugacy classes.

Under the same hypothesis, each parabolic subgroup is its own normalizer on rational points
(`TauCeti.HopfIdeal.IsBorelOverAlgClosed.conjugate_eq_self_iff_of_le` and
`TauCeti.HopfIdeal.IsBorelOverAlgClosed.normalizer_quotientPointsSubgroup_of_le`).

All statements are about subgroup schemes, cut out by Hopf ideals, not only about their groups of
rational points. Hopf ideals reverse inclusion: `Q ≤ B` means that the subgroup cut out by `Q`
contains the one cut out by `B`.

## Main declarations

In the `TauCeti.HopfIdeal` namespace:

* `IsBorelOverAlgClosed.existsUnique_le_and_exists_conjugate_eq`: a parabolic subgroup, or any
  closed subgroup containing a Borel subgroup, is conjugate to exactly one closed subgroup
  containing a self-normalizing Borel subgroup.
* `IsBorelOverAlgClosed.parabolicConjugacyClassEquiv`: the parabolic subgroups containing a
  self-normalizing Borel subgroup correspond to the conjugacy classes of parabolic subgroups.
* `IsBorelOverAlgClosed.coe_parabolicConjugacyClassEquiv_symm_apply_eq_iff`: the inverse of this
  correspondence sends a class to its unique member containing the self-normalizing Borel subgroup.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §23.1 (the normalizer theorem) and
  §30.1 (standard parabolic subgroups).
* J. S. Milne, *Algebraic Groups* (2017), Corollary 17.49 and Theorem 21.91.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 11.16.
-/

public section

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k]
variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
variable {B P : HopfIdeal k H}

section SelfNormalizing

variable (hB : IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) B)
  (hN : ∀ g : WithConv (H →ₐ[k] k), B.conjugate g = B →
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H) B
      (CommAlgCat.of k k))
include hB hN

/-- **Standard representatives of parabolic subgroups.** Let the Borel subgroup `B` be its own
normalizer on rational points. A closed subgroup `P` containing a Borel subgroup `C`, for
instance a parabolic subgroup, is conjugate by a rational point to exactly one closed subgroup
containing `B`. In Hopf ideal order, containing `B` is `Q ≤ B`. -/
theorem IsBorelOverAlgClosed.existsUnique_le_and_exists_conjugate_eq {C : HopfIdeal k H}
    (hC : IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) C) (hPC : P ≤ C) :
    ∃! Q : HopfIdeal k H, Q ≤ B ∧ ∃ g : WithConv (H →ₐ[k] k), P.conjugate g = Q := by
  obtain ⟨g, hg⟩ := hC.exists_conjugate_eq hB
  have hgB : P.conjugate g ≤ B := hg ▸ conjugate_mono g hPC
  refine ⟨P.conjugate g, ⟨hgB, g, rfl⟩, ?_⟩
  rintro Q ⟨hQ, h, rfl⟩
  -- `P.conjugate h` and `P.conjugate g` contain `B` and are conjugate by `g h⁻¹`, so they agree.
  refine ((hB.conjugate_eq_iff hN hQ hgB (g := g * h⁻¹)).mp ?_).1
  rw [conjugate_mul, conjugate_inv_conjugate]

/-- **Conjugacy classes of parabolic subgroups.** Let the Borel subgroup `B` be its own
normalizer on rational points. Sending a parabolic subgroup containing `B` to its conjugacy class
under rational points is a bijection onto the conjugacy classes of parabolic subgroups. The
inverse sends a class to its standard representative
(`IsBorelOverAlgClosed.existsUnique_le_and_exists_conjugate_eq`). -/
noncomputable def IsBorelOverAlgClosed.parabolicConjugacyClassEquiv :
    {Q : HopfIdeal k H // IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) Q ∧
        Q ≤ B} ≃
      {O : MulAction.orbitRel.Quotient (WithConv (H →ₐ[k] k)) (HopfIdeal k H) //
        ∀ I ∈ O.orbit, IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) I} :=
  MulAction.equivSubtypeOrbitRelQuotient (f := Subtype.val)
    (fun Q I hI ↦ by
      obtain ⟨g, rfl⟩ := mem_orbit_iff_exists_conjugate_eq.mp hI
      exact Q.property.left.conjugate g)
    fun I hI ↦ by
      obtain ⟨C, hC, hIC⟩ := hI.exists_le_isBorelOverAlgClosed
      obtain ⟨Q, ⟨hQB, g, rfl⟩, huniq⟩ :=
        hB.existsUnique_le_and_exists_conjugate_eq hN hC hIC
      exact ⟨⟨_, hI.conjugate g, hQB⟩, mem_orbit_iff_exists_conjugate_eq.mpr ⟨g, rfl⟩, fun Q' hQ' ↦
        Subtype.ext (huniq _ ⟨Q'.property.right, mem_orbit_iff_exists_conjugate_eq.mp hQ'⟩)⟩

/-- The class attached to a parabolic subgroup containing the self-normalizing Borel subgroup is
its conjugacy class. -/
@[simp]
theorem IsBorelOverAlgClosed.coe_parabolicConjugacyClassEquiv_apply
    (Q : {Q : HopfIdeal k H // IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) Q ∧
      Q ≤ B}) :
    (hB.parabolicConjugacyClassEquiv hN Q :
        MulAction.orbitRel.Quotient (WithConv (H →ₐ[k] k)) (HopfIdeal k H)) =
      Quotient.mk'' Q.val := by
  unfold parabolicConjugacyClassEquiv
  exact MulAction.coe_equivSubtypeOrbitRelQuotient_apply _ _ _

/-- The inverse of the equivalence sends the conjugacy class of a parabolic subgroup containing
the self-normalizing Borel subgroup back to that subgroup. -/
@[simp]
theorem IsBorelOverAlgClosed.parabolicConjugacyClassEquiv_symm_apply_mk
    (Q : {Q : HopfIdeal k H // IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) Q ∧
      Q ≤ B})
    (h : ∀ I ∈ MulAction.orbitRel.Quotient.orbit (G := WithConv (H →ₐ[k] k))
        (Quotient.mk'' Q.val), IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) I) :
    (hB.parabolicConjugacyClassEquiv hN).symm ⟨Quotient.mk'' Q.val, h⟩ = Q :=
  (Equiv.symm_apply_eq _).mpr (Subtype.ext (hB.coe_parabolicConjugacyClassEquiv_apply hN Q).symm)

/-- The standard representative of a conjugacy class `O` of parabolic subgroups is the unique
member of `O` containing the self-normalizing Borel subgroup. In Hopf ideal order, containing `B`
is `Q ≤ B`. -/
theorem IsBorelOverAlgClosed.coe_parabolicConjugacyClassEquiv_symm_apply_eq_iff
    (O : {O : MulAction.orbitRel.Quotient (WithConv (H →ₐ[k] k)) (HopfIdeal k H) //
        ∀ I ∈ O.orbit, IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) I})
    (Q : HopfIdeal k H) :
    ((hB.parabolicConjugacyClassEquiv hN).symm O).val = Q ↔ Q ≤ B ∧ Q ∈ O.val.orbit := by
  have h {Q'} : (hB.parabolicConjugacyClassEquiv hN).symm O = Q' ↔
      Q'.val ∈ O.val.orbit := by
    unfold parabolicConjugacyClassEquiv
    exact MulAction.equivSubtypeOrbitRelQuotient_symm_apply_eq_iff _ _
  constructor
  · rintro rfl
    exact ⟨((hB.parabolicConjugacyClassEquiv hN).symm O).property.right, h.mp rfl⟩
  · rintro ⟨hQB, hQO⟩
    exact congrArg Subtype.val ((h (Q' := ⟨Q, O.property Q hQO, hQB⟩)).mpr hQO)

/-- The standard representative of the conjugacy class of a parabolic subgroup `P` is a
conjugate of `P` by a rational point. -/
theorem IsBorelOverAlgClosed.exists_conjugate_eq_parabolicConjugacyClassEquiv_symm_apply
    {O : {O : MulAction.orbitRel.Quotient (WithConv (H →ₐ[k] k)) (HopfIdeal k H) //
        ∀ I ∈ O.orbit, IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.of k H) I}}
    (hP : P ∈ O.val.orbit) :
    ∃ g : WithConv (H →ₐ[k] k),
      P.conjugate g = ((hB.parabolicConjugacyClassEquiv hN).symm O).val := by
  have hQ := ((hB.coe_parabolicConjugacyClassEquiv_symm_apply_eq_iff hN O _).mp rfl).right
  rw [MulAction.orbitRel.Quotient.mem_orbit] at hP hQ
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.exact' (hQ.trans hP.symm)))
  exact ⟨g, by rw [← hg, smul_eq_conjugate]⟩

end SelfNormalizing

end TauCeti.HopfIdeal
