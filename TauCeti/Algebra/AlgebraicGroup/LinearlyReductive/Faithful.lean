/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Representation
import TauCeti.Algebra.AlgebraicGroup.Reductive.Faithful
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer.Subgroup

/-!
# A faithful completely reducible representation makes a group linearly reductive

Let `G` be an affine group of finite type over a field `k` of characteristic zero, not assumed to be
connected, and suppose that `G` has a faithful completely reducible representation. Then `G` is
linearly reductive: every representation of `G` is completely reducible.

The unipotent radical of the geometric fibre acts trivially on the given representation, so it is
trivial. Hence the geometric identity component is reductive
(`TauCeti.reductive_identityComponent_of_isFaithful_of_isCompletelyReducible`), and in
characteristic zero this is equivalent to linear reductivity of `G`. For a geometrically connected
`G` the group itself is reductive, which is
`TauCeti.reductiveCommHopfAlgProperty_of_isFaithful_of_isCompletelyReducible`.

Characteristic zero is needed: in characteristic `p` the standard representation of `SL₂` is
faithful and simple, but `SL₂` is not linearly reductive.

## Main results

* `TauCeti.linearlyReductiveCommHopfAlgProperty_of_isFaithful_of_isCompletelyReducible`: the group
  is linearly reductive.
* `TauCeti.Comodule.IsFaithful.isCompletelyReducible_iff_linearlyReductive`: a faithful
  comodule is completely reducible exactly when the group is linearly reductive.
* `TauCeti.Comodule.IsFaithful.isSemisimpleRepresentation_basePointsRepresentation_comp`: a group of
  rational points which acts semisimply on a faithful representation acts semisimply on every
  representation.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§19.b and 22, Corollary 22.43.
* P. Deligne and J. S. Milne, *Tannakian categories*, Proposition 2.23 and Lemma 2.27.
-/

public section

namespace TauCeti

universe u

section

variable {k : Type u} [Field k] [CharZero k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)
  {M : Type u} [AddCommMonoid M] [Module k M] [Comodule k H M]

/-- **A faithful completely reducible representation makes a group linearly reductive.** Over a
field of characteristic zero, an affine group of finite type, connected or not, with a faithful
completely reducible representation is linearly reductive. -/
theorem linearlyReductiveCommHopfAlgProperty_of_isFaithful_of_isCompletelyReducible
    (hM : Comodule.IsFaithful (k := k) (H := H) (V := M))
    (hcr : Comodule.IsCompletelyReducible k H M) :
    linearlyReductiveCommHopfAlgProperty k H.obj :=
  (linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent H).mpr
    (reductive_identityComponent_of_isFaithful_of_isCompletelyReducible H hM hcr)

/-- Over a field of characteristic zero, a faithful comodule of an affine group of finite type is
completely reducible exactly when the group is linearly reductive. -/
theorem Comodule.IsFaithful.isCompletelyReducible_iff_linearlyReductive
    (hM : Comodule.IsFaithful (k := k) (H := H) (V := M)) :
    Comodule.IsCompletelyReducible k H M ↔ linearlyReductiveCommHopfAlgProperty k H.obj :=
  ⟨linearlyReductiveCommHopfAlgProperty_of_isFaithful_of_isCompletelyReducible H hM,
    fun h ↦ ((linearlyReductiveCommHopfAlgProperty_iff k H.obj).mp h).isCompletelyReducible⟩

omit H in
/-- **Semisimplicity on a faithful representation implies semisimplicity on every representation.**
Over a field of characteristic zero, let `Γ` be a group of rational points of an affine group. If
`Γ` acts semisimply on one faithful representation, then it acts semisimply on every
representation. -/
theorem Comodule.IsFaithful.isSemisimpleRepresentation_basePointsRepresentation_comp
    {H V W : Type u} [CommRing H] [HopfAlgebra k H] [AddCommGroup V] [Module k V] [Comodule k H V]
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) {Γ : Subgroup (WithConv (H →ₐ[k] k))}
    (hΓ : Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) V).comp Γ.subtype))
    [AddCommGroup W] [Module k W] [Comodule k H W] :
    Representation.IsSemisimpleRepresentation
      ((Comodule.basePointsRepresentation (R := k) (H := H) W).comp Γ.subtype) := by
  have := hV.finiteType
  -- The Zariski closure `Q` of `Γ` has a faithful completely reducible representation.
  let J := HopfIdeal.vanishingIdeal Γ
  let Q := FiniteTypeCommHopfAlgCat.quotient (.of k H) J
  let f := (_root_.CommHopfAlgCat.mkQuotient (.of k H) J).hom
  let _ : Comodule k Q V := Comodule.Corestrict f.toCoalgHom
  let _ : Comodule k Q W := Comodule.Corestrict f.toCoalgHom
  have hred : linearlyReductiveCommHopfAlgProperty k Q.obj :=
    linearlyReductiveCommHopfAlgProperty_of_isFaithful_of_isCompletelyReducible Q
      (Comodule.isFaithful_corestrict_of_surjective f Ideal.Quotient.mk_surjective hV)
      ((Comodule.isCompletelyReducible_corestrict_vanishingIdeal_iff (H := .of k H) Γ).mpr hΓ)
  exact (Comodule.isCompletelyReducible_corestrict_vanishingIdeal_iff (H := .of k H) Γ).mp
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp hred).isCompletelyReducible

end

/-! ### Examples -/

section Examples

variable (k : Type u) [Field k] [CharZero k]

/-- No faithful representation of the additive group is completely reducible. -/
example {M : Type u} [AddCommMonoid M] [Module k M]
    [Comodule k (AdditiveGroup.coordinateHopfAlgebra k) M]
    (hM : Comodule.IsFaithful (k := k) (H := AdditiveGroup.coordinateHopfAlgebra k) (V := M)) :
    ¬ Comodule.IsCompletelyReducible k (AdditiveGroup.coordinateHopfAlgebra k) M := fun hcr ↦
  AdditiveGroup.not_linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k <|
    linearlyReductiveCommHopfAlgProperty_of_isFaithful_of_isCompletelyReducible
      (.of k (AdditiveGroup.coordinateHopfAlgebra k)) hM hcr

/-- The constant group `{±1}` is not connected. Its sign character on `k` is faithful and completely
reducible, so the group is linearly reductive. -/
example : linearlyReductiveCommHopfAlgProperty k
    (.of k (ConstantGroup.coordinateRing k ℤˣ)) := by
  let ρ : Representation k ℤˣ k := (Algebra.lmul k k : k →* Module.End k k).comp
    ((Int.castRingHom k : ℤ →* k).comp (Units.coeHom ℤ))
  let := ConstantGroup.representationComodule k ρ
  let δ := ConstantGroup.delta k ℤˣ
  let A := Comodule.matrixCoefficientSubalgebra (R := k) (C := ConstantGroup.coordinateRing k ℤˣ)
    (M := k)
  -- The sign character `δ 1 - δ (-1)` is a matrix coefficient and generates the coordinate ring.
  have hsum : δ 1 + δ (-1) = 1 := by
    simpa [UnitsInt.univ, δ] using
      (ConstantGroup.completeOrthogonalIdempotents_map_delta k ℤˣ (RingHom.id _)).complete
  have hdiff : δ 1 - δ (-1) ∈ A := by
    have h := Comodule.matrixCoefficient_mem_subalgebra (R := k)
      (C := ConstantGroup.coordinateRing k ℤˣ) (LinearMap.id : k →ₗ[k] k) (1 : k)
    rw [Comodule.matrixCoefficient_def, ConstantGroup.representationComodule_coact_apply] at h
    simpa [UnitsInt.univ, ρ, δ, sub_eq_add_neg] using h
  have hA : A = ⊤ := by
    have hone : δ 1 ∈ A := by
      have h := A.smul_mem (add_mem (hsum ▸ one_mem A) hdiff) (2⁻¹ : k)
      rwa [add_add_sub_cancel, ← two_smul k, inv_smul_smul₀ two_ne_zero] at h
    have hneg : δ (-1) ∈ A := by simpa using sub_mem hone hdiff
    refine Algebra.eq_top_iff.mpr fun x ↦ ?_
    rw [ConstantGroup.eq_sum_smul_delta k ℤˣ x, UnitsInt.univ, Finset.sum_pair (by decide)]
    exact add_mem (A.smul_mem hone _) (A.smul_mem hneg _)
  refine linearlyReductiveCommHopfAlgProperty_of_isFaithful_of_isCompletelyReducible
    (.of k (ConstantGroup.coordinateRing k ℤˣ)) (M := k) ?_ ?_
  · refine (Comodule.isFaithful_iff_matrixCoefficientSubalgebra_sup_antipode_eq_top
      (Module.Basis.singleton (Fin 1) k)).mpr ?_
    exact top_unique (hA.symm.le.trans le_sup_left)
  · exact Comodule.isCompletelyReducible_of_forall_eq_bot_or_eq_top fun W ↦
      (eq_bot_or_eq_top W.toSubmodule).imp Subcomodule.toSubmodule_eq_bot.mp
        Subcomodule.toSubmodule_eq_top.mp

end Examples

end TauCeti
