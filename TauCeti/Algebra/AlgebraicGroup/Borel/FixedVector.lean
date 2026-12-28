/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
import TauCeti.Algebra.AlgebraicGroup.Borel.Torus
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Parabolic.ProjectiveOrbit
import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.FixedPoint.InvariantFunctional
import TauCeti.Algebra.AlgebraicGroup.Solvable.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Candidate

/-!
# Vectors fixed by a Borel subgroup

Let `G` be a reduced connected affine group of finite type over an algebraically closed field, and
let `B` be a Borel subgroup of `G`. The orbit in projective space of a line stabilized by `B` is
closed, because `G / B` is complete. The orbit of a vector lies in an affine chart. So a vector
fixed by `B` has a one-point orbit: it is fixed by `G`.

Consequently `G` is unipotent as soon as one of its Borel subgroups is. By the structure of
connected solvable groups this happens when the trivial subgroup is a maximal torus of `G`.

## Main declarations

* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.isClosed_range_projectiveOrbitMap`: the orbit of a line
  stabilized by a Borel subgroup is closed.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.basePointsRepresentation_eq_self`: **a vector fixed by a
  Borel subgroup is fixed by the whole group.**
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.unipotent_of_quotient`: a connected group with a
  unipotent Borel subgroup is unipotent.
* `TauCeti.HopfIdeal.IsMaximalTorus.unipotent`: **a connected group without nontrivial tori is
  unipotent.**

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§11.1–11.5.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 17, §§a–b.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.HopfIdeal

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} [IsReduced H]

namespace IsBorelOverAlgClosed

section Orbit

variable [IsAlgClosed k] {M : Type u} [AddCommGroup M] [Module k M] [Comodule k H M]
  [Module.Finite k M] {B : HopfIdeal k H}

/-- **The orbit of a line stabilized by a Borel subgroup is closed** in projective space. -/
theorem isClosed_range_projectiveOrbitMap (hB : IsBorelOverAlgClosed k H B) {m : M}
    (hm : Module.IsUnimodular k m) (h : (k ∙ m).stabilizerHopfIdeal H ≤ B) :
    IsClosed (Set.range (Comodule.projectiveOrbitMap (H := H) m hm)) :=
  have := hB.isProper_projectiveOrbitToSpec_of_le h
    (Comodule.fppfHomogeneousQuotientIsoLineOrbitPoints (H := H.obj) m hm)
  Comodule.isClosed_range_projectiveOrbitMap_of_isProper m hm

attribute [local instance] Comodule.prodTrivial

/-- **A vector fixed by a Borel subgroup is fixed by the whole group**, for a finite-dimensional
representation of a reduced connected affine group over an algebraically closed field. -/
theorem basePointsRepresentation_eq_self [ConnectedSpace (PrimeSpectrum H)]
    (hB : IsBorelOverAlgClosed k H B) {v : M}
    (hv : ∀ b ∈ CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k),
      Comodule.basePointsRepresentation M b v = v) (g : WithConv (H →ₐ[k] k)) :
    Comodule.basePointsRepresentation M g v = v := by
  have hBred : IsReduced (CommHopfAlgCat.quotient H.obj B) :=
    have := (smoothCommHopfAlgProperty_iff _).mp ((isBorelOverAlgClosed_iff ..).mp hB).2.1.smooth
    isReduced_of_smooth k _
  -- The orbit of the line through `(v, 1)` in `P(M × k)` is closed and lies in the chart `M`.
  have hclosed := hB.isClosed_range_projectiveOrbitMap (Module.isUnimodular_mk_one v) <|
    le_of_quotientPointsSubgroup_le (H := H.obj) (K := k) fun b hb ↦
      ((k ∙ ((v, 1) : M × k)).mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff b).mpr (by
        rw [Submodule.map_span, Set.image_singleton, Comodule.basePointsRepresentation_prodTrivial,
          hv b hb])
  have h := Comodule.map_span_eq_span_of_closure_range_projectiveOrbitMap_subset_basicOpen _
    (Module.isUnimodular_mk_one v) (LinearMap.snd k M k)
    (hclosed.closure_eq.subset.trans (Comodule.range_projectiveOrbitMap_subset_basicOpen_snd v)) g
  rw [Submodule.map_span, Set.image_singleton] at h
  exact Comodule.basePointsRepresentation_eq_of_span_eq h

end Orbit

/-- **A connected group with a unipotent Borel subgroup is unipotent.** -/
theorem unipotent_of_quotient [ConnectedSpace (PrimeSpectrum H)] {B : HopfIdeal k H}
    (hB : IsBorelOverAlgClosed k H B)
    (hu : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient H.obj B)) :
    unipotentCommHopfAlgProperty k H.obj := by
  have := ((isBorelOverAlgClosed_iff ..).mp hB).1
  refine (unipotentCommHopfAlgProperty_iff ..).mpr fun M _ _ _ _ _ ↦ ?_
  let q := (CommHopfAlgCat.mkQuotient H.obj B).hom
  obtain ⟨v, hv₀, hv⟩ : ∃ v : M, v ≠ 0 ∧
      ∀ b, Comodule.basePointsRepresentation M (BialgHom.mapDomain q b) v = v := by
    let _ : Comodule k (CommHopfAlgCat.quotient H.obj B) M := Comodule.Corestrict q.toCoalgHom
    obtain ⟨v, hv₀, hv⟩ := Comodule.hasNonzeroFixedVector_iff.mp (hu.hasNonzeroFixedVector (M := M))
    refine ⟨v, hv₀, fun b ↦ ?_⟩
    rw [← Comodule.basePointsRepresentation_corestrict]
    exact Comodule.basePointsRepresentation_eq_of_coact_eq_tmul_one v hv b
  refine Comodule.hasNonzeroFixedVector_iff.mpr ⟨v, hv₀,
    (Comodule.coact_eq_tmul_one_iff_forall_basePointsRepresentation_eq v).mpr
      (hB.basePointsRepresentation_eq_self fun b hb ↦ ?_)⟩
  rw [← SetLike.mem_coe, ← CommHopfAlgCat.range_mapDomain_mkQuotient] at hb
  obtain ⟨b, rfl⟩ := hb
  exact hv b

end IsBorelOverAlgClosed

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]

/-- A connected solvable group without nontrivial tori is unipotent. -/
private theorem IsMaximalTorus.unipotent_of_isSolvable [Group.IsSolvable (WithConv (H →ₐ[k] k))]
    (h : IsMaximalTorus k H.obj (augmentation k H)) : unipotentCommHopfAlgProperty k H.obj := by
  have hU := FiniteTypeCommHopfAlgCat.isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal H
  have : Algebra.Smooth k
      (H ⧸ (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H).toIdeal) := hU.smooth
  -- The Lie algebra of `H` is that of its unipotent radical, so the two groups agree.
  have hLie := h.lieSubalgebra_unipotentRadicalDefiningIdeal_sup_eq_top
  rw [lieSubalgebra_augmentation, LieSubalgebra.bot_toSubmodule, sup_bot_eq] at hLie
  have hbot : ⊥ = FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H :=
    eq_of_le_of_lieSubalgebra_le_of_geometricallyConnected (K := H.obj)
      ((geometricallyConnectedCommHopfAlgProperty k).prop_of_iso
        (CommHopfAlgCat.quotientBotIso H.obj).symm (.of_connectedSpace k H.obj)) bot_le
      ((LieSubalgebra.toSubmodule_le_toSubmodule _ _).mp (hLie ▸ le_top))
  exact (unipotentCommHopfAlgProperty k).prop_of_iso (CommHopfAlgCat.quotientBotIso H.obj)
    (hbot ▸ hU.unipotent)

/-- **A connected group without nontrivial tori is unipotent.** If the trivial subgroup is a
maximal torus of a reduced connected affine group of finite type over an algebraically closed
field, then the group is unipotent. -/
theorem IsMaximalTorus.unipotent (h : IsMaximalTorus k H.obj (augmentation k H)) :
    unipotentCommHopfAlgProperty k H.obj := by
  obtain ⟨B, -, hB⟩ := h.exists_isBorelOverAlgClosed_le
  have hB' := ((isBorelOverAlgClosed_iff ..).mp hB).2.1
  have := (smoothCommHopfAlgProperty_iff _).mp hB'.smooth
  have : IsReduced (FiniteTypeCommHopfAlgCat.quotient H B) := isReduced_of_smooth k _
  have : ConnectedSpace (PrimeSpectrum (FiniteTypeCommHopfAlgCat.quotient H B)) :=
    hB'.geometricallyConnected.connectedSpace
  have : Group.IsSolvable (WithConv (FiniteTypeCommHopfAlgCat.quotient H B →ₐ[k] k)) :=
    hB'.geometricallySolvable.isSolvable
  refine hB.unipotent_of_quotient
    (IsMaximalTorus.unipotent_of_isSolvable (H := FiniteTypeCommHopfAlgCat.quotient H B) ?_)
  exact .of_comapOfSurjective (FiniteTypeCommHopfAlgCat.mkQuotient H B)
    (CommHopfAlgCat.mkQuotient_surjective _ _) (by rwa [comapOfSurjective_augmentation])

end TauCeti.HopfIdeal
