/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Closure
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Reductive.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Representation.Normal.Invariants
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Simple
import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer
import TauCeti.Algebra.AlgebraicGroup.Unipotent.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Candidate
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Reduced

/-!
# The unipotent radical and simple representations

Let `G` be a reduced affine group of finite type over an algebraically closed field. A reduced
connected closed subgroup of `G`, normal or not, lies in the unipotent radical if and only if it
acts trivially on every simple finite-dimensional representation of `G`.

## Main declarations

* `TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_le_iff_forall_isSimpleOrder`:
  a reduced connected closed subgroup of `G` lies in the unipotent radical exactly when it acts
  trivially on every simple finite-dimensional representation of `G`.

## References

* D. Luna, *Retour sur un théorème de Chevalley*, Enseign. Math. (2) 45 (1999), 317–320. Luna
  tests whether a subgroup lies in the unipotent radical by its action on the flag variety. Here the
  simple representations take its place.
-/

public section

open CategoryTheory TauCeti.HopfIdeal

namespace TauCeti

universe u

namespace FiniteTypeCommHopfAlgCat

variable {k : Type u} [Field k] (G : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- The rational points of `G` which act trivially on every simple finite-dimensional
representation. -/
private noncomputable def simpleKernel : Subgroup (WithConv (G →ₐ[k] k)) :=
  ⨅ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : Comodule k G V) (_ : Module.Finite k V)
    (_ : IsSimpleOrder (Subcomodule k G V)), (Comodule.basePointsRepresentation V).ker

private theorem mem_simpleKernel_iff {g : WithConv (G →ₐ[k] k)} :
    g ∈ simpleKernel G ↔ ∀ (V : Type u) [AddCommGroup V] [Module k V] [Comodule k G V]
      [Module.Finite k V] [IsSimpleOrder (Subcomodule k G V)] (v : V),
        Comodule.basePointsRepresentation V g v = v := by
  simp only [simpleKernel, Subgroup.mem_iInf, MonoidHom.mem_ker, LinearMap.ext_iff,
    one_apply_eq_self]

private theorem normal_simpleKernel : (simpleKernel G).Normal := by
  rw [simpleKernel]
  exact Subgroup.normal_iInf_normal fun _ ↦ Subgroup.normal_iInf_normal fun _ ↦
    Subgroup.normal_iInf_normal fun _ ↦ Subgroup.normal_iInf_normal fun _ ↦
      Subgroup.normal_iInf_normal fun _ ↦ Subgroup.normal_iInf_normal fun _ ↦
        MonoidHom.normal_ker _

/-- Acting trivially on the simple representations is a closed condition. -/
private theorem mem_simpleKernel_of_mem_quotientPointsSubgroup {g : WithConv (G →ₐ[k] k)}
    (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj
      (HopfIdeal.vanishingIdeal (simpleKernel G)) (CommAlgCat.of k k)) : g ∈ simpleKernel G :=
  (mem_simpleKernel_iff G).mpr fun V _ _ _ _ _ v ↦
    (Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff v g).mp <|
      CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ ((HopfIdeal.le_vanishingIdeal_iff _ _).mpr
        fun h hh ↦ (Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff v h).mpr <|
          (mem_simpleKernel_iff G).mp hh V v) _ hg

variable [IsAlgClosed k] [IsReduced G]

/-- **The unipotent radical and simple representations.** Let `G` be a reduced affine group of
finite type over an algebraically closed field. A reduced connected closed subgroup of `G`
lies in the unipotent radical of `G` if and only if it acts trivially on every simple
finite-dimensional representation of `G`. The first inequality is reversed because it compares
defining ideals. -/
theorem unipotentRadicalDefiningIdeal_le_iff_forall_isSimpleOrder (I : HopfIdeal k G)
    [IsReduced (quotient G I)]
    (hconn : geometricallyConnectedCommHopfAlgProperty k (quotient G I).obj) :
    unipotentRadicalDefiningIdeal G ≤ I ↔
      ∀ (V : Type u) [AddCommGroup V] [Module k V] [Comodule k G V] [Module.Finite k V]
        [IsSimpleOrder (Subcomodule k G V)],
        ∀ g ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of k k), ∀ v : V,
          Comodule.basePointsRepresentation V g v = v := by
  have hR := isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal G
  constructor
  · intro h V _ _ _ _ _ g hg v
    have : IsReduced (quotient G (unipotentRadicalDefiningIdeal G)) := hR.isReduced
    have hv := (mem_basePointFixedSubmodule_of_quotient_coact_eq_tmul_one
      (unipotentRadicalDefiningIdeal G) v)
      (mkQuotient_coact_eq_tmul_one_of_isNormal_of_forall_isUnipotentPoint_of_isCompletelyReducible
        hR.isNormal (fun g ↦ hR.smoothUnipotent.isUnipotentPoint g)
        Comodule.isCompletelyReducible_of_isSimpleOrder v)
    exact (HopfIdeal.mem_basePointFixedSubmodule _ v).mp hv
      ⟨g, CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ h _ hg⟩
  · intro h
    have hI : HopfIdeal.vanishingIdeal (simpleKernel G) ≤ I := by
      refine HopfIdeal.le_of_quotientPointsSubgroup_le (K := k) fun g hg ↦ ?_
      exact HopfIdeal.le_quotientPointsSubgroup_vanishingIdeal _
        ((mem_simpleKernel_iff G).mpr fun V ↦ h V g hg)
    have := normal_simpleKernel G
    have : Algebra.Smooth k (quotient G (HopfIdeal.vanishingIdeal (simpleKernel G))) :=
      (smoothCommHopfAlgProperty_iff _).mp
        (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k _)
    refine (unipotentRadicalDefiningIdeal_le G _ (.mk
      (HopfIdeal.isNormal_vanishingIdeal_of_dense_points
        HopfIdeal.vanishingIdeal_top _).identityComponent
      (HopfIdeal.geometricallyConnected_identityComponent _) ?_)).trans
      (HopfIdeal.identityComponent_le_of_le hI hconn)
    refine (smoothUnipotentCommHopfAlgProperty.iff_smooth_and_forall_isUnipotentPoint k).mpr
      ⟨HopfIdeal.smooth_identityComponent _, fun g ↦ ?_⟩
    rw [← HopfAlgebra.isUnipotentPoint_mapDomain_iff_of_surjective
      (CommHopfAlgCat.mkQuotient G.obj _).hom (CommHopfAlgCat.mkQuotient_surjective _ _),
      ← CommHopfAlgCat.quotientPointsHom_apply (A := CommAlgCat.of k k)]
    have hg := mem_simpleKernel_of_mem_quotientPointsSubgroup G <|
      CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ (HopfIdeal.le_identityComponent _) _ <|
        CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup G.obj _ (.of k k) g
    refine (HopfAlgebra.isUnipotentPoint_iff_forall_isSimpleOrder _).mpr fun V _ _ _ _ _ ↦ ?_
    rw [Comodule.isNilpotent_endOfPoint_sub_one_iff, sub_eq_zero_of_eq (LinearMap.ext fun v ↦
      ((mem_simpleKernel_iff G).mp hg V v).trans (one_apply_eq_self v).symm)]
    exact IsNilpotent.zero

end FiniteTypeCommHopfAlgCat

end TauCeti
