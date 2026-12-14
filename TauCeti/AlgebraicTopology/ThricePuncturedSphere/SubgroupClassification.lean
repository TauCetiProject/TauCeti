/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.Classification
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.ConjugacyClass
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed.Equivalence

/-!
# Marked permutation triples and finite-index subgroups

A connected permutation triple with a marked sheet determines the subgroup of loops whose
monodromy fixes that sheet. Relabeling the triple and its marked sheet together does not change
the subgroup. Conversely, for nonzero `n`, every subgroup of index `n` is obtained this way,
and the marked isomorphism class is unique.

`MarkedIsoClass.subgroupEquiv` is this classification for nonzero `n`. The nonzero hypothesis
is necessary: the natural-number index of an infinite-index subgroup is zero, whereas there
are no connected triples on zero sheets. The subgroup map itself is defined for every degree.

The classification is the index-`n` slice of the classification of pointed connected covers by
their recovered subgroups (`TauCeti.ConnectedPointedCoverClass.subgroupEquiv`), composed with the
inverse of the bijection of pointed covers with marked triples
(`TauCeti.ConnectedPointedCoverClass.markedClassEquiv`). What makes the two agree is
`TauCeti.ConnectedPointedCoverClass.subgroup_markedClass`: the subgroup of loops fixing the marked
sheet is the subgroup recovered by the pointed cover.

Forgetting the marked sheet is passing to the conjugacy class of the subgroup
(`TauCeti.MarkedIsoClass.forget_eq_forget_iff`). So for nonzero `n` the isomorphism classes of
connected triples are the conjugacy classes of index-`n` subgroups
(`TauCeti.ConnectedIsoClass.subgroupConjClassEquiv`): this is the classification of connected
covers by conjugacy classes of subgroups (`TauCeti.ConnectedCoverClass.subgroupConjClassEquiv`),
read through the bijection of connected covers with isomorphism classes of triples
(`TauCeti.ConnectedCoverClass.isoClassEquiv`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 1.38.
-/

public section

open CategoryTheory Equiv MulAction FundamentalGroup

namespace TauCeti

open ThricePuncturedSphere

variable {n : ℕ}

namespace MarkedIsoClass

/-- The subgroup of loops whose monodromy fixes the marked sheet. The representation is the
unique one taking the two peripheral generators to the first two permutations of the triple. -/
noncomputable def subgroup (c : MarkedIsoClass n) :
    Subgroup (FundamentalGroup ThricePuncturedSphere basePt) :=
  lift
    (fun t i => (stabilizer (Perm (Fin n)) i).comap
      (peripheralBasis.lift ![t.val.σ0, t.val.σ1]))
    (by
      intro τ t i
      have hρ : peripheralBasis.lift ![(τ • t).val.σ0, (τ • t).val.σ1] =
          (MulAut.conj τ).toMonoidHom.comp (peripheralBasis.lift ![t.val.σ0, t.val.σ1]) := by
        apply fundamentalGroup_hom_ext <;> simp
      ext γ
      simp only [Subgroup.mem_comap, mem_stabilizer_iff, Perm.smul_def]
      rw [hρ, MonoidHom.comp_apply]
      simp [MulAut.conj_apply, Perm.mul_apply]) c

/-- The subgroup of a representative consists of the loops fixing its marked label. -/
@[simp]
theorem subgroup_mk (t : ConnectedTriple n) (i : Fin n) :
    (mk t i).subgroup = (stabilizer (Perm (Fin n)) i).comap
      (peripheralBasis.lift ![t.val.σ0, t.val.σ1]) :=
  lift_mk _ _ t i

/-- Membership in the subgroup is the fixed-label equation in the peripheral representation. -/
theorem mem_subgroup_mk_iff (t : ConnectedTriple n) (i : Fin n)
    (γ : FundamentalGroup ThricePuncturedSphere basePt) :
    γ ∈ (mk t i).subgroup ↔ peripheralBasis.lift ![t.val.σ0, t.val.σ1] γ i = i := by
  simp [mem_stabilizer_iff, Perm.smul_def]

end MarkedIsoClass

namespace ConnectedFiberNumberedCover

/-- The subgroup of the marked monodromy triple is precisely the subgroup recovered from the
point of the cover carrying that label. -/
theorem subgroup_mk_connectedTriple (c : ConnectedFiberNumberedCover
    (X := TopCat.of ThricePuncturedSphere) basePt n) (i : Fin n) :
    (MarkedIsoClass.mk c.connectedTriple i).subgroup =
      (mapOfEq ⟨c.cover.proj, c.cover.isCoveringMap_proj.continuous⟩ (c.ν.symm i).property).range
          := by
  have hρ : peripheralBasis.lift ![c.connectedTriple.val.σ0, c.connectedTriple.val.σ1] =
      c.ν.permCongrHom.toMonoidHom.comp (c.cover.isCoveringMap_proj.monodromyPerm basePt) := by
    apply fundamentalGroup_hom_ext <;>
      simp [coe_connectedTriple, IsCoveringMap.monodromyTriple_σ0,
        IsCoveringMap.monodromyTriple_σ1]
  rw [MarkedIsoClass.subgroup_mk, hρ,
    ← c.cover.isCoveringMap_proj.comap_stabilizer_monodromyPerm]
  ext γ
  simp [mem_stabilizer_iff, permCongr_apply, Equiv.eq_symm_apply]

end ConnectedFiberNumberedCover

namespace MarkedIsoClass

/-- Every marked class is represented by the monodromy triple of a numbered cover. -/
theorem exists_eq_mk_connectedTriple (c : MarkedIsoClass n) :
    ∃ (d : ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt n)
      (i : Fin n), mk d.connectedTriple i = c := by
  obtain ⟨t, i, rfl⟩ := mk_surjective c
  obtain ⟨C, hC⟩ := ConnectedFiberNumberedCoverClass.triple_surjective t
  obtain ⟨d, rfl⟩ := ConnectedFiberNumberedCoverClass.mk_surjective C
  rw [ConnectedFiberNumberedCoverClass.triple_mk] at hC
  exact ⟨d, i, congrArg (fun t ↦ mk t i) hC⟩

/-- The subgroup of a marked connected triple has index equal to its degree. -/
theorem index_subgroup (c : MarkedIsoClass n) : c.subgroup.index = n := by
  obtain ⟨d, i, rfl⟩ := c.exists_eq_mk_connectedTriple
  rw [ConnectedFiberNumberedCover.subgroup_mk_connectedTriple]
  rw [← d.cover.isCoveringMap_proj.card_fiber_eq_index (d.ν.symm i), Nat.card_congr d.ν,
    Nat.card_fin]

end MarkedIsoClass

/-- **A pointed class and its marked class recover the same subgroup**: the subgroup of loops
fixing the marked sheet is the subgroup recovered by the corresponding pointed cover. -/
theorem ConnectedPointedCoverClass.subgroup_markedClass
    (C : ConnectedPointedCoverClass (X := TopCat.of ThricePuncturedSphere) basePt n) :
    C.markedClass.subgroup = (ConnectedPointedCoverClass.subgroup C).val := by
  obtain ⟨N, i, rfl⟩ := C.exists_markLabel_eq
  obtain ⟨d, rfl⟩ := ConnectedFiberNumberedCoverClass.mk_surjective N
  rw [ConnectedFiberNumberedCoverClass.markedClass_markLabel,
    ConnectedFiberNumberedCoverClass.triple_mk,
    ConnectedFiberNumberedCover.subgroup_mk_connectedTriple,
    ConnectedFiberNumberedCoverClass.markLabel_mk, ConnectedPointedCoverClass.subgroup_mk,
    ConnectedPointedCover.subgroup_def]
  -- `markLabel` exposes its cover and point, so the two recovered subgroups agree.
  rfl

namespace MarkedIsoClass

/-- **Marked connected triples of nonzero degree `n` classify the index-`n` subgroups of the
fundamental group of the thrice-punctured sphere**: this is the index-`n` slice of the
classification of pointed covers (`TauCeti.ConnectedPointedCoverClass.subgroupEquiv`), read
through the bijection of pointed covers with marked triples
(`TauCeti.ConnectedPointedCoverClass.markedClassEquiv`). -/
noncomputable def subgroupEquiv [NeZero n] :
    MarkedIsoClass n ≃
      {H : Subgroup (FundamentalGroup ThricePuncturedSphere basePt) // H.index = n} :=
  ConnectedPointedCoverClass.markedClassEquiv.symm.trans ConnectedPointedCoverClass.subgroupEquiv

/-- The classification sends a marked class to its fixed-sheet subgroup. -/
@[simp]
theorem coe_subgroupEquiv_apply [NeZero n] (c : MarkedIsoClass n) :
    (subgroupEquiv c).val = c.subgroup := by
  rw [subgroupEquiv, Equiv.trans_apply, ConnectedPointedCoverClass.subgroupEquiv_apply,
    ← ConnectedPointedCoverClass.subgroup_markedClass,
    ConnectedPointedCoverClass.markedClass_markedClassEquiv_symm]

/-- The marked class assigned to an index-`n` subgroup recovers that subgroup. -/
@[simp]
theorem subgroup_subgroupEquiv_symm [NeZero n]
    (H : {H : Subgroup (FundamentalGroup ThricePuncturedSphere basePt) // H.index = n}) :
    (subgroupEquiv.symm H).subgroup = H.val :=
  (coe_subgroupEquiv_apply _).symm.trans (congrArg Subtype.val (subgroupEquiv.apply_symm_apply H))

end MarkedIsoClass

/-! ### Isomorphism classes of triples and conjugacy classes of subgroups -/

namespace ConnectedIsoClass

/-- **Isomorphism classes of connected triples of nonzero degree `n` classify the conjugacy classes
of index-`n` subgroups of the fundamental group of the thrice-punctured sphere**: this is the
classification of connected covers by conjugacy classes of subgroups
(`TauCeti.ConnectedCoverClass.subgroupConjClassEquiv`), read through the bijection of connected
covers with isomorphism classes of connected triples
(`TauCeti.ConnectedCoverClass.isoClassEquiv`). -/
noncomputable def subgroupConjClassEquiv [NeZero n] :
    ConnectedIsoClass n ≃
      MulAction.orbitRel.Quotient (ConjAct (FundamentalGroup ThricePuncturedSphere basePt))
        (Subgroup.ofIndex (FundamentalGroup ThricePuncturedSphere basePt) n) :=
  ConnectedCoverClass.isoClassEquiv.symm.trans ConnectedCoverClass.subgroupConjClassEquiv

/-- The classification sends the class of a triple to the conjugacy class of the subgroup of loops
fixing any one of its sheets. -/
@[simp]
theorem subgroupConjClassEquiv_forget [NeZero n] (c : MarkedIsoClass n) :
    subgroupConjClassEquiv c.forget =
      Quotient.mk'' ⟨c.subgroup, Subgroup.mem_ofIndex.2 c.index_subgroup⟩ := by
  set C := ConnectedPointedCoverClass.markedClassEquiv.symm c
  have hC : C.markedClass = c := ConnectedPointedCoverClass.markedClass_markedClassEquiv_symm c
  have hforget : c.forget = C.forgetPoint.isoClass := by
    rw [ConnectedPointedCoverClass.isoClass_forgetPoint, hC]
  rw [subgroupConjClassEquiv, Equiv.trans_apply, hforget, ← ConnectedCoverClass.isoClassEquiv_apply,
    Equiv.symm_apply_apply, ConnectedCoverClass.subgroupConjClassEquiv_apply,
    ConnectedCoverClass.subgroupConjClass_forgetPoint,
    ConnectedPointedCoverClass.subgroupConjClass_def]
  exact congrArg Quotient.mk'' <| Subtype.ext <| by
    rw [← ConnectedPointedCoverClass.subgroup_markedClass, hC]

end ConnectedIsoClass

namespace MarkedIsoClass

/-- **Forgetting the marked sheet is passing to the conjugacy class of the subgroup.** Two marked
connected triples have isomorphic underlying triples exactly when their subgroups of loops fixing
the marked sheet are conjugate. -/
theorem forget_eq_forget_iff {c c' : MarkedIsoClass n} :
    c.forget = c'.forget ↔
      ∃ γ : FundamentalGroup ThricePuncturedSphere basePt,
        c.subgroup.map (MulAut.conj γ).toMonoidHom = c'.subgroup := by
  obtain _ | n := n
  · obtain ⟨_, i, -⟩ := mk_surjective c
    exact i.elim0
  rw [← ConnectedIsoClass.subgroupConjClassEquiv.apply_eq_iff_eq,
    ConnectedIsoClass.subgroupConjClassEquiv_forget,
    ConnectedIsoClass.subgroupConjClassEquiv_forget]
  exact Subgroup.ofIndex_mk_eq_mk_iff

end MarkedIsoClass

end TauCeti
