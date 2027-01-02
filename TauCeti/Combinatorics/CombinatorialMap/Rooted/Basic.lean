/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Relabelling
import TauCeti.GroupTheory.Perm.Subgroup
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Rooted and pointed classes of combinatorial maps

A *rooted* map is a map with a distinguished dart, the root. On a fixed type `D` of darts with a
fixed root `r`, two maps are the same rooted map when a relabelling of the darts that fixes `r`
carries one to the other. For a property `P` of maps, `TauCeti.CombinatorialMap.RootedClass P r` is
the type of the maps with property `P` up to these relabellings.

A *pointed* map has in addition a distinguished vertex. The vertex is given by one of its darts:
`TauCeti.CombinatorialMap.PointedRootedClass P r` is the type of the pairs of a map with property
`P` and a dart, up to the relabellings that fix `r` and carry the vertex of the first dart to the
vertex of the second.

A relabelling that fixes a connected map and a dart is the identity, so for a property of connected
maps on `n` darts that is invariant under the relabellings fixing `r`, each rooted class consists of
`(n - 1)!` maps. This gives the number of rooted classes from the number of labelled maps, and the
number of pointed rooted classes from the number of pairs of a labelled map and a vertex.

## Main definitions

* `TauCeti.CombinatorialMap.RootedClass`, `TauCeti.CombinatorialMap.PointedRootedClass`: rooted
  classes and pointed rooted classes, with their constructors `mk` and eliminators `lift`.
* `TauCeti.CombinatorialMap.RootedClass.transportEquiv`,
  `TauCeti.CombinatorialMap.PointedRootedClass.transportEquiv`: the equivalences on rooted and
  pointed rooted classes induced by a bijection of the dart types.
* `TauCeti.CombinatorialMap.RootedClass.rootFaceDegree`: the degree of the face of the root.
* `TauCeti.CombinatorialMap.RootedClass.equivSubtype`: passing to a stronger map property is
  equivalent to taking the corresponding subtype of rooted classes.
* `TauCeti.CombinatorialMap.PointedRootedClass.forget`: forget the marked vertex.
* `TauCeti.CombinatorialMap.RootedClass.prodStabilizerEquiv`: for a property of connected maps
  invariant under the relabellings fixing the root, a labelled map is a rooted class with a
  relabelling fixing the root.
* `TauCeti.CombinatorialMap.PointedRootedClass.sigmaVertexEquiv`: for a property of connected maps,
  a pointed rooted class is a rooted class with a vertex of its chosen representative.

## Main statements

In the first two statements, the maps have `n` darts, with `n` finite, and `P` is a property of
connected maps that is invariant under the relabellings fixing the root.

* `TauCeti.CombinatorialMap.natCard_rootedClass_mul`: the number of rooted classes times
  `(n - 1)!` is the number of maps with property `P`.
* `TauCeti.CombinatorialMap.natCard_pointedRootedClass_mul`: the number of pointed rooted classes
  times `(n - 1)!` is the number of pairs of a map with property `P` and a vertex.
* `TauCeti.CombinatorialMap.natCard_pointedRootedClass_of_vertexCount_eq`: if all the maps with
  property `P` are connected with `v` vertices, there are `v` times as many pointed rooted classes
  as rooted classes.

## References

* J.-F. Le Gall, G. Miermont, *Scaling limits of random trees and planar maps*, in: Probability
  and Statistical Physics in Two and More Dimensions, Clay Math. Proc. 15 (2012), 155-211,
  Definition 5.2 and Proposition 5.1 (rooted maps and their absence of symmetry).
-/

open Equiv Function

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} {P : CombinatorialMap D → Prop} {r : D}

/-- Transport along `e` carries a relabelling fixing the root to the transported relabelling fixing
the transported root, and commutes with relabelling the map. -/
private theorem permCongr_and_transport_iff {D' : Type*} (e : D ≃ D') (r : D)
    {M M' : CombinatorialMap D} (τ : Perm D) :
    (τ r = r ∧ τ • M = M') ↔
      (e.permCongr τ (e r) = e r ∧ e.permCongr τ • M.transport e = M'.transport e) :=
  and_congr (by simp) (by rw [← transport_smul, transport_inj])

/-! ### Rooted classes -/

/-- Two maps with property `P` are related when a relabelling that fixes `r` carries one to the
other. -/
private def rootedSetoid (P : CombinatorialMap D → Prop) (r : D) : Setoid {M // P M} :=
  (MulAction.orbitRel (MulAction.stabilizer (Perm D) r) (CombinatorialMap D)).comap Subtype.val

/-- Two maps with property `P` are related in `rootedSetoid` iff a relabelling fixing the root
carries one to the other. -/
private theorem rootedSetoid_iff {M M' : {M // P M}} :
    rootedSetoid P r M M' ↔ ∃ τ : Perm D, τ r = r ∧ τ • M.val = M'.val := by
  rw [Setoid.comm', rootedSetoid, Setoid.comap_rel, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  simp [Subgroup.smul_def]

/-- Transport along `e` gives an equivalence between the subtypes of maps satisfying `P` and
`P'`. -/
private def subtypeTransportEquiv {D' : Type*} {P' : CombinatorialMap D' → Prop}
    (e : D ≃ D') (h : ∀ M, P M ↔ P' (M.transport e)) :
    {M // P M} ≃ {M // P' M} :=
  Equiv.subtypeEquiv (transportEquiv e) fun M ↦ by
    rw [transportEquiv_apply]
    exact h M

/-- The value of the transported map in `subtypeTransportEquiv` is the transport of the map. -/
private theorem subtypeTransportEquiv_apply_val {D' : Type*} {P' : CombinatorialMap D' → Prop}
    (e : D ≃ D') (h : ∀ M, P M ↔ P' (M.transport e)) (M : {M // P M}) :
    (subtypeTransportEquiv e h M).val = M.val.transport e := by
  simp [subtypeTransportEquiv]

/-- `subtypeTransportEquiv` sends a map to its transport along `e`. -/
private theorem subtypeTransportEquiv_apply {D' : Type*} {P' : CombinatorialMap D' → Prop}
    (e : D ≃ D') (h : ∀ M, P M ↔ P' (M.transport e)) (M : {M // P M}) :
    subtypeTransportEquiv e h M = ⟨M.val.transport e, (h M.val).1 M.property⟩ :=
  Subtype.ext (subtypeTransportEquiv_apply_val e h M)

/-- The *rooted classes* of maps with property `P`: the maps on `D` with property `P`, rooted at
`r`, up to the relabellings that fix the root `r`. -/
def RootedClass (P : CombinatorialMap D → Prop) (r : D) : Type _ :=
  Quotient (rootedSetoid P r)

namespace RootedClass

/-- The rooted class of a map with property `P`. -/
def mk (r : D) (M : {M // P M}) : RootedClass P r := Quotient.mk _ M

/-- The rooted class of a map is its class in the quotient by `rootedSetoid`. -/
private theorem mk_def (M : {M // P M}) : mk r M = Quotient.mk (rootedSetoid P r) M := rfl

/-- Two maps have the same rooted class iff a relabelling that fixes the root carries the first to
the second. -/
theorem mk_eq_mk_iff {M M' : {M // P M}} :
    mk r M = mk r M' ↔ ∃ τ : Perm D, τ r = r ∧ τ • M.val = M'.val :=
  Quotient.eq.trans rootedSetoid_iff

/-- Every rooted class is the class of a map. -/
theorem mk_surjective : Surjective (mk r : {M // P M} → RootedClass P r) :=
  Quotient.mk_surjective

/-- There are finitely many rooted classes of maps on a finite type of darts. -/
instance [Finite D] : Finite (RootedClass P r) := Finite.of_surjective _ mk_surjective

/-- A chosen map in a rooted class. -/
noncomputable def out (c : RootedClass P r) : {M // P M} := Quotient.out c

/-- The rooted class of the chosen map of `c` is `c`. -/
@[simp]
theorem mk_out (c : RootedClass P r) : mk r c.out = c := Quotient.out_eq c

/-- Two rooted classes are equal iff a relabelling that fixes the root carries the chosen map of the
first to that of the second. -/
theorem eq_iff_exists_smul_out_eq {c c' : RootedClass P r} :
    c = c' ↔ ∃ τ : Perm D, τ r = r ∧ τ • c.out.val = c'.out.val := by
  rw [← mk_eq_mk_iff, mk_out, mk_out]

/-- A map with property `P` is the image of the chosen map of its rooted class under a relabelling
that fixes the root. -/
theorem exists_smul_out_mk (M : {M // P M}) :
    ∃ τ : Perm D, τ r = r ∧ τ • (mk r M).out.val = M.val :=
  mk_eq_mk_iff.1 (mk_out _)

/-- A function on the maps with property `P` that does not change under the relabellings fixing the
root descends to rooted classes. -/
def lift {β : Sort*} (f : {M // P M} → β)
    (hf : ∀ (M M' : {M // P M}) (τ : Perm D), τ r = r → τ • M.val = M'.val → f M = f M') :
    RootedClass P r → β :=
  Quotient.lift f fun M M' h ↦
    have ⟨τ, hr, hτ⟩ := mk_eq_mk_iff.1 (Quotient.sound h)
    hf M M' τ hr hτ

/-- The descended function takes the value of the original function on a representative. -/
@[simp]
theorem lift_mk {β : Sort*} (f : {M // P M} → β)
    (hf : ∀ (M M' : {M // P M}) (τ : Perm D), τ r = r → τ • M.val = M'.val → f M = f M')
    (M : {M // P M}) : lift f hf (mk r M) = f M := (rfl)

/-- If `Q` implies `P` and is characterized on representatives by a predicate `S` on rooted
classes with property `P`, the rooted classes with property `Q` are equivalent to the subtype
of those classes satisfying `S`. -/
def equivSubtype {Q : CombinatorialMap D → Prop} {S : RootedClass P r → Prop}
    (hQP : ∀ ⦃M⦄, Q M → P M) (hS : ∀ M : {M // P M}, Q M.val ↔ S (mk r M)) :
    RootedClass Q r ≃ Subtype S :=
  let e : {M : {M // P M} // Q M.val} ≃ {M // Q M} :=
    Equiv.subtypeSubtypeEquivSubtype (fun h ↦ hQP h)
  let s := (rootedSetoid P r).comap (Subtype.val : {M : {M // P M} // Q M.val} → _)
  let e₁ : RootedClass Q r ≃ Quotient s :=
    Quotient.congr e.symm fun _ _ ↦ by
      simp only [s, Setoid.comap_rel, rootedSetoid_iff]
      -- The subtype equivalence retains the underlying maps of the two representatives.
      rfl
  e₁.trans (Equiv.subtypeQuotientEquivQuotientSubtype _ S hS (fun _ _ ↦ Iff.rfl)).symm

/-- The equivalence on a representative retains the same rooted map and records its property in
the subtype. -/
@[simp]
theorem equivSubtype_mk {Q : CombinatorialMap D → Prop} {S : RootedClass P r → Prop}
    (hQP : ∀ ⦃M⦄, Q M → P M) (hS : ∀ M : {M // P M}, Q M.val ↔ S (mk r M))
    (M : {M // Q M}) :
    (equivSubtype hQP hS (mk r M)).val = mk r ⟨M.val, hQP M.property⟩ := by
  simp only [equivSubtype, mk_def]
  -- The quotient maps and the subtype equivalence compute on representatives.
  rfl

/-- The inverse equivalence sends the class of a map that satisfies `S` to the class of the same
map, with its property `Q`. -/
@[simp]
theorem equivSubtype_symm_mk {Q : CombinatorialMap D → Prop} {S : RootedClass P r → Prop}
    (hQP : ∀ ⦃M⦄, Q M → P M) (hS : ∀ M : {M // P M}, Q M.val ↔ S (mk r M))
    (M : {M // P M}) (h : S (mk r M)) :
    (equivSubtype hQP hS).symm ⟨mk r M, h⟩ = mk r ⟨M.val, (hS M).2 h⟩ := by
  refine (Equiv.symm_apply_eq _).2 (Subtype.ext ?_)
  rw [equivSubtype_mk]

/-- The degree of the root face of a rooted class, that is, of the face of the root. -/
noncomputable def rootFaceDegree : RootedClass P r → ℕ :=
  lift (fun M ↦ M.val.faceDegree r) fun M M' τ hr hτ ↦ by
    rw [← hτ, smul_eq_transport, faceDegree_transport, τ.symm_apply_eq.2 hr.symm]

/-- The degree of the root face of the class of a map is the degree of the face of the root. -/
@[simp]
theorem rootFaceDegree_mk (M : {M // P M}) : (mk r M).rootFaceDegree = M.val.faceDegree r := by
  rw [rootFaceDegree, lift_mk]

/-- The degree of the face of the root in the chosen map of a rooted class is the degree of the root
face of the class. -/
@[simp]
theorem faceDegree_out (c : RootedClass P r) : c.out.val.faceDegree r = c.rootFaceDegree := by
  rw [← rootFaceDegree_mk, mk_out]

/-- For a property of connected maps that is invariant under the relabellings fixing the root, a
map with this property is a rooted class together with a relabelling fixing the root, applied to
the chosen map of the class. -/
noncomputable def prodStabilizerEquiv (hconn : ∀ M, P M → M.IsConnected)
    (hP : ∀ (M : CombinatorialMap D) (τ : Perm D), τ r = r → P M → P (τ • M)) :
    RootedClass P r × MulAction.stabilizer (Perm D) r ≃ {M // P M} :=
  Equiv.ofBijective (fun x ↦ ⟨x.2.val • x.1.out.val,
      hP _ _ (Perm.mem_stabilizer_iff.1 x.2.property) x.1.out.property⟩) <| by
    refine ⟨fun ⟨c, τ, hτ⟩ ⟨c', τ', hτ'⟩ h ↦ ?_, fun M ↦ ?_⟩
    · replace h : τ • c.out.val = τ' • c'.out.val := congrArg Subtype.val h
      have hr : (τ'⁻¹ * τ) r = r :=
        Perm.mem_stabilizer_iff.1 (mul_mem (inv_mem hτ') hτ)
      have hfix : (τ'⁻¹ * τ) • c.out.val = c'.out.val := by rw [mul_smul, h, inv_smul_smul]
      obtain rfl : c = c' := eq_iff_exists_smul_out_eq.2 ⟨_, hr, hfix⟩
      have := (hconn _ c.out.property).eq_one_of_smul_eq_of_apply_eq hfix hr
      obtain rfl : τ' = τ := inv_mul_eq_one.1 this
      rfl
    · obtain ⟨τ, hr, hτ⟩ := exists_smul_out_mk (r := r) M
      exact ⟨(mk r M, ⟨τ, Perm.mem_stabilizer_iff.2 hr⟩), Subtype.ext hτ⟩

/-- The map given by a rooted class and a relabelling fixing the root is the relabelling of the
chosen map of the class. -/
@[simp]
theorem coe_prodStabilizerEquiv_apply (hconn : ∀ M, P M → M.IsConnected)
    (hP : ∀ (M : CombinatorialMap D) (τ : Perm D), τ r = r → P M → P (τ • M))
    (x : RootedClass P r × MulAction.stabilizer (Perm D) r) :
    (prodStabilizerEquiv hconn hP x : CombinatorialMap D) = x.1.out.val.transport x.2 := (rfl)

/-- The map given by a rooted class and a relabelling fixing the root lies in this class. -/
@[simp]
theorem mk_prodStabilizerEquiv (hconn : ∀ M, P M → M.IsConnected)
    (hP : ∀ (M : CombinatorialMap D) (τ : Perm D), τ r = r → P M → P (τ • M))
    (x : RootedClass P r × MulAction.stabilizer (Perm D) r) :
    mk r (prodStabilizerEquiv hconn hP x) = x.1 := by
  refine Eq.trans ?_ (mk_out x.1)
  refine (mk_eq_mk_iff.2 ⟨x.2, Perm.mem_stabilizer_iff.1 x.2.property, ?_⟩).symm
  rw [coe_prodStabilizerEquiv_apply, smul_eq_transport]

section Transport

variable {D' : Type*} {P' : CombinatorialMap D' → Prop}

/-- Transporting the darts of a map along a bijection `e : D ≃ D'` induces an equivalence from
the rooted classes of maps with property `P` on `D`, rooted at `r`, to the rooted classes of maps
with property `P'` on `D'`, rooted at `e r`, whenever `P M ↔ P' (M.transport e)` for every map
`M`. A map is sent to its transport along `e`. -/
def transportEquiv (e : D ≃ D') (h : ∀ M, P M ↔ P' (M.transport e)) (r : D) :
    RootedClass P r ≃ RootedClass P' (e r) :=
  Quotient.congr (subtypeTransportEquiv e h) fun M M' ↦ by
    rw [rootedSetoid_iff, rootedSetoid_iff, subtypeTransportEquiv_apply_val,
      subtypeTransportEquiv_apply_val]
    refine e.permCongr.exists_congr fun τ ↦ ?_
    exact permCongr_and_transport_iff e r τ

/-- The transport of a rooted class is the rooted class of the transported map. -/
@[simp]
theorem transportEquiv_mk (e : D ≃ D') (h : ∀ M, P M ↔ P' (M.transport e)) (r : D)
    (M : {M // P M}) :
    transportEquiv e h r (mk r M) = mk (e r) ⟨M.val.transport e, (h M.val).1 M.property⟩ := by
  rw [transportEquiv, mk_def, mk_def]
  -- `Quotient.congr` is an equivalence of quotients: state the goal in terms of these types.
  unfold RootedClass
  rw [Quotient.congr_mk, subtypeTransportEquiv_apply]

/-- The inverse transport of a rooted class is the rooted class of the inverse transported map. -/
@[simp]
theorem transportEquiv_symm_mk (e : D ≃ D') (h : ∀ M, P M ↔ P' (M.transport e)) (r : D)
    (M : {M // P' M}) :
    (transportEquiv e h r).symm (mk (e r) M) =
      mk r ⟨M.val.transport e.symm,
        (h (M.val.transport e.symm)).2 (by simpa using M.property)⟩ := by
  rw [Equiv.symm_apply_eq, transportEquiv_mk]
  simp

/-- Transport preserves the degree of the root face. -/
@[simp]
theorem rootFaceDegree_transportEquiv (e : D ≃ D') (h : ∀ M, P M ↔ P' (M.transport e)) (r : D)
    (c : RootedClass P r) : (transportEquiv e h r c).rootFaceDegree = c.rootFaceDegree := by
  obtain ⟨M, rfl⟩ := mk_surjective c
  simp

end Transport

end RootedClass

/-- **Counting rooted maps by labelled maps.** Let `P` be a property of connected maps on `n` darts
that is invariant under the relabellings fixing the root. Then the number of rooted classes of maps
with property `P`, times `(n - 1)!`, is the number of maps with property `P`. -/
theorem natCard_rootedClass_mul [Finite D] (hconn : ∀ M, P M → M.IsConnected)
    (hP : ∀ (M : CombinatorialMap D) (τ : Perm D), τ r = r → P M → P (τ • M)) :
    Nat.card (RootedClass P r) * (Nat.card D - 1).factorial = Nat.card {M // P M} := by
  rw [← Nat.card_congr (RootedClass.prodStabilizerEquiv hconn hP), Nat.card_prod,
    Perm.natCard_stabilizer]

/-! ### Pointed rooted classes -/

/-- Two pairs of a map with property `P` and a dart are related when a relabelling that fixes `r`
carries the first map to the second and the vertex of the first dart to the vertex of the second.
-/
private def pointedRootedSetoid (P : CombinatorialMap D → Prop) (r : D) :
    Setoid ({M // P M} × D) where
  r x y := ∃ τ : Perm D, τ r = r ∧ τ • x.1.val = y.1.val ∧
    y.1.val.vertexOf (τ x.2) = y.1.val.vertexOf y.2
  iseqv :=
    { refl _ := ⟨1, rfl, one_smul _ _, rfl⟩
      symm := by
        rintro ⟨⟨M, hM⟩, p⟩ ⟨⟨_, hM'⟩, p'⟩ ⟨τ, hr, rfl, hp⟩
        refine ⟨τ⁻¹, Perm.inv_eq_iff_eq.2 hr.symm, inv_smul_smul τ M, ?_⟩
        simpa [eq_comm, Perm.inv_def] using hp
      trans := by
        rintro ⟨⟨M, hM⟩, p⟩ ⟨⟨_, hM'⟩, p'⟩ ⟨⟨_, hM''⟩, p''⟩ ⟨τ, hr, rfl, hp⟩ ⟨τ', hr', rfl, hp'⟩
        refine ⟨τ' * τ, by simp [hr, hr'], mul_smul τ' τ M, Eq.trans ?_ hp'⟩
        simpa using hp }

/-- Two pointed maps are related in `pointedRootedSetoid` iff a relabelling fixing the root
carries the first map to the second and the first marked vertex to the second. -/
private theorem pointedRootedSetoid_iff {M M' : {M // P M}} {p p' : D} :
    pointedRootedSetoid P r (M, p) (M', p') ↔
      ∃ τ : Perm D, τ r = r ∧ τ • M.val = M'.val ∧
        M'.val.vertexOf (τ p) = M'.val.vertexOf p' :=
  Iff.rfl

/-- The *pointed rooted classes* of maps with property `P`: the pairs of a map on `D` with property
`P`, rooted at `r`, and a dart that marks its vertex, up to the relabellings that fix the root `r`
and carry the marked vertex to the marked vertex. -/
def PointedRootedClass (P : CombinatorialMap D → Prop) (r : D) : Type _ :=
  Quotient (pointedRootedSetoid P r)

namespace PointedRootedClass

/-- The pointed rooted class of a map with property `P`, pointed at the vertex of the dart `p`. -/
def mk (r : D) (M : {M // P M}) (p : D) : PointedRootedClass P r := Quotient.mk _ (M, p)

/-- The pointed rooted class of a map and a dart is the class of this pair in the quotient by
`pointedRootedSetoid`. -/
private theorem mk_def (M : {M // P M}) (p : D) :
    mk r M p = Quotient.mk (pointedRootedSetoid P r) (M, p) := rfl

/-- Two pointed maps have the same pointed rooted class iff a relabelling that fixes the root
carries the first map to the second and the first marked vertex to the second. -/
theorem mk_eq_mk_iff {M M' : {M // P M}} {p p' : D} :
    mk r M p = mk r M' p' ↔
      ∃ τ : Perm D, τ r = r ∧ τ • M.val = M'.val ∧ M'.val.vertexOf (τ p) = M'.val.vertexOf p' :=
  Quotient.eq.trans pointedRootedSetoid_iff

/-- Two darts of the same vertex mark the same pointed rooted class. -/
theorem mk_eq_mk_of_vertexOf_eq {M : {M // P M}} {p p' : D}
    (h : M.val.vertexOf p = M.val.vertexOf p') : mk r M p = mk r M p' :=
  mk_eq_mk_iff.2 ⟨1, rfl, one_smul _ _, h⟩

/-- Every pointed rooted class is the class of a map and a dart. -/
theorem exists_mk_eq (c : PointedRootedClass P r) : ∃ M p, mk r M p = c :=
  Quotient.inductionOn c fun x ↦ ⟨x.1, x.2, rfl⟩

/-- There are finitely many pointed rooted classes of maps on a finite type of darts. -/
instance [Finite D] : Finite (PointedRootedClass P r) :=
  Finite.of_surjective (fun x : {M // P M} × D ↦ mk r x.1 x.2) fun c ↦
    have ⟨M, p, h⟩ := c.exists_mk_eq
    ⟨(M, p), h⟩

/-- A function of a map with property `P` and a dart that takes the same value on two pointed maps
related by a relabelling fixing the root descends to pointed rooted classes. -/
def lift {β : Sort*} (f : {M // P M} → D → β)
    (hf : ∀ (M M' : {M // P M}) (p p' : D) (τ : Perm D), τ r = r → τ • M.val = M'.val →
      M'.val.vertexOf (τ p) = M'.val.vertexOf p' → f M p = f M' p') : PointedRootedClass P r → β :=
  Quotient.lift (fun x ↦ f x.1 x.2) fun x y ⟨τ, hr, hτ, hp⟩ ↦ hf x.1 y.1 x.2 y.2 τ hr hτ hp

/-- The descended function takes the value of the original function on a representative. -/
@[simp]
theorem lift_mk {β : Sort*} (f : {M // P M} → D → β)
    (hf : ∀ (M M' : {M // P M}) (p p' : D) (τ : Perm D), τ r = r → τ • M.val = M'.val →
      M'.val.vertexOf (τ p) = M'.val.vertexOf p' → f M p = f M' p') (M : {M // P M}) (p : D) :
    lift f hf (mk r M p) = f M p := (rfl)

/-- The rooted class obtained by forgetting the marked vertex. -/
def forget : PointedRootedClass P r → RootedClass P r :=
  lift (fun M _ ↦ RootedClass.mk r M) fun _ _ _ _ τ hr hτ _ ↦
    RootedClass.mk_eq_mk_iff.2 ⟨τ, hr, hτ⟩

/-- Forgetting the marked vertex of the class of a pointed map gives the class of the map. -/
@[simp]
theorem forget_mk (M : {M // P M}) (p : D) : (mk r M p).forget = RootedClass.mk r M := by
  rw [forget, lift_mk]

/-- For a property of connected maps, a pointed rooted class is a rooted class together with a
vertex of the chosen map of this class. -/
noncomputable def sigmaVertexEquiv (hconn : ∀ M, P M → M.IsConnected) :
    (Σ c : RootedClass P r, c.out.val.Vertex) ≃ PointedRootedClass P r :=
  Equiv.ofBijective (fun x ↦ mk r x.1.out x.2.out) <| by
    refine ⟨fun ⟨c, v⟩ ⟨c', v'⟩ h ↦ ?_, fun c ↦ ?_⟩
    · obtain rfl : c = c' := by simpa using congrArg forget h
      obtain ⟨τ, hr, hτ, hv⟩ := mk_eq_mk_iff.1 h
      obtain rfl := (hconn _ c.out.property).eq_one_of_smul_eq_of_apply_eq hτ hr
      simpa using hv
    · obtain ⟨M, p, rfl⟩ := c.exists_mk_eq
      obtain ⟨τ, hr, hτ⟩ := RootedClass.exists_smul_out_mk (r := r) M
      refine ⟨⟨RootedClass.mk r M, vertexOf _ (τ.symm p)⟩, mk_eq_mk_iff.2 ⟨τ, hr, hτ, ?_⟩⟩
      rw [← hτ]
      simp

/-- The pointed rooted class given by a rooted class `c` and the vertex of a dart `p` of the chosen
map of `c` is the class of this map, pointed at the vertex of `p`. -/
@[simp]
theorem sigmaVertexEquiv_vertexOf (hconn : ∀ M, P M → M.IsConnected) (c : RootedClass P r)
    (p : D) : sigmaVertexEquiv hconn ⟨c, c.out.val.vertexOf p⟩ = mk r c.out p :=
  mk_eq_mk_of_vertexOf_eq (vertexOf_out _ _)

/-- Forgetting the marked vertex of the pointed rooted class given by a rooted class `c` and a
vertex gives `c`. -/
@[simp]
theorem forget_sigmaVertexEquiv (hconn : ∀ M, P M → M.IsConnected)
    (x : Σ c : RootedClass P r, c.out.val.Vertex) : (sigmaVertexEquiv hconn x).forget = x.1 := by
  obtain ⟨c, v⟩ := x
  obtain ⟨p, rfl⟩ := vertexOf_surjective _ v
  rw [sigmaVertexEquiv_vertexOf, forget_mk, RootedClass.mk_out]

section Transport

variable {D' : Type*} {P' : CombinatorialMap D' → Prop}

/-- Transporting the darts of a map along a bijection `e : D ≃ D'` induces an equivalence from
the pointed rooted classes of maps with property `P` on `D`, rooted at `r`, to the pointed rooted
classes of maps with property `P'` on `D'`, rooted at `e r`, whenever `P M ↔ P' (M.transport e)`
for every map `M`. A map pointed at a dart `p` is sent to its transport along `e`, pointed at
`e p`. -/
def transportEquiv (e : D ≃ D') (h : ∀ M, P M ↔ P' (M.transport e)) (r : D) :
    PointedRootedClass P r ≃ PointedRootedClass P' (e r) :=
  Quotient.congr ((subtypeTransportEquiv e h).prodCongr e) fun x y ↦ by
    rcases x with ⟨M, p⟩
    rcases y with ⟨M', p'⟩
    simp only [Equiv.prodCongr_apply, Prod.map_apply]
    rw [pointedRootedSetoid_iff, pointedRootedSetoid_iff, subtypeTransportEquiv_apply_val,
      subtypeTransportEquiv_apply_val]
    refine e.permCongr.exists_congr fun τ ↦ ?_
    rw [← and_assoc (a := τ r = r),
      ← and_assoc (a := e.permCongr τ (e r) = e r)]
    exact and_congr (permCongr_and_transport_iff e r τ) (by simp)

/-- The transport of a pointed rooted class is the pointed rooted class of the transported map,
pointed at the transported dart. -/
@[simp]
theorem transportEquiv_mk (e : D ≃ D') (h : ∀ M, P M ↔ P' (M.transport e)) (r : D)
    (M : {M // P M}) (p : D) :
    transportEquiv e h r (mk r M p) =
      mk (e r) ⟨M.val.transport e, (h M.val).1 M.property⟩ (e p) := by
  rw [transportEquiv, mk_def, mk_def]
  -- `Quotient.congr` is an equivalence of quotients: state the goal in terms of these types.
  unfold PointedRootedClass
  rw [Quotient.congr_mk, Equiv.prodCongr_apply, Prod.map_apply, subtypeTransportEquiv_apply]

/-- The inverse transport of a pointed rooted class is the pointed rooted class of the inverse
transported map, pointed at the inverse transported dart. -/
@[simp]
theorem transportEquiv_symm_mk (e : D ≃ D') (h : ∀ M, P M ↔ P' (M.transport e)) (r : D)
    (M : {M // P' M}) (p : D') :
    (transportEquiv e h r).symm (mk (e r) M p) =
      mk r ⟨M.val.transport e.symm,
        (h (M.val.transport e.symm)).2 (by simpa using M.property)⟩ (e.symm p) := by
  rw [Equiv.symm_apply_eq, transportEquiv_mk]
  simp

/-- Transporting a pointed rooted class and then forgetting the marked vertex is the transport of
the rooted class obtained by forgetting the vertex. -/
@[simp]
theorem forget_transportEquiv (e : D ≃ D') (h : ∀ M, P M ↔ P' (M.transport e)) (r : D)
    (c : PointedRootedClass P r) :
    (transportEquiv e h r c).forget = RootedClass.transportEquiv e h r c.forget := by
  obtain ⟨M, p, rfl⟩ := c.exists_mk_eq
  simp only [transportEquiv_mk, forget_mk, RootedClass.transportEquiv_mk]

end Transport

end PointedRootedClass

/-- **Counting pointed rooted maps by labelled maps.** Let `P` be a property of connected maps on
`n` darts that is invariant under the relabellings fixing the root. Then the number of pointed
rooted classes of maps with property `P`, times `(n - 1)!`, is the number of pairs of a map with
property `P` and one of its vertices. -/
theorem natCard_pointedRootedClass_mul [Finite D] (hconn : ∀ M, P M → M.IsConnected)
    (hP : ∀ (M : CombinatorialMap D) (τ : Perm D), τ r = r → P M → P (τ • M)) :
    Nat.card (PointedRootedClass P r) * (Nat.card D - 1).factorial =
      Nat.card (Σ M : {M // P M}, M.val.Vertex) := by
  -- Both sides are `(n - 1)!` times the sum over the rooted classes of the number of vertices of
  -- the chosen map.
  have := Fintype.ofFinite (RootedClass P r)
  have := Fintype.ofFinite (MulAction.stabilizer (Perm D) r)
  have := Fintype.ofFinite {M // P M}
  rw [← Nat.card_congr (PointedRootedClass.sigmaVertexEquiv hconn), Nat.card_sigma, Nat.card_sigma,
    ← (RootedClass.prodStabilizerEquiv hconn hP).sum_comp, ← Perm.natCard_stabilizer r]
  simp only [RootedClass.coe_prodStabilizerEquiv_apply, natCard_vertex, vertexCount_transport,
    Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.mul_sum, Nat.card_eq_fintype_card, mul_comm]

/-- For a property of connected maps with `v` vertices, there are `v` times as many pointed rooted
classes as rooted classes. When `D` is infinite, the counts are natural cardinalities, `0` for
infinite types. -/
theorem natCard_pointedRootedClass_of_vertexCount_eq {v : ℕ} (hconn : ∀ M, P M → M.IsConnected)
    (hv : ∀ M, P M → M.vertexCount = v) :
    Nat.card (PointedRootedClass P r) = v * Nat.card (RootedClass P r) := by
  rw [← Nat.card_congr (PointedRootedClass.sigmaVertexEquiv hconn)]
  exact Nat.card_sigma_of_forall_card_eq fun c ↦ (natCard_vertex _).trans (hv _ c.out.property)

end CombinatorialMap

end TauCeti
