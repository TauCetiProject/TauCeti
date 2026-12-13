/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Commutator.Map
public import TauCeti.GroupTheory.QuotientGroup.Prod
public import TauCeti.GroupTheory.Solvable.DerivedLength
import TauCeti.GroupTheory.Nilpotent.LowerCentralSeries

/-!
# Isoclinism of groups

Two groups `G` and `H` are isoclinic when there are isomorphisms `G ⧸ Z(G) ≃* H ⧸ Z(H)` and
`G' ≃* H'` of the central quotients and of the commutator subgroups that are compatible with the
commutator maps `TauCeti.commutatorMap`. Isoclinism is an equivalence relation that is coarser
than isomorphism: a group `G` is isoclinic to `G × A` for every commutative group `A`.

## Main definitions

* `TauCeti.Isoclinism G H`: an isoclinism from `G` to `H`.
* `TauCeti.Isoclinic G H`: the groups `G` and `H` are isoclinic.
* `TauCeti.Isoclinism.refl`, `TauCeti.Isoclinism.symm`, `TauCeti.Isoclinism.trans`,
  `MulEquiv.toIsoclinism`, `TauCeti.Isoclinism.inl`: isoclinisms from identities, inverses,
  composites, group isomorphisms and the inclusion `G → G × A` for a commutative group `A`.

## Main statements

* `TauCeti.Isoclinism.ext_centralQuotient`: an isoclinism is determined by its isomorphism of
  central quotients.
* `TauCeti.Isoclinic.refl`, `TauCeti.Isoclinic.symm`, `TauCeti.Isoclinic.trans`: isoclinism is
  an equivalence relation.
* `TauCeti.isoclinic_prod`: a group `G` is isoclinic to `G × A` for every commutative group `A`.
* `TauCeti.Isoclinic.nonempty_centralQuotient_mulEquiv`,
  `TauCeti.Isoclinic.nonempty_commutator_mulEquiv`: isoclinic groups have isomorphic central
  quotients and isomorphic commutator subgroups.
* `TauCeti.Isoclinism.centralQuotient_mk_coe`: on the commutator subgroup, the isomorphism of
  central quotients is induced by the isomorphism of commutator subgroups.
* `TauCeti.Isoclinism.coe_derived_mem_lowerCentralSeries_iff`,
  `TauCeti.Isoclinism.coe_derived_mem_derivedSeries_iff`: the isomorphism of commutator subgroups
  matches the terms of the lower central series and of the derived series from the second on.
* `TauCeti.Isoclinic.isNilpotent_iff`: isoclinic groups are nilpotent together.
* `TauCeti.Isoclinic.nilpotencyClass_eq`: nontrivial nilpotent isoclinic groups have the same
  nilpotency class.
* `TauCeti.Isoclinic.derivedLength_eq`: nontrivial isoclinic groups have the same derived length.

## References

* P. Hall, *The classification of prime-power groups*, J. reine angew. Math. 182 (1940),
  130-141: the definition pp. 132-133, the equivalence relation p. 133, the terms of the lower
  central and derived series from the second on as invariants p. 134, `G` isoclinic to `G × A`
  for commutative `A` p. 135.
-/

public section

open Subgroup
open scoped commutatorElement

namespace TauCeti

variable (G H K : Type*) [Group G] [Group H] [Group K]

/-- An isoclinism from `G` to `H`: isomorphisms of the central quotients and of the commutator
subgroups that are compatible with the commutator maps. -/
structure Isoclinism where
  /-- The isomorphism of the central quotients. -/
  centralQuotient : G ⧸ center G ≃* H ⧸ center H
  /-- The isomorphism of the commutator subgroups. -/
  derived : commutator G ≃* commutator H
  /-- The two isomorphisms are compatible with the commutator maps. -/
  compat : ∀ x y, derived (commutatorMap G x y) =
    commutatorMap H (centralQuotient x) (centralQuotient y)

attribute [simp] Isoclinism.compat

/-- The groups `G` and `H` are isoclinic: there is an isoclinism from `G` to `H`. -/
def Isoclinic : Prop := Nonempty (Isoclinism G H)

variable {G H} in
/-- Two groups are isoclinic exactly when there is an isoclinism between them. -/
theorem isoclinic_iff_nonempty : Isoclinic G H ↔ Nonempty (Isoclinism G H) :=
  (Iff.rfl)

namespace Isoclinism

variable {G H} in
/-- Two isoclinisms with the same isomorphism of central quotients are equal: the commutator
values `commutatorMap G x y` generate `commutator G`, and the compatibility condition fixes the
isomorphism of commutator subgroups on them. -/
@[ext]
theorem ext_centralQuotient {e f : Isoclinism G H} (h : e.centralQuotient = f.centralQuotient) :
    e = f := by
  let φ : commutator G →* H := (commutator H).subtype.comp e.derived.toMonoidHom
  let ψ : commutator G →* H := (commutator H).subtype.comp f.derived.toMonoidHom
  have hle : commutator G ≤ (φ.eqLocus ψ).map (commutator G).subtype := by
    refine (closure_range_commutatorMap (G := G)).symm.trans_le ((closure_le _).2 ?_)
    rintro _ ⟨⟨x, y⟩, rfl⟩
    refine ⟨commutatorMap G x y, ?_, rfl⟩
    -- Mathlib has no membership lemma for `MonoidHom.eqLocus`: the membership is `φ x = ψ x`.
    change φ _ = ψ _
    simp only [φ, ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, coe_subtype, e.compat,
      f.compat, h]
  have hd : e.derived = f.derived := MulEquiv.ext fun g ↦
    Subtype.ext ((Subgroup.mem_map_iff_mem (commutator G).subtype_injective).1 (hle g.property))
  rcases e with ⟨c, d, _⟩
  rcases f with ⟨c', d', _⟩
  cases h
  cases hd
  rfl

/-- The identity isoclinism of `G`. -/
@[refl]
def refl : Isoclinism G G where
  centralQuotient := MulEquiv.refl _
  derived := MulEquiv.refl _
  compat _ _ := rfl

/-- The identity isoclinism acts on central quotients as the identity. -/
@[simp]
theorem refl_centralQuotient : (refl G).centralQuotient = MulEquiv.refl _ :=
  (rfl)

/-- The identity isoclinism acts on commutator subgroups as the identity. -/
@[simp]
theorem refl_derived : (refl G).derived = MulEquiv.refl _ :=
  (rfl)

variable {G H K}

/-- The inverse of an isoclinism. -/
@[symm]
def symm (e : Isoclinism G H) : Isoclinism H G where
  centralQuotient := e.centralQuotient.symm
  derived := e.derived.symm
  compat x y := by
    rw [MulEquiv.symm_apply_eq, e.compat, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- The inverse isoclinism acts on central quotients by the inverse isomorphism. -/
@[simp]
theorem symm_centralQuotient (e : Isoclinism G H) :
    e.symm.centralQuotient = e.centralQuotient.symm :=
  (rfl)

/-- The inverse isoclinism acts on commutator subgroups by the inverse isomorphism. -/
@[simp]
theorem symm_derived (e : Isoclinism G H) : e.symm.derived = e.derived.symm :=
  (rfl)

/-- The composite of two isoclinisms. -/
@[trans]
def trans (e : Isoclinism G H) (f : Isoclinism H K) : Isoclinism G K where
  centralQuotient := e.centralQuotient.trans f.centralQuotient
  derived := e.derived.trans f.derived
  compat x y := by
    rw [MulEquiv.trans_apply, e.compat, f.compat, MulEquiv.trans_apply, MulEquiv.trans_apply]

/-- The composite isoclinism acts on central quotients by the composite isomorphism. -/
@[simp]
theorem trans_centralQuotient (e : Isoclinism G H) (f : Isoclinism H K) :
    (e.trans f).centralQuotient = e.centralQuotient.trans f.centralQuotient :=
  (rfl)

/-- The composite isoclinism acts on commutator subgroups by the composite isomorphism. -/
@[simp]
theorem trans_derived (e : Isoclinism G H) (f : Isoclinism H K) :
    (e.trans f).derived = e.derived.trans f.derived :=
  (rfl)

/-- The inverse of the inverse of an isoclinism is the isoclinism itself. -/
@[simp]
theorem symm_symm (e : Isoclinism G H) : e.symm.symm = e :=
  ext_centralQuotient <| by simp

variable (G) in
/-- The inverse of the identity isoclinism is the identity isoclinism. -/
@[simp]
theorem refl_symm : (refl G).symm = refl G :=
  ext_centralQuotient <| by simp

/-- Composing with the identity isoclinism on the right does not change an isoclinism. -/
@[simp]
theorem trans_refl (e : Isoclinism G H) : e.trans (refl H) = e :=
  ext_centralQuotient <| MulEquiv.ext fun _ ↦ rfl

/-- Composing with the identity isoclinism on the left does not change an isoclinism. -/
@[simp]
theorem refl_trans (e : Isoclinism G H) : (refl G).trans e = e :=
  ext_centralQuotient <| MulEquiv.ext fun _ ↦ rfl

/-- An isoclinism composed with its inverse is the identity isoclinism. -/
@[simp]
theorem self_trans_symm (e : Isoclinism G H) : e.trans e.symm = refl G :=
  ext_centralQuotient <| by simp

/-- The inverse of an isoclinism composed with the isoclinism is the identity isoclinism. -/
@[simp]
theorem symm_trans_self (e : Isoclinism G H) : e.symm.trans e = refl H :=
  ext_centralQuotient <| by simp

/-- An isoclinism shows that its two groups are isoclinic. -/
theorem isoclinic (e : Isoclinism G H) : Isoclinic G H :=
  isoclinic_iff_nonempty.2 ⟨e⟩

/-- On the commutator subgroup, the isomorphism of central quotients is induced by the
isomorphism of commutator subgroups. -/
@[simp]
theorem centralQuotient_mk_coe (e : Isoclinism G H) (g : commutator G) :
    e.centralQuotient ((g : G) : G ⧸ center G) = ((e.derived g : H) : H ⧸ center H) := by
  let f₁ : commutator G →* H ⧸ center H := e.centralQuotient.toMonoidHom.comp
    ((QuotientGroup.mk' (center G)).comp (commutator G).subtype)
  let f₂ : commutator G →* H ⧸ center H := (QuotientGroup.mk' (center H)).comp
    ((commutator H).subtype.comp e.derived.toMonoidHom)
  have hle : commutator G ≤ (f₁.eqLocus f₂).map (commutator G).subtype := by
    refine (_root_.commutator_def G).trans_le (commutator_le.2 fun a _ b _ ↦ ?_)
    refine ⟨commutatorMap G (a : G ⧸ center G) (b : G ⧸ center G), ?_, coe_commutatorMap_mk G a b⟩
    obtain ⟨a', ha'⟩ := QuotientGroup.mk_surjective (e.centralQuotient a)
    obtain ⟨b', hb'⟩ := QuotientGroup.mk_surjective (e.centralQuotient b)
    -- Mathlib has no membership lemma for `MonoidHom.eqLocus`: the membership is `f₁ x = f₂ x`.
    change f₁ _ = f₂ _
    simp only [f₁, f₂, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype]
    rw [e.compat, coe_commutatorMap_mk, ← ha', ← hb', coe_commutatorMap_mk]
    simp only [map_commutatorElement, QuotientGroup.mk'_apply, ha', hb']
  exact (Subgroup.mem_map_iff_mem (commutator G).subtype_injective).1 (hle g.property)

/-- An element of `⁅A, B⁆` is sent by the isomorphism of commutator subgroups into `⁅A', B'⁆`
when the isomorphism of central quotients sends the classes of `A` into the classes of `A'`
and the classes of `B` into the classes of `B'`. -/
theorem coe_derived_mem_commutator (e : Isoclinism G H) {A B : Subgroup G} {A' B' : Subgroup H}
    (hA : ∀ a ∈ A, ∃ a' ∈ A', e.centralQuotient a = a')
    (hB : ∀ b ∈ B, ∃ b' ∈ B', e.centralQuotient b = b') {g : commutator G}
    (hg : (g : G) ∈ ⁅A, B⁆) : (e.derived g : H) ∈ ⁅A', B'⁆ := by
  have hle : ⁅A, B⁆ ≤ ((⁅A', B'⁆.subgroupOf (commutator H)).comap
      e.derived.toMonoidHom).map (commutator G).subtype := by
    rw [commutator_le]
    intro a ha b hb
    obtain ⟨a', ha', hea⟩ := hA a ha
    obtain ⟨b', hb', heb⟩ := hB b hb
    refine ⟨commutatorMap G (a : G ⧸ center G) (b : G ⧸ center G), ?_, coe_commutatorMap_mk G a b⟩
    rw [SetLike.mem_coe, mem_comap, mem_subgroupOf, MulEquiv.coe_toMonoidHom, e.compat, hea, heb,
      coe_commutatorMap_mk]
    exact commutator_mem_commutator ha' hb'
  exact (Subgroup.mem_map_iff_mem (commutator G).subtype_injective).1 (hle hg)

/-- The isomorphism of commutator subgroups sends the term `k + 1` of the lower central series
of `G` into the term `k + 1` of the lower central series of `H`. -/
theorem coe_derived_mem_lowerCentralSeries (e : Isoclinism G H) {k : ℕ} {g : commutator G}
    (hg : (g : G) ∈ lowerCentralSeries (⊤ : Subgroup G) (k + 1)) :
    (e.derived g : H) ∈ lowerCentralSeries (⊤ : Subgroup H) (k + 1) := by
  induction k generalizing g with
  | zero =>
    rw [top_lowerCentralSeries_one]
    exact (e.derived g).property
  | succ k ih =>
    rw [lowerCentralSeries_succ] at hg ⊢
    refine e.coe_derived_mem_commutator (fun a ha ↦ ?_) (fun b _ ↦ ?_) hg
    · have ha₁ : a ∈ commutator G := lowerCentralSeries_succ_le_commutator k ha
      exact ⟨_, ih (g := ⟨a, ha₁⟩) ha, e.centralQuotient_mk_coe ⟨a, ha₁⟩⟩
    · obtain ⟨b', hb'⟩ := QuotientGroup.mk_surjective (e.centralQuotient b)
      exact ⟨b', mem_top b', hb'.symm⟩

/-- The isomorphism of commutator subgroups matches the terms of the lower central series from
the second on. -/
theorem coe_derived_mem_lowerCentralSeries_iff (e : Isoclinism G H) (k : ℕ) (g : commutator G) :
    (e.derived g : H) ∈ lowerCentralSeries (⊤ : Subgroup H) (k + 1) ↔
      (g : G) ∈ lowerCentralSeries (⊤ : Subgroup G) (k + 1) := by
  refine ⟨fun h ↦ ?_, e.coe_derived_mem_lowerCentralSeries⟩
  simpa only [symm_derived, MulEquiv.symm_apply_apply] using
    e.symm.coe_derived_mem_lowerCentralSeries h

/-- The isomorphism of commutator subgroups sends the term `k + 1` of the derived series of `G`
into the term `k + 1` of the derived series of `H`. -/
theorem coe_derived_mem_derivedSeries (e : Isoclinism G H) {k : ℕ} {g : commutator G}
    (hg : (g : G) ∈ Subgroup.derivedSeries G (k + 1)) :
    (e.derived g : H) ∈ Subgroup.derivedSeries H (k + 1) := by
  induction k generalizing g with
  | zero =>
    rw [Subgroup.derivedSeries_one]
    exact (e.derived g).property
  | succ k ih =>
    rw [Subgroup.derivedSeries_succ] at hg ⊢
    have hK : Subgroup.derivedSeries G (k + 1) ≤ commutator G :=
      derivedSeries_succ_le_commutator k
    have hmem : ∀ a ∈ Subgroup.derivedSeries G (k + 1),
        ∃ a' ∈ Subgroup.derivedSeries H (k + 1), e.centralQuotient a = a' := fun a ha ↦
      ⟨_, ih (g := ⟨a, hK ha⟩) ha, e.centralQuotient_mk_coe ⟨a, hK ha⟩⟩
    exact e.coe_derived_mem_commutator hmem hmem hg

/-- The isomorphism of commutator subgroups matches the terms of the derived series from the
second on. -/
theorem coe_derived_mem_derivedSeries_iff (e : Isoclinism G H) (k : ℕ) (g : commutator G) :
    (e.derived g : H) ∈ Subgroup.derivedSeries H (k + 1) ↔
      (g : G) ∈ Subgroup.derivedSeries G (k + 1) := by
  refine ⟨fun h ↦ ?_, e.coe_derived_mem_derivedSeries⟩
  simpa only [symm_derived, MulEquiv.symm_apply_apply] using
    e.symm.coe_derived_mem_derivedSeries h

/-- Isoclinic groups have the same terms of the lower central series equal to `⊥`, from the
second term on. -/
theorem lowerCentralSeries_succ_eq_bot_iff (e : Isoclinism G H) (k : ℕ) :
    lowerCentralSeries (⊤ : Subgroup G) (k + 1) = ⊥ ↔
      lowerCentralSeries (⊤ : Subgroup H) (k + 1) = ⊥ :=
  Subgroup.eq_bot_iff_eq_bot_of_forall_mem_iff e.derived
    (lowerCentralSeries_succ_le_commutator k) (lowerCentralSeries_succ_le_commutator k)
    (e.coe_derived_mem_lowerCentralSeries_iff k)

/-- Isoclinic groups have the same terms of the derived series equal to `⊥`, from the second
term on. -/
theorem derivedSeries_succ_eq_bot_iff (e : Isoclinism G H) (k : ℕ) :
    Subgroup.derivedSeries G (k + 1) = ⊥ ↔ Subgroup.derivedSeries H (k + 1) = ⊥ :=
  Subgroup.eq_bot_iff_eq_bot_of_forall_mem_iff e.derived
    (derivedSeries_succ_le_commutator k) (derivedSeries_succ_le_commutator k)
    (e.coe_derived_mem_derivedSeries_iff k)

end Isoclinism

section Inl

variable (A : Type*) [Group A] [IsMulCommutative A]

/-- The isoclinism from `G` to `G × A` induced by the inclusion `g ↦ (g, 1)`, for a commutative
group `A`. -/
noncomputable def Isoclinism.inl : Isoclinism G (G × A) where
  centralQuotient := centralQuotientInl G A
  derived := commutatorInl G A
  compat x y := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    apply Subtype.ext
    rw [coe_commutatorInl_apply, centralQuotientInl_mk, centralQuotientInl_mk,
      coe_commutatorMap_mk, coe_commutatorMap_mk]
    simp [commutatorElement_def]

/-- The isoclinism `Isoclinism.inl G A` acts on central quotients by `centralQuotientInl G A`. -/
@[simp]
theorem Isoclinism.inl_centralQuotient :
    (Isoclinism.inl G A).centralQuotient = centralQuotientInl G A :=
  (rfl)

/-- The isoclinism `Isoclinism.inl G A` acts on commutator subgroups by `commutatorInl G A`. -/
@[simp]
theorem Isoclinism.inl_derived : (Isoclinism.inl G A).derived = commutatorInl G A :=
  (rfl)

end Inl

variable {G H}

/-- A group isomorphism induces an isoclinism. -/
def _root_.MulEquiv.toIsoclinism (e : G ≃* H) : Isoclinism G H where
  centralQuotient := QuotientGroup.congr _ _ e (map_center_eq e)
  derived := e.commutatorCongr
  compat := e.map_commutatorMap

/-- The isoclinism of a group isomorphism acts on central quotients by the induced isomorphism. -/
@[simp]
theorem _root_.MulEquiv.toIsoclinism_centralQuotient (e : G ≃* H) :
    e.toIsoclinism.centralQuotient = QuotientGroup.congr _ _ e (map_center_eq e) :=
  (rfl)

/-- The isoclinism of a group isomorphism acts on commutator subgroups by `e.commutatorCongr`. -/
@[simp]
theorem _root_.MulEquiv.toIsoclinism_derived (e : G ≃* H) :
    e.toIsoclinism.derived = e.commutatorCongr :=
  (rfl)

variable (G) in
/-- The identity isomorphism induces the identity isoclinism. -/
@[simp]
theorem _root_.MulEquiv.toIsoclinism_refl : (MulEquiv.refl G).toIsoclinism = Isoclinism.refl G :=
  Isoclinism.ext_centralQuotient <| by simp [QuotientGroup.congr_refl]

/-- The inverse of a group isomorphism induces the inverse isoclinism. -/
@[simp]
theorem _root_.MulEquiv.toIsoclinism_symm (e : G ≃* H) :
    e.symm.toIsoclinism = e.toIsoclinism.symm :=
  Isoclinism.ext_centralQuotient <| by simp [QuotientGroup.congr_symm]

/-- The composite of two group isomorphisms induces the composite isoclinism. -/
@[simp]
theorem _root_.MulEquiv.toIsoclinism_trans (e : G ≃* H) (f : H ≃* K) :
    (e.trans f).toIsoclinism = e.toIsoclinism.trans f.toIsoclinism := by
  refine Isoclinism.ext_centralQuotient (MulEquiv.ext fun x ↦ ?_)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  simp [QuotientGroup.congr_mk]

namespace Isoclinic

variable (G) in
/-- Every group is isoclinic to itself. -/
@[refl]
theorem refl : Isoclinic G G :=
  (Isoclinism.refl G).isoclinic

/-- Isoclinism is symmetric. -/
@[symm]
theorem symm (h : Isoclinic G H) : Isoclinic H G :=
  let ⟨e⟩ := isoclinic_iff_nonempty.1 h
  e.symm.isoclinic

/-- Isoclinism is transitive. -/
@[trans]
theorem trans (h₁ : Isoclinic G H) (h₂ : Isoclinic H K) : Isoclinic G K :=
  let ⟨e⟩ := isoclinic_iff_nonempty.1 h₁
  let ⟨f⟩ := isoclinic_iff_nonempty.1 h₂
  (e.trans f).isoclinic

/-- Isoclinic groups have isomorphic central quotients. -/
theorem nonempty_centralQuotient_mulEquiv (h : Isoclinic G H) :
    Nonempty (G ⧸ center G ≃* H ⧸ center H) :=
  (isoclinic_iff_nonempty.1 h).map Isoclinism.centralQuotient

/-- Isoclinic groups have isomorphic commutator subgroups. -/
theorem nonempty_commutator_mulEquiv (h : Isoclinic G H) :
    Nonempty (commutator G ≃* commutator H) :=
  (isoclinic_iff_nonempty.1 h).map Isoclinism.derived

/-- Isoclinic groups are nilpotent together. -/
theorem isNilpotent_iff (h : Isoclinic G H) : Group.IsNilpotent G ↔ Group.IsNilpotent H := by
  obtain ⟨e⟩ := isoclinic_iff_nonempty.1 h
  simp only [nilpotent_iff_lowerCentralSeries]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n + 1, ?_⟩⟩
  · exact (e.lowerCentralSeries_succ_eq_bot_iff n).1
      (le_bot_iff.1 ((lowerCentralSeries_antitone ⊤ n.le_succ).trans hn.le))
  · exact (e.lowerCentralSeries_succ_eq_bot_iff n).2
      (le_bot_iff.1 ((lowerCentralSeries_antitone ⊤ n.le_succ).trans hn.le))

/-- Nontrivial isoclinic nilpotent groups have the same nilpotency class. -/
theorem nilpotencyClass_eq (h : Isoclinic G H) [Nontrivial G] [Nontrivial H]
    [Group.IsNilpotent G] [Group.IsNilpotent H] :
    Group.nilpotencyClass G = Group.nilpotencyClass H := by
  obtain ⟨e⟩ := isoclinic_iff_nonempty.1 h
  have key : ∀ n, lowerCentralSeries (⊤ : Subgroup G) n = ⊥ ↔
      lowerCentralSeries (⊤ : Subgroup H) n = ⊥
    | 0 => by simp only [lowerCentralSeries_zero, top_ne_bot]
    | n + 1 => e.lowerCentralSeries_succ_eq_bot_iff n
  refine le_antisymm ?_ ?_
  · rw [← lowerCentralSeries_eq_bot_iff_nilpotencyClass_le, key]
    exact lowerCentralSeries_nilpotencyClass
  · rw [← lowerCentralSeries_eq_bot_iff_nilpotencyClass_le, ← key]
    exact lowerCentralSeries_nilpotencyClass

/-- Nontrivial isoclinic groups have the same derived length. -/
theorem derivedLength_eq (h : Isoclinic G H) [Nontrivial G] [Nontrivial H] :
    derivedLength G = derivedLength H := by
  obtain ⟨e⟩ := isoclinic_iff_nonempty.1 h
  have key : ∀ n, Subgroup.derivedSeries G n = ⊥ ↔ Subgroup.derivedSeries H n = ⊥
    | 0 => by simp only [Subgroup.derivedSeries_zero, top_ne_bot]
    | n + 1 => e.derivedSeries_succ_eq_bot_iff n
  exact derivedLength_eq_of_forall_derivedSeries_eq_bot_iff key

end Isoclinic

variable (G) in
/-- Every group `G` is isoclinic to `G × A` for a commutative group `A`. -/
theorem isoclinic_prod (A : Type*) [Group A] [IsMulCommutative A] : Isoclinic G (G × A) :=
  (Isoclinism.inl G A).isoclinic

end TauCeti
