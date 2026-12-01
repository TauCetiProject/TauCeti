/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Refinement

/-!
# Restrictions of a finite normal layer, and its finite quotient system

Let `V ◁ U` be a finite normal layer of a formation, the layer `K/F` in field notation. Raising
the ground field to an intermediate field `F ⊆ E ⊆ K` leaves a layer `K/E`, again normal because
`V` stays normal in the smaller ground subgroup. Two layers are related by a **restriction** when
they have the same top subgroup and the ground subgroup of the first lies in the ground subgroup
of the second; `LayerRestriction small big` is that relation. Its **relative degree** is
`[U : U']`, the degree `[E : F]` of the new ground field over the old one. This convention is
intended to support the corestriction normalisation `cor ∘ res = [E : F]`; `⚠` it is the index
of the *sub*group `U'` in `U`, not the other way round.

Restrictions of a fixed layer are the same thing as subgroups of its Galois group: `U'` is
recovered from `H = U'/V ≤ Γ`, and this **finite quotient system** `H ↦ subgroupLayer H` is what
Tate's theorem quantifies over. The two directions of the correspondence appear below as
`NormalLayer.subgroupGround`, which builds the intermediate subgroup out of `H`, and
`NormalLayer.subgroupGalEquiv`, which identifies the Galois group of the resulting layer with `H`
again.

Three facts make the system usable in the cohomological arguments downstream. The Galois group of
the smaller layer maps to the Galois group of the bigger one (`LayerRestriction.galHom`), and does
so injectively; the degrees multiply along the restriction
(`LayerRestriction.degree_mul_relativeDegree`); and — because the two layers have the *same* top
subgroup, hence the same coefficient module `A^V` — the coefficient module of the smaller layer
*is* the coefficient module of the bigger one, restricted along `galHom`
(`LayerRestriction.repIso`). It is that last identification which lets a cohomology class of the
layer be restricted to a subgroup of its Galois group at all, and it is what
`LayerRestriction.cohomologyRes` feeds to Mathlib's change-of-group map to obtain

`H^n(U/V, A^V) ⟶ H^n(U'/V, A^V)`.

In degree zero this map is the inclusion `A^U ⊆ A^{U'}` of ground levels
(`LayerRestriction.groundLevelEquiv_cohomologyRes_zero_apply`), which is what fixes its direction.

Restrictions compose (`LayerRestriction.trans`), and along a tower `F ⊆ E ⊆ E' ⊆ K` the relative
degree is multiplicative, the homomorphisms of Galois groups compose, and restriction of
cohomology is functorial. Inside the finite quotient system the same tower structure is indexed by
an inclusion `K ≤ H` of subgroups of `Γ`. The Galois group homomorphism from the layer of `K`
to the original layer factors through the Galois group of the layer of `H`
(`NormalLayer.galHom_subgroupRestriction_trans`). A subgroup of the Galois group of the layer of
`H` gives back a layer of the system (`NormalLayer.subgroupLayer_subgroupLayer`), so a statement
quantified over all subgroups of `Γ` can be applied inside the layer of any one of them — which is
how Tate's theorem is used downstream.

## Main definitions

* `TauCeti.ClassFieldTheory.LayerRestriction`: the relation `small` is `big` with its ground field
  raised to an intermediate field.
* `TauCeti.ClassFieldTheory.LayerRestriction.relativeDegree`: the relative degree `[U : U']`.
* `TauCeti.ClassFieldTheory.LayerRestriction.galHom`: the induced homomorphism `U'/V → U/V`.
* `TauCeti.ClassFieldTheory.LayerRestriction.repIso`: the coefficient module of the smaller layer
  is the coefficient module of the bigger layer, restricted along `galHom`.
* `TauCeti.ClassFieldTheory.LayerRestriction.trans`: the composite of two restrictions.
* `TauCeti.ClassFieldTheory.LayerRestriction.cohomologyRes`: restriction of the cohomology of a
  layer along a restriction of layers.
* `TauCeti.ClassFieldTheory.LayerRestriction.groundInclusion`: the inclusion `A^U ⊆ A^{U'}` of
  ground levels, the degree-zero shadow of `cohomologyRes`.
* `TauCeti.ClassFieldTheory.NormalLayer.subgroupGround`: the intermediate open subgroup attached
  to a subgroup of the Galois group.
* `TauCeti.ClassFieldTheory.NormalLayer.subgroupLayer`: the layer of a subgroup of the Galois
  group, and `TauCeti.ClassFieldTheory.NormalLayer.subgroupRestriction`, the restriction relating
  it to the layer it comes from.
* `TauCeti.ClassFieldTheory.NormalLayer.subgroupGalEquiv`: the Galois group of that layer is the
  chosen subgroup.

## Main statements

* `TauCeti.ClassFieldTheory.LayerRestriction.galHom_injective`: the Galois group of the smaller
  layer embeds in the Galois group of the bigger one.
* `TauCeti.ClassFieldTheory.LayerRestriction.degree_mul_relativeDegree`:
  `[U' : V] * [U : U'] = [U : V]`.
* `TauCeti.ClassFieldTheory.NormalLayer.degree_subgroupLayer`: the layer of `H` has degree `#H`.
* `TauCeti.ClassFieldTheory.NormalLayer.relativeDegree_subgroupRestriction`: its relative degree
  is the index of `H`.
* `TauCeti.ClassFieldTheory.NormalLayer.galHom_subgroupRestriction`: the homomorphism of Galois
  groups it induces is the inclusion of `H`.
* `TauCeti.ClassFieldTheory.NormalLayer.subgroupLayer_top`: the layer of the whole Galois group is
  the layer itself.
* `TauCeti.ClassFieldTheory.LayerRestriction.relativeDegree_trans` and
  `TauCeti.ClassFieldTheory.LayerRestriction.galHom_trans`: the relative degree is multiplicative
  and the homomorphisms of Galois groups compose along a tower of restrictions.
* `TauCeti.ClassFieldTheory.LayerRestriction.cohomologyRes_trans`: restriction of cohomology is
  functorial along a tower of restrictions.
* `TauCeti.ClassFieldTheory.LayerRestriction.groundInclusion_trans`: ground-level inclusions
  compose along a tower of restrictions.
* `TauCeti.ClassFieldTheory.LayerRestriction.groundLevelEquiv_cohomologyRes_zero_apply`: in degree
  zero, restriction of cohomology is the ground-level inclusion.
* `TauCeti.ClassFieldTheory.LayerRestriction.exists_refinement`: a refinement of a layer restricts
  to a refinement of each of its restrictions.
* `TauCeti.ClassFieldTheory.LayerRestriction.cohomologyInfl_comp_cohomologyRes`: restriction to an
  intermediate ground field commutes with inflation to a larger top field.
* `TauCeti.ClassFieldTheory.NormalLayer.relativeDegree_subgroupLayerRestriction`: the relative
  degree of a tower `K ≤ H` inside the finite quotient system is the relative index of `K` in `H`.
* `TauCeti.ClassFieldTheory.NormalLayer.subgroupLayer_subgroupLayer`: the layer of a subgroup of
  the Galois group of the layer of `H` is again a layer of the system.
* `TauCeti.ClassFieldTheory.NormalLayer.subgroupLayer_range_galHom`: conversely, every restriction
  of `L` is the layer of a subgroup of its Galois group.

## Implementation notes

`LayerRestriction` is a relation between two layers that already exist, not a bundle carrying a
layer and constructing a second one. This is what lets the downstream restriction and
corestriction maps be stated for an arbitrary pair `small`, `big` of layers, and it makes towers
of restrictions compose without transporting a layer along an equality. Because it is a `Prop`,
the relative degree cannot be read off the datum itself: `relativeDegree` is a function of the two
layers, and takes the restriction proof to make that dependency explicit and support the notation
`T.relativeDegree`.

`NormalLayer.subgroupGround` is the correspondence-theorem preimage of `H` — the subgroup
`QuotientGroup.comapMk'OrderIso` attaches to `H` — pushed from `U` into the ambient group `G`, so
that it can be an `OpenSubgroup G` and be compared with the other subgroups of a formation.

## References

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §§1–2.
* J. Neukirch, *Class Field Theory*, Chapter III, §1.
* J. Tate, *The higher dimensional cohomology groups of class field theory*, Ann. of Math. **56**
  (1952), 294–297.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-! ### Restrictions -/

/-- A **restriction** of finite normal layers: `small` is `big` with its ground field raised to an
intermediate field. In field notation, `F ⊆ E ⊆ K` takes the layer `K/F` to the layer `K/E`, so
the top subgroup is unchanged and the ground subgroup shrinks. -/
structure LayerRestriction (small big : NormalLayer G) : Prop where
  /-- a restriction does not move the top subgroup -/
  same_top : small.top = big.top
  /-- a restriction shrinks the ground subgroup -/
  ground_le : small.ground ≤ big.ground

namespace LayerRestriction

variable {small big : NormalLayer G}

/-- The ground subgroups of a restriction, compared as subgroups of the ambient group. -/
theorem ground_toSubgroup_le (T : LayerRestriction small big) :
    small.ground.toSubgroup ≤ big.ground.toSubgroup :=
  OpenSubgroup.toSubgroup_le.2 T.ground_le

/-- The top subgroups of a restriction, compared as subgroups of the ambient group. -/
theorem same_top_toSubgroup (T : LayerRestriction small big) :
    small.top.toSubgroup = big.top.toSubgroup :=
  congrArg OpenSubgroup.toSubgroup T.same_top

/-- The **relative degree** `[U : U']` of a restriction, the degree of the new ground field over
the old one. `⚠` `U'` is the subgroup, so the relative degree is the index of `U'` in `U`. -/
def relativeDegree (_T : LayerRestriction small big) : ℕ :=
  small.ground.toSubgroup.relIndex big.ground.toSubgroup

/-- The relative degree is the relative index of the two ground subgroups. -/
@[simp]
theorem relativeDegree_def (T : LayerRestriction small big) :
    T.relativeDegree = small.ground.toSubgroup.relIndex big.ground.toSubgroup :=
  by simp only [relativeDegree]

/-- **The degree of a layer is multiplicative along a restriction:** `[U' : V] * [U : U'] =
[U : V]`. -/
theorem degree_mul_relativeDegree (T : LayerRestriction small big) :
    small.degree * T.relativeDegree = big.degree := by
  rw [NormalLayer.degree_eq_relIndex, NormalLayer.degree_eq_relIndex, relativeDegree_def,
    ← T.same_top_toSubgroup]
  exact Subgroup.relIndex_mul_relIndex _ _ _
    (OpenSubgroup.toSubgroup_le.2 small.top_le_ground) T.ground_toSubgroup_le

/-- The relative degree of a restriction is positive: the Galois groups involved are finite. -/
theorem relativeDegree_pos (T : LayerRestriction small big) : 0 < T.relativeDegree :=
  Nat.pos_of_mul_pos_left (T.degree_mul_relativeDegree ▸ big.degree_pos)

/-- The homomorphism `U'/V → U/V` of Galois groups induced by a restriction. It is injective
(`galHom_injective`), and its image is the subgroup of `U/V` that the intermediate subgroup `U'`
cuts out. -/
def galHom (T : LayerRestriction small big) : small.Gal →* big.Gal :=
  @QuotientGroup.quotientMapSubgroupOfOfLe G _ small.top.toSubgroup small.ground.toSubgroup
    big.top.toSubgroup big.ground.toSubgroup small.normal big.normal
    T.same_top_toSubgroup.le T.ground_toSubgroup_le

/-- The homomorphism of Galois groups is induced by the inclusion of ground subgroups. -/
@[simp]
theorem galHom_mk (T : LayerRestriction small big) (w : small.ground) :
    T.galHom (QuotientGroup.mk w) =
      QuotientGroup.mk (Subgroup.inclusion T.ground_toSubgroup_le w) :=
  @QuotientGroup.quotientMapSubgroupOfOfLe_mk G _ small.top.toSubgroup
    small.ground.toSubgroup big.top.toSubgroup big.ground.toSubgroup small.normal big.normal
    T.same_top_toSubgroup.le T.ground_toSubgroup_le w

/-- **The Galois group of the smaller layer of a restriction embeds in the Galois group of the
bigger one.** Both are quotients of subgroups of `U` by the *same* top subgroup `V`. -/
theorem galHom_injective (T : LayerRestriction small big) : Function.Injective T.galHom := by
  rw [injective_iff_map_eq_one]
  intro γ hγ
  induction γ using QuotientGroup.induction_on with
  | H w =>
    rw [galHom_mk] at hγ
    have hw := Subgroup.mem_subgroupOf.1
      ((QuotientGroup.eq_one_iff (N := big.relativeTop) _).1 hγ)
    refine (QuotientGroup.eq_one_iff w).2 (Subgroup.mem_subgroupOf.2 ?_)
    rw [T.same_top_toSubgroup]
    exact hw

/-- An element of `Gal(K/F)` lies in the image of `Gal(K/E)` exactly when its representatives lie
in the ground subgroup `U'` of `K/E`. -/
theorem mk_mem_range_galHom_iff (T : LayerRestriction small big) (u : big.ground) :
    (u : big.Gal) ∈ T.galHom.range ↔ (u : G) ∈ small.ground := by
  constructor
  · rintro ⟨w, hw⟩
    induction w using QuotientGroup.induction_on with | H w => ?_
    rw [galHom_mk, QuotientGroup.eq, Subgroup.mem_subgroupOf] at hw
    have hw' : ((w : G)⁻¹ * u) ∈ small.ground :=
      small.top_le_ground (T.same_top ▸ (by simpa using hw))
    simpa using mul_mem w.property hw'
  · intro hu
    exact ⟨(⟨u, hu⟩ : small.ground), by rw [galHom_mk]; rfl⟩

/-- **The coefficient module of the smaller layer of a restriction is the coefficient module of
the bigger one**, read as a representation of the smaller Galois group along `galHom`. The two
modules are the level `A^V` of one and the same top subgroup — a restriction does not move the top
subgroup — so this isomorphism moves no element of the ambient module. -/
def repIso (T : LayerRestriction small big) (F : Formation G) :
    small.rep F ≅ Rep.res T.galHom (big.rep F) :=
  Rep.mkIso <| Representation.Equiv.mk
    (LinearEquiv.ofEq _ _ (congrArg F.level T.same_top)) fun γ ↦ by
      induction γ using QuotientGroup.induction_on with
      | H w =>
        simp only [MonoidHom.coe_comp, Function.comp_apply]
        rw [galHom_mk]
        ext x
        -- `Rep.mkIso` hides the common ambient-module coercions behind nested representation and
        -- linear-equivalence wrappers, so expose them before applying the public coercion lemmas.
        change
          ((LinearEquiv.ofEq _ _ (congrArg F.level T.same_top)
              ((small.rep F).ρ (QuotientGroup.mk w) x) : F.level big.top) : F.toRep.V) =
            (((big.rep F).ρ
              (QuotientGroup.mk (Subgroup.inclusion T.ground_toSubgroup_le w))
              (LinearEquiv.ofEq _ _ (congrArg F.level T.same_top) x) : F.level big.top) :
                F.toRep.V)
        calc
          _ = (((small.rep F).ρ (QuotientGroup.mk w) x : F.level small.top) : F.toRep.V) :=
            LinearEquiv.coe_ofEq_apply (congrArg F.level T.same_top) _
          _ = F.toRep.ρ (w : G) x := small.rep_ρ_mk_apply_coe F w x
          _ = F.toRep.ρ
                ((Subgroup.inclusion T.ground_toSubgroup_le w : big.ground) : G)
                (LinearEquiv.ofEq _ _ (congrArg F.level T.same_top) x) := by
            rw [Subgroup.coe_inclusion, LinearEquiv.coe_ofEq_apply]
          _ = _ := (big.rep_ρ_mk_apply_coe F
            (Subgroup.inclusion T.ground_toSubgroup_le w) _).symm

-- The `simp` lemmas on underlying elements state their left-hand sides through `dsimp% only`:
-- `toRep` and `NormalLayer.rep` are `abbrev`s, and `simp` reduces their carriers in implicit type
-- arguments before it looks a term up, so a left-hand side stated plainly over them is never found.
-- This follows #8315; see the implementation notes of `Formation/Basic.lean`.
/-- The identification of coefficient modules moves no element of the ambient module. -/
@[simp]
theorem repIso_hom_apply_coe (T : LayerRestriction small big) (F : Formation G)
    (x : F.level small.top) : (dsimp% only ((T.repIso F).hom.hom x : F.toRep.V)) = x :=
  LinearEquiv.coe_ofEq_apply (congrArg F.level T.same_top) x

/-- The inverse of the identification of coefficient modules moves no element of the ambient
module either. -/
@[simp]
theorem repIso_inv_apply_coe (T : LayerRestriction small big) (F : Formation G)
    (x : F.level big.top) : (dsimp% only ((T.repIso F).inv.hom x : F.toRep.V)) = x :=
  LinearEquiv.coe_ofEq_apply (congrArg F.level T.same_top).symm x

/-- The inverse identification of coefficient modules intertwines the action of the image of the
smaller Galois group with the action of the smaller layer. -/
theorem repIso_inv_comm_apply (T : LayerRestriction small big) (F : Formation G)
    (g : T.galHom.range) (x : F.level big.top) :
    (T.repIso F).inv.hom.toLinearMap (((big.rep F).ρ.comp T.galHom.range.subtype) g x) =
      (small.rep F).ρ ((MonoidHom.ofInjective T.galHom_injective).symm g)
        ((T.repIso F).inv.hom.toLinearMap x) := by
  have hg := (MonoidHom.apply_ofInjective_symm T.galHom_injective g).symm
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, hg]
  exact Rep.hom_comm_apply (T.repIso F).inv ((MonoidHom.ofInjective T.galHom_injective).symm g) x

/-! ### Towers of restrictions -/

/-- **Every layer is a restriction of itself.** -/
theorem refl (L : NormalLayer G) : LayerRestriction L L :=
  ⟨rfl, le_rfl⟩

/-- The homomorphism of Galois groups attached to the trivial restriction is the identity. -/
@[simp]
theorem galHom_self {L : NormalLayer G} (T : LayerRestriction L L) :
    T.galHom = MonoidHom.id L.Gal :=
  MonoidHom.ext fun γ ↦ by
    induction γ using QuotientGroup.induction_on with
    | H w =>
      rw [galHom_mk, MonoidHom.id_apply]
      exact congrArg QuotientGroup.mk (Subtype.ext (Subgroup.coe_inclusion _ w))

variable {a b c : NormalLayer G}

/-- **Restrictions compose:** raising the ground field twice is one restriction. In field notation
this is the tower `F ⊆ E ⊆ E' ⊆ K`. -/
theorem trans (T : LayerRestriction a b) (T' : LayerRestriction b c) : LayerRestriction a c :=
  ⟨T.same_top.trans T'.same_top, T.ground_le.trans T'.ground_le⟩

/-- **The relative degree is multiplicative along a tower of restrictions.** -/
theorem relativeDegree_trans (T : LayerRestriction a b) (T' : LayerRestriction b c) :
    (T.trans T').relativeDegree = T.relativeDegree * T'.relativeDegree :=
  (Subgroup.relIndex_mul_relIndex _ _ _ T.ground_toSubgroup_le T'.ground_toSubgroup_le).symm

/-- **The homomorphisms of Galois groups compose along a tower of restrictions.** -/
theorem galHom_trans (T : LayerRestriction a b) (T' : LayerRestriction b c) :
    (T.trans T').galHom = T'.galHom.comp T.galHom :=
  MonoidHom.ext fun γ ↦ by
    induction γ using QuotientGroup.induction_on with
    | H w =>
      rw [galHom_mk, MonoidHom.comp_apply, galHom_mk, galHom_mk]
      exact congrArg QuotientGroup.mk (Subtype.ext (by simp only [Subgroup.coe_inclusion]))

/-- Along a tower, the image of the smallest Galois group sits inside the image of the middle
one. -/
theorem galHom_range_trans_le (T : LayerRestriction a b) (T' : LayerRestriction b c) :
    (T.trans T').galHom.range ≤ T'.galHom.range := by
  rw [galHom_trans T T', MonoidHom.range_comp T'.galHom T.galHom]
  exact Subgroup.map_le_range _ _

/-- Along a tower, the image of the middle Galois group inside the largest one carries the image
of the smallest to the expected subgroup. -/
theorem galHom_range_map_ofInjective (T : LayerRestriction a b) (T' : LayerRestriction b c) :
    T.galHom.range.map (MonoidHom.ofInjective T'.galHom_injective : b.Gal →* T'.galHom.range) =
      ((T.trans T').galHom.range).subgroupOf T'.galHom.range := by
  ext z
  simp only [Subgroup.mem_map, MonoidHom.mem_range, Subgroup.mem_subgroupOf, galHom_trans T T',
    MonoidHom.comp_apply]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, (MonoidHom.ofInjective_apply T'.galHom_injective).symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨T.galHom x, ⟨x, rfl⟩,
      Subtype.ext ((MonoidHom.ofInjective_apply T'.galHom_injective).trans hx)⟩

/-- **The identifications of coefficient modules compose along a tower of restrictions.** All
three are the identity on the ambient module, so this is an equation between three inclusions of
one and the same level. -/
theorem repIso_inv_hom_trans_apply (T : LayerRestriction a b) (T' : LayerRestriction b c)
    (F : Formation G) (x : F.level c.top) :
    ((T.trans T').repIso F).inv.hom x = (T.repIso F).inv.hom ((T'.repIso F).inv.hom x) :=
  Subtype.ext <| ((T.trans T').repIso_inv_apply_coe F x).trans
    (((T.repIso_inv_apply_coe F _).trans (T'.repIso_inv_apply_coe F x)).symm)

/-! ### Restriction of layer cohomology -/

/-- **Restriction of cohomology along a restriction of layers**, the map

`H^n(U/V, A^V) ⟶ H^n(U'/V, A^V)`

induced by the inclusion `U'/V ↪ U/V` of Galois groups and the identification of the two
coefficient modules. Both layers have the same top subgroup, so no coefficient actually moves:
the map is Mathlib's change-of-group map for the inclusion. -/
def cohomologyRes (T : LayerRestriction small big) (F : Formation G) (n : ℕ) :
    big.H F n ⟶ small.H F n :=
  groupCohomology.map T.galHom (T.repIso F).inv n

/-- Layer restriction is the group-cohomology map for the inclusion of Galois groups,
with the canonical identification of coefficients. -/
theorem cohomologyRes_def (T : LayerRestriction small big) (F : Formation G) (n : ℕ) :
    T.cohomologyRes F n = groupCohomology.map T.galHom (T.repIso F).inv n := (rfl)

/-- **Restricting along the trivial restriction does nothing.** -/
@[simp]
theorem cohomologyRes_self {L : NormalLayer G} (T : LayerRestriction L L) (F : Formation G)
    (n : ℕ) : T.cohomologyRes F n = 𝟙 (L.H F n) := by
  have h : ((T.repIso F).inv).hom.toLinearMap =
      (𝟙 (L.rep F) : L.rep F ⟶ L.rep F).hom.toLinearMap := by
    ext x
    exact T.repIso_inv_apply_coe F x
  rw [cohomologyRes, groupCohomology.map_congr T.galHom_self h n, groupCohomology.map_id]

/-- **Restriction of cohomology is functorial along a tower of restrictions.** Restricting from
`K/F` to `K/E` and then to `K/E'` is restricting from `K/F` to `K/E'`. -/
theorem cohomologyRes_trans (T : LayerRestriction a b) (T' : LayerRestriction b c)
    (F : Formation G) (n : ℕ) :
    (T.trans T').cohomologyRes F n = T'.cohomologyRes F n ≫ T.cohomologyRes F n := by
  rw [cohomologyRes, cohomologyRes, cohomologyRes,
    ← groupCohomology.map_comp T'.galHom T.galHom (T'.repIso F).inv (T.repIso F).inv n]
  exact groupCohomology.map_congr (galHom_trans T T')
    (by ext x; exact congrArg Subtype.val (T.repIso_inv_hom_trans_apply T' F x)) n

/-- The **ground-level inclusion** of a restriction: raising the ground field from `F` to `E`
enlarges the ground level, `A^U ⊆ A^{U'}`. It is the degree-zero shadow of `cohomologyRes`. -/
def groundInclusion (T : LayerRestriction small big) (F : Formation G) :
    F.level big.ground →ₗ[ℤ] F.level small.ground :=
  Submodule.inclusion (F.level_antitone T.ground_le)

/-- The ground-level inclusion moves no element of the ambient module. -/
@[simp]
theorem groundInclusion_apply_coe (T : LayerRestriction small big) (F : Formation G)
    (x : F.level big.ground) : (dsimp% only (T.groundInclusion F x : F.toRep.V)) = x :=
  Submodule.coe_inclusion _ x

/-- The ground-level inclusion along the trivial layer restriction is the identity. -/
@[simp]
theorem groundInclusion_self {L : NormalLayer G} (T : LayerRestriction L L)
    (F : Formation G) :
    T.groundInclusion F = LinearMap.id := by
  ext x
  rw [groundInclusion_apply_coe, LinearMap.id_apply]

/-- Ground-level inclusions compose along a tower of layer restrictions. -/
theorem groundInclusion_trans {a b c : NormalLayer G} (T : LayerRestriction a b)
    (T' : LayerRestriction b c) (F : Formation G) :
    (T.trans T').groundInclusion F = (T.groundInclusion F).comp (T'.groundInclusion F) := by
  ext x
  rw [groundInclusion_apply_coe, LinearMap.comp_apply, groundInclusion_apply_coe,
    groundInclusion_apply_coe]

/-- **In degree zero, restriction of cohomology is the ground-level inclusion.** Read through the
identification of `H⁰(U/V, A^V)` with the ground level `A^U`, restricting a class from the layer
`K/F` to the layer `K/E` is the inclusion `A^U ⊆ A^{U'}`. This is what fixes the direction of
`cohomologyRes`. -/
theorem groundLevelEquiv_cohomologyRes_zero_apply (T : LayerRestriction small big)
    (F : Formation G) (x : big.H F 0) :
    small.groundLevelEquiv F
        ((groupCohomology.H0Iso (small.rep F)).hom.hom (T.cohomologyRes F 0 x)) =
      T.groundInclusion F (big.groundLevelEquiv F
        ((groupCohomology.H0Iso (big.rep F)).hom.hom x)) := by
  refine Subtype.ext ?_
  rw [NormalLayer.groundLevelEquiv_apply_coe, groundInclusion_apply_coe,
    NormalLayer.groundLevelEquiv_apply_coe]
  have h := groupCohomology.map_H0Iso_hom_f_apply T.galHom (T.repIso F).inv x
  exact (congrArg Subtype.val h).trans (T.repIso_inv_apply_coe F _)

/-! ### Restriction and refinement -/

section Refinement

variable {small' big' : NormalLayer G}

/-- **A refinement of a layer restricts to a refinement of its restriction.** In field notation,
for `F ⊆ E ⊆ K ⊆ L` with `K/F` and `L/F` Galois, the layer `L/E` refines `K/E` and is a
restriction of `L/F`. -/
theorem exists_refinement (R : LayerRestriction small big) (T : LayerRefinement big big') :
    ∃ small' : NormalLayer G, LayerRefinement small small' ∧ LayerRestriction small' big' := by
  refine ⟨{ ground := small.ground
            top := big'.top
            top_le_ground := T.top_le.trans (R.same_top ▸ small.top_le_ground)
            normal := ⟨fun v hv u ↦ Subgroup.mem_subgroupOf.2 ?_⟩ },
    ⟨rfl, T.top_le.trans R.same_top.ge⟩, ⟨rfl, R.ground_le.trans T.same_ground.le⟩⟩
  exact big'.conj_mem_top (T.same_ground ▸ R.ground_le u.property) (Subgroup.mem_subgroupOf.1 hv)

/-- **Restriction commutes with inflation.** For layers `K/F`, `K/E`, `L/F` and `L/E` related by
the restrictions `R`, `R'` and the refinements `T`, `T'`, inflating from `K/F` to `L/F` and then
restricting to `L/E` is restricting to `K/E` and then inflating to `L/E`. -/
@[reassoc, elementwise]
theorem cohomologyInfl_comp_cohomologyRes (R : LayerRestriction small big)
    (R' : LayerRestriction small' big') (T : LayerRefinement big big')
    (T' : LayerRefinement small small') (F : Formation G) (n : ℕ) :
    T.cohomologyInfl F n ≫ R'.cohomologyRes F n =
      R.cohomologyRes F n ≫ T'.cohomologyInfl F n := by
  rw [LayerRefinement.cohomologyInfl_def, LayerRefinement.cohomologyInfl_def, cohomologyRes_def,
    cohomologyRes_def]
  have h₁ := groupCohomology.map_comp T.galHom R'.galHom (T.repHom F) (R'.repIso F).inv n
  have h₂ := groupCohomology.map_comp R.galHom T'.galHom (R.repIso F).inv (T'.repHom F) n
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  refine groupCohomology.map_congr ?_ ?_ n
  · refine MonoidHom.ext fun γ ↦ ?_
    induction γ using QuotientGroup.induction_on with
    | H w =>
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, galHom_mk, LayerRefinement.galHom_mk,
        LayerRefinement.galHom_mk, galHom_mk]
      exact congrArg QuotientGroup.mk (Subtype.ext rfl)
  -- Both composites read an element of `A^V` in `A^{V'}`, moving no element of the ambient module.
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
    Rep.resMap_hom_toLinearMap, LinearMap.coe_comp,
    Representation.IntertwiningMap.coe_toLinearMap, Function.comp_apply]
  exact ((R'.repIso_inv_apply_coe F _).trans (T.repHom_hom_apply_coe F x)).trans
    ((T'.repHom_hom_apply_coe F _).trans (R.repIso_inv_apply_coe F x)).symm

end Refinement

end LayerRestriction

/-! ### The finite quotient system -/

namespace NormalLayer

variable (L : NormalLayer G) (H : Subgroup L.Gal)

/-- The intermediate subgroup `V ≤ W ≤ U` attached to a subgroup `H` of the Galois group `U ⧸ V`:
the preimage of `H` in `U`, read inside `G`. -/
def subgroupGround : Subgroup G :=
  ((QuotientGroup.comapMk'OrderIso L.relativeTop H).val).map L.ground.toSubgroup.subtype

/-- Membership in the intermediate subgroup: an element of `U` lies in it exactly when its class
in the Galois group lies in `H`. -/
@[simp]
theorem mem_subgroupGround {g : G} :
    g ∈ L.subgroupGround H ↔ ∃ hg : g ∈ L.ground, (QuotientGroup.mk ⟨g, hg⟩ : L.Gal) ∈ H := by
  constructor
  · rintro ⟨⟨u, hu⟩, hmem, rfl⟩
    exact ⟨hu, hmem⟩
  · rintro ⟨hg, hmem⟩
    exact ⟨⟨g, hg⟩, hmem, rfl⟩

/-- The intermediate subgroup of `H`, written without the correspondence theorem: it is the
preimage of `H` under the quotient map `U → U ⧸ V`, pushed into `G`. This is the form in which
relative indices transport along `subgroupGround`. -/
theorem subgroupGround_eq_map_comap :
    L.subgroupGround H =
      (Subgroup.comap (QuotientGroup.mk' L.relativeTop) H).map L.ground.toSubgroup.subtype := by
  ext g
  rw [mem_subgroupGround, Subgroup.mem_map]
  constructor
  · rintro ⟨hg, hmem⟩
    exact ⟨⟨g, hg⟩, Subgroup.mem_comap.2 hmem, rfl⟩
  · rintro ⟨⟨u, hu⟩, hmem, rfl⟩
    exact ⟨hu, Subgroup.mem_comap.1 hmem⟩

/-- The intermediate subgroup lies in the ground subgroup. -/
theorem subgroupGround_le_ground : L.subgroupGround H ≤ L.ground.toSubgroup :=
  fun _ hg ↦ ((L.mem_subgroupGround H).1 hg).fst

/-- The intermediate subgroup contains the top subgroup, which is where the layer of `H` gets its
normality from. -/
theorem top_le_subgroupGround : L.top.toSubgroup ≤ L.subgroupGround H := by
  intro v hv
  refine (L.mem_subgroupGround H).2 ⟨L.top_le_ground hv, ?_⟩
  have h1 : (QuotientGroup.mk (⟨v, L.top_le_ground hv⟩ : L.ground) : L.Gal) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hv)
  rw [h1]
  exact one_mem H

/-- The **layer of a subgroup** `H ≤ U ⧸ V`: the finite normal layer `V ◁ W` whose ground subgroup
is the preimage `W` of `H`. The family `H ↦ subgroupLayer H` is the finite quotient system that
Tate's theorem quantifies over. -/
def subgroupLayer : NormalLayer G where
  ground := ⟨L.subgroupGround H, Subgroup.isOpen_mono (L.top_le_subgroupGround H) L.top.isOpen⟩
  top := L.top
  top_le_ground := OpenSubgroup.toSubgroup_le.1 (L.top_le_subgroupGround H)
  normal := ⟨fun _v hv w ↦ Subgroup.mem_subgroupOf.2 (L.conj_mem_top
    (L.subgroupGround_le_ground H w.property) (Subgroup.mem_subgroupOf.1 hv))⟩

/-- The ground subgroup of the layer of `H` is the preimage of `H`. -/
@[simp]
theorem ground_subgroupLayer :
    (L.subgroupLayer H).ground.toSubgroup = L.subgroupGround H :=
  by simp only [subgroupLayer]

/-- The layer of `H` has the same top subgroup, hence the same coefficient module, as the layer
it comes from. -/
@[simp]
theorem top_subgroupLayer : (L.subgroupLayer H).top = L.top := by
  simp only [subgroupLayer]

/-- **The layer of `H` is a restriction of the layer it comes from:** it has the same top field
and a smaller ground field. This is the datum through which cohomology of the layer restricts to
the layer of `H`. -/
theorem subgroupRestriction : LayerRestriction (L.subgroupLayer H) L :=
  ⟨rfl, OpenSubgroup.toSubgroup_le.1 (L.subgroupGround_le_ground H)⟩

/-- The image of the Galois group of the layer of `H` is `H`. -/
theorem range_galHom_subgroupRestriction : (L.subgroupRestriction H).galHom.range = H := by
  ext γ
  constructor
  · rintro ⟨δ, rfl⟩
    induction δ using QuotientGroup.induction_on with
    | H w =>
      obtain ⟨_, hmem⟩ := (L.mem_subgroupGround H).1 w.property
      rw [LayerRestriction.galHom_mk]
      exact congrArg (fun x : L.ground ↦ (QuotientGroup.mk x : L.Gal)) (Subtype.ext rfl) ▸ hmem
  · intro hγ
    induction γ using QuotientGroup.induction_on with
    | H u =>
      refine ⟨QuotientGroup.mk ⟨(u : G), (L.mem_subgroupGround H).2 ⟨u.property, hγ⟩⟩, ?_⟩
      rw [LayerRestriction.galHom_mk]
      congr 1

/-- **The Galois group of the layer of `H` is `H`.** -/
def subgroupGalEquiv : (L.subgroupLayer H).Gal ≃* H :=
  (MonoidHom.ofInjective (L.subgroupRestriction H).galHom_injective).trans
    (MulEquiv.subgroupCongr (L.range_galHom_subgroupRestriction H))

/-- The identification of the Galois group of the layer of `H` with `H` is the homomorphism of
Galois groups of the restriction. -/
@[simp]
theorem subgroupGalEquiv_apply_coe (γ : (L.subgroupLayer H).Gal) :
    ((L.subgroupGalEquiv H γ : H) : L.Gal) = (L.subgroupRestriction H).galHom γ :=
  (MulEquiv.subgroupCongr_apply (L.range_galHom_subgroupRestriction H)
      (MonoidHom.ofInjective (L.subgroupRestriction H).galHom_injective γ)).trans
    (MonoidHom.ofInjective_apply (L.subgroupRestriction H).galHom_injective)

/-- **The degree of the layer of `H` is the order of `H`.** -/
theorem degree_subgroupLayer : (L.subgroupLayer H).degree = Nat.card H := by
  rw [degree_eq_natCard_gal]
  exact Nat.card_congr (L.subgroupGalEquiv H).toEquiv

/-- The homomorphism of Galois groups attached to the restriction to `H` is the inclusion of `H`,
read through `subgroupGalEquiv`. -/
theorem galHom_subgroupRestriction :
    (L.subgroupRestriction H).galHom = H.subtype.comp (L.subgroupGalEquiv H).toMonoidHom :=
  MonoidHom.ext fun γ ↦ (L.subgroupGalEquiv_apply_coe H γ).symm

/-- **The relative degree of the restriction to `H` is the index of `H`.** -/
theorem relativeDegree_subgroupRestriction :
    (L.subgroupRestriction H).relativeDegree = H.index := by
  rw [LayerRestriction.relativeDegree_def, ground_subgroupLayer, Subgroup.relIndex,
    ← Subgroup.comap_subtype, subgroupGround,
    Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
  exact Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective L.relativeTop)

/-- The intermediate subgroup of the whole Galois group is the ground subgroup. -/
@[simp]
theorem subgroupGround_top : L.subgroupGround ⊤ = L.ground.toSubgroup := by
  ext g
  simp [mem_subgroupGround]

/-- The layer of the whole Galois group is the layer itself. -/
@[simp]
theorem subgroupLayer_top : L.subgroupLayer ⊤ = L :=
  NormalLayer.ext
    (OpenSubgroup.toSubgroup_injective (by rw [ground_subgroupLayer, subgroupGround_top]))
    (L.top_subgroupLayer ⊤)

/-! ### Towers inside the finite quotient system -/

/-- The intermediate subgroup attached to a subgroup of the Galois group grows with it. -/
theorem subgroupGround_mono : Monotone L.subgroupGround := fun _ _ hK ↦
  Subgroup.map_mono ((QuotientGroup.comapMk'OrderIso L.relativeTop).monotone hK)

variable {H} {K : Subgroup L.Gal}

/-- **The layer of a smaller subgroup is a restriction of the layer of a bigger one.** Together
with `NormalLayer.subgroupRestriction` this makes the finite quotient system a system of towers:
`K ≤ H ≤ U/V` is the tower of ground fields `F ⊆ E ⊆ E' ⊆ K`. -/
theorem subgroupLayerRestriction (h : K ≤ H) :
    LayerRestriction (L.subgroupLayer K) (L.subgroupLayer H) :=
  ⟨rfl, OpenSubgroup.toSubgroup_le.1 (L.subgroupGround_mono h)⟩

/-- For `K ≤ H`, the Galois group homomorphism from the layer of `K` to `L` factors
through the Galois group of the layer of `H`. -/
theorem galHom_subgroupRestriction_trans (h : K ≤ H) :
    (L.subgroupRestriction K).galHom =
      (L.subgroupRestriction H).galHom.comp (L.subgroupLayerRestriction h).galHom :=
  (L.subgroupLayerRestriction h).galHom_trans (L.subgroupRestriction H)

/-- **The homomorphism of Galois groups of a tower inside the finite quotient system is the
inclusion of subgroups**, read through `subgroupGalEquiv`. -/
theorem subgroupGalEquiv_galHom_subgroupLayerRestriction_apply (h : K ≤ H)
    (γ : (L.subgroupLayer K).Gal) :
    L.subgroupGalEquiv H ((L.subgroupLayerRestriction h).galHom γ) =
      Subgroup.inclusion h (L.subgroupGalEquiv K γ) := by
  refine Subtype.ext ?_
  rw [subgroupGalEquiv_apply_coe, Subgroup.coe_inclusion, subgroupGalEquiv_apply_coe,
    ← MonoidHom.comp_apply, ← L.galHom_subgroupRestriction_trans h]

/-- **The relative degree of a tower inside the finite quotient system is the relative index of
the two subgroups.** -/
theorem relativeDegree_subgroupLayerRestriction (h : K ≤ H) :
    (L.subgroupLayerRestriction h).relativeDegree = K.relIndex H := by
  rw [LayerRestriction.relativeDegree_def, ground_subgroupLayer, ground_subgroupLayer,
    subgroupGround_eq_map_comap, subgroupGround_eq_map_comap,
    Subgroup.relIndex_map_map_of_injective _ _ (Subgroup.subtype_injective _),
    Subgroup.relIndex_comap,
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective L.relativeTop)]

/-- **The finite quotient system is closed under passing to a sublayer.** The layer of a subgroup
`H'` of the Galois group of the layer of `H` is the layer of the image of `H'` in `U/V`. This is
what lets a statement quantified over all subgroups of `U/V` be applied inside the layer of one of
them. -/
theorem subgroupLayer_subgroupLayer (H' : Subgroup (L.subgroupLayer H).Gal) :
    (L.subgroupLayer H).subgroupLayer H' =
      L.subgroupLayer (H'.map (L.subgroupRestriction H).galHom) := by
  refine NormalLayer.ext (OpenSubgroup.toSubgroup_injective ?_) (by simp)
  rw [ground_subgroupLayer, ground_subgroupLayer]
  ext g
  simp only [mem_subgroupGround, Subgroup.mem_map]
  constructor
  · rintro ⟨hg, hmem⟩
    refine ⟨L.subgroupGround_le_ground H hg, QuotientGroup.mk ⟨g, hg⟩, hmem, ?_⟩
    rw [LayerRestriction.galHom_mk]
    exact congrArg QuotientGroup.mk (Subtype.ext (Subgroup.coe_inclusion _ _))
  · rintro ⟨hg, δ, hδ, hδg⟩
    induction δ using QuotientGroup.induction_on with
    | H w =>
      rw [LayerRestriction.galHom_mk, QuotientGroup.eq] at hδg
      have hw : (w : G)⁻¹ * g ∈ L.top := Subgroup.mem_subgroupOf.1 hδg
      have hgmem : g ∈ L.subgroupGround H := by
        have hmul := mul_mem w.property (L.top_le_subgroupGround H hw)
        rwa [mul_inv_cancel_left] at hmul
      refine ⟨hgmem, ?_⟩
      have hEq : (QuotientGroup.mk w : (L.subgroupLayer H).Gal) =
          QuotientGroup.mk ⟨g, hgmem⟩ :=
        (QuotientGroup.eq (s := (L.subgroupLayer H).relativeTop)).2
          (Subgroup.mem_subgroupOf.2 hw)
      rwa [← hEq]

/-- **Every restriction of a layer is the layer of a subgroup of its Galois group.** Together with
`NormalLayer.subgroupRestriction` and `NormalLayer.range_galHom_subgroupRestriction` this is the
correspondence between restrictions of `L` and subgroups of `U ⧸ V`. -/
theorem subgroupLayer_range_galHom {small : NormalLayer G} (T : LayerRestriction small L) :
    L.subgroupLayer T.galHom.range = small := by
  refine NormalLayer.ext (OpenSubgroup.toSubgroup_injective ?_) T.same_top.symm
  rw [ground_subgroupLayer]
  ext g
  rw [mem_subgroupGround]
  exact ⟨fun ⟨hg, hmem⟩ ↦ (T.mk_mem_range_galHom_iff ⟨g, hg⟩).1 hmem,
    fun hg ↦ ⟨T.ground_toSubgroup_le hg, (T.mk_mem_range_galHom_iff _).2 hg⟩⟩

/-! ### The layer of a quotient of the Galois group -/

variable (N : Subgroup L.Gal) [N.Normal]

/-- The **layer of a quotient** `(U ⧸ V) ⧸ N` of the Galois group by a normal subgroup `N`: the
finite normal layer `W ◁ U` with the same ground subgroup whose top subgroup is the preimage `W`
of `N`. In field notation it is the subextension `K^N / F` of `K / F`, which `L` refines
(`NormalLayer.quotientRefinement`). -/
def quotientLayer : NormalLayer G where
  ground := L.ground
  top := (L.subgroupLayer N).ground
  top_le_ground := OpenSubgroup.toSubgroup_le.1 (L.subgroupGround_le_ground N)
  normal := by
    rw [ground_subgroupLayer, subgroupGround_eq_map_comap, ← Subgroup.comap_subtype,
      Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
    exact Subgroup.Normal.comap inferInstance _

/-- The layer of a quotient has the ground subgroup of the layer it comes from. -/
@[simp]
theorem ground_quotientLayer : (L.quotientLayer N).ground = L.ground :=
  (rfl)

/-- The top subgroup of the layer of `(U ⧸ V) ⧸ N` is the preimage of `N`. -/
@[simp]
theorem top_quotientLayer : (L.quotientLayer N).top.toSubgroup = L.subgroupGround N :=
  L.ground_subgroupLayer N

/-- **A layer refines the layer of each quotient of its Galois group:** it has the same ground
field and a bigger top field. -/
theorem quotientRefinement : LayerRefinement (L.quotientLayer N) L :=
  ⟨rfl, OpenSubgroup.toSubgroup_le.1 (L.top_le_subgroupGround N)⟩

/-- The homomorphism of Galois groups of the refinement `L` of the layer of `(U ⧸ V) ⧸ N` has
kernel `N`. -/
@[simp]
theorem ker_galHom_quotientRefinement : (L.quotientRefinement N).galHom.ker = N := by
  ext γ
  induction γ using QuotientGroup.induction_on with
  | H w =>
    rw [MonoidHom.mem_ker, LayerRefinement.galHom_mk_eq_one_iff, ← OpenSubgroup.mem_toSubgroup,
      top_quotientLayer, mem_subgroupGround]
    exact ⟨fun ⟨_, hmem⟩ ↦ hmem, fun hmem ↦ ⟨w.property, hmem⟩⟩

/-- **The degree of the layer of `(U ⧸ V) ⧸ N` is the index of `N`.** -/
theorem degree_quotientLayer : (L.quotientLayer N).degree = N.index := by
  rw [degree_eq_relIndex, top_quotientLayer, ground_quotientLayer, Subgroup.relIndex,
    ← Subgroup.comap_subtype, subgroupGround_eq_map_comap,
    Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
  exact Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective L.relativeTop)

end NormalLayer

end TauCeti.ClassFieldTheory
