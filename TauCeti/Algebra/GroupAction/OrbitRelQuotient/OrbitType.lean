/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Conjugates
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.GroupAction.Orbit.Sigma
import TauCeti.GroupTheory.GroupAction.Quotient.Equiv
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.GroupTheory.GroupAction.SubMulAction

/-!
# Points of a given stabilizer and the orbit-type pieces of an orbit space

Let a group `G` act on `X`, let `S` be a `G`-invariant subset of `X` and let `K` be a subgroup of
`G`. The points of `S` whose stabilizer is exactly `K` form the set

`S_K = {x ∈ S | G_x = K}`  (`SubMulAction.stabilizerEq S K`),

and the points of `S` whose stabilizer is conjugate to `K` form the orbit-type set
`S_(K) = G • S_K`, the points `x ∈ S` with `G_(g • x) = K` for some `g ∈ G`. These are the pieces
of the decomposition of `S` by orbit types, and the images of the sets `S_(K)` in the orbit space
`X / G` are the pieces of the decomposition of `S / G` by orbit types. For a Hamiltonian action and
`S` a level set of the moment map over a coadjoint orbit, the strata of the singular reduced space
`S / G` are built from these pieces.

Since `G_(g • x) = g G_x g⁻¹`, a translate `g • x` of a point of `S_K` lies in `S_K` exactly when
`g` lies in the normalizer `N(K)` of `K` (`MulAction.stabilizer_smul_eq_iff_mem_normalizer`). So
`N(K)` acts on `S_K`, and the elements of `G` carrying a point of `S_K` into `S_K` all lie in
`N(K)` (`SubMulAction.mem_normalizer_of_smul_mem_stabilizerEq`). Hence the map

`S_K / N(K) → X / G`

sending an `N(K)`-orbit to its `G`-orbit is injective
(`SubMulAction.orbitRelQuotientMap_stabilizerEq_injective`), and its image is the image of
`S_(K)`: the orbits through `S` of orbit type `(K)`
(`SubMulAction.preimage_range_orbitRelQuotientMap_stabilizerEq`). The stabilizer in `N(K)` of a
point of `S_K` is `K` itself (`SubMulAction.stabilizer_stabilizerEq`), so the Weyl group
`N(K) / K` acts freely on `S_K`. This is the description of the orbit-type pieces of `S / G`
through which the strata of singular reduced spaces are reduced spaces of free actions.

When `G` is a Lie group acting properly, the map `S_K / N(K) → X / G` is moreover a topological
embedding (`TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType`).

The **orbit type** of an orbit (`MulAction.orbitRel.Quotient.orbitType`) is the conjugacy class of
the stabilizers of its points. Two orbits have the same orbit type exactly when the stabilizers of
their points are conjugate (`MulAction.orbitRel.Quotient.orbitType_mk_eq_orbitType_mk_iff`), so the
pieces above are the fibres of this function on the orbit space. On the orbit space of an
invariant subset, the orbit type is computed from the stabilizers in the whole space
(`MulAction.orbitRel.Quotient.orbitType_mk_subMul`).

The orbit types are partially ordered by subconjugacy. A **principal stabilizer**
(`TauCeti.MulAction.IsPrincipalStabilizer`) is a stabilizer `H` a conjugate of which is contained
in every stabilizer, so that `(H)` is the smallest orbit type. Being a principal stabilizer is a
property of the orbit type: the conjugates of a principal stabilizer are principal stabilizers
(`TauCeti.MulAction.isPrincipalStabilizer_map_conj_iff`). For a proper smooth action of a Lie
group on a manifold with connected orbit space, principal stabilizers exist and are the
stabilizers of the principal points
(`TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType.Principal.Connected`).

## Main definitions

* `SubMulAction.stabilizerEq S K`: the points of `S` with stabilizer `K`, invariant under the
  normalizer of `K`.
* `MulAction.orbitRel.Quotient.orbitType`: the orbit type of an orbit, the conjugacy class of the
  stabilizers of its points.
* `TauCeti.MulAction.IsPrincipalStabilizer G X H`: `H` is a stabilizer, and a conjugate of `H` is
  contained in every stabilizer.

## Main results

* `SubMulAction.orbitRelQuotientMap_stabilizerEq_injective`: two points of `S_K` in the same
  `G`-orbit lie in the same `N(K)`-orbit.
* `SubMulAction.preimage_range_orbitRelQuotientMap_stabilizerEq`: the orbits of `S_K / N(K)` are
  the orbits through the orbit-type set `S_(K)`.
* `SubMulAction.stabilizer_stabilizerEq`: the stabilizer in `N(K)` of a point of `S_K` is `K`.
* `MulAction.orbitRel.Quotient.exists_equiv_iff_exists_orbitType_eq`: two `G`-sets are isomorphic
  exactly when their orbits correspond bijectively with the same orbit types.
* `TauCeti.MulAction.isPrincipalStabilizer_map_conj_iff`: a conjugate of `H` is a principal
  stabilizer exactly when `H` is.

## References

* E. Lerman and R. Sjamaar, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Section 2.
* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter II.
-/

public section

open MulAction

namespace SubMulAction

variable {G X : Type*} [Group G] [MulAction G X] (S : SubMulAction G X) (K : Subgroup G)

/-- **The points of `S` with stabilizer `K`.** For a `G`-invariant subset `S` and a subgroup `K`,
the points of `S` whose stabilizer in `G` is exactly `K`. This set is invariant under the
normalizer of `K`. -/
def stabilizerEq : SubMulAction (Subgroup.normalizer (K : Set G)) X where
  carrier := {x | x ∈ S ∧ stabilizer G x = K}
  smul_mem' n _ hx :=
    ⟨S.smul_mem (n : G) hx.1, (stabilizer_smul_eq_iff_mem_normalizer hx.2).2 n.property⟩

variable {S K}

@[simp]
theorem mem_stabilizerEq {x : X} : x ∈ S.stabilizerEq K ↔ x ∈ S ∧ stabilizer G x = K :=
  Iff.rfl

/-- **Only the normalizer moves points of `S_K` into `S_K`.** If `x` and `g • x` both have
stabilizer `K`, then `g` normalizes `K`. -/
theorem mem_normalizer_of_smul_mem_stabilizerEq {g : G} {x : X} (hx : x ∈ S.stabilizerEq K)
    (hgx : g • x ∈ S.stabilizerEq K) : g ∈ Subgroup.normalizer (K : Set G) :=
  (stabilizer_smul_eq_iff_mem_normalizer hx.2).1 hgx.2

variable (S K)

/-- **The stabilizer in the normalizer.** The stabilizer in `N(K)` of a point with stabilizer `K`
is `K`, viewed as a subgroup of `N(K)`. So the Weyl group `N(K) / K` acts freely on `S_K`. -/
theorem stabilizer_stabilizerEq (x : S.stabilizerEq K) :
    stabilizer (Subgroup.normalizer (K : Set G)) x =
      K.subgroupOf (Subgroup.normalizer (K : Set G)) := by
  rw [SubMulAction.stabilizer_eq_subgroupOf, x.property.2]

/-- **Orbits of `S_K` under the normalizer.** Two points with stabilizer `K` lying in the same
`G`-orbit lie in the same `N(K)`-orbit, so the map `S_K / N(K) → X / G` is injective. -/
theorem orbitRelQuotientMap_stabilizerEq_injective :
    Function.Injective (S.stabilizerEq K).orbitRelQuotientMap :=
  (S.stabilizerEq K).orbitRelQuotientMap_injective fun _ _ hx hgx ↦
    mem_normalizer_of_smul_mem_stabilizerEq hx hgx

/-- **The orbit-type piece of the orbit space.** A point of `X` lies over the image of
`S_K / N(K)` in `X / G` exactly when it lies in `S` and its stabilizer is conjugate to `K`, that
is, when it lies in the orbit-type set `S_(K) = G • S_K`. -/
theorem preimage_range_orbitRelQuotientMap_stabilizerEq :
    Quotient.mk (orbitRel G X) ⁻¹' Set.range (S.stabilizerEq K).orbitRelQuotientMap =
      {x | x ∈ S ∧ ∃ g : G, stabilizer G (g • x) = K} := by
  ext x
  simp only [range_orbitRelQuotientMap, Set.mem_preimage, Set.mem_image, SetLike.mem_coe,
    mem_stabilizerEq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨hyS, hyK⟩, hyx⟩
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact hyx))
    exact ⟨by simpa using S.smul_mem g⁻¹ hyS, g, hyK⟩
  · rintro ⟨hxS, g, hg⟩
    exact ⟨g • x, ⟨S.smul_mem g hxS, hg⟩, Quotient.sound (orbitRel_apply.mpr (mem_orbit x g))⟩

end SubMulAction

namespace MulAction.orbitRel.Quotient

open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]

/-- The **orbit type** of an orbit: the conjugacy class of the stabilizers of its points. -/
def orbitType : orbitRel.Quotient G X → orbitRel.Quotient (ConjAct G) (Subgroup G) :=
  Quotient.map (stabilizer G) fun _ y ⟨g, hg⟩ ↦ TauCeti.mem_orbit_conjAct_iff.2
    ⟨g, (stabilizer_smul_eq_stabilizer_map_conj g y).symm.trans (congrArg (stabilizer G) hg)⟩

/-- The orbit type of the orbit of `x` is the conjugacy class of the stabilizer of `x`. -/
@[simp]
theorem orbitType_mk (x : X) :
    orbitType (Quotient.mk _ x : orbitRel.Quotient G X) = Quotient.mk _ (stabilizer G x) :=
  (rfl)

/-- The orbit type of the orbit of `x` is the conjugacy class of `K` exactly when the stabilizer of
`x` is conjugate to `K`. -/
theorem orbitType_mk_eq_mk_iff {x : X} {K : Subgroup G} :
    orbitType (Quotient.mk _ x : orbitRel.Quotient G X) =
        Quotient.mk (orbitRel (ConjAct G) (Subgroup G)) K ↔
      ∃ g : G, stabilizer G x = K.map (MulAut.conj g).toMonoidHom := by
  rw [orbitType_mk, Quotient.eq, orbitRel_apply, TauCeti.mem_orbit_conjAct_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- Two orbits have the same orbit type exactly when the stabilizers of their points are
conjugate. -/
theorem orbitType_mk_eq_orbitType_mk_iff {Y : Type*} [MulAction G Y] {x : X} {y : Y} :
    orbitType (Quotient.mk _ x : orbitRel.Quotient G X) =
        orbitType (Quotient.mk _ y : orbitRel.Quotient G Y) ↔
      ∃ g : G, stabilizer G x = (stabilizer G y).map (MulAut.conj g).toMonoidHom := by
  rw [orbitType_mk y, orbitType_mk_eq_mk_iff]

/-- An injective equivariant map preserves orbit types. -/
@[simp]
theorem _root_.MulActionHom.orbitType_orbitRelQuotientMap {Y : Type*} [MulAction G Y] (f : X →[G] Y)
    (hf : Function.Injective f) (q : orbitRel.Quotient G X) :
    orbitType (f.orbitRelQuotientMap q) = orbitType q := by
  induction q using Quotient.inductionOn with
  | h x =>
    rw [MulActionHom.orbitRelQuotientMap_mk, orbitType_mk, orbitType_mk,
      TauCeti.MulAction.stabilizer_eq_of_injective f hf fun g ↦ map_smul f g x]

/-- The orbit type of a point of the orbit space of an invariant subset `Z` is the conjugacy class
of its stabilizer in the whole space. -/
theorem orbitType_mk_subMul {Z : SubMulAction G X} {x : X} (hx : x ∈ Z) :
    orbitType (Quotient.mk _ ⟨x, hx⟩ : orbitRel.Quotient G Z) = Quotient.mk _ (stabilizer G x) := by
  rw [orbitType_mk, SubMulAction.stabilizer_of_subMul]

/-- The orbit type of a point `x` of the orbit space of an invariant subset is the conjugacy class
of `K` exactly when the stabilizer of `x` in the whole space is conjugate to `K`. -/
theorem orbitType_mk_subMul_eq_mk_iff {Z : SubMulAction G X} {x : X} (hx : x ∈ Z)
    {K : Subgroup G} :
    orbitType (Quotient.mk _ ⟨x, hx⟩ : orbitRel.Quotient G Z) =
        Quotient.mk (orbitRel (ConjAct G) (Subgroup G)) K ↔
      ∃ g : G, stabilizer G x = K.map (MulAut.conj g).toMonoidHom := by
  rw [orbitType_mk_eq_mk_iff, SubMulAction.stabilizer_of_subMul]

/-- **`G`-sets are classified by their orbit types.** Two `G`-sets are equivariantly isomorphic
exactly when there is a bijection between their orbits that preserves orbit types. -/
theorem exists_equiv_iff_exists_orbitType_eq {Y : Type*} [MulAction G Y] :
    (∃ e : X ≃ Y, ∀ (g : G) x, e (g • x) = g • e x) ↔
      ∃ σ : orbitRel.Quotient G X ≃ orbitRel.Quotient G Y, ∀ ω, (σ ω).orbitType = ω.orbitType := by
  constructor
  · rintro ⟨e, he⟩
    let f : X →[G] Y := ⟨e, he⟩
    exact ⟨.ofBijective f.orbitRelQuotientMap
      ⟨f.orbitRelQuotientMap_injective e.injective Function.surjective_id,
        f.orbitRelQuotientMap_surjective e.surjective⟩,
      f.orbitType_orbitRelQuotientMap e.injective⟩
  · rintro ⟨σ, hσ⟩
    have hE (ω : orbitRel.Quotient G X) :
        ∃ e : G ⧸ stabilizer G ω.out ≃ G ⧸ stabilizer G (σ ω).out,
          ∀ (g : G) x, e (g • x) = g • e x := by
      rw [Subgroup.exists_equiv_quotient_iff_mem_orbit, ← orbitRel_apply, ← Quotient.eq,
        ← orbitType_mk, ← orbitType_mk, Quotient.out_eq, Quotient.out_eq, hσ]
    choose E hE using hE
    let eX := TauCeti.MulAction.sigmaQuotientStabilizerEquiv G (X := X) (x := Quotient.out)
      (Function.bijective_iff_has_inverse.mpr ⟨id, Quotient.out_eq', Quotient.out_eq'⟩)
    let eY := TauCeti.MulAction.sigmaQuotientStabilizerEquiv G (X := Y) (x := Quotient.out)
      (Function.bijective_iff_has_inverse.mpr ⟨id, Quotient.out_eq', Quotient.out_eq'⟩)
    have heX (g : G) z : eX (g • z) = g • eX z :=
      TauCeti.MulAction.sigmaQuotientStabilizerEquiv_smul G _ g z
    have heY (g : G) z : eY (g • z) = g • eY z :=
      TauCeti.MulAction.sigmaQuotientStabilizerEquiv_smul G _ g z
    let S : (Σ ω : orbitRel.Quotient G X, G ⧸ stabilizer G ω.out) ≃
      Σ ω : orbitRel.Quotient G Y, G ⧸ stabilizer G ω.out := σ.sigmaCongr E
    have hS (g : G) z : S (g • z) = g • S z := congrArg (Sigma.mk (σ z.1)) (hE z.1 g z.2)
    refine ⟨(eX.symm.trans S).trans eY, fun g x ↦ ?_⟩
    obtain ⟨z, rfl⟩ := eX.surjective x
    simp only [← heX, Equiv.trans_apply, Equiv.symm_apply_apply, hS, heY]

end MulAction.orbitRel.Quotient

namespace TauCeti.MulAction

/-- **Principal stabilizers.** A subgroup `H` of `G` is a principal stabilizer of the action of
`G` on `X` if it is the stabilizer of a point of `X` and a conjugate of it is contained in the
stabilizer of every point: its orbit type `(H)` is the smallest one. For a proper smooth action of
a Lie group with connected orbit space, a principal stabilizer exists, it is unique up to
conjugacy, and the points whose stabilizer is conjugate to it are the principal points. -/
structure IsPrincipalStabilizer (G X : Type*) [Group G] [MulAction G X] (H : Subgroup G) :
    Prop where
  /-- `H` is the stabilizer of a point. -/
  exists_stabilizer_eq : ∃ x : X, stabilizer G x = H
  /-- A conjugate of `H` is contained in the stabilizer of every point. -/
  exists_le_stabilizer_smul (y : X) : ∃ g : G, H ≤ stabilizer G (g • y)

variable {G X : Type*} [Group G] [MulAction G X] {H : Subgroup G}

/-- The conjugates of a principal stabilizer are principal stabilizers. -/
theorem IsPrincipalStabilizer.map_conj (hH : IsPrincipalStabilizer G X H) (g : G) :
    IsPrincipalStabilizer G X (H.map (MulAut.conj g).toMonoidHom) where
  exists_stabilizer_eq := by
    obtain ⟨x, rfl⟩ := hH.exists_stabilizer_eq
    exact ⟨g • x, stabilizer_smul_eq_stabilizer_map_conj g x⟩
  exists_le_stabilizer_smul y := by
    obtain ⟨a, ha⟩ := hH.exists_le_stabilizer_smul y
    refine ⟨g * a, ?_⟩
    rw [mul_smul, stabilizer_smul_eq_stabilizer_map_conj]
    exact Subgroup.map_mono ha

/-- **Principality is a property of the orbit type.** A conjugate `g H g⁻¹` is a principal
stabilizer exactly when `H` is. The conjugation is written as the coercion of `MulAut.conj g` to a
monoid homomorphism, the simp normal form of `(MulAut.conj g).toMonoidHom`. -/
@[simp]
theorem isPrincipalStabilizer_map_conj_iff (g : G) :
    IsPrincipalStabilizer G X (H.map (MulAut.conj g : G →* G)) ↔ IsPrincipalStabilizer G X H := by
  rw [← MulEquiv.toMonoidHom_eq_coe]
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_conj g⟩
  have hH : (H.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = H := by
    rw [Subgroup.map_map]
    convert H.map_id
    ext
    simp [mul_assoc]
  exact hH ▸ h.map_conj g⁻¹

end TauCeti.MulAction
