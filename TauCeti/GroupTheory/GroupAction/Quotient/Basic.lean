/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.End
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Orbit-stabilizer evaluation lemmas, faithful coset actions, and quotient actions

Mathlib's `MulAction.selfEquivSigmaOrbits'`, `MulAction.selfEquivSigmaOrbitsQuotientStabilizer'`,
and `MulAction.selfEquivSigmaOrbitsQuotientStabilizer` decompose a `G`-set `X` into a disjoint
union of orbits and coset spaces `G ⧸ stabilizer G (φ ω)`. This file records the evaluation of
their inverse equivalences on points and cosets. It also characterises when `G` acts faithfully
on the left cosets `G ⧸ H` of a subgroup: exactly when the normal core of `H` is trivial.

A monoid acting on a group `B` by endomorphisms acts on the left cosets of a subgroup it preserves,
through Mathlib's `MulAction.quotient`; a later section supplies the `MulAction.QuotientAction`
this needs. If the subgroup is normal, this is an action by endomorphisms of the quotient group.

A `G`-equivariant map `f : G ⧸ H → X` out of a coset space is determined by `f [1]`: it sends the
coset of `g` to `g • f [1]`, so its range is the orbit of `f [1]`. In particular an operator on
`G ⧸ H` commuting with the left action of `G` is determined by where it sends the base coset: if it
sends `[1]` to `[a]`, it is right multiplication by `a`.

A map of coset spaces induced by a homomorphism `φ : G →* G'` carries translation by `g`
to translation by `φ g`. If `φ` is surjective and its kernel lies in `H`, the induced map
identifies the fixed cosets of `g` with those of `φ g` modulo the image of `H`.

An element of the normal core of `H`, in particular a central element of `H`, acts trivially on
`G ⧸ H`.

Let `r : G →* H` be a surjective group homomorphism and `M` a `G`-module on which the kernel of `r`
acts trivially. Then `H` acts on `M` by `r g • m = g • m` (`MonoidHom.distribMulActionOfSurjective`,
assembled by Mathlib's `Function.Surjective.distribMulActionLeft`): the action of `G` descends to
the quotient `H` of `G`.

An additive map `f : E →+ E'` inducing a map of orbit spaces `E / L → E' / L'` of additive
subgroups carries `L` into `L'`.

## Main results

* `MulAction.selfEquivSigmaOrbits'_symm_apply` (and `AddAction.selfEquivSigmaOrbits'_symm_apply`):
  the inverse of `selfEquivSigmaOrbits'` sends `⟨ω, x⟩` to `(x : X)`.
* `MulAction.selfEquivSigmaOrbitsQuotientStabilizer'_symm_mk` (and
  `AddAction.selfEquivSigmaOrbitsQuotientStabilizer'_symm_mk`): the inverse of
  `selfEquivSigmaOrbitsQuotientStabilizer'` sends `⟨ω, QuotientGroup.mk g⟩` to `g • φ ω`.
* `MulAction.selfEquivSigmaOrbitsQuotientStabilizer_symm_mk` (and
  `AddAction.selfEquivSigmaOrbitsQuotientStabilizer_symm_mk`): the inverse of
  `selfEquivSigmaOrbitsQuotientStabilizer` sends `⟨ω, QuotientGroup.mk g⟩` to `g • ω.out`.
* `Subgroup.faithfulSMul_quotient_iff_normalCore_eq_bot`: `G` acts faithfully on `G ⧸ H` if and
  only if the normal core of `H` is trivial.
* `MulAction.quotientAction_of_smul_mem` and `MonoidHom.quotientAction_range`: a monoid acting on
  `B` by endomorphisms acts on the left cosets of every subgroup it preserves, for instance of the
  range of an equivariant homomorphism. The subgroup need not be normal.
* `QuotientGroup.smulDistribClass`: this action is compatible with left multiplication:
  `m • (b • x) = (m • b) • (m • x)` for `x : B ⧸ H`.
* `QuotientGroup.mulDistribMulAction`: if the subgroup is a normal subgroup `N`, this is an action
  by endomorphisms of the group `B ⧸ N`.
* `QuotientGroup.map_mk'_pointwise_smul`: the image in `B ⧸ N` of the translate `m • H` of a
  subgroup `H` is the translate by `m` of the image of `H`.
* `TauCeti.apply_mk_eq_smul` and `TauCeti.range_eq_orbit`: a `G`-equivariant map `G ⧸ H → X`
  sends the coset of `g` to `g • f [1]`, and its range is the orbit of `f [1]`.
* `TauCeti.range_ofQuotientStabilizer`: the orbit map `[g] ↦ g • x` of `G ⧸ G_x` has range the
  orbit of `x`.
* `TauCeti.smul_mk_eq_mk_mul_of_smul_mk_one`: an operator on `G ⧸ H` commuting with the left action
  of `G` and sending `[1]` to `[a]` is right multiplication by `a`.
* `TauCeti.apply_smul_of_apply_mk` and `TauCeti.apply_vadd_of_apply_mk`: a map of coset spaces
  given by `e ⟦g⟧ = ⟦φ g⟧` satisfies `e (g • u) = φ g • e u` and its additive analogue.
* `Subgroup.natCard_fixedBy_map_of_surjective` and its additive version preserve `Nat.card` of
  fixed cosets for surjections with kernel in the subgroup. Infinite sets count as zero.
* `TauCeti.smul_eq_self_of_mem_of_mk_smul_eq`: if the action of `G` factors through `G ⧸ U`, then
  `U` acts trivially.
* `QuotientGroup.smul_eq_self_of_mem_normalCore`: an element of the normal core of `H` acts
  trivially on `G ⧸ H`, so two elements whose quotient lies in the normal core of `H` act alike
  (`QuotientGroup.smul_eq_smul_of_mul_inv_mem_normalCore`).
* `MonoidHom.distribMulActionOfSurjective`: the action of `H` on `M` through a surjection
  `r : G →* H` whose kernel acts trivially, characterised by
  `MonoidHom.smul_distribMulActionOfSurjective`: `r g • m = g • m`.
* `AddMonoidHom.apply_mem_of_orbitRelQuotient_mk`: an additive map inducing a map of orbit spaces
  of additive subgroups carries the subgroups into each other.
-/

public section

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X]

/-- The inverse of `MulAction.selfEquivSigmaOrbits'` sends `⟨ω, x⟩` to `(x : X)`. -/
@[to_additive (attr := simp)
  /-- The inverse of `AddAction.selfEquivSigmaOrbits'` sends `⟨ω, x⟩` to `(x : X)`. -/]
theorem selfEquivSigmaOrbits'_symm_apply (ω : orbitRel.Quotient G X) (x : ω.orbit) :
    (selfEquivSigmaOrbits' G X).symm ⟨ω, x⟩ = (x : X) := by
  simp [selfEquivSigmaOrbits', Equiv.sigmaCongrRight_symm]

/-- The inverse of `MulAction.selfEquivSigmaOrbitsQuotientStabilizer'` sends
`⟨ω, QuotientGroup.mk g⟩` to `g • φ ω`. -/
@[to_additive (attr := simp)
  /-- The inverse of `AddAction.selfEquivSigmaOrbitsQuotientStabilizer'` sends
  `⟨ω, QuotientAddGroup.mk g⟩` to `g +ᵥ φ ω`. -/]
theorem selfEquivSigmaOrbitsQuotientStabilizer'_symm_mk
    {φ : orbitRel.Quotient G X → X} (hφ : Function.LeftInverse Quotient.mk'' φ)
    (ω : orbitRel.Quotient G X) (g : G) :
    (selfEquivSigmaOrbitsQuotientStabilizer' G X hφ).symm ⟨ω, QuotientGroup.mk g⟩ = g • φ ω := by
  simp [selfEquivSigmaOrbitsQuotientStabilizer', Equiv.sigmaCongrRight_symm]

/-- The inverse of `MulAction.selfEquivSigmaOrbitsQuotientStabilizer` sends
`⟨ω, QuotientGroup.mk g⟩` to `g • ω.out`. -/
@[to_additive (attr := simp)
  /-- The inverse of `AddAction.selfEquivSigmaOrbitsQuotientStabilizer` sends
  `⟨ω, QuotientAddGroup.mk g⟩` to `g +ᵥ ω.out`. -/]
theorem selfEquivSigmaOrbitsQuotientStabilizer_symm_mk
    (ω : orbitRel.Quotient G X) (g : G) :
    (selfEquivSigmaOrbitsQuotientStabilizer G X).symm ⟨ω, QuotientGroup.mk g⟩ = g • ω.out :=
  selfEquivSigmaOrbitsQuotientStabilizer'_symm_mk Quotient.out_eq' ω g

end MulAction

namespace Subgroup

variable {G : Type*} [Group G]

/-- `G` acts faithfully on the left cosets of `H` if and only if the normal core of `H`, the
kernel of this action, is trivial. -/
theorem faithfulSMul_quotient_iff_normalCore_eq_bot (H : Subgroup G) :
    FaithfulSMul G (G ⧸ H) ↔ H.normalCore = ⊥ := by
  rw [faithfulSMul_iff, normalCore_eq_ker, eq_bot_iff_forall]
  simp [Equiv.Perm.ext_iff]

end Subgroup

section QuotientAction

variable {M B : Type*} [Monoid M] [Group B] [MulDistribMulAction M B]

/-- A monoid acting on `B` by endomorphisms acts on the left cosets `B ⧸ H` of every subgroup `H`
it preserves, by `m • [b] = [m • b]`. The subgroup `H` need not be normal. -/
theorem MulAction.quotientAction_of_smul_mem {H : Subgroup B}
    (hH : ∀ (m : M) {b : B}, b ∈ H → m • b ∈ H) : MulAction.QuotientAction M H where
  inv_mul_mem m b b' hb := by
    rw [← smul_inv', ← smul_mul']
    exact hH m hb

/-- A monoid acting on `A` and on `B` by endomorphisms acts on the left cosets of the range of an
equivariant homomorphism `f : A →* B`. -/
theorem MonoidHom.quotientAction_range {A : Type*} [Group A] [MulDistribMulAction M A]
    (f : A →* B) (hf : ∀ (m : M) (a : A), f (m • a) = m • f a) :
    MulAction.QuotientAction M f.range :=
  MulAction.quotientAction_of_smul_mem fun m _ ⟨a, ha⟩ ↦ ⟨m • a, by rw [hf, ha]⟩

/-- For a monoid `M` acting on `B` by endomorphisms and on the left cosets `B ⧸ H`, the action of
`B` on `B ⧸ H` by left multiplication is compatible with the actions of `M`:
`m • (b • x) = (m • b) • (m • x)`. -/
instance QuotientGroup.smulDistribClass {H : Subgroup B} [MulAction.QuotientAction M H] :
    SMulDistribClass M B (B ⧸ H) where
  smul_distrib_smul m b x := by
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
    simp only [MulAction.Quotient.smul_mk, smul_eq_mul, smul_mul']

/-- An action of a monoid on a group `B` by endomorphisms that preserves a normal subgroup `N`
descends to an action by endomorphisms on the quotient group `B ⧸ N`. The action on cosets is
Mathlib's `MulAction.quotient`; its hypothesis is supplied by `MulAction.quotientAction_of_smul_mem`
from `m • b ∈ N` for `b ∈ N`. -/
instance QuotientGroup.mulDistribMulAction (N : Subgroup B) [N.Normal]
    [MulAction.QuotientAction M N] : MulDistribMulAction M (B ⧸ N) where
  smul_mul m x y := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective y
    simp only [← QuotientGroup.mk_mul, MulAction.Quotient.smul_mk, smul_mul']
  smul_one m := by rw [← QuotientGroup.mk_one, MulAction.Quotient.smul_mk, smul_one]

open scoped Pointwise in
/-- The quotient map `B → B ⧸ N` by a normal subgroup `N` that `M` preserves carries the translate
`m • H` of a subgroup `H` to the translate by `m` of the image of `H`. -/
@[simp]
theorem QuotientGroup.map_mk'_pointwise_smul (N : Subgroup B) [N.Normal]
    [MulAction.QuotientAction M N] (m : M) (H : Subgroup B) :
    (m • H).map (QuotientGroup.mk' N) = m • H.map (QuotientGroup.mk' N) := by
  refine SetLike.coe_injective ?_
  simp only [Subgroup.coe_map, Subgroup.coe_pointwise_smul, QuotientGroup.coe_mk']
  exact Set.image_smul_comm _ _ _ fun b => (MulAction.Quotient.smul_mk N m b).symm

end QuotientAction

namespace TauCeti

/-- A map `e : G ⧸ U → G' ⧸ U'` of coset spaces induced by `φ : G →* G'`, so that
`e ⟦g⟧ = ⟦φ g⟧`, turns translation by `g` into translation by `φ g`. -/
@[to_additive /-- A map of additive coset spaces induced by `φ` intertwines translation
by `g` with translation by `φ g`. -/]
theorem apply_smul_of_apply_mk {G : Type*} [Group G] (U : Subgroup G)
    {G' : Type*} [Group G'] {U' : Subgroup G'} (φ : G →* G')
    (e : G ⧸ U → G' ⧸ U') (he : ∀ g : G, e g = (φ g : G' ⧸ U')) (g : G) (u : G ⧸ U) :
    e (g • u) = φ g • e u := by
  induction u using QuotientGroup.induction_on with
  | H x => simp only [MulAction.Quotient.smul_coe, smul_eq_mul, he, map_mul]

open Set MulAction

variable {G X : Type*} [Group G] [MulAction G X] {H : Subgroup G} {f : G ⧸ H → X}

/-- A `G`-equivariant map `f : G ⧸ H → X` sends the coset of `g` to `g • f [1]`. -/
theorem apply_mk_eq_smul (hsmul : ∀ (g : G) (q : G ⧸ H), f (g • q) = g • f q) (g : G) :
    f g = g • f (1 : G) := by
  rw [← hsmul, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]

/-- The range of a `G`-equivariant map `f : G ⧸ H → X` is the orbit of `f [1]`, since `f` sends
the coset of `g` to `g • f [1]` (`TauCeti.apply_mk_eq_smul`). -/
theorem range_eq_orbit (hsmul : ∀ (g : G) (q : G ⧸ H), f (g • q) = g • f q) :
    range f = orbit G (f (1 : G)) := by
  ext y
  refine ⟨?_, fun ⟨g, hg⟩ ↦ ⟨g, (apply_mk_eq_smul hsmul g).trans hg⟩⟩
  rintro ⟨q, rfl⟩
  induction q using QuotientGroup.induction_on with
  | H g => exact ⟨g, (apply_mk_eq_smul hsmul g).symm⟩

variable (G) in
/-- The orbit map `[g] ↦ g • x` of `G ⧸ G_x` has the orbit of `x` as its range. -/
theorem range_ofQuotientStabilizer (x : X) : range (ofQuotientStabilizer G x) = orbit G x := by
  rw [range_eq_orbit (ofQuotientStabilizer_smul G x), ofQuotientStabilizer_mk, one_smul]

/-- If an operator `m` on `G ⧸ H` commuting with the left action of `G` moves the base coset `[1]`
to `[a]`, then it acts on every coset as right multiplication by `a`. -/
theorem smul_mk_eq_mk_mul_of_smul_mk_one {M : Type*} [SMul M (G ⧸ H)] [SMulCommClass G M (G ⧸ H)]
    {m : M} {a : G} (h : m • ((1 : G) : G ⧸ H) = (a : G ⧸ H)) (g : G) :
    m • (g : G ⧸ H) = ((g * a : G) : G ⧸ H) := by
  rw [apply_mk_eq_smul (f := (m • ·)) (fun g q ↦ (smul_comm g m q).symm) g, h,
    MulAction.Quotient.smul_mk, smul_eq_mul]

/-- If the action of `G` on `Y` factors through `G ⧸ U`, then `U` acts trivially. -/
theorem smul_eq_self_of_mem_of_mk_smul_eq {Y : Type*} [MulAction G Y] {U : Subgroup G} [U.Normal]
    [MulAction (G ⧸ U) Y] (hW : ∀ (g : G) (y : Y), (g : G ⧸ U) • y = g • y) {u : G} (hu : u ∈ U)
    (y : Y) : u • y = y := by
  rw [← hW, (QuotientGroup.eq_one_iff u).2 hu, one_smul]

end TauCeti

open MulAction in
/-- Under a surjection whose kernel lies in `H`, the cosets of `H` fixed by `g` and the cosets
of its image fixed by `f g` have equal `Nat.card`. Infinite fixed sets count as zero. -/
theorem Subgroup.natCard_fixedBy_map_of_surjective {G G' : Type*} [Group G] [Group G']
    {H : Subgroup G} {f : G →* G'} (hf : Function.Surjective f) (h : f.ker ≤ H) (g : G) :
    Nat.card (fixedBy (G' ⧸ H.map f) (f g)) = Nat.card (fixedBy (G ⧸ H) g) := by
  let e := TauCeti.QuotientGroup.congrOfSurjectiveOfKerLe f hf h rfl
  have he := TauCeti.apply_smul_of_apply_mk H f e
    (TauCeti.QuotientGroup.congrOfSurjectiveOfKerLe_mk f hf h rfl) g
  symm
  refine Nat.card_congr <| e.subtypeEquiv fun x ↦ ?_
  rw [mem_fixedBy, mem_fixedBy, ← he, Equiv.apply_eq_iff_eq]

/-- Under an additive surjection whose kernel lies in `H`, the cosets of `H` fixed by `g` and
the cosets of its image fixed by `f g` have equal `Nat.card`. Infinite fixed sets count as zero. -/
theorem AddSubgroup.natCard_fixedBy_map_of_surjective {G G' : Type*} [AddGroup G] [AddGroup G']
    {H : AddSubgroup G} {f : G →+ G'} (hf : Function.Surjective f) (h : f.ker ≤ H) (g : G) :
    Nat.card (AddAction.fixedBy (G' ⧸ H.map f) (f g)) = Nat.card (AddAction.fixedBy (G ⧸ H) g) :=
  -- `to_additive` cannot translate the proof because `congrOfSurjectiveOfKerLe` and its
  -- computation on representatives have no additive counterparts. Under `Multiplicative`,
  -- the kernel inclusion and subgroup image are definitionally the same, as are the coset
  -- spaces, their translation actions and hence the `fixedBy` sets.
  Subgroup.natCard_fixedBy_map_of_surjective (H := H.toSubgroup) (f := f.toMultiplicative)
    hf h (Multiplicative.ofAdd g)

attribute [to_additive existing] Subgroup.natCard_fixedBy_map_of_surjective

namespace QuotientGroup

variable {G : Type*} [Group G] {H : Subgroup G}

/-- An element of the normal core of `H`, the kernel of the action of `G` on its left cosets
(`Subgroup.normalCore_eq_ker`), acts trivially on `G ⧸ H`. -/
@[to_additive /-- An element of the normal core of an additive subgroup `H`, the kernel of the
action of `G` on its cosets (`AddSubgroup.normalCore_eq_ker`), acts trivially on `G ⧸ H`. -/]
theorem smul_eq_self_of_mem_normalCore {g : G} (hg : g ∈ H.normalCore) (q : G ⧸ H) :
    g • q = q := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    simpa [QuotientGroup.eq, mul_assoc] using
      H.normalCore_le (H.normalCore_normal.conj_mem _ (inv_mem hg) x⁻¹)

/-- Two elements whose quotient `a * b⁻¹` lies in the normal core of `H` act in the same way on
the left cosets `G ⧸ H`. -/
@[to_additive /-- Two elements whose difference `a + -b` lies in the normal core of an additive
subgroup `H` act in the same way on the cosets `G ⧸ H`. -/]
theorem smul_eq_smul_of_mul_inv_mem_normalCore {a b : G} (hab : a * b⁻¹ ∈ H.normalCore)
    (q : G ⧸ H) : a • q = b • q := by
  rw [← smul_eq_self_of_mem_normalCore hab (b • q), smul_smul, inv_mul_cancel_right]

end QuotientGroup

namespace MonoidHom

section ActionOfSurjective

variable {G H : Type*} [Group G] [Group H] (r : G →* H)

/-- Elements of `G` with the same image under `r` act in the same way when the kernel of `r` acts
trivially. -/
theorem smul_eq_smul_of_map_eq {M : Type*} [MulAction G M]
    (hker : ∀ g : G, r g = 1 → ∀ m : M, g • m = m) {g g' : G} (h : r g = r g') (m : M) :
    g • m = g' • m := by
  rw [← mul_inv_cancel_left g g', mul_smul, hker _ (MonoidHom.mem_ker.mp (r.eq_iff.mp h.symm))]

variable {M : Type*} [AddMonoid M] [DistribMulAction G M]
  (hr : Function.Surjective r) (hker : ∀ g : G, r g = 1 → ∀ m : M, g • m = m)

/-- The action of `H` on `M` through a surjective homomorphism `r : G →* H` whose kernel acts
trivially: `σ` acts as any preimage of `σ` under `r`. -/
noncomputable abbrev distribMulActionOfSurjective : DistribMulAction H M :=
  letI : SMul H M := ⟨fun σ m ↦ Function.surjInv hr σ • m⟩
  hr.distribMulActionLeft r fun g m ↦
    r.smul_eq_smul_of_map_eq hker (Function.surjInv_eq hr (r g)) m

/-- The descended action is characterised by `r g • m = g • m`. -/
theorem smul_distribMulActionOfSurjective (g : G) (m : M) :
    letI := r.distribMulActionOfSurjective hr hker
    r g • m = g • m :=
  r.smul_eq_smul_of_map_eq hker (Function.surjInv_eq hr (r g)) m

end ActionOfSurjective

end MonoidHom

namespace AddMonoidHom

/-- A map `φ : E / L → E' / L'` of orbit spaces induced by an additive map `f : E → E'` forces `f`
to carry `L` into `L'`: for `l ∈ L`, `f l` and `f 0 = 0` have the same image `φ [l] = φ [0]`. -/
theorem apply_mem_of_orbitRelQuotient_mk {E E' : Type*} [AddGroup E] [AddGroup E']
    {L : AddSubgroup E} {L' : AddSubgroup E'} (f : E →+ E')
    (φ : AddAction.orbitRel.Quotient L E → AddAction.orbitRel.Quotient L' E')
    (hφ : ∀ v, φ (_root_.Quotient.mk _ v) = _root_.Quotient.mk (AddAction.orbitRel L' E') (f v))
    {l : E} (hl : l ∈ L) : f l ∈ L' := by
  have h : _root_.Quotient.mk (AddAction.orbitRel L E) l = _root_.Quotient.mk _ 0 :=
    Quotient.sound (AddAction.orbitRel_apply.mpr (AddAction.mem_orbit_iff.mpr ⟨⟨l, hl⟩, by simp⟩))
  obtain ⟨g, hg⟩ := AddAction.mem_orbit_iff.mp (AddAction.orbitRel_apply.mp
    (Quotient.exact ((hφ l).symm.trans ((congrArg φ h).trans (hφ 0)))))
  rw [← hg, map_zero, AddSubgroup.vadd_def, vadd_eq_add, add_zero]
  exact g.property

end AddMonoidHom
