/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Restrict
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.GroupTheory.GroupAction.Quotient.Hom
public import TauCeti.GroupTheory.TwistedConjClasses
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Framing
public import TauCeti.Topology.Covering.BalancedProduct.OrbitDecomposition
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.FixedSubgroup.InnerTwist
import TauCeti.GroupTheory.FixedSubgroup.Orbit.Fiber
import TauCeti.GroupTheory.GroupAction.Orbit.Sigma
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.NumberTheory.HeckeStacks.ADLV.Lang

/-!
# The locus without modification for a disconnected level

Let `σ` be an endomorphism of a group `H`, let `I` be a subgroup of `H` with an endomorphism `τ`
that is the restriction of `σ`, and let `b : H`. The locus without modification is the set of cosets
`gI` with `g⁻¹ * b * σ g ∈ I`, that is, `affineDeligneLusztigPoints σ I b 1`. The `σ`-centralizer
`J` of `b` acts on it by left multiplication. When every element of `I` is a value of the Lang map
on `I`, this action is transitive (`TauCeti.ADLV.isPretransitive_affineDeligneLusztigSubMulAction`).
This file describes the orbits and their stabilizers without that hypothesis.

Write `H¹(τ, I)` and `H¹(σ, H)` for the sets of twisted conjugacy classes.

* The orbits correspond to the classes `β` of `H¹(τ, I)` over the class of `b` in `H¹(σ, H)`. The
  orbit of `gI` corresponds to the class of `g⁻¹ * b * σ g`.
* Let `t = g⁻¹ * b * σ g`. The stabilizer of `gI` in `J`, called the level at `gI`, is isomorphic,
  by conjugation with `g`, to the subgroup of `I` fixed by the inner twist `x ↦ t * σ x * t⁻¹`.
  Another choice of `g` and `t` for the same `β` conjugates the level by an element of `J`.
* Suppose that `J` acts on a space `X` by homeomorphisms and that the locus is discrete, for
  instance because `H ⧸ I` is. Then the balanced product of `X` with the locus is the disjoint
  union, over the classes `β`, of the quotients of `X` by the levels. For nonempty `X` one quotient
  is enough exactly when there is only one class.

## The arithmetic case

Let `G` be a reductive group over `ℚ_p` and `𝒢` a quasi-parahoric integral model of `G`, whose
special fibre may be disconnected. Let `L` be the completion of the maximal unramified extension of
`ℚ_p`. Take `H = G(L)` with its Frobenius `σ`, `I = 𝒢(𝒪_L)` and `b = 1`. Then `J = G(ℚ_p)`, and the
classes `β` form the set `Π_𝒢 = ker (H¹(ℤ_p, 𝒢) → H¹(ℚ_p, G))`. An element `t` of `I` of class `β`
is a cocycle of a `𝒢`-torsor, and the level of `β` is the group `𝒢_β(ℤ_p)` of integral points of the
inner twist of `𝒢` by this torsor, embedded in `G(ℚ_p)` by a trivialization `g` over `ℚ_p`. If `X`
is a space with an action of `G(ℚ_p)`, seen as the infinite level of a tower, then the balanced
product of `X` with `(G(L) ⧸ 𝒢(𝒪_L))^σ` is the disjoint union of the members of the tower at the
levels `𝒢_β(ℤ_p)`.
In [PaRa26] the generic fibre of the integral local Shimura variety of `𝒢` decomposes in this way.
The set `Π_𝒢` is trivial when the special fibre is connected, by Lang's theorem. In general the
classes are computed by the component group of the special fibre and the Kottwitz map.

This file proves the statements about groups and topological spaces only. It does not construct the
local Shimura varieties.

## Main definitions

* `TauCeti.ADLV.LevelClass`: the classes of `H¹(τ, I)` over the class of `b`.
* `TauCeti.ADLV.orbitEquivLevelClass`: the bijection of the orbits on the locus with these classes.
* `TauCeti.ADLV.fixedSubgroupEquivStabilizerPoint`: the level at `gI` as a group of fixed points
  on `I`.
* `TauCeti.ADLV.LevelRepresentatives`: a choice of `g` and `t` for each class, with
  the point `gI` (`point`), its stabilizer (`level`) and the decompositions of the locus
  (`sigmaQuotientLevelEquiv`) and of the balanced product (`balancedProductHomeomorph`).
* `TauCeti.ADLV.orbitEquivComponentClass`: the orbits in terms of a component group of `I`, under
  comparison hypotheses on the classes.

## Main results

* `TauCeti.ADLV.isPretransitive_iff_subsingleton_levelClass`: the action on the locus is
  transitive exactly when there is at most one class.
* `TauCeti.ADLV.map_orbitEquivLevelClass_mk`: the bijection is natural for homomorphisms
  of groups that respect the endomorphisms, the levels and the twisted conjugacy classes of the
  elements `b`.
* `TauCeti.ADLV.LevelRepresentatives.exists_level_eq_conj_smul`: the levels are independent of the
  choices up to conjugation in the `σ`-centralizer of `b`.
* `TauCeti.ADLV.isHomeomorph_orbitRelQuotientStabilizerMap_iff`: for a discrete locus and a nonempty
  space `X` on which the `σ`-centralizer acts by homeomorphisms, the quotient of `X` by one level is
  the whole balanced product exactly when there is only one class.

## References

* [PaRa26] G. Pappas and M. Rapoport, *On integral local Shimura varieties*, J. Inst. Math. Jussieu
  25 (2026), arXiv:2204.02829: §2.4 for quasi-parahoric models, and §3 for the set `Π_𝒢`, the inner
  twists `𝒢_β` and the generic fibre.
* J.-P. Serre, *Galois Cohomology*, I.5.4, for the orbits of the invariants of a group on the
  invariants of a coset space.
-/

public section

open MonoidHom MulAction

namespace TauCeti.ADLV

variable {H : Type*} [Group H] {σ : H →* H} {I : Subgroup H} {τ : I →* I}

/-! ### Classes over the class of `b` -/

/-- The fibre over the class of `b` of the map `H¹(τ, I) → H¹(σ, H)` of twisted conjugacy classes,
where `τ` is the restriction of `σ` to `I`. For `b = 1` this is the kernel of the map of pointed
sets. -/
abbrev LevelClass (hτ : I.subtype.comp τ = σ.comp I.subtype) (b : H) : Type _ :=
  {c : τ.TwistedConjClasses // TwistedConjClasses.map I.subtype hτ c = TwistedConjClasses.mk σ b}

variable (hτ : I.subtype.comp τ = σ.comp I.subtype) {b g : H} {t : I}

/-- The class of `t = g⁻¹ * b * σ g` lies over the class of `b`. -/
theorem map_mk_eq_of_coe_eq (ht : (t : H) = g⁻¹ * b * σ g) :
    TwistedConjClasses.map I.subtype hτ (TwistedConjClasses.mk τ t) =
      TwistedConjClasses.mk σ b :=
  (TwistedConjClasses.map_eq_mk_iff hτ).2 ⟨g, t, (I.subtype_apply t).trans ht, rfl⟩

/-! ### Orbits on the locus without modification -/

/-- The isomorphism `MonoidHom.stabilizerTwistedConjActionEquiv`, with the inner automorphism
written with `MulEquiv.toMonoidHom`. The type of `MulActionHom.innerTwist` contains this form, so
the action on its fixed points is found only for it. The coercion to a homomorphism, which the
other isomorphisms use, is the simp-normal form. -/
private def stabilizerEquivFixedSubgroup (σ : H →* H) (b : H) :
    @stabilizer H H _ σ.twistedConjAction b ≃*
      fixedSubgroup ((MulAut.conj b).toMonoidHom.comp σ) :=
  (σ.stabilizerTwistedConjActionEquiv b).trans <| MulEquiv.subgroupCongr <| by
    rw [MulEquiv.toMonoidHom_eq_coe]

private theorem coe_stabilizerEquivFixedSubgroup_apply
    (j : @stabilizer H H _ σ.twistedConjAction b) :
    (stabilizerEquivFixedSubgroup σ b j : H) = j := by
  rw [stabilizerEquivFixedSubgroup, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    coe_stabilizerTwistedConjActionEquiv_apply]

/-- The map `gI ↦ σ(g)I`, equivariant along `σ`. -/
private def levelMap : H ⧸ I →ₑ[σ] H ⧸ I :=
  I.quotientMapₑ σ (Subgroup.le_comap_of_subtype_comp_eq hτ)

private theorem levelMap_one : levelMap hτ ((1 : H) : H ⧸ I) = ((1 : H) : H ⧸ I) := by
  rw [levelMap, Subgroup.quotientMapₑ_mk, map_one]

private theorem mem_affineDeligneLusztigSubMulAction_one_iff_mem_fixedPoints (q : H ⧸ I) :
    q ∈ affineDeligneLusztigSubMulAction σ I b 1 ↔
      q ∈ ((levelMap hτ).innerTwist b).fixedPoints := by
  rw [mem_affineDeligneLusztigSubMulAction_iff, MulActionHom.mem_fixedPoints,
    MulActionHom.innerTwist_apply, levelMap, coe_quotientMapₑ_eq_cosetMap,
    mem_affineDeligneLusztigPoints_one_iff_smul_cosetMap_eq]

/-- The locus without modification is the set of cosets fixed by `gI ↦ bσ(g)I`. -/
private def equivFixedPoints (b : H) :
    affineDeligneLusztigSubMulAction σ I b 1 ≃ ((levelMap hτ).innerTwist b).fixedPoints :=
  Equiv.subtypeEquivRight (mem_affineDeligneLusztigSubMulAction_one_iff_mem_fixedPoints hτ)

private theorem equivFixedPoints_smul (j : @stabilizer H H _ σ.twistedConjAction b)
    (p : affineDeligneLusztigSubMulAction σ I b 1) :
    equivFixedPoints hτ b (j • p) =
      stabilizerEquivFixedSubgroup σ b j • equivFixedPoints hτ b p := by
  refine Subtype.ext ?_
  -- Both sides are translates of the coset `p`, by `j` and by its image, the same element of `H`.
  simp only [equivFixedPoints, Equiv.subtypeEquivRight_apply, SubMulAction.val_smul,
    Subgroup.smul_def, coe_stabilizerEquivFixedSubgroup_apply]

/-- **The orbits on the locus without modification.** Let `τ` be the restriction of `σ` to `I`. The
orbits of the `σ`-centralizer of `b` on the cosets `gI` with `g⁻¹ * b * σ g ∈ I` correspond to the
classes of `H¹(τ, I)` over the class of `b` in `H¹(σ, H)`. The orbit of `gI` corresponds to the
class of `g⁻¹ * b * σ g`. -/
noncomputable def orbitEquivLevelClass (b : H) :
    orbitRel.Quotient (@stabilizer H H _ σ.twistedConjAction b)
      (affineDeligneLusztigSubMulAction σ I b 1) ≃ LevelClass hτ b :=
  -- `H` acts transitively on `H ⧸ I`, so every orbit of fixed points lies over the orbit of `I`.
  ((MulAction.orbitRelQuotientCongr (stabilizerEquivFixedSubgroup σ b) (equivFixedPoints hτ b)
    (equivFixedPoints_smul hτ)).trans
    (Equiv.subtypeUnivEquiv fun _ ↦ Subsingleton.elim _ _).symm).trans
  (MulActionHom.fixedPointsFiberEquiv (levelMap_one hτ) hτ I.subtype_injective
    (I.range_subtype.trans (stabilizer_quotient I).symm) b)

/-- The bijection sends the orbit of `gI` to the class of `g⁻¹ * b * σ g`. -/
theorem orbitEquivLevelClass_mk {p : affineDeligneLusztigSubMulAction σ I b 1}
    (hp : (p : H ⧸ I) = g) (ht : (t : H) = g⁻¹ * b * σ g) :
    orbitEquivLevelClass hτ b (Quotient.mk'' p) =
      ⟨TwistedConjClasses.mk τ t, map_mk_eq_of_coe_eq hτ ht⟩ := by
  simp only [orbitEquivLevelClass, Equiv.trans_apply, MulAction.orbitRelQuotientCongr_mk]
  -- The remaining equivalences keep the coset `p` and only change the subtype it is read in.
  exact Subtype.ext <| MulActionHom.coe_fixedPointsFiberEquiv_mk (levelMap_one hτ) hτ
    I.subtype_injective (I.range_subtype.trans (stabilizer_quotient I).symm)
    (hp.trans (congrFun QuotientGroup.smul_mk_one_eq_mk g).symm) ((I.subtype_apply t).trans ht)
    (Subsingleton.elim _ _)

/-- The inverse bijection sends the class of `g⁻¹ * b * σ g` to the orbit of `gI`. -/
theorem orbitEquivLevelClass_symm_mk {p : affineDeligneLusztigSubMulAction σ I b 1}
    (hp : (p : H ⧸ I) = g) (ht : (t : H) = g⁻¹ * b * σ g) :
    (orbitEquivLevelClass hτ b).symm ⟨TwistedConjClasses.mk τ t, map_mk_eq_of_coe_eq hτ ht⟩ =
      Quotient.mk'' p := by
  rw [Equiv.symm_apply_eq, orbitEquivLevelClass_mk hτ hp ht]

/-- **Transitivity.** The `σ`-centralizer of `b` acts transitively on the locus without modification
exactly when at most one class of `H¹(τ, I)` lies over the class of `b`. -/
theorem isPretransitive_iff_subsingleton_levelClass :
    IsPretransitive (@stabilizer H H _ σ.twistedConjAction b)
      (affineDeligneLusztigSubMulAction σ I b 1) ↔ Subsingleton (LevelClass hτ b) :=
  (pretransitive_iff_subsingleton_quotient _ _).trans (orbitEquivLevelClass hτ b).subsingleton_congr

/-- If the Lang map `x ↦ x⁻¹ * σ x` sends `I` onto `I`, at most one class of `H¹(τ, I)` lies over
the class of `b`. -/
theorem subsingleton_levelClass_of_surjOn
    (hLang : Set.SurjOn (fun x ↦ x⁻¹ * σ x) (I : Set H) I) (b : H) :
    Subsingleton (LevelClass hτ b) :=
  (isPretransitive_iff_subsingleton_levelClass hτ).1 <|
    isPretransitive_affineDeligneLusztigSubMulAction
      (fun _ ↦ exists_twistedConjugate_eq_one_of_surjOn hLang) b

/-- **Naturality**, together with the change of `b` in its class. Let `f : H → H'` be a
homomorphism that intertwines `σ` with `σ'` and restricts to `f' : I → I'`, and let
`b' = z * f b * (σ' z)⁻¹`. Then `f'` sends the class of the point `gI` for `b` to the class of the
point `z * f(g)I'` for `b'`. For `f = id` and `z = 1` this is the change of level from `I` to a
larger subgroup `I'`. For `f = id` and `I' = I` it is the change of `b` to a `σ`-conjugate. -/
theorem map_orbitEquivLevelClass_mk {H' : Type*} [Group H'] {σ' : H' →* H'} {I' : Subgroup H'}
    {τ' : I' →* I'} (hτ' : I'.subtype.comp τ' = σ'.comp I'.subtype) {f : H →* H'}
    (hf : f.comp σ = σ'.comp f) {f' : I →* I'} (hf' : I'.subtype.comp f' = f.comp I.subtype)
    {b' z : H'} (hb : z * f b * (σ' z)⁻¹ = b') {p : affineDeligneLusztigSubMulAction σ I b 1}
    {p' : affineDeligneLusztigSubMulAction σ' I' b' 1}
    (h : z • I'.quotientMapₑ f (Subgroup.le_comap_of_subtype_comp_eq hf') p = p') :
    TwistedConjClasses.map f' (Subgroup.comp_eq_comp_of_subtype_comp_eq hf hτ hτ' hf' hf')
        (orbitEquivLevelClass hτ b (Quotient.mk'' p)).val =
      (orbitEquivLevelClass hτ' b' (Quotient.mk'' p')).val := by
  simp only [orbitEquivLevelClass, Equiv.trans_apply, MulAction.orbitRelQuotientCongr_mk]
  -- The remaining equivalences keep the cosets and only change the subtype they are read in.
  exact MulActionHom.map_fixedPointsFiberEquiv_mk (levelMap_one hτ) hτ I.subtype_injective
    (I.range_subtype.trans (stabilizer_quotient I).symm) (levelMap_one hτ') hτ'
    I'.subtype_injective (I'.range_subtype.trans (stabilizer_quotient I').symm) hf _ hf'
    (I'.quotientMapₑ f (Subgroup.le_comap_of_subtype_comp_eq hf'))
    (by rw [Subgroup.quotientMapₑ_mk, map_one]) hb h.symm (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)

/-! ### The levels -/

/-- **The level at the point `gI`.** Let `τ` be the restriction of `σ` to `I`, and let
`t = g⁻¹ * b * σ g`. Conjugation by `g` identifies the elements of `I` fixed by the inner twist
`x ↦ t * τ x * t⁻¹` with the stabilizer of `gI` in the `σ`-centralizer of `b`. -/
noncomputable def fixedSubgroupEquivStabilizerPoint {p : affineDeligneLusztigSubMulAction σ I b 1}
    (hp : (p : H ⧸ I) = g) (ht : (t : H) = g⁻¹ * b * σ g) :
    fixedSubgroup ((MulAut.conj t : I →* I).comp τ) ≃*
      stabilizer (@stabilizer H H _ σ.twistedConjAction b) p :=
  (I.subtype.fixedSubgroupEquivStabilizer hτ I.subtype_injective
    (I.range_subtype.trans (stabilizer_quotient I).symm) ((I.subtype_apply t).trans ht)).trans <|
    Subgroup.congrOfMapEq (σ.stabilizerTwistedConjActionEquiv b).symm <| by
    rw [SubMulAction.stabilizer_of_subMul, hp, ← congrFun QuotientGroup.smul_mk_one_eq_mk g]
    ext j
    simp only [Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap, MonoidHom.coe_ofClass,
      MulEquiv.symm_symm, mem_stabilizer_iff, Subgroup.smul_def,
      coe_stabilizerTwistedConjActionEquiv_apply]

/-- The isomorphism conjugates by `g`. -/
@[simp]
theorem coe_fixedSubgroupEquivStabilizerPoint_apply
    {p : affineDeligneLusztigSubMulAction σ I b 1} (hp : (p : H ⧸ I) = g)
    (ht : (t : H) = g⁻¹ * b * σ g) (x : fixedSubgroup ((MulAut.conj t : I →* I).comp τ)) :
    ((fixedSubgroupEquivStabilizerPoint hτ hp ht x : @stabilizer H H _ σ.twistedConjAction b) : H) =
      g * (x : I) * g⁻¹ := by
  rw [fixedSubgroupEquivStabilizerPoint, MulEquiv.trans_apply, Subgroup.coe_congrOfMapEq_apply,
    coe_stabilizerTwistedConjActionEquiv_symm_apply,
    MonoidHom.coe_fixedSubgroupEquivStabilizer_apply, Subgroup.subtype_apply]

/-- The inverse isomorphism conjugates by `g⁻¹`. -/
@[simp]
theorem coe_fixedSubgroupEquivStabilizerPoint_symm_apply
    {p : affineDeligneLusztigSubMulAction σ I b 1} (hp : (p : H ⧸ I) = g)
    (ht : (t : H) = g⁻¹ * b * σ g)
    (j : stabilizer (@stabilizer H H _ σ.twistedConjAction b) p) :
    (((fixedSubgroupEquivStabilizerPoint hτ hp ht).symm j : I) : H) =
      g⁻¹ * (j : @stabilizer H H _ σ.twistedConjAction b) * g := by
  rw [fixedSubgroupEquivStabilizerPoint, MulEquiv.symm_trans_apply, ← I.subtype_apply,
    MonoidHom.map_fixedSubgroupEquivStabilizer_symm_apply, Subgroup.coe_congrOfMapEq_symm_apply,
    MulEquiv.symm_symm, coe_stabilizerTwistedConjActionEquiv_apply]

/-! ### The decomposition over the classes -/

/-- A choice, for each class `β` of `H¹(τ, I)` over the class of `b`, of a representative
`twist β : I` and of an element `frame β` of `H` with `twist β = (frame β)⁻¹ * b * σ (frame β)`. For
`b = 1` the element `twist β` is a cocycle of class `β`, and `frame β` trivializes it over `H`. -/
structure LevelRepresentatives (b : H) where
  /-- An element of `H` whose twisted conjugation takes `b` to the representative of `β`. -/
  frame : LevelClass hτ b → H
  /-- The representative of `β` in `I`. -/
  twist : LevelClass hτ b → I
  coe_twist (β : LevelClass hτ b) : (twist β : H) = (frame β)⁻¹ * b * σ (frame β)
  mk_twist (β : LevelClass hτ b) : TwistedConjClasses.mk τ (twist β) = β

attribute [simp] LevelRepresentatives.coe_twist LevelRepresentatives.mk_twist

instance : Nonempty (LevelRepresentatives hτ b) := by
  choose g t ht hβ using fun β : LevelClass hτ b ↦
    (TwistedConjClasses.map_eq_mk_iff hτ).1 β.property
  exact ⟨g, t, ht, hβ⟩

namespace LevelRepresentatives

variable {hτ} (r : LevelRepresentatives hτ b)

/-- The point `gI` of the locus without modification, for `g` the chosen element `frame β`. -/
def point (β : LevelClass hτ b) : affineDeligneLusztigSubMulAction σ I b 1 :=
  ⟨(r.frame β : H ⧸ I), (mem_affineDeligneLusztigSubMulAction_iff ..).2 <|
    (mk_mem_affineDeligneLusztigPoints_one_iff (I := I)
      fun _ hx ↦ Subgroup.le_comap_of_subtype_comp_eq hτ hx).2 <| by
      rw [twistedConjugate_apply, ← r.coe_twist β]
      exact (r.twist β).property⟩

@[simp]
theorem coe_point (β : LevelClass hτ b) : (r.point β : H ⧸ I) = r.frame β :=
  (rfl)

/-- The orbit of the point of `β` corresponds to `β`. -/
@[simp]
theorem orbitEquivLevelClass_point (β : LevelClass hτ b) :
    orbitEquivLevelClass hτ b (Quotient.mk'' (r.point β)) = β :=
  (orbitEquivLevelClass_mk hτ (r.coe_point β) (r.coe_twist β)).trans (Subtype.ext (r.mk_twist β))

/-- The chosen points contain exactly one point of each orbit. -/
theorem bijective_mk_point :
    Function.Bijective fun β ↦ (Quotient.mk'' (r.point β) :
      orbitRel.Quotient (@stabilizer H H _ σ.twistedConjAction b)
        (affineDeligneLusztigSubMulAction σ I b 1)) := by
  rw [funext fun β ↦ (Equiv.eq_symm_apply _).2 (r.orbitEquivLevelClass_point β)]
  exact (orbitEquivLevelClass hτ b).symm.bijective

/-- The level attached to `β`: the stabilizer of the chosen point. -/
abbrev level (β : LevelClass hτ b) : Subgroup (@stabilizer H H _ σ.twistedConjAction b) :=
  stabilizer _ (r.point β)

/-- The level of `β` consists of the `j` with `(frame β)⁻¹ * j * frame β ∈ I`. -/
theorem mem_level_iff {β : LevelClass hτ b} {j : @stabilizer H H _ σ.twistedConjAction b} :
    j ∈ r.level β ↔ (r.frame β)⁻¹ * j * r.frame β ∈ I :=
  mem_stabilizer_iff_of_coe_eq (r.coe_point β)

/-- Conjugation by `frame β` identifies the elements of `I` fixed by the inner twist of `τ` by the
representative `twist β` with the level of `β`. -/
noncomputable def levelEquiv (β : LevelClass hτ b) :
    fixedSubgroup ((MulAut.conj (r.twist β) : I →* I).comp τ) ≃* r.level β :=
  fixedSubgroupEquivStabilizerPoint hτ (r.coe_point β) (r.coe_twist β)

open scoped Pointwise in
/-- **Independence of the choices.** For two choices of representatives, the levels attached to `β`
are conjugate in the `σ`-centralizer of `b`. -/
theorem exists_level_eq_conj_smul (r' : LevelRepresentatives hτ b) (β : LevelClass hτ b) :
    ∃ j : @stabilizer H H _ σ.twistedConjAction b, r'.level β = MulAut.conj j • r.level β := by
  have h : (Quotient.mk'' (r'.point β) : orbitRel.Quotient _ _) = Quotient.mk'' (r.point β) :=
    (orbitEquivLevelClass hτ b).injective <| by simp only [orbitEquivLevelClass_point]
  obtain ⟨j, hj⟩ := orbitRel_apply.1 (Quotient.exact h)
  exact ⟨j, by rw [level, ← hj, conj_smul_stabilizer]⟩

/-- The isomorphism conjugates by `frame β`. -/
@[simp]
theorem coe_levelEquiv_apply (β : LevelClass hτ b)
    (x : fixedSubgroup ((MulAut.conj (r.twist β) : I →* I).comp τ)) :
    ((r.levelEquiv β x : @stabilizer H H _ σ.twistedConjAction b) : H) =
      r.frame β * (x : I) * (r.frame β)⁻¹ :=
  coe_fixedSubgroupEquivStabilizerPoint_apply ..

/-- The inverse isomorphism conjugates by `(frame β)⁻¹`. -/
@[simp]
theorem coe_levelEquiv_symm_apply (β : LevelClass hτ b) (j : r.level β) :
    (((r.levelEquiv β).symm j : I) : H) =
      (r.frame β)⁻¹ * (j : @stabilizer H H _ σ.twistedConjAction b) * r.frame β :=
  coe_fixedSubgroupEquivStabilizerPoint_symm_apply ..

/-- **The locus without modification as a set with an action.** It is the disjoint union, over the
classes `β` of `H¹(τ, I)` over the class of `b`, of the coset spaces of the levels of `β` in the
`σ`-centralizer of `b`. -/
noncomputable def sigmaQuotientLevelEquiv :
    (Σ β, (@stabilizer H H _ σ.twistedConjAction b) ⧸ r.level β) ≃
      affineDeligneLusztigSubMulAction σ I b 1 :=
  MulAction.sigmaQuotientStabilizerEquiv _ r.bijective_mk_point

/-- The bijection sends the coset of `j` in the summand of `β` to the translate by `j` of the point
of `β`. -/
@[simp]
theorem sigmaQuotientLevelEquiv_mk (β : LevelClass hτ b)
    (j : @stabilizer H H _ σ.twistedConjAction b) :
    r.sigmaQuotientLevelEquiv ⟨β, (j : _ ⧸ r.level β)⟩ = j • r.point β :=
  MulAction.sigmaQuotientStabilizerEquiv_mk _ r.bijective_mk_point β j

/-- The inverse bijection sends the translate by `j` of the point of `β` to the coset of `j` in the
summand of `β`. -/
@[simp]
theorem sigmaQuotientLevelEquiv_symm_smul_point (β : LevelClass hτ b)
    (j : @stabilizer H H _ σ.twistedConjAction b) :
    r.sigmaQuotientLevelEquiv.symm (j • r.point β) = ⟨β, (j : _ ⧸ r.level β)⟩ :=
  MulAction.sigmaQuotientStabilizerEquiv_symm_smul _ r.bijective_mk_point β j

/-- The bijection commutes with the `σ`-centralizer of `b`. -/
theorem sigmaQuotientLevelEquiv_smul (j : @stabilizer H H _ σ.twistedConjAction b)
    (z : Σ β, (@stabilizer H H _ σ.twistedConjAction b) ⧸ r.level β) :
    r.sigmaQuotientLevelEquiv (j • z) = j • r.sigmaQuotientLevelEquiv z :=
  MulAction.sigmaQuotientStabilizerEquiv_smul _ r.bijective_mk_point j z

end LevelRepresentatives

/-! ### The decomposition of a tower -/

section Topology

variable {X : Type*} [TopologicalSpace X] [MulAction (@stabilizer H H _ σ.twistedConjAction b) X]
  [ContinuousConstSMul (@stabilizer H H _ σ.twistedConjAction b) X]
  [TopologicalSpace H] [DiscreteTopology (affineDeligneLusztigSubMulAction σ I b 1)]

variable (X) {hτ} in
/-- **The decomposition of a tower over the classes of the level.** Let the `σ`-centralizer `J` of
`b` act on `X` by homeomorphisms, and let the locus without modification be discrete, for instance
because `H ⧸ I` is. The balanced product of `X` with the locus is the disjoint union, over the
classes `β` of `H¹(τ, I)` over the class of `b`, of the quotients of `X` by the levels of `β`. -/
noncomputable def LevelRepresentatives.balancedProductHomeomorph
    (r : LevelRepresentatives hτ b) :
    (Σ β, orbitRel.Quotient (r.level β) X) ≃ₜ
      BalancedProduct (@stabilizer H H _ σ.twistedConjAction b) X
        (affineDeligneLusztigSubMulAction σ I b 1) :=
  BalancedProduct.stabilizerHomeomorph r.point r.bijective_mk_point

variable {hτ} in
/-- On the summand of `β` the homeomorphism is the map that attaches the point of `β`. -/
theorem LevelRepresentatives.balancedProductHomeomorph_apply (r : LevelRepresentatives hτ b)
    (β : LevelClass hτ b) (x : orbitRel.Quotient (r.level β) X) :
    r.balancedProductHomeomorph X ⟨β, x⟩ =
      MulAction.orbitRelQuotientStabilizerMap (r.point β) x :=
  BalancedProduct.stabilizerHomeomorph_apply r.point r.bijective_mk_point β x

variable {hτ} in
/-- The homeomorphism attaches the point of `β` to the points of the summand of `β`. -/
@[simp]
theorem LevelRepresentatives.balancedProductHomeomorph_mk (r : LevelRepresentatives hτ b)
    (β : LevelClass hτ b) (x : X) :
    r.balancedProductHomeomorph X ⟨β, Quotient.mk _ x⟩ = BalancedProduct.mk _ x (r.point β) :=
  BalancedProduct.stabilizerHomeomorph_mk r.point r.bijective_mk_point β x

variable {hτ} in
/-- The inverse homeomorphism sends the class of `x` with the point of `β` to the class of `x` in
the summand of `β`. -/
@[simp]
theorem LevelRepresentatives.balancedProductHomeomorph_symm_mk (r : LevelRepresentatives hτ b)
    (β : LevelClass hτ b) (x : X) :
    (r.balancedProductHomeomorph X).symm (BalancedProduct.mk _ x (r.point β)) =
      ⟨β, Quotient.mk _ x⟩ :=
  BalancedProduct.stabilizerHomeomorph_symm_mk r.point r.bijective_mk_point β x

/-- **When one level is enough.** Let the `σ`-centralizer of `b` act on the nonempty space `X` by
homeomorphisms, and let the locus without modification be discrete. The quotient of `X` by the
stabilizer of one point of the locus is the whole balanced product exactly when only one class of
`H¹(τ, I)` lies over the class of `b`. -/
theorem isHomeomorph_orbitRelQuotientStabilizerMap_iff [Nonempty X]
    (p : affineDeligneLusztigSubMulAction σ I b 1) :
    IsHomeomorph (MulAction.orbitRelQuotientStabilizerMap
      (G := @stabilizer H H _ σ.twistedConjAction b) (X := X) p) ↔
      Subsingleton (LevelClass hτ b) :=
  (BalancedProduct.isHomeomorph_orbitRelQuotientStabilizerMap_iff p).trans
    (isPretransitive_iff_subsingleton_levelClass hτ)

end Topology

/-! ### Component groups -/

section ComponentGroup

variable {C Ω : Type*} [Group C] [Group Ω] {σC : C →* C} {σΩ : Ω →* Ω} {ρ : I →* C} {κ : H →* Ω}
  {ι : C →* Ω}

/-- **The orbits and the component group of the level.** Let `ρ : I → C`, `κ : H → Ω` and
`ι : C → Ω` be homomorphisms that intertwine the endomorphisms `τ`, `σ`, `σC` and `σΩ` of `I`, `H`,
`C` and `Ω`, and let `ι ∘ ρ` be the restriction of `κ` to `I`. Suppose that `ρ` induces a bijection
on twisted conjugacy classes, and that an element of `I` is `σ`-conjugate to `b` as soon as its
image under `κ` is `σΩ`-conjugate to `κ b`. Then the orbits on the locus without modification
correspond to the classes of `H¹(σC, C)` over the class of `κ b` in `H¹(σΩ, Ω)`. -/
noncomputable def orbitEquivComponentClass (hρ : ρ.comp τ = σC.comp ρ)
    (hbij : Function.Bijective (TwistedConjClasses.map ρ hρ))
    (hκ : κ.comp σ = σΩ.comp κ) (hι : ι.comp σC = σΩ.comp ι) (hικ : ι.comp ρ = κ.comp I.subtype)
    (hb : ∀ t : I, TwistedConjClasses.mk σΩ (κ t) = TwistedConjClasses.mk σΩ (κ b) →
      TwistedConjClasses.mk σ (t : H) = TwistedConjClasses.mk σ b) :
    orbitRel.Quotient (@stabilizer H H _ σ.twistedConjAction b)
      (affineDeligneLusztigSubMulAction σ I b 1) ≃
      {c : σC.TwistedConjClasses //
        TwistedConjClasses.map ι hι c = TwistedConjClasses.mk σΩ (κ b)} :=
  (orbitEquivLevelClass hτ b).trans <|
    TwistedConjClasses.mapFiberEquiv hτ hι hρ hbij hκ hικ fun t ↦ by
      simpa only [Subgroup.subtype_apply] using hb t

/-- The bijection is `orbitEquivLevelClass` followed by the map on classes induced by `ρ`. -/
@[simp]
theorem coe_orbitEquivComponentClass (hρ : ρ.comp τ = σC.comp ρ)
    (hbij : Function.Bijective (TwistedConjClasses.map ρ hρ))
    (hκ : κ.comp σ = σΩ.comp κ) (hι : ι.comp σC = σΩ.comp ι) (hικ : ι.comp ρ = κ.comp I.subtype)
    (hb : ∀ t : I, TwistedConjClasses.mk σΩ (κ t) = TwistedConjClasses.mk σΩ (κ b) →
      TwistedConjClasses.mk σ (t : H) = TwistedConjClasses.mk σ b)
    (q : orbitRel.Quotient (@stabilizer H H _ σ.twistedConjAction b)
      (affineDeligneLusztigSubMulAction σ I b 1)) :
    (orbitEquivComponentClass hτ hρ hbij hκ hι hικ hb q).val =
      TwistedConjClasses.map ρ hρ (orbitEquivLevelClass hτ b q).val := by
  rw [orbitEquivComponentClass, Equiv.trans_apply, TwistedConjClasses.coe_mapFiberEquiv]

/-- The bijection sends the orbit of `gI` to the class of `ρ (g⁻¹ * b * σ g)`. -/
theorem coe_orbitEquivComponentClass_mk (hρ : ρ.comp τ = σC.comp ρ)
    (hbij : Function.Bijective (TwistedConjClasses.map ρ hρ))
    (hκ : κ.comp σ = σΩ.comp κ) (hι : ι.comp σC = σΩ.comp ι) (hικ : ι.comp ρ = κ.comp I.subtype)
    (hb : ∀ t : I, TwistedConjClasses.mk σΩ (κ t) = TwistedConjClasses.mk σΩ (κ b) →
      TwistedConjClasses.mk σ (t : H) = TwistedConjClasses.mk σ b)
    {p : affineDeligneLusztigSubMulAction σ I b 1} (hp : (p : H ⧸ I) = g)
    (ht : (t : H) = g⁻¹ * b * σ g) :
    (orbitEquivComponentClass hτ hρ hbij hκ hι hικ hb (Quotient.mk'' p)).val =
      TwistedConjClasses.mk σC (ρ t) := by
  rw [coe_orbitEquivComponentClass, orbitEquivLevelClass_mk hτ hp ht, TwistedConjClasses.map_mk]

/-- The inverse bijection sends the class of `ρ (g⁻¹ * b * σ g)` to the orbit of `gI`. -/
theorem orbitEquivComponentClass_symm_mk (hρ : ρ.comp τ = σC.comp ρ)
    (hbij : Function.Bijective (TwistedConjClasses.map ρ hρ))
    (hκ : κ.comp σ = σΩ.comp κ) (hι : ι.comp σC = σΩ.comp ι) (hικ : ι.comp ρ = κ.comp I.subtype)
    (hb : ∀ t : I, TwistedConjClasses.mk σΩ (κ t) = TwistedConjClasses.mk σΩ (κ b) →
      TwistedConjClasses.mk σ (t : H) = TwistedConjClasses.mk σ b)
    {p : affineDeligneLusztigSubMulAction σ I b 1} (hp : (p : H ⧸ I) = g)
    (ht : (t : H) = g⁻¹ * b * σ g) :
    (orbitEquivComponentClass hτ hρ hbij hκ hι hικ hb).symm
        ⟨TwistedConjClasses.mk σC (ρ t),
          coe_orbitEquivComponentClass_mk hτ hρ hbij hκ hι hικ hb hp ht ▸
            (orbitEquivComponentClass hτ hρ hbij hκ hι hικ hb (Quotient.mk'' p)).property⟩ =
      Quotient.mk'' p :=
  (Equiv.symm_apply_eq _).2 <| Subtype.ext
    (coe_orbitEquivComponentClass_mk hτ hρ hbij hκ hι hικ hb hp ht).symm

end ComponentGroup

end TauCeti.ADLV
