/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import TauCeti.Algebra.Group.Hom.TwistedNorm
public import TauCeti.GroupTheory.FixedSubgroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic.Group

/-!
# Shintani norm classes

A Lang lift `x` of `δ`, with `x⁻¹ * F x = δ`, gives the norm representative
`F^d x * x⁻¹` when `δ` is fixed by `F^d`. The resulting conjugacy class in the fixed subgroup
of `F` depends only on the twisted conjugacy class of `δ`. Surjectivity of the two Lang maps
makes this a bijection. Conjugation by the Lang lift identifies the twisted stabilizer with the
ordinary centralizer, giving the norm fiber count by orbit–stabilizer. These are the group-theoretic
steps in Shintani descent, before identifying the fixed subgroups with groups of rational points.

The construction uses the Lang-lift description of the norm from T. Shintani,
*Two remarks on irreducible characters of finite general linear groups*, J. Math. Soc. Japan
28 (1976), 396–414.
-/

public section

namespace TauCeti

open MonoidHom

variable {G : Type*} [Group G] (F : Monoid.End G) (d : ℕ)

local notation "F^[" n "]" => ((F ^ n : Monoid.End G) : G →* G)
local notation "G₁" => fixedSubgroup F
local notation "Gₙ" => fixedSubgroup (F^[d])

private theorem commute_shintani (a : G) : F (F^[d] a) = F^[d] (F a) :=
  DFunLike.congr_fun (Commute.self_pow F d).eq a

/-- The twisted action on the `F^d`-fixed subgroup, read in the ambient group. -/
theorem coe_fixedSubgroupPowEnd_twistedConjAction_smul (y δ : Gₙ) :
    letI := (fixedSubgroupPowEnd F d).twistedConjAction.toSMul
    (↑(y • δ) : G) = (y : G) * δ * (F y)⁻¹ := by
  simp only [twistedConjAction_smul, Subgroup.coe_mul, Subgroup.coe_inv,
    coe_fixedSubgroupPowEnd_apply]

/-- Membership in the twisted stabilizer of `δ` is the fixedness equation for the twisted action. -/
theorem mem_stabilizer_fixedSubgroupPowEnd_twistedConjAction_iff (y δ : Gₙ) :
    y ∈ @MulAction.stabilizer Gₙ Gₙ _ (fixedSubgroupPowEnd F d).twistedConjAction δ ↔
      (y : G) * δ * (F y)⁻¹ = δ := by
  let : MulAction Gₙ Gₙ := (fixedSubgroupPowEnd F d).twistedConjAction
  rw [MulAction.mem_stabilizer_iff, ← Subtype.coe_inj,
    coe_fixedSubgroupPowEnd_twistedConjAction_smul]

/-- The twisted stabilizer can also be described using the action of `y⁻¹`. -/
theorem mem_stabilizer_fixedSubgroupPowEnd_twistedConjAction_iff_inv (y δ : Gₙ) :
    y ∈ @MulAction.stabilizer Gₙ Gₙ _ (fixedSubgroupPowEnd F d).twistedConjAction δ ↔
      (y : G)⁻¹ * δ * F y = δ := by
  simpa only [Subgroup.inv_mem_iff, Subgroup.coe_inv, map_inv, inv_inv] using
    mem_stabilizer_fixedSubgroupPowEnd_twistedConjAction_iff F d y⁻¹ δ

/-- Twisted conjugacy classes of the `F^d`-fixed subgroup, under the action twisted by `F`. -/
abbrev FixedSubgroupPowTwistedConjClasses :=
  @MulAction.orbitRel.Quotient Gₙ Gₙ _ (fixedSubgroupPowEnd F d).twistedConjAction

/-- Equality of twisted classes means conjugacy by `y⁻¹ * δ * F y` inside the fixed subgroup. -/
theorem fixedSubgroupPowTwistedConjClasses_mk_eq_mk_iff {a b : Gₙ} :
    (⟦a⟧ : FixedSubgroupPowTwistedConjClasses F d) = ⟦b⟧ ↔
      ∃ y : Gₙ, (y : G)⁻¹ * a * F y = b := by
  let A := (fixedSubgroupPowEnd F d).twistedConjAction
  refine ⟨fun h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := (@MulAction.mem_orbit_iff Gₙ Gₙ A.toSMul a b).mp (Quotient.exact h.symm)
    have he := (coe_fixedSubgroupPowEnd_twistedConjAction_smul F d y a).symm.trans
      (congrArg ((↑) : Gₙ → G) hy)
    exact ⟨y⁻¹, by simpa only [Subgroup.coe_inv, inv_inv, map_inv] using he⟩
  · refine (Quotient.sound (s := @MulAction.orbitRel Gₙ Gₙ _ A) ⟨y⁻¹, Subtype.ext ?_⟩).symm
    simpa only [coe_fixedSubgroupPowEnd_twistedConjAction_smul, Subgroup.coe_inv, map_inv,
      inv_inv] using hy

/-- The ordinary representative obtained from a Lang lift of a point fixed by `F^d`. -/
def shintaniNormRep (δ : Gₙ) (x : G) (hx : x⁻¹ * F x = δ) : G₁ := by
  refine ⟨F^[d] x * x⁻¹, mem_fixedSubgroup.mpr ?_⟩
  have hFx : F x = x * δ := by rw [← hx]; group
  have hδ : F^[d] (δ : G) = δ := δ.property
  -- The rewrites through `MonoidHom` applications fold `Monoid.End`.
  erw [map_mul F, map_inv F, commute_shintani, hFx, map_mul F^[d], hδ]
  group

/-- The representative is the right Lang defect of the same lift, for `F^d`. -/
@[simp] theorem coe_shintaniNormRep (δ : Gₙ) (x : G) (hx : x⁻¹ * F x = δ) :
    (shintaniNormRep F d δ x hx : G) = F^[d] x * x⁻¹ := (rfl)

/-- In the ambient group the ordered norm product is conjugate to the Shintani representative.
No assertion about conjugacy over the smaller fixed subgroup is needed for this formula. -/
theorem isConj_twistedNorm_shintaniNormRep (δ : Gₙ) (x : G) (hx : x⁻¹ * F x = δ) :
    IsConj (F.twistedNorm d δ) (shintaniNormRep F d δ x hx : G) := by
  refine isConj_iff.mpr ⟨x, ?_⟩
  erw [coe_shintaniNormRep, ← hx, F.twistedNorm_inv_mul_apply, Monoid.End.coe_pow]
  group
  rfl

/-- For any two Lang lifts, their ordinary representatives are conjugate in `G^F` exactly
when the original points are twisted conjugate in `G^(F^d)`. -/
theorem isConj_shintaniNormRep_iff {a b : Gₙ} {x z : G}
    (hx : x⁻¹ * F x = a) (hz : z⁻¹ * F z = b) :
    IsConj (shintaniNormRep F d a x hx) (shintaniNormRep F d b z hz) ↔
      (⟦a⟧ : FixedSubgroupPowTwistedConjClasses F d) = ⟦b⟧ := by
  rw [isConj_iff, fixedSubgroupPowTwistedConjClasses_mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩
    have h := congrArg Subtype.val hc
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_shintaniNormRep] at h
    have hDz : F^[d] z = c * (F^[d] x * x⁻¹) * (c : G)⁻¹ * z := by
      rw [h]; group
    have hcD : F^[d] (c : G) = c := fixedSubgroup_le_fixedSubgroup_pow F d c.property
    have hcF : F (c : G) = c := c.property
    let y : Gₙ := ⟨x⁻¹ * (c : G)⁻¹ * z, mem_fixedSubgroup.mpr (by
      erw [map_mul F^[d], map_mul F^[d], map_inv F^[d], map_inv F^[d], hcD, hDz]
      group)⟩
    refine ⟨y, ?_⟩
    dsimp only [y]
    erw [← hx, ← hz, map_mul F, map_mul F, map_inv F, map_inv F, hcF]
    group
  · rintro ⟨y, hy⟩
    have hFz : F z = z * ((y : G)⁻¹ * (x⁻¹ * F x) * F y) := by
      rw [hx, hy, ← hz]
      group
    let c : G₁ := ⟨z * (y : G)⁻¹ * x⁻¹, mem_fixedSubgroup.mpr (by
      erw [map_mul F, map_mul F, map_inv F, map_inv F, hFz]
      group)⟩
    refine ⟨c, Subtype.ext ?_⟩
    have hyD : F^[d] (y : G) = y := y.property
    have hcD : F^[d] (c : G) = c := fixedSubgroup_le_fixedSubgroup_pow F d c.property
    have hz' : z = (c : G) * x * y := by simp only [c]; group
    have hDz : F^[d] z = (c : G) * F^[d] x * y := by
      conv_lhs => rw [hz']
      simp only [map_mul F^[d], hcD, hyD]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_shintaniNormRep, hDz, c]
    group

-- The two fixedness conditions become the stabilizer and centralizer equations under transport.
private theorem shintani_conj_fixed_iff {δ : Gₙ} {x : G} (hx : x⁻¹ * F x = δ) (y : G) :
    F (x * y * x⁻¹) = x * y * x⁻¹ ↔ y * δ * (F y)⁻¹ = δ := by
  have hFx : F x = x * δ := by rw [← hx]; group
  rw [map_mul, map_mul, map_inv, hFx]
  constructor
  · intro h
    calc
      y * δ * (F y)⁻¹ = x⁻¹ * (x * y * x⁻¹) * (x * δ) * (F y)⁻¹ := by group
      _ = δ := by rw [← h]; group
  · intro h
    calc
      x * δ * F y * (x * δ)⁻¹ = x * (δ * F y) * (x * δ)⁻¹ := by group
      _ = x * y * x⁻¹ := by nth_rw 1 [← h]; group

private theorem shintani_conj_pow_fixed_iff {δ : Gₙ} {x : G} (hx : x⁻¹ * F x = δ) (y : G)
    (h : F^[d] (x * y * x⁻¹) = x * y * x⁻¹) :
    F^[d] y = y ↔ Commute (x * y * x⁻¹) (shintaniNormRep F d δ x hx : G) := by
  rw [map_mul F^[d], map_mul F^[d], map_inv F^[d]] at h
  rw [commute_iff_eq, coe_shintaniNormRep]
  constructor
  · intro hy
    rw [hy] at h
    calc
      (x * y * x⁻¹) * (F^[d] x * x⁻¹) =
          (F^[d] x * y * (F^[d] x)⁻¹) * (F^[d] x * x⁻¹) := by rw [h]
      _ = (F^[d] x * x⁻¹) * (x * y * x⁻¹) := by group
  · intro hy
    calc
      F^[d] y = (F^[d] x)⁻¹ * (x * y * x⁻¹) * F^[d] x := by rw [← h]; group
      _ = y := by
        calc
          (F^[d] x)⁻¹ * (x * y * x⁻¹) * F^[d] x =
              (F^[d] x)⁻¹ * ((x * y * x⁻¹) * (F^[d] x * x⁻¹)) * x := by group
          _ = y := by rw [hy]; group

/-- Conjugation by a Lang lift identifies the twisted stabilizer with the centralizer of its
Shintani norm representative in the ordinary fixed subgroup. -/
noncomputable def shintaniStabilizerEquivCentralizer {δ : Gₙ} {x : G} (hx : x⁻¹ * F x = δ) :
    @MulAction.stabilizer Gₙ Gₙ _ (fixedSubgroupPowEnd F d).twistedConjAction δ ≃*
      Subgroup.centralizer ({shintaniNormRep F d δ x hx} : Set G₁) := by
  let S := @MulAction.stabilizer Gₙ Gₙ _ (fixedSubgroupPowEnd F d).twistedConjAction δ
  let C := Subgroup.centralizer ({shintaniNormRep F d δ x hx} : Set G₁)
  have hstab (y : Gₙ) := mem_stabilizer_fixedSubgroupPowEnd_twistedConjAction_iff F d y δ
  have hcent (u : G₁) : u ∈ C ↔ Commute (u : G) (shintaniNormRep F d δ x hx : G) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact ⟨fun h ↦ (congrArg ((↑) : G₁ → G) h), fun h ↦ Subtype.ext h.eq⟩
  refine MulEquiv.ofBijective ({
    toFun := fun y ↦ ?_
    map_one' := ?_
    map_mul' := ?_ } : S →* C) ?_
  · let y' : Gₙ := y
    have hu := (shintani_conj_fixed_iff F d hx (y' : G)).mpr ((hstab y').mp y.property)
    refine ⟨⟨x * (y' : G) * x⁻¹, hu⟩, (hcent _).mpr ?_⟩
    exact (shintani_conj_pow_fixed_iff F d hx _ (fixedSubgroup_le_fixedSubgroup_pow F d hu)).mp
      y'.property
  · exact Subtype.ext (Subtype.ext (by simp))
  · intro a b
    exact Subtype.ext (Subtype.ext (by simp [mul_assoc]))
  · constructor
    · intro a b hab
      apply Subtype.ext (Subtype.ext (conj_injective (x := x) ?_))
      exact congrArg (fun u : C ↦ ((u : G₁) : G)) hab
    · intro u
      let y := x⁻¹ * ((u : G₁) : G) * x
      have hconj : x * y * x⁻¹ = ((u : G₁) : G) := by dsimp [y]; group
      have hu : F (x * y * x⁻¹) = x * y * x⁻¹ := hconj.symm ▸ (u : G₁).property
      have huD := fixedSubgroup_le_fixedSubgroup_pow F d hu
      have hyD := (shintani_conj_pow_fixed_iff F d hx y huD).mpr
        (hconj ▸ (hcent u).mp u.property)
      let y' : Gₙ := ⟨y, hyD⟩
      exact ⟨⟨y', (hstab _).mpr ((shintani_conj_fixed_iff F d hx y).mp hu)⟩,
        Subtype.ext (Subtype.ext hconj)⟩

/-- The stabilizer-to-centralizer equivalence acts by conjugation in the ambient group. -/
@[simp] theorem coe_shintaniStabilizerEquivCentralizer_apply {δ : Gₙ} {x : G}
    (hx : x⁻¹ * F x = δ)
    (y : @MulAction.stabilizer Gₙ Gₙ _ (fixedSubgroupPowEnd F d).twistedConjAction δ) :
    ((shintaniStabilizerEquivCentralizer F d hx y : G₁) : G) = x * (y : Gₙ) * x⁻¹ := (rfl)

/-- The inverse stabilizer equivalence conjugates by the inverse Lang lift. -/
@[simp] theorem coe_shintaniStabilizerEquivCentralizer_symm_apply {δ : Gₙ} {x : G}
    (hx : x⁻¹ * F x = δ) (u : Subgroup.centralizer ({shintaniNormRep F d δ x hx} : Set G₁)) :
    (((shintaniStabilizerEquivCentralizer F d hx).symm u : Gₙ) : G) =
      x⁻¹ * ((u : G₁) : G) * x := by
  have h := congrArg (fun v : Subgroup.centralizer ({shintaniNormRep F d δ x hx} : Set G₁) ↦
    ((v : G₁) : G)) ((shintaniStabilizerEquivCentralizer F d hx).apply_symm_apply u)
  rw [coe_shintaniStabilizerEquivCentralizer_apply] at h
  rw [← h]
  group

section Equivalence

variable (hF : Function.Surjective (commutatorMap F))

include hF in
private theorem exists_leftLangLift (δ : Gₙ) : ∃ x : G, x⁻¹ * F x = δ := by
  obtain ⟨x, hx⟩ := hF (δ : G)
  exact ⟨x⁻¹, by simpa [div_eq_mul_inv] using hx⟩

private noncomputable def shintaniClassOf (δ : Gₙ) : ConjClasses G₁ :=
  ConjClasses.mk (shintaniNormRep F d δ (exists_leftLangLift F d hF δ).choose
    (exists_leftLangLift F d hF δ).choose_spec)

private theorem shintaniClassOf_eq {δ : Gₙ} {x : G} (hx : x⁻¹ * F x = δ) :
    shintaniClassOf F d hF δ = ConjClasses.mk (shintaniNormRep F d δ x hx) :=
  ConjClasses.mk_eq_mk_iff_isConj.mpr <|
    (isConj_shintaniNormRep_iff F d _ hx).mpr rfl

private theorem exists_shintaniNormRep_eq (hFd : Function.Surjective (commutatorMap F^[d]))
    (γ : G₁) : ∃ (δ : Gₙ) (x : G) (hx : x⁻¹ * F x = δ), shintaniNormRep F d δ x hx = γ := by
  obtain ⟨x, hx⟩ := hFd (γ : G)⁻¹
  have hDx : F^[d] x = (γ : G) * x := by
    have h := congrArg Inv.inv hx
    simp only [commutatorMap_apply, inv_inv, div_eq_mul_inv] at h
    rw [← h]
    group
  have hγ : F (γ : G) = γ := γ.property
  let δ : Gₙ := ⟨x⁻¹ * F x, mem_fixedSubgroup.mpr (by
    erw [map_mul F^[d], map_inv F^[d], ← commute_shintani, hDx, map_mul F, hγ]
    group)⟩
  refine ⟨δ, x, rfl, Subtype.ext ?_⟩
  simp [hDx]

/-- The Shintani correspondence on fixed subgroups: if the Lang maps of `F` and `F^d`
are surjective in the ambient group, the `F`-twisted conjugacy classes in `G^(F^d)` correspond
bijectively to ordinary conjugacy classes in `G^F`. -/
noncomputable def shintaniNormClassEquiv (hFd : Function.Surjective (commutatorMap F^[d])) :
    FixedSubgroupPowTwistedConjClasses F d ≃ ConjClasses G₁ :=
  Equiv.ofBijective
    (Quotient.lift (shintaniClassOf F d hF) fun a b hab ↦
      ConjClasses.mk_eq_mk_iff_isConj.mpr <|
        (isConj_shintaniNormRep_iff F d _ _).mpr (Quotient.sound hab)) <| by
    constructor
    · rintro ⟨a⟩ ⟨b⟩ h
      erw [Quotient.lift_mk, Quotient.lift_mk] at h
      exact (isConj_shintaniNormRep_iff F d _ _).mp
        (ConjClasses.mk_eq_mk_iff_isConj.mp h)
    · intro C
      obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective C
      obtain ⟨δ, x, hx, hγ⟩ := exists_shintaniNormRep_eq F d hFd γ
      refine ⟨⟦δ⟧, ?_⟩
      exact (shintaniClassOf_eq F d hF hx).trans (congrArg ConjClasses.mk hγ)

/-- Evaluate the Shintani correspondence with any Lang lift of the twisted representative. -/
theorem shintaniNormClassEquiv_mk (hFd : Function.Surjective (commutatorMap F^[d]))
    {δ : Gₙ} {x : G} (hx : x⁻¹ * F x = δ) :
    shintaniNormClassEquiv F d hF hFd ⟦δ⟧ =
      ConjClasses.mk (shintaniNormRep F d δ x hx) :=
  shintaniClassOf_eq F d hF hx

end Equivalence

/-- The twisted orbit of a point admitting a Lang lift and the ordinary class of its norm
representative have the same proportion of their respective fixed subgroups, in
cross-multiplied form. No global Lang surjectivity is needed. -/
theorem card_shintaniOrbit_mul_card_fixedSubgroup {δ : Gₙ} {x : G} (hx : x⁻¹ * F x = δ) :
    Nat.card (@MulAction.orbit Gₙ Gₙ (fixedSubgroupPowEnd F d).twistedConjAction.toSMul δ) *
        Nat.card G₁ =
      Nat.card (ConjClasses.mk (shintaniNormRep F d δ x hx)).carrier * Nat.card Gₙ := by
  let : MulAction Gₙ Gₙ := (fixedSubgroupPowEnd F d).twistedConjAction
  let γ := shintaniNormRep F d δ x hx
  have ht := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup Gₙ δ)
  have ho := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G₁) γ)
  simp only [Nat.card_prod, ConjAct.orbit_eq_carrier_conjClasses] at ht ho
  have hcent := Subgroup.nat_card_centralizer_nat_card_stabilizer γ
  have hstab := Nat.card_congr (shintaniStabilizerEquivCentralizer F d hx).toEquiv
  have hG : Nat.card (ConjAct G₁) = Nat.card G₁ := Nat.card_congr ConjAct.ofConjAct.toEquiv
  rw [← hG, ← ho, ← hcent, ← hstab, ← ht]
  ac_rfl

/-- The norm fiber has the same proportion of the larger fixed subgroup as the corresponding
ordinary conjugacy class has of the smaller fixed subgroup, in cross-multiplied form. The
identity uses `Nat.card`, which is zero for infinite types. -/
theorem card_shintaniNormClassEquiv_fiber_mul
    (hF : Function.Surjective (commutatorMap F))
    (hFd : Function.Surjective (commutatorMap F^[d])) {δ : Gₙ} {x : G} (hx : x⁻¹ * F x = δ) :
    Nat.card ↥{a : Gₙ | shintaniNormClassEquiv F d hF hFd ⟦a⟧ =
        ConjClasses.mk (shintaniNormRep F d δ x hx)} * Nat.card G₁ =
      Nat.card (ConjClasses.mk (shintaniNormRep F d δ x hx)).carrier * Nat.card Gₙ := by
  let A := (fixedSubgroupPowEnd F d).twistedConjAction
  let γ := shintaniNormRep F d δ x hx
  let E := shintaniNormClassEquiv F d hF hFd
  have hfiber : {a : Gₙ | E ⟦a⟧ = ConjClasses.mk γ} = @MulAction.orbit Gₙ Gₙ A.toSMul δ := by
    ext a
    simp only [Set.mem_ofPred_eq]
    rw [← shintaniNormClassEquiv_mk F d hF hFd hx, E.injective.eq_iff]
    exact ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩
  rw [hfiber]
  exact card_shintaniOrbit_mul_card_fixedSubgroup F d hx

end TauCeti
