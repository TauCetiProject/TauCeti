/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Algebra.Group.Hom.TwistedNorm
public import TauCeti.GroupTheory.FixedSubgroup.TwistedConj
import Mathlib.GroupTheory.Rank
import TauCeti.Algebra.Group.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.FixedSubgroup.Lang

/-!
# Shintani norm classes

A Lang lift `x` of `δ`, with `x⁻¹ * F x = δ`, gives the norm representative
`F^d x * x⁻¹` when `δ` is fixed by `F^d`. The resulting conjugacy class in the fixed subgroup
of `F` depends only on the twisted conjugacy class of `δ`. The correspondence is a bijection
when left and right Lang lifts exist for the points of the respective fixed subgroups.
Conjugation by the Lang lift identifies the twisted stabilizer with the ordinary centralizer,
giving the norm fiber count by orbit–stabilizer. These are the group-theoretic steps in
Shintani descent, before identifying the fixed subgroups with groups of rational points.

The construction uses the Lang-lift description of the norm from T. Shintani,
*Two remarks on irreducible characters of finite general linear groups*, J. Math. Soc. Japan
28 (1976), 396–414.
-/

public section

namespace Monoid.End

open MonoidHom TauCeti

variable {G : Type*} [Group G] (F : Monoid.End G) (d : ℕ)

local notation "G₁" => fixedSubgroup F
local notation "Gₙ" => fixedSubgroup ((F ^ d : Monoid.End G) : G →* G)

private theorem rightLang_fixed_iff (x : G) :
    F ((F ^ d) x * x⁻¹) = (F ^ d) x * x⁻¹ ↔ (F ^ d) (x⁻¹ * F x) = x⁻¹ * F x := by
  have hc := DFunLike.congr_fun (Commute.self_pow F d).eq x
  change F ((F ^ d) x) = (F ^ d) (F x) at hc
  simp only [map_mul, map_inv, ← hc]
  exact TauCeti.inv_mul_eq_inv_mul_iff_mul_inv_eq_mul_inv.symm

/-- The ordinary representative obtained from a Lang lift of a point fixed by `F^d`. -/
def shintaniNormRep (δ : Gₙ) (x : G) (hx : x⁻¹ * F x = δ) : G₁ :=
  ⟨(F ^ d) x * x⁻¹, (rightLang_fixed_iff F d x).mpr (hx.symm ▸ δ.property)⟩

/-- The representative is the right Lang defect of the same lift, for `F^d`. -/
@[simp] theorem coe_shintaniNormRep (δ : Gₙ) (x : G) (hx : x⁻¹ * F x = δ) :
    (F.shintaniNormRep d δ x hx : G) = (F ^ d) x * x⁻¹ := (rfl)

/-- The twisted representative obtained from a right Lang lift of an `F`-fixed point. -/
def shintaniTwistedRep (γ : G₁) (x : G) (hx : (F ^ d) x * x⁻¹ = γ) : Gₙ :=
  ⟨x⁻¹ * F x, (rightLang_fixed_iff F d x).mp (hx.symm ▸ γ.property)⟩

/-- The twisted representative is the left Lang defect of the same lift, for `F`. -/
@[simp] theorem coe_shintaniTwistedRep (γ : G₁) (x : G) (hx : (F ^ d) x * x⁻¹ = γ) :
    (F.shintaniTwistedRep d γ x hx : G) = x⁻¹ * F x := (rfl)

/-- In the ambient group the ordered norm product is conjugate to the Shintani representative.
No assertion about conjugacy over the smaller fixed subgroup is needed for this formula. -/
theorem isConj_twistedNorm_shintaniNormRep (δ : Gₙ) (x : G) (hx : x⁻¹ * F x = δ) :
    IsConj (F.twistedNorm d δ) (F.shintaniNormRep d δ x hx : G) := by
  refine isConj_iff.mpr ⟨x, ?_⟩
  have hnorm : F.twistedNorm d (x⁻¹ * F x) = x⁻¹ * (F ^ d) x :=
    (F.twistedNorm_inv_mul_apply d x).trans
      (congrArg (x⁻¹ * ·) (congrFun (Monoid.End.coe_pow _ F d) x).symm)
  rw [coe_shintaniNormRep, ← hx, hnorm]
  group

/-- For any two Lang lifts, their ordinary representatives are conjugate in `G^F` exactly
when the original points are twisted conjugate in `G^(F^d)`. -/
theorem isConj_shintaniNormRep_iff {a b : Gₙ} {x z : G}
    (hx : x⁻¹ * F x = a) (hz : z⁻¹ * F z = b) :
    IsConj (F.shintaniNormRep d a x hx) (F.shintaniNormRep d b z hz) ↔
      (⟦a⟧ : F.FixedSubgroupPowTwistedConjClasses d) = ⟦b⟧ := by
  rw [isConj_iff, fixedSubgroupPowTwistedConjClasses_mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩
    have h := congrArg Subtype.val hc
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_shintaniNormRep] at h
    have hDz : (F ^ d) z = c * ((F ^ d) x * x⁻¹) * (c : G)⁻¹ * z := by
      rw [h]; group
    have hcD : (F ^ d) (c : G) = c := fixedSubgroup_le_fixedSubgroup_pow F d c.property
    have hcF : F (c : G) = c := c.property
    let y : Gₙ := ⟨x⁻¹ * (c : G)⁻¹ * z, mem_fixedSubgroup.mpr (by
      change (F ^ d) (x⁻¹ * (c : G)⁻¹ * z) = _
      simp only [map_mul, map_inv, hcD, hDz]
      group)⟩
    refine ⟨y, ?_⟩
    dsimp only [y]
    rw [← hx, ← hz]
    simp only [map_mul, map_inv, hcF]
    group
  · rintro ⟨y, hy⟩
    have hFz : F z = z * ((y : G)⁻¹ * (x⁻¹ * F x) * F y) := by
      rw [hx, hy, ← hz]
      group
    let c : G₁ := ⟨z * (y : G)⁻¹ * x⁻¹, mem_fixedSubgroup.mpr (by
      change F (z * (y : G)⁻¹ * x⁻¹) = _
      simp only [map_mul, map_inv, hFz]
      group)⟩
    refine ⟨c, Subtype.ext ?_⟩
    have hyD : (F ^ d) (y : G) = y := y.property
    have hcD : (F ^ d) (c : G) = c := fixedSubgroup_le_fixedSubgroup_pow F d c.property
    have hz' : z = (c : G) * x * y := by simp only [c]; group
    have hDz : (F ^ d) z = (c : G) * (F ^ d) x * y := by
      conv_lhs => rw [hz']
      simp only [map_mul, hcD, hyD]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_shintaniNormRep, hDz, c]
    group

private theorem shintani_conj_pow_fixed_iff (x u : G) (hu : (F ^ d) u = u) :
    (F ^ d) (x⁻¹ * u * x) = x⁻¹ * u * x ↔ Commute u ((F ^ d) x * x⁻¹) := by
  have h : x⁻¹⁻¹ * (F ^ d) x⁻¹ = ((F ^ d) x * x⁻¹)⁻¹ := by
    simp only [map_inv, mul_inv_rev, inv_inv]
  have hfix := MonoidHom.map_conj_eq_self_iff (F ^ d : Monoid.End G) h u
  rw [inv_inv] at hfix
  change (F ^ d) (x⁻¹ * u * x) = x⁻¹ * u * x ↔
    u * ((F ^ d) x * x⁻¹)⁻¹ * ((F ^ d) u)⁻¹ = ((F ^ d) x * x⁻¹)⁻¹ at hfix
  rw [hu, mul_inv_eq_iff_eq_mul, ← commute_iff_eq, Commute.inv_right_iff] at hfix
  exact hfix

/-- Conjugation by a Lang lift identifies the twisted stabilizer with the centralizer of its
Shintani norm representative in the ordinary fixed subgroup. -/
noncomputable def shintaniStabilizerEquivCentralizer {δ : Gₙ} {x : G} (hx : x⁻¹ * F x = δ) :
    @MulAction.stabilizer Gₙ Gₙ _ (F.fixedSubgroupPowEnd d).twistedConjAction δ ≃*
      Subgroup.centralizer ({F.shintaniNormRep d δ x hx} : Set G₁) := by
  let S := @MulAction.stabilizer Gₙ Gₙ _ (F.fixedSubgroupPowEnd d).twistedConjAction δ
  let C := Subgroup.centralizer ({F.shintaniNormRep d δ x hx} : Set G₁)
  let e := MulAut.conj x
  have hstab (y : Gₙ) := F.mem_stabilizer_fixedSubgroupPowEnd_twistedConjAction_iff d y δ
  have hcent (u : G₁) : u ∈ C ↔ Commute (u : G) (F.shintaniNormRep d δ x hx : G) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact (commute_map_iff (f := (G₁).subtype) Subtype.val_injective).symm
  have hequiv (u : G) (hu : F u = u) :
      (F ^ d) (e.symm u) = e.symm u ↔ Commute u (F.shintaniNormRep d δ x hx : G) := by
    simpa only [e, MulAut.conj_symm_apply, coe_shintaniNormRep] using
      shintani_conj_pow_fixed_iff F d x u (fixedSubgroup_le_fixedSubgroup_pow F d hu)
  have hm : (S.map (Gₙ).subtype).map (e : G →* G) = C.map (G₁).subtype := by
    ext u
    refine (Subgroup.mem_map_equiv (f := e) (K := S.map (Gₙ).subtype)).trans ?_
    constructor
    · rintro ⟨y, hy, hyu⟩
      have hey : e (y : G) = u := (congrArg e hyu).trans (e.apply_symm_apply u)
      have hu : F u = u := hey ▸ (F.map_conj_eq_self_iff hx y).mpr ((hstab y).mp hy)
      exact ⟨⟨u, hu⟩, (hcent _).mpr ((hequiv u hu).mp (hyu ▸ y.property)), rfl⟩
    · rintro ⟨u, huC, rfl⟩
      let y : Gₙ := ⟨e.symm u, (hequiv u u.property).mpr ((hcent u).mp huC)⟩
      have hey : x * (y : G) * x⁻¹ = (u : G) := e.apply_symm_apply u
      exact ⟨y, (hstab y).mpr ((F.map_conj_eq_self_iff hx y).mp (hey.symm ▸ u.property)), rfl⟩
  exact (S.equivMapOfInjective (Gₙ).subtype Subtype.val_injective).trans <|
    (TauCeti.Subgroup.congrOfMapEq e hm).trans
      (C.equivMapOfInjective (G₁).subtype Subtype.val_injective).symm

/-- The stabilizer-to-centralizer equivalence acts by conjugation in the ambient group. -/
@[simp] theorem coe_shintaniStabilizerEquivCentralizer_apply {δ : Gₙ} {x : G}
    (hx : x⁻¹ * F x = δ)
    (y : @MulAction.stabilizer Gₙ Gₙ _ (F.fixedSubgroupPowEnd d).twistedConjAction δ) :
    ((F.shintaniStabilizerEquivCentralizer d hx y : G₁) : G) = x * (y : Gₙ) * x⁻¹ := by
  -- Compare both sides after embedding the centralizer into the ambient group.
  rw [shintaniStabilizerEquivCentralizer, MulEquiv.trans_apply, MulEquiv.trans_apply]
  refine (Subgroup.coe_equivMapOfInjective_apply _ (G₁).subtype
    Subtype.val_injective _).symm.trans ?_
  simp only [MulEquiv.apply_symm_apply, TauCeti.Subgroup.coe_congrOfMapEq_apply, MulAut.conj_apply]
  exact congrArg (fun v : G ↦ x * v * x⁻¹)
    (Subgroup.coe_equivMapOfInjective_apply _ (Gₙ).subtype Subtype.val_injective y)

/-- The inverse stabilizer equivalence conjugates by the inverse Lang lift. -/
@[simp] theorem coe_shintaniStabilizerEquivCentralizer_symm_apply {δ : Gₙ} {x : G}
    (hx : x⁻¹ * F x = δ) (u : Subgroup.centralizer ({F.shintaniNormRep d δ x hx} : Set G₁)) :
    (((F.shintaniStabilizerEquivCentralizer d hx).symm u : Gₙ) : G) =
      x⁻¹ * ((u : G₁) : G) * x := by
  have h := congrArg (fun v : Subgroup.centralizer ({F.shintaniNormRep d δ x hx} : Set G₁) ↦
    ((v : G₁) : G)) ((F.shintaniStabilizerEquivCentralizer d hx).apply_symm_apply u)
  rw [coe_shintaniStabilizerEquivCentralizer_apply] at h
  rw [← h]
  group

section Equivalence

variable (hF : ∀ δ : fixedSubgroup (F ^ d), ∃ x : G, x⁻¹ * F x = δ)
variable (hFd : ∀ γ : fixedSubgroup F, ∃ x : G, (F ^ d) x * x⁻¹ = γ)

private noncomputable def shintaniClassOf (δ : Gₙ) : ConjClasses G₁ :=
  ConjClasses.mk (F.shintaniNormRep d δ (hF δ).choose (hF δ).choose_spec)

private theorem shintaniClassOf_eq {δ : Gₙ} {x : G} (hx : x⁻¹ * F x = δ) :
    shintaniClassOf F d hF δ = ConjClasses.mk (F.shintaniNormRep d δ x hx) :=
  ConjClasses.mk_eq_mk_iff_isConj.mpr <| (F.isConj_shintaniNormRep_iff d _ hx).mpr rfl

include hF hFd in
/-- The Shintani correspondence: if points in `G^(F^d)` admit left Lang lifts for `F`
and points in `G^F` admit right Lang lifts for `F^d`, the `F`-twisted conjugacy classes in
`G^(F^d)` correspond bijectively to ordinary conjugacy classes in `G^F`. -/
noncomputable def shintaniNormClassEquiv :
    F.FixedSubgroupPowTwistedConjClasses d ≃ ConjClasses G₁ := by
  let : MulAction Gₙ Gₙ := (F.fixedSubgroupPowEnd d).twistedConjAction
  refine Equiv.ofBijective (TauCeti.MulAction.orbitRelQuotientLift (G := Gₙ)
    (shintaniClassOf F d hF) fun _ _ ↦ ConjClasses.mk_eq_mk_iff_isConj.mpr <|
      (F.isConj_shintaniNormRep_iff d _ _).mpr MulAction.orbitRel.Quotient.quotient_smul_eq) ?_
  constructor
  · rintro ⟨a⟩ ⟨b⟩ h
    erw [TauCeti.MulAction.orbitRelQuotientLift_mk a,
      TauCeti.MulAction.orbitRelQuotientLift_mk b] at h
    exact (F.isConj_shintaniNormRep_iff d _ _).mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  · intro C
    obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective C
    obtain ⟨x, hx⟩ := hFd γ
    refine ⟨⟦F.shintaniTwistedRep d γ x hx⟧, ?_⟩
    erw [TauCeti.MulAction.orbitRelQuotientLift_mk (F.shintaniTwistedRep d γ x hx)]
    rw [shintaniClassOf_eq F d hF (F.coe_shintaniTwistedRep d γ x hx).symm]
    exact congrArg ConjClasses.mk (Subtype.ext hx)

/-- Evaluate the Shintani correspondence with any Lang lift of the twisted representative. -/
theorem shintaniNormClassEquiv_mk {δ : Gₙ} {x : G} (hx : x⁻¹ * F x = δ) :
    F.shintaniNormClassEquiv d hF hFd ⟦δ⟧ = ConjClasses.mk (F.shintaniNormRep d δ x hx) := by
  let : MulAction Gₙ Gₙ := (F.fixedSubgroupPowEnd d).twistedConjAction
  erw [shintaniNormClassEquiv, Equiv.coe_ofBijective, TauCeti.MulAction.orbitRelQuotientLift_mk δ]
  exact shintaniClassOf_eq F d hF hx

/-- Evaluate the inverse Shintani correspondence with any right Lang lift of the ordinary
representative. -/
theorem shintaniNormClassEquiv_symm_mk (γ : G₁) {x : G} (hx : (F ^ d) x * x⁻¹ = γ) :
    (F.shintaniNormClassEquiv d hF hFd).symm (ConjClasses.mk γ) =
      ⟦F.shintaniTwistedRep d γ x hx⟧ := by
  apply (F.shintaniNormClassEquiv d hF hFd).injective
  rw [Equiv.apply_symm_apply, shintaniNormClassEquiv_mk F d hF hFd
    (F.coe_shintaniTwistedRep d γ x hx).symm]
  exact congrArg ConjClasses.mk (Subtype.ext hx.symm)

end Equivalence

/-- The twisted orbit of a point admitting a Lang lift and the ordinary class of its norm
representative have the same proportion of their respective fixed subgroups, in
cross-multiplied form. No global Lang surjectivity is needed. -/
theorem card_shintaniOrbit_mul_card_fixedSubgroup {δ : Gₙ} {x : G} (hx : x⁻¹ * F x = δ) :
    Nat.card (@MulAction.orbit Gₙ Gₙ (F.fixedSubgroupPowEnd d).twistedConjAction.toSMul δ) *
        Nat.card G₁ =
      Nat.card (ConjClasses.mk (F.shintaniNormRep d δ x hx)).carrier * Nat.card Gₙ := by
  let : MulAction Gₙ Gₙ := (F.fixedSubgroupPowEnd d).twistedConjAction
  let γ := F.shintaniNormRep d δ x hx
  have ht := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup Gₙ δ)
  have ho := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G₁) γ)
  simp only [Nat.card_prod, ConjAct.orbit_eq_carrier_conjClasses] at ht ho
  have hcent := Subgroup.nat_card_centralizer_nat_card_stabilizer γ
  have hstab := Nat.card_congr (F.shintaniStabilizerEquivCentralizer d hx).toEquiv
  have hG : Nat.card (ConjAct G₁) = Nat.card G₁ := Nat.card_congr ConjAct.ofConjAct.toEquiv
  rw [← hG, ← ho, ← hcent, ← hstab, ← ht]
  ac_rfl

/-- The element-level norm fiber over `C` and the conjugacy class `C` have the same proportion
of their respective fixed subgroups, in cross-multiplied form. The identity uses `Nat.card`,
which is zero for infinite types. -/
theorem card_shintaniNormClassEquiv_comp_quotientMk_fiber_mul
    (hF : ∀ δ : Gₙ, ∃ x : G, x⁻¹ * F x = δ)
    (hFd : ∀ γ : G₁, ∃ x : G, (F ^ d) x * x⁻¹ = γ) (C : ConjClasses G₁) :
    Nat.card ↥{a : Gₙ | F.shintaniNormClassEquiv d hF hFd ⟦a⟧ = C} * Nat.card G₁ =
      Nat.card C.carrier * Nat.card Gₙ := by
  let : MulAction Gₙ Gₙ := (F.fixedSubgroupPowEnd d).twistedConjAction
  let : SMul Gₙ Gₙ := (F.fixedSubgroupPowEnd d).twistedConjAction.toSMul
  obtain ⟨γ, rfl⟩ := ConjClasses.mk_surjective C
  obtain ⟨x, hx⟩ := hFd γ
  let δ := F.shintaniTwistedRep d γ x hx
  let E := F.shintaniNormClassEquiv d hF hFd
  have hfiber : {a : Gₙ | E ⟦a⟧ = ConjClasses.mk γ} = MulAction.orbit Gₙ δ := by
    ext a
    simp only [Set.mem_ofPred_eq, ← MulAction.orbitRel.Quotient.orbit_mk δ,
      MulAction.orbitRel.Quotient.mem_orbit]
    rw [eq_comm (a := E ⟦a⟧), ← E.symm_apply_eq, F.shintaniNormClassEquiv_symm_mk d hF hFd γ hx,
      eq_comm]
  have hδ : x⁻¹ * F x = δ := (F.coe_shintaniTwistedRep d γ x hx).symm
  have hγ : F.shintaniNormRep d δ x hδ = γ := Subtype.ext hx
  rw [hfiber]
  simpa only [hγ] using F.card_shintaniOrbit_mul_card_fixedSubgroup d hδ

end Monoid.End
