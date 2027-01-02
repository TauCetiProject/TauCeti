/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import TauCeti.GroupTheory.TwistedConjClasses
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic
import TauCeti.GroupTheory.QuotientGroup.Basic

/-!
# Change of framing for affine Deligne–Lusztig point loci

The point locus `affineDeligneLusztigPoints σ I b w` depends on `b` only through its
`σ`-conjugacy class, up to left translation in `H ⧸ I`. Since
`(h * g)⁻¹ * (h * b * (σ h)⁻¹) * σ (h * g) = g⁻¹ * b * σ g`, left multiplication by `h`
carries the locus for `b` onto the locus for `h * b * (σ h)⁻¹`.

## Main results

* `TauCeti.ADLV.affineDeligneLusztigPoints_twistedConj_eq_smul`: the locus for
  `h * b * (σ h)⁻¹` is the left translate by `h` of the locus for `b`.
* `TauCeti.ADLV.twistedConjEquiv`: the resulting bijection `gI ↦ hgI` between the two loci.
* `TauCeti.ADLV.affineDeligneLusztigSubMulAction`: the `σ`-centralizer of `b`, the stabilizer of
  `b` under twisted conjugation, preserves the locus for `b`. For the loop group of a reductive
  group with Frobenius this is the action of `J_b(F)` on `X_w(b)`.
* `TauCeti.ADLV.mem_stabilizer_iff_of_coe_eq`: an element `j` of the `σ`-centralizer of `b` fixes
  the point `gI` of the locus exactly when `g⁻¹ * j * g ∈ I`.
* `TauCeti.ADLV.twistedConjugate_eq_of_mk_mem_affineDeligneLusztigPoints`: if a homomorphism `κ`
  intertwines `σ` with `τ` and kills `I`, then `κ g` is a `τ`-twisted conjugator from `κ b` to
  `κ w` for every point `gI` of the locus.
* `TauCeti.ADLV.exists_twistedConjugate_eq_of_nonempty`: if a homomorphism `κ` intertwines `σ`
  with `τ` and kills `I`, then a nonempty locus forces `κ b` and `κ w` to be `τ`-twisted
  conjugate. For commutative targets this says that `κ b` and `κ w` have the same image in the
  `τ`-coinvariants; applied to the Kottwitz homomorphism it is the Kottwitz obstruction to
  nonemptiness.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_of_mk_eq_mk`: the locus is nonempty if `b` is
  `σ`-conjugate to `w`.

## References

* [He14] X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*,
  Ann. of Math. 179 (2014), 367–404, §1.3 and the proof of Theorem 4.8.
* [He21] X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*,
  Forum Math. Pi 9 (2021), e9, §6.2.
-/

public section

open scoped Pointwise

namespace TauCeti.ADLV

variable {H : Type*} [Group H]

/-- Left multiplication by `h` sends the point locus for `b` into the locus for the
`σ`-conjugate `h * b * (σ h)⁻¹`, and only points of the locus for `b` land there. -/
@[simp] theorem smul_mem_affineDeligneLusztigPoints_twistedConj_iff (σ : H →* H)
    (I : Subgroup H) (b w h : H) (q : H ⧸ I) :
    h • q ∈ affineDeligneLusztigPoints σ I (h * b * (σ h)⁻¹) w ↔
      q ∈ affineDeligneLusztigPoints σ I b w := by
  simp only [mem_affineDeligneLusztigPoints_iff]
  constructor
  · rintro ⟨g, hg, hq⟩
    refine ⟨h⁻¹ * g, ?_, ?_⟩
    · rwa [← σ.twistedConjugate_mul_left b h, mul_inv_cancel_left]
    · rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, hq, inv_smul_smul]
  · rintro ⟨g, hg, rfl⟩
    exact ⟨h * g, by rwa [σ.twistedConjugate_mul_left], rfl⟩

/-- The point locus for the `σ`-conjugate `h * b * (σ h)⁻¹` is the left translate by `h` of the
locus for `b`. -/
theorem affineDeligneLusztigPoints_twistedConj_eq_smul (σ : H →* H) (I : Subgroup H)
    (b w h : H) :
    affineDeligneLusztigPoints σ I (h * b * (σ h)⁻¹) w =
      h • affineDeligneLusztigPoints σ I b w := by
  ext q
  rw [Set.mem_smul_set_iff_inv_smul_mem,
    ← smul_mem_affineDeligneLusztigPoints_twistedConj_iff σ I b w h, smul_inv_smul]

/-- Change of framing: left multiplication `gI ↦ hgI` identifies the point locus for `b` with
the locus for the `σ`-conjugate `h * b * (σ h)⁻¹`. -/
def twistedConjEquiv (σ : H →* H) (I : Subgroup H) (b w h : H) :
    affineDeligneLusztigPoints σ I b w ≃ affineDeligneLusztigPoints σ I (h * b * (σ h)⁻¹) w :=
  (MulAction.toPerm h).subtypeEquiv fun q =>
    (smul_mem_affineDeligneLusztigPoints_twistedConj_iff σ I b w h q).symm

@[simp] theorem coe_twistedConjEquiv_apply (σ : H →* H) (I : Subgroup H) (b w h : H)
    (q : affineDeligneLusztigPoints σ I b w) :
    (twistedConjEquiv σ I b w h q : H ⧸ I) = h • (q : H ⧸ I) :=
  (rfl)

@[simp] theorem coe_twistedConjEquiv_symm_apply (σ : H →* H) (I : Subgroup H) (b w h : H)
    (q : affineDeligneLusztigPoints σ I (h * b * (σ h)⁻¹) w) :
    ((twistedConjEquiv σ I b w h).symm q : H ⧸ I) = h⁻¹ • (q : H ⧸ I) :=
  (rfl)

/-- Replacing `b` by its `σ`-conjugate `h * b * (σ h)⁻¹` conjugates the permutation
`gI ↦ bσ(g)I` by left multiplication by `h`. -/
@[simp] theorem twistedTranslation_twistedConj_smul (σ : H ≃* H) {I : Subgroup H}
    (hI : I.map (σ : H →* H) = I) (b h : H) (q : H ⧸ I) :
    twistedTranslation σ hI (h * b * (σ h)⁻¹) (h • q) = h • twistedTranslation σ hI b q := by
  induction q using QuotientGroup.induction_on with | _ g
  simp [mul_assoc]

/-- An element of the `σ`-centralizer of `b`, the stabilizer of `b` under twisted conjugation,
preserves the point locus for `b` under left multiplication. -/
theorem smul_mem_affineDeligneLusztigPoints_iff_of_mem_stabilizer {σ : H →* H}
    {I : Subgroup H} {b j : H} (hj : j ∈ @MulAction.stabilizer H H _ σ.twistedConjAction b)
    (w : H) (q : H ⧸ I) :
    j • q ∈ affineDeligneLusztigPoints σ I b w ↔ q ∈ affineDeligneLusztigPoints σ I b w := by
  rw [← smul_mem_affineDeligneLusztigPoints_twistedConj_iff σ I b w j q,
    (σ.mem_stabilizer_twistedConjAction_iff b j).1 hj]

/-- The point locus for `b`, as a set stable under the `σ`-centralizer of `b` acting by left
multiplication on `H ⧸ I`. For the loop group of a reductive group with Frobenius this is the
action of `J_b(F)` on the points of `X_w(b)`. -/
def affineDeligneLusztigSubMulAction (σ : H →* H) (I : Subgroup H) (b w : H) :
    SubMulAction (@MulAction.stabilizer H H _ σ.twistedConjAction b) (H ⧸ I) where
  carrier := affineDeligneLusztigPoints σ I b w
  smul_mem' j _ hq :=
    (smul_mem_affineDeligneLusztigPoints_iff_of_mem_stabilizer j.property w _).2 hq

@[simp] theorem mem_affineDeligneLusztigSubMulAction_iff (σ : H →* H) (I : Subgroup H)
    (b w : H) (q : H ⧸ I) :
    q ∈ affineDeligneLusztigSubMulAction σ I b w ↔ q ∈ affineDeligneLusztigPoints σ I b w :=
  Iff.rfl

@[simp] theorem coe_affineDeligneLusztigSubMulAction (σ : H →* H) (I : Subgroup H) (b w : H) :
    (affineDeligneLusztigSubMulAction σ I b w : Set (H ⧸ I)) =
      affineDeligneLusztigPoints σ I b w :=
  (rfl)

/-- An element `j` of the `σ`-centralizer of `b` fixes the point `gI` exactly when
`g⁻¹ * j * g ∈ I`. -/
theorem mem_stabilizer_iff_of_coe_eq {σ : H →* H} {I : Subgroup H} {b w g : H}
    {p : affineDeligneLusztigSubMulAction σ I b w} (hp : (p : H ⧸ I) = g)
    {j : @MulAction.stabilizer H H _ σ.twistedConjAction b} :
    j ∈ MulAction.stabilizer (@MulAction.stabilizer H H _ σ.twistedConjAction b) p ↔
      g⁻¹ * j * g ∈ I := by
  rw [SubMulAction.stabilizer_of_subMul, hp, MulAction.mem_stabilizer_iff, Subgroup.smul_def,
    smul_quotientGroup_mk_eq_self_iff]

/-- Let the homomorphism `κ` intertwine `σ` with `τ` and kill `I`. If the point `gI` lies in the
locus for `b` and `w`, then `(κ g)⁻¹ * κ b * τ (κ g) = κ w`. -/
theorem twistedConjugate_eq_of_mk_mem_affineDeligneLusztigPoints {A : Type*} [Group A]
    {σ : H →* H} {τ : A →* A} {κ : H →* A} (hκ : κ.comp σ = τ.comp κ) {I : Subgroup H}
    (hI : I ≤ κ.ker) {b w g : H} (hg : (g : H ⧸ I) ∈ affineDeligneLusztigPoints σ I b w) :
    τ.twistedConjugate (κ b) (κ g) = κ w := by
  obtain ⟨g', hg', he⟩ := mem_affineDeligneLusztigPoints_iff.mp hg
  obtain ⟨x, hx, y, hy, hxy⟩ := DoubleCoset.mem_doubleCoset.mp hg'
  rw [(MonoidHom.eq_iff κ).mpr (hI (QuotientGroup.eq.mp he)), ← MonoidHom.map_twistedConjugate κ hκ,
    hxy]
  simp [(MonoidHom.mem_ker).mp (hI hx), (MonoidHom.mem_ker).mp (hI hy)]

/-- If a homomorphism `κ` intertwines `σ` with `τ` and kills `I`, then a nonempty point locus
forces `κ w` to be a `τ`-twisted conjugate of `κ b`. For a commutative target this says that
`κ b` and `κ w` agree in the `τ`-coinvariants; for the Kottwitz homomorphism it is the Kottwitz
obstruction to nonemptiness ([He14, proof of Theorem 4.8]). -/
theorem exists_twistedConjugate_eq_of_nonempty {A : Type*} [Group A] {σ : H →* H}
    {τ : A →* A} {κ : H →* A} (hκ : κ.comp σ = τ.comp κ) {I : Subgroup H} (hI : I ≤ κ.ker)
    {b w : H} (hX : (affineDeligneLusztigPoints σ I b w).Nonempty) :
    ∃ a, τ.twistedConjugate (κ b) a = κ w := by
  obtain ⟨q, hq⟩ := hX
  induction q using QuotientGroup.induction_on with | _ g
  exact ⟨κ g, twistedConjugate_eq_of_mk_mem_affineDeligneLusztigPoints hκ hI hq⟩

/-- If `b` is `σ`-conjugate to `w`, the point locus for `b` and `w` is nonempty. -/
theorem affineDeligneLusztigPoints_nonempty_of_mk_eq_mk {σ : H →* H} {I : Subgroup H} {b w : H}
    (hb : MonoidHom.TwistedConjClasses.mk σ b = MonoidHom.TwistedConjClasses.mk σ w) :
    (affineDeligneLusztigPoints σ I b w).Nonempty := by
  obtain ⟨g, hg⟩ := MonoidHom.TwistedConjClasses.mk_eq_mk_iff.mp hb.symm
  refine ⟨((g⁻¹ : H) : H ⧸ I), mem_affineDeligneLusztigPoints_iff.mpr ⟨g⁻¹, ?_, rfl⟩⟩
  rw [MonoidHom.twistedConjugate_apply, inv_inv, map_inv, hg]
  exact DoubleCoset.mem_doubleCoset_self I I w

end TauCeti.ADLV
