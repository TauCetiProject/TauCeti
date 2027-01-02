/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.GroupTheory.DoubleCoset.TwistedConj

import TauCeti.GroupTheory.DoubleCoset.RelPosition

/-!
# Affine Deligne–Lusztig point loci

For a group endomorphism `σ`, the twisted conjugate of `b` by `g` is `g⁻¹ * b * σ g`.
The locus `affineDeligneLusztigPoints` is the set of left cosets `gI` in `H ⧸ I` admitting
a representative with `g⁻¹ * b * σ g ∈ IwI`; the subgroup `I` need not be normal.
For a loop group with Frobenius and an Iwahori subgroup, this describes the points of the
affine Deligne–Lusztig variety `X_w(b)` ([He14], [He21]).

If `σ` maps `I` into itself, `mk_mem_affineDeligneLusztigPoints_iff` shows that any
representative can be used. The locus depends only on the double coset `IwI`, as expressed by
`affineDeligneLusztigPoints_congr`.

If `σ` is an automorphism preserving `I`, then `gI ↦ bσ(g)I` is a permutation of `H ⧸ I`, called
`twistedTranslation` here. The locus is the set of points whose relative position to their image
under this permutation is `IwI` (`mem_affineDeligneLusztigPoints_iff_relPosition`). The permutation
carries the locus of `w` onto that of `σ(w)`
(`twistedTranslation_mem_affineDeligneLusztigPoints_iff`).

## References

* [He14] X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*,
  Ann. of Math. 179 (2014), 367–404, Definition 1.1.
* [He21] X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*,
  Forum Math. Pi 9 (2021), e9, §2.2, p. 5.
-/

public section

namespace TauCeti.ADLV

variable {H : Type*} [Group H]

/-- Left cosets with a representative whose twisted conjugate of `b` lies in `I w I`.
For a loop group with Frobenius and an Iwahori subgroup this is the usual affine
Deligne–Lusztig point condition ([He14, Definition 1.1]; [He21, §2.2]). -/
def affineDeligneLusztigPoints (σ : H →* H) (I : Subgroup H) (b w : H) : Set (H ⧸ I) :=
  QuotientGroup.mk '' {g | σ.twistedConjugate b g ∈ DoubleCoset.doubleCoset w I I}

/-- A coset is in the point locus exactly when it has a representative whose twisted
conjugate of `b` lies in `IwI`. This does not require `σ` to preserve `I`.
This is not a simp lemma: expanding into an existential could preempt the representative
criterion when `σ` preserves `I`. -/
theorem mem_affineDeligneLusztigPoints_iff {σ : H →* H} {I : Subgroup H} {b w : H}
    {q : H ⧸ I} :
    q ∈ affineDeligneLusztigPoints σ I b w ↔
      ∃ g, σ.twistedConjugate b g ∈ DoubleCoset.doubleCoset w I I ∧ (g : H ⧸ I) = q :=
  Set.mem_image _ _ _

/-- Equal `I`-double cosets define the same affine Deligne–Lusztig point locus. -/
theorem affineDeligneLusztigPoints_congr (σ : H →* H) {I : Subgroup H} (b : H) {w w' : H}
    (h : DoubleCoset.doubleCoset w I I = DoubleCoset.doubleCoset w' I I) :
    affineDeligneLusztigPoints σ I b w = affineDeligneLusztigPoints σ I b w' := by
  rw [affineDeligneLusztigPoints, affineDeligneLusztigPoints, h]

/-- Left multiplication of `w` by an element of `I` does not change the affine Deligne–Lusztig
point locus. -/
theorem affineDeligneLusztigPoints_mul_left_of_mem (σ : H →* H) {I : Subgroup H} (b : H) {z : H}
    (hz : z ∈ I) (w : H) :
    affineDeligneLusztigPoints σ I b (z * w) = affineDeligneLusztigPoints σ I b w :=
  affineDeligneLusztigPoints_congr σ b <| DoubleCoset.doubleCoset_eq_of_mem <|
    DoubleCoset.mem_doubleCoset.2 ⟨z, hz, 1, one_mem I, (mul_one _).symm⟩

/-- For a subgroup `I` preserved by `σ`, membership in the point locus can be checked
on any representative `g` of the left coset. -/
@[simp] theorem mk_mem_affineDeligneLusztigPoints_iff (σ : H →* H) {I : Subgroup H}
    (hσ : Set.MapsTo σ (I : Set H) I) (b w g : H) :
    (g : H ⧸ I) ∈ affineDeligneLusztigPoints σ I b w ↔
      σ.twistedConjugate b g ∈ DoubleCoset.doubleCoset w I I := by
  rw [mem_affineDeligneLusztigPoints_iff]
  constructor
  · rintro ⟨g', hg', hq⟩
    have hi : g⁻¹ * g' ∈ I := QuotientGroup.eq.mp hq.symm
    have heq : g * (g⁻¹ * g') = g' := mul_inv_cancel_left g g'
    have hmem : σ.twistedConjugate b (g * (g⁻¹ * g')) ∈ DoubleCoset.doubleCoset w I I :=
      heq.symm ▸ hg'
    exact (MonoidHom.twistedConjugate_mul_mem_doubleCoset_iff hi (hσ hi) b w g).mp hmem
  · intro hg
    exact ⟨g, hg, rfl⟩

/-- The permutation `gI ↦ bσ(g)I` of the coset space `H ⧸ I`, for an automorphism `σ` preserving
`I`. -/
def twistedTranslation (σ : H ≃* H) {I : Subgroup H} (hI : I.map (σ : H →* H) = I) (b : H) :
    Equiv.Perm (H ⧸ I) :=
  (QuotientGroup.congrOfMapEq σ hI).trans (MulAction.toPerm b)

/-- The permutation `TauCeti.ADLV.twistedTranslation` is the bijection of `H ⧸ I` induced by `σ`
followed by left multiplication by `b`. This is not a simp lemma, because `twistedTranslation_mk`
computes the values on representatives. -/
theorem twistedTranslation_apply (σ : H ≃* H) {I : Subgroup H} (hI : I.map (σ : H →* H) = I)
    (b : H) (q : H ⧸ I) :
    twistedTranslation σ hI b q = b • QuotientGroup.congrOfMapEq σ hI q :=
  (rfl)

/-- The permutation `TauCeti.ADLV.twistedTranslation` sends `gI` to `bσ(g)I`. -/
@[simp]
theorem twistedTranslation_mk (σ : H ≃* H) {I : Subgroup H} (hI : I.map (σ : H →* H) = I)
    (b g : H) : twistedTranslation σ hI b (g : H ⧸ I) = (b * σ g : H) := by
  simp [twistedTranslation_apply]

/-- For an automorphism `σ` preserving `I`, the point locus consists of the cosets `q` whose
relative position to their image under `gI ↦ bσ(g)I` is the double coset `IwI`. -/
theorem mem_affineDeligneLusztigPoints_iff_relPosition (σ : H ≃* H) {I : Subgroup H}
    (hI : I.map (σ : H →* H) = I) (b w : H) {q : H ⧸ I} :
    q ∈ affineDeligneLusztigPoints (σ : H →* H) I b w ↔
      DoubleCoset.relPosition q (twistedTranslation σ hI b q) = DoubleCoset.mk I I w := by
  induction q using QuotientGroup.induction_on with | _ g
  rw [mk_mem_affineDeligneLusztigPoints_iff _ fun x hx ↦ hI ▸ Subgroup.mem_map_of_mem _ hx,
    twistedTranslation_mk, DoubleCoset.relPosition_mk_mk_eq_mk_iff,
    MonoidHom.twistedConjugate_apply, mul_assoc, MonoidHom.coe_ofClass]

/-- The permutation `gI ↦ bσ(g)I` applies `σ` to relative positions: the images of `p` and `q` are
in the relative position of `σ(w)` exactly when `p` and `q` are in that of `w`. -/
@[simp]
theorem relPosition_twistedTranslation_eq_mk_iff (σ : H ≃* H) {I : Subgroup H}
    (hI : I.map (σ : H →* H) = I) (b : H) {p q : H ⧸ I} {w : H} :
    DoubleCoset.relPosition (twistedTranslation σ hI b p) (twistedTranslation σ hI b q) =
      DoubleCoset.mk I I (σ w) ↔ DoubleCoset.relPosition p q = DoubleCoset.mk I I w := by
  rw [twistedTranslation_apply, twistedTranslation_apply, DoubleCoset.relPosition_smul,
    inv_smul_smul, DoubleCoset.relPosition_congrOfMapEq_eq_mk_iff]

/-- The permutation `gI ↦ bσ(g)I` carries the locus of `w` onto that of `σ(w)`, for the same
`b`. -/
@[simp]
theorem twistedTranslation_mem_affineDeligneLusztigPoints_iff (σ : H ≃* H) {I : Subgroup H}
    (hI : I.map (σ : H →* H) = I) (b w : H) {q : H ⧸ I} :
    twistedTranslation σ hI b q ∈ affineDeligneLusztigPoints (σ : H →* H) I b (σ w) ↔
      q ∈ affineDeligneLusztigPoints (σ : H →* H) I b w := by
  rw [mem_affineDeligneLusztigPoints_iff_relPosition σ hI,
    mem_affineDeligneLusztigPoints_iff_relPosition σ hI, relPosition_twistedTranslation_eq_mk_iff]

end TauCeti.ADLV
