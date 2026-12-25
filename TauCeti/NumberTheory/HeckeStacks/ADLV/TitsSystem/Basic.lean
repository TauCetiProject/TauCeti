/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.WeylDistance
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Framing

/-!
# Affine Deligne–Lusztig point loci of a Tits system

For a Tits system `(I, N)` in a group `G`, the affine Deligne–Lusztig point loci at level `I` are
indexed by the Weyl group: `X_w(b)` is the set of cosets `gI` such that `g⁻¹ b σ(g)` lies in the
Bruhat cell `I w I`. If `σ` maps `I` into itself, then for fixed `b` they partition `G ⧸ I`.

If `σ` is an automorphism preserving `I` and `N`, it induces a length-preserving automorphism of
the Weyl group, and `gI ↦ bσ(g)I` is a permutation of `G ⧸ I`. The locus `X_w(b)` is the set of
points `q` for which the Weyl distance from `q` to its image under this permutation is `w`.

The main example is the affine Tits system of a simply connected group over the completion of the
maximal unramified extension of a local field, with `I` a Frobenius-stable Iwahori subgroup and
`σ` the Frobenius ([He14], [He21]).

## Main declarations

* `TauCeti.TitsSystem.affineDeligneLusztigPoints`: the locus `X_w(b)`.
* `TauCeti.TitsSystem.existsUnique_mem_affineDeligneLusztigPoints`: the loci for fixed `b`
  partition `G ⧸ I` when `σ` maps `I` into itself.
* `TauCeti.TitsSystem.twistedTranslation`: the permutation `gI ↦ bσ(g)I`.
* `TauCeti.TitsSystem.mem_affineDeligneLusztigPoints_iff_weylDist`: the description of the locus by
  the Weyl distance.

## References

* [He14] X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*,
  Ann. of Math. 179 (2014), 367–404, Definition 1.1.
* [He21] X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*,
  Forum Math. Pi 9 (2021), e9, §2.2.
-/

public section

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] (T : TitsSystem G)

section Endomorphism

variable (σ : G →* G) (b : G)

/-- The affine Deligne–Lusztig point locus `X_w(b)` of a Tits system `(I, N)` for an element `w`
of its Weyl group: the cosets `gI` with a representative such that `g⁻¹ b σ(g) ∈ I w I`. -/
def affineDeligneLusztigPoints (w : T.WeylGroup) : Set (G ⧸ T.subgroupB) :=
  QuotientGroup.mk '' {g | σ.twistedConjugate b g ∈ T.bruhatCell w}

variable {σ b} in
/-- A coset lies in the locus `X_w(b)` exactly when it has a representative `g` such that
`g⁻¹ b σ(g) ∈ I w I`. This does not require `σ` to preserve `I`. As for
`TauCeti.ADLV.mem_affineDeligneLusztigPoints_iff`, this is not a simp lemma, because expanding into
an existential could preempt the criterion for a given representative. -/
theorem mem_affineDeligneLusztigPoints_iff {w : T.WeylGroup} {q : G ⧸ T.subgroupB} :
    q ∈ T.affineDeligneLusztigPoints σ b w ↔
      ∃ g, σ.twistedConjugate b g ∈ T.bruhatCell w ∧ (g : G ⧸ T.subgroupB) = q :=
  Set.mem_image _ _ _

/-- For `n ∈ N` the locus indexed by the class of `n` in the Weyl group is the point locus
`TauCeti.ADLV.affineDeligneLusztigPoints` of the double coset `I n I`. -/
@[simp]
theorem affineDeligneLusztigPoints_mk (n : T.subgroupN) :
    T.affineDeligneLusztigPoints σ b (QuotientGroup.mk n) =
      ADLV.affineDeligneLusztigPoints σ T.subgroupB b n := by
  ext q
  rw [mem_affineDeligneLusztigPoints_iff, ADLV.mem_affineDeligneLusztigPoints_iff, bruhatCell_mk]

variable {σ}

/-- If `σ` maps `I` into itself, membership in the locus `X_w(b)` can be checked on any
representative of the coset. -/
@[simp]
theorem mk_mem_affineDeligneLusztigPoints_iff (hσ : Set.MapsTo σ (T.subgroupB : Set G) T.subgroupB)
    {w : T.WeylGroup} {g : G} :
    (g : G ⧸ T.subgroupB) ∈ T.affineDeligneLusztigPoints σ b w ↔
      σ.twistedConjugate b g ∈ T.bruhatCell w := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  rw [affineDeligneLusztigPoints_mk, ADLV.mk_mem_affineDeligneLusztigPoints_iff σ hσ, bruhatCell_mk]

/-- If `σ` maps `I` into itself, every point of `G ⧸ I` lies in exactly one locus `X_w(b)`. -/
theorem existsUnique_mem_affineDeligneLusztigPoints
    (hσ : Set.MapsTo σ (T.subgroupB : Set G) T.subgroupB) (q : G ⧸ T.subgroupB) :
    ∃! w, q ∈ T.affineDeligneLusztigPoints σ b w := by
  induction q using QuotientGroup.induction_on with | _ g
  simpa only [T.mk_mem_affineDeligneLusztigPoints_iff b hσ] using T.existsUnique_mem_bruhatCell _

/-- Change of framing: left multiplication by `h` carries the locus for `b` onto the locus for the
`σ`-conjugate `h b σ(h)⁻¹`. -/
@[simp]
theorem smul_mem_affineDeligneLusztigPoints_twistedConj_iff (w : T.WeylGroup) (h : G)
    (q : G ⧸ T.subgroupB) :
    h • q ∈ T.affineDeligneLusztigPoints σ (h * b * (σ h)⁻¹) w ↔
      q ∈ T.affineDeligneLusztigPoints σ b w := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  rw [affineDeligneLusztigPoints_mk, affineDeligneLusztigPoints_mk,
    ADLV.smul_mem_affineDeligneLusztigPoints_twistedConj_iff]

end Endomorphism

section Automorphism

variable (σ : G ≃* G) (hB : T.subgroupB.map (σ : G →* G) = T.subgroupB)
  (hN : T.subgroupN.map (σ : G →* G) = T.subgroupN) (b : G)

/-- The permutation `gI ↦ bσ(g)I` of the coset space `G ⧸ I`, for an automorphism `σ` preserving
`I`. -/
def twistedTranslation : Equiv.Perm (G ⧸ T.subgroupB) :=
  (QuotientGroup.congrOfMapEq σ hB).trans (MulAction.toPerm b)

/-- The permutation `TauCeti.TitsSystem.twistedTranslation` sends `gI` to `bσ(g)I`. -/
@[simp]
theorem twistedTranslation_mk (g : G) :
    T.twistedTranslation σ hB b (g : G ⧸ T.subgroupB) = (b * σ g : G) := by
  simp [twistedTranslation]

/-- Replacing `b` by its `σ`-conjugate `h b σ(h)⁻¹` conjugates the permutation `gI ↦ bσ(g)I` by
left multiplication by `h`. -/
@[simp]
theorem twistedTranslation_twistedConj_smul (h : G) (q : G ⧸ T.subgroupB) :
    T.twistedTranslation σ hB (h * b * (σ h)⁻¹) (h • q) = h • T.twistedTranslation σ hB b q := by
  induction q using QuotientGroup.induction_on with | _ g
  simp [mul_assoc]

/-- The permutation `gI ↦ bσ(g)I` preserves the Weyl distance, up to the automorphism of the Weyl
group induced by `σ`. -/
@[simp]
theorem weylDist_twistedTranslation (p q : G ⧸ T.subgroupB) :
    T.weylDist (T.twistedTranslation σ hB b p) (T.twistedTranslation σ hB b q) =
      T.weylEquiv T σ hB hN (T.weylDist p q) := by
  simp [twistedTranslation, T.weylDist_congrOfMapEq T σ hB hN]

/-- The locus `X_w(b)` consists of the points `q` whose Weyl distance to their image under the
permutation `gI ↦ bσ(g)I` is `w`. -/
theorem mem_affineDeligneLusztigPoints_iff_weylDist {w : T.WeylGroup} {q : G ⧸ T.subgroupB} :
    q ∈ T.affineDeligneLusztigPoints (σ : G →* G) b w ↔
      T.weylDist q (T.twistedTranslation σ hB b q) = w := by
  induction q using QuotientGroup.induction_on with | _ g
  rw [T.mk_mem_affineDeligneLusztigPoints_iff b fun x hx ↦ hB ▸ Subgroup.mem_map_of_mem _ hx,
    twistedTranslation_mk, weylDist_mk_eq_iff]
  simp [mul_assoc]

end Automorphism

end TauCeti.TitsSystem
