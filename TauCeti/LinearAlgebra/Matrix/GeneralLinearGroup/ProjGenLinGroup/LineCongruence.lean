/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.lineCongruenceSubgroup`, `TauCeti.lineCongruenceSubgroupOf` and the normalized
-- determinant `TauCeti.LineCongruenceSubgroup.normalizedDet`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LineCongruence
-- `Matrix.ProjGenLinGroup` and the quotient map `Matrix.ProjGenLinGroup.mk`.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
-- `TauCeti.CommGroup.natCard_primaryComponent`, the order of the `p`-primary subgroup.
public import TauCeti.Algebra.Group.Primary.Card

/-!
# Projective line congruence levels `K₀ ⊇ K_H ⊇ K₁` in `PGL_n`

Let `R` be a commutative ring, `I` an ideal of `R` and `i` an index. The images in
`PGL_n(R) = GL_n(R) ⧸ Z` of the line congruence subgroup `K₀(I)` (the invertible matrices whose
reduction modulo `I` stabilizes the line spanned by `eᵢ`) and of its subgroups `K_H(I)`, for `H` a
subgroup of `(R ⧸ I)ˣ` (`TauCeti.lineCongruenceSubgroupOf`), are the projective level subgroups
used for Taylor–Wiles patching:

* over the valuation ring `O_v` of a nonarchimedean local field with `I = (ϖ_v)`, the images of
  `K₀(I)` and `K₁(I) = K_⊥(I)` are the levels `K₀(v) ⊇ K₁(v)` of `PGL_n(O_v)`;
* for `n = 2`, `i = 0` and `I = (ϖ_v^c)`, the images of `K₀(I)`, `K₁(I)` and `K_H(I)` for `H` the
  `p`-primary subgroup are the levels `Γ₀(v^c) ⊇ Γ_p(v^c) ⊇ Γ₁(v^c)` of `PGL_2(O_v)`: the classes
  of matrices `g ≡ (1 ∗; 0 d)` modulo `ϖ_v^c` with `d` arbitrary, of `p`-power order, or `1`.

All of these subgroups of `GL_n(R)` contain the scalar matrices, so a matrix lies in one exactly
when its class lies in the image. The normalized determinant `det(g) · gᵢᵢ⁻ⁿ mod I` is trivial on
scalars and so descends to the image of `K₀(I)`; when `I` lies in the Jacobson radical and `n` has
at least two indices, it identifies the quotient of the image of `K₀(I)` by that of `K₁(I)` with
`(R ⧸ I)ˣ`, and every class in the image of `K₀(I)` has a representative with `(i, i)` entry `1`,
whose normalized determinant is its determinant modulo `I`. More generally it identifies the
quotient of the image of `K_H(I)` by that of `K₁(I)` with `H`, and the images of the `K_H(I)`
determine `H`.

For `H` the `p`-primary subgroup of a finite `(R ⧸ I)ˣ` and a prime `p`, as for `Γ_p ⊇ Γ₁`, the
index of the image of `K₁(I)` is therefore the largest power of `p` dividing `#(R ⧸ I)ˣ`, which
over a residue field of `q` elements is the `p`-part of `q - 1`, and the inclusion is strict
exactly when `p ∣ #(R ⧸ I)ˣ`.

## Main declarations

* `TauCeti.projLineCongruenceSubgroup i I`, `TauCeti.projLineCongruenceSubgroupOf i H`: the
  images of `K₀(I)` and `K_H(I)` in `PGL_n(R)`.
* `TauCeti.mk_mem_projLineCongruenceSubgroup_iff`,
  `TauCeti.mk_mem_projLineCongruenceSubgroupOf_iff`: a class lies in the image exactly when its
  representatives lie in the subgroup of `GL_n(R)`.
* `TauCeti.ProjLineCongruenceSubgroup.normalizedDet`: the normalized determinant on the image of
  `K₀(I)`, with kernel the image of `K₁(I)`.
* `TauCeti.ProjLineCongruenceSubgroup.quotientEquiv`: the quotient of the image of `K₀(I)` by the
  image of `K₁(I)` is `(R ⧸ I)ˣ`.
* `TauCeti.relIndex_projLineCongruenceSubgroupOf_bot`: the index of the image of `K₁(I)` in the
  image of `K_H(I)` is `#H`.
* `TauCeti.ProjLineCongruenceSubgroup.normalizedDetOf`,
  `TauCeti.ProjLineCongruenceSubgroup.quotientEquivOf`: the normalized determinant on the image of
  `K_H(I)`, with values in `H`, and the resulting identification of the quotient by the image of
  `K₁(I)` with `H`.
* `TauCeti.projLineCongruenceSubgroupOf_le_projLineCongruenceSubgroupOf_iff`: the image of `K_H(I)`
  lies in that of `K_{H'}(I)` exactly when `H ≤ H'`.
* `TauCeti.relIndex_projLineCongruenceSubgroupOf_bot_primaryComponent` and
  `TauCeti.relIndex_projLineCongruenceSubgroupOf_bot_primaryComponent_of_isMaximal`: the index of
  `Γ₁` in `Γ_p` is the `p`-part of `#(R ⧸ I)ˣ`, the `p`-part of `q - 1` over a residue field of `q`
  elements.
* `TauCeti.projLineCongruenceSubgroupOf_bot_lt_projLineCongruenceSubgroupOf_primaryComponent_iff`:
  `Γ₁ ⊊ Γ_p` exactly when `p ∣ #(R ⧸ I)ˣ`.
* `TauCeti.ProjLineCongruenceSubgroup.exists_apply_self_eq_one_and_mk_eq`: every class in the image
  of `K₀(I)` has a representative with `(i, i)` entry `1`.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), §5.2.1 and §9.0.1.
-/

public section

open Matrix

namespace TauCeti

open LineCongruenceSubgroup

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] {I : Ideal R}

/-- The **projective line congruence subgroup**: the image in `PGL_n(R)` of the line congruence
subgroup modulo `I`, the classes of the invertible matrices whose reduction modulo `I` stabilizes
the line spanned by `eᵢ`. -/
def projLineCongruenceSubgroup (i : n) (I : Ideal R) : Subgroup (ProjGenLinGroup n R) :=
  (lineCongruenceSubgroup i I).map ProjGenLinGroup.mk

/-- The projective line congruence subgroup is the image of the line congruence subgroup. -/
theorem projLineCongruenceSubgroup_def (i : n) (I : Ideal R) :
    projLineCongruenceSubgroup i I = (lineCongruenceSubgroup i I).map ProjGenLinGroup.mk :=
  (rfl)

/-- For a subgroup `H` of `(R ⧸ I)ˣ`, the image in `PGL_n(R)` of `K_H(I)`, the matrices of the line
congruence subgroup whose normalized determinant lies in `H`. -/
def projLineCongruenceSubgroupOf (i : n) (H : Subgroup (R ⧸ I)ˣ) :
    Subgroup (ProjGenLinGroup n R) :=
  (lineCongruenceSubgroupOf i H).map ProjGenLinGroup.mk

/-- `projLineCongruenceSubgroupOf i H` is the image of `K_H(I)` under the quotient map to
`PGL_n(R)`. -/
theorem projLineCongruenceSubgroupOf_def (i : n) (H : Subgroup (R ⧸ I)ˣ) :
    projLineCongruenceSubgroupOf i H = (lineCongruenceSubgroupOf i H).map ProjGenLinGroup.mk :=
  (rfl)

/-- The preimage in `GL_n(R)` of the projective line congruence subgroup is the line congruence
subgroup. -/
theorem comap_mk_projLineCongruenceSubgroup (i : n) (I : Ideal R) :
    (projLineCongruenceSubgroup i I).comap ProjGenLinGroup.mk = lineCongruenceSubgroup i I :=
  Subgroup.comap_map_eq_self <| ProjGenLinGroup.ker_mk.trans_le <|
    center_le_lineCongruenceSubgroup i I

/-- The preimage in `GL_n(R)` of the image of `K_H(I)` is `K_H(I)`. -/
theorem comap_mk_projLineCongruenceSubgroupOf (i : n) (H : Subgroup (R ⧸ I)ˣ) :
    (projLineCongruenceSubgroupOf i H).comap ProjGenLinGroup.mk = lineCongruenceSubgroupOf i H :=
  Subgroup.comap_map_eq_self <| ProjGenLinGroup.ker_mk.trans_le <|
    center_le_lineCongruenceSubgroupOf i H

/-- The class of an invertible matrix lies in the projective line congruence subgroup exactly when
the matrix lies in the line congruence subgroup. -/
@[simp]
theorem mk_mem_projLineCongruenceSubgroup_iff {i : n} {g : GL n R} :
    ProjGenLinGroup.mk g ∈ projLineCongruenceSubgroup i I ↔ g ∈ lineCongruenceSubgroup i I := by
  rw [← Subgroup.mem_comap, comap_mk_projLineCongruenceSubgroup]

/-- The class of an invertible matrix lies in the image of `K_H(I)` exactly when the matrix lies in
`K_H(I)`. -/
@[simp]
theorem mk_mem_projLineCongruenceSubgroupOf_iff {i : n} {H : Subgroup (R ⧸ I)ˣ} {g : GL n R} :
    ProjGenLinGroup.mk g ∈ projLineCongruenceSubgroupOf i H ↔ g ∈ lineCongruenceSubgroupOf i H := by
  rw [← Subgroup.mem_comap, comap_mk_projLineCongruenceSubgroupOf]

/-- For `H = ⊤`, the image of `K_H(I)` is the projective line congruence subgroup. -/
@[simp]
theorem projLineCongruenceSubgroupOf_top (i : n) :
    projLineCongruenceSubgroupOf i (⊤ : Subgroup (R ⧸ I)ˣ) = projLineCongruenceSubgroup i I := by
  rw [projLineCongruenceSubgroupOf, lineCongruenceSubgroupOf_top, projLineCongruenceSubgroup]

/-- The image of `K_H(I)` lies in the projective line congruence subgroup. -/
theorem projLineCongruenceSubgroupOf_le (i : n) (H : Subgroup (R ⧸ I)ˣ) :
    projLineCongruenceSubgroupOf i H ≤ projLineCongruenceSubgroup i I :=
  Subgroup.map_mono (lineCongruenceSubgroupOf_le i H)

/-- The image of `K_H(I)` grows with `H`. -/
theorem projLineCongruenceSubgroupOf_mono (i : n) {H H' : Subgroup (R ⧸ I)ˣ} (h : H ≤ H') :
    projLineCongruenceSubgroupOf i H ≤ projLineCongruenceSubgroupOf i H' :=
  Subgroup.map_mono (lineCongruenceSubgroupOf_mono i h)

/-- The projective line congruence subgroup grows with the ideal. -/
theorem projLineCongruenceSubgroup_mono {J : Ideal R} (h : I ≤ J) (i : n) :
    projLineCongruenceSubgroup i I ≤ projLineCongruenceSubgroup i J :=
  Subgroup.map_mono (lineCongruenceSubgroup_mono h i)

/-- Modulo the unit ideal, the projective line congruence subgroup is all of `PGL_n(R)`. -/
@[simp]
theorem projLineCongruenceSubgroup_top (i : n) :
    projLineCongruenceSubgroup i (⊤ : Ideal R) = ⊤ := by
  rw [projLineCongruenceSubgroup, lineCongruenceSubgroup_top, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top.mpr ProjGenLinGroup.mk_surjective]

/-- If `I` lies in the Jacobson radical and `n` has at least two indices, the index of the image
of `K₁(I)` in the image of `K_H(I)` is the order of `H`; for `n = 2` and `H` the `p`-primary
subgroup of `(R ⧸ I)ˣ` this is the index of `Γ₁` in `Γ_p`. -/
theorem relIndex_projLineCongruenceSubgroupOf_bot [Nontrivial n] (i : n)
    (hI : I ≤ Ring.jacobson R) (H : Subgroup (R ⧸ I)ˣ) :
    (projLineCongruenceSubgroupOf i (⊥ : Subgroup (R ⧸ I)ˣ)).relIndex
        (projLineCongruenceSubgroupOf i H) = Nat.card H := by
  rw [projLineCongruenceSubgroupOf, projLineCongruenceSubgroupOf, Subgroup.relIndex_map_map,
    ProjGenLinGroup.ker_mk, sup_eq_left.mpr (center_le_lineCongruenceSubgroupOf i _),
    sup_eq_left.mpr (center_le_lineCongruenceSubgroupOf i _),
    relIndex_lineCongruenceSubgroupOf_bot i hI]

/-- If `I` lies in the Jacobson radical and `n` has at least two indices, the index of the image
of `K₁(I)` in the projective line congruence subgroup is the order of `(R ⧸ I)ˣ`; over `O_v` this
is the index `#k_v^×` of `K₁(v)` in `K₀(v)`. -/
theorem relIndex_projLineCongruenceSubgroupOf_bot_projLineCongruenceSubgroup [Nontrivial n]
    (i : n) (hI : I ≤ Ring.jacobson R) :
    (projLineCongruenceSubgroupOf i (⊥ : Subgroup (R ⧸ I)ˣ)).relIndex
        (projLineCongruenceSubgroup i I) = Nat.card (R ⧸ I)ˣ := by
  rw [← projLineCongruenceSubgroupOf_top, relIndex_projLineCongruenceSubgroupOf_bot i hI,
    Subgroup.card_top]

/-- **`Γ_p ⊇ Γ₁` has index the `p`-part of `#(R ⧸ I)ˣ`.** If `I` lies in the Jacobson radical,
`n` has at least two indices and `(R ⧸ I)ˣ` is finite, the index of the image of `K₁(I)` in the
image of `K_H(I)` for `H` the `p`-primary subgroup of `(R ⧸ I)ˣ` is the largest power of the prime
`p` dividing `#(R ⧸ I)ˣ`. For `n = 2` and `i = 0` this is the index of `Γ₁` in `Γ_p`. -/
theorem relIndex_projLineCongruenceSubgroupOf_bot_primaryComponent [Nontrivial n] (i : n)
    (hI : I ≤ Ring.jacobson R) [Finite (R ⧸ I)ˣ] {p : ℕ} (hp : p.Prime) :
    (projLineCongruenceSubgroupOf i (⊥ : Subgroup (R ⧸ I)ˣ)).relIndex
        (projLineCongruenceSubgroupOf i (CommGroup.primaryComponent (R ⧸ I)ˣ p)) =
      p ^ (Nat.card (R ⧸ I)ˣ).factorization p := by
  rw [relIndex_projLineCongruenceSubgroupOf_bot i hI, CommGroup.natCard_primaryComponent _ hp]

/-- **`[Γ_p(v) : Γ₁(v)]` is the `p`-part of `q_v - 1`.** If `I` is a maximal ideal lying in the
Jacobson radical (as the maximal ideal of a local ring) with finite residue field of `q` elements
and `n` has at least two indices, the index of the image of `K₁(I)` in the image of `K_H(I)` for
`H` the `p`-primary subgroup of `(R ⧸ I)ˣ` is the largest power of the prime `p` dividing
`q - 1`. -/
theorem relIndex_projLineCongruenceSubgroupOf_bot_primaryComponent_of_isMaximal [Nontrivial n]
    (i : n) (hI : I ≤ Ring.jacobson R) [I.IsMaximal] [Finite (R ⧸ I)] {p : ℕ} (hp : p.Prime) :
    (projLineCongruenceSubgroupOf i (⊥ : Subgroup (R ⧸ I)ˣ)).relIndex
        (projLineCongruenceSubgroupOf i (CommGroup.primaryComponent (R ⧸ I)ˣ p)) =
      p ^ (Nat.card (R ⧸ I) - 1).factorization p := by
  let := Ideal.Quotient.field I
  rw [relIndex_projLineCongruenceSubgroupOf_bot_primaryComponent i hI hp, Nat.card_units]

/-- If `I` lies in the Jacobson radical and `n` has at least two indices, the image of `K_H(I)`
lies in the image of `K_{H'}(I)` exactly when `H ≤ H'`: the levels `K_H(I)` determine `H`. -/
theorem projLineCongruenceSubgroupOf_le_projLineCongruenceSubgroupOf_iff [Nontrivial n] (i : n)
    (hI : I ≤ Ring.jacobson R) {H H' : Subgroup (R ⧸ I)ˣ} :
    projLineCongruenceSubgroupOf i H ≤ projLineCongruenceSubgroupOf i H' ↔ H ≤ H' := by
  rw [← Subgroup.comap_le_comap_of_surjective ProjGenLinGroup.mk_surjective,
    comap_mk_projLineCongruenceSubgroupOf, comap_mk_projLineCongruenceSubgroupOf,
    lineCongruenceSubgroupOf_le_lineCongruenceSubgroupOf_iff i hI]

/-- If `I` lies in the Jacobson radical and `n` has at least two indices, the image of `K_H(I)`
is strictly smaller than the image of `K_{H'}(I)` exactly when `H < H'`. -/
theorem projLineCongruenceSubgroupOf_lt_projLineCongruenceSubgroupOf_iff [Nontrivial n] (i : n)
    (hI : I ≤ Ring.jacobson R) {H H' : Subgroup (R ⧸ I)ˣ} :
    projLineCongruenceSubgroupOf i H < projLineCongruenceSubgroupOf i H' ↔ H < H' := by
  rw [lt_iff_le_not_ge, projLineCongruenceSubgroupOf_le_projLineCongruenceSubgroupOf_iff i hI,
    projLineCongruenceSubgroupOf_le_projLineCongruenceSubgroupOf_iff i hI, ← lt_iff_le_not_ge]

/-- **`Γ₁ ⊊ Γ_p` exactly when `p ∣ #(R ⧸ I)ˣ`.** If `I` lies in the Jacobson radical, `n` has at
least two indices and `(R ⧸ I)ˣ` is finite, the image of `K₁(I)` is strictly smaller than the
image of `K_H(I)` for `H` the `p`-primary subgroup of `(R ⧸ I)ˣ` exactly when the prime `p` divides
`#(R ⧸ I)ˣ`; over a residue field of `q` elements, exactly when `p ∣ q - 1`. -/
theorem projLineCongruenceSubgroupOf_bot_lt_projLineCongruenceSubgroupOf_primaryComponent_iff
    [Nontrivial n] (i : n) (hI : I ≤ Ring.jacobson R) [Finite (R ⧸ I)ˣ] {p : ℕ} (hp : p.Prime) :
    projLineCongruenceSubgroupOf i (⊥ : Subgroup (R ⧸ I)ˣ) <
        projLineCongruenceSubgroupOf i (CommGroup.primaryComponent (R ⧸ I)ˣ p) ↔
      p ∣ Nat.card (R ⧸ I)ˣ := by
  rw [projLineCongruenceSubgroupOf_lt_projLineCongruenceSubgroupOf_iff i hI, bot_lt_iff_ne_bot,
    Ne, CommGroup.primaryComponent_eq_bot_iff _ hp, not_not]

namespace ProjLineCongruenceSubgroup

/-- The **normalized determinant** on the projective line congruence subgroup: the class of `g`
goes to `det(g) · gᵢᵢ⁻ⁿ` modulo `I`, which does not depend on the representative `g` because the
normalized determinant of `GL_n(R)` is trivial on scalar matrices. -/
noncomputable def normalizedDet (i : n) (I : Ideal R) :
    projLineCongruenceSubgroup i I →* (R ⧸ I)ˣ :=
  (ProjGenLinGroup.mk.subgroupMap (lineCongruenceSubgroup i I)).liftOfSurjective
    (MonoidHom.subgroupMap_surjective _ _)
    ⟨LineCongruenceSubgroup.normalizedDet i I, fun g hg ↦
      MonoidHom.mem_ker.mpr <| LineCongruenceSubgroup.normalizedDet_eq_one_of_mem_center g <|
        ProjGenLinGroup.mk_eq_one.mp (congrArg Subtype.val (MonoidHom.mem_ker.mp hg))⟩

/-- The normalized determinant of the class of `g` is the normalized determinant of `g`. -/
@[simp]
theorem normalizedDet_mk {i : n} (g : lineCongruenceSubgroup i I) :
    normalizedDet i I ⟨ProjGenLinGroup.mk (g : GL n R), mk_mem_projLineCongruenceSubgroup_iff.mpr
        g.property⟩ =
      LineCongruenceSubgroup.normalizedDet i I g :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g

/-- Inside the projective line congruence subgroup, the image of `K_H(I)` is the preimage of `H`
under the normalized determinant. -/
theorem comap_normalizedDet (i : n) (H : Subgroup (R ⧸ I)ˣ) :
    H.comap (normalizedDet i I) =
      (projLineCongruenceSubgroupOf i H).subgroupOf (projLineCongruenceSubgroup i I) := by
  ext ⟨x, hx⟩
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective x
  have hg := mk_mem_projLineCongruenceSubgroup_iff.mp hx
  rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf, mk_mem_projLineCongruenceSubgroupOf_iff,
    mem_lineCongruenceSubgroupOf_iff]
  exact ⟨fun h ↦ ⟨hg, by rwa [← normalizedDet_mk]⟩,
    fun ⟨_, h⟩ ↦ by rwa [← normalizedDet_mk] at h⟩

/-- The kernel of the normalized determinant is the image of `K₁(I) = K_⊥(I)`. -/
theorem ker_normalizedDet (i : n) :
    (normalizedDet i I).ker =
      (projLineCongruenceSubgroupOf i (⊥ : Subgroup (R ⧸ I)ˣ)).subgroupOf
        (projLineCongruenceSubgroup i I) := by
  rw [← comap_normalizedDet, MonoidHom.comap_bot]

/-- The image of `K_H(I)` is normal in the projective line congruence subgroup. -/
instance normal_projLineCongruenceSubgroupOf_subgroupOf (i : n) (H : Subgroup (R ⧸ I)ˣ) :
    ((projLineCongruenceSubgroupOf i H).subgroupOf (projLineCongruenceSubgroup i I)).Normal :=
  comap_normalizedDet i H ▸ Subgroup.Normal.comap inferInstance _

/-- If `I` lies in the Jacobson radical and `n` has at least two indices, the normalized
determinant on the projective line congruence subgroup is surjective. -/
theorem normalizedDet_surjective [Nontrivial n] (i : n) (hI : I ≤ Ring.jacobson R) :
    Function.Surjective (normalizedDet i I) := fun u ↦ by
  obtain ⟨g, hg⟩ := LineCongruenceSubgroup.normalizedDet_surjective i hI u
  exact ⟨_, (normalizedDet_mk g).trans hg⟩

/-- If `I` lies in the Jacobson radical and `n` has at least two indices, the normalized
determinant identifies the quotient of the projective line congruence subgroup by the image of
`K₁(I)` with `(R ⧸ I)ˣ`. -/
noncomputable def quotientEquiv [Nontrivial n] (i : n) (hI : I ≤ Ring.jacobson R) :
    projLineCongruenceSubgroup i I ⧸
        (projLineCongruenceSubgroupOf i (⊥ : Subgroup (R ⧸ I)ˣ)).subgroupOf
          (projLineCongruenceSubgroup i I) ≃*
      (R ⧸ I)ˣ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_normalizedDet i).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (normalizedDet_surjective i hI))

/-- The identification of the quotient sends a class to the normalized determinant of a
representative. -/
@[simp]
theorem quotientEquiv_mk [Nontrivial n] (i : n) (hI : I ≤ Ring.jacobson R)
    (x : projLineCongruenceSubgroup i I) :
    quotientEquiv i hI (x : projLineCongruenceSubgroup i I ⧸
        (projLineCongruenceSubgroupOf i (⊥ : Subgroup (R ⧸ I)ˣ)).subgroupOf
          (projLineCongruenceSubgroup i I)) = normalizedDet i I x :=
  (rfl)

/-- The image of `K₁(I)` is normal in the image of `K_H(I)`, as it is normal in the projective
line congruence subgroup. -/
instance normal_projLineCongruenceSubgroupOf_bot_subgroupOf (i : n) (H : Subgroup (R ⧸ I)ˣ) :
    ((projLineCongruenceSubgroupOf i (⊥ : Subgroup (R ⧸ I)ˣ)).subgroupOf
      (projLineCongruenceSubgroupOf i H)).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer (projLineCongruenceSubgroupOf_mono i bot_le)).mpr
    ((projLineCongruenceSubgroupOf_le i H).trans
      (Subgroup.le_normalizer_of_normal_subgroupOf (projLineCongruenceSubgroupOf_le i _)))

/-- The **normalized determinant on the image of `K_H(I)`**, with values in `H`: the restriction
of `TauCeti.ProjLineCongruenceSubgroup.normalizedDet`, which maps the image of `K_H(I)` into `H`.
For `n = 2` and `i = 0` it is the ratio of the diagonal entries modulo `I`. -/
noncomputable def normalizedDetOf (i : n) (H : Subgroup (R ⧸ I)ˣ) :
    projLineCongruenceSubgroupOf i H →* H :=
  ((normalizedDet i I).comp (Subgroup.inclusion (projLineCongruenceSubgroupOf_le i H))).codRestrict
    H fun x ↦ by
      rw [MonoidHom.comp_apply, ← Subgroup.mem_comap, comap_normalizedDet,
        Subgroup.mem_subgroupOf]
      exact x.property

/-- The normalized determinant on the image of `K_H(I)` is the normalized determinant on the
projective line congruence subgroup. -/
@[simp]
theorem coe_normalizedDetOf {i : n} {H : Subgroup (R ⧸ I)ˣ}
    (x : projLineCongruenceSubgroupOf i H) :
    (normalizedDetOf i H x : (R ⧸ I)ˣ) =
      normalizedDet i I (Subgroup.inclusion (projLineCongruenceSubgroupOf_le i H) x) :=
  (rfl)

/-- The kernel of the normalized determinant on the image of `K_H(I)` is the image of
`K₁(I) = K_⊥(I)`. -/
theorem ker_normalizedDetOf (i : n) (H : Subgroup (R ⧸ I)ˣ) :
    (normalizedDetOf i H).ker =
      (projLineCongruenceSubgroupOf i (⊥ : Subgroup (R ⧸ I)ˣ)).subgroupOf
        (projLineCongruenceSubgroupOf i H) := by
  ext x
  rw [MonoidHom.mem_ker, ← Subtype.coe_inj, coe_normalizedDetOf, OneMemClass.coe_one,
    ← MonoidHom.mem_ker, ker_normalizedDet, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
    Subgroup.coe_inclusion]

/-- If `I` lies in the Jacobson radical and `n` has at least two indices, the normalized
determinant maps the image of `K_H(I)` onto `H`. -/
theorem normalizedDetOf_surjective [Nontrivial n] (i : n) (hI : I ≤ Ring.jacobson R)
    (H : Subgroup (R ⧸ I)ˣ) : Function.Surjective (normalizedDetOf i H) := fun u ↦ by
  obtain ⟨y, hy⟩ := normalizedDet_surjective i hI u
  have hyH : (y : ProjGenLinGroup n R) ∈ projLineCongruenceSubgroupOf i H := by
    rw [← Subgroup.mem_subgroupOf, ← comap_normalizedDet, Subgroup.mem_comap, hy]
    exact u.property
  refine ⟨⟨y, hyH⟩, Subtype.ext ?_⟩
  rw [coe_normalizedDetOf, ← hy]
  exact congrArg _ (Subtype.ext (Subgroup.coe_inclusion _ _))

/-- If `I` lies in the Jacobson radical and `n` has at least two indices, the normalized
determinant identifies the quotient of the image of `K_H(I)` by the image of `K₁(I)` with `H`.
For `n = 2` and `H` the `p`-primary subgroup of `(R ⧸ I)ˣ` this is `Γ_p ⧸ Γ₁ ≃* H`. -/
noncomputable def quotientEquivOf [Nontrivial n] (i : n) (hI : I ≤ Ring.jacobson R)
    (H : Subgroup (R ⧸ I)ˣ) :
    projLineCongruenceSubgroupOf i H ⧸
        (projLineCongruenceSubgroupOf i (⊥ : Subgroup (R ⧸ I)ˣ)).subgroupOf
          (projLineCongruenceSubgroupOf i H) ≃*
      H :=
  (QuotientGroup.quotientMulEquivOfEq (ker_normalizedDetOf i H).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (normalizedDetOf_surjective i hI H))

/-- The identification of the quotient of the image of `K_H(I)` sends a class to the normalized
determinant of a representative. -/
@[simp]
theorem quotientEquivOf_mk [Nontrivial n] (i : n) (hI : I ≤ Ring.jacobson R)
    (H : Subgroup (R ⧸ I)ˣ) (x : projLineCongruenceSubgroupOf i H) :
    quotientEquivOf i hI H (x : projLineCongruenceSubgroupOf i H ⧸
        (projLineCongruenceSubgroupOf i (⊥ : Subgroup (R ⧸ I)ˣ)).subgroupOf
          (projLineCongruenceSubgroupOf i H)) = normalizedDetOf i H x :=
  (rfl)

/-- **Normalized representatives.** If `I` lies in the Jacobson radical, every class in the
projective line congruence subgroup is the class of a matrix of the line congruence subgroup whose
`(i, i)` entry is `1`. -/
theorem exists_apply_self_eq_one_and_mk_eq {i : n} (hI : I ≤ Ring.jacobson R)
    {x : ProjGenLinGroup n R} (hx : x ∈ projLineCongruenceSubgroup i I) :
    ∃ g ∈ lineCongruenceSubgroup i I, (g : Matrix n n R) i i = 1 ∧ ProjGenLinGroup.mk g = x := by
  have := isLocalHom_of_le_jacobson hI
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective x
  have hg := mk_mem_projLineCongruenceSubgroup_iff.mp hx
  have hu : IsUnit ((g : Matrix n n R) i i) := isUnit_of_map_unit (Ideal.Quotient.mk I) _ <| by
    rw [← val_lineChar ⟨g, hg⟩]
    exact Units.isUnit _
  refine ⟨g * GeneralLinearGroup.scalar n hu.unit⁻¹,
    mul_mem hg (scalar_mem_lineCongruenceSubgroup i _), ?_, ?_⟩
  · rw [Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, mul_diagonal]
    exact hu.mul_val_inv
  · rw [map_mul, ProjGenLinGroup.mk_scalar, mul_one]

end ProjLineCongruenceSubgroup

end TauCeti
