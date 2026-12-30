/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.GroupTheory.FixedSubgroup.Coset
public import TauCeti.GroupTheory.TwistedConjClasses
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Framing
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Levi.IwahoriFiltration
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.GroupTheory.FixedSubgroup.InnerTwist
import TauCeti.GroupTheory.QuotientGroup.Congr
import TauCeti.NumberTheory.HeckeStacks.ADLV.Levi.TwistedProduct

/-!
# Cells which are a single twisted conjugacy class, and the locus without modification

Let `σ` be an endomorphism of a group `H`, let `I` be a subgroup and let `b w : H`. Suppose that
every element of `I w I` is `σ`-conjugate to `w` by an element of `I`. Then every point of the locus
`affineDeligneLusztigPoints σ I b w` is the coset of an element `g` with `g⁻¹ * b * σ g = w`. So the
locus is empty unless `b` is `σ`-conjugate to `w`, and the `σ`-centralizer of `b` acts transitively
on it. For the Iwahori subgroup of a reductive group the hypothesis holds for the lifts `w` of the
`σ`-straight elements of the Iwahori–Weyl group.

For `w = 1` and a `σ`-stable `I`, the locus consists of the cosets `gI` with `g⁻¹ * b * σ g ∈ I`.
Suppose that `H = G(L)` and `I = 𝒢(𝒪_L)`, for a reductive group `G` over a local field, an integral
model `𝒢` of `G` and the completed maximal unramified extension `L` with its Frobenius `σ`. Then
these cosets are the `𝒢`-lattices on which `b σ` is an isomorphism, that is, the points of the
moduli space of local shtukas without legs. The hypothesis says that every element of `I` is a value
`x⁻¹ * σ x` of the Lang map with `x ∈ I`. For the integral points of a smooth group scheme with
connected fibres this is Lang's theorem. For `b = w = 1` the locus is then the coset space
`H^σ ⧸ I^σ` of the elements fixed by `σ`.

Without the hypothesis on `I` transitivity fails: a level with a disconnected group of components
can have a locus with two points on which the `σ`-centralizer acts trivially.

## Main definitions

* `TauCeti.ADLV.quotientComapEquiv`: for `b = w = 1` and a homomorphism `ι : G → H` with image
  `H^σ`, the bijection of `G ⧸ ι⁻¹(I)` with the locus.

## Main results

* `TauCeti.ADLV.mk_mem_affineDeligneLusztigPoints_one_iff`,
  `TauCeti.ADLV.affineDeligneLusztigPoints_one_one`: the locus for `w = 1`, and for `b = w = 1`.
* `TauCeti.ADLV.mk_mem_affineDeligneLusztigSubMulAction_one_iff`,
  `TauCeti.ADLV.exists_rep_affineDeligneLusztigSubMulAction_one`: the points of the locus for
  `w = 1`, as a set with an action of the `σ`-centralizer of `b`, in terms of representatives.
* `TauCeti.ADLV.exists_twistedConjugate_eq_of_mem_affineDeligneLusztigPoints`: every point has a
  representative `g` with `g⁻¹ * b * σ g = w`, if `I w I` is a single `σ`-conjugacy class under
  `I`.
* `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_of_forall_mk_eq` and
  `TauCeti.ADLV.affineDeligneLusztigPoints_nonempty_iff_mk_eq_mk`: if all elements of `I w I` are
  `σ`-conjugate to `w`, in particular under the same hypothesis, the locus is nonempty exactly when
  `b` is `σ`-conjugate to `w`.
* `TauCeti.ADLV.isPretransitive_affineDeligneLusztigSubMulAction`: under the same hypothesis the
  `σ`-centralizer of `b` acts transitively on the locus.
* `TauCeti.ADLV.exists_twistedConjugate_eq_mul_of_mem_doubleCoset`: every element of `I w I` is
  `σ`-conjugate under `I` to an element of `I w`, if `I` is contained in its image under `σ`.
* `TauCeti.ADLV.exists_twistedConjugate_eq_of_mem_doubleCoset` and
  `TauCeti.ADLV.exists_twistedConjugate_eq_one_of_surjOn`: the hypothesis follows from the same
  statement for `I w` if `I` is contained in its image under `σ`, and for `w = 1` from the
  surjectivity of the Lang map.
* `TauCeti.ADLV.range_mapComap_eq_affineDeligneLusztigPoints_one_one`: for `b = w = 1` the points of
  the locus are the cosets of the elements fixed by `σ`.

## References

* P. Scholze and J. Weinstein, *Berkeley Lectures on p-adic Geometry*, Annals of Mathematics
  Studies 207 (2020), Proposition 23.2.1, for shtukas without legs.
* [He14] X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*,
  Ann. of Math. 179 (2014), 367–404, Definition 1.1 for the locus and Theorem 4.8 for straight
  elements.
-/

public section

open MonoidHom

namespace TauCeti.ADLV

variable {H : Type*} [Group H] {σ : H →* H} {I : Subgroup H} {b : H}

/-- For a `σ`-stable subgroup `I`, the coset `gI` lies in the point locus for `b` and `w = 1`
exactly when `g⁻¹ * b * σ g` lies in `I`. -/
theorem mk_mem_affineDeligneLusztigPoints_one_iff (hσ : Set.MapsTo σ I I) {g : H} :
    (g : H ⧸ I) ∈ affineDeligneLusztigPoints σ I b 1 ↔ σ.twistedConjugate b g ∈ I := by
  rw [mk_mem_affineDeligneLusztigPoints_iff σ hσ, doubleCoset_one_self, SetLike.mem_coe]

/-- For a `σ`-stable subgroup `I`, the coset `gI` lies in the locus without modification, as a set
with an action of the `σ`-centralizer of `b`, exactly when `g⁻¹ * b * σ g ∈ I`. -/
theorem mk_mem_affineDeligneLusztigSubMulAction_one_iff (hI : I ≤ I.comap σ) {g : H} :
    (g : H ⧸ I) ∈ affineDeligneLusztigSubMulAction σ I b 1 ↔ g⁻¹ * b * σ g ∈ I := by
  have hσ : Set.MapsTo σ I I := fun _ hx ↦ hI hx
  rw [mem_affineDeligneLusztigSubMulAction_iff, mk_mem_affineDeligneLusztigPoints_one_iff hσ,
    twistedConjugate_apply]

/-- Every point of the locus without modification is a coset `gI` with `g⁻¹ * b * σ g` in `I`. The
subgroup `I` need not be `σ`-stable. -/
theorem exists_rep_affineDeligneLusztigSubMulAction_one
    (p : affineDeligneLusztigSubMulAction σ I b 1) :
    ∃ (g : H) (t : I), (p : H ⧸ I) = g ∧ (t : H) = g⁻¹ * b * σ g := by
  obtain ⟨g, hg, hp⟩ := mem_affineDeligneLusztigPoints_iff.1
    (mem_affineDeligneLusztigSubMulAction_iff σ I b 1 _ |>.1 p.property)
  rw [doubleCoset_one_self, SetLike.mem_coe, twistedConjugate_apply] at hg
  exact ⟨g, ⟨_, hg⟩, hp.symm, rfl⟩

/-- The point locus for `b = w = 1` consists of the cosets fixed by `σ`. -/
theorem affineDeligneLusztigPoints_one_one (hI : I ≤ I.comap σ) :
    affineDeligneLusztigPoints σ I 1 1 = Function.fixedPoints (σ.cosetMap hI) := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H g =>
    have hσ : Set.MapsTo σ I I := fun _ hx ↦ hI hx
    rw [mk_mem_affineDeligneLusztigPoints_one_iff hσ, mk_mem_fixedPoints_cosetMap_iff,
      twistedConjugate_apply, mul_one]

/-! ### Cells which are a single twisted conjugacy class -/

section Cell

variable {w : H}

/-- If every element of `I w I` is `σ`-conjugate to `w` by an element of `I`, every point of the
locus for `b` and `w` is the coset of an element `g` with `g⁻¹ * b * σ g = w`. -/
theorem exists_twistedConjugate_eq_of_mem_affineDeligneLusztigPoints
    (hw : ∀ x ∈ DoubleCoset.doubleCoset w I I, ∃ g ∈ I, σ.twistedConjugate x g = w) {q : H ⧸ I}
    (hq : q ∈ affineDeligneLusztigPoints σ I b w) :
    ∃ g, σ.twistedConjugate b g = w ∧ (g : H ⧸ I) = q := by
  obtain ⟨g, hg, rfl⟩ := mem_affineDeligneLusztigPoints_iff.mp hq
  obtain ⟨x, hx, hxg⟩ := hw _ hg
  exact ⟨g * x, by rw [← twistedConjugate_twistedConjugate, hxg],
    QuotientGroup.mk_mul_of_mem g hx⟩

/-- **Nonemptiness.** If every element of `I w I` is `σ`-conjugate to `w`, by any element of `H`,
the point locus for `b` and `w` is nonempty exactly when `b` is `σ`-conjugate to `w`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_of_forall_mk_eq
    (hw : ∀ x ∈ DoubleCoset.doubleCoset w I I,
      TwistedConjClasses.mk σ x = TwistedConjClasses.mk σ w) :
    (affineDeligneLusztigPoints σ I b w).Nonempty ↔
      TwistedConjClasses.mk σ b = TwistedConjClasses.mk σ w := by
  refine ⟨?_, affineDeligneLusztigPoints_nonempty_of_mk_eq_mk⟩
  rintro ⟨q, hq⟩
  obtain ⟨g, hg, -⟩ := mem_affineDeligneLusztigPoints_iff.mp hq
  rw [← hw _ hg, twistedConjugate_apply, TwistedConjClasses.mk_inv_mul_mul]

/-- If every element of `I w I` is `σ`-conjugate to `w` by an element of `I`, the point locus for
`b` and `w` is nonempty exactly when `b` is `σ`-conjugate to `w`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_mk_eq_mk
    (hw : ∀ x ∈ DoubleCoset.doubleCoset w I I, ∃ g ∈ I, σ.twistedConjugate x g = w) :
    (affineDeligneLusztigPoints σ I b w).Nonempty ↔
      TwistedConjClasses.mk σ b = TwistedConjClasses.mk σ w :=
  affineDeligneLusztigPoints_nonempty_iff_of_forall_mk_eq fun x hx ↦ by
    obtain ⟨g, -, hg⟩ := hw x hx
    rw [← hg, twistedConjugate_apply, TwistedConjClasses.mk_inv_mul_mul]

/-- **A single orbit.** If every element of `I w I` is `σ`-conjugate to `w` by an element of `I`,
the `σ`-centralizer of `b` acts transitively on the point locus for `b` and `w`. -/
theorem isPretransitive_affineDeligneLusztigSubMulAction
    (hw : ∀ x ∈ DoubleCoset.doubleCoset w I I, ∃ g ∈ I, σ.twistedConjugate x g = w) (b : H) :
    MulAction.IsPretransitive (@MulAction.stabilizer H H _ σ.twistedConjAction b)
      (affineDeligneLusztigSubMulAction σ I b w) where
  exists_smul_eq := by
    rintro ⟨q, hq⟩ ⟨q', hq'⟩
    rw [mem_affineDeligneLusztigSubMulAction_iff] at hq hq'
    obtain ⟨g, hg, rfl⟩ := exists_twistedConjugate_eq_of_mem_affineDeligneLusztigPoints hw hq
    obtain ⟨h, hh, rfl⟩ := exists_twistedConjugate_eq_of_mem_affineDeligneLusztigPoints hw hq'
    -- `h * g⁻¹` centralizes `b`, since `g` and `h` conjugate `b` to the same element
    refine ⟨⟨h * g⁻¹, ?_⟩, Subtype.ext ?_⟩
    · rw [stabilizer_twistedConjAction]
      exact (twistedConjugate_eq_twistedConjugate_iff σ b h g).mp (hh.trans hg.symm)
    · rw [SubMulAction.val_smul, Subgroup.mk_smul, MulAction.Quotient.smul_mk, smul_eq_mul,
        inv_mul_cancel_right]

/-- If `I` is contained in its image under `σ`, then every element of `I w I` is `σ`-conjugate by an
element of `I` to an element of `I w`. -/
theorem exists_twistedConjugate_eq_mul_of_mem_doubleCoset (hI : I ≤ I.map σ) {x : H}
    (hx : x ∈ DoubleCoset.doubleCoset w I I) :
    ∃ g ∈ I, ∃ y ∈ I, σ.twistedConjugate x g = y * w := by
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_twistedCell_iff.mp (doubleCoset_subset_twistedCell hI hx)
  exact ⟨z⁻¹, I.inv_mem hz, z * y, I.mul_mem hz hy, by simp [mul_assoc]⟩

/-- If every element of `I w` is `σ`-conjugate to `w` by an element of `I`
(`TauCeti.ADLV.LangSurjOn`), and `I` is contained in its image under `σ`, then the same holds for
every element of `I w I`. -/
theorem exists_twistedConjugate_eq_of_mem_doubleCoset (hI : I ≤ I.map σ)
    (hw : LangSurjOn σ {w} I) {x : H} (hx : x ∈ DoubleCoset.doubleCoset w I I) :
    ∃ g ∈ I, σ.twistedConjugate x g = w := by
  obtain ⟨g₁, hg₁, y, hy, h₁⟩ := exists_twistedConjugate_eq_mul_of_mem_doubleCoset hI hx
  obtain ⟨g₂, hg₂, h₂⟩ := langSurjOn_iff.mp hw w rfl y hy
  exact ⟨g₁ * g₂, I.mul_mem hg₁ hg₂, by rw [← twistedConjugate_twistedConjugate, h₁, h₂]⟩

/-- If the Lang map `x ↦ x⁻¹ * σ x` sends `I` onto `I`, then every element of `I = I 1 I` is
`σ`-conjugate to `1` by an element of `I`. -/
theorem exists_twistedConjugate_eq_one_of_surjOn
    (hLang : Set.SurjOn (fun x ↦ x⁻¹ * σ x) (I : Set H) I) {x : H}
    (hx : x ∈ DoubleCoset.doubleCoset 1 I I) : ∃ g ∈ I, σ.twistedConjugate x g = 1 := by
  rw [doubleCoset_one_self] at hx
  obtain ⟨g, hg, rfl⟩ := hLang hx
  exact ⟨g⁻¹, I.inv_mem hg, by simp⟩

end Cell

section Rational

variable {G : Type*} [Group G] {ι : G →* H}

/-- Let the image of `ι : G → H` be the subgroup of elements fixed by `σ`. If the Lang map
`x ↦ x⁻¹ * σ x` sends `I` onto `I`, the points of the locus for `b = w = 1` are the cosets of the
elements `ι x`. -/
theorem range_mapComap_eq_affineDeligneLusztigPoints_one_one (hι : ι.range = fixedSubgroup σ)
    (hLang : Set.SurjOn (fun x ↦ x⁻¹ * σ x) (I : Set H) I) :
    Set.range (QuotientGroup.mapComap ι I) = affineDeligneLusztigPoints σ I 1 1 := by
  ext q
  constructor
  · rintro ⟨q, rfl⟩
    induction q using QuotientGroup.induction_on with | H x =>
    have hx : σ (ι x) = ι x := mem_fixedSubgroup.mp (hι ▸ ⟨x, rfl⟩)
    refine mem_affineDeligneLusztigPoints_iff.mpr ⟨ι x, ?_, (QuotientGroup.mapComap_mk ι I x).symm⟩
    simp [doubleCoset_one_self, hx]
  · intro hq
    obtain ⟨g, hg, rfl⟩ := exists_twistedConjugate_eq_of_mem_affineDeligneLusztigPoints
      (fun _ ↦ exists_twistedConjugate_eq_one_of_surjOn hLang) hq
    have hgσ : g ∈ fixedSubgroup σ := by
      rw [mem_fixedSubgroup]
      simpa [inv_mul_eq_one, eq_comm (a := g)] using hg
    rw [← hι] at hgσ
    obtain ⟨x, rfl⟩ := hgσ
    exact ⟨x, QuotientGroup.mapComap_mk ι I x⟩

/-- **The locus for `b = w = 1`.** Let `ι : G → H` be a homomorphism whose image is the subgroup
`H^σ` of elements fixed by `σ`. If the Lang map `x ↦ x⁻¹ * σ x` sends `I` onto `I`, the locus is the
space of cosets of `ι⁻¹(I)` in `G`. For the inclusion of `H^σ` this is `H^σ ⧸ I^σ`. -/
noncomputable def quotientComapEquiv (hι : ι.range = fixedSubgroup σ)
    (hLang : Set.SurjOn (fun x ↦ x⁻¹ * σ x) (I : Set H) I) :
    G ⧸ I.comap ι ≃ affineDeligneLusztigPoints σ I 1 1 :=
  (Equiv.ofInjective _ (QuotientGroup.injective_mapComap ι I)).trans
    (Set.equivOfEq (range_mapComap_eq_affineDeligneLusztigPoints_one_one hι hLang))

/-- The bijection sends the coset of `x` to the coset of `ι x`. -/
@[simp]
theorem coe_quotientComapEquiv_mk (hι : ι.range = fixedSubgroup σ)
    (hLang : Set.SurjOn (fun x ↦ x⁻¹ * σ x) (I : Set H) I) (x : G) :
    (quotientComapEquiv hι hLang (x : G ⧸ I.comap ι) : H ⧸ I) = (ι x : H ⧸ I) := by
  simp [quotientComapEquiv]

/-- The bijection intertwines left translation by `x` with left translation by `ι x`. -/
@[simp]
theorem coe_quotientComapEquiv_smul (hι : ι.range = fixedSubgroup σ)
    (hLang : Set.SurjOn (fun x ↦ x⁻¹ * σ x) (I : Set H) I) (x : G) (q : G ⧸ I.comap ι) :
    (quotientComapEquiv hι hLang (x • q) : H ⧸ I) =
      ι x • (quotientComapEquiv hι hLang q : H ⧸ I) := by
  simp [quotientComapEquiv]

end Rational

end TauCeti.ADLV
