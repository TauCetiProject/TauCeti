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
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.GroupTheory.FixedSubgroup.InnerTwist
import TauCeti.GroupTheory.QuotientGroup.Congr

/-!
# The locus without modification

Let `σ` be an endomorphism of a group `H`, let `I` be a subgroup and let `b : H`. For `w = 1` and a
`σ`-stable `I`, the point locus `affineDeligneLusztigPoints σ I b 1` consists of the cosets `gI`
with `g⁻¹ * b * σ g ∈ I`. Suppose that `H = G(L)` and `I = 𝒢(𝒪_L)`, for a reductive group `G` over
a local field, an integral model `𝒢` of `G` and the completed maximal unramified extension `L` with
its Frobenius `σ`. Then these cosets are the `𝒢`-lattices on which `b σ` is an isomorphism, that
is, the points of the moduli space of local shtukas without legs.

This file describes the locus when every element of `I` is a value `x⁻¹ * σ x` of the Lang map with
`x ∈ I`. For the integral points of a smooth group scheme with connected fibres this is Lang's
theorem. Every point of the locus is then the coset of an element `g` with `g⁻¹ * b * σ g = 1`. So
the locus is empty unless `b` is `σ`-conjugate to `1`, the `σ`-centralizer of `b` acts transitively
on it, and for `b = 1` it is the coset space `H^σ ⧸ I^σ` of the elements fixed by `σ`.

Without the hypothesis on `I` transitivity fails: a level with a disconnected group of components
can have a locus with two points on which the `σ`-centralizer acts trivially.

## Main definitions

* `TauCeti.ADLV.quotientComapEquiv`: for `b = w = 1` and a homomorphism `ι : G → H` with image
  `H^σ`, the bijection of `G ⧸ ι⁻¹(I)` with the locus.

## Main results

* `TauCeti.ADLV.mk_mem_affineDeligneLusztigPoints_one_iff`,
  `TauCeti.ADLV.affineDeligneLusztigPoints_one_one`: the locus for `w = 1`, and for `b = w = 1`.
* `TauCeti.ADLV.exists_twistedConjugate_eq_one_of_mem`: every point has a representative `g` with
  `g⁻¹ * b * σ g = 1`.
* `TauCeti.ADLV.nonempty_affineDeligneLusztigPoints_one_iff`: the locus is nonempty exactly when `b`
  is `σ`-conjugate to `1`.
* `TauCeti.ADLV.isPretransitive_affineDeligneLusztigSubMulAction_one`: the `σ`-centralizer of `b`
  acts transitively on the locus.
* `TauCeti.ADLV.range_mapComap_eq_affineDeligneLusztigPoints_one_one`: for `b = w = 1` the points of
  the locus are the cosets of the elements fixed by `σ`.

## References

* P. Scholze and J. Weinstein, *Berkeley Lectures on p-adic Geometry*, Annals of Mathematics
  Studies 207 (2020), Proposition 23.2.1, for shtukas without legs.
* [He14] X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*,
  Ann. of Math. 179 (2014), 367–404, Definition 1.1 for the locus.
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

/-- The point locus for `b = w = 1` consists of the cosets fixed by `σ`. -/
theorem affineDeligneLusztigPoints_one_one (hI : I ≤ I.comap σ) :
    affineDeligneLusztigPoints σ I 1 1 = Function.fixedPoints (σ.cosetMap hI) := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H g =>
    have hσ : Set.MapsTo σ I I := fun _ hx ↦ hI hx
    rw [mk_mem_affineDeligneLusztigPoints_one_iff hσ, mk_mem_fixedPoints_cosetMap_iff,
      twistedConjugate_apply, mul_one]

/-- If the Lang map `x ↦ x⁻¹ * σ x` sends `I` onto `I`, every point of the locus for `b` and `w = 1`
is the coset of an element `g` with `g⁻¹ * b * σ g = 1`. -/
theorem exists_twistedConjugate_eq_one_of_mem
    (hLang : Set.SurjOn (fun x ↦ x⁻¹ * σ x) (I : Set H) I) {q : H ⧸ I}
    (hq : q ∈ affineDeligneLusztigPoints σ I b 1) :
    ∃ g, σ.twistedConjugate b g = 1 ∧ (g : H ⧸ I) = q := by
  obtain ⟨g, hg, rfl⟩ := mem_affineDeligneLusztigPoints_iff.mp hq
  rw [doubleCoset_one_self] at hg
  obtain ⟨x, hx, hxg⟩ := hLang hg
  dsimp only at hxg
  refine ⟨g * x⁻¹, ?_, QuotientGroup.mk_mul_of_mem g (I.inv_mem hx)⟩
  rw [twistedConjugate_mul, ← hxg]
  simp

/-- **Nonemptiness.** If the Lang map `x ↦ x⁻¹ * σ x` sends `I` onto `I`, the point locus for `b`
and `w = 1` is nonempty exactly when `b` is `σ`-conjugate to `1`. -/
theorem nonempty_affineDeligneLusztigPoints_one_iff
    (hLang : Set.SurjOn (fun x ↦ x⁻¹ * σ x) (I : Set H) I) :
    (affineDeligneLusztigPoints σ I b 1).Nonempty ↔
      TwistedConjClasses.mk σ b = TwistedConjClasses.mk σ 1 := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨g, hg, -⟩ := exists_twistedConjugate_eq_one_of_mem hLang hq
    rw [← hg, twistedConjugate_apply, TwistedConjClasses.mk_inv_mul_mul]
  · intro hb
    obtain ⟨g, hg⟩ := TwistedConjClasses.mk_eq_mk_iff.mp hb.symm
    refine ⟨((g⁻¹ : H) : H ⧸ I), mem_affineDeligneLusztigPoints_iff.mpr ⟨g⁻¹, ?_, rfl⟩⟩
    rw [doubleCoset_one_self, twistedConjugate_apply, inv_inv, map_inv, hg]
    exact I.one_mem

/-- **A single orbit.** If the Lang map `x ↦ x⁻¹ * σ x` sends `I` onto `I`, the `σ`-centralizer of
`b` acts transitively on the point locus for `b` and `w = 1`. -/
theorem isPretransitive_affineDeligneLusztigSubMulAction_one
    (hLang : Set.SurjOn (fun x ↦ x⁻¹ * σ x) (I : Set H) I) (b : H) :
    MulAction.IsPretransitive (@MulAction.stabilizer H H _ σ.twistedConjAction b)
      (affineDeligneLusztigSubMulAction σ I b 1) where
  exists_smul_eq := by
    rintro ⟨q, hq⟩ ⟨q', hq'⟩
    rw [mem_affineDeligneLusztigSubMulAction_iff] at hq hq'
    obtain ⟨g, hg, rfl⟩ := exists_twistedConjugate_eq_one_of_mem hLang hq
    obtain ⟨h, hh, rfl⟩ := exists_twistedConjugate_eq_one_of_mem hLang hq'
    -- `h * g⁻¹` centralizes `b`, since `g` and `h` conjugate `b` to the same element
    refine ⟨⟨h * g⁻¹, ?_⟩, Subtype.ext ?_⟩
    · rw [stabilizer_twistedConjAction]
      exact (twistedConjugate_eq_twistedConjugate_iff σ b h g).mp (hh.trans hg.symm)
    · rw [SubMulAction.val_smul, Subgroup.mk_smul, MulAction.Quotient.smul_mk, smul_eq_mul,
        inv_mul_cancel_right]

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
    obtain ⟨g, hg, rfl⟩ := exists_twistedConjugate_eq_one_of_mem hLang hq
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
