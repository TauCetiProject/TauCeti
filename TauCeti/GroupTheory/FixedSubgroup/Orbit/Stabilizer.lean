/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FixedSubgroup.Orbit.Basic
public import TauCeti.GroupTheory.TwistedConjClasses
import Mathlib.Tactic.Group

/-!
# Fixed points in an orbit, classified by the stabilizer

Let a group `G` act on a set `X`, let `σ` be an endomorphism of `G`, let `φ : X → X` be
`σ`-equivariant, and let `x₀` be a point fixed by `φ`, with stabilizer `S`. Then `σ` maps `S` into
itself (`MulActionHom.stabilizerEnd`). A translate `g • x₀` is fixed by `φ` exactly when its Lang
value `g⁻¹ * σ g` lies in `S`, and its twisted conjugacy class in `H¹(σ, S)` depends only on the
orbit of `g • x₀` under the subgroup `G^σ` of elements fixed by `σ`
(`MulActionHom.fixedPointsClass`). This class determines the orbit
(`MulActionHom.fixedPointsClass_injective`). Every class occurs exactly when the Lang map
`g ↦ g⁻¹ * σ g` of `G` takes every value in `S` (`MulActionHom.fixedPointsClass_surjective_iff`),
for instance when it is surjective. Then the `G^σ`-orbits of the points of the orbit of `x₀` fixed
by `φ` correspond bijectively to `H¹(σ, S)` (`MulActionHom.fixedPointsClassEquiv`).

Let `T` be a normal subgroup of `S` that `σ` maps into itself, such that for every `b : S` the
Lang map of the twisted endomorphism `s ↦ b * σ s * b⁻¹` takes every value in `T`. Then the
component-group lemma `MonoidHom.TwistedConjClasses.map_mk'_bijective` identifies `H¹(σ, S)`
with `H¹(σ, S ⧸ T)`. So the orbits above correspond bijectively to `H¹(σ, S ⧸ T)`, the orbit of
`g • x₀` going to the class of the image of `g⁻¹ * σ g` in `S ⧸ T`
(`MulActionHom.fixedPointsQuotientClassEquiv`).

For `b = 1`, `MulActionHom.fixedPointsFiberEquiv` describes the same orbits as the classes of
`H¹(σ, S)` over the trivial class of `H¹(σ, G)`, all of which are trivial there
(`MulActionHom.map_fixedPointsClass`). It does so through the inner twists `φ.innerTwist 1` and
`(MulAut.conj 1).comp σ`, which agree with `φ` and `σ` only propositionally, and through an
abstract group identified with the stabilizer. Here the orbits are those of `G^σ` on the points
fixed by `φ` itself, and the classes are those of the stabilizer as a subgroup of `G`.

Finally, conjugation by `g` identifies the stabilizer of the fixed point `g • x₀` in `G^σ` with
the subgroup of `S` fixed by the inner twist `s ↦ b * σ s * b⁻¹` by `b = g⁻¹ * σ g`
(`MulActionHom.stabilizerFixedSubgroupMulEquiv`).

The intended application is the classification of rational maximal tori. Let `G` be the group of
points of a connected reductive group over an algebraic closure of a finite field, `σ` its
Frobenius endomorphism, `X` the set of maximal tori with `G` acting by conjugation, `φ` the action
of Frobenius on tori and `x₀` a Frobenius-stable maximal torus `T₀`. Then `S` is the normalizer
`N(T₀)`, the fixed points of `φ` in the single orbit `X` are the Frobenius-stable maximal tori,
the subgroup `T` is `T₀` itself and `S ⧸ T` is the Weyl group `W`. The hypotheses on `G` and on
`T₀` are Lang's theorem for `G` and for `T₀` with its twisted Frobenius endomorphisms. The
bijection above is then the bijection from the classes of Frobenius-stable maximal tori under
the finite group `G^σ` to the `σ`-conjugacy classes of `W`, sending the torus `g T₀ g⁻¹` to the
class of the image of `g⁻¹ * σ g` in `W`, its *type*. The stabilizer `N(g T₀ g⁻¹)^σ` is
identified with the twisted fixed points of `N(T₀)`.

## Main declarations

* `MulActionHom.stabilizerEnd`: the endomorphism of the stabilizer of a fixed point induced
  by `σ`.
* `MulActionHom.mk_stabilizerEnd_eq_mk_iff`: the Lang values of `g` and `h` are twisted conjugate
  in the stabilizer exactly when `g • x₀` and `h • x₀` lie in one orbit of `G^σ`.
* `MulActionHom.fixedPointsClass`: the class in `H¹(σ, S)` of a `G^σ`-orbit of fixed points in the
  orbit of `x₀`, with its value `MulActionHom.fixedPointsClass_mk` and its injectivity
  `MulActionHom.fixedPointsClass_injective`.
* `MulActionHom.fixedPointsClass_surjective_iff`: every class occurs exactly when the Lang map of
  `σ` takes every value in `S`.
* `MulActionHom.fixedPointsClassEquiv`: the bijection when the Lang map of `σ` takes every value
  in `S`, for instance when it is surjective.
* `MulActionHom.fixedPointsQuotientClassEquiv`: the bijection with the classes of a quotient
  `S ⧸ T` of the stabilizer.
* `MulActionHom.stabilizerFixedSubgroupMulEquiv`: the stabilizer of a fixed point in `G^σ`.

## References

* O. Dudas and J. Michel, *Lectures on finite reductive groups and their representations*
  (2015), §7.2 and Proposition 7.10.
* P. Deligne and G. Lusztig, *Representations of reductive groups over finite fields*, Ann. of
  Math. 103 (1976), §1.
-/

public section

open TauCeti MulAction

namespace MulActionHom

open MonoidHom

variable {G X : Type*} [Group G] [MulAction G X] {σ : G →* G} {φ : X →ₑ[σ] X} {x₀ : X}

/-! ### The endomorphism of the stabilizer -/

/-- The endomorphism `σ` maps the stabilizer of a point fixed by a `σ`-equivariant map into
itself. -/
theorem stabilizer_le_comap_stabilizer (hx₀ : φ x₀ = x₀) :
    stabilizer G x₀ ≤ (stabilizer G x₀).comap σ := fun s hs ↦ by
  rw [Subgroup.mem_comap, mem_stabilizer_iff, ← hx₀, ← map_smulₛₗ, mem_stabilizer_iff.mp hs]

/-- The endomorphism of the stabilizer of a point `x₀` fixed by a `σ`-equivariant map, induced
by `σ`. -/
def stabilizerEnd (hx₀ : φ x₀ = x₀) : stabilizer G x₀ →* stabilizer G x₀ :=
  (σ.comp (stabilizer G x₀).subtype).codRestrict (stabilizer G x₀) fun s ↦
    stabilizer_le_comap_stabilizer hx₀ s.property

/-- The endomorphism of the stabilizer induced by `σ` is `σ` on the underlying elements. -/
@[simp]
theorem coe_stabilizerEnd_apply (hx₀ : φ x₀ = x₀) (s : stabilizer G x₀) :
    (stabilizerEnd hx₀ s : G) = σ s :=
  (rfl)

/-- The inclusion of the stabilizer intertwines the endomorphism it inherits with `σ`. -/
theorem subtype_comp_stabilizerEnd (hx₀ : φ x₀ = x₀) :
    (stabilizer G x₀).subtype.comp (stabilizerEnd hx₀) = σ.comp (stabilizer G x₀).subtype :=
  MonoidHom.ext fun s ↦ coe_stabilizerEnd_apply hx₀ s

/-! ### Fixed points and twisted conjugacy classes of the stabilizer -/

/-- **Orbits of fixed points and twisted conjugacy in the stabilizer.** Let `g • x₀` and
`h • x₀` be translates of `x₀` whose Lang values lie in the stabilizer of `x₀`. These Lang values
are twisted conjugate in the stabilizer exactly when some element fixed by `σ` carries `h • x₀` to
`g • x₀`. -/
theorem mk_stabilizerEnd_eq_mk_iff (hx₀ : φ x₀ = x₀) {g h : G}
    (hg : g⁻¹ * σ g ∈ stabilizer G x₀) (hh : h⁻¹ * σ h ∈ stabilizer G x₀) :
    TwistedConjClasses.mk (stabilizerEnd hx₀) ⟨g⁻¹ * σ g, hg⟩ =
        TwistedConjClasses.mk (stabilizerEnd hx₀) ⟨h⁻¹ * σ h, hh⟩ ↔
      ∃ k ∈ fixedSubgroup σ, k • h • x₀ = g • x₀ := by
  rw [σ.exists_mem_fixedSubgroup_smul_smul_eq_iff, TwistedConjClasses.mk_eq_mk_iff]
  constructor
  · rintro ⟨s, hs⟩
    rw [Subtype.ext_iff] at hs
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_stabilizerEnd_apply] at hs
    refine ⟨(s : G)⁻¹, inv_mem s.property, ?_⟩
    rw [← hs, map_inv, inv_inv]
  · rintro ⟨n, hn, hLang⟩
    refine ⟨⟨n, hn⟩⁻¹, Subtype.ext ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_stabilizerEnd_apply, map_inv, inv_inv]
    exact hLang

/-- If a point fixed by `φ` is the translate `g • x₀` of a point `x₀` fixed by `φ`, the Lang value
`g⁻¹ * σ g` lies in the stabilizer of `x₀`. -/
theorem inv_mul_mem_stabilizer_of_coe_eq_smul (hx₀ : φ x₀ = x₀) {p : φ.fixedPoints} {g : G}
    (hp : (p : X) = g • x₀) : g⁻¹ * σ g ∈ stabilizer G x₀ :=
  (φ.map_smul_eq_smul_iff_mem_stabilizer hx₀ g).mp (hp ▸ φ.mem_fixedPoints.mp p.property)

/-- A `G^σ`-orbit of points fixed by `φ` that lies in the orbit of `x₀` is the orbit of a
translate `g • x₀`. -/
private theorem exists_smul_rep
    (q : {q : orbitRel.Quotient (fixedSubgroup σ) φ.fixedPoints //
      φ.fixedPoints.orbitRelQuotientMap q = Quotient.mk (orbitRel G X) x₀}) :
    ∃ (g : G) (p : φ.fixedPoints), q.val = Quotient.mk _ p ∧ (p : X) = g • x₀ := by
  obtain ⟨q, hq⟩ := q
  induction q using Quotient.inductionOn with | h p =>
  rw [SubMulAction.orbitRelQuotientMap_mk,
    TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq] at hq
  obtain ⟨g, hg⟩ := hq
  exact ⟨g⁻¹, p, rfl, by rw [← hg, inv_smul_smul]⟩

/-- The orbit of a translate `g • x₀` fixed by `φ` lies over the orbit of `x₀`. -/
private theorem orbitRelQuotientMap_mk_eq {p : φ.fixedPoints} {g : G} (hp : (p : X) = g • x₀) :
    φ.fixedPoints.orbitRelQuotientMap (Quotient.mk _ p) = Quotient.mk (orbitRel G X) x₀ := by
  rw [SubMulAction.orbitRelQuotientMap_mk, hp]
  exact orbitRel.Quotient.quotient_smul_eq

/-- **The twisted conjugacy class of a fixed point.** For a point `x₀` fixed by `φ`, the class in
`H¹(σ, S)`, for `S` the stabilizer of `x₀`, attached to a `G^σ`-orbit of points fixed by `φ` in the
`G`-orbit of `x₀`: the orbit of `g • x₀` goes to the class of the Lang value `g⁻¹ * σ g`
(`MulActionHom.fixedPointsClass_mk`). -/
noncomputable def fixedPointsClass (hx₀ : φ x₀ = x₀)
    (q : {q : orbitRel.Quotient (fixedSubgroup σ) φ.fixedPoints //
      φ.fixedPoints.orbitRelQuotientMap q = Quotient.mk (orbitRel G X) x₀}) :
    (stabilizerEnd hx₀).TwistedConjClasses :=
  TwistedConjClasses.mk _ ⟨(exists_smul_rep q).choose⁻¹ * σ (exists_smul_rep q).choose,
    inv_mul_mem_stabilizer_of_coe_eq_smul hx₀ (exists_smul_rep q).choose_spec.choose_spec.2⟩

/-- The class attached to the orbit of a fixed point `p = g • x₀` is the class of the Lang value
`g⁻¹ * σ g`. -/
theorem fixedPointsClass_mk (hx₀ : φ x₀ = x₀) {p : φ.fixedPoints} {g : G}
    (hp : (p : X) = g • x₀)
    (h : φ.fixedPoints.orbitRelQuotientMap (Quotient.mk _ p) = Quotient.mk (orbitRel G X) x₀) :
    fixedPointsClass hx₀ ⟨Quotient.mk _ p, h⟩ =
      TwistedConjClasses.mk _ ⟨g⁻¹ * σ g, inv_mul_mem_stabilizer_of_coe_eq_smul hx₀ hp⟩ := by
  obtain ⟨p', hq, hp'⟩ := (exists_smul_rep (φ := φ) ⟨Quotient.mk _ p, h⟩).choose_spec
  refine (mk_stabilizerEnd_eq_mk_iff hx₀ _ _).mpr ?_
  obtain ⟨k, hk, hkx⟩ := φ.fixedPoints.quotientMk_eq_quotientMk_iff_exists_mem_smul_eq.mp hq
  exact ⟨k, hk, by rw [← hp, ← hp', hkx]⟩

/-- The class of the `G^σ`-orbit of the fixed point `x₀` itself is the class of `1`. -/
theorem fixedPointsClass_self (hx₀ : φ x₀ = x₀) {p : φ.fixedPoints} (hp : (p : X) = x₀)
    (h : φ.fixedPoints.orbitRelQuotientMap (Quotient.mk _ p) = Quotient.mk (orbitRel G X) x₀) :
    fixedPointsClass hx₀ ⟨Quotient.mk _ p, h⟩ = TwistedConjClasses.mk _ 1 := by
  rw [fixedPointsClass_mk hx₀ (g := 1) (by rw [hp, one_smul]) h]
  exact congrArg _ (Subtype.ext (by simp))

/-- The class of a `G^σ`-orbit of fixed points in the orbit of `x₀` becomes trivial in `H¹(σ, G)`:
its Lang value is the Lang value of an element of `G`. -/
theorem map_fixedPointsClass (hx₀ : φ x₀ = x₀)
    (q : {q : orbitRel.Quotient (fixedSubgroup σ) φ.fixedPoints //
      φ.fixedPoints.orbitRelQuotientMap q = Quotient.mk (orbitRel G X) x₀}) :
    TwistedConjClasses.map (stabilizer G x₀).subtype (subtype_comp_stabilizerEnd hx₀)
      (fixedPointsClass hx₀ q) = TwistedConjClasses.mk σ 1 := by
  obtain ⟨q, hq⟩ := q
  obtain ⟨g, p, rfl, hp⟩ := exists_smul_rep ⟨q, hq⟩
  rw [fixedPointsClass_mk hx₀ hp, TwistedConjClasses.map_mk, Subgroup.coe_subtype,
    ← TwistedConjClasses.mk_inv_mul_mul g 1, mul_one]

/-- **The class determines the orbit.** Two `G^σ`-orbits of points fixed by `φ` in the orbit of
`x₀` with the same class in `H¹(σ, S)` are equal. -/
theorem fixedPointsClass_injective (hx₀ : φ x₀ = x₀) :
    Function.Injective (fixedPointsClass (φ := φ) hx₀) := by
  rintro ⟨q, hq⟩ ⟨q', hq'⟩ hqq'
  obtain ⟨g, p, rfl, hp⟩ := exists_smul_rep ⟨q, hq⟩
  obtain ⟨h, p', rfl, hp'⟩ := exists_smul_rep ⟨q', hq'⟩
  rw [fixedPointsClass_mk hx₀ hp, fixedPointsClass_mk hx₀ hp', mk_stabilizerEnd_eq_mk_iff] at hqq'
  obtain ⟨k, hk, hkx⟩ := hqq'
  exact Subtype.ext (φ.fixedPoints.quotientMk_eq_quotientMk_iff_exists_mem_smul_eq.mpr
    ⟨k⁻¹, inv_mem hk, by rw [hp, hp', ← hkx, inv_smul_smul]⟩)

/-- **Every class occurs.** If the Lang map `g ↦ g⁻¹ * σ g` of `G` takes every value in the
stabilizer `S` of `x₀`, for instance if it is surjective, every class in `H¹(σ, S)` is the class of
a `G^σ`-orbit of points fixed by `φ` in the orbit of `x₀`. -/
theorem fixedPointsClass_surjective (hx₀ : φ x₀ = x₀)
    (hσ : (stabilizer G x₀ : Set G) ⊆ Set.range fun g : G ↦ g⁻¹ * σ g) :
    Function.Surjective (fixedPointsClass (φ := φ) hx₀) := by
  intro c
  obtain ⟨s, rfl⟩ := TwistedConjClasses.mk_surjective _ c
  obtain ⟨g, hgs⟩ := hσ s.property
  have hgs : g⁻¹ * σ g = s := hgs
  let p : φ.fixedPoints := ⟨g • x₀, φ.mem_fixedPoints.mpr
    ((φ.map_smul_eq_smul_iff_mem_stabilizer hx₀ g).mpr (hgs ▸ s.property))⟩
  exact ⟨⟨_, orbitRelQuotientMap_mk_eq (p := p) rfl⟩,
    (fixedPointsClass_mk hx₀ (p := p) rfl _).trans (congrArg _ (Subtype.ext hgs))⟩

/-- Every class in `H¹(σ, S)` is the class of a `G^σ`-orbit of points fixed by `φ` in the orbit of
`x₀` exactly when the Lang map `g ↦ g⁻¹ * σ g` of `G` takes every value in the stabilizer `S`. -/
theorem fixedPointsClass_surjective_iff (hx₀ : φ x₀ = x₀) :
    Function.Surjective (fixedPointsClass (φ := φ) hx₀) ↔
      (stabilizer G x₀ : Set G) ⊆ Set.range fun g : G ↦ g⁻¹ * σ g := by
  refine ⟨fun hsurj s hs ↦ ?_, fixedPointsClass_surjective hx₀⟩
  obtain ⟨q, hq⟩ := hsurj (TwistedConjClasses.mk _ ⟨s, hs⟩)
  obtain ⟨g, p, hqp, hp⟩ := exists_smul_rep q
  obtain ⟨q, hq'⟩ := q
  obtain rfl := hqp
  rw [fixedPointsClass_mk hx₀ hp, TwistedConjClasses.mk_eq_mk_iff] at hq
  obtain ⟨x, hx⟩ := hq
  rw [Subtype.ext_iff] at hx
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_stabilizerEnd_apply] at hx
  have hs' : s = (x : G)⁻¹ * (g⁻¹ * σ g) * σ x := by rw [← hx]; group
  refine ⟨g * x, ?_⟩
  simp only [hs', mul_inv_rev, map_mul]
  group

/-- **Fixed points in an orbit and `H¹` of the stabilizer.** Let `x₀` be a point fixed by a
`σ`-equivariant map `φ`, with stabilizer `S`. If the Lang map `g ↦ g⁻¹ * σ g` of `G` takes every
value in `S`, for instance if it is surjective, the `G^σ`-orbits of the points fixed by `φ` in the
`G`-orbit of `x₀` correspond bijectively to the twisted conjugacy classes `H¹(σ, S)`. The orbit of
`g • x₀` corresponds to the class of `g⁻¹ * σ g`. -/
noncomputable def fixedPointsClassEquiv (hx₀ : φ x₀ = x₀)
    (hσ : (stabilizer G x₀ : Set G) ⊆ Set.range fun g : G ↦ g⁻¹ * σ g) :
    {q : orbitRel.Quotient (fixedSubgroup σ) φ.fixedPoints //
      φ.fixedPoints.orbitRelQuotientMap q = Quotient.mk (orbitRel G X) x₀} ≃
      (stabilizerEnd hx₀).TwistedConjClasses :=
  Equiv.ofBijective _ ⟨fixedPointsClass_injective hx₀, fixedPointsClass_surjective hx₀ hσ⟩

/-- The bijection `fixedPointsClassEquiv` is the map `fixedPointsClass`. -/
@[simp]
theorem fixedPointsClassEquiv_apply (hx₀ : φ x₀ = x₀)
    (hσ : (stabilizer G x₀ : Set G) ⊆ Set.range fun g : G ↦ g⁻¹ * σ g)
    (q : {q : orbitRel.Quotient (fixedSubgroup σ) φ.fixedPoints //
      φ.fixedPoints.orbitRelQuotientMap q = Quotient.mk (orbitRel G X) x₀}) :
    fixedPointsClassEquiv hx₀ hσ q = fixedPointsClass hx₀ q :=
  (rfl)

/-- The inverse of `fixedPointsClassEquiv` sends the class of `s` to the orbit of a fixed point
`p = g • x₀`, for every `g` with Lang value `g⁻¹ * σ g = s`. -/
theorem coe_fixedPointsClassEquiv_symm_mk (hx₀ : φ x₀ = x₀)
    (hσ : (stabilizer G x₀ : Set G) ⊆ Set.range fun g : G ↦ g⁻¹ * σ g) {s : stabilizer G x₀} {g : G}
    (hgs : g⁻¹ * σ g = s) {p : φ.fixedPoints} (hp : (p : X) = g • x₀) :
    ((fixedPointsClassEquiv hx₀ hσ).symm (TwistedConjClasses.mk _ s)).val = Quotient.mk _ p := by
  have h : (fixedPointsClassEquiv hx₀ hσ).symm (TwistedConjClasses.mk _ s) =
      ⟨Quotient.mk _ p, orbitRelQuotientMap_mk_eq hp⟩ := by
    rw [Equiv.symm_apply_eq, fixedPointsClassEquiv_apply, fixedPointsClass_mk hx₀ hp]
    exact congrArg _ (Subtype.ext hgs.symm)
  rw [h]

/-! ### Classes in a quotient of the stabilizer -/

section Quotient

variable (T : Subgroup (stabilizer G x₀)) [T.Normal]

/-- **Fixed points in an orbit and `H¹` of a quotient of the stabilizer.** Let `x₀` be a point
fixed by a `σ`-equivariant map `φ`, with stabilizer `S`, and let `T` be a normal subgroup of `S`
mapped into itself by `σ`. Suppose that the Lang map `g ↦ g⁻¹ * σ g` of `G` takes every value in
`S`, and that for every `b : S` each element of `T` is a value `s * (b * σ s * b⁻¹)⁻¹` with
`s : S`. Then the `G^σ`-orbits of the points fixed by `φ` in the `G`-orbit of `x₀` correspond
bijectively to the twisted conjugacy classes of the endomorphism of `S ⧸ T` induced by `σ`. The
orbit of `g • x₀` corresponds to the class of the image of `g⁻¹ * σ g` in `S ⧸ T`. -/
noncomputable def fixedPointsQuotientClassEquiv (hx₀ : φ x₀ = x₀)
    (hσ : (stabilizer G x₀ : Set G) ⊆ Set.range fun g : G ↦ g⁻¹ * σ g)
    (hT : T ≤ T.comap (stabilizerEnd hx₀))
    (hLang : ∀ b : stabilizer G x₀, (T : Set (stabilizer G x₀)) ⊆
      Set.range (commutatorMap ((MulAut.conj b : stabilizer G x₀ →* stabilizer G x₀).comp
        (stabilizerEnd hx₀)))) :
    {q : orbitRel.Quotient (fixedSubgroup σ) φ.fixedPoints //
      φ.fixedPoints.orbitRelQuotientMap q = Quotient.mk (orbitRel G X) x₀} ≃
      (QuotientGroup.map T T (stabilizerEnd hx₀) hT).TwistedConjClasses :=
  (fixedPointsClassEquiv hx₀ hσ).trans
    (Equiv.ofBijective _ (TwistedConjClasses.map_mk'_bijective T hT hLang))

variable {T}

/-- The bijection `fixedPointsQuotientClassEquiv` sends the orbit of a fixed point `p = g • x₀`
to the class of the image of its Lang value `g⁻¹ * σ g` in `S ⧸ T`. -/
theorem fixedPointsQuotientClassEquiv_mk (hx₀ : φ x₀ = x₀)
    (hσ : (stabilizer G x₀ : Set G) ⊆ Set.range fun g : G ↦ g⁻¹ * σ g)
    (hT : T ≤ T.comap (stabilizerEnd hx₀))
    (hLang : ∀ b : stabilizer G x₀, (T : Set (stabilizer G x₀)) ⊆
      Set.range (commutatorMap ((MulAut.conj b : stabilizer G x₀ →* stabilizer G x₀).comp
        (stabilizerEnd hx₀))))
    {p : φ.fixedPoints} {g : G} (hp : (p : X) = g • x₀)
    (h : φ.fixedPoints.orbitRelQuotientMap (Quotient.mk _ p) = Quotient.mk (orbitRel G X) x₀) :
    fixedPointsQuotientClassEquiv T hx₀ hσ hT hLang ⟨Quotient.mk _ p, h⟩ =
      TwistedConjClasses.mk _ (QuotientGroup.mk (s := T)
        ⟨g⁻¹ * σ g, inv_mul_mem_stabilizer_of_coe_eq_smul hx₀ hp⟩) := by
  simp only [fixedPointsQuotientClassEquiv, Equiv.trans_apply, fixedPointsClassEquiv_apply,
    fixedPointsClass_mk hx₀ hp h, Equiv.ofBijective_apply, TwistedConjClasses.map_mk,
    QuotientGroup.mk'_apply]

/-- The inverse of `fixedPointsQuotientClassEquiv` sends the class of the image of `s` in `S ⧸ T`
to the orbit of a fixed point `p = g • x₀`, for every `g` with Lang value `g⁻¹ * σ g = s`. -/
theorem coe_fixedPointsQuotientClassEquiv_symm_mk (hx₀ : φ x₀ = x₀)
    (hσ : (stabilizer G x₀ : Set G) ⊆ Set.range fun g : G ↦ g⁻¹ * σ g)
    (hT : T ≤ T.comap (stabilizerEnd hx₀))
    (hLang : ∀ b : stabilizer G x₀, (T : Set (stabilizer G x₀)) ⊆
      Set.range (commutatorMap ((MulAut.conj b : stabilizer G x₀ →* stabilizer G x₀).comp
        (stabilizerEnd hx₀))))
    {s : stabilizer G x₀} {g : G} (hgs : g⁻¹ * σ g = s) {p : φ.fixedPoints}
    (hp : (p : X) = g • x₀) :
    ((fixedPointsQuotientClassEquiv T hx₀ hσ hT hLang).symm
        (TwistedConjClasses.mk _ (QuotientGroup.mk (s := T) s))).val = Quotient.mk _ p := by
  have h : (fixedPointsQuotientClassEquiv T hx₀ hσ hT hLang).symm
      (TwistedConjClasses.mk _ (QuotientGroup.mk (s := T) s)) =
      ⟨Quotient.mk _ p, orbitRelQuotientMap_mk_eq hp⟩ := by
    rw [Equiv.symm_apply_eq, fixedPointsQuotientClassEquiv_mk hx₀ hσ hT hLang hp]
    exact congrArg _ (congrArg _ (Subtype.ext hgs.symm))
  rw [h]

end Quotient

/-! ### Stabilizers of fixed points -/

/-- **The stabilizer of a fixed translate.** Let `g • x₀` be a translate of `x₀` whose Lang value
`b = g⁻¹ * σ g` lies in the stabilizer `S` of `x₀`. Conjugation by `g⁻¹` identifies the
stabilizer of `g • x₀` in `G^σ` with the subgroup of `S` fixed by the inner twist
`s ↦ b * σ s * b⁻¹`. -/
def stabilizerFixedSubgroupMulEquiv (hx₀ : φ x₀ = x₀) {g : G}
    (hg : g⁻¹ * σ g ∈ stabilizer G x₀) :
    stabilizer (fixedSubgroup σ) (g • x₀) ≃*
      fixedSubgroup ((MulAut.conj (⟨g⁻¹ * σ g, hg⟩ : stabilizer G x₀) :
        stabilizer G x₀ →* stabilizer G x₀).comp (stabilizerEnd hx₀)) where
  toFun k := ⟨⟨g⁻¹ * k * g, by
      have hk := mem_stabilizer_iff.mp k.property
      rw [Subgroup.smul_def] at hk
      rw [mem_stabilizer_iff, mul_smul, mul_smul, hk, inv_smul_smul]⟩, by
      refine mem_fixedSubgroup.mpr (Subtype.ext ?_)
      simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, MulAut.conj_apply, Subgroup.coe_mul,
        Subgroup.coe_inv, coe_stabilizerEnd_apply, map_mul, map_inv,
        mem_fixedSubgroup.mp (k : fixedSubgroup σ).property]
      group⟩
  invFun s := ⟨⟨g * s * g⁻¹, by
      have hs := congrArg Subtype.val (mem_fixedSubgroup.mp s.property)
      simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, MulAut.conj_apply,
        Subgroup.coe_mul, Subgroup.coe_inv, coe_stabilizerEnd_apply] at hs
      rw [mem_fixedSubgroup, map_mul, map_mul, map_inv]
      calc σ g * σ s * (σ g)⁻¹ = g * (g⁻¹ * σ g * σ s * (g⁻¹ * σ g)⁻¹) * g⁻¹ := by group
        _ = g * s * g⁻¹ := by rw [hs]⟩, by
      rw [mem_stabilizer_iff, Subgroup.mk_smul, mul_smul, mul_smul, inv_smul_smul,
        mem_stabilizer_iff.mp (s : stabilizer G x₀).property]⟩
  left_inv k := by
    ext
    simp only
    group
  right_inv s := by
    ext
    simp only
    group
  map_mul' k k' := by
    ext
    simp only [Subgroup.coe_mul]
    group

/-- The identification `stabilizerFixedSubgroupMulEquiv` is conjugation by `g⁻¹`. -/
@[simp]
theorem coe_stabilizerFixedSubgroupMulEquiv_apply (hx₀ : φ x₀ = x₀) {g : G}
    (hg : g⁻¹ * σ g ∈ stabilizer G x₀) (k : stabilizer (fixedSubgroup σ) (g • x₀)) :
    ((stabilizerFixedSubgroupMulEquiv hx₀ hg k : stabilizer G x₀) : G) = g⁻¹ * k * g :=
  (rfl)

/-- The inverse of `stabilizerFixedSubgroupMulEquiv` is conjugation by `g`. -/
@[simp]
theorem coe_stabilizerFixedSubgroupMulEquiv_symm_apply (hx₀ : φ x₀ = x₀) {g : G}
    (hg : g⁻¹ * σ g ∈ stabilizer G x₀)
    (s : fixedSubgroup ((MulAut.conj (⟨g⁻¹ * σ g, hg⟩ : stabilizer G x₀) :
      stabilizer G x₀ →* stabilizer G x₀).comp (stabilizerEnd hx₀))) :
    (((stabilizerFixedSubgroupMulEquiv hx₀ hg).symm s : fixedSubgroup σ) : G) =
      g * (s : stabilizer G x₀) * g⁻¹ :=
  (rfl)

end MulActionHom
