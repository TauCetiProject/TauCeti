/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FixedSubgroup.Orbit.Basic
public import TauCeti.GroupTheory.GroupAction.Hom
public import TauCeti.GroupTheory.TwistedConjClasses
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FixedSubgroup.InnerTwist
import TauCeti.GroupTheory.FixedSubgroup.Orbit.Fiber

/-!
# Fixed points in an orbit, classified by the stabilizer

Let a group `G` act on a set `X`, let `σ` be an endomorphism of `G`, let `φ : X → X` be
`σ`-equivariant, and let `x₀` be a point fixed by `φ`, with stabilizer `S`. Then `σ` maps `S` into
itself (`MulActionHom.stabilizerMap`). A translate `g • x₀` is fixed by `φ` exactly when its Lang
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

The class map is `MulActionHom.fixedPointsFiberEquiv` for `b = 1`, which describes the same orbits
as the classes of `H¹(σ, S)` over the trivial class of `H¹(σ, G)`, all of which are trivial there
(`MulActionHom.map_fixedPointsClass`). That equivalence is stated through the inner twists
`φ.innerTwist 1` and `(MulAut.conj 1).comp σ`, which agree with `φ` and `σ` only propositionally;
here they are transported to the orbits of `G^σ` on the points fixed by `φ` itself, and the classes
are those of the stabilizer as a subgroup of `G`.

Finally, conjugation by `g⁻¹` identifies the stabilizer of the fixed point `g • x₀` in `G^σ` with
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

* `MulActionHom.mk_stabilizerMap_eq_mk_iff`: the Lang values of `g` and `h` are twisted conjugate
  in the stabilizer exactly when `g • x₀` and `h • x₀` lie in one orbit of `G^σ`.
* `MulActionHom.fixedPointsClass`: the class in `H¹(σ, S)` of a `G^σ`-orbit of fixed points in the
  orbit of `x₀`, with its value `MulActionHom.fixedPointsClass_mk` and its injectivity
  `MulActionHom.fixedPointsClass_injective`, obtained from `MulActionHom.fixedPointsFiberEquiv`.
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

/-! ### Fixed points and twisted conjugacy classes of the stabilizer -/

/-- If a point fixed by `φ` is the translate `g • x₀` of a point `x₀` fixed by `φ`, the Lang value
`g⁻¹ * σ g` lies in the stabilizer of `x₀`. -/
theorem inv_mul_mem_stabilizer_of_coe_eq_smul (hx₀ : φ x₀ = x₀) {p : φ.fixedPoints} {g : G}
    (hp : (p : X) = g • x₀) : g⁻¹ * σ g ∈ stabilizer G x₀ :=
  (φ.map_smul_eq_smul_iff_mem_stabilizer hx₀ g).mp (hp ▸ φ.mem_fixedPoints.mp p.property)

/-- A point is fixed by the inner twist of `φ` by `1` exactly when it is fixed by `φ`. -/
private theorem mem_fixedPoints_innerTwist_one_iff {x : X} :
    x ∈ φ.fixedPoints ↔ x ∈ (φ.innerTwist 1).fixedPoints := by
  rw [mem_fixedPoints, mem_fixedPoints, innerTwist_apply, one_smul]

/-- `MonoidHom.fixedSubgroup_conj_one_comp`, for the inner twist written with
`MulEquiv.toMonoidHom` as in `MulActionHom.innerTwist`. -/
private theorem fixedSubgroup_eq_fixedSubgroup_conj_one_comp :
    fixedSubgroup σ = fixedSubgroup ((MulAut.conj (1 : G)).toMonoidHom.comp σ) :=
  (fixedSubgroup_conj_one_comp σ).symm

/-- The `G^σ`-orbits of points fixed by `φ`, as the orbits of the twisted centralizer of `1` on the
points fixed by the inner twist `φ.innerTwist 1`. -/
private def orbitsInnerTwistOne (φ : X →ₑ[σ] X) :
    orbitRel.Quotient (fixedSubgroup σ) φ.fixedPoints ≃
      orbitRel.Quotient (fixedSubgroup ((MulAut.conj (1 : G)).toMonoidHom.comp σ))
        (φ.innerTwist 1).fixedPoints :=
  TauCeti.MulAction.orbitRelQuotientCongr
    (MulEquiv.subgroupCongr fixedSubgroup_eq_fixedSubgroup_conj_one_comp)
    (Equiv.subtypeEquivRight fun _ ↦ mem_fixedPoints_innerTwist_one_iff) fun _ _ ↦ rfl

/-- The transport `orbitsInnerTwistOne` sends the orbit of `p` to the orbit of `p`. -/
private theorem orbitsInnerTwistOne_mk (p : φ.fixedPoints) :
    orbitsInnerTwistOne φ (Quotient.mk _ p) =
      Quotient.mk _ ⟨p, mem_fixedPoints_innerTwist_one_iff.mp p.property⟩ :=
  TauCeti.MulAction.orbitRelQuotientCongr_mk _ _ _ p

/-- The `G^σ`-orbits of points fixed by `φ` over the orbit of `x₀`, as the orbits of the twisted
centralizer of `1` on the points fixed by the inner twist `φ.innerTwist 1` over the orbit of `x₀`:
the domain of `MulActionHom.fixedPointsFiberEquiv` for `b = 1`. -/
private def orbitsEquivInnerTwistOne (φ : X →ₑ[σ] X) (x₀ : X) :
    {q : orbitRel.Quotient (fixedSubgroup σ) φ.fixedPoints //
      φ.fixedPoints.orbitRelQuotientMap q = Quotient.mk (orbitRel G X) x₀} ≃
    {q : orbitRel.Quotient (fixedSubgroup ((MulAut.conj (1 : G)).toMonoidHom.comp σ))
        (φ.innerTwist 1).fixedPoints //
      SubMulAction.orbitRelQuotientMap _ q = Quotient.mk (orbitRel G X) x₀} :=
  Equiv.subtypeEquiv (orbitsInnerTwistOne φ) fun q ↦ by
    induction q using Quotient.inductionOn with | h p =>
    rw [orbitsInnerTwistOne_mk, SubMulAction.orbitRelQuotientMap_mk,
      SubMulAction.orbitRelQuotientMap_mk]

/-- The transport `orbitsEquivInnerTwistOne` sends the orbit of `p` to the orbit of `p`. -/
private theorem orbitsEquivInnerTwistOne_mk {p : φ.fixedPoints}
    (h : φ.fixedPoints.orbitRelQuotientMap (Quotient.mk _ p) = Quotient.mk (orbitRel G X) x₀) :
    orbitsEquivInnerTwistOne φ x₀ ⟨Quotient.mk _ p, h⟩ =
      ⟨Quotient.mk _ ⟨p, mem_fixedPoints_innerTwist_one_iff.mp p.property⟩, by
        rw [SubMulAction.orbitRelQuotientMap_mk]
        rwa [SubMulAction.orbitRelQuotientMap_mk] at h⟩ :=
  Subtype.ext (orbitsInnerTwistOne_mk p)

/-- **The twisted conjugacy class of a fixed point.** For a point `x₀` fixed by `φ`, the class in
`H¹(σ, S)`, for `S` the stabilizer of `x₀`, attached to a `G^σ`-orbit of points fixed by `φ` in the
`G`-orbit of `x₀`: the orbit of `g • x₀` goes to the class of the Lang value `g⁻¹ * σ g`
(`MulActionHom.fixedPointsClass_mk`). It is `MulActionHom.fixedPointsFiberEquiv` for `b = 1`. -/
noncomputable def fixedPointsClass (hx₀ : φ x₀ = x₀)
    (q : {q : orbitRel.Quotient (fixedSubgroup σ) φ.fixedPoints //
      φ.fixedPoints.orbitRelQuotientMap q = Quotient.mk (orbitRel G X) x₀}) :
    (φ.stabilizerMap hx₀).TwistedConjClasses :=
  (fixedPointsFiberEquiv hx₀ (φ.subtype_comp_stabilizerMap hx₀) Subtype.val_injective
    (stabilizer G x₀).range_subtype 1 (orbitsEquivInnerTwistOne φ x₀ q)).val

/-- The class attached to the orbit of a fixed point `p = g • x₀` is the class of the Lang value
`g⁻¹ * σ g`. -/
theorem fixedPointsClass_mk (hx₀ : φ x₀ = x₀) {p : φ.fixedPoints} {g : G}
    (hp : (p : X) = g • x₀)
    (h : φ.fixedPoints.orbitRelQuotientMap (Quotient.mk _ p) = Quotient.mk (orbitRel G X) x₀) :
    fixedPointsClass hx₀ ⟨Quotient.mk _ p, h⟩ =
      TwistedConjClasses.mk _ ⟨g⁻¹ * σ g, inv_mul_mem_stabilizer_of_coe_eq_smul hx₀ hp⟩ := by
  rw [fixedPointsClass, orbitsEquivInnerTwistOne_mk]
  exact coe_fixedPointsFiberEquiv_mk hx₀ _ _ _ hp (by simp) _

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
    TwistedConjClasses.map (stabilizer G x₀).subtype (φ.subtype_comp_stabilizerMap hx₀)
      (fixedPointsClass hx₀ q) = TwistedConjClasses.mk σ 1 :=
  (fixedPointsFiberEquiv hx₀ (φ.subtype_comp_stabilizerMap hx₀) Subtype.val_injective
    (stabilizer G x₀).range_subtype 1 (orbitsEquivInnerTwistOne φ x₀ q)).property

/-- **The class determines the orbit.** Two `G^σ`-orbits of points fixed by `φ` in the orbit of
`x₀` with the same class in `H¹(σ, S)` are equal. -/
theorem fixedPointsClass_injective (hx₀ : φ x₀ = x₀) :
    Function.Injective (fixedPointsClass (φ := φ) hx₀) := fun _ _ h ↦
  (orbitsEquivInnerTwistOne φ x₀).injective ((fixedPointsFiberEquiv hx₀ _ _ _ 1).injective
    (Subtype.ext h))

/-- **Orbits of fixed points and twisted conjugacy in the stabilizer.** Let `g • x₀` and
`h • x₀` be translates of `x₀` whose Lang values lie in the stabilizer of `x₀`. These Lang values
are twisted conjugate in the stabilizer exactly when some element fixed by `σ` carries `h • x₀` to
`g • x₀`. -/
theorem mk_stabilizerMap_eq_mk_iff (hx₀ : φ x₀ = x₀) {g h : G}
    (hg : g⁻¹ * σ g ∈ stabilizer G x₀) (hh : h⁻¹ * σ h ∈ stabilizer G x₀) :
    TwistedConjClasses.mk (φ.stabilizerMap hx₀) ⟨g⁻¹ * σ g, hg⟩ =
        TwistedConjClasses.mk (φ.stabilizerMap hx₀) ⟨h⁻¹ * σ h, hh⟩ ↔
      ∃ k ∈ fixedSubgroup σ, k • h • x₀ = g • x₀ := by
  let p : φ.fixedPoints :=
    ⟨g • x₀, φ.mem_fixedPoints.mpr ((φ.map_smul_eq_smul_iff_mem_stabilizer hx₀ g).mpr hg)⟩
  let p' : φ.fixedPoints :=
    ⟨h • x₀, φ.mem_fixedPoints.mpr ((φ.map_smul_eq_smul_iff_mem_stabilizer hx₀ h).mpr hh)⟩
  rw [← fixedPointsClass_mk hx₀ (p := p) rfl
      (φ.fixedPoints.orbitRelQuotientMap_mk_eq_mk_iff.mpr ⟨g, rfl⟩),
    ← fixedPointsClass_mk hx₀ (p := p') rfl
      (φ.fixedPoints.orbitRelQuotientMap_mk_eq_mk_iff.mpr ⟨h, rfl⟩),
    (fixedPointsClass_injective hx₀).eq_iff, Subtype.mk.injEq, eq_comm,
    SubMulAction.quotientMk_eq_quotientMk_iff_exists_mem_smul_eq]

/-- **Every class occurs.** If the Lang map `g ↦ g⁻¹ * σ g` of `G` takes every value in the
stabilizer `S` of `x₀`, for instance if it is surjective, every class in `H¹(σ, S)` is the class of
a `G^σ`-orbit of points fixed by `φ` in the orbit of `x₀`. -/
theorem fixedPointsClass_surjective (hx₀ : φ x₀ = x₀)
    (hσ : (stabilizer G x₀ : Set G) ⊆ Set.range fun g : G ↦ g⁻¹ * σ g) :
    Function.Surjective (fixedPointsClass (φ := φ) hx₀) := fun c ↦ by
  have hc : TwistedConjClasses.map (stabilizer G x₀).subtype (φ.subtype_comp_stabilizerMap hx₀) c =
      TwistedConjClasses.mk σ 1 := by
    obtain ⟨s, rfl⟩ := TwistedConjClasses.mk_surjective _ c
    obtain ⟨g, hgs⟩ := hσ s.property
    rw [TwistedConjClasses.map_mk, Subgroup.coe_subtype, ← hgs,
      ← TwistedConjClasses.mk_inv_mul_mul g 1, mul_one]
  refine ⟨(orbitsEquivInnerTwistOne φ x₀).symm
    ((fixedPointsFiberEquiv hx₀ _ Subtype.val_injective (stabilizer G x₀).range_subtype 1).symm
      ⟨c, hc⟩), ?_⟩
  rw [fixedPointsClass, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Every class in `H¹(σ, S)` is the class of a `G^σ`-orbit of points fixed by `φ` in the orbit of
`x₀` exactly when the Lang map `g ↦ g⁻¹ * σ g` of `G` takes every value in the stabilizer `S`. -/
theorem fixedPointsClass_surjective_iff (hx₀ : φ x₀ = x₀) :
    Function.Surjective (fixedPointsClass (φ := φ) hx₀) ↔
      (stabilizer G x₀ : Set G) ⊆ Set.range fun g : G ↦ g⁻¹ * σ g := by
  refine ⟨fun hsurj s hs ↦ ?_, fixedPointsClass_surjective hx₀⟩
  obtain ⟨q, hq⟩ := hsurj (TwistedConjClasses.mk _ ⟨s, hs⟩)
  have h := map_fixedPointsClass hx₀ q
  rw [hq, TwistedConjClasses.map_mk] at h
  obtain ⟨x, hx⟩ := TwistedConjClasses.mk_eq_mk_one_iff.mp h
  exact ⟨x⁻¹, by simpa [div_eq_mul_inv] using hx⟩

/-- **Fixed points in an orbit and `H¹` of the stabilizer.** Let `x₀` be a point fixed by a
`σ`-equivariant map `φ`, with stabilizer `S`. If the Lang map `g ↦ g⁻¹ * σ g` of `G` takes every
value in `S`, for instance if it is surjective, the `G^σ`-orbits of the points fixed by `φ` in the
`G`-orbit of `x₀` correspond bijectively to the twisted conjugacy classes `H¹(σ, S)`. The orbit of
`g • x₀` corresponds to the class of `g⁻¹ * σ g`. -/
noncomputable def fixedPointsClassEquiv (hx₀ : φ x₀ = x₀)
    (hσ : (stabilizer G x₀ : Set G) ⊆ Set.range fun g : G ↦ g⁻¹ * σ g) :
    {q : orbitRel.Quotient (fixedSubgroup σ) φ.fixedPoints //
      φ.fixedPoints.orbitRelQuotientMap q = Quotient.mk (orbitRel G X) x₀} ≃
      (φ.stabilizerMap hx₀).TwistedConjClasses :=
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
      ⟨Quotient.mk _ p, φ.fixedPoints.orbitRelQuotientMap_mk_eq_mk_iff.mpr ⟨g, hp⟩⟩ := by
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
    (hT : T ≤ T.comap (φ.stabilizerMap hx₀))
    (hLang : ∀ b : stabilizer G x₀, (T : Set (stabilizer G x₀)) ⊆
      Set.range (commutatorMap ((MulAut.conj b : stabilizer G x₀ →* stabilizer G x₀).comp
        (φ.stabilizerMap hx₀)))) :
    {q : orbitRel.Quotient (fixedSubgroup σ) φ.fixedPoints //
      φ.fixedPoints.orbitRelQuotientMap q = Quotient.mk (orbitRel G X) x₀} ≃
      (QuotientGroup.map T T (φ.stabilizerMap hx₀) hT).TwistedConjClasses :=
  (fixedPointsClassEquiv hx₀ hσ).trans
    (Equiv.ofBijective _ (TwistedConjClasses.map_mk'_bijective T hT hLang))

variable {T}

/-- The bijection `fixedPointsQuotientClassEquiv` sends an orbit to the image in `H¹(σ, S ⧸ T)` of
its class `fixedPointsClass` in `H¹(σ, S)`. -/
@[simp]
theorem fixedPointsQuotientClassEquiv_apply (hx₀ : φ x₀ = x₀)
    (hσ : (stabilizer G x₀ : Set G) ⊆ Set.range fun g : G ↦ g⁻¹ * σ g)
    (hT : T ≤ T.comap (φ.stabilizerMap hx₀))
    (hLang : ∀ b : stabilizer G x₀, (T : Set (stabilizer G x₀)) ⊆
      Set.range (commutatorMap ((MulAut.conj b : stabilizer G x₀ →* stabilizer G x₀).comp
        (φ.stabilizerMap hx₀))))
    (q : {q : orbitRel.Quotient (fixedSubgroup σ) φ.fixedPoints //
      φ.fixedPoints.orbitRelQuotientMap q = Quotient.mk (orbitRel G X) x₀}) :
    fixedPointsQuotientClassEquiv T hx₀ hσ hT hLang q =
      TwistedConjClasses.map (QuotientGroup.mk' T)
        (MonoidHom.ext fun s ↦ (QuotientGroup.map_mk' T T _ hT s).symm)
        (fixedPointsClass hx₀ q) :=
  (rfl)

/-- The bijection `fixedPointsQuotientClassEquiv` sends the orbit of a fixed point `p = g • x₀`
to the class of the image of its Lang value `g⁻¹ * σ g` in `S ⧸ T`. -/
theorem fixedPointsQuotientClassEquiv_mk (hx₀ : φ x₀ = x₀)
    (hσ : (stabilizer G x₀ : Set G) ⊆ Set.range fun g : G ↦ g⁻¹ * σ g)
    (hT : T ≤ T.comap (φ.stabilizerMap hx₀))
    (hLang : ∀ b : stabilizer G x₀, (T : Set (stabilizer G x₀)) ⊆
      Set.range (commutatorMap ((MulAut.conj b : stabilizer G x₀ →* stabilizer G x₀).comp
        (φ.stabilizerMap hx₀))))
    {p : φ.fixedPoints} {g : G} (hp : (p : X) = g • x₀)
    (h : φ.fixedPoints.orbitRelQuotientMap (Quotient.mk _ p) = Quotient.mk (orbitRel G X) x₀) :
    fixedPointsQuotientClassEquiv T hx₀ hσ hT hLang ⟨Quotient.mk _ p, h⟩ =
      TwistedConjClasses.mk _ (QuotientGroup.mk (s := T)
        ⟨g⁻¹ * σ g, inv_mul_mem_stabilizer_of_coe_eq_smul hx₀ hp⟩) := by
  rw [fixedPointsQuotientClassEquiv_apply, fixedPointsClass_mk hx₀ hp h, TwistedConjClasses.map_mk,
    QuotientGroup.mk'_apply]

/-- The inverse of `fixedPointsQuotientClassEquiv` sends the class of the image of `s` in `S ⧸ T`
to the orbit of a fixed point `p = g • x₀`, for every `g` with Lang value `g⁻¹ * σ g = s`. -/
theorem coe_fixedPointsQuotientClassEquiv_symm_mk (hx₀ : φ x₀ = x₀)
    (hσ : (stabilizer G x₀ : Set G) ⊆ Set.range fun g : G ↦ g⁻¹ * σ g)
    (hT : T ≤ T.comap (φ.stabilizerMap hx₀))
    (hLang : ∀ b : stabilizer G x₀, (T : Set (stabilizer G x₀)) ⊆
      Set.range (commutatorMap ((MulAut.conj b : stabilizer G x₀ →* stabilizer G x₀).comp
        (φ.stabilizerMap hx₀))))
    {s : stabilizer G x₀} {g : G} (hgs : g⁻¹ * σ g = s) {p : φ.fixedPoints}
    (hp : (p : X) = g • x₀) :
    ((fixedPointsQuotientClassEquiv T hx₀ hσ hT hLang).symm
        (TwistedConjClasses.mk _ (QuotientGroup.mk (s := T) s))).val = Quotient.mk _ p := by
  have h : (fixedPointsQuotientClassEquiv T hx₀ hσ hT hLang).symm
      (TwistedConjClasses.mk _ (QuotientGroup.mk (s := T) s)) =
      ⟨Quotient.mk _ p, φ.fixedPoints.orbitRelQuotientMap_mk_eq_mk_iff.mpr ⟨g, hp⟩⟩ := by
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
        stabilizer G x₀ →* stabilizer G x₀).comp (φ.stabilizerMap hx₀)) where
  toFun k := ⟨⟨g⁻¹ * k * g, by
      have hk := mem_stabilizer_iff.mp k.property
      rw [Subgroup.smul_def] at hk
      rw [mem_stabilizer_iff, mul_smul, mul_smul, hk, inv_smul_smul]⟩, by
      refine mem_fixedSubgroup.mpr (Subtype.ext ?_)
      simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, MulAut.conj_apply, Subgroup.coe_mul,
        Subgroup.coe_inv, coe_stabilizerMap_apply, map_mul, map_inv,
        mem_fixedSubgroup.mp (k : fixedSubgroup σ).property]
      group⟩
  invFun s := ⟨⟨g * s * g⁻¹, by
      have hs := congrArg Subtype.val (mem_fixedSubgroup.mp s.property)
      simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, MulAut.conj_apply,
        Subgroup.coe_mul, Subgroup.coe_inv, coe_stabilizerMap_apply] at hs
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
      stabilizer G x₀ →* stabilizer G x₀).comp (φ.stabilizerMap hx₀))) :
    (((stabilizerFixedSubgroupMulEquiv hx₀ hg).symm s : fixedSubgroup σ) : G) =
      g * (s : stabilizer G x₀) * g⁻¹ :=
  (rfl)

end MulActionHom
