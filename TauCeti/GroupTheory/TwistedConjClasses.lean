/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.Algebra.Group.Action.TwistedConj
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.Algebra.GroupAction.Prod

/-!
# Twisted conjugacy classes of a group endomorphism

Let `σ` be an endomorphism of a group `G`. Two elements `a` and `b` are `σ`-conjugate when
`a = x * b * (σ x)⁻¹` for some `x : G`, that is, when they lie in one orbit of the twisted
conjugation action `MonoidHom.twistedConjAction`. The set of `σ`-conjugacy classes is
`MonoidHom.TwistedConjClasses σ`. When `σ` is the Frobenius endomorphism of the group of points
of an algebraic group over the algebraic closure of a finite field, this is the first cohomology
set `H¹(σ, G)` of Dudas and Michel, and the class of `1` is the image of the Lang map
`x ↦ x * (σ x)⁻¹`, Mathlib's `MonoidHom.commutatorMap`.

This file develops the functoriality of these classes and the two tools used to compare them
along a surjective homomorphism.

* *Twisting.* For `b : G`, right multiplication by `b` carries the classes of the twisted
  endomorphism `x ↦ b * σ x * b⁻¹` bijectively onto the classes of `σ`, sending the class of `1`
  to the class of `b` (`MonoidHom.TwistedConjClasses.mulRightEquiv`). Hence `a * b` is
  `σ`-conjugate to `b` exactly when `a` is a Lang value of the twisted endomorphism
  (`MonoidHom.TwistedConjClasses.mk_mul_eq_mk_iff`).
* *The component-group lemma.* Let `κ : G →* G'` be a surjective homomorphism intertwining `σ`
  with an endomorphism `τ` of `G'`. The induced map on classes is surjective
  (`MonoidHom.TwistedConjClasses.map_surjective`), and two classes have the same image exactly
  when they have representatives differing by an element of the kernel
  (`MonoidHom.TwistedConjClasses.map_mk_eq_map_mk_iff`). It is injective exactly when, for every
  `b : G`, each element of the kernel is a Lang value of `x ↦ b * σ x * b⁻¹`
  (`MonoidHom.TwistedConjClasses.map_injective_iff`). For a `σ`-stable normal subgroup `N` on
  which every twisted Lang map is surjective, the quotient map therefore induces a bijection
  `H¹(σ, G) ≃ H¹(σ, G ⧸ N)` (`MonoidHom.TwistedConjClasses.map_mk'_bijective`). For the
  stabilizer of a point under an algebraic group and its identity component, the hypothesis is
  Lang's theorem for the twisted endomorphisms, and the lemma identifies the classes of the
  stabilizer with those of its component group.

## Main definitions

* `MonoidHom.TwistedConjClasses σ`: the set of `σ`-conjugacy classes of `G`.
* `MonoidHom.TwistedConjClasses.mk σ g`: the class of `g`.
* `MonoidHom.TwistedConjClasses.lift`: a function constant on `σ`-conjugacy classes descends.
* `MonoidHom.TwistedConjClasses.map κ hκ`: the map on classes induced by a homomorphism `κ`
  with `κ.comp σ = τ.comp κ`.
* `MonoidHom.TwistedConjClasses.congr e he`: the bijection induced by an isomorphism `e`.
* `MonoidHom.TwistedConjClasses.prodEquiv σ τ`: the classes of `σ × τ` are pairs of classes.
* `MonoidHom.TwistedConjClasses.mulRightEquiv σ b`: the twisting bijection.
* `MonoidHom.TwistedConjClasses.idEquivConjClasses`: for the identity endomorphism the classes
  are the ordinary conjugacy classes.
* `MonoidHom.TwistedConjClasses.instCommGroup`: the group structure on the classes when `G` is
  commutative, with the projection `MonoidHom.TwistedConjClasses.mkHom σ` and the induced
  homomorphisms `MonoidHom.TwistedConjClasses.mapHom κ hκ`.
* `MonoidHom.TwistedConjClasses.mapFiberEquiv`: a homomorphism inducing a bijection on classes
  identifies the fibre of one map on classes over the class of `b` with the fibre of a compatible
  map over the class of `ξ b`, if the comparison `ξ` of the targets reflects the class of `b` on the
  image of the source.

## Main results

* `MonoidHom.TwistedConjClasses.mk_eq_mk_iff_exists_twistedConjugate_eq`: two elements have the same
  class exactly when one is a twisted conjugate of the other.
* `MonoidHom.TwistedConjClasses.mk_eq_mk_one_iff`: the class of `1` is the image of the Lang map.
* `MonoidHom.TwistedConjClasses.map_eq_mk_iff`: the classes in a fibre of the map induced by a
  homomorphism, in terms of representatives.
* `MonoidHom.TwistedConjClasses.eq_lift`: a function on classes is determined by its values on
  representatives.
* `MonoidHom.TwistedConjClasses.mk_eq_mk_iff_div_mem_range`: in a commutative group, two elements
  are `σ`-conjugate exactly when their quotient is a value of the Lang map.
* `MonoidHom.TwistedConjClasses.mk_apply_eq_mk_apply_iff`: two elements of `G` are `σ`-conjugate if
  their images under an injective homomorphism `κ` are `τ`-conjugate, provided that all conjugating
  elements lie in the image of `κ`.
* `MonoidHom.TwistedConjClasses.subsingleton_iff`: there is one class exactly when the Lang map
  is surjective.
* `MonoidHom.TwistedConjClasses.map_injective_iff` and
  `MonoidHom.TwistedConjClasses.map_mk'_bijective`: the component-group lemma, as an injectivity
  criterion for a surjective homomorphism and as a bijection for a quotient.

## References

* O. Dudas and J. Michel, *Lectures on finite reductive groups and their representations*
  (2015), §7.2 for the definition of `H¹(σ, G)` and the twisting argument, Proposition 7.4 for
  the triviality of `H¹(σ, G)`, and Lemma 7.6(ii) for the component-group lemma.
-/

public section

namespace MonoidHom

variable {G G' G'' : Type*} [Group G] [Group G'] [Group G'']

/-- The set `H¹(σ, G)` of twisted conjugacy classes of a group endomorphism `σ`: the quotient of
`G` by the relation identifying `g` with `x * g * (σ x)⁻¹` for every `x`. It is the orbit space
of the action `MonoidHom.twistedConjAction σ`. -/
abbrev TwistedConjClasses (σ : G →* G) : Type _ :=
  @MulAction.orbitRel.Quotient G G _ σ.twistedConjAction

namespace TwistedConjClasses

variable (σ : G →* G) {τ : G' →* G'} {υ : G'' →* G''}

/-- The `σ`-twisted conjugacy class of an element. -/
def mk (g : G) : σ.TwistedConjClasses :=
  Quotient.mk _ g

/-- The class of `g` in the orbit space of the twisted conjugation action is `mk σ g`, the
normal form for a twisted conjugacy class. -/
@[simp]
theorem quotientMk_eq_mk (g : G) : (⟦g⟧ : σ.TwistedConjClasses) = mk σ g :=
  (rfl)

/-- Every twisted conjugacy class is the class of an element. -/
theorem mk_surjective : Function.Surjective (mk σ) :=
  Quotient.mk_surjective

variable {σ}

/-- The elements `a` and `b` have the same `σ`-twisted conjugacy class exactly when
`a = x * b * (σ x)⁻¹` for some `x`. -/
theorem mk_eq_mk_iff {a b : G} : mk σ a = mk σ b ↔ ∃ x, x * b * (σ x)⁻¹ = a := by
  simp only [mk, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
    twistedConjAction_smul]

/-- The element `x * g * (σ x)⁻¹` is `σ`-conjugate to `g`. -/
@[simp]
theorem mk_mul_mul_inv (x g : G) : mk σ (x * g * (σ x)⁻¹) = mk σ g :=
  mk_eq_mk_iff.mpr ⟨x, rfl⟩

/-- The element `x⁻¹ * g * σ x` is `σ`-conjugate to `g`. -/
@[simp]
theorem mk_inv_mul_mul (x g : G) : mk σ (x⁻¹ * g * σ x) = mk σ g :=
  mk_eq_mk_iff.mpr ⟨x⁻¹, by rw [map_inv, inv_inv]⟩

/-- The elements `a` and `b` have the same `σ`-twisted conjugacy class exactly when `b` is a
`σ`-twisted conjugate `g⁻¹ * a * σ g` of `a`. -/
theorem mk_eq_mk_iff_exists_twistedConjugate_eq {a b : G} :
    mk σ a = mk σ b ↔ ∃ g, σ.twistedConjugate a g = b := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := mk_eq_mk_iff.1 h
    exact ⟨g, by simp [mul_assoc]⟩
  · rintro ⟨g, rfl⟩
    rw [twistedConjugate_apply, mk_inv_mul_mul]

/-- An element is `σ`-conjugate to `1` exactly when it is a value `x * (σ x)⁻¹` of the Lang
map. -/
theorem mk_eq_mk_one_iff {g : G} : mk σ g = mk σ 1 ↔ g ∈ Set.range (commutatorMap σ) := by
  simp [mk_eq_mk_iff, div_eq_mul_inv]

variable (σ) in
/-- There is exactly one `σ`-twisted conjugacy class, that is `H¹(σ, G)` is trivial, exactly
when the Lang map `x ↦ x * (σ x)⁻¹` is surjective. -/
theorem subsingleton_iff :
    Subsingleton σ.TwistedConjClasses ↔ Function.Surjective (commutatorMap σ) := by
  refine ⟨fun h g ↦ mk_eq_mk_one_iff.mp (Subsingleton.elim _ _), fun h ↦ ⟨fun c c' ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := mk_surjective σ c
  obtain ⟨b, rfl⟩ := mk_surjective σ c'
  rw [mk_eq_mk_one_iff.mpr (h a), mk_eq_mk_one_iff.mpr (h b)]

section Lift

variable {α : Type*}

/-- A function on `G` that is constant on `σ`-twisted conjugacy classes descends to the set of
classes. -/
def lift (f : G → α) (hf : ∀ x g, f (x * g * (σ x)⁻¹) = f g) : σ.TwistedConjClasses → α :=
  @TauCeti.MulAction.orbitRelQuotientLift G G _ σ.twistedConjAction α f fun x g ↦
    (congrArg f (twistedConjAction_smul σ x g)).trans (hf x g)

/-- The descent of `f` sends the class of `g` to `f g`. -/
@[simp]
theorem lift_mk (f : G → α) (hf : ∀ x g, f (x * g * (σ x)⁻¹) = f g) (g : G) :
    lift f hf (mk σ g) = f g := by
  simp only [← quotientMk_eq_mk, lift, TauCeti.MulAction.orbitRelQuotientLift_mk]

/-- The descent of `f` is the only function on twisted conjugacy classes whose value on the class
of `g` is `f g`. -/
theorem eq_lift (f : G → α) (hf : ∀ x g, f (x * g * (σ x)⁻¹) = f g)
    {φ : σ.TwistedConjClasses → α} (hφ : ∀ g, φ (mk σ g) = f g) : φ = lift f hf :=
  (mk_surjective σ).injective_comp_right <| funext fun g ↦ (hφ g).trans (lift_mk f hf g).symm

end Lift

section Map

/-- A homomorphism `κ` intertwining `σ` with `τ` induces a map from the `σ`-twisted conjugacy
classes to the `τ`-twisted conjugacy classes. -/
def map (κ : G →* G') (hκ : κ.comp σ = τ.comp κ) : σ.TwistedConjClasses → τ.TwistedConjClasses :=
  @MulActionHom.orbitRelQuotientMap G G _ σ.twistedConjAction G' G' _ τ.twistedConjAction κ
    (twistedConjActionHom κ hκ)

/-- The induced map sends the class of `g` to the class of `κ g`. -/
@[simp]
theorem map_mk (κ : G →* G') (hκ : κ.comp σ = τ.comp κ) (g : G) :
    map κ hκ (mk σ g) = mk τ (κ g) := by
  simp only [← quotientMk_eq_mk, map, MulActionHom.orbitRelQuotientMap_mk,
    twistedConjActionHom_apply]

/-- **Descent of twisted conjugacy.** Let `κ : G →* G'` be an injective homomorphism intertwining
`σ` with `τ`, and suppose that every `g` whose `τ`-twisted conjugate of `κ a` is `κ b` lies in the
image of `κ`. Then `κ a` and `κ b` are `τ`-conjugate if and only if `a` and `b` are
`σ`-conjugate. -/
theorem mk_apply_eq_mk_apply_iff {κ : G →* G'} (hκ : κ.comp σ = τ.comp κ)
    (hinj : Function.Injective κ) {a b : G}
    (h : ∀ g, τ.twistedConjugate (κ a) g = κ b → g ∈ κ.range) :
    mk τ (κ a) = mk τ (κ b) ↔ mk σ a = mk σ b := by
  refine ⟨fun hab ↦ ?_, fun hab ↦ by rw [← map_mk κ hκ, hab, map_mk]⟩
  obtain ⟨g, hg⟩ := mk_eq_mk_iff_exists_twistedConjugate_eq.1 hab
  obtain ⟨g, rfl⟩ := h g hg
  rw [← map_twistedConjugate κ hκ] at hg
  exact mk_eq_mk_iff_exists_twistedConjugate_eq.2 ⟨g, hinj hg⟩

/-- A twisted conjugacy class lies over the class of `b` under the map induced by `κ` exactly when
it is the class of an element `t` with `κ t = g⁻¹ * b * τ g` for some `g`. -/
theorem map_eq_mk_iff {κ : G →* G'} (hκ : κ.comp σ = τ.comp κ) {c : σ.TwistedConjClasses}
    {b : G'} : map κ hκ c = mk τ b ↔ ∃ (g : G') (t : G), κ t = g⁻¹ * b * τ g ∧ mk σ t = c := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := mk_surjective σ c
    rw [map_mk, mk_eq_mk_iff] at h
    obtain ⟨x, hx⟩ := h
    exact ⟨x⁻¹, t, by rw [inv_inv, map_inv, hx], rfl⟩
  · rintro ⟨g, t, ht, rfl⟩
    rw [map_mk, ht, mk_inv_mul_mul]

/-- The identity homomorphism induces the identity on twisted conjugacy classes. -/
@[simp]
theorem map_id (h : (MonoidHom.id G).comp σ = σ.comp (MonoidHom.id G))
    (c : σ.TwistedConjClasses) : map (MonoidHom.id G) h c = c := by
  obtain ⟨g, rfl⟩ := mk_surjective σ c
  rw [map_mk, MonoidHom.id_apply]

/-- The map on twisted conjugacy classes induced by a composite is the composite of the induced
maps. -/
theorem map_map (κ : G →* G') (hκ : κ.comp σ = τ.comp κ) (κ' : G' →* G'')
    (hκ' : κ'.comp τ = υ.comp κ') (h : (κ'.comp κ).comp σ = υ.comp (κ'.comp κ))
    (c : σ.TwistedConjClasses) : map κ' hκ' (map κ hκ c) = map (κ'.comp κ) h c := by
  obtain ⟨g, rfl⟩ := mk_surjective σ c
  simp only [map_mk, MonoidHom.comp_apply]

/-- A surjective homomorphism induces a surjection on twisted conjugacy classes. -/
theorem map_surjective {κ : G →* G'} (hκ : κ.comp σ = τ.comp κ) (hs : Function.Surjective κ) :
    Function.Surjective (map κ hκ) := fun c ↦ by
  obtain ⟨g', rfl⟩ := mk_surjective τ c
  obtain ⟨g, rfl⟩ := hs g'
  exact ⟨mk σ g, map_mk κ hκ g⟩

/-- An isomorphism `e` intertwining `σ` with `τ` induces a bijection from the `σ`-twisted
conjugacy classes to the `τ`-twisted conjugacy classes. -/
def congr (e : G ≃* G') (he : (e : G →* G').comp σ = τ.comp (e : G →* G')) :
    σ.TwistedConjClasses ≃ τ.TwistedConjClasses :=
  @TauCeti.MulAction.orbitRelQuotientCongr G G _ σ.twistedConjAction G' G' _ τ.twistedConjAction
    e (e : G ≃ G') fun x g ↦ by
      rw [twistedConjAction_smul, twistedConjAction_smul]
      simpa using DFunLike.congr_fun he x

/-- The bijection induced by an isomorphism `e` sends the class of `g` to the class of `e g`. -/
@[simp]
theorem congr_mk (e : G ≃* G') (he : (e : G →* G').comp σ = τ.comp (e : G →* G')) (g : G) :
    congr e he (mk σ g) = mk τ (e g) := by
  simp only [← quotientMk_eq_mk, congr, TauCeti.MulAction.orbitRelQuotientCongr_mk,
    MulEquiv.coe_toEquiv]

/-- The inverse of the bijection induced by an isomorphism `e` sends the class of `g` to the
class of `e.symm g`. -/
@[simp]
theorem congr_symm_mk (e : G ≃* G') (he : (e : G →* G').comp σ = τ.comp (e : G →* G'))
    (g : G') : (congr e he).symm (mk τ g) = mk σ (e.symm g) := by
  simp only [← quotientMk_eq_mk, congr, TauCeti.MulAction.orbitRelQuotientCongr_symm_mk,
    MulEquiv.coe_toEquiv_symm]

end Map

section Prod

variable (σ) (τ)

/-- **Twisted conjugacy classes of a product.** The classes of the endomorphism `σ × τ` of `G × G'`
are the pairs of a class of `σ` and a class of `τ`. -/
def prodEquiv :
    (σ.prodMap τ).TwistedConjClasses ≃ σ.TwistedConjClasses × τ.TwistedConjClasses :=
  (@TauCeti.MulAction.orbitRelQuotientCongr (G × G') (G × G') _ (σ.prodMap τ).twistedConjAction
    (G × G') (G × G') _ (@TauCeti.IndependentProd.mulAction _ _ _ _ _ _ σ.twistedConjAction
      τ.twistedConjAction) (.refl _) (.refl _) fun x g ↦ by
      rw [twistedConjAction_smul, @TauCeti.IndependentProd.smul_def _ _ _ _
        σ.twistedConjAction.toSMul τ.twistedConjAction.toSMul, twistedConjAction_smul,
        twistedConjAction_smul]
      simp [Prod.ext_iff]).trans
    (@TauCeti.MulAction.orbitRelQuotientProdEquiv _ _ _ _ _ _ σ.twistedConjAction
      τ.twistedConjAction)

/-- The bijection sends the class of a pair to the pair of the classes. -/
@[simp]
theorem prodEquiv_mk (g : G × G') :
    prodEquiv σ τ (mk (σ.prodMap τ) g) = (mk σ g.1, mk τ g.2) := by
  simp only [← quotientMk_eq_mk, prodEquiv, Equiv.trans_apply,
    TauCeti.MulAction.orbitRelQuotientCongr_mk, Equiv.refl_apply,
    TauCeti.MulAction.orbitRelQuotientProdEquiv_mk]

/-- The components of the bijection are the maps on classes induced by the projections. -/
theorem prodEquiv_apply (c : (σ.prodMap τ).TwistedConjClasses) :
    prodEquiv σ τ c =
      (map (τ := σ) (fst G G') (ext fun _ ↦ rfl) c,
        map (τ := τ) (snd G G') (ext fun _ ↦ rfl) c) := by
  obtain ⟨g, rfl⟩ := mk_surjective _ c
  simp only [prodEquiv_mk, map_mk, coe_fst, coe_snd]

/-- A pair of classes corresponds to the class of the pair of representatives. -/
@[simp]
theorem prodEquiv_symm_mk (g : G) (g' : G') :
    (prodEquiv σ τ).symm (mk σ g, mk τ g') = mk (σ.prodMap τ) (g, g') := by
  rw [Equiv.symm_apply_eq, prodEquiv_mk]

end Prod

section Special

/-- For the identity endomorphism, two elements have the same twisted conjugacy class exactly
when they are conjugate. -/
theorem mk_id_eq_mk_id_iff {a b : G} :
    mk (MonoidHom.id G) a = mk (MonoidHom.id G) b ↔ IsConj a b := by
  rw [isConj_comm, isConj_iff, mk_eq_mk_iff]
  simp only [MonoidHom.id_apply]

variable (G) in
/-- For the identity endomorphism, the twisted conjugacy classes are the ordinary conjugacy
classes. -/
def idEquivConjClasses : (MonoidHom.id G).TwistedConjClasses ≃ ConjClasses G :=
  Quotient.congrRight fun _ _ ↦ Quotient.eq.symm.trans mk_id_eq_mk_id_iff

/-- For the identity endomorphism, the twisted class of `g` corresponds to its conjugacy
class. -/
@[simp]
theorem idEquivConjClasses_mk (g : G) :
    idEquivConjClasses G (mk (MonoidHom.id G) g) = ConjClasses.mk g :=
  -- `mk` and `ConjClasses.mk` are both `Quotient.mk`, on which `Quotient.congrRight` computes.
  (rfl)

/-- For the identity endomorphism, the conjugacy class of `g` corresponds to its twisted
class. -/
@[simp]
theorem idEquivConjClasses_symm_mk (g : G) :
    (idEquivConjClasses G).symm (ConjClasses.mk g) = mk (MonoidHom.id G) g :=
  (Equiv.symm_apply_eq _).mpr (idEquivConjClasses_mk g).symm

/-- In a commutative group, `a` and `b` are `σ`-conjugate exactly when `a / b` is a value
`x / σ x` of the Lang map. -/
theorem mk_eq_mk_iff_div_mem_range {A : Type*} [CommGroup A] {σ : A →* A} {a b : A} :
    mk σ a = mk σ b ↔ a / b ∈ Set.range (commutatorMap σ) := by
  refine mk_eq_mk_iff.trans (exists_congr fun x ↦ ?_)
  rw [commutatorMap_apply, eq_div_iff_mul_eq', div_eq_mul_inv, mul_right_comm]

end Special

section CommGroup

variable {A B : Type*} [CommGroup A] [CommGroup B] {σ : A →* A} {τ : B →* B}

variable (σ) in
/-- In a commutative group, `σ`-conjugacy is compatible with the multiplication. -/
private def con : Con A where
  toSetoid := @MulAction.orbitRel A A _ σ.twistedConjAction
  mul' {a b c d} hab hcd := by
    simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, twistedConjAction_smul]
      at hab hcd ⊢
    obtain ⟨x, rfl⟩ := hab
    obtain ⟨y, rfl⟩ := hcd
    refine ⟨x * y, ?_⟩
    rw [map_mul, mul_inv]
    ac_rfl

/-- The twisted conjugacy classes of an endomorphism `σ` of a commutative group `A` form a
commutative group, the quotient of `A` by the values `x / σ x` of the Lang map. -/
@[no_expose] instance instCommGroup : CommGroup σ.TwistedConjClasses :=
  inferInstanceAs (CommGroup (con σ).Quotient)

variable (σ) in
/-- The projection of a commutative group onto its twisted conjugacy classes, as a homomorphism. -/
def mkHom : A →* σ.TwistedConjClasses where
  toFun := mk σ
  -- The group structure is that of the quotient by `con σ`, whose operations are defined on
  -- representatives.
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem mkHom_apply (a : A) : mkHom σ a = mk σ a :=
  (rfl)

@[simp]
theorem mk_mul (a b : A) : mk σ (a * b) = mk σ a * mk σ b :=
  map_mul (mkHom σ) a b

@[simp]
theorem mk_one : mk σ (1 : A) = 1 :=
  map_one (mkHom σ)

@[simp]
theorem mk_inv (a : A) : mk σ a⁻¹ = (mk σ a)⁻¹ :=
  map_inv (mkHom σ) a

/-- The class of `a` is trivial exactly when `a` is a value `x / σ x` of the Lang map. -/
theorem mk_eq_one_iff {a : A} : mk σ a = 1 ↔ a ∈ Set.range (commutatorMap σ) := by
  rw [← mk_one, mk_eq_mk_one_iff]

/-- The map on twisted conjugacy classes induced by a homomorphism of commutative groups, as a
homomorphism. -/
def mapHom (κ : A →* B) (hκ : κ.comp σ = τ.comp κ) : σ.TwistedConjClasses →* τ.TwistedConjClasses :=
  MonoidHom.mk' (map κ hκ) fun c d ↦ by
    obtain ⟨a, rfl⟩ := mk_surjective σ c
    obtain ⟨b, rfl⟩ := mk_surjective σ d
    simp only [← mk_mul, map_mk, _root_.map_mul]

@[simp]
theorem mapHom_apply (κ : A →* B) (hκ : κ.comp σ = τ.comp κ) (c : σ.TwistedConjClasses) :
    mapHom κ hκ c = map κ hκ c :=
  (rfl)

end CommGroup

section Twist

variable (σ) in
/-- Twisting: right multiplication by `b` is a bijection from the twisted conjugacy classes of
the endomorphism `x ↦ b * σ x * b⁻¹` onto those of `σ`. It sends the class of `1` to the class
of `b`. -/
def mulRightEquiv (b : G) :
    ((MulAut.conj b : G →* G).comp σ).TwistedConjClasses ≃ σ.TwistedConjClasses :=
  @TauCeti.MulAction.orbitRelQuotientCongr G G _ ((MulAut.conj b : G →* G).comp σ).twistedConjAction
    G G _ σ.twistedConjAction (MulEquiv.refl G) (Equiv.mulRight b) fun x g ↦ by
      rw [twistedConjAction_smul, twistedConjAction_smul]
      simp only [Equiv.coe_mulRight, MulEquiv.refl_apply, MonoidHom.comp_apply,
        MonoidHom.coe_ofClass, MulAut.conj_apply]
      group

/-- The twisting bijection sends the class of `g` to the class of `g * b`. -/
@[simp]
theorem mulRightEquiv_mk (b g : G) : mulRightEquiv σ b (mk _ g) = mk σ (g * b) := by
  simp only [← quotientMk_eq_mk, mulRightEquiv, TauCeti.MulAction.orbitRelQuotientCongr_mk,
    Equiv.coe_mulRight]

/-- The inverse of the twisting bijection sends the class of `g` to the class of `g * b⁻¹`. -/
@[simp]
theorem mulRightEquiv_symm_mk (b g : G) :
    (mulRightEquiv σ b).symm (mk σ g) = mk _ (g * b⁻¹) := by
  simp only [← quotientMk_eq_mk, mulRightEquiv, TauCeti.MulAction.orbitRelQuotientCongr_symm_mk,
    Equiv.mulRight_symm_apply]

/-- The element `a * b` is `σ`-conjugate to `b` exactly when `a` is a value of the Lang map of
the twisted endomorphism `x ↦ b * σ x * b⁻¹`. -/
theorem mk_mul_eq_mk_iff {a b : G} :
    mk σ (a * b) = mk σ b ↔ a ∈ Set.range (commutatorMap ((MulAut.conj b : G →* G).comp σ)) := by
  rw [← mk_eq_mk_one_iff, ← (mulRightEquiv σ b).apply_eq_iff_eq, mulRightEquiv_mk,
    mulRightEquiv_mk, one_mul]

end Twist

section Surjective

variable {κ : G →* G'}

/-- Two twisted conjugacy classes have the same image under a surjective homomorphism `κ`
exactly when they have representatives that differ by an element of the kernel of `κ`. -/
theorem map_mk_eq_map_mk_iff (hκ : κ.comp σ = τ.comp κ) (hs : Function.Surjective κ) {a b : G} :
    map κ hκ (mk σ a) = map κ hκ (mk σ b) ↔ ∃ n ∈ κ.ker, mk σ a = mk σ (n * b) := by
  have h (x : G) : κ (σ x) = τ (κ x) := DFunLike.congr_fun hκ x
  refine ⟨fun hab ↦ ?_, fun ⟨n, hn, hab⟩ ↦ ?_⟩
  · rw [map_mk, map_mk] at hab
    obtain ⟨y, hy⟩ := mk_eq_mk_iff.mp hab
    obtain ⟨x, rfl⟩ := hs y
    refine ⟨x⁻¹ * a * σ x * b⁻¹, ?_, mk_eq_mk_iff.mpr ⟨x, by group⟩⟩
    simp only [mem_ker, map_mul, map_inv, h, ← hy]
    group
  · rw [hab, map_mk, map_mk, map_mul, mem_ker.mp hn, one_mul]

/-- The injectivity criterion behind the component-group lemma. The map on twisted conjugacy
classes induced by a surjective homomorphism `κ` is injective exactly when, for every `b`, each
element of the kernel of `κ` is a value of the Lang map of the twisted endomorphism
`x ↦ b * σ x * b⁻¹`. -/
theorem map_injective_iff (hκ : κ.comp σ = τ.comp κ) (hs : Function.Surjective κ) :
    Function.Injective (map κ hκ) ↔ ∀ b : G,
      (κ.ker : Set G) ⊆ Set.range (commutatorMap ((MulAut.conj b : G →* G).comp σ)) := by
  refine ⟨fun hinj b n hn ↦ mk_mul_eq_mk_iff.mp (hinj ?_), fun h c c' hcc' ↦ ?_⟩
  · rw [map_mk, map_mk, map_mul, mem_ker.mp hn, one_mul]
  · obtain ⟨a, rfl⟩ := mk_surjective σ c
    obtain ⟨b, rfl⟩ := mk_surjective σ c'
    obtain ⟨n, hn, hab⟩ := (map_mk_eq_map_mk_iff hκ hs).mp hcc'
    rw [hab, mk_mul_eq_mk_iff.mpr (h b hn)]

/-- **The component-group lemma**. Let `N` be a normal subgroup stable under `σ` such that for
every `b` each element of `N` is a value of the Lang map of the twisted endomorphism
`x ↦ b * σ x * b⁻¹`, for instance because each of these Lang maps is surjective on `N`. Then the
quotient map induces a bijection `H¹(σ, G) ≃ H¹(σ, G ⧸ N)` on twisted conjugacy classes, for the
endomorphism of `G ⧸ N` induced by `σ`. -/
theorem map_mk'_bijective (N : Subgroup G) [N.Normal] (hN : N ≤ N.comap σ)
    (h : ∀ b : G,
      (N : Set G) ⊆ Set.range (commutatorMap ((MulAut.conj b : G →* G).comp σ))) :
    Function.Bijective (map (τ := QuotientGroup.map N N σ hN) (QuotientGroup.mk' N)
      (MonoidHom.ext fun x ↦ (QuotientGroup.map_mk' N N σ hN x).symm)) :=
  ⟨(map_injective_iff _ (QuotientGroup.mk'_surjective N)).mpr (by rwa [QuotientGroup.ker_mk']),
    map_surjective _ (QuotientGroup.mk'_surjective N)⟩

/-- **Comparison of fibres.** Let `κ : G → G'`, `ι : G → B`, `ι' : G' → B'` and `ξ : B → B'` be
homomorphisms that intertwine the given endomorphisms of these groups, with `ι' ∘ κ = ξ ∘ ι`. Let
`κ` induce a bijection on twisted conjugacy classes, and suppose that an element of `ι(G)` is
twisted conjugate to `b` as soon as its image under `ξ` is twisted conjugate to `ξ b`. Then `κ`
identifies the fibre of `H¹(G) → H¹(B)` over the class of `b` with the fibre of `H¹(G') → H¹(B')`
over the class of `ξ b`. -/
noncomputable def mapFiberEquiv {B B' : Type*} [Group B] [Group B'] {β : B →* B} {β' : B' →* B'}
    {ι : G →* B} (hι : ι.comp σ = β.comp ι) {ι' : G' →* B'} (hι' : ι'.comp τ = β'.comp ι')
    (hκ : κ.comp σ = τ.comp κ) (hbij : Function.Bijective (map κ hκ)) {ξ : B →* B'}
    (hξ : ξ.comp β = β'.comp ξ) (hcomm : ι'.comp κ = ξ.comp ι) {b : B}
    (hb : ∀ g, mk β' (ξ (ι g)) = mk β' (ξ b) → mk β (ι g) = mk β b) :
    {c : σ.TwistedConjClasses // map ι hι c = mk β b} ≃
      {c : τ.TwistedConjClasses // map ι' hι' c = mk β' (ξ b)} :=
  (Equiv.ofBijective _ hbij).subtypeEquiv fun c ↦ by
    obtain ⟨g, rfl⟩ := mk_surjective σ c
    have hg : ι' (κ g) = ξ (ι g) := DFunLike.congr_fun hcomm g
    simp only [Equiv.ofBijective_apply, map_mk, hg]
    exact ⟨fun h ↦ by simpa only [map_mk] using congrArg (map ξ hξ) h, hb g⟩

/-- The comparison of fibres is the map induced by `κ`. -/
@[simp]
theorem coe_mapFiberEquiv {B B' : Type*} [Group B] [Group B'] {β : B →* B} {β' : B' →* B'}
    {ι : G →* B} (hι : ι.comp σ = β.comp ι) {ι' : G' →* B'} (hι' : ι'.comp τ = β'.comp ι')
    (hκ : κ.comp σ = τ.comp κ) (hbij : Function.Bijective (map κ hκ)) {ξ : B →* B'}
    (hξ : ξ.comp β = β'.comp ξ) (hcomm : ι'.comp κ = ξ.comp ι) {b : B}
    (hb : ∀ g, mk β' (ξ (ι g)) = mk β' (ξ b) → mk β (ι g) = mk β b)
    (c : {c : σ.TwistedConjClasses // map ι hι c = mk β b}) :
    (mapFiberEquiv hι hι' hκ hbij hξ hcomm hb c : τ.TwistedConjClasses) = map κ hκ c :=
  (rfl)

/-- The inverse of the comparison of fibres sends `c` to the class that `κ` maps to `c`. -/
@[simp]
theorem map_coe_mapFiberEquiv_symm {B B' : Type*} [Group B] [Group B'] {β : B →* B}
    {β' : B' →* B'} {ι : G →* B} (hι : ι.comp σ = β.comp ι) {ι' : G' →* B'}
    (hι' : ι'.comp τ = β'.comp ι') (hκ : κ.comp σ = τ.comp κ)
    (hbij : Function.Bijective (map κ hκ)) {ξ : B →* B'}
    (hξ : ξ.comp β = β'.comp ξ) (hcomm : ι'.comp κ = ξ.comp ι) {b : B}
    (hb : ∀ g, mk β' (ξ (ι g)) = mk β' (ξ b) → mk β (ι g) = mk β b)
    (c : {c : τ.TwistedConjClasses // map ι' hι' c = mk β' (ξ b)}) :
    map κ hκ ((mapFiberEquiv hι hι' hκ hbij hξ hcomm hb).symm c).val = c := by
  rw [← coe_mapFiberEquiv hι hι' hκ hbij hξ hcomm hb, Equiv.apply_symm_apply]

end Surjective

end TwistedConjClasses

end MonoidHom
