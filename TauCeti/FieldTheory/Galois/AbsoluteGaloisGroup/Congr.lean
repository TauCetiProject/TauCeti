/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
public import TauCeti.FieldTheory.KrullTopology
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# Absolute Galois groups of isomorphic fields

A field isomorphism identifies separable closures and hence, contravariantly, their absolute
Galois groups.  This file packages that identification as an isomorphism of topological groups.
It is useful when a field is presented through a canonical completion or another isomorphic
model, while Galois-cohomological constructions are available on the standard model.

These equivalences underlie the transport of cohomological Brauer groups along field
isomorphisms in `TauCeti.NumberTheory.ClassFieldTheory.Brauer.Congr`.

Subextensions of the chosen separable closures are transported by
`IntermediateField.separableClosureCongr`. This preserves degree, finiteness and normality.
The induced automorphism equivalence commutes with restriction from the absolute Galois
groups and identifies the corresponding fixing subgroups. Transport of intermediate fields is
also packaged as an order isomorphism between the lattices of intermediate fields.

## Main definitions

* `RingEquiv.separableClosureCongr`: the chosen equivalence of separable closures induced by a
  field isomorphism.
* `RingEquiv.absoluteGaloisGroupCongr`: the continuous group equivalence induced by a field
  isomorphism.
* `RingEquiv.intermediateFieldCongr`: the order isomorphism between the intermediate fields of
  `Kˢ/K` and of `Lˢ/L` induced by a field isomorphism `e : K ≃+* L`, sending `E` to
  `E.separableClosureCongr e`.
* `IsSepClosure.galEquivAbsoluteGaloisGroup`: the Galois group of any separable closure `Ω` of `K`
  is isomorphic to `AbsoluteGaloisGroup K` as a topological group.
* `AlgHom.separableClosureAction`: the common extension to `Lˢ` of compatible actions on `L` and on
  `Kˢ`, for an extension `L/K` and an embedding of `Kˢ` into `Lˢ`.

## Main results

* `AlgHom.existsUnique_extends_algEquiv_separableClosure`: compatible automorphisms of `L` and of
  `Kˢ` have a unique common extension to `Lˢ`, if `L` and the image of `Kˢ` generate `Lˢ`.
-/

public noncomputable section

open TauCeti

namespace RingEquiv

variable {K L : Type*} [Field K] [Field L]

/-- A field isomorphism induces a chosen ring equivalence of separable closures. -/
def separableClosureCongr (e : K ≃+* L) :
    SeparableClosure L ≃+* SeparableClosure K := by
  let _ : Algebra K L := e.toRingHom.toAlgebra
  let eA : K ≃ₐ[K] L := .ofCommutes e fun _ => rfl
  let σ : L →ₐ[K] SeparableClosure K :=
    (Algebra.ofId K (SeparableClosure K)).comp eA.symm.toAlgHom
  exact separableClosureRingEquiv K L σ

/-- The chosen equivalence of separable closures extends `e.symm`. -/
@[simp]
theorem separableClosureCongr_algebraMap (e : K ≃+* L) (y : L) :
    e.separableClosureCongr (algebraMap L (SeparableClosure L) y) =
      algebraMap K (SeparableClosure K) (e.symm y) := by
  let _ : Algebra K L := e.toRingHom.toAlgebra
  exact separableClosureRingEquiv_algebraMap K L _ y

/-- The inverse of the chosen equivalence of separable closures extends `e`. -/
@[simp]
theorem separableClosureCongr_symm_algebraMap (e : K ≃+* L) (x : K) :
    e.separableClosureCongr.symm (algebraMap K (SeparableClosure K) x) =
      algebraMap L (SeparableClosure L) (e x) := by
  rw [symm_apply_eq, separableClosureCongr_algebraMap, e.symm_apply_apply]

/-- A field isomorphism `K ≃+* L` induces a contravariant continuous equivalence
`G_L ≃ₜ* G_K` of absolute Galois groups. -/
def absoluteGaloisGroupCongr (e : K ≃+* L) :
    AbsoluteGaloisGroup L ≃ₜ* AbsoluteGaloisGroup K := by
  let _ : Algebra K L := e.toRingHom.toAlgebra
  let eA : K ≃ₐ[K] L := .ofCommutes e fun _ => rfl
  let σ : L →ₐ[K] SeparableClosure K :=
    (Algebra.ofId K (SeparableClosure K)).comp eA.symm.toAlgHom
  have hrange : σ.fieldRange = ⊥ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact IntermediateField.mem_bot.mpr ⟨e.symm y, rfl⟩
    · intro hx
      obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp hx
      exact ⟨e y, congrArg (algebraMap K (SeparableClosure K)) (eA.symm_apply_apply y)⟩
  let ψ := absoluteGaloisGroupEquivFixingSubgroup K L σ
  have htop : σ.fieldRange.fixingSubgroup = ⊤ := by simp [hrange]
  let f : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K :=
    σ.fieldRange.fixingSubgroup.subtype.comp ψ.toMonoidHom
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => ψ.injective (Subtype.ext h), fun g => ?_⟩
    have hg : g ∈ σ.fieldRange.fixingSubgroup := by rw [htop]; trivial
    refine ⟨ψ.symm ⟨g, hg⟩, ?_⟩
    exact congrArg Subtype.val (ψ.apply_symm_apply ⟨g, hg⟩)
  let φ := MulEquiv.ofBijective f hf
  have hcont : Continuous φ := continuous_subtypeVal.comp ψ.continuous
  exact
    { φ with
      continuous_toFun := hcont
      continuous_invFun := (Continuous.homeoOfEquivCompactToT2 hcont).symm.continuous }

/-- The absolute-Galois-group equivalence induced by a field isomorphism acts by conjugation
through the chosen equivalence of separable closures. -/
@[simp]
theorem absoluteGaloisGroupCongr_apply (e : K ≃+* L) (g : AbsoluteGaloisGroup L)
    (x : SeparableClosure K) :
    absoluteGaloisGroupCongr e g x =
      e.separableClosureCongr (g (e.separableClosureCongr.symm x)) := by
  let _ : Algebra K L := e.toRingHom.toAlgebra
  let eA : K ≃ₐ[K] L := .ofCommutes e fun _ => rfl
  let σ : L →ₐ[K] SeparableClosure K :=
    (Algebra.ofId K (SeparableClosure K)).comp eA.symm.toAlgHom
  exact absoluteGaloisGroupEquivFixingSubgroup_apply K L σ g x

/-- The inverse of the absolute-Galois-group equivalence induced by a field isomorphism acts by
conjugation through the inverse of the chosen equivalence of separable closures. -/
@[simp]
theorem absoluteGaloisGroupCongr_symm_apply (e : K ≃+* L) (g : AbsoluteGaloisGroup K)
    (x : SeparableClosure L) :
    (absoluteGaloisGroupCongr e).symm g x =
      e.separableClosureCongr.symm (g (e.separableClosureCongr x)) := by
  have h := absoluteGaloisGroupCongr_apply e ((absoluteGaloisGroupCongr e).symm g)
    (e.separableClosureCongr x)
  rw [ContinuousMulEquiv.apply_symm_apply, symm_apply_apply] at h
  rw [h, symm_apply_apply]

/-- Restriction to identified normal subextensions commutes with field transport.
The coefficient embedding identifies the subextensions inside the chosen separable closures. -/
theorem restrictNormalHom_congr (e : K ≃+* L)
    (E : IntermediateField K (SeparableClosure K)) [Normal K E]
    (F : IntermediateField L (SeparableClosure L)) [Normal L F]
    (ι : E →+* F) (π : (F ≃ₐ[L] F) →* (E ≃ₐ[K] E))
    (hι : ∀ x : E, e.separableClosureCongr.symm (E.val x) = F.val (ι x))
    (hπ : ∀ g x, ι (π g x) = g (ι x)) (g : AbsoluteGaloisGroup L) :
    π (AlgEquiv.restrictNormalHom F g) =
      AlgEquiv.restrictNormalHom E (e.absoluteGaloisGroupCongr g) := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.val_injective
  apply e.separableClosureCongr.symm.injective
  calc
    e.separableClosureCongr.symm (E.val (π (AlgEquiv.restrictNormalHom F g) x)) =
        F.val (ι (π (AlgEquiv.restrictNormalHom F g) x)) := hι _
    _ = F.val (AlgEquiv.restrictNormalHom F g (ι x)) := congrArg F.val (hπ _ x)
    _ = g (F.val (ι x)) := AlgEquiv.restrictNormal_commutes g F (ι x)
    _ = g (e.separableClosureCongr.symm (E.val x)) := congrArg g (hι x).symm
    _ = _ := by
      have hr : E.val (AlgEquiv.restrictNormalHom E (e.absoluteGaloisGroupCongr g) x) =
          e.absoluteGaloisGroupCongr g (E.val x) :=
        AlgEquiv.restrictNormal_commutes (e.absoluteGaloisGroupCongr g) E x
      simpa only [absoluteGaloisGroupCongr_apply, symm_apply_apply,
        IntermediateField.coe_val] using (congrArg e.separableClosureCongr.symm hr).symm

end RingEquiv

namespace IntermediateField

variable {K L : Type*} [Field K] [Field L]
    (E : IntermediateField K (SeparableClosure K)) (e : K ≃+* L)

/-- Transport a subextension through the chosen identification of separable closures. -/
def separableClosureCongr : IntermediateField L (SeparableClosure L) :=
  (E.toSubfield.comap e.separableClosureCongr.toRingHom).toIntermediateField (fun r => by
    -- Unpack comap membership to apply the separable-closure algebraMap formula.
    change e.separableClosureCongr (algebraMap L (SeparableClosure L) r) ∈ E
    simp)

/-- Membership in a transported subextension is tested in the original separable closure. -/
@[simp]
theorem mem_separableClosureCongr (x : SeparableClosure L) :
    x ∈ E.separableClosureCongr e ↔ e.separableClosureCongr x ∈ E := Iff.rfl

/-- The chosen identification restricts to an isomorphism of the underlying fields. -/
def separableClosureCongrEquiv : E ≃+* E.separableClosureCongr e where
  toFun x := ⟨e.separableClosureCongr.symm x, by simp⟩
  invFun x := ⟨e.separableClosureCongr x, x.property⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

/-- The restricted field identification acts by the inverse separable-closure map. -/
@[simp]
theorem coe_separableClosureCongrEquiv (x : E) :
    (E.separableClosureCongrEquiv e x : SeparableClosure L) =
      e.separableClosureCongr.symm x := by rfl

/-- The inverse restricted identification acts by the separable-closure map. -/
@[simp]
theorem coe_separableClosureCongrEquiv_symm (x : E.separableClosureCongr e) :
    ((E.separableClosureCongrEquiv e).symm x : SeparableClosure K) =
      e.separableClosureCongr x := by rfl

/-- The restricted identification extends the base-field isomorphism. -/
@[simp]
theorem separableClosureCongrEquiv_algebraMap (r : K) :
    E.separableClosureCongrEquiv e (algebraMap K E r) =
      algebraMap L (E.separableClosureCongr e) (e r) := by
  apply Subtype.val_injective
  simp

/-- The inverse restricted identification extends the inverse base-field isomorphism. -/
@[simp]
theorem separableClosureCongrEquiv_symm_algebraMap (y : L) :
    (E.separableClosureCongrEquiv e).symm (algebraMap L (E.separableClosureCongr e) y) =
      algebraMap K E (e.symm y) := by
  rw [RingEquiv.symm_apply_eq, separableClosureCongrEquiv_algebraMap, e.apply_symm_apply]

private theorem separableClosureCongr_algebraMap_comp :
    (algebraMap L (E.separableClosureCongr e)).comp e.toRingHom =
      (E.separableClosureCongrEquiv e).toRingHom.comp (algebraMap K E) := by
  apply RingHom.ext
  intro r
  exact (E.separableClosureCongrEquiv_algebraMap e r).symm

/-- Transport preserves and reflects inclusion of subextensions. -/
@[simp]
theorem separableClosureCongr_le_iff {E F : IntermediateField K (SeparableClosure K)} :
    E.separableClosureCongr e ≤ F.separableClosureCongr e ↔ E ≤ F := by
  constructor
  · intro h x hx
    have := h (x := e.separableClosureCongr.symm x) (by simpa using hx)
    simpa using this
  · intro h x hx
    exact h hx

/-- Refining a subextension refines its transported image. -/
theorem separableClosureCongr_mono {E F : IntermediateField K (SeparableClosure K)}
    (h : E ≤ F) : E.separableClosureCongr e ≤ F.separableClosureCongr e :=
  (separableClosureCongr_le_iff e).2 h

/-- Transport along a field isomorphism preserves the degree. -/
@[simp]
theorem finrank_separableClosureCongr :
    Module.finrank L (E.separableClosureCongr e) = Module.finrank K E :=
  (Algebra.finrank_eq_of_equiv_equiv e (E.separableClosureCongrEquiv e)
    (E.separableClosureCongr_algebraMap_comp e)).symm

/-- A finite subextension remains finite after transport. -/
instance instFiniteDimensionalSeparableClosureCongr [FiniteDimensional K E] :
    FiniteDimensional L (E.separableClosureCongr e) := by
  apply Module.finite_of_finrank_pos
  rw [finrank_separableClosureCongr]
  exact Module.finrank_pos

/-- Normality is preserved by transport along a field isomorphism. -/
instance [Normal K E] : Normal L (E.separableClosureCongr e) :=
  Normal.of_equiv_equiv (f := e) (g := E.separableClosureCongrEquiv e)
    (E.separableClosureCongr_algebraMap_comp e)

/-- A transported normal subextension is Galois, with separability inherited from the closure. -/
instance [Normal K E] : IsGalois L (E.separableClosureCongr e) where

/-- Identify automorphisms by conjugating through the restricted field identification. -/
def separableClosureCongrAutEquiv :
    (E ≃ₐ[K] E) ≃* (E.separableClosureCongr e ≃ₐ[L] E.separableClosureCongr e) where
  toFun g :=
    .ofCommutes ((E.separableClosureCongrEquiv e).symm.trans
        (g.toRingEquiv.trans (E.separableClosureCongrEquiv e))) fun r ↦ by
        obtain ⟨r, rfl⟩ := e.surjective r
        -- Expose only composition of ring maps; keep the restricted identification opaque.
        change E.separableClosureCongrEquiv e
          (g ((E.separableClosureCongrEquiv e).symm
            (algebraMap L (E.separableClosureCongr e) (e r)))) = _
        rw [← separableClosureCongrEquiv_algebraMap, RingEquiv.symm_apply_apply,
          AlgEquiv.commutes, separableClosureCongrEquiv_algebraMap]
  invFun g :=
    .ofCommutes ((E.separableClosureCongrEquiv e).trans
        (g.toRingEquiv.trans (E.separableClosureCongrEquiv e).symm)) fun r ↦ by
        apply (E.separableClosureCongrEquiv e).injective
        -- Expose only composition of ring maps to cancel the inverse identification.
        change E.separableClosureCongrEquiv e
          ((E.separableClosureCongrEquiv e).symm
            (g (E.separableClosureCongrEquiv e (algebraMap K E r)))) = _
        rw [RingEquiv.apply_symm_apply, separableClosureCongrEquiv_algebraMap,
          AlgEquiv.commutes]
  left_inv g := by ext x; simp
  right_inv g := by ext x; simp
  map_mul' g h := by ext x; simp

/-- The transported automorphism acts by conjugation through the field identification. -/
@[simp]
theorem separableClosureCongrAutEquiv_apply (g : E ≃ₐ[K] E)
    (x : E.separableClosureCongr e) :
    E.separableClosureCongrAutEquiv e g x = E.separableClosureCongrEquiv e
      (g ((E.separableClosureCongrEquiv e).symm x)) := by rfl

/-- The inverse automorphism transport acts by the reverse conjugation. -/
@[simp]
theorem separableClosureCongrAutEquiv_symm_apply
    (g : E.separableClosureCongr e ≃ₐ[L] E.separableClosureCongr e) (x : E) :
    (E.separableClosureCongrAutEquiv e).symm g x =
      (E.separableClosureCongrEquiv e).symm (g (E.separableClosureCongrEquiv e x)) := by rfl

/-- Restriction to a normal subextension commutes with transport of the absolute Galois group. -/
theorem separableClosureCongrAutEquiv_restrictNormalHom [Normal K E]
    (g : AbsoluteGaloisGroup L) :
    E.separableClosureCongrAutEquiv e
        (AlgEquiv.restrictNormalHom E (e.absoluteGaloisGroupCongr g)) =
      AlgEquiv.restrictNormalHom (E.separableClosureCongr e) g := by
  ext x
  simp [AlgEquiv.restrictNormalHom_apply]

/-- Fixing subgroups are transported by the same absolute-Galois-group equivalence. -/
theorem fixingSubgroup_separableClosureCongr :
    (E.separableClosureCongr e).fixingSubgroup =
      E.fixingSubgroup.comap e.absoluteGaloisGroupCongr.toMonoidHom := by
  ext g
  rw [mem_fixingSubgroup_iff, Subgroup.mem_comap, mem_fixingSubgroup_iff]
  refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · -- `toMonoidHom` of a continuous equivalence has the same underlying function
    change e.absoluteGaloisGroupCongr g x = x
    rw [RingEquiv.absoluteGaloisGroupCongr_apply, h _ (by simpa using hx),
      RingEquiv.apply_symm_apply]
  · apply e.separableClosureCongr.injective
    have := h (e.separableClosureCongr y) hy
    -- as above, unfold the `toMonoidHom` coercion
    change e.absoluteGaloisGroupCongr g (e.separableClosureCongr y) = _ at this
    rwa [RingEquiv.absoluteGaloisGroupCongr_apply, RingEquiv.symm_apply_apply] at this

end IntermediateField

namespace RingEquiv

variable {K L : Type*} [Field K] [Field L] (e : K ≃+* L)

/-- A field isomorphism `e : K ≃+* L` identifies the intermediate fields of `Kˢ/K` with those of
`Lˢ/L`. The intermediate field `E` goes to its transport `E.separableClosureCongr e`, its image
under the inverse of the chosen identification `e.separableClosureCongr : Lˢ ≃+* Kˢ`, which
extends `e.symm`. -/
def intermediateFieldCongr :
    IntermediateField K (SeparableClosure K) ≃o IntermediateField L (SeparableClosure L) where
  toFun E := E.separableClosureCongr e
  invFun F := (F.toSubfield.comap e.separableClosureCongr.symm.toRingHom).toIntermediateField
    fun x ↦ by simp
  -- Membership in `invFun F` is by definition membership in `F` of the image under
  -- `e.separableClosureCongr.symm`; each `change` below unfolds it.
  left_inv E := IntermediateField.ext fun x ↦ by
    change e.separableClosureCongr.symm x ∈ E.separableClosureCongr e ↔ x ∈ E
    rw [IntermediateField.mem_separableClosureCongr, apply_symm_apply]
  right_inv F := IntermediateField.ext fun y ↦ by
    rw [IntermediateField.mem_separableClosureCongr]
    change e.separableClosureCongr.symm (e.separableClosureCongr y) ∈ F ↔ y ∈ F
    rw [symm_apply_apply]
  map_rel_iff' := IntermediateField.separableClosureCongr_le_iff e

/-- The transport of `E` is `E.separableClosureCongr e`, so the degree, finiteness, normality,
Galois and automorphism API of `IntermediateField.separableClosureCongr` applies to it. -/
@[simp]
theorem intermediateFieldCongr_apply (E : IntermediateField K (SeparableClosure K)) :
    e.intermediateFieldCongr E = E.separableClosureCongr e :=
  (rfl)

variable {e}

/-- An element of `Kˢ` lies in the inverse transport of an intermediate field of `Lˢ/L` exactly
when its image under the inverse identification lies in that intermediate field. -/
@[simp]
theorem mem_intermediateFieldCongr_symm {F : IntermediateField L (SeparableClosure L)}
    {x : SeparableClosure K} :
    x ∈ e.intermediateFieldCongr.symm F ↔ e.separableClosureCongr.symm x ∈ F :=
  Iff.rfl

end RingEquiv

section Extension

open IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Extension of an automorphism to the separable closure, with prescribed restriction.** Let
`τ : Kˢ →ₐ[K] Lˢ` be an embedding such that `L` and the image of `Kˢ` generate `Lˢ`, for instance
for `K` dense in the complete nonarchimedean field `L`. Let `σ` be an automorphism of `L` over `K`
and `h` an automorphism of `Kˢ` over `K` which agree on the elements of `Kˢ` that `τ` maps into `L`.
Then there is a unique automorphism of `Lˢ` that extends both `σ` and `h`. -/
theorem AlgHom.existsUnique_extends_algEquiv_separableClosure
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L) (hτ : adjoin L (Set.range τ) = ⊤)
    (σ : L ≃ₐ[K] L) (h : AbsoluteGaloisGroup K)
    (hσ : ∀ x y, τ x = algebraMap L _ y → τ (h x) = algebraMap L _ (σ y)) :
    ∃! g : SeparableClosure L ≃ₐ[K] SeparableClosure L,
      (∀ y, g (algebraMap L _ y) = algebraMap L _ (σ y)) ∧ ∀ x, g (τ x) = τ (h x) := by
  refine existsUnique_of_exists_of_unique ?_ fun g g' hg hg' ↦ AlgEquiv.ext <| RingHom.congr_fun
    (f := (g : _ →+* SeparableClosure L)) (g := (g' : _ →+* SeparableClosure L)) <|
    IntermediateField.ringHom_ext_of_adjoin_eq_top hτ
      (RingHom.ext fun y ↦ (hg.1 y).trans (hg'.1 y).symm)
      (Set.forall_mem_range.2 fun x ↦ (hg.2 x).trans (hg'.2 x).symm)
  -- Some automorphism `g₀` extends `σ`, and it acts on the normal extension `Kˢ` as some `h₀`.
  let e : SeparableClosure L ≃+* SeparableClosure L := σ.toRingEquiv.separableClosureCongr.symm
  have he (y : L) : e (algebraMap L _ y) = algebraMap L _ (σ y) :=
    σ.toRingEquiv.separableClosureCongr_symm_algebraMap y
  let g₀ : SeparableClosure L ≃ₐ[K] SeparableClosure L := .ofCommutes e fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K L (SeparableClosure L), he, σ.commutes]
  have hg₀ (y : L) : g₀ (algebraMap L _ y) = algebraMap L _ (σ y) := he y
  obtain ⟨h₀, hh₀⟩ := τ.exists_comp_eq_of_normal ((g₀ : _ →ₐ[K] _).comp τ)
  replace hh₀ (x) : g₀ (τ x) = τ (h₀ x) := (DFunLike.congr_fun hh₀ x).symm
  -- The automorphisms `h₀` and `h` agree on the elements `x` of `Kˢ` with `τ x ∈ L`, so `h` is
  -- `h₀` followed by the restriction of an automorphism `g₁` of `Lˢ` over `L`.
  obtain ⟨g₁, hg₁⟩ : h₀⁻¹ * h ∈ Set.range (absoluteGaloisGroupMap τ) := by
    refine (mem_range_absoluteGaloisGroupMap_iff τ).2 fun x ⟨y, hy⟩ ↦ ?_
    have : h x = h₀ x := τ.injective <|
      (hσ x y hy.symm).trans ((hg₀ y).symm.trans ((congrArg g₀ hy).trans (hh₀ x)))
    rw [AlgEquiv.mul_apply, this, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  refine ⟨(g₁.restrictScalars K).trans g₀, fun y ↦ by simp [hg₀], fun x ↦ ?_⟩
  rw [AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply, ← absoluteGaloisGroupMap_commutes τ,
    hh₀, hg₁, ← AlgEquiv.mul_apply, mul_inv_cancel_left]

section Action

variable {Γ : Type*} [Monoid Γ] (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
  (hτ : adjoin L (Set.range τ) = ⊤) (σ : Γ →* (L ≃ₐ[K] L)) (ρ : Γ →* AbsoluteGaloisGroup K)
  (h : ∀ γ x y, τ x = algebraMap L _ y → τ (ρ γ x) = algebraMap L _ (σ γ y))

/-- **Extension of an action to the separable closure.** Let `Γ` act on `L` and on `Kˢ` over `K`,
compatibly with an embedding `τ : Kˢ →ₐ[K] Lˢ` such that `L` and the image of `Kˢ` generate `Lˢ`.
This is the unique action of `Γ` on `Lˢ` that extends both, see
`AlgHom.existsUnique_extends_algEquiv_separableClosure`. -/
def AlgHom.separableClosureAction :
    Γ →* (SeparableClosure L ≃ₐ[K] SeparableClosure L) where
  toFun γ := (τ.existsUnique_extends_algEquiv_separableClosure hτ (σ γ) (ρ γ) (h γ)).choose
  map_one' := ((τ.existsUnique_extends_algEquiv_separableClosure hτ _ _ (h 1)).choose_spec.2 1
    (by simp)).symm
  map_mul' γ γ' := by
    have H (γ : Γ) :=
      (τ.existsUnique_extends_algEquiv_separableClosure hτ _ _ (h γ)).choose_spec.1
    refine ((τ.existsUnique_extends_algEquiv_separableClosure hτ _ _ (h (γ * γ'))).choose_spec.2 _
      ⟨fun y ↦ ?_, fun x ↦ ?_⟩).symm
    · rw [AlgEquiv.mul_apply, (H γ').1, (H γ).1, map_mul, AlgEquiv.mul_apply]
    · rw [AlgEquiv.mul_apply, (H γ').2, (H γ).2, map_mul, AlgEquiv.mul_apply]

/-- The action on `Lˢ` extends the action on `L`. -/
@[simp]
theorem AlgHom.separableClosureAction_algebraMap (γ : Γ) (y : L) :
    τ.separableClosureAction hτ σ ρ h γ (algebraMap L _ y) = algebraMap L _ (σ γ y) :=
  (τ.existsUnique_extends_algEquiv_separableClosure hτ _ _ (h γ)).choose_spec.1.1 y

/-- The action on `Lˢ` extends the action on `Kˢ`. -/
@[simp]
theorem AlgHom.separableClosureAction_apply (γ : Γ) (x : SeparableClosure K) :
    τ.separableClosureAction hτ σ ρ h γ (τ x) = τ (ρ γ x) :=
  (τ.existsUnique_extends_algEquiv_separableClosure hτ _ _ (h γ)).choose_spec.1.2 x

/-- An automorphism of `Lˢ` that acts on `L` and on `Kˢ` as `γ` is the action of `γ`. -/
theorem AlgHom.eq_separableClosureAction {γ : Γ}
    {g : SeparableClosure L ≃ₐ[K] SeparableClosure L}
    (hg : ∀ y, g (algebraMap L _ y) = algebraMap L _ (σ γ y)) (hg' : ∀ x, g (τ x) = τ (ρ γ x)) :
    g = τ.separableClosureAction hτ σ ρ h γ :=
  (τ.existsUnique_extends_algEquiv_separableClosure hτ _ _ (h γ)).choose_spec.2 g ⟨hg, hg'⟩

end Action

end Extension

namespace IsSepClosure

variable (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- **The Galois group of any separable closure is the absolute Galois group.** For a separable
closure `Ω` of `K`, conjugation by the `K`-isomorphism `IsSepClosure.equiv` between
`SeparableClosure K` and `Ω` identifies `Gal(Ω/K)` with `AbsoluteGaloisGroup K` as topological
groups. This lets results stated for `AbsoluteGaloisGroup K` be used for a concrete separable
closure, such as `ℂ` over `ℝ`. -/
def galEquivAbsoluteGaloisGroup : Gal(Ω/K) ≃ₜ* AbsoluteGaloisGroup K :=
  (equiv K (SeparableClosure K) Ω).symm.autCongrContinuousMulEquiv

/-- `galEquivAbsoluteGaloisGroup K Ω σ` acts on `SeparableClosure K` as `σ` conjugated by
`IsSepClosure.equiv`. -/
@[simp]
theorem galEquivAbsoluteGaloisGroup_apply (σ : Gal(Ω/K)) (x : SeparableClosure K) :
    galEquivAbsoluteGaloisGroup K Ω σ x =
      (equiv K (SeparableClosure K) Ω).symm (σ (equiv K (SeparableClosure K) Ω x)) := by
  simp [galEquivAbsoluteGaloisGroup]

/-- The inverse of `galEquivAbsoluteGaloisGroup K Ω` acts on `Ω` as `τ` conjugated by the inverse
of `IsSepClosure.equiv`. -/
@[simp]
theorem galEquivAbsoluteGaloisGroup_symm_apply (τ : AbsoluteGaloisGroup K) (x : Ω) :
    (galEquivAbsoluteGaloisGroup K Ω).symm τ x =
      equiv K (SeparableClosure K) Ω (τ ((equiv K (SeparableClosure K) Ω).symm x)) := by
  simp [galEquivAbsoluteGaloisGroup]

end IsSepClosure
