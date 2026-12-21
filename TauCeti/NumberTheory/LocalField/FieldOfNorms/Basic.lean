/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.IntermediateField.FilteredColimit
public import TauCeti.FieldTheory.IntermediateField.RelNorm

/-!
# The field of norms: norm-compatible families

Let `L / K` be a field extension and `𝓔_{L/K}` the finite subextensions of `L / K`, directed by
inclusion (`TauCeti.IntermediateField.FiniteSubextension K L`). The **field of norms** `X_K(L)` of
Fontaine and Wintenberger is the set of families `(α_E)_{E ∈ 𝓔_{L/K}}`, `α_E ∈ E`, that are
compatible under the relative norms: `N_{E'/E}(α_{E'}) = α_E` whenever `E ⊆ E'`. Under termwise
multiplication it is a commutative monoid, and its units form the inverse limit `lim E^×` of the
multiplicative groups along the norms. For an infinite arithmetically profinite extension `L / K`
of a local field `K` whose residue field has characteristic `p`, it carries an addition, defined
by a limit of norms, which makes it a complete discretely valued field of characteristic `p`; this
file builds its multiplicative structure, which needs no hypothesis on `L / K`.

* A norm-compatible family with one zero coordinate is zero, so `X_K(L)` is a commutative group
  with zero: `X_K(L) = X_K(L)^× ∪ {0}`.
* Its group of units is the group of norm-compatible families of units, the inverse limit
  `lim E^×`.
* Only cofinal systems of finite subextensions matter: restricting to a cofinal family of finite
  subextensions, such as a tower `K_0 ⊆ K_1 ⊆ ⋯` exhausting `L`, is an isomorphism onto the
  norm-compatible families on that system.
* When `L / K` is finite, `L` is the greatest finite subextension and `X_K(L) ≅ L`
  multiplicatively.

## Main definitions

* `TauCeti.fieldOfNorms K L`: the norm-compatible families over all finite subextensions, the
  multiplicative monoid of the field of norms, built from `TauCeti.normCompatibleFamilies`.
* `TauCeti.normCompatibleUnits K L`: the norm-compatible families of units, the inverse limit
  `lim E^×`.
* `TauCeti.fieldOfNorms.unitsEquiv`: the units of `fieldOfNorms K L` are `lim E^×`.
* `TauCeti.fieldOfNorms.restrictEquiv`: restriction to a cofinal system of finite subextensions.
* `TauCeti.fieldOfNorms.equivOfFiniteDimensional`: `X_K(L) ≅ L` for finite `L / K`.

## Main results

* `TauCeti.fieldOfNorms.eq_zero_or_forall_ne_zero`: a norm-compatible family is zero or has no
  zero coordinate.
* `TauCeti.fieldOfNorms.instCommGroupWithZero`: `fieldOfNorms K L` is a commutative group with
  zero.

## References

* J.-M. Fontaine and J.-P. Wintenberger, *Le « corps des normes » de certaines extensions
  algébriques de corps locaux*, C. R. Acad. Sci. Paris Sér. A **288** (1979), 367–370.
* J.-P. Wintenberger, *Le corps des normes de certaines extensions infinies de corps locaux;
  applications*, Ann. Sci. ÉNS (4) **16** (1983), 59–89, §2.1.1.
-/

public section

open IntermediateField TauCeti.IntermediateField

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

variable (K L) in
/-- The **field of norms** `X_K(L)` as a multiplicative monoid: the families `(α_E)_E`, indexed
by the finite subextensions `E` of `L / K`, with `α_E ∈ E` and `N_{E'/E}(α_{E'}) = α_E` for
`E ⊆ E'`, under termwise multiplication. -/
def fieldOfNorms : Submonoid (∀ E : FiniteSubextension K L, E.val) :=
  normCompatibleFamilies Subtype.val

@[simp]
theorem mem_fieldOfNorms {α : ∀ E : FiniteSubextension K L, E.val} :
    α ∈ fieldOfNorms K L ↔
      ∀ ⦃E E' : FiniteSubextension K L⦄ (h : E.val ≤ E'.val), relNorm h (α E') = α E :=
  mem_normCompatibleFamilies.trans isNormCompatible_iff

/-- The zero family is norm-compatible, because finite subextensions are finite over each
other. -/
theorem zero_mem_fieldOfNorms : (0 : ∀ E : FiniteSubextension K L, E.val) ∈ fieldOfNorms K L :=
  mem_fieldOfNorms.2 fun _ E' h ↦ by
    have := E'.property
    simp [relNorm_zero h (finite_of_le h)]

/-- The termwise inverse of a norm-compatible family is norm-compatible. -/
theorem inv_mem_fieldOfNorms {α : ∀ E : FiniteSubextension K L, E.val}
    (hα : α ∈ fieldOfNorms K L) : α⁻¹ ∈ fieldOfNorms K L :=
  mem_fieldOfNorms.2 fun _ _ h ↦ by simp [mem_fieldOfNorms.1 hα h]

namespace fieldOfNorms

/-- Two elements of `X_K(L)` are equal when all of their coordinates agree. -/
@[ext]
theorem ext {α β : fieldOfNorms K L}
    (h : ∀ E, (α : ∀ E : FiniteSubextension K L, E.val) E = (β : ∀ E, E.val) E) : α = β :=
  Subtype.ext <| funext h

/-- **A norm-compatible family with one zero coordinate is zero**: every element of `X_K(L)`
is `0` or has all of its coordinates nonzero. -/
theorem eq_zero_or_forall_ne_zero {α : ∀ E : FiniteSubextension K L, E.val}
    (hα : α ∈ fieldOfNorms K L) : α = 0 ∨ ∀ E, α E ≠ 0 := by
  replace hα := mem_fieldOfNorms.1 hα
  refine or_iff_not_imp_right.2 fun h ↦ ?_
  obtain ⟨E, hE⟩ := not_forall_not.1 h
  funext E'
  have := E.property
  have := E'.property
  let E'' : FiniteSubextension K L := ⟨E.val ⊔ E'.val, inferInstance⟩
  have hE'' : E.val ≤ E''.val := le_sup_left
  have hE'E'' : E'.val ≤ E''.val := le_sup_right
  have h0 : α E'' = 0 := by_contra fun h0 ↦ relNorm_ne_zero hE'' h0 (by rw [hα hE'', hE])
  rw [Pi.zero_apply, ← hα hE'E'', h0, relNorm_zero hE'E'' (finite_of_le hE'E'')]

/-- The zero of `X_K(L)` is the zero family. -/
noncomputable instance instZero : Zero (fieldOfNorms K L) :=
  ⟨⟨0, zero_mem_fieldOfNorms⟩⟩

/-- The inverse in `X_K(L)` is the termwise inverse. -/
noncomputable instance instInv : Inv (fieldOfNorms K L) :=
  ⟨fun α ↦ ⟨α⁻¹, inv_mem_fieldOfNorms α.property⟩⟩

@[simp, norm_cast]
theorem coe_zero : ((0 : fieldOfNorms K L) : ∀ E : FiniteSubextension K L, E.val) = 0 :=
  (rfl)

@[simp]
theorem coe_inv (α : fieldOfNorms K L) :
    ((α⁻¹ : fieldOfNorms K L) : ∀ E : FiniteSubextension K L, E.val) =
      (α : ∀ E : FiniteSubextension K L, E.val)⁻¹ :=
  (rfl)

/-- `X_K(L)` is a commutative group with zero: its zero is the zero family, and the inverse of
a nonzero element is its termwise inverse. -/
noncomputable instance instCommGroupWithZero : CommGroupWithZero (fieldOfNorms K L) where
  __ := (fieldOfNorms K L).toCommMonoid
  zero_mul α := Subtype.ext <| by simp
  mul_zero α := Subtype.ext <| by simp
  inv_zero := ext fun _ ↦ inv_zero
  exists_pair_ne := ⟨0, 1, fun h ↦
    zero_ne_one (congrFun (congrArg Subtype.val h) ⟨⊥, inferInstance⟩)⟩
  mul_inv_cancel α hα := ext fun E ↦ mul_inv_cancel₀ <|
    ((eq_zero_or_forall_ne_zero α.property).resolve_left fun h ↦ hα (Subtype.ext h)) E

/-- A coordinate of an element of `X_K(L)` vanishes exactly when the element is `0`. -/
@[simp]
theorem coe_apply_eq_zero_iff {α : fieldOfNorms K L} {E : FiniteSubextension K L} :
    (α : ∀ E : FiniteSubextension K L, E.val) E = 0 ↔ α = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  exact Subtype.ext ((eq_zero_or_forall_ne_zero α.property).resolve_right fun h' ↦ h' E h)

end fieldOfNorms

section Units

variable (K L) in
/-- The **inverse limit `lim E^×`** of the multiplicative groups of the finite subextensions `E`
of `L / K` along the relative norms: the families of units whose underlying family is
norm-compatible. -/
def normCompatibleUnits : Subgroup (∀ E : FiniteSubextension K L, (E.val)ˣ) where
  carrier := {u | IsNormCompatible Subtype.val fun E ↦ (u E : E.val)}
  mul_mem' {u v} hu hv := isNormCompatible_iff.2 fun _ _ h ↦ by
    simp [isNormCompatible_iff.1 hu h, isNormCompatible_iff.1 hv h]
  one_mem' := isNormCompatible_iff.2 fun _ _ h ↦ by simp
  inv_mem' {u} hu := isNormCompatible_iff.2 fun _ _ h ↦ by simp [isNormCompatible_iff.1 hu h]

@[simp]
theorem mem_normCompatibleUnits {u : ∀ E : FiniteSubextension K L, (E.val)ˣ} :
    u ∈ normCompatibleUnits K L ↔ IsNormCompatible Subtype.val fun E ↦ (u E : E.val) :=
  Iff.rfl

/-- Two norm-compatible families of units are equal when their underlying coordinates agree. -/
@[ext]
theorem normCompatibleUnits.ext {u v : normCompatibleUnits K L}
    (h : ∀ E, ((u : ∀ E : FiniteSubextension K L, (E.val)ˣ) E : E.val) =
      ((v : ∀ E : FiniteSubextension K L, (E.val)ˣ) E : E.val)) : u = v :=
  Subtype.ext <| funext fun E ↦ Units.ext (h E)

namespace fieldOfNorms

variable (K L) in
/-- **The units of `X_K(L)` are `lim E^×`**: a unit of the field of norms is a norm-compatible
family of units of the finite subextensions. -/
noncomputable def unitsEquiv : (fieldOfNorms K L)ˣ ≃* normCompatibleUnits K L where
  toFun u := ⟨fun E ↦
      Units.mk0 (((u : fieldOfNorms K L) : ∀ E : FiniteSubextension K L, E.val) E) (by simp),
    mem_normCompatibleUnits.2 <| isNormCompatible_iff.2 fun _ _ h ↦ by
      simpa using mem_fieldOfNorms.1 (u : fieldOfNorms K L).property h⟩
  invFun v :=
    { val := ⟨fun E ↦ (v.val E : E.val),
        mem_normCompatibleFamilies.2 (mem_normCompatibleUnits.1 v.property)⟩
      inv := ⟨fun E ↦ ((v.val E)⁻¹ : (E.val)ˣ),
        mem_normCompatibleFamilies.2 (mem_normCompatibleUnits.1 (v⁻¹).property)⟩
      val_inv := ext fun E ↦ (v.val E).mul_inv
      inv_val := ext fun E ↦ (v.val E).inv_mul }
  left_inv _ := Units.ext <| ext fun _ ↦ by simp
  right_inv _ := normCompatibleUnits.ext fun _ ↦ by simp
  map_mul' _ _ := normCompatibleUnits.ext fun _ ↦ by simp

@[simp]
theorem coe_unitsEquiv_apply (u : (fieldOfNorms K L)ˣ) (E : FiniteSubextension K L) :
    (((unitsEquiv K L u : normCompatibleUnits K L) : ∀ E : FiniteSubextension K L, (E.val)ˣ) E :
        E.val) =
      ((u : fieldOfNorms K L) : ∀ E : FiniteSubextension K L, E.val) E := by
  simp [unitsEquiv]

@[simp]
theorem coe_unitsEquiv_symm_apply (v : normCompatibleUnits K L) (E : FiniteSubextension K L) :
    ((((unitsEquiv K L).symm v : (fieldOfNorms K L)ˣ) : fieldOfNorms K L) :
        ∀ E : FiniteSubextension K L, E.val) E =
      ((v : ∀ E : FiniteSubextension K L, (E.val)ˣ) E : E.val) := by
  simp [unitsEquiv]

end fieldOfNorms

end Units

section Cofinal

variable {ι : Type*} {f : ι → _root_.IntermediateField K L} [∀ i, FiniteDimensional K (f i)]

namespace fieldOfNorms

omit [∀ i, FiniteDimensional K (f i)] in
/-- The norm-compatible family over all finite subextensions extending a norm-compatible
family `β` over a cofinal system `f`: its coordinate at `E` is the norm of `β i` for a chosen
`f i ⊇ E`. Every choice of `i` gives the same coordinate. -/
private noncomputable def extendFamily (hcof : ∀ E : FiniteSubextension K L, ∃ i, E.val ≤ f i)
    (β : ∀ i, f i) (E : FiniteSubextension K L) : E.val :=
  relNorm (hcof E).choose_spec (β (hcof E).choose)

/-- The coordinate at `E` of the extension of a norm-compatible family `β` over a cofinal system
is the norm of `β i` for every `f i ⊇ E`. -/
private theorem relNorm_extendFamily (hcof : ∀ E : FiniteSubextension K L, ∃ i, E.val ≤ f i)
    {β : ∀ i, f i} (hβ : IsNormCompatible f β) {E : FiniteSubextension K L} {i : ι}
    (h : E.val ≤ f i) : relNorm h (β i) = extendFamily hcof β E := by
  obtain ⟨k, hk⟩ := hcof ⟨f i ⊔ f (hcof E).choose, inferInstance⟩
  rw [extendFamily, ← isNormCompatible_iff.1 hβ (le_sup_left.trans hk),
    ← isNormCompatible_iff.1 hβ (le_sup_right.trans hk), relNorm_relNorm, relNorm_relNorm]

/-- The restriction of an element of `X_K(L)` to a family `f` of finite subextensions is
norm-compatible. -/
theorem isNormCompatible_restrict (α : fieldOfNorms K L) :
    IsNormCompatible f fun i ↦ (α : ∀ E : FiniteSubextension K L, E.val) ⟨f i, inferInstance⟩ :=
  isNormCompatible_iff.2 fun i j h ↦
    mem_fieldOfNorms.1 α.property (E := ⟨f i, inferInstance⟩) (E' := ⟨f j, inferInstance⟩) h

/-- **Only cofinal systems matter**: for a family `f` of finite subextensions of `L / K` that is
cofinal among all finite subextensions, restriction is an isomorphism from `X_K(L)` onto the
norm-compatible families over `f`. -/
noncomputable def restrictEquiv (hcof : ∀ E : FiniteSubextension K L, ∃ i, E.val ≤ f i) :
    fieldOfNorms K L ≃* normCompatibleFamilies f where
  toFun α := ⟨fun i ↦ (α : ∀ E : FiniteSubextension K L, E.val) ⟨f i, inferInstance⟩,
    mem_normCompatibleFamilies.2 (isNormCompatible_restrict α)⟩
  invFun β := ⟨extendFamily hcof β, mem_fieldOfNorms.2 fun E E' h ↦ by
    have hβ := mem_normCompatibleFamilies.1 β.property
    rw [← relNorm_extendFamily hcof hβ (hcof E').choose_spec, relNorm_relNorm,
      relNorm_extendFamily hcof hβ]⟩
  left_inv α := ext fun E ↦ by
    obtain ⟨i, hi⟩ := hcof E
    exact (relNorm_extendFamily hcof (isNormCompatible_restrict α) hi).symm.trans
      (mem_fieldOfNorms.1 α.property (E' := ⟨f i, inferInstance⟩) hi)
  right_inv β := Subtype.ext <| funext fun i ↦ by
    simp [← relNorm_extendFamily hcof (mem_normCompatibleFamilies.1 β.property)
      (E := ⟨f i, inferInstance⟩) (le_refl (f i))]
  map_mul' _ _ := (rfl)

@[simp]
theorem coe_restrictEquiv_apply (hcof : ∀ E : FiniteSubextension K L, ∃ i, E.val ≤ f i)
    (α : fieldOfNorms K L) (i : ι) :
    ((restrictEquiv hcof α : normCompatibleFamilies f) : ∀ i, f i) i =
      (α : ∀ E : FiniteSubextension K L, E.val) ⟨f i, inferInstance⟩ :=
  (rfl)

/-- The coordinate at `E` of the element of `X_K(L)` restricting to `β` is the norm of `β i`, for
every `f i ⊇ E`. -/
theorem coe_restrictEquiv_symm_apply (hcof : ∀ E : FiniteSubextension K L, ∃ i, E.val ≤ f i)
    (β : normCompatibleFamilies f) {E : FiniteSubextension K L} {i : ι} (h : E.val ≤ f i) :
    (((restrictEquiv hcof).symm β : fieldOfNorms K L) : ∀ E : FiniteSubextension K L, E.val) E =
      relNorm h ((β : ∀ i, f i) i) :=
  (relNorm_extendFamily hcof (mem_normCompatibleFamilies.1 β.property) h).symm

end fieldOfNorms

end Cofinal

section FiniteDimensional

variable [FiniteDimensional K L]

namespace fieldOfNorms

variable (K L) in
/-- **The field of norms of a finite extension**: when `L / K` is finite, `L` is the greatest
finite subextension, and its coordinate identifies `X_K(L)` with `L` multiplicatively. -/
noncomputable def equivOfFiniteDimensional : fieldOfNorms K L ≃* L where
  toFun α := ((α : ∀ E : FiniteSubextension K L, E.val) ⟨⊤, inferInstance⟩ : L)
  invFun x := ⟨fun E ↦ relNorm le_top ⟨x, mem_top⟩, mem_fieldOfNorms.2 fun E E' h ↦ by simp⟩
  left_inv α := ext fun E ↦ by
    rw [← mem_fieldOfNorms.1 α.property (E' := ⟨⊤, inferInstance⟩) (le_top : E.val ≤ ⊤)]
  right_inv x := by simp
  map_mul' _ _ := (rfl)

@[simp]
theorem equivOfFiniteDimensional_apply (α : fieldOfNorms K L) :
    equivOfFiniteDimensional K L α =
      ((α : ∀ E : FiniteSubextension K L, E.val) ⟨⊤, inferInstance⟩ : L) :=
  (rfl)

@[simp]
theorem coe_equivOfFiniteDimensional_symm_apply (x : L) (E : FiniteSubextension K L) :
    (((equivOfFiniteDimensional K L).symm x : fieldOfNorms K L) :
        ∀ E : FiniteSubextension K L, E.val) E =
      relNorm le_top ⟨x, mem_top⟩ :=
  (rfl)

end fieldOfNorms

end FiniteDimensional

end TauCeti
