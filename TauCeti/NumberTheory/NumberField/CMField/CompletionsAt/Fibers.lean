/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt.HermitianPlace

/-!
# The completions at finitely many places along the fibres of a map on places

For a finite set `V` of finite places of a CM field `E`, `E_V = CompletionsAt E V` is the product
of the completions at the places of `V ∪ conj V`. This file restricts `E_V` to a subset and
splits it along the fibres of a map `blk` on places that is invariant under conjugation.

## Main definitions

* `NumberField.IsCMField.CompletionsAt.restrictTo`: the restriction `E_V → E_W` for `W ⊆ V`.
* `NumberField.IsCMField.CompletionsAt.fiber`: the places of `V` that `blk` sends to `i`.
* `NumberField.IsCMField.CompletionsAt.fibersEquiv`: the ring isomorphism
  `E_V ≃ ∏ᵢ E_{fiber V blk i}` for a conjugation-invariant `blk`.
* `NumberField.IsCMField.CompletionsAt.unitsToFibers`: the components of a unit of `E_V` at the
  fibres, as a group homomorphism.

## Main results

* `NumberField.IsCMField.CompletionsAt.mem_integers_iff_restrictTo_fibers`: an element of
  `E_V` is integral exactly when its restrictions to the fibres are.
* `continuous_restrictTo`, `continuous_toFibers`, `continuous_ofFibers`: the restriction, the
  components at the fibres and gluing are continuous.

## Provenance

Adapted from `placeFiber`, `evalFiber`, `forall_placeFiber`, `eq_iff_evalFiber_eq` and
`mem_O_iff_evalFiber_mem` in `src/New/Spanning/Frames/FixedLines.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There
the places are those of a fixed filling datum; here `V` and `blk` are arbitrary.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

namespace CompletionsAt

/-! ### Restriction to fewer places -/

/-- The restriction `E_V → E_W` for `W ⊆ V`: keep the components at the places of `W ∪ conj W`. -/
def restrictTo {W V : Finset (HeightOneSpectrum (𝓞 E))} (h : W ⊆ V) :
    CompletionsAt E V →+* CompletionsAt E W :=
  (equivPi W).symm.toRingHom.comp ((RingHom.pi fun w : ↥(conjClosure W) ↦
    Pi.evalRingHom (fun w : ↥(conjClosure V) ↦ w.val.adicCompletion E)
      ⟨w.val, conjClosure_mono h w.prop⟩).comp (equivPi V).toRingHom)

variable {W V : Finset (HeightOneSpectrum (𝓞 E))}

/-- The component of a restriction at a place of `W ∪ conj W` is the component at that place. -/
@[simp]
theorem restrictTo_apply (h : W ⊆ V) (y : CompletionsAt E V) (w : ↥(conjClosure W)) :
    restrictTo h y w = y ⟨w.val, conjClosure_mono h w.prop⟩ := by
  simp [restrictTo]

/-- Restriction `E_V → E_W` is continuous. -/
@[fun_prop]
theorem continuous_restrictTo (h : W ⊆ V) : Continuous (restrictTo (E := E) h) := by
  have h_eq : ⇑(restrictTo (E := E) h) = (equivPi W).symm ∘
      (fun z : (∀ w : ↥(conjClosure V), w.val.adicCompletion E) ↦
        fun w : ↥(conjClosure W) ↦ z ⟨w.val, conjClosure_mono h w.prop⟩) ∘ equivPi V :=
    rfl
  rw [h_eq]
  exact (continuous_equivPi_symm W).comp ((continuous_pi fun w ↦
    continuous_apply (⟨w.val, conjClosure_mono h w.prop⟩ : ↥(conjClosure V))).comp
      (continuous_equivPi V))

/-- Restriction commutes with the involution. -/
@[simp]
theorem restrictTo_star (h : W ⊆ V) (y : CompletionsAt E V) :
    restrictTo h (star y) = star (restrictTo h y) := by
  ext w
  rw [restrictTo_apply, star_apply, star_apply, restrictTo_apply]

/-- Restriction from `V` after restriction from the finite adeles is restriction to `W`. -/
@[simp]
theorem restrictTo_restrict (h : W ⊆ V) (a : 𝔸ᶠ[E]) :
    restrictTo h (restrict V a) = restrict W a := by
  ext w
  rw [restrictTo_apply, restrict_apply, restrict_apply]

/-- Restriction to `U` after restriction to `W` is restriction to `U`. -/
@[simp]
theorem restrictTo_restrictTo {U : Finset (HeightOneSpectrum (𝓞 E))} (h' : U ⊆ W) (h : W ⊆ V)
    (y : CompletionsAt E V) : restrictTo h' (restrictTo h y) = restrictTo (h'.trans h) y := by
  ext w
  simp only [restrictTo_apply]

/-- Restriction from `V` to itself is the identity. -/
@[simp]
theorem restrictTo_refl (y : CompletionsAt E V) : restrictTo (subset_refl V) y = y := by
  ext w
  simp only [restrictTo_apply]

/-- Restriction keeps the integers. -/
theorem restrictTo_mem_integers (h : W ⊆ V) {y : CompletionsAt E V}
    (hy : y ∈ integers V) : restrictTo h y ∈ integers W :=
  mem_integers.2 fun w ↦ by
    rw [restrictTo_apply]
    exact mem_integers.1 hy ⟨w.val, conjClosure_mono h w.prop⟩

/-! ### The fibres of a map on places -/

variable {ι : Type*} [DecidableEq ι] (V) (blk : HeightOneSpectrum (𝓞 E) → ι)

/-- The places of `V` that `blk` sends to `i`. -/
def fiber (i : ι) : Finset (HeightOneSpectrum (𝓞 E)) :=
  V.filter (blk · = i)

omit [NumberField E] [IsCMField E] in
/-- A fibre of `blk` lies in `V`. -/
theorem fiber_subset (i : ι) : fiber V blk i ⊆ V :=
  Finset.filter_subset _ _

omit [NumberField E] [IsCMField E] in
variable {V blk} in
/-- A place lies in the fibre of `blk` over `i` when it lies in `V` and `blk` sends it to `i`. -/
@[simp]
theorem mem_fiber {i : ι} {w : HeightOneSpectrum (𝓞 E)} : w ∈ fiber V blk i ↔ w ∈ V ∧ blk w = i :=
  Finset.mem_filter

variable {V blk}

/-- For a conjugation-invariant `blk`, a place lies in `conjClosure (fiber V blk i)` when it lies
in `conjClosure V` and `blk` sends it to `i`. -/
theorem mem_conjClosure_fiber_iff (hblk : ∀ w, blk w.conjPlace = blk w) {i : ι}
    {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ conjClosure (fiber V blk i) ↔ w ∈ conjClosure V ∧ blk w = i := by
  simp only [conjClosure, Set.mem_union, Finset.mem_coe, Set.mem_preimage, mem_fiber, hblk]
  tauto

variable (V blk)

/-- The components at all the fibres of `blk`. -/
def toFibers : CompletionsAt E V →+* ∀ i, CompletionsAt E (fiber V blk i) :=
  RingHom.pi fun i ↦ restrictTo (fiber_subset V blk i)

/-- The component of `y` at the fibre `i` is the restriction of `y` to the fibre. -/
@[simp]
theorem toFibers_apply_eq_restrictTo (y : CompletionsAt E V) (i : ι) :
    toFibers V blk y i = restrictTo (fiber_subset V blk i) y :=
  (rfl)

/-- The component at the fibre `i` of `y`, read at a place, is the component of `y` there. -/
theorem toFibers_apply (y : CompletionsAt E V) (i : ι) (w : ↥(conjClosure (fiber V blk i))) :
    toFibers V blk y i w = y ⟨w.val, conjClosure_mono (fiber_subset V blk i) w.prop⟩ :=
  restrictTo_apply (fiber_subset V blk i) y w

/-- Taking the components at the fibres is continuous. -/
@[fun_prop]
theorem continuous_toFibers : Continuous (toFibers (E := E) V blk) :=
  continuous_pi fun i ↦ continuous_restrictTo (fiber_subset V blk i)

/-- The components of a unit of `E_V` at all the fibres of `blk`. -/
def unitsToFibers : (CompletionsAt E V)ˣ →* ∀ i, (CompletionsAt E (fiber V blk i))ˣ :=
  MonoidHom.pi fun i ↦ Units.map (restrictTo (fiber_subset V blk i)).toMonoidHom

/-- The restriction of a unit is the restriction of its value. -/
@[simp]
theorem coe_unitsToFibers (g : (CompletionsAt E V)ˣ) (i : ι) :
    ((unitsToFibers V blk g i : (CompletionsAt E (fiber V blk i))ˣ) :
      CompletionsAt E (fiber V blk i)) =
      restrictTo (fiber_subset V blk i) (g : CompletionsAt E V) :=
  (rfl)

/-- The inverse of the restriction of a unit is the restriction of its inverse. -/
@[simp]
theorem coe_unitsToFibers_inv (g : (CompletionsAt E V)ˣ) (i : ι) :
    (((unitsToFibers V blk g i)⁻¹ : (CompletionsAt E (fiber V blk i))ˣ) :
      CompletionsAt E (fiber V blk i)) =
      restrictTo (fiber_subset V blk i) ((g⁻¹ : (CompletionsAt E V)ˣ) : CompletionsAt E V) := by
  rw [← Pi.inv_apply, ← map_inv, coe_unitsToFibers]

variable {V blk}

/-- Glue elements over the fibres of a conjugation-invariant `blk` to an element over `V`. -/
def ofFibers (hblk : ∀ w, blk w.conjPlace = blk w) (y : ∀ i, CompletionsAt E (fiber V blk i)) :
    CompletionsAt E V :=
  (equivPi V).symm fun w ↦ y (blk w.val) ⟨w.val, (mem_conjClosure_fiber_iff hblk).2 ⟨w.prop, rfl⟩⟩

/-- The glued element at a place `w` is the component at the fibre of `w`. -/
@[simp]
theorem ofFibers_apply (hblk : ∀ w, blk w.conjPlace = blk w)
    (y : ∀ i, CompletionsAt E (fiber V blk i)) (w : ↥(conjClosure V)) :
    ofFibers hblk y w =
      y (blk w.val) ⟨w.val, (mem_conjClosure_fiber_iff hblk).2 ⟨w.prop, rfl⟩⟩ :=
  equivPi_symm_apply _ w

/-- Gluing along the fibres is continuous. -/
@[fun_prop]
theorem continuous_ofFibers (hblk : ∀ w, blk w.conjPlace = blk w) :
    Continuous (ofFibers (V := V) hblk) :=
  (continuous_equivPi_symm V).comp (continuous_pi fun w ↦ (continuous_apply _).comp
    ((continuous_toFun _).comp (continuous_apply (blk w.val))))

/-- Gluing the components at the fibres gives back the element. -/
@[simp]
theorem ofFibers_toFibers (hblk : ∀ w, blk w.conjPlace = blk w) (y : CompletionsAt E V) :
    ofFibers hblk (toFibers V blk y) = y := by
  ext w
  rw [ofFibers_apply, toFibers_apply]

/-- The components at the fibres of a glued element are the given ones. -/
@[simp]
theorem toFibers_ofFibers (hblk : ∀ w, blk w.conjPlace = blk w)
    (y : ∀ i, CompletionsAt E (fiber V blk i)) :
    toFibers V blk (ofFibers hblk y) = y := by
  funext i
  ext w
  rw [toFibers_apply, ofFibers_apply]
  obtain ⟨w, hw⟩ := w
  obtain ⟨-, rfl⟩ := (mem_conjClosure_fiber_iff hblk).1 hw
  rfl

/-- Gluing the restrictions to the fibres gives back the element. -/
@[simp]
theorem ofFibers_restrictTo (hblk : ∀ w, blk w.conjPlace = blk w) (y : CompletionsAt E V) :
    ofFibers hblk (fun i ↦ restrictTo (fiber_subset V blk i) y) = y := by
  simp only [← toFibers_apply_eq_restrictTo, ofFibers_toFibers]

/-- The restriction of a glued element to a fibre is the given component. -/
@[simp]
theorem restrictTo_ofFibers (hblk : ∀ w, blk w.conjPlace = blk w)
    (y : ∀ i, CompletionsAt E (fiber V blk i)) (i : ι) :
    restrictTo (fiber_subset V blk i) (ofFibers hblk y) = y i := by
  rw [← toFibers_apply_eq_restrictTo, toFibers_ofFibers]

/-- Two elements of `E_V` agree when their restrictions to the fibres agree. -/
theorem eq_iff_restrictTo_fibers (hblk : ∀ w, blk w.conjPlace = blk w) {y z : CompletionsAt E V} :
    y = z ↔ ∀ i, restrictTo (fiber_subset V blk i) y = restrictTo (fiber_subset V blk i) z := by
  refine ⟨fun h i ↦ h ▸ rfl, fun h ↦ ?_⟩
  rw [← ofFibers_restrictTo hblk y, ← ofFibers_restrictTo hblk z]
  exact congrArg (ofFibers hblk) (funext h)

variable (V blk) in
/-- `E_V` is the product of the completions at the fibres of a conjugation-invariant `blk`. -/
def fibersEquiv (hblk : ∀ w, blk w.conjPlace = blk w) :
    CompletionsAt E V ≃+* ∀ i, CompletionsAt E (fiber V blk i) where
  __ := toFibers V blk
  invFun := ofFibers hblk
  left_inv := ofFibers_toFibers hblk
  right_inv := toFibers_ofFibers hblk

/-- As a function, `fibersEquiv` is `toFibers`. -/
@[simp]
theorem coe_fibersEquiv (hblk : ∀ w, blk w.conjPlace = blk w) :
    ⇑(fibersEquiv V blk hblk) = toFibers V blk :=
  (rfl)

/-- As a function, the inverse of `fibersEquiv` is `ofFibers`. -/
@[simp]
theorem coe_fibersEquiv_symm (hblk : ∀ w, blk w.conjPlace = blk w) :
    ⇑(fibersEquiv V blk hblk).symm = ofFibers hblk :=
  (rfl)

/-- An element of `E_V` is integral exactly when its restrictions to the fibres are. -/
theorem mem_integers_iff_restrictTo_fibers (hblk : ∀ w, blk w.conjPlace = blk w)
    {y : CompletionsAt E V} :
    y ∈ integers V ↔
      ∀ i, restrictTo (fiber_subset V blk i) y ∈ integers (fiber V blk i) := by
  refine ⟨fun hy i ↦ restrictTo_mem_integers (fiber_subset V blk i) hy,
    fun hy ↦ mem_integers.2 fun w ↦ ?_⟩
  have := mem_integers.1 (hy (blk w.val))
    ⟨w.val, (mem_conjClosure_fiber_iff hblk).2 ⟨w.prop, rfl⟩⟩
  rwa [restrictTo_apply] at this

end CompletionsAt

end NumberField.IsCMField
