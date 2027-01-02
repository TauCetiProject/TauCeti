/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.VecTwisted.Braided
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate

/-!
# Homogeneous elements of tensor products in `Vec^ω_G`

An object of `VecTwisted R G c` is a graded module, so morphisms and coherence isomorphisms can be
computed on homogeneous elements. This file provides the tensor product `x ⊗ y` of homogeneous
elements, `VecTwisted.tmul`, and the action on it of tensor products of morphisms, of the
associator, which multiplies `(x ⊗ y) ⊗ z` by `ω(i, j, k)` in degrees `i`, `j`, `k`, and of the
unitors.

On the lines `δ_g` the coherence isomorphisms become scalars: with `δ_g ⊗ δ_h ≅ δ_{gh}` and
`𝟙_ ≅ δ_1` (`VecTwisted.tensorUnitIsoDelta`), the associator is multiplication by `ω(g, h, l)`
(`VecTwisted.deltaTensorIso_hom_whiskerRight_comp`) and the unitors are the multiplications
`δ_1 ⊗ δ_g ⟶ δ_g` and `δ_g ⊗ δ_1 ⟶ δ_g`. The `n`-th tensor power of `δ_g` is `δ_{g ^ n}`
(`VecTwisted.tensorPowDeltaIso`). For the braiding of `Vec^ω_G` given by an abelian
`3`-cocycle `(ω, c)`, the braiding of `x ⊗ y` is `c(i, j)` times `y ⊗ x`
(`VecTwisted.braiding_hom_hom_tmul`), and on lines it is multiplication by `c(g, h)`
(`VecTwisted.braiding_hom_comp_deltaTensorIso_hom`).

A morphism `f : X ⊗ Y ⟶ 𝟙_` is then determined by a family of bilinear forms
`VecTwisted.homForm f : X i × Y j → R` for `i + j = 0`. The evaluation of a dual is such a morphism.
The file computes the bilinear form of the evaluation of a tensor product pairing
(`VecTwisted.homForm_tensor_evaluation`), where the two associators contribute
`ω(k, l, i + j) ω(l, i, j)⁻¹`, and that of the right dual of `Vec^ω_G`
(`VecTwisted.homForm_rightDual_evaluation`): every linear functional on `X j` is represented by an
element of `Xᘁ` in degree `-j` (`VecTwisted.exists_homForm_rightDual_evaluation_eq`).

## Main declarations

* `TauCeti.VecTwisted.tmul`, `TauCeti.VecTwisted.linearMap_ext_tmul`,
  `TauCeti.VecTwisted.tensor_hom_ext`: tensor products of homogeneous elements, and extensionality
  of maps out of `X ⊗ Y`.
* `TauCeti.VecTwisted.associator_hom_hom_tmul`, `TauCeti.VecTwisted.associator_inv_hom_tmul`: the
  twisted associator on homogeneous elements.
* `TauCeti.VecTwisted.tensorUnitIsoDelta`: the isomorphism of the tensor unit with `δ_1`.
* `TauCeti.VecTwisted.tensorPowDeltaIso`: the isomorphism of the `n`-th tensor power of `δ_g` with
  `δ_{g ^ n}`.
* `TauCeti.VecTwisted.deltaTensorIso_hom_whiskerRight_comp`: the associator on three lines `δ_g`.
* `TauCeti.VecTwisted.braiding_hom_comp_deltaTensorIso_hom`: the braiding on two lines `δ_g`.
* `TauCeti.VecTwisted.homForm`, `TauCeti.VecTwisted.homForm_ext`: the bilinear forms of a morphism
  `X ⊗ Y ⟶ 𝟙_`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §2.3 and §2.10
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u

namespace TauCeti.VecTwisted

open CategoryTheory.GradedObject.Monoidal

variable {R G : Type u} [CommRing R]

section Monoid

variable [Monoid G] [DecidableEq G] {c : GradedObject.TwistingCocycle (Additive G) R}

/-- The tensor product `x ⊗ y` of homogeneous elements `x` of degree `i` and `y` of degree `j`, as
an element of `X ⊗ Y` of degree `n = i + j`. It is bilinear in `x` and `y`. -/
def tmul (X Y : VecTwisted R G c) {i j n : Additive G} (h : i + j = n) :
    X.obj i →ₗ[R] Y.obj j →ₗ[R] (X ⊗ Y).obj n :=
  (TensorProduct.mk R (X.obj i) (Y.obj j)).compr₂ (ιTensorObj X.obj Y.obj i j n h).hom

/-- `VecTwisted.tmul` is the inclusion of the summand `X i ⊗ Y j` applied to `x ⊗ y`. -/
theorem tmul_def (X Y : VecTwisted R G c) {i j n : Additive G} (h : i + j = n)
    (x : X.obj i) (y : Y.obj j) :
    tmul X Y h x y = (ιTensorObj X.obj Y.obj i j n h).hom (x ⊗ₜ y) :=
  (rfl)

/-- Two linear maps out of a component of `X ⊗ Y` agree as soon as they agree on the tensor
products of homogeneous elements. -/
theorem linearMap_ext_tmul {X Y : VecTwisted R G c} {n : Additive G} {M : Type u}
    [AddCommGroup M] [Module R M] {f g : (X ⊗ Y).obj n →ₗ[R] M}
    (h : ∀ (i j : Additive G) (hij : i + j = n) (x : X.obj i) (y : Y.obj j),
      f (tmul X Y hij x y) = g (tmul X Y hij x y)) : f = g :=
  congrArg ModuleCat.Hom.hom <| tensorObj_ext (ModuleCat.ofHom f) (ModuleCat.ofHom g)
    fun i j hij ↦ ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ h i j hij x y

/-- Two morphisms out of `X ⊗ Y` agree as soon as they agree on the tensor products of
homogeneous elements. -/
theorem tensor_hom_ext {X Y Z : VecTwisted R G c} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ (i j n : Additive G) (hij : i + j = n) (x : X.obj i) (y : Y.obj j),
      (f.hom n).hom (tmul X Y hij x y) = (g.hom n).hom (tmul X Y hij x y)) : f = g :=
  ObjectProperty.hom_ext _ (CategoryTheory.GradedObject.hom_ext _ _ fun n ↦
    ModuleCat.hom_ext (linearMap_ext_tmul fun i j hij x y ↦ h i j n hij x y))

/-- A tensor product of morphisms acts factorwise on tensor products of homogeneous elements. -/
theorem tensorHom_hom_tmul {X₁ X₂ Y₁ Y₂ : VecTwisted R G c} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂)
    {i j n : Additive G} (h : i + j = n) (x : X₁.obj i) (y : Y₁.obj j) :
    ((f ⊗ₘ g).hom n).hom (tmul X₁ Y₁ h x y) =
      tmul X₂ Y₂ h ((f.hom i).hom x) ((g.hom j).hom y) :=
  congr(($(ι_tensorHom_hom f g i j n h)).hom (x ⊗ₜ y))

/-- Right whiskering acts on the left factor of a tensor product of homogeneous elements. -/
theorem whiskerRight_hom_tmul {X₁ X₂ : VecTwisted R G c} (f : X₁ ⟶ X₂) (Y : VecTwisted R G c)
    {i j n : Additive G} (h : i + j = n) (x : X₁.obj i) (y : Y.obj j) :
    ((f ▷ Y).hom n).hom (tmul X₁ Y h x y) = tmul X₂ Y h ((f.hom i).hom x) y := by
  rw [← tensorHom_id]
  exact tensorHom_hom_tmul f (𝟙 Y) h x y

/-- Left whiskering acts on the right factor of a tensor product of homogeneous elements. -/
theorem whiskerLeft_hom_tmul (X : VecTwisted R G c) {Y₁ Y₂ : VecTwisted R G c} (f : Y₁ ⟶ Y₂)
    {i j n : Additive G} (h : i + j = n) (x : X.obj i) (y : Y₁.obj j) :
    ((X ◁ f).hom n).hom (tmul X Y₁ h x y) = tmul X Y₂ h x ((f.hom j).hom y) := by
  rw [← id_tensorHom]
  exact tensorHom_hom_tmul (𝟙 X) f h x y

/-- The associator of `Vec^ω_G` rebrackets `(x ⊗ y) ⊗ z`, for `x`, `y`, `z` homogeneous of degrees
`i`, `j`, `k`, and multiplies it by `ω(i, j, k)`. -/
theorem associator_hom_hom_tmul (X Y Z : VecTwisted R G c) {i j k l m n : Additive G}
    (hij : i + j = l) (hl : l + k = n) (hjk : j + k = m) (hm : i + m = n)
    (x : X.obj i) (y : Y.obj j) (z : Z.obj k) :
    ((α_ X Y Z).hom.hom n).hom (tmul (X ⊗ Y) Z hl (tmul X Y hij x y) z) =
      (c.ω i j k : R) • tmul X (Y ⊗ Z) hm x (tmul Y Z hjk y z) := by
  subst hij hjk
  exact congr(($(TwistedGradedObject.ιTensorObj₃'_associator_hom (c := c) (X₁ := X.obj)
    (X₂ := Y.obj) (X₃ := Z.obj) i j k n hl)).hom ((x ⊗ₜ y) ⊗ₜ z))

/-- The inverse associator of `Vec^ω_G` rebrackets `x ⊗ (y ⊗ z)`, for `x`, `y`, `z` homogeneous of
degrees `i`, `j`, `k`, and multiplies it by `ω(i, j, k)⁻¹`. -/
theorem associator_inv_hom_tmul (X Y Z : VecTwisted R G c) {i j k l m n : Additive G}
    (hij : i + j = l) (hl : l + k = n) (hjk : j + k = m) (hm : i + m = n)
    (x : X.obj i) (y : Y.obj j) (z : Z.obj k) :
    ((α_ X Y Z).inv.hom n).hom (tmul X (Y ⊗ Z) hm x (tmul Y Z hjk y z)) =
      (((c.ω i j k)⁻¹ : Rˣ) : R) • tmul (X ⊗ Y) Z hl (tmul X Y hij x y) z := by
  subst hij hjk
  exact congr(($(TwistedGradedObject.ιTensorObj₃_associator_inv (c := c) (X₁ := X.obj)
    (X₂ := Y.obj) (X₃ := Z.obj) i j k n hl)).hom (x ⊗ₜ (y ⊗ₜ z)))

/-- The component of the unit of `Vec^ω_G` in degree zero is the ring. -/
def unitCoeff : (𝟙_ (VecTwisted R G c)).obj 0 ≃ₗ[R] R :=
  (tensorUnit₀ (I := Additive G) (C := ModuleCat.{u} R)).toLinearEquiv

/-- `VecTwisted.unitCoeff` is the identification `tensorUnit₀` of the degree-zero component of the
unit of graded modules with the ring. -/
theorem unitCoeff_apply (r : (𝟙_ (VecTwisted R G c)).obj 0) :
    unitCoeff r = (tensorUnit₀ (I := Additive G) (C := ModuleCat.{u} R)).hom.hom r :=
  (rfl)

/-- The components of the unit of `Vec^ω_G` in nonzero degrees vanish. -/
theorem isZero_tensorUnit_obj {n : Additive G} (hn : n ≠ 0) :
    IsZero ((𝟙_ (VecTwisted R G c)).obj n) :=
  (isInitialTensorUnitApply (C := ModuleCat.{u} R) n hn).isZero

/-- The inverse left unitor of `Vec^ω_G` tensors with the unit element on the left. -/
theorem leftUnitor_inv_hom_apply (X : VecTwisted R G c) {n : Additive G} (x : X.obj n) :
    ((λ_ X).inv.hom n).hom x = tmul (𝟙_ _) X (zero_add n) (unitCoeff.symm 1) x :=
  -- The unitor of `Vec^ω_G` is that of graded modules, whose inverse Mathlib computes.
  congr(($(GradedObject.Monoidal.leftUnitor_inv_apply X.obj n)).hom x)

/-- The left unitor of `Vec^ω_G` multiplies by the scalar of the unit factor. -/
theorem leftUnitor_hom_hom_tmul (X : VecTwisted R G c) {n : Additive G}
    (r : (𝟙_ (VecTwisted R G c)).obj 0) (x : X.obj n) :
    ((λ_ X).hom.hom n).hom (tmul (𝟙_ _) X (zero_add n) r x) = unitCoeff r • x := by
  have hr : r = unitCoeff r • (unitCoeff (c := c)).symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  have h : ((λ_ X).hom.hom n).hom (((λ_ X).inv.hom n).hom x) = x := by
    rw [← comp_hom_hom_apply, Iso.inv_hom_id, id_hom_hom_apply]
  rw [leftUnitor_inv_hom_apply] at h
  conv_lhs => rw [hr, map_smul, LinearMap.smul_apply, map_smul, h]

/-- The inverse right unitor of `Vec^ω_G` tensors with the unit element on the right. -/
theorem rightUnitor_inv_hom_apply (X : VecTwisted R G c) {n : Additive G} (x : X.obj n) :
    ((ρ_ X).inv.hom n).hom x = tmul X (𝟙_ _) (add_zero n) x (unitCoeff.symm 1) :=
  -- The unitor of `Vec^ω_G` is that of graded modules, whose inverse Mathlib computes.
  congr(($(GradedObject.Monoidal.rightUnitor_inv_apply X.obj n)).hom x)

/-- The right unitor of `Vec^ω_G` multiplies by the scalar of the unit factor. -/
theorem rightUnitor_hom_hom_tmul (X : VecTwisted R G c) {n : Additive G} (x : X.obj n)
    (r : (𝟙_ (VecTwisted R G c)).obj 0) :
    ((ρ_ X).hom.hom n).hom (tmul X (𝟙_ _) (add_zero n) x r) = unitCoeff r • x := by
  have hr : r = unitCoeff r • (unitCoeff (c := c)).symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  have h : ((ρ_ X).hom.hom n).hom (((ρ_ X).inv.hom n).hom x) = x := by
    rw [← comp_hom_hom_apply, Iso.inv_hom_id, id_hom_hom_apply]
  rw [rightUnitor_inv_hom_apply] at h
  conv_lhs => rw [hr, map_smul, map_smul, h]

/-- The element of `δ_g` corresponding to `1`, in a degree `n` equal to `g`. -/
private def gen (g : G) {n : Additive G} (hn : n = Additive.ofMul g) :
    (delta (c := c) g).obj n :=
  (deltaObjIso g n hn).inv.hom 1

private theorem eqToHom_hom_gen {g h : G} (e : g = h) {n : Additive G}
    (hn : n = Additive.ofMul g) :
    ((eqToHom (congrArg (delta (c := c)) e)).hom n).hom (gen g hn) =
      gen h (hn.trans (congrArg _ e)) := by
  subst e
  simp

/-- The identification `δ_g ⊗ δ_h ≅ δ_{gh}` sends `1 ⊗ 1` to `1`. -/
private theorem deltaTensorIso_hom_hom_tmul_gen {g h : G} {i j n : Additive G}
    (hi : i = Additive.ofMul g) (hj : j = Additive.ofMul h) (hn : i + j = n) :
    ((deltaTensorIso (c := c) g h).hom.hom n).hom (tmul _ _ hn (gen g hi) (gen h hj)) =
      gen (g * h) (by rw [← hn, hi, hj, ofMul_mul]) := by
  subst i j n
  rw [tmul_def]
  refine congr(($(ι_deltaTensorIso_hom_hom (c := c) g h)).hom
    (gen g rfl ⊗ₜ[R] gen h rfl)).trans ?_
  simp only [gen, ofMul_mul, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, Iso.inv_hom_id_apply]
  -- What is left is the unitor `R ⊗ R ⟶ R` of `ModuleCat R` at `1 ⊗ 1`, that is `1 • 1`.
  exact congrArg _ (one_smul R (1 : R))

/-- Two morphisms out of an object isomorphic to `δ_g` agree as soon as they agree on the element
corresponding to `1`. -/
private theorem hom_ext_of_iso_delta {X Z : VecTwisted R G c} {g : G} (e : Z ≅ delta g)
    {n : Additive G} (hn : n = Additive.ofMul g) {z : Z.obj n}
    (hz : (e.hom.hom n).hom z = gen g hn) {f f' : Z ⟶ X}
    (h : (f.hom n).hom z = (f'.hom n).hom z) : f = f' := by
  subst n
  have he : (e.inv.hom _).hom (gen g rfl) = z := by
    rw [← hz, ← comp_hom_hom_apply, e.hom_inv_id, id_hom_hom_apply]
  refine (cancel_epi e.inv).mp (hom_ext_delta ?_)
  rw [comp_hom_hom_apply, comp_hom_hom_apply]
  -- The argument is `gen g rfl` by definition.
  exact (congrArg (f.hom _).hom he).trans (h.trans (congrArg (f'.hom _).hom he).symm)

/-- The associator on the lines `δ_g`, `δ_h`, `δ_l` is multiplication by `ω(g, h, l)`, after both
triple tensor products are identified with `δ_{ghl}`. -/
theorem deltaTensorIso_hom_whiskerRight_comp (g h l : G) :
    (deltaTensorIso (c := c) g h).hom ▷ delta l ≫ (deltaTensorIso (g * h) l).hom =
      (((c.ω (.ofMul g) (.ofMul h) (.ofMul l))⁻¹ : Rˣ) : R) •
        (α_ (delta g) (delta h) (delta l)).hom ≫ delta g ◁ (deltaTensorIso h l).hom ≫
          (deltaTensorIso g (h * l)).hom ≫ eqToHom (congrArg delta (mul_assoc g h l).symm) := by
  obtain ⟨n, hn⟩ : ∃ n, Additive.ofMul g + Additive.ofMul h + Additive.ofMul l = n := ⟨_, rfl⟩
  have hn' : n = Additive.ofMul (g * h * l) := hn.symm
  have hz : (((deltaTensorIso (c := c) g h).hom ▷ delta l ≫ (deltaTensorIso (g * h) l).hom).hom
      n).hom (tmul _ _ hn (tmul _ _ rfl (gen g rfl) (gen h rfl)) (gen l rfl)) =
        gen (g * h * l) hn' := by
    rw [comp_hom_hom_apply, whiskerRight_hom_tmul, deltaTensorIso_hom_hom_tmul_gen,
      deltaTensorIso_hom_hom_tmul_gen]
  refine hom_ext_of_iso_delta (whiskerRightIso (deltaTensorIso g h) _ ≪≫ deltaTensorIso _ _)
    hn' hz (hz.trans ?_)
  simp only [ObjectProperty.smul_hom, TwistedGradedObject.smul_apply, ModuleCat.hom_smul,
    LinearMap.smul_apply, comp_hom_hom_apply]
  rw [associator_hom_hom_tmul _ _ _ rfl hn rfl ((add_assoc _ _ _).symm.trans hn)]
  simp only [map_smul]
  rw [whiskerLeft_hom_tmul, deltaTensorIso_hom_hom_tmul_gen, deltaTensorIso_hom_hom_tmul_gen,
    eqToHom_hom_gen (mul_assoc g h l).symm, smul_smul, Units.inv_mul, one_smul]

/-- The unit of `Vec^ω_G` is the line in degree `1`. -/
def tensorUnitIsoDelta : 𝟙_ (VecTwisted R G c) ≅ delta 1 where
  hom := toDelta _ 1 unitCoeff.toLinearMap
  inv := deltaHom _ 1 (unitCoeff.symm 1)
  hom_inv_id := by
    refine hom_ext_deltaHom fun g x ↦ ?_
    obtain rfl | hg := eq_or_ne g 1
    · rw [deltaHom_comp_toDelta_assoc, Linear.smul_comp, Category.id_comp, Category.comp_id,
        ← deltaHomEquiv_symm_apply, ← deltaHomEquiv_symm_apply, ← map_smul]
      congr 1
      exact unitCoeff.injective (by simp)
    · have := ModuleCat.isZero_iff_subsingleton.mp
        (isZero_tensorUnit_obj (R := R) (c := c) (n := Additive.ofMul g) hg)
      rw [Subsingleton.elim x 0, ← deltaHomEquiv_symm_apply, map_zero, Limits.zero_comp,
        Limits.zero_comp]
  inv_hom_id := by
    rw [deltaHom_comp_toDelta]
    simp

/-- The isomorphism from the unit to `δ_1` is given by the functional `VecTwisted.unitCoeff`. -/
@[simp]
theorem tensorUnitIsoDelta_hom :
    (tensorUnitIsoDelta (R := R) (c := c)).hom = toDelta _ 1 unitCoeff.toLinearMap := (rfl)

/-- The isomorphism from `δ_1` to the unit is given by the unit element. -/
@[simp]
theorem tensorUnitIsoDelta_inv :
    (tensorUnitIsoDelta (R := R) (c := c)).inv = deltaHom _ 1 (unitCoeff.symm 1) := (rfl)

/-- The `n`-th tensor power of the line `δ_g` is the line `δ_{g ^ n}`, by multiplication in `R`. -/
def tensorPowDeltaIso (g : G) : (n : ℕ) → (tensorPow (delta (c := c) g) n ≅ delta (g ^ n))
  | 0 => tensorUnitIsoDelta ≪≫ eqToIso (congrArg delta (pow_zero g).symm)
  | n + 1 => whiskerLeftIso (delta g) (tensorPowDeltaIso g n) ≪≫ deltaTensorIso g (g ^ n) ≪≫
      eqToIso (congrArg delta (pow_succ' g n).symm)

/-- The zeroth tensor power of `δ_g` is identified with `δ_{g ^ 0}` as the unit with `δ_1`. -/
@[simp]
theorem tensorPowDeltaIso_zero (g : G) :
    tensorPowDeltaIso (c := c) g 0 =
      tensorUnitIsoDelta ≪≫ eqToIso (congrArg delta (pow_zero g).symm) := (rfl)

/-- Recursive step of `VecTwisted.tensorPowDeltaIso`. -/
theorem tensorPowDeltaIso_succ (g : G) (n : ℕ) :
    tensorPowDeltaIso (c := c) g (n + 1) =
      whiskerLeftIso (delta g) (tensorPowDeltaIso g n) ≪≫ deltaTensorIso g (g ^ n) ≪≫
        eqToIso (congrArg delta (pow_succ' g n).symm) := (rfl)

/-- The inverse of `VecTwisted.tensorUnitIsoDelta` sends `1` to the unit element. -/
private theorem tensorUnitIsoDelta_inv_hom_gen :
    ((tensorUnitIsoDelta (R := R) (c := c)).inv.hom 0).hom (gen 1 ofMul_one.symm) =
      unitCoeff.symm 1 := by
  rw [tensorUnitIsoDelta_inv]
  exact deltaHom_apply _ 1 _

/-- Multiplication `δ_1 ⊗ δ_g ⟶ δ_g` is the left unitor. -/
theorem tensorUnitIsoDelta_inv_whiskerRight_comp_leftUnitor (g : G) :
    tensorUnitIsoDelta.inv ▷ delta (c := c) g ≫ (λ_ (delta g)).hom =
      (deltaTensorIso 1 g).hom ≫ eqToHom (congrArg delta (one_mul g)) := by
  have hz : (((deltaTensorIso (c := c) 1 g).hom ≫ eqToHom (congrArg delta (one_mul g))).hom
      (.ofMul g)).hom (tmul _ _ (zero_add _) (gen 1 ofMul_one.symm) (gen g rfl)) = gen g rfl := by
    rw [comp_hom_hom_apply, deltaTensorIso_hom_hom_tmul_gen, eqToHom_hom_gen (one_mul g)]
  refine hom_ext_of_iso_delta (deltaTensorIso 1 g ≪≫ eqToIso (congrArg delta (one_mul g))) rfl
    hz (Eq.trans ?_ hz.symm)
  rw [comp_hom_hom_apply, whiskerRight_hom_tmul, tensorUnitIsoDelta_inv_hom_gen,
    leftUnitor_hom_hom_tmul, LinearEquiv.apply_symm_apply, one_smul]

/-- Multiplication `δ_g ⊗ δ_1 ⟶ δ_g` is the right unitor. -/
theorem whiskerLeft_tensorUnitIsoDelta_inv_comp_rightUnitor (g : G) :
    delta (c := c) g ◁ tensorUnitIsoDelta.inv ≫ (ρ_ (delta g)).hom =
      (deltaTensorIso g 1).hom ≫ eqToHom (congrArg delta (mul_one g)) := by
  have hz : (((deltaTensorIso (c := c) g 1).hom ≫ eqToHom (congrArg delta (mul_one g))).hom
      (.ofMul g)).hom (tmul _ _ (add_zero _) (gen g rfl) (gen 1 ofMul_one.symm)) = gen g rfl := by
    rw [comp_hom_hom_apply, deltaTensorIso_hom_hom_tmul_gen, eqToHom_hom_gen (mul_one g)]
  refine hom_ext_of_iso_delta (deltaTensorIso g 1 ≪≫ eqToIso (congrArg delta (mul_one g))) rfl
    hz (Eq.trans ?_ hz.symm)
  rw [comp_hom_hom_apply, whiskerLeft_hom_tmul, tensorUnitIsoDelta_inv_hom_gen,
    rightUnitor_hom_hom_tmul, LinearEquiv.apply_symm_apply, one_smul]

/-- The bilinear form on the components of `X` and `Y` in opposite degrees given by a morphism
`X ⊗ Y ⟶ 𝟙_` of `Vec^ω_G`: the scalar of the image of `x ⊗ y`. -/
def homForm {X Y : VecTwisted R G c} (f : X ⊗ Y ⟶ 𝟙_ (VecTwisted R G c)) {i j : Additive G}
    (h : i + j = 0) : X.obj i →ₗ[R] Y.obj j →ₗ[R] R :=
  (tmul X Y h).compr₂ (unitCoeff.toLinearMap ∘ₗ (f.hom 0).hom)

/-- The bilinear form of `f` at `x` and `y` is the scalar of `f (x ⊗ y)`. -/
theorem homForm_apply {X Y : VecTwisted R G c} (f : X ⊗ Y ⟶ 𝟙_ (VecTwisted R G c))
    {i j : Additive G} (h : i + j = 0) (x : X.obj i) (y : Y.obj j) :
    homForm f h x y = unitCoeff ((f.hom 0).hom (tmul X Y h x y)) :=
  (rfl)

/-- A morphism `X ⊗ Y ⟶ 𝟙_` of `Vec^ω_G` is determined by its bilinear forms. -/
theorem homForm_ext {X Y : VecTwisted R G c} {f g : X ⊗ Y ⟶ 𝟙_ (VecTwisted R G c)}
    (h : ∀ (i j : Additive G) (hij : i + j = 0) (x : X.obj i) (y : Y.obj j),
      homForm f hij x y = homForm g hij x y) : f = g :=
  tensor_hom_ext fun i j n hij x y ↦ by
    by_cases hn : n = 0
    · subst hn
      exact unitCoeff.injective (h i j hij x y)
    · exact congr(($((isZero_tensorUnit_obj hn).eq_of_tgt (f.hom n) (g.hom n))).hom
        (tmul X Y hij x y))

/-- Precomposing with a morphism in the left variable. -/
theorem homForm_whiskerRight_comp {X X' Y : VecTwisted R G c} (a : X' ⟶ X)
    (f : X ⊗ Y ⟶ 𝟙_ (VecTwisted R G c)) {i j : Additive G} (h : i + j = 0) (x : X'.obj i)
    (y : Y.obj j) : homForm (a ▷ Y ≫ f) h x y = homForm f h ((a.hom i).hom x) y :=
  congr(unitCoeff ((f.hom 0).hom $(whiskerRight_hom_tmul a Y h x y)))

/-- Precomposing with a morphism in the right variable. -/
theorem homForm_whiskerLeft_comp {X Y Y' : VecTwisted R G c} (b : Y' ⟶ Y)
    (f : X ⊗ Y ⟶ 𝟙_ (VecTwisted R G c)) {i j : Additive G} (h : i + j = 0) (x : X.obj i)
    (y : Y'.obj j) : homForm (X ◁ b ≫ f) h x y = homForm f h x ((b.hom j).hom y) :=
  congr(unitCoeff ((f.hom 0).hom $(whiskerLeft_hom_tmul X b h x y)))

section Tensor

variable {X₁ X₂ Y₁ Y₂ : VecTwisted R G c} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]

/-- The evaluation of the tensor product pairing of `(X₁, Y₁)` and `(X₂, Y₂)` on homogeneous
elements of arbitrary degrees: the two associators contribute their scalars, after which `ψ ⊗ x` is
evaluated in degree `m = l + i`. -/
private theorem homForm_tensor_evaluation_eq_leftUnitor {i j k l m n p q : Additive G}
    (hkl : k + l = p) (hij : i + j = q) (h : p + q = 0) (hli : l + i = m) (hmj : m + j = n)
    (hkn : k + n = 0) (φ : Y₂.obj k) (ψ : Y₁.obj l) (x : X₁.obj i) (y : X₂.obj j) :
    homForm (ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)) h (tmul Y₂ Y₁ hkl φ ψ) (tmul X₁ X₂ hij x y) =
      ((c.ω k l q * (c.ω l i j)⁻¹ : Rˣ) : R) *
        homForm (ε_ X₂ Y₂) hkn φ (((λ_ X₂).hom.hom n).hom (tmul (𝟙_ _) X₂ hmj
          (((ε_ X₁ Y₁).hom m).hom (tmul Y₁ X₁ hli ψ x)) y)) := by
  have hlq : l + q = n := by rw [← hij, ← add_assoc, hli, hmj]
  rw [ExactPairing.tensor_evaluation_eq_comp, homForm_apply]
  simp only [ObjectProperty.FullSubcategory.comp_hom, TwistedGradedObject.comp_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [associator_hom_hom_tmul _ _ _ hkl h hlq hkn]
  simp only [map_smul]
  rw [whiskerLeft_hom_tmul, associator_inv_hom_tmul _ _ _ hli hmj hij hlq]
  simp only [map_smul, whiskerLeft_hom_tmul, whiskerRight_hom_tmul, smul_eq_mul, homForm_apply,
    Units.val_mul]
  ring

/-- The evaluation of the tensor product pairing of `(X₁, Y₁)` and `(X₂, Y₂)` sends
`(φ ⊗ ψ) ⊗ (x ⊗ y)`, of degrees `k`, `l`, `i`, `j` with `l + i = 0` and `k + j = 0`, to
`ω(k, l, i + j) ω(l, i, j)⁻¹ ψ(x) φ(y)`. -/
theorem homForm_tensor_evaluation {i j k l p q : Additive G} (hkl : k + l = p) (hij : i + j = q)
    (h : p + q = 0) (hli : l + i = 0) (hkj : k + j = 0) (φ : Y₂.obj k) (ψ : Y₁.obj l)
    (x : X₁.obj i) (y : X₂.obj j) :
    homForm (ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)) h (tmul Y₂ Y₁ hkl φ ψ) (tmul X₁ X₂ hij x y) =
      ((c.ω k l q * (c.ω l i j)⁻¹ : Rˣ) : R) *
        (homForm (ε_ X₁ Y₁) hli ψ x * homForm (ε_ X₂ Y₂) hkj φ y) := by
  rw [homForm_tensor_evaluation_eq_leftUnitor hkl hij h hli (zero_add j) hkj,
    leftUnitor_hom_hom_tmul, map_smul, smul_eq_mul, ← homForm_apply]

/-- The evaluation of a tensor product pairing vanishes on factors whose degrees do not match. -/
theorem homForm_tensor_evaluation_of_ne {i j k l p q : Additive G} (hkl : k + l = p)
    (hij : i + j = q) (h : p + q = 0) (hli : l + i ≠ 0) (φ : Y₂.obj k) (ψ : Y₁.obj l)
    (x : X₁.obj i) (y : X₂.obj j) :
    homForm (ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)) h (tmul Y₂ Y₁ hkl φ ψ) (tmul X₁ X₂ hij x y) = 0 := by
  have hkn : k + (l + i + j) = 0 := by rw [add_assoc l, hij, ← add_assoc, hkl, h]
  rw [homForm_tensor_evaluation_eq_leftUnitor hkl hij h rfl rfl hkn,
    (isZero_tensorUnit_obj hli).eq_of_tgt ((ε_ X₁ Y₁).hom (l + i)) 0]
  simp

end Tensor

end Monoid

section CommMonoid

variable [CommMonoid G] [DecidableEq G] {σ : GradedObject.AbelianCocycle (Additive G) R}

/-- The braiding of `Vec^ω_G` given by an abelian `3`-cocycle `σ` exchanges the factors of `x ⊗ y`,
for `x` and `y` homogeneous of degrees `i` and `j`, and multiplies the result by `σ.c i j`. -/
theorem braiding_hom_hom_tmul (X Y : VecTwisted R G σ.toTwistingCocycle) {i j n : Additive G}
    (hij : i + j = n) (hji : j + i = n) (x : X.obj i) (y : Y.obj j) :
    ((@BraidedCategory.braiding _ _ _ (braidedCategory σ) X Y).hom.hom n).hom (tmul X Y hij x y) =
      (σ.c i j : R) • tmul Y X hji y x :=
  congr(($(ι_braiding_hom_hom X Y i j n hij)).hom (x ⊗ₜ y))

/-- The braiding on the lines `δ_g` and `δ_h` is multiplication by `σ.c g h`, after both tensor
products are identified with `δ_{hg}`. -/
theorem braiding_hom_comp_deltaTensorIso_hom (g h : G) :
    (@BraidedCategory.braiding _ _ _ (braidedCategory σ) (delta g) (delta h)).hom ≫
        (deltaTensorIso h g).hom =
      (σ.c (.ofMul g) (.ofMul h) : R) •
        (deltaTensorIso g h).hom ≫ eqToHom (congrArg delta (mul_comm g h)) := by
  obtain ⟨n, hn⟩ : ∃ n, Additive.ofMul g + Additive.ofMul h = n := ⟨_, rfl⟩
  have hn' : n = Additive.ofMul (h * g) := by rw [← hn, ← ofMul_mul, mul_comm]
  have hz : (((deltaTensorIso (c := σ.toTwistingCocycle) g h).hom ≫
      eqToHom (congrArg delta (mul_comm g h))).hom n).hom
        (tmul _ _ hn (gen g rfl) (gen h rfl)) = gen (h * g) hn' := by
    rw [comp_hom_hom_apply, deltaTensorIso_hom_hom_tmul_gen, eqToHom_hom_gen (mul_comm g h)]
  refine hom_ext_of_iso_delta (deltaTensorIso g h ≪≫ eqToIso (congrArg delta (mul_comm g h)))
    hn' hz ?_
  rw [ObjectProperty.smul_hom, TwistedGradedObject.smul_apply, ModuleCat.hom_smul,
    LinearMap.smul_apply, hz, comp_hom_hom_apply,
    braiding_hom_hom_tmul _ _ hn ((add_comm _ _).trans hn), map_smul,
    deltaTensorIso_hom_hom_tmul_gen]

end CommMonoid

section Group

variable [Group G] [DecidableEq G] {c : GradedObject.TwistingCocycle (Additive G) R}

/-- The evaluation of the right dual of `X` pairs the component of `Xᘁ` in degree `i = -j` with
that of `X` in degree `j` by the evaluation of modules. -/
theorem homForm_rightDual_evaluation (X : VecTwisted R G c) {i j : Additive G} (h : i + j = 0)
    (φ : (rightDual X).obj i) (x : X.obj j) :
    homForm (ε_ X (Xᘁ)) h φ x = (ε_ (X.obj j) ((rightDual X).obj (-j))).hom
      ((eqToHom (congrArg (rightDual X).obj (eq_neg_of_add_eq_zero_left h))).hom φ ⊗ₜ x) := by
  have h₁ := congr(($(TwistedGradedObject.ιTensorObj_evaluation_zero X.obj (rightDual X).obj
    i j h)).hom (φ ⊗ₜ x))
  rw [← rightDual_evaluation_hom] at h₁
  exact (congrArg unitCoeff h₁).trans (unitCoeff.apply_symm_apply _)

/-- Every linear functional on the component of `X` in degree `j` is evaluation against an element
of the right dual of degree `-j`. -/
theorem exists_homForm_rightDual_evaluation_eq (X : VecTwisted R G c) (j : Additive G)
    (f : X.obj j →ₗ[R] R) :
    ∃ φ : (rightDual X).obj (-j), ∀ x, homForm (ε_ X (Xᘁ)) (neg_add_cancel j) φ x = f x := by
  let p : ExactPairing (X.obj j) ((rightDual X).obj (-j)) := inferInstance
  let e := rightDualIso (ModuleCat.exactPairingDual (X.obj j)) p
  refine ⟨e.hom.hom f, fun x ↦ ?_⟩
  rw [homForm_rightDual_evaluation]
  exact congr(($(ExactPairing.rightDualIso_hom_whiskerRight_evaluation
    (ModuleCat.exactPairingDual (X.obj j)) p)).hom (f ⊗ₜ x)).trans
      (ModuleCat.evaluation_dual_tmul _ f x)

end Group

end TauCeti.VecTwisted
