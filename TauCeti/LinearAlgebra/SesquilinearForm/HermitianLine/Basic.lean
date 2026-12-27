/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.RingTheory.PicardGroup
import TauCeti.RingTheory.PicardGroup.Contraction
import TauCeti.RingTheory.PicardGroup.PerfectPairing

/-!
# The groupoid of hermitian lines with values in a coefficient line

Let `R` be a commutative ring with involution `r ↦ star r`, and let `ω` be an `R`-module with a
star-semilinear map `ι : ω → ω`, the *coefficient line*. A *hermitian line* with
values in `(ω, ι)` is an invertible `R`-module `L` with a pairing `b : L → L → ω`, linear in the
first argument and star-semilinear in the second, such that `b y x = ι (b x y)`, and which is
perfect: every star-semilinear map `L → ω` is `b x` for a unique `x`. Such a pairing is the same
as an isomorphism `L ⊗ L' ≃ ω`, where `L'` is `L` with the conjugate scalar action
(`TauCeti.HermitianLine.bijective_lift_form`).

Hermitian lines with values in `(ω, ι)` form a groupoid `TauCeti.HermitianLine ι`, whose morphisms
are the `R`-linear isometries. For `ω = R` and `ι = star` one obtains hermitian lines in the usual
sense, and `ι = -star` gives skew-hermitian ones; over the ring of integers of a CM field the
coefficient line of interest is the inverse different with the negative of complex conjugation.

The module `ω` is not assumed to be invertible, nor `ι` to be an involution, because both hold as
soon as a hermitian line with values in `(ω, ι)` exists (`TauCeti.HermitianLine.invertible_coeff`,
`TauCeti.HermitianLine.involutive_coeff`).

## Main definitions

* `TauCeti.HermitianLine ι`: the hermitian lines with values in `(ω, ι)`.
* `TauCeti.HermitianLine.Hom`: isometries, the morphisms of the groupoid `HermitianLine ι`.
* `TauCeti.HermitianLine.isoMk`: the isomorphism given by a linear equivalence that preserves the
  forms.
* `TauCeti.HermitianLine.autEquivUnitary`: the automorphism group of a hermitian line is the group
  `unitary R` of elements `u` with `u * star u = 1`.
* `TauCeti.HermitianLine.mapCoeff`: transport along an isomorphism of coefficient lines.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*,
  Invent. Math. 230 (2022), §4.2, Definition 4.3.
-/

public section

open CategoryTheory Module TensorProduct

universe v u w

namespace TauCeti

variable {R : Type u} [CommRing R] [StarRing R] {ω : Type w} [AddCommGroup ω] [Module R ω]

/-- Let `ι` be a star-semilinear automorphism of `ω` and `b` a pairing with values in `ω`, linear in
the first argument and star-semilinear in the second, such that `b y x = ι (b x y)`. Every linear
map to `ω` is `b · y` for a unique `y` if and only if every star-semilinear map to `ω` is `b x` for
a unique `x`. -/
theorem _root_.LinearMap.bijective_flip_iff_of_apply_swap {M : Type*} [AddCommGroup M] [Module R M]
    (ι : ω ≃ₗ⋆[R] ω) {b : M →ₗ[R] M →ₗ⋆[R] ω} (hb : ∀ x y, b y x = ι (b x y)) :
    Function.Bijective b.flip ↔ Function.Bijective b := by
  let e : (M →ₗ⋆[R] ω) ≃ (M →ₗ[R] ω) :=
    { toFun f := ι.toLinearMap.comp f
      invFun f := ι.symm.toLinearMap.comp f
      left_inv f := LinearMap.ext fun x ↦ ι.symm_apply_apply (f x)
      right_inv f := LinearMap.ext fun x ↦ ι.apply_symm_apply (f x) }
  have h : (b.flip : M → M →ₗ[R] ω) = e ∘ b := funext fun x ↦ LinearMap.ext fun y ↦ hb x y
  rw [h, e.bijective.of_comp_iff']

/-- A *hermitian line* with values in the coefficient line `(ω, ι)`, where `ι : ω → ω` is
star-semilinear: an invertible `R`-module `L` with a perfect pairing `b : L → L → ω`, linear in the
first argument and star-semilinear in the second, such that `b y x = ι (b x y)`. -/
structure HermitianLine (ι : ω →ₗ⋆[R] ω) where
  /-- The underlying module. -/
  carrier : Type v
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  [invertible : Module.Invertible R carrier]
  /-- The pairing, linear in the first argument and star-semilinear in the second. -/
  form : carrier →ₗ[R] carrier →ₗ⋆[R] ω
  /-- Exchanging the arguments of the pairing applies `ι`. -/
  form_swap (x y : carrier) : form y x = ι (form x y)
  /-- The pairing is perfect: every star-semilinear map to `ω` is `form x` for a unique `x`. -/
  bijective_form : Function.Bijective form

namespace HermitianLine

attribute [instance] addCommGroup module invertible

variable {ι : ω →ₗ⋆[R] ω}

instance : CoeSort (HermitianLine.{v} ι) (Type v) := ⟨carrier⟩

/-- The values of the pairing of a hermitian line span the coefficient line. -/
theorem span_form_eq_top (X : HermitianLine.{v} ι) :
    Submodule.span R {z | ∃ x y, X.form x y = z} = ⊤ :=
  LinearMap.span_eq_top_of_bijective X.bijective_form

/-- The coefficient line is an invertible module as soon as there is a hermitian line with values
in it. -/
theorem invertible_coeff (X : HermitianLine.{v} ι) : Module.Invertible R ω :=
  LinearMap.invertible_of_bijective X.bijective_form

/-- Two semilinear maps out of the coefficient line agree if they agree on the values of a
hermitian form. -/
theorem semilinearMap_ext {S P : Type*} [Semiring S] {σ : R →+* S} [AddCommMonoid P] [Module S P]
    (X : HermitianLine.{v} ι) {f g : ω →ₛₗ[σ] P}
    (h : ∀ x y, f (X.form x y) = g (X.form x y)) : f = g :=
  LinearMap.ext_on X.span_form_eq_top (by rintro _ ⟨x, y, rfl⟩; exact h x y)

/-- The coefficient map `ι` is an involution as soon as there is a hermitian line with values in
`(ω, ι)`. -/
theorem involutive_coeff (X : HermitianLine.{v} ι) : Function.Involutive ι :=
  LinearMap.congr_fun (f := ι.comp ι) (g := LinearMap.id) <|
    X.semilinearMap_ext fun x y ↦ by simp [← X.form_swap]

/-- The pairing of a hermitian line is perfect in the second argument too: every linear map to `ω`
is `b · y` for a unique `y`. -/
theorem bijective_flip_form (X : HermitianLine.{v} ι) : Function.Bijective X.form.flip :=
  (LinearMap.bijective_flip_iff_of_apply_swap (.ofInvolutive ι X.involutive_coeff)
    X.form_swap).2 X.bijective_form

/-- The pairing of a hermitian line `L` identifies `L ⊗ L'` with the coefficient line. Here `L'` is
any module with a star-semilinear equivalence `c : L ≃ L'`, that is, `L` with the conjugate scalar
action, and the identification is `x ⊗ c y ↦ b x y`. -/
theorem bijective_lift_form (X : HermitianLine.{v} ι) {N : Type*}
    [AddCommGroup N] [Module R N] (c : X ≃ₗ⋆[R] N) :
    Function.Bijective (TensorProduct.lift (X.form.compl₂ (c.symm : N →ₗ⋆[R] X))) :=
  (LinearMap.bijective_iff_bijective_lift X.form c).1 X.bijective_form

/-- Scalars come out of the pairing of a hermitian line, the second one conjugated. -/
theorem form_smul_smul (X : HermitianLine.{v} ι) (r s : R) (x y : X) :
    X.form (r • x) (s • y) = (r * star s) • X.form x y := by
  rw [map_smulₛₗ, LinearMap.map_smul₂, smul_smul, starRingEnd_apply, mul_comm]

/-- For a functional `φ` on a hermitian line,
`(φ x * star (φ x)) • b y z = (φ y * star (φ z)) • b x x`. If `φ x * star (φ x)` acts injectively on
the coefficient line, this determines the pairing from the value `b x x`. -/
theorem apply_mul_star_smul_form (X : HermitianLine.{v} ι) (φ : Dual R X) (x y z : X) :
    (φ x * star (φ x)) • X.form y z = (φ y * star (φ z)) • X.form x x := by
  rw [← form_smul_smul, ← form_smul_smul, Module.Invertible.apply_smul_comm φ x y,
    Module.Invertible.apply_smul_comm φ x z]

/-- Over a domain, a hermitian line is anisotropic. -/
theorem form_self_ne_zero [IsDomain R] (X : HermitianLine.{v} ι) {x : X} (hx : x ≠ 0) :
    X.form x x ≠ 0 := by
  intro h
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_ne_zero R hx
  have h0 : (φ x * star (φ x)) • x = 0 := X.bijective_form.1 <| LinearMap.ext fun z ↦ by
    rw [LinearMap.map_smul₂, apply_mul_star_smul_form, h, smul_zero, map_zero,
      LinearMap.zero_apply]
  have := IsReflexive.to_isTorsionFree R X
  exact smul_ne_zero (mul_ne_zero hφ (star_ne_zero.2 hφ)) hx h0

/-- An *isometry* of hermitian lines: a linear equivalence that preserves the pairings. -/
@[ext]
structure Hom (X Y : HermitianLine.{v} ι) where
  /-- The underlying linear equivalence. -/
  toLinearEquiv : X ≃ₗ[R] Y
  /-- An isometry preserves the pairings. -/
  form_map (x y : X) : Y.form (toLinearEquiv x) (toLinearEquiv y) = X.form x y

attribute [simp] Hom.form_map

/-- Hermitian lines and their isometries form a groupoid. -/
@[simps! comp_toLinearEquiv id_toLinearEquiv]
instance : Groupoid (HermitianLine.{v} ι) where
  Hom := Hom
  id X := ⟨.refl R X, fun _ _ ↦ rfl⟩
  comp f g := ⟨f.toLinearEquiv.trans g.toLinearEquiv, fun x y ↦ by simp⟩
  inv f := ⟨f.toLinearEquiv.symm, fun x y ↦ by simp [← f.form_map]⟩

/-- An isometry is determined by its underlying linear equivalence. -/
@[ext]
theorem hom_ext {X Y : HermitianLine.{v} ι} {f g : X ⟶ Y}
    (h : f.toLinearEquiv = g.toLinearEquiv) : f = g :=
  Hom.ext h

/-- The inverse of an isomorphism of hermitian lines is given by the inverse linear equivalence. -/
@[simp]
theorem iso_inv_toLinearEquiv {X Y : HermitianLine.{v} ι} (e : X ≅ Y) :
    e.inv.toLinearEquiv = e.hom.toLinearEquiv.symm := by
  ext y
  rw [LinearEquiv.eq_symm_apply, ← LinearEquiv.trans_apply, ← comp_toLinearEquiv,
    e.inv_hom_id, id_toLinearEquiv, LinearEquiv.refl_apply]

/-- The inverse of an isometry is given by the inverse linear equivalence. -/
@[simp]
theorem inv_toLinearEquiv {X Y : HermitianLine.{v} ι} (f : X ⟶ Y) :
    (inv f).toLinearEquiv = f.toLinearEquiv.symm := by
  rw [← asIso_inv, iso_inv_toLinearEquiv, asIso_hom]

/-- The isomorphism of hermitian lines given by a linear equivalence that preserves the pairings. -/
def isoMk {X Y : HermitianLine.{v} ι} (e : X ≃ₗ[R] Y)
    (h : ∀ x y, Y.form (e x) (e y) = X.form x y) : X ≅ Y :=
  (Groupoid.isoEquivHom X Y).symm ⟨e, h⟩

@[simp]
theorem isoMk_hom_toLinearEquiv {X Y : HermitianLine.{v} ι} (e : X ≃ₗ[R] Y)
    (h : ∀ x y, Y.form (e x) (e y) = X.form x y) : (isoMk e h).hom.toLinearEquiv = e :=
  (rfl)

section Aut

variable (X : HermitianLine.{v} ι)

/-- Multiplication by an element `u` of `unitary R` is an automorphism of every hermitian line. -/
def unitaryToAut : unitary R →* Aut X where
  toFun u := .of <| isoMk (DistribMulAction.toLinearEquiv R X (Unitary.toUnits u)) fun x y ↦ by
    simpa [Units.smul_def] using X.form_smul_smul (u : R) u x y
  map_one' := by
    ext x
    simp
  map_mul' u v := by
    ext x
    simp [mul_smul]

/-- The automorphism of a hermitian line given by `u ∈ unitary R` is multiplication by `u`. -/
@[simp]
theorem unitaryToAut_hom_apply (u : unitary R) (x : X) :
    (unitaryToAut X u).asIso.hom.toLinearEquiv x = (u : R) • x :=
  (rfl)

/-- Every automorphism of a hermitian line is multiplication by a unique element of `unitary R`. -/
theorem unitaryToAut_bijective : Function.Bijective (unitaryToAut X) := by
  constructor
  · intro u v h
    refine Subtype.ext (FaithfulSMul.eq_of_smul_eq_smul (α := X) fun x ↦ ?_)
    simpa using congr($(h).asIso.hom.toLinearEquiv x)
  · intro f
    obtain ⟨u, hu⟩ :=
      (Module.Invertible.toModuleEnd_bijective R X).2 f.asIso.hom.toLinearEquiv.toLinearMap
    replace hu (x : X) : u • x = f.asIso.hom.toLinearEquiv x := LinearMap.congr_fun hu x
    have := X.invertible_coeff
    have h1 : u * star u = 1 := by
      refine (Module.Invertible.toModuleEnd_bijective R ω).1 <|
        X.semilinearMap_ext (σ := .id R) fun x y ↦ ?_
      simpa [hu] using (X.form_smul_smul u u x y).symm
    refine ⟨⟨u, Unitary.mem_iff.2 ⟨mul_comm u _ ▸ h1, h1⟩⟩, ?_⟩
    ext x
    simp [hu]

/-- **Automorphisms of a hermitian line.** The automorphism group of a hermitian line is the group
`unitary R` of the elements `u : R` with `u * star u = 1`, acting by multiplication. -/
noncomputable def autEquivUnitary : Aut X ≃* unitary R :=
  (MulEquiv.ofBijective (unitaryToAut X) (unitaryToAut_bijective X)).symm

@[simp]
theorem autEquivUnitary_symm_hom_apply (u : unitary R) (x : X) :
    ((autEquivUnitary X).symm u).asIso.hom.toLinearEquiv x = (u : R) • x :=
  (rfl)

/-- An automorphism of a hermitian line is multiplication by the corresponding element of
`unitary R`. -/
@[simp]
theorem coe_autEquivUnitary_smul (f : Aut X) (x : X) :
    (autEquivUnitary X f : R) • x = f.asIso.hom.toLinearEquiv x := by
  rw [← autEquivUnitary_symm_hom_apply, MulEquiv.symm_apply_apply]

end Aut

section MapCoeff

variable {η : Type*} [AddCommGroup η] [Module R η] {κ : η →ₗ⋆[R] η}

/-- Transport of a hermitian line along an isomorphism `e : (ω, ι) ≃ (η, κ)` of coefficient lines:
the module is unchanged and the pairing is composed with `e`. -/
abbrev mapCoeffObj (e : ω ≃ₗ[R] η) (he : ∀ z, e (ι z) = κ (e z)) (X : HermitianLine.{v} ι) :
    HermitianLine.{v} κ where
  carrier := X
  form := X.form.compr₂ₛₗ e.toLinearMap
  form_swap x y := by simp [← he, ← X.form_swap]
  bijective_form := LinearMap.bijective_compr₂ₛₗ_of_equiv X.form e X.bijective_form

-- `mapCoeff` is exposed because the statement of `mapCoeff_map_toLinearEquiv` typechecks only by
-- unfolding `(mapCoeff e he).obj`.
/-- Transport of hermitian lines along an isomorphism `e : (ω, ι) ≃ (η, κ)` of coefficient lines,
as a functor. It does not change the underlying linear equivalence of an isometry. -/
@[expose, simps obj map_toLinearEquiv]
def mapCoeff (e : ω ≃ₗ[R] η) (he : ∀ z, e (ι z) = κ (e z)) :
    HermitianLine.{v} ι ⥤ HermitianLine.{v} κ where
  obj X := X.mapCoeffObj e he
  map f := ⟨f.toLinearEquiv, fun x y ↦ by simp⟩

end MapCoeff

end HermitianLine

end TauCeti
