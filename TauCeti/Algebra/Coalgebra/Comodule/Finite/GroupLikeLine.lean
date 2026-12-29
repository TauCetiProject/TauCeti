/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import TauCeti.Algebra.Bialgebra.GroupLike.CoalgHom
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Dual
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Trivial
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Space
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Comp
import TauCeti.Algebra.Coalgebra.Comodule.Schur
import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.GroupLike
import TauCeti.Algebra.Coalgebra.Subcomodule.Finrank
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# The rank one comodule of a group-like element

A group-like element `g` of a coalgebra `C` over `R` gives the comodule `R` with coaction
`r ↦ r ⊗ g`, `GroupLike.line g`. Corestriction along a coalgebra map `f` sends the line of `g` to a
comodule isomorphic to the line of `f g`. Over a bialgebra these comodules multiply as the
group-like elements do, up to isomorphism, and the line of `1` is isomorphic to the unit object.
The tensor product of a comodule with the line of `g` is its corestriction along `x ↦ x * g`.
Over a Hopf algebra the dual of the line of `g` is isomorphic to the line of `g⁻¹`.

For the coordinate algebra of `GLₙ` and the powers of the determinant these are the powers of the
determinant character.

## Main definitions

* `GroupLike.line`: the comodule `R` with coaction `r ↦ r ⊗ g`.
* `GroupLike.lineEquiv`: its underlying module is `R`.
* `GroupLike.lineHom`: the morphism from that line given by a vector with coaction `m ↦ m ⊗ g`.
* `GroupLike.line_hom_ext`: a morphism out of that line is determined by its value on `1`.
* `GroupLike.eq_lineHom`: every morphism out of that line is of the form `GroupLike.lineHom`.
* `GroupLike.exists_hom_line_bijective_iff`: the lines of two group-like elements are isomorphic
  exactly when the elements are equal.
* `GroupLike.lineHom_bijective`: over a field, a nonzero vector with coaction `m ↦ m ⊗ g` in a
  simple comodule `M` gives an isomorphism from the line of `g` to `M`.
* `GroupLike.lineCongr`, `GroupLike.lineTensorIso`, `GroupLike.lineOneIso`: the lines of equal
  elements, of a product and of `1`.
* `GroupLike.tensorLineIso`, `GroupLike.corestrictTensorLineIso`: the tensor product of a comodule
  with a line, as a corestriction.
* `GroupLike.dualLineIso`: the dual of the line of `g` is the line of `g⁻¹`.
* `CoalgHom.corestrictLineIso`: the corestriction of a line.
-/

public section

open CategoryTheory MonoidalCategory TauCeti TauCeti.FGComoduleCat
open scoped TensorProduct

universe u v w

namespace GroupLike

section Coalgebra

variable {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The comodule `R` with coaction `r ↦ r ⊗ g`, for a group-like element `g`. -/
@[expose]
def line (g : GroupLike R C) : FGComoduleCat.{u, v, u} R C :=
  letI : Comodule R C R := Comodule.groupLike g
  of R

@[simp]
theorem line_coact_apply (g : GroupLike R C) (x : g.line) :
    Comodule.coact (R := R) (C := C) x = x ⊗ₜ[R] (g : C) :=
  Comodule.groupLike_coact_apply g x

/-- The line of `g` is, as a module, the base ring `R`. -/
def lineEquiv (g : GroupLike R C) : g.line ≃ₗ[R] R :=
  LinearEquiv.refl R R

-- The next two lemmas are not `@[simp]`: they would replace elements of the line by the elements of
-- `R` that they are by definition.

/-- The identification of the line of `g` with `R` is the identity. -/
theorem lineEquiv_apply (g : GroupLike R C) (r : R) : g.lineEquiv r = r :=
  LinearEquiv.refl_apply r

/-- The identification of `R` with the line of `g` is the identity. -/
theorem lineEquiv_symm_apply (g : GroupLike R C) (r : R) : g.lineEquiv.symm r = r :=
  LinearEquiv.refl_apply r

/-- The line of `g` is a projective module, since it is `R`. -/
instance projective_line (g : GroupLike R C) : Module.Projective R g.line :=
  .of_equiv g.lineEquiv.symm

/-- The line of `g` is nonzero over a nontrivial ring. -/
instance [Nontrivial R] (g : GroupLike R C) : Nontrivial g.line :=
  g.lineEquiv.toEquiv.nontrivial

/-- The morphism from the line of `g` to a comodule `M` given by a vector `m` with coaction
`m ⊗ g`, sending the element `r` of the line to `r • m`. -/
def lineHom {M : Type w} [AddCommMonoid M] [Module R M] [Comodule R C M] (g : GroupLike R C)
    (m : M) (hm : Comodule.coact (R := R) (C := C) m = m ⊗ₜ[R] (g : C)) :
    Comodule.Hom R C g.line M where
  toLinearMap := LinearMap.toSpanSingleton R M m ∘ₗ g.lineEquiv.toLinearMap
  map_coact := LinearMap.ext fun x ↦ by simp [hm, TensorProduct.smul_tmul']

@[simp]
theorem lineHom_apply {M : Type w} [AddCommMonoid M] [Module R M] [Comodule R C M]
    (g : GroupLike R C) (m : M) (hm : Comodule.coact (R := R) (C := C) m = m ⊗ₜ[R] (g : C))
    (x : g.line) : g.lineHom m hm x = g.lineEquiv x • m :=
  LinearMap.toSpanSingleton_apply R M m (g.lineEquiv x)

/-- A morphism out of the line of `g` is determined by its value on the generator `1`. -/
@[ext high]
theorem line_hom_ext {M : Type w} [AddCommMonoid M] [Module R M] [Comodule R C M]
    {g : GroupLike R C} {f f' : Comodule.Hom R C g.line M}
    (h : f (g.lineEquiv.symm 1) = f' (g.lineEquiv.symm 1)) : f = f' := by
  refine Comodule.Hom.ext fun x ↦ ?_
  obtain ⟨r, rfl⟩ := g.lineEquiv.symm.surjective x
  rw [← mul_one r, ← smul_eq_mul, map_smul, map_smul, map_smul, h]

/-- Every morphism out of the line of `g` is the morphism given by the image of the generator
`1`. -/
theorem eq_lineHom {M : Type w} [AddCommMonoid M] [Module R M] [Comodule R C M]
    {g : GroupLike R C} (f : Comodule.Hom R C g.line M) :
    f = g.lineHom (f (g.lineEquiv.symm 1)) (mem_weightSpace.mp <|
      f.map_mem_groupLikeWeightSpace <| mem_weightSpace.mpr <| g.line_coact_apply _) :=
  line_hom_ext <| by simp

/-- The lines of two group-like elements are isomorphic comodules exactly when the elements
are equal. -/
theorem exists_hom_line_bijective_iff {g h : GroupLike R C} :
    (∃ f : Comodule.Hom R C g.line h.line, Function.Bijective f) ↔ g = h := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨e, he⟩ := hf.surjective (h.lineEquiv.symm 1)
    -- The coaction of `f e` is `f e ⊗ g` as `f` is a morphism, and `f e ⊗ h` in the line of `h`.
    have hfe := mem_weightSpace.mp <| f.map_mem_groupLikeWeightSpace <|
      mem_weightSpace.mpr <| g.line_coact_apply e
    rw [h.line_coact_apply, he] at hfe
    refine (val_injective ?_).symm
    simpa using congrArg (TensorProduct.lid R C ∘ h.lineEquiv.toLinearMap.rTensor C) hfe
  · rintro rfl
    exact ⟨Comodule.Hom.id _ _ _, Function.bijective_id⟩

/-- The matrix coefficients of the line of `g` are the multiples of `g`. -/
@[simp]
theorem matrixCoefficientSubmodule_line (g : GroupLike R C) :
    Comodule.matrixCoefficientSubmodule (R := R) (C := C) (M := g.line) =
      Submodule.span R {(g : C)} :=
  Comodule.groupLike_rankOne_matrixCoefficientSubmodule_eq_span_singleton g

/-- The lines of equal group-like elements are isomorphic, by the identity of `R`. -/
noncomputable def lineCongr {g h : GroupLike R C} (e : g = h) : g.line ≅ h.line :=
  isoOfLinearEquiv (M := g.line) (N := h.line) (LinearEquiv.refl R R) <| by
    subst e
    exact TensorProduct.map_refl_id_comp_of_eq (R₀ := R) (C₀ := C) (M := R) rfl

@[simp]
theorem lineCongr_hom_apply {g h : GroupLike R C} (e : g = h) (r : R) :
    (lineCongr e).hom r = r :=
  isoOfLinearEquiv_hom_apply (M := g.line) (N := h.line) (LinearEquiv.refl R R) _ r

@[simp]
theorem lineCongr_inv_apply {g h : GroupLike R C} (e : g = h) (r : R) :
    (lineCongr e).inv r = r :=
  isoOfLinearEquiv_inv_apply (M := g.line) (N := h.line) (LinearEquiv.refl R R) _ r

/-- `lineCongr` is the transport along the equality of lines. It is not a `simp` lemma, since
`lineCongr` is the normal form: its values on elements are known by `simp`. -/
theorem lineCongr_eq_eqToIso {g h : GroupLike R C} (e : g = h) :
    lineCongr e = eqToIso (congrArg line e) := by
  subst e
  exact Iso.ext (hom_ext_toLinearMap (LinearMap.ext fun r ↦
    lineCongr_hom_apply (g := g) (h := g) rfl r))

end Coalgebra

section Field

variable {k : Type u} [Field k] {C : Type v} [AddCommMonoid C] [Module k C] [Coalgebra k C]

/-- The line of a group-like element is a simple comodule. -/
instance isSimpleOrder_line (g : GroupLike k C) : IsSimpleOrder (Subcomodule k C g.line) :=
  Subcomodule.isSimpleOrder_of_finrank_eq_one <|
    g.lineEquiv.finrank_eq.trans (Module.finrank_self k)

/-- A nonzero vector with coaction `m ↦ m ⊗ g` in a simple comodule `M` gives an isomorphism from
the line of `g` to `M`. -/
theorem lineHom_bijective {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
    {M : Type w} [AddCommGroup M] [Module k M] [Comodule k C M] [IsSimpleOrder (Subcomodule k C M)]
    (g : GroupLike k C) {m : M} (hm0 : m ≠ 0)
    (hm : Comodule.coact (R := k) (C := C) m = m ⊗ₜ[k] (g : C)) :
    Function.Bijective (g.lineHom m hm) :=
  Comodule.Hom.bijective_of_ne_zero fun h ↦ hm0 <| by
    simpa [h] using (g.lineHom_apply m hm (g.lineEquiv.symm 1)).symm

end Field

section Bialgebra

variable {R : Type u} [CommSemiring R] {C : Type v} [Semiring C] [Bialgebra R C]

attribute [local instance] Comodule.tensor

-- The lemmas on elements of the next two isomorphisms are not `@[simp]`: in their left-hand sides,
-- `simp` rewrites the carrier of a corestriction to the carrier of the original comodule. These two
-- carriers agree by definition (`corestrict_obj_coe`), and so do those of `g.line` and `R`. The
-- isomorphisms and the lemmas use this.

/-- The tensor product of a comodule `M` with the line of `g` is the corestriction of `M` along the
coalgebra map `x ↦ x * g`. -/
noncomputable def tensorLineIso (M : FGComoduleCat.{u, v, u} R C) (g : GroupLike R C) :
    M ⊗ g.line ≅ (corestrict g.isGroupLikeElem_val.mulRightCoalgHom).obj M :=
  isoOfLinearEquiv (M := M ⊗ g.line)
    (N := (corestrict g.isGroupLikeElem_val.mulRightCoalgHom).obj M) (TensorProduct.rid R M) <| by
    refine TensorProduct.ext' fun m r ↦ ?_
    have key (z : M ⊗[R] C) : TensorProduct.map (TensorProduct.rid R M).toLinearMap LinearMap.id
        (Comodule.tensorCombine (z ⊗ₜ[R] (g.lineEquiv r ⊗ₜ[R] (g : C)))) =
          TensorProduct.map LinearMap.id g.isGroupLikeElem_val.mulRightCoalgHom.toLinearMap
            (g.lineEquiv r • z) := by
      induction z with
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, smul_add, hx, hy]
      | tmul x c => simp [TensorProduct.smul_tmul']
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Comodule.tensor_coact,
      Comodule.tensorCoact_tmul, line_coact_apply]
    -- The module underlying `g.line` is `R`, and `g.lineEquiv` is the identity by definition
    -- (`lineEquiv_apply`), so `key` applies to the element `r` of `g.line`.
    refine (key _).trans ?_
    rw [← map_smul]
    exact (corestrict_obj_coact_apply _ M _).symm.trans <| congrArg _ <|
      (congrArg (· • m) (g.lineEquiv_apply r)).trans (TensorProduct.rid_tmul (R := R) m r).symm

/-- The isomorphism `GroupLike.tensorLineIso` sends `m ⊗ r` to `r • m`. -/
theorem tensorLineIso_hom_tmul (M : FGComoduleCat.{u, v, u} R C) (g : GroupLike R C) (m : M)
    (r : R) : (tensorLineIso M g).hom (m ⊗ₜ r) = r • m :=
  (isoOfLinearEquiv_hom_apply (M := M ⊗ g.line)
    (N := (corestrict g.isGroupLikeElem_val.mulRightCoalgHom).obj M) (TensorProduct.rid R M) _
      (m ⊗ₜ r)).trans (TensorProduct.rid_tmul m r)

/-- The inverse of `GroupLike.tensorLineIso` sends `m` to `m ⊗ 1`. -/
theorem tensorLineIso_inv_apply (M : FGComoduleCat.{u, v, u} R C) (g : GroupLike R C) (m : M) :
    (tensorLineIso M g).inv m = m ⊗ₜ (1 : R) :=
  (isoOfLinearEquiv_inv_apply (M := M ⊗ g.line)
    (N := (corestrict g.isGroupLikeElem_val.mulRightCoalgHom).obj M) (TensorProduct.rid R M) _
      m).trans (TensorProduct.rid_symm_apply m)

/-- Let `f' : D → C` be the coalgebra map `d ↦ f d * g`. The tensor product of the corestriction of
`M` along `f` with the line of `g` is the corestriction of `M` along `f'`. -/
noncomputable def corestrictTensorLineIso {D : Type w} [AddCommMonoid D] [Module R D]
    [Coalgebra R D] {f f' : D →ₗc[R] C} {g : GroupLike R C} (h : ∀ d, f' d = f d * g)
    (M : FGComoduleCat.{u, w, u} R D) :
    (corestrict f).obj M ⊗ g.line ≅ (corestrict f').obj M :=
  tensorLineIso _ g ≪≫ (f.corestrictCompIso g.isGroupLikeElem_val.mulRightCoalgHom).symm.app M ≪≫
    (corestrictCongr (CoalgHom.ext fun d ↦ by simp [h])).app M

/-- The isomorphism `GroupLike.corestrictTensorLineIso` sends `m ⊗ r` to `r • m`. -/
theorem corestrictTensorLineIso_hom_tmul {D : Type w} [AddCommMonoid D] [Module R D]
    [Coalgebra R D] {f f' : D →ₗc[R] C} {g : GroupLike R C} (h : ∀ d, f' d = f d * g)
    (M : FGComoduleCat.{u, w, u} R D) (m : M) (r : R) :
    (corestrictTensorLineIso h M).hom (m ⊗ₜ r) = r • m := by
  have h₁ (x : (corestrict (g.isGroupLikeElem_val.mulRightCoalgHom.comp f)).obj M)
      (e : g.isGroupLikeElem_val.mulRightCoalgHom.comp f = f') :
      ((corestrictCongr e).hom.app M) x = x :=
    LinearMap.congr_fun (corestrictCongr_hom_app_toLinearMap e M) x
  have h₂ (x : (corestrict g.isGroupLikeElem_val.mulRightCoalgHom).obj ((corestrict f).obj M)) :
      (f.corestrictCompIso g.isGroupLikeElem_val.mulRightCoalgHom).inv.app M x = x :=
    LinearMap.congr_fun (f.corestrictCompIso_inv_app_toLinearMap
      g.isGroupLikeElem_val.mulRightCoalgHom M) x
  have h₃ := tensorLineIso_hom_tmul ((corestrict f).obj M) g m r
  rw [corestrictTensorLineIso, Iso.trans_hom, Iso.trans_hom, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, h₃]
  -- All corestrictions of `M` have the same underlying module.
  exact (congrArg _ (h₂ _)).trans (h₁ _ _)

/-- The inverse of `GroupLike.corestrictTensorLineIso` sends `m` to `m ⊗ 1`. -/
theorem corestrictTensorLineIso_inv_apply {D : Type w} [AddCommMonoid D] [Module R D]
    [Coalgebra R D] {f f' : D →ₗc[R] C} {g : GroupLike R C} (h : ∀ d, f' d = f d * g)
    (M : FGComoduleCat.{u, w, u} R D) (m : M) :
    (corestrictTensorLineIso h M).inv m = m ⊗ₜ (1 : R) :=
  (congrArg _ ((corestrictTensorLineIso_hom_tmul h M m 1).trans (one_smul R m)).symm).trans
    (ConcreteCategory.congr_hom (corestrictTensorLineIso h M).hom_inv_id (m ⊗ₜ (1 : R)))

/-- The tensor product of the lines of `g` and `h` is isomorphic to the line of `g * h`. -/
noncomputable def lineTensorIso (g h : GroupLike R C) : g.line ⊗ h.line ≅ (g * h).line :=
  isoOfLinearEquiv (M := g.line ⊗ h.line) (N := (g * h).line) (TensorProduct.lid R R)
    ((tensor_lid_map_coact_iff g h (g * h)).mpr rfl)

@[simp]
theorem lineTensorIso_hom_tmul (g h : GroupLike R C) (r s : R) :
    (g.lineTensorIso h).hom (r ⊗ₜ[R] s) = r * s :=
  (isoOfLinearEquiv_hom_apply (M := g.line ⊗ h.line) (N := (g * h).line)
    (TensorProduct.lid R R) _ (r ⊗ₜ[R] s)).trans (TensorProduct.lid_tmul s r)

@[simp]
theorem lineTensorIso_inv_apply (g h : GroupLike R C) (r : R) :
    (g.lineTensorIso h).inv r = (1 : R) ⊗ₜ[R] r :=
  (isoOfLinearEquiv_inv_apply (M := g.line ⊗ h.line) (N := (g * h).line)
    (TensorProduct.lid R R) _ r).trans (TensorProduct.lid_symm_apply r)

/-- The line of `1` is isomorphic to the unit object. -/
noncomputable def lineOneIso : (1 : GroupLike R C).line ≅ 𝟙_ (FGComoduleCat.{u, v, u} R C) :=
  isoOfLinearEquiv (M := (1 : GroupLike R C).line) (N := 𝟙_ (FGComoduleCat.{u, v, u} R C))
    (LinearEquiv.refl R R) <| LinearMap.ext_ring <| by
      -- Both coactions send `1` to `1 ⊗ 1`.
      exact congrArg (TensorProduct.map LinearMap.id LinearMap.id) (line_coact_apply 1 (1 : R))

@[simp]
theorem lineOneIso_hom_apply (r : R) : (lineOneIso (C := C)).hom r = r :=
  isoOfLinearEquiv_hom_apply (M := (1 : GroupLike R C).line)
    (N := 𝟙_ (FGComoduleCat.{u, v, u} R C)) (LinearEquiv.refl R R) _ r

@[simp]
theorem lineOneIso_inv_apply (r : R) : (lineOneIso (C := C)).inv r = r :=
  isoOfLinearEquiv_inv_apply (M := (1 : GroupLike R C).line)
    (N := 𝟙_ (FGComoduleCat.{u, v, u} R C)) (LinearEquiv.refl R R) _ r

end Bialgebra

section HopfAlgebra

variable {R : Type u} [CommSemiring R] {H : Type v} [Semiring H] [HopfAlgebra R H]

/-- The coaction of the dual of the line of `g` is `φ ↦ φ ⊗ g⁻¹`. -/
theorem dualCoact_line_apply (g : GroupLike R H) (φ : Module.Dual R g.line) :
    Comodule.dualCoact (R := R) (H := H) (M := g.line) φ =
      φ ⊗ₜ[R] ((g⁻¹ : GroupLike R H) : H) := by
  refine (dualTensorHom_bijective (R := R) (M := g.line) (N := H)).1 (LinearMap.ext fun m ↦ ?_)
  rw [Comodule.dualTensorHom_dualCoact_apply, Comodule.matrixCoefficient_def, line_coact_apply]
  simp

/-- The dual of the line of `g` is isomorphic to the line of `g⁻¹`, by evaluation at the generator
`1` of the line of `g`. -/
noncomputable def dualLineIso (g : GroupLike R H) : dual R H g.line ≅ g⁻¹.line :=
  isoOfLinearEquiv (M := dual R H g.line) (N := g⁻¹.line)
    (g.lineEquiv.symm.dualMap ≪≫ₗ LinearMap.ringLmapEquivSelf R R R ≪≫ₗ g⁻¹.lineEquiv.symm) <|
      LinearMap.ext fun φ ↦ by
        simp [dualCoact_line_apply]

/-- `dualLineIso` sends a functional on the line of `g` to its value at the generator `1`. -/
@[simp]
theorem dualLineIso_hom_apply (g : GroupLike R H) (φ : Module.Dual R g.line) :
    g.dualLineIso.hom φ = g⁻¹.lineEquiv.symm (φ (g.lineEquiv.symm 1)) :=
  (isoOfLinearEquiv_hom_apply (M := dual R H g.line) (N := g⁻¹.line) _ _ φ).trans (by simp)

/-- The inverse of `dualLineIso` sends `r` to the functional on the line of `g` with value `r` at
the generator `1`. -/
@[simp]
theorem dualLineIso_inv_apply (g : GroupLike R H) (r : g⁻¹.line) :
    g.dualLineIso.inv r = g⁻¹.lineEquiv r • g.lineEquiv.toLinearMap :=
  (isoOfLinearEquiv_inv_apply (M := dual R H g.line) (N := g⁻¹.line) _ _ r).trans <|
    LinearMap.ext fun x ↦ by simp [mul_comm]

end HopfAlgebra

end GroupLike

namespace CoalgHom

variable {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
  {D : Type w} [AddCommMonoid D] [Module R D] [Coalgebra R D]
  (f : C →ₗc[R] D) {g : GroupLike R C} {h : GroupLike R D}

/-- The corestriction along `f` of the line of `g` is isomorphic to the line of `f g`. The image is
given as a group-like element `h` with an equation, because `h = f.mapGroupLike g` is available for
bialgebra maps only. -/
noncomputable def corestrictLineIso (e : f g = h) :
    (corestrict.{u, v, w, u} f).obj g.line ≅ h.line :=
  isoOfLinearEquiv (M := (corestrict f).obj g.line) (N := h.line) (LinearEquiv.refl R R) <|
    -- The corestricted comodule has the same underlying module `R`.
    TensorProduct.map_refl_id_comp_of_eq (R₀ := R) (C₀ := D) (M := R) <| LinearMap.ext_ring <|
      (corestrict_obj_coact_apply f g.line (1 : R)).trans <|
        (congrArg (TensorProduct.map LinearMap.id f.toLinearMap)
          (g.line_coact_apply (1 : R))).trans <|
          (congrArg ((1 : R) ⊗ₜ[R] ·) e).trans (h.line_coact_apply (1 : R)).symm

-- The element lemmas below are not `@[simp]`: as for `corestrict_ε_apply` and the lemmas beside it
-- in `Corestrict/StrongMonoidal.lean`, `simp` rewrites the carrier type of the corestriction first.

theorem corestrictLineIso_hom_apply (e : f g = h) (r : R) : (f.corestrictLineIso e).hom r = r :=
  isoOfLinearEquiv_hom_apply (M := (corestrict f).obj g.line) (N := h.line)
    (LinearEquiv.refl R R) _ r

theorem corestrictLineIso_inv_apply (e : f g = h) (r : R) : (f.corestrictLineIso e).inv r = r :=
  isoOfLinearEquiv_inv_apply (M := (corestrict f).obj g.line) (N := h.line)
    (LinearEquiv.refl R R) _ r

end CoalgHom
