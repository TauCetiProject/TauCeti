/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Divisible
public import TauCeti.Algebra.Category.Grp.FunctorTensor
public import TauCeti.Algebra.Category.Ring.Units
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Order.Ring.Opposite
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Homology.ShortComplex.Basic
import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
import TauCeti.GroupTheory.Divisible.Rat
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed.Units

/-!
# The Kummer sequence and Tate module of a functor to abelian groups

For any functor `G : C ⥤ AddCommGrpCat` and `q : ℚ`, evaluation at `q` gives a natural
transformation `CategoryTheory.Functor.evalRatNatTrans G q` from
`CategoryTheory.Functor.homRatFunctor G` (`c ↦ (ℚ →+ G.obj c)`) to `G`. The objectwise kernel of
evaluation at `1` is the integral Tate module functor
`CategoryTheory.Functor.tateFunctor G` (`c ↦ {χ : ℚ →+ G.obj c // χ 1 = 0}`, canonically
identifying `Hom(ℚ/ℤ, G)`), forming the short complex
`CategoryTheory.Functor.tateShortComplex G`. When every `G.obj c` is `ℕ`-divisible, this short
exact sequence defines the Kummer/Tate extension class
`CategoryTheory.Functor.tateExtClass G ∈ Ext¹(G, G.tateFunctor)`.

## Main results

* `CategoryTheory.Functor.homRatFunctorCompForgetIso`: the underlying functor to types of
  `G.homRatFunctor` is `G` followed by the functor corepresented by `ℚ`.
* `CategoryTheory.Functor.evalRatNatTrans_inv_comp_nsmul_id`: for `n ≠ 0`, evaluation at
  `(n : ℚ)⁻¹` followed by multiplication by `n` is evaluation at `1`.
* `CategoryTheory.Functor.tateShortComplexIsLimitKernelFork`: `G.tateFunctor` is unconditionally
  the kernel of `G.evalRatNatTrans 1`.
* `CategoryTheory.Functor.tateFunctor_hasFlatValues`: `G.tateFunctor` always has flat values
  over `ℤ`.
* `CategoryTheory.Functor.tateFunctor_apply_inv_nsmul`: for `χ : G.tateFunctor.obj c` and `n : ℕ`,
  `n • χ.val (n : ℚ)⁻¹ = 0`.
* `CategoryTheory.Functor.tateFunctorAdditiveUnitsEquiv`: identifies
  `(ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c` with compatible systems of units
  `Multiplicative ℚ →* (ι.obj c)ˣ` sending `ofAdd 1` to `1`.
* `CategoryTheory.Functor.tateShortComplex_shortExact_iff`: `G.tateShortComplex` is short exact if
  and only if multiplication by every nonzero `n : ℕ` is surjective on every `G.obj c`.
* `CategoryTheory.Functor.tateShortComplex_shortExact_of_isDivisibleBy`: `G.tateShortComplex` is
  short exact whenever every `G.obj c` is `ℕ`-divisible.
* `CategoryTheory.Functor.kummerShortComplex_shortExact`: for `g : C ⥤ CommRingCat.{w}` taking
  values in absolutely integrally closed rings, `(g ⋙ CommRingCat.additiveUnits).tateShortComplex`
  is short exact.
* `CategoryTheory.Functor.tateExtClass`: the Kummer/Tate extension class in
  `Ext¹(G, G.tateFunctor)` of `G.tateShortComplex` for an `ℕ`-divisible functor `G`, independent
  of the choice of `IsDivisibleBy` instances
  (`CategoryTheory.Functor.tateExtClass_congr_divisibleBy`).
* `CategoryTheory.Functor.mapExactFunctor_tateExtClass_whiskeringLeft`: compatibility of
  `tateExtClass` with restriction along a functor `φ : C' ⥤ C`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean (commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/Cohomology/ProjectiveLine/ChernClass.lean` (declarations `New.Variety.kummerSeq`,
  `New.Variety.tateModule`, `New.Variety.shortExact_kummerSeq`,
  `New.Variety.tateModule_apply_inv_mem_rootsOfUnity`, `New.Variety.etaClass`,
  `New.Variety.map_restrictAlong_etaClass`). Adapted and generalized to arbitrary functors to
  abelian groups, arbitrary `ℕ`-divisible functors, and arbitrary functors to absolutely integrally
  closed commutative rings.
* https://github.com/TauCetiProject/TauCeti/pull/52087 (weiwensangsang):
  `tateShortComplex_shortExact_of_isDivisibleBy`, the restriction lemmas and `tateExtClass` are
  adapted from it.
-/

public section

open CategoryTheory

universe t t' w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]

/-- The functor sending `c : C` to the abelian group of additive homomorphisms `ℚ →+ G.obj c`. -/
@[expose] def homRatFunctor (G : C ⥤ AddCommGrpCat.{w}) : C ⥤ AddCommGrpCat.{w} where
  obj c := AddCommGrpCat.of (ℚ →+ G.obj c)
  map f := AddCommGrpCat.ofHom (AddMonoidHom.compHom (G.map f).hom)
  map_id _ := by ext χ q; simp
  map_comp f g := by ext χ q; simp

@[simp]
theorem homRatFunctor_obj (G : C ⥤ AddCommGrpCat.{w}) (c : C) :
    G.homRatFunctor.obj c = AddCommGrpCat.of (ℚ →+ G.obj c) :=
  (rfl)

@[simp]
theorem homRatFunctor_map_apply (G : C ⥤ AddCommGrpCat.{w}) {c₁ c₂ : C} (f : c₁ ⟶ c₂)
    (χ : G.homRatFunctor.obj c₁) :
    G.homRatFunctor.map f χ = (G.map f).hom.comp χ :=
  rfl

/-- The underlying functor to types of `G.homRatFunctor` is `c ↦ (ℚ ⟶ G.obj c)`, the morphisms being
those of abelian groups. -/
def homRatFunctorCompForgetIso (G : C ⥤ AddCommGrpCat.{w}) :
    G.homRatFunctor ⋙ CategoryTheory.forget AddCommGrpCat ≅
      G ⋙ coyoneda.obj (.op (AddCommGrpCat.of (ULift.{w} ℚ))) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun χ := AddCommGrpCat.ofHom (AddMonoidHom.comp χ AddEquiv.ulift.toAddMonoidHom)
      invFun f := f.hom.comp AddEquiv.ulift.symm.toAddMonoidHom
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ ↦ rfl

/-- `G.homRatFunctorCompForgetIso` regards `χ : ℚ →+ G.obj c` as a morphism of abelian groups. -/
@[simp↓]
theorem homRatFunctorCompForgetIso_hom_app_apply (G : C ⥤ AddCommGrpCat.{w}) (c : C)
    (χ : ℚ →+ G.obj c) (q : ULift.{w} ℚ) :
    (G.homRatFunctorCompForgetIso.hom.app c χ).hom q = χ q.down :=
  (rfl)

/-- The inverse of `G.homRatFunctorCompForgetIso` takes the underlying homomorphism of a morphism
`ℚ ⟶ G.obj c`. -/
@[simp↓]
theorem homRatFunctorCompForgetIso_inv_app_apply (G : C ⥤ AddCommGrpCat.{w}) (c : C)
    (f : AddCommGrpCat.of (ULift.{w} ℚ) ⟶ G.obj c) :
    G.homRatFunctorCompForgetIso.inv.app c f =
      (f.hom.comp AddEquiv.ulift.symm.toAddMonoidHom : ℚ →+ G.obj c) :=
  (rfl)

/-- Evaluation `χ ↦ χ q` at `q : ℚ`, as a natural transformation `G.homRatFunctor ⟶ G`. -/
def evalRatNatTrans (G : C ⥤ AddCommGrpCat.{w}) (q : ℚ) : G.homRatFunctor ⟶ G where
  app _ := AddCommGrpCat.ofHom (AddMonoidHom.eval q)
  -- Both sides send `χ` to `G.map f (χ q)` (`homRatFunctor_map_apply`).
  naturality _ _ _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ rfl

@[simp]
theorem evalRatNatTrans_app (G : C ⥤ AddCommGrpCat.{w}) (q : ℚ) (c : C) :
    (G.evalRatNatTrans q).app c =
      AddCommGrpCat.ofHom (AddMonoidHom.eval q : (ℚ →+ G.obj c) →+ G.obj c) :=
  (rfl)

/-- `G.evalRatNatTrans q` sends `χ` to `χ q`. -/
theorem evalRatNatTrans_app_apply (G : C ⥤ AddCommGrpCat.{w}) (q : ℚ) (c : C)
    (χ : ℚ →+ G.obj c) :
    (G.evalRatNatTrans q).app c χ = χ q :=
  (rfl)

/-- For `n ≠ 0`, evaluation at `(n : ℚ)⁻¹` followed by multiplication by `n` is evaluation at `1`:
`n • χ (n : ℚ)⁻¹ = χ 1`. -/
theorem evalRatNatTrans_inv_comp_nsmul_id (G : C ⥤ AddCommGrpCat.{w}) {n : ℕ} (hn : n ≠ 0) :
    G.evalRatNatTrans (n : ℚ)⁻¹ ≫ (n • 𝟙 G) = G.evalRatNatTrans 1 := by
  ext c (χ : ℚ →+ G.obj c)
  have h : n • χ (n : ℚ)⁻¹ = χ 1 := by
    rw [← _root_.map_nsmul, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)]
  simp only [Preadditive.comp_nsmul, Category.comp_id, NatTrans.app_nsmul,
    AddCommGrpCat.hom_nsmul, evalRatNatTrans_app_apply]
  -- The two sides are now `n • χ (n : ℚ)⁻¹` and `χ 1`.
  exact h

/-- The integral Tate module functor of `G : C ⥤ AddCommGrpCat`: its value at `c` is the kernel
of evaluation at `1 : ℚ` on `ℚ →+ G.obj c` (identifying `Hom(ℚ/ℤ, G.obj c)`). -/
@[expose] def tateFunctor (G : C ⥤ AddCommGrpCat.{w}) : C ⥤ AddCommGrpCat.{w} where
  obj c := AddCommGrpCat.of (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ G.obj c) →+ G.obj c).ker
  map f := AddCommGrpCat.ofHom
    (((AddMonoidHom.compHom (G.map f).hom).comp (AddMonoidHom.eval (1 : ℚ)).ker.subtype).codRestrict
      (AddMonoidHom.eval (1 : ℚ)).ker fun χ ↦ by
        rw [AddMonoidHom.mem_ker]
        exact (congrArg (G.map f).hom (AddMonoidHom.mem_ker.mp χ.property)).trans (map_zero _))
  map_id _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun χ ↦ Subtype.ext <|
    AddMonoidHom.ext fun q ↦ by simp
  map_comp f g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun χ ↦ Subtype.ext <|
    AddMonoidHom.ext fun q ↦ by simp

@[simp]
theorem tateFunctor_obj (G : C ⥤ AddCommGrpCat.{w}) (c : C) :
    G.tateFunctor.obj c =
      AddCommGrpCat.of (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ G.obj c) →+ G.obj c).ker :=
  (rfl)

@[simp]
theorem tateFunctor_map_apply_val (G : C ⥤ AddCommGrpCat.{w}) {c₁ c₂ : C} (f : c₁ ⟶ c₂)
    (χ : G.tateFunctor.obj c₁) :
    (G.tateFunctor.map f χ).val = (G.map f).hom.comp χ.val :=
  rfl

/-- Equivalence identifying elements of the Tate module functor
`(ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c` with compatible systems of units
`Multiplicative ℚ →* (ι.obj c)ˣ` sending `ofAdd 1` to `1`. -/
def tateFunctorAdditiveUnitsEquiv (ι : C ⥤ CommRingCat.{w}) (c : C) :
    (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c ≃+
      _root_.Additive (MonoidHom.eval (Multiplicative.ofAdd (1 : ℚ)) :
        (Multiplicative ℚ →* (ι.obj c)ˣ) →* (ι.obj c)ˣ).ker where
  toFun χ := _root_.Additive.ofMul ⟨AddMonoidHom.toMultiplicativeLeft (β := (ι.obj c)ˣ) χ.val,
    MonoidHom.mem_ker.mpr <|
      (AddMonoidHom.toMultiplicativeLeft_apply_apply (β := (ι.obj c)ˣ) χ.val
        (Multiplicative.ofAdd 1)).trans <|
        (congrArg (_root_.Additive.toMul (α := (ι.obj c)ˣ))
          (AddMonoidHom.mem_ker.mp χ.property)).trans toMul_zero⟩
  invFun χ := ⟨χ.toMul.val.toAdditiveRight,
    AddMonoidHom.mem_ker.mpr <|
      (MonoidHom.toAdditiveRight_apply_apply χ.toMul.val 1).trans <|
        (congrArg _root_.Additive.ofMul (MonoidHom.mem_ker.mp χ.toMul.property)).trans ofMul_one⟩
  left_inv χ := Subtype.ext
    (AddMonoidHom.toMultiplicativeLeft (β := (ι.obj c)ˣ).symm_apply_apply χ.val)
  right_inv χ := _root_.Additive.toMul.injective <| Subtype.ext
    (AddMonoidHom.toMultiplicativeLeft (β := (ι.obj c)ˣ).apply_symm_apply χ.toMul.val)
  map_add' _ _ := rfl

/-- The underlying homomorphism of `ι.tateFunctorAdditiveUnitsEquiv c χ` is
`AddMonoidHom.toMultiplicativeLeft χ.val`. -/
@[simp]
theorem tateFunctorAdditiveUnitsEquiv_apply_val (ι : C ⥤ CommRingCat.{w}) (c : C)
    (χ : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c) :
    (ι.tateFunctorAdditiveUnitsEquiv c χ).toMul.val =
      AddMonoidHom.toMultiplicativeLeft (β := (ι.obj c)ˣ) χ.val :=
  (rfl)

/-- The underlying homomorphism of `(ι.tateFunctorAdditiveUnitsEquiv c).symm χ` is
`χ.toMul.val.toAdditiveRight`. -/
@[simp]
theorem tateFunctorAdditiveUnitsEquiv_symm_apply_val (ι : C ⥤ CommRingCat.{w}) (c : C)
    (χ : _root_.Additive (MonoidHom.eval (Multiplicative.ofAdd (1 : ℚ)) :
      (Multiplicative ℚ →* (ι.obj c)ˣ) →* (ι.obj c)ˣ).ker) :
    ((ι.tateFunctorAdditiveUnitsEquiv c).symm χ).val = χ.toMul.val.toAdditiveRight :=
  (rfl)

/-- Applying `ι.tateFunctorAdditiveUnitsEquiv c` to its inverse recovers the underlying
homomorphism. -/
theorem tateFunctorAdditiveUnitsEquiv_apply_symm_val (ι : C ⥤ CommRingCat.{w}) (c : C)
    (χ : _root_.Additive (MonoidHom.eval (Multiplicative.ofAdd (1 : ℚ)) :
      (Multiplicative ℚ →* (ι.obj c)ˣ) →* (ι.obj c)ˣ).ker) :
    (ι.tateFunctorAdditiveUnitsEquiv c ((ι.tateFunctorAdditiveUnitsEquiv c).symm χ)).toMul.val =
      χ.toMul.val :=
  congrArg (fun x ↦ x.toMul.val) ((ι.tateFunctorAdditiveUnitsEquiv c).apply_symm_apply χ)

/-- `ι.tateFunctorAdditiveUnitsEquiv c` sends addition in the Tate module to pointwise
multiplication of unit homomorphisms. -/
theorem tateFunctorAdditiveUnitsEquiv_add_val (ι : C ⥤ CommRingCat.{w}) (c : C)
    (χ₁ χ₂ : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c) :
    (ι.tateFunctorAdditiveUnitsEquiv c (χ₁ + χ₂)).toMul.val =
      (ι.tateFunctorAdditiveUnitsEquiv c χ₁).toMul.val *
        (ι.tateFunctorAdditiveUnitsEquiv c χ₂).toMul.val := by
  rw [_root_.map_add, toMul_add, Subgroup.coe_mul]

/-- `ι.tateFunctorAdditiveUnitsEquiv c` sends `ℕ`-scalar multiplication in the Tate module to
powers of unit homomorphisms. -/
theorem tateFunctorAdditiveUnitsEquiv_nsmul_val (ι : C ⥤ CommRingCat.{w}) (c : C) (n : ℕ)
    (χ : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c) :
    (ι.tateFunctorAdditiveUnitsEquiv c (n • χ)).toMul.val =
      (ι.tateFunctorAdditiveUnitsEquiv c χ).toMul.val ^ n := by
  rw [_root_.map_nsmul, toMul_nsmul, Subgroup.coe_pow]

/-- `ι.tateFunctorAdditiveUnitsEquiv c` sends `ℤ`-scalar multiplication in the Tate module to
integer powers of unit homomorphisms. -/
theorem tateFunctorAdditiveUnitsEquiv_zsmul_val (ι : C ⥤ CommRingCat.{w}) (c : C) (k : ℤ)
    (χ : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c) :
    (ι.tateFunctorAdditiveUnitsEquiv c (k • χ)).toMul.val =
      (ι.tateFunctorAdditiveUnitsEquiv c χ).toMul.val ^ k := by
  rw [_root_.map_zsmul, toMul_zsmul, Subgroup.coe_zpow]

/-- Two elements of `(ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c` are equal if their
images under `tateFunctorAdditiveUnitsEquiv` have the same underlying unit homomorphism. -/
theorem tateFunctorAdditiveUnitsEquiv_ext (ι : C ⥤ CommRingCat.{w}) {c : C}
    {χ₁ χ₂ : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c}
    (h : (ι.tateFunctorAdditiveUnitsEquiv c χ₁).toMul.val =
      (ι.tateFunctorAdditiveUnitsEquiv c χ₂).toMul.val) :
    χ₁ = χ₂ :=
  (ι.tateFunctorAdditiveUnitsEquiv c).injective <| _root_.Additive.toMul.injective <| Subtype.ext h

/-- Naturality of `tateFunctorAdditiveUnitsEquiv` along morphisms `f : c ⟶ d`. -/
theorem tateFunctorAdditiveUnitsEquiv_map_val (ι : C ⥤ CommRingCat.{w}) {c d : C} (f : c ⟶ d)
    (χ : (ι ⋙ CommRingCat.additiveUnits).tateFunctor.obj c) :
    (ι.tateFunctorAdditiveUnitsEquiv d
      ((ι ⋙ CommRingCat.additiveUnits).tateFunctor.map f χ)).toMul.val =
      (Units.map (ι.map f).hom.toMonoidHom).comp
        (ι.tateFunctorAdditiveUnitsEquiv c χ).toMul.val := by
  refine MonoidHom.ext fun q ↦ ?_
  rw [tateFunctorAdditiveUnitsEquiv_apply_val, MonoidHom.comp_apply,
    tateFunctorAdditiveUnitsEquiv_apply_val, Functor.tateFunctor_map_apply_val]
  calc
    (AddMonoidHom.toMultiplicativeLeft (β := (ι.obj d)ˣ)
        (((ι ⋙ CommRingCat.additiveUnits).map f).hom.comp χ.val)) q
      = _root_.Additive.toMul (α := (ι.obj d)ˣ)
          ((((ι ⋙ CommRingCat.additiveUnits).map f).hom.comp χ.val) (Multiplicative.toAdd q)) :=
        AddMonoidHom.toMultiplicativeLeft_apply_apply (β := (ι.obj d)ˣ) _ q
    _ = _root_.Additive.toMul (α := (ι.obj d)ˣ)
          ((CommRingCat.additiveUnits.map (ι.map f)).hom (χ.val (Multiplicative.toAdd q))) := by
        rw [Functor.comp_map, AddMonoidHom.comp_apply]
    _ = Units.map (ι.map f).hom.toMonoidHom
          (_root_.Additive.toMul (α := (ι.obj c)ˣ) (χ.val (Multiplicative.toAdd q))) :=
        CommRingCat.additiveUnits_map_apply (ι.map f) (χ.val (Multiplicative.toAdd q))
    _ = Units.map (ι.map f).hom.toMonoidHom
          (AddMonoidHom.toMultiplicativeLeft (β := (ι.obj c)ˣ) χ.val q) :=
        congrArg _ (AddMonoidHom.toMultiplicativeLeft_apply_apply (β := (ι.obj c)ˣ) χ.val q).symm

/-- The Tate short complex `0 → G.tateFunctor → G.homRatFunctor → G → 0`, with the second map
given by evaluation at `1 : ℚ`. -/
def tateShortComplex (G : C ⥤ AddCommGrpCat.{w}) :
    ShortComplex (C ⥤ AddCommGrpCat.{w}) where
  X₁ := G.tateFunctor
  X₂ := G.homRatFunctor
  X₃ := G
  f :=
    { app c :=
        AddCommGrpCat.ofHom (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ G.obj c) →+ G.obj c).ker.subtype
      naturality _ _ _ := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ rfl }
  g := G.evalRatNatTrans 1
  zero := by
    ext c χ
    exact AddMonoidHom.mem_ker.mp χ.property

@[simp]
theorem tateShortComplex_X₁ (G : C ⥤ AddCommGrpCat.{w}) :
    G.tateShortComplex.X₁ = G.tateFunctor :=
  (rfl)

@[simp]
theorem tateShortComplex_X₂ (G : C ⥤ AddCommGrpCat.{w}) :
    G.tateShortComplex.X₂ = G.homRatFunctor :=
  (rfl)

@[simp]
theorem tateShortComplex_X₃ (G : C ⥤ AddCommGrpCat.{w}) :
    G.tateShortComplex.X₃ = G :=
  (rfl)

@[simp]
theorem tateShortComplex_f_app (G : C ⥤ AddCommGrpCat.{w}) (c : C) :
    G.tateShortComplex.f.app c =
      eqToHom (congrArg (fun F ↦ F.obj c) (tateShortComplex_X₁ G)) ≫
        AddCommGrpCat.ofHom
          (AddMonoidHom.eval (1 : ℚ) : (ℚ →+ G.obj c) →+ G.obj c).ker.subtype ≫
        eqToHom (congrArg (fun F ↦ F.obj c) (tateShortComplex_X₂ G)).symm :=
  (rfl)

@[simp]
theorem tateShortComplex_g (G : C ⥤ AddCommGrpCat.{w}) :
    G.tateShortComplex.g =
      eqToHom (tateShortComplex_X₂ G) ≫ G.evalRatNatTrans 1 ≫
        eqToHom (tateShortComplex_X₃ G).symm :=
  (rfl)

/-- `G.tateFunctor` is unconditionally the kernel of
`G.evalRatNatTrans 1 : G.homRatFunctor ⟶ G`. -/
noncomputable def tateShortComplexIsLimitKernelFork (G : C ⥤ AddCommGrpCat.{w}) :
    Limits.IsLimit (Limits.KernelFork.ofι G.tateShortComplex.f G.tateShortComplex.zero) :=
  Limits.evaluationJointlyReflectsLimits _ fun c ↦
    (Limits.KernelFork.isLimitMapConeEquiv _ _).symm <|
      Limits.IsLimit.ofIsoLimit (AddCommGrpCat.kernelIsLimit ((G.evalRatNatTrans 1).app c))
        (Limits.Fork.ext (Iso.refl _) (by ext; rfl))

/-- Every Tate module functor has flat values over `ℤ`, because `ℚ →+ G.obj c` is a
`ℚ`-vector space and hence torsion-free over `ℤ`. -/
instance tateFunctor_hasFlatValues (G : C ⥤ AddCommGrpCat.{w}) :
    G.tateFunctor.HasFlatValues where
  flat c := by
    let : Module ℚᵐᵒᵖ (ℚ →+ G.obj c) := AddMonoidHom.instDomMulActModule
    have : HasUniqueDiv (ℚ →+ G.obj c) := HasUniqueDiv.of_isTorsionFree ℚᵐᵒᵖ (ℚ →+ G.obj c)
    let φ : (ℚ →+ G.obj c) →+ G.obj c := AddMonoidHom.eval 1
    exact inferInstanceAs (Module.Flat ℤ φ.ker)

/-- Evaluating an element `χ` of `G.tateFunctor.obj c` at `(n : ℚ)⁻¹` produces an
`n`-torsion element of `G.obj c`. -/
@[simp]
theorem tateFunctor_apply_inv_nsmul (G : C ⥤ AddCommGrpCat.{w}) {c : C}
    (χ : G.tateFunctor.obj c) (n : ℕ) :
    n • χ.val (n : ℚ)⁻¹ = 0 :=
  TauCeti.nsmul_apply_inv_natCast_eq_zero (AddMonoidHom.mem_ker.mp χ.property) n

/-- The Tate short complex `0 → G.tateFunctor → G.homRatFunctor → G → 0` is short exact
if and only if every value `G.obj c` is `ℕ`-divisible. -/
theorem tateShortComplex_shortExact_iff (G : C ⥤ AddCommGrpCat.{w}) :
    G.tateShortComplex.ShortExact ↔
      ∀ (c : C) (n : ℕ), n ≠ 0 → Function.Surjective fun x : G.obj c ↦ n • x := by
  constructor
  · intro hS c n hn x
    have : Epi (G.evalRatNatTrans 1) := hS.epi_g
    have hsurj : Function.Surjective ((G.evalRatNatTrans 1).app c) :=
      (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
    have hmul : ∀ z : Multiplicative (G.obj c),
        ∃ r : Multiplicative ℚ →* Multiplicative (G.obj c), r (Multiplicative.ofAdd 1) = z := by
      intro z
      obtain ⟨(χ : ℚ →+ G.obj c), hχ⟩ := hsurj z.toAdd
      rw [evalRatNatTrans_app] at hχ
      exact ⟨χ.toMultiplicative, congrArg Multiplicative.ofAdd hχ⟩
    obtain ⟨y, hy⟩ :=
      (TauCeti.forall_exists_monoidHom_rat_apply_ofAdd_one_iff.mp hmul n hn)
        (Multiplicative.ofAdd x)
    exact ⟨y.toAdd, congrArg Multiplicative.toAdd hy⟩
  · intro hdiv
    refine ShortComplex.shortExact_of_forall_function_exact
      (fun _ ↦ Subtype.val_injective)
      (fun _ χ ↦ ⟨fun h ↦ ⟨⟨χ, h⟩, rfl⟩, by rintro ⟨⟨_, h⟩, rfl⟩; exact h⟩)
      (fun c x ↦ ?_)
    have hmul : ∀ n : ℕ, n ≠ 0 →
        Function.Surjective fun z : Multiplicative (G.obj c) ↦ z ^ n := fun n hn z ↦ by
      obtain ⟨y, hy⟩ := hdiv c n hn z.toAdd
      exact ⟨Multiplicative.ofAdd y, congrArg Multiplicative.ofAdd hy⟩
    obtain ⟨r, hr⟩ :=
      (TauCeti.forall_exists_monoidHom_rat_apply_ofAdd_one_iff.mpr hmul) (Multiplicative.ofAdd x)
    exact ⟨r.toAdditiveLeft, congrArg Multiplicative.toAdd hr⟩

/-- **Tate short exact sequence for `ℕ`-divisible functors.** If every `G.obj c` is `ℕ`-divisible,
then `0 → 𝕋(G) → Hom(ℚ, G) → G → 0` is short exact. -/
theorem tateShortComplex_shortExact_of_isDivisibleBy (G : C ⥤ AddCommGrpCat.{w})
    [∀ c, IsDivisibleBy (G.obj c) ℕ] :
    G.tateShortComplex.ShortExact :=
  (tateShortComplex_shortExact_iff G).mpr fun _ _ hn x ↦ IsDivisibleBy.exists_div x hn

variable {C' : Type*} [Category* C']

/-- If `G.obj (φ.obj c)` is `ℕ`-divisible, then so is `(φ ⋙ G).obj c`. -/
instance instIsDivisibleByNatCompObj (φ : C' ⥤ C) (G : C ⥤ AddCommGrpCat.{w}) (c : C')
    [h : IsDivisibleBy (G.obj (φ.obj c)) ℕ] : IsDivisibleBy ((φ ⋙ G).obj c) ℕ :=
  h

/-- **Kummer sequence for functors to absolutely integrally closed rings.** For any functor
`g : C ⥤ CommRingCat.{w}` taking values in absolutely integrally closed rings, the sequence
`0 → 𝕋 → Hom(ℚ, G_m) → G_m → 0` is short exact. -/
theorem kummerShortComplex_shortExact (g : C ⥤ CommRingCat.{w})
    [∀ c, TauCeti.IsAbsolutelyIntegrallyClosed (g.obj c)] :
    (g ⋙ CommRingCat.additiveUnits).tateShortComplex.ShortExact :=
  tateShortComplex_shortExact_of_isDivisibleBy _

/-- Composing `G.tateFunctor` on the left with `φ` equals `(φ ⋙ G).tateFunctor`. -/
@[simp]
theorem comp_tateFunctor (φ : C' ⥤ C)
    (G : C ⥤ AddCommGrpCat.{w}) :
    φ ⋙ G.tateFunctor = (φ ⋙ G).tateFunctor :=
  rfl

/-- Composing `G.homRatFunctor` on the left with `φ` equals `(φ ⋙ G).homRatFunctor`. -/
@[simp]
theorem comp_homRatFunctor (φ : C' ⥤ C)
    (G : C ⥤ AddCommGrpCat.{w}) :
    φ ⋙ G.homRatFunctor = (φ ⋙ G).homRatFunctor :=
  rfl

/-- Whiskering `G.evalRatNatTrans q` on the left by `φ` equals `(φ ⋙ G).evalRatNatTrans q`. -/
@[simp]
theorem whiskerLeft_evalRatNatTrans (φ : C' ⥤ C)
    (G : C ⥤ AddCommGrpCat.{w}) (q : ℚ) :
    Functor.whiskerLeft φ (G.evalRatNatTrans q) = (φ ⋙ G).evalRatNatTrans q :=
  NatTrans.ext <| funext fun _ ↦ rfl

/-- Applying `whiskeringLeft.obj φ` to `G.tateShortComplex` gives `(φ ⋙ G).tateShortComplex`.
Not `@[simp]`: `simp` first rewrites the left side by `Functor.mapShortComplex_obj`. -/
theorem mapShortComplex_whiskeringLeft_tateShortComplex (φ : C' ⥤ C) (G : C ⥤ AddCommGrpCat.{w}) :
    (((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ).mapShortComplex).obj
        G.tateShortComplex =
      (φ ⋙ G).tateShortComplex := by
  rfl

section TateExtClass

open CategoryTheory.Abelian

/-- The Tate extension class `k ∈ Ext¹(G, 𝕋(G))` of the Tate short exact sequence
`0 → 𝕋(G) → Hom(ℚ, G) → G → 0` for a functor `G : C ⥤ AddCommGrpCat` taking values in
`ℕ`-divisible abelian groups. -/
noncomputable def tateExtClass (G : C ⥤ AddCommGrpCat.{w})
    [∀ c, IsDivisibleBy (G.obj c) ℕ] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    Ext.{t} G G.tateFunctor 1 :=
  (Ext.mk₀ (eqToHom (tateShortComplex_X₃ G).symm)).comp
    ((tateShortComplex_shortExact_of_isDivisibleBy G).extClass.comp
      (Ext.mk₀ (eqToHom (tateShortComplex_X₁ G)))
      (add_zero 1))
    (zero_add 1)

/-- Defining equation of `CategoryTheory.Functor.tateExtClass`. -/
theorem tateExtClass_def (G : C ⥤ AddCommGrpCat.{w})
    [∀ c, IsDivisibleBy (G.obj c) ℕ] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    tateExtClass.{t} G =
      (Ext.mk₀ (eqToHom (tateShortComplex_X₃ G).symm)).comp
        ((tateShortComplex_shortExact_of_isDivisibleBy G).extClass.comp
          (Ext.mk₀ (eqToHom (tateShortComplex_X₁ G)))
          (add_zero 1))
        (zero_add 1) := by
  unfold tateExtClass; rfl

/-- `CategoryTheory.Functor.tateExtClass` is independent of the choice of `IsDivisibleBy`
instances. -/
theorem tateExtClass_congr_divisibleBy (G : C ⥤ AddCommGrpCat.{w})
    (h₁ h₂ : ∀ c, IsDivisibleBy (G.obj c) ℕ) [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] :
    @tateExtClass.{t} _ _ G h₁ _ = @tateExtClass.{t} _ _ G h₂ _ := by
  rfl

/-- Restricting `Functor.tateExtClass G` along `φ : C' ⥤ C` yields
`Functor.tateExtClass (φ ⋙ G)`. -/
theorem mapExactFunctor_tateExtClass_whiskeringLeft (φ : C' ⥤ C) (G : C ⥤ AddCommGrpCat.{w})
    [∀ c, IsDivisibleBy (G.obj c) ℕ] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] :
    (tateExtClass.{t} G).mapExactFunctor
        ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) =
      tateExtClass.{t'} (φ ⋙ G) := by
  let W := (Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ
  let G' := φ ⋙ G
  have hS : W.mapShortComplex.obj G.tateShortComplex = G'.tateShortComplex :=
    mapShortComplex_whiskeringLeft_tateShortComplex φ G
  have hse : G.tateShortComplex.ShortExact := tateShortComplex_shortExact_of_isDivisibleBy G
  have hse' : G'.tateShortComplex.ShortExact := tateShortComplex_shortExact_of_isDivisibleBy G'
  have hnat := (hse.map_of_exact W).extClass_naturality hse' (eqToHom hS)
  have h₁ : (Ext.mk₀ (eqToHom hS).τ₁).comp
      (Ext.mk₀ (eqToHom ((tateShortComplex_X₁ G').trans
        (comp_tateFunctor φ G).symm))) (zero_add 0) =
      Ext.mk₀ (W.map (eqToHom (tateShortComplex_X₁ G))) := by
    rw [Ext.mk₀_comp_mk₀, ShortComplex.eqToHom_τ₁, eqToHom_trans, eqToHom_map]
  have h₃ : (Ext.mk₀ (W.map (eqToHom (tateShortComplex_X₃ G).symm))).comp
      (Ext.mk₀ (eqToHom hS).τ₃) (zero_add 0) =
      Ext.mk₀ (eqToHom (tateShortComplex_X₃ G').symm) := by
    simp [eqToHom_map]
  simp only [tateExtClass_def, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_extClass]
  rw [← h₁, ← Ext.comp_assoc_of_second_deg_zero, hnat,
    Ext.comp_assoc_of_first_deg_zero, ← Ext.comp_assoc_of_first_deg_zero, h₃]
  -- `G'.tateFunctor` is definitionally `W.obj G.tateFunctor` (`comp_tateFunctor`).
  rfl

end TateExtClass

end CategoryTheory.Functor
