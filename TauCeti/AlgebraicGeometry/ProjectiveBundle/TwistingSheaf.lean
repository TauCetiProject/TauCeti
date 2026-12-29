/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Power
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Ample
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject

/-!
# The integer twists of a projective bundle

For a quasi-coherent module `E` on a scheme `S`, the projective bundle `P(E) = Proj_S (Sym E)`
carries twisting sheaves `𝒪(m)` for every `m ∈ ℤ`
(`TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.twistingSheaf`). Since `Sym E` is
generated in degree one, they are invertible, and this file provides the comparisons that make them
the integer powers of `𝒪(1)`:

* `𝒪(0) ≅ 𝒪`, from the identification of `𝒪(0)` with the structure sheaf on every relative `Proj`;
* `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)`, by multiplication of sections, which is an isomorphism because the
  standard opens of the sections of `E` cover every chart of `P(E)`;
* `𝒪(1)^{⊗ n} ≅ 𝒪(n)` for every `n ∈ ℤ`, built from the first two.

No finiteness or flatness hypothesis on `E` is needed. In particular `𝒪(1) ⊗ 𝒪(-1) ≅ 𝒪`, and in the
group of line-bundle classes of `P(E)` the class of `𝒪(m)` is the `m`-th power of the class of
`𝒪(1)`.

## Main definitions

In the namespace `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle`:

* `unitIsoTwistingSheafZero S E`: the isomorphism `𝒪 ≅ 𝒪(0)` on `P(E)`, the one of the relative
  `Proj` of `Sym E` (`unitIsoTwistingSheafZero_def`).
* `twistingSheafTensorProductIso S E m n`: the isomorphism `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)` on `P(E)`,
  given by multiplication of sections (`twistingSheafTensorProductIso_hom_tmul`).
* `twistingSheafTensorObjIso S E m n`: the same isomorphism in the monoidal category of line
  bundles on `P(E)`.
* `tensorUnitIsoTwistingSheafZero S E`: the isomorphism `𝒪 ≅ 𝒪(0)` in the monoidal category of line
  bundles on `P(E)`.
* `tensorZPowTwistingSheafIso S E n`: the isomorphism `𝒪(1)^{⊗ n} ≅ 𝒪(n)` for every `n ∈ ℤ`,
  compatible with multiplication by `𝒪(1)`.
* `twistingSheafObjTensorIso S E h` and `tensorPowTwistingSheafIso S E m n`: the isomorphisms
  `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(k)` for `m + n = k` and `𝒪(m)ⁿ ≅ 𝒪(n * m)` of the underlying `𝒪`-modules.
* `tensorTwistingSheafIso S E F h`: the isomorphism `(F ⊗ 𝒪(m)) ⊗ 𝒪(n) ≅ F ⊗ 𝒪(k)` for
  `m + n = k`, natural in the module `F`.
* `tensorRightTwistingSheafZeroIso S E`: the isomorphism between `- ⊗ 𝒪(0)` and the identity
  functor.
* `tensorTwistingSheafAdjunction S E h`: for `m + n = 0`, the adjunction between `- ⊗ 𝒪(m)` and
  `- ⊗ 𝒪(n)`, whose unit and counit are isomorphisms.
* `pullbackTwistAdjunction S E n`: the adjunction between `π^*(-) ⊗ 𝒪(-n)` and `π_*(- ⊗ 𝒪(n))`, for
  the projection `π : P(E) ⟶ S`.

When the projection `P(E) ⟶ S` is quasi-compact, for instance when `E` is of finite type, the
positive twists `𝒪(n)` are relatively ample for it.

## Main results

* `twistingSheafTensorObjIso_right_unitality`: tensoring `𝒪 ≅ 𝒪(0)` with `𝒪(m)` on the left and
  then multiplying, `𝒪(m) ⊗ 𝒪 ≅ 𝒪(m) ⊗ 𝒪(0) ≅ 𝒪(m)`, is the right unitor.
* `isFiniteLocallyFree_pullback_tensor_twistingSheaf`: for a vector bundle `V` on `S`, the twists
  `π^* V ⊗ 𝒪(n)` are vector bundles.
* `lineBundleClass_twistingSheaf_eq_zpow`: the class of `𝒪(m)` is the `m`-th power of the class of
  `𝒪(1)`.
* `isRelativelyAmple_twistingSheaf`: if the projection `P(E) ⟶ S` is quasi-compact and `n > 0`, the
  twist `𝒪(n)` is relatively ample for it.
* `AlgebraicGeometry.Scheme.isRelativelyAmple_pullback_twistingSheaf`: if `Y` is affine over `P(E)`
  and quasi-compact over `S`, and `n > 0`, the pullback of `𝒪(n)` to `Y` is relatively ample over
  `S`.

## References

* [The Stacks Project, Section 27.21, Projective bundles](https://stacks.math.columbia.edu/tag/01OA)
* [The Stacks Project, Lemma 27.16.11](https://stacks.math.columbia.edu/tag/01O4)
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TensorProduct

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles

open _root_.AlgebraicGeometry

universe u

variable (S : Scheme.{u}) (E : S.Modules) [E.IsQuasicoherent]

namespace projectiveBundle

/-- **The twisting sheaf `𝒪(0)` of a projective bundle is the structure sheaf.** -/
def unitIsoTwistingSheafZero :
    SheafOfModules.unit (projectiveBundle S E).ringCatSheaf ≅ (twistingSheaf S E 0).obj :=
  ((gradedSymmetricAlgebra S).obj ⟨E, inferInstance⟩).obj.relativeProjUnitIsoTwistingSheafZero

/-- The isomorphism `𝒪 ≅ 𝒪(0)` on `P(E)` is the isomorphism `𝒪 ≅ 𝒪(0)` of the relative `Proj` of
`Sym E`, described in the charts by
`CategoryTheory.CommMon.π_app_relativeProjUnitIsoTwistingSheafZero_hom_app`. -/
theorem unitIsoTwistingSheafZero_def :
    unitIsoTwistingSheafZero S E =
      CommMon.relativeProjUnitIsoTwistingSheafZero
        ((gradedSymmetricAlgebra S).obj ⟨E, inferInstance⟩).obj :=
  (rfl)

/-- **Multiplication identifies `𝒪(m) ⊗ 𝒪(n)` with `𝒪(m + n)` on a projective bundle.** -/
@[stacks 01O4 "for projective bundles"]
def twistingSheafTensorProductIso (m n : ℤ) :
    TauCeti.SheafOfModules.tensorProduct (projectiveBundle S E).sheaf (twistingSheaf S E m).obj
      (twistingSheaf S E n).obj ≅ (twistingSheaf S E (m + n)).obj :=
  CommMon.relativeProjTwistingSheafTensorProductIso _ m n (iSup_basicOpen_symAlg_eq_top S E)

/-- On a pure tensor `s ⊗ t` of sections over `W`, sent into `𝒪(m) ⊗ 𝒪(n)` by the unit of
sheafification, the isomorphism `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)` is multiplication of sections. -/
theorem twistingSheafTensorProductIso_hom_tmul (m n : ℤ) (W : (projectiveBundle S E).Opens)
    (s : Γ((twistingSheaf S E m).obj, W)) (t : Γ((twistingSheaf S E n).obj, W)) :
    Scheme.Modules.Hom.app
      ((TauCeti.SheafOfModules.tensorProductIso (projectiveBundle S E).sheaf
        (twistingSheaf S E m).obj (twistingSheaf S E n).obj).inv ≫
          (twistingSheafTensorProductIso S E m n).hom) W
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (projectiveBundle S E).ringCatSheaf.obj)).unit.app
        (PresheafOfModulesOfCommRing.Monoidal.tensorObj
          (R := (projectiveBundle S E).sheaf.obj)
          (twistingSheaf S E m).obj.val (twistingSheaf S E n).obj.val)).app (op W) (s ⊗ₜ t)) =
      ((gradedSymmetricAlgebra S).obj ⟨E, inferInstance⟩).obj.relativeProjTwistingSheafMul W m n
        s t :=
  CommMon.relativeProjTwistingSheafTensorProductIso_hom_tmul _ m n _ W s t

open MonoidalCategory in
/-- **`𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)` in the monoidal category of line bundles on `P(E)`**: the
isomorphism `twistingSheafTensorProductIso`, read through the identification of the monoidal tensor
product with the sheafified one. -/
def twistingSheafTensorObjIso (m n : ℤ) :
    twistingSheaf S E m ⊗ twistingSheaf S E n ≅ twistingSheaf S E (m + n) :=
  (symAlg S E).relativeProjTwistingSheafTensorObjIso (iSup_basicOpen_symAlg_eq_top S E) m n

/-- On underlying sheaves, `twistingSheafTensorObjIso` is `twistingSheafTensorProductIso`, composed
with the comparison of the monoidal and the sheafified tensor products. -/
theorem twistingSheafTensorObjIso_hom_hom (m n : ℤ) :
    (twistingSheafTensorObjIso S E m n).hom.hom =
      ((twistingSheaf S E m).obj.tensorUnderlyingIso (twistingSheaf S E n).obj).hom ≫
        (TauCeti.SheafOfModules.tensorProductIso (projectiveBundle S E).sheaf _ _).inv ≫
          (twistingSheafTensorProductIso S E m n).hom :=
  (symAlg S E).relativeProjTwistingSheafTensorObjIso_hom_hom _ m n

-- not a simp lemma: `ObjectProperty.tensorObj_obj` rewrites the source sheaf in its left-hand side
/-- On the tensor `s ⊗ t` of sections over `W`, the isomorphism `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)` is
multiplication of sections. -/
theorem twistingSheafTensorObjIso_hom_hom_app_tmulRight (m n : ℤ)
    (W : (projectiveBundle S E).Opens) (s : Γ((twistingSheaf S E m).obj, W))
    (t : Γ((twistingSheaf S E n).obj, W)) :
    (twistingSheafTensorObjIso S E m n).hom.hom.app W
        (Scheme.Modules.tmulRight (twistingSheaf S E m).obj t s) =
      ((gradedSymmetricAlgebra S).obj ⟨E, inferInstance⟩).obj.relativeProjTwistingSheafMul W m n
        s t :=
  (symAlg S E).relativeProjTwistingSheafTensorObjIso_hom_hom_app_tmulRight _ m n W s t

open MonoidalCategory in
/-- The isomorphism `𝒪 ≅ 𝒪(0)` on `P(E)`, from the monoidal unit of the category of line
bundles. -/
def tensorUnitIsoTwistingSheafZero :
    𝟙_ (InvertibleSheaf (projectiveBundle S E)) ≅ twistingSheaf S E 0 :=
  (symAlg S E).relativeProjTensorUnitIsoTwistingSheafZero

/-- On underlying sheaves, `tensorUnitIsoTwistingSheafZero` is `unitIsoTwistingSheafZero`. -/
@[simp]
theorem tensorUnitIsoTwistingSheafZero_hom_hom :
    (tensorUnitIsoTwistingSheafZero S E).hom.hom = (unitIsoTwistingSheafZero S E).hom :=
  (symAlg S E).relativeProjTensorUnitIsoTwistingSheafZero_hom_hom

open MonoidalCategory in
/-- The section `1` of `𝒪(0)` is a unit for multiplication on the right: multiplying `𝒪(m)` by it
is the right unitor. -/
theorem twistingSheafTensorObjIso_right_unitality (m : ℤ) :
    twistingSheaf S E m ◁ (tensorUnitIsoTwistingSheafZero S E).hom ≫
        (twistingSheafTensorObjIso S E m 0).hom ≫
          eqToHom (congrArg (twistingSheaf S E) (add_zero m)) =
      (ρ_ (twistingSheaf S E m)).hom :=
  CommMon.relativeProjTwistingSheafTensorObjIso_right_unitality (symAlg S E) _ m

open MonoidalCategory in
/-- **`𝒪(1)^{⊗ n} ≅ 𝒪(n)` on a projective bundle, for every `n ∈ ℤ`.** The isomorphism at `n = 0` is
`𝒪 ≅ 𝒪(0)`, and multiplication `𝒪(1) ⊗ 𝒪(n) ≅ 𝒪(n + 1)` relates the isomorphisms at `n` and
`n + 1`. For negative `n`, the source is a tensor power of the dual of `𝒪(1)`. -/
def tensorZPowTwistingSheafIso (n : ℤ) :
    (twistingSheaf S E 1).tensorZPow n ≅ twistingSheaf S E n :=
  (symAlg S E).relativeProjTensorZPowTwistingSheafIso (iSup_basicOpen_symAlg_eq_top S E) n

/-- `𝒪(1)^{⊗ 0} ≅ 𝒪(0)` is the identification of the monoidal unit with `𝒪(0)`. -/
@[simp]
theorem tensorZPowTwistingSheafIso_zero :
    tensorZPowTwistingSheafIso S E 0 = tensorUnitIsoTwistingSheafZero S E :=
  (symAlg S E).relativeProjTensorZPowTwistingSheafIso_zero _

open MonoidalCategory in
/-- The isomorphisms `𝒪(1)^{⊗ n} ≅ 𝒪(n)` turn the multiplication by `𝒪(1)` of tensor powers into
the multiplication `𝒪(1) ⊗ 𝒪(n) ≅ 𝒪(1 + n)`, for every `n ∈ ℤ`. -/
theorem tensorZPowSuccIso_trans_tensorZPowTwistingSheafIso (n : ℤ) :
    (twistingSheaf S E 1).tensorZPowSuccIso n ≪≫ tensorZPowTwistingSheafIso S E (n + 1) =
      whiskerLeftIso (twistingSheaf S E 1) (tensorZPowTwistingSheafIso S E n) ≪≫
        twistingSheafTensorObjIso S E 1 n ≪≫
          eqToIso (congrArg (twistingSheaf S E) (add_comm 1 n)) :=
  (symAlg S E).tensorZPowSuccIso_trans_relativeProjTensorZPowTwistingSheafIso _ n

open MonoidalCategory in
/-- `𝒪(1)^{⊗ 1} ≅ 𝒪(1)` is the right unitor of `𝒪(1)`. -/
@[simp]
theorem tensorZPowTwistingSheafIso_one :
    tensorZPowTwistingSheafIso S E 1 = ρ_ (twistingSheaf S E 1) :=
  (symAlg S E).relativeProjTensorZPowTwistingSheafIso_one _

open MonoidalCategory in
/-- The isomorphism `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(k)` of `𝒪`-modules for `m + n = k`: the isomorphism underlying
`twistingSheafTensorObjIso`, with the degree of the target up to equality. -/
def twistingSheafObjTensorIso {m n k : ℤ} (h : m + n = k) :
    (twistingSheaf S E m).obj ⊗ (twistingSheaf S E n).obj ≅ (twistingSheaf S E k).obj :=
  (SheafOfModules.isInvertible (projectiveBundle S E)).ι.mapIso
    (twistingSheafTensorObjIso S E m n ≪≫ eqToIso (congrArg (twistingSheaf S E) h))

/-- In degree `m + n`, the isomorphism `twistingSheafObjTensorIso` is the one underlying
`twistingSheafTensorObjIso`. -/
@[simp]
theorem twistingSheafObjTensorIso_rfl_hom (m n : ℤ) :
    (twistingSheafObjTensorIso S E (rfl : m + n = m + n)).hom =
      (twistingSheafTensorObjIso S E m n).hom.hom := by
  simp [twistingSheafObjTensorIso]

open MonoidalCategory in
/-- Twisting a module `F` on `P(E)` by `𝒪(m)` and then by `𝒪(n)` is twisting it by `𝒪(k)`, for
`m + n = k`. -/
def tensorTwistingSheafIso (F : (projectiveBundle S E).Modules) {m n k : ℤ} (h : m + n = k) :
    (F ⊗ (twistingSheaf S E m).obj) ⊗ (twistingSheaf S E n).obj ≅ F ⊗ (twistingSheaf S E k).obj :=
  α_ _ _ _ ≪≫ whiskerLeftIso F (twistingSheafObjTensorIso S E h)

open MonoidalCategory in
/-- Twisting by `𝒪(0)` is isomorphic to the identity functor. -/
def tensorRightTwistingSheafZeroIso :
    tensorRight (twistingSheaf S E 0).obj ≅ 𝟭 (projectiveBundle S E).Modules :=
  (tensoringRight _).mapIso ((SheafOfModules.isInvertible (projectiveBundle S E)).ι.mapIso
    (tensorUnitIsoTwistingSheafZero S E)).symm ≪≫ rightUnitorNatIso _

open MonoidalCategory in
@[simp]
theorem tensorRightTwistingSheafZeroIso_hom_app (F : (projectiveBundle S E).Modules) :
    (tensorRightTwistingSheafZeroIso S E).hom.app F =
      F ◁ (tensorUnitIsoTwistingSheafZero S E).inv.hom ≫ (ρ_ F).hom :=
  (rfl)

open MonoidalCategory in
@[simp]
theorem tensorRightTwistingSheafZeroIso_inv_app (F : (projectiveBundle S E).Modules) :
    (tensorRightTwistingSheafZeroIso S E).inv.app F =
      (ρ_ F).inv ≫ F ◁ (tensorUnitIsoTwistingSheafZero S E).hom.hom :=
  (rfl)

open MonoidalCategory in
/-- `tensorTwistingSheafIso` is the associator followed by `F ⊗ (𝒪(m) ⊗ 𝒪(n)) ≅ F ⊗ 𝒪(k)`. -/
theorem tensorTwistingSheafIso_hom (F : (projectiveBundle S E).Modules) {m n k : ℤ}
    (h : m + n = k) :
    (tensorTwistingSheafIso S E F h).hom =
      (α_ _ _ _).hom ≫ F ◁ (twistingSheafObjTensorIso S E h).hom :=
  (rfl)

open MonoidalCategory in
/-- The inverse of `tensorTwistingSheafIso` is `F ⊗ 𝒪(k) ≅ F ⊗ (𝒪(m) ⊗ 𝒪(n))` followed by the
inverse associator. -/
theorem tensorTwistingSheafIso_inv (F : (projectiveBundle S E).Modules) {m n k : ℤ}
    (h : m + n = k) :
    (tensorTwistingSheafIso S E F h).inv =
      F ◁ (twistingSheafObjTensorIso S E h).inv ≫ (α_ _ _ _).inv :=
  (rfl)

open MonoidalCategory in
/-- The isomorphism `(F ⊗ 𝒪(m)) ⊗ 𝒪(n) ≅ F ⊗ 𝒪(k)` is natural in `F`. -/
@[reassoc]
theorem tensorTwistingSheafIso_hom_naturality {F G : (projectiveBundle S E).Modules} (f : F ⟶ G)
    {m n k : ℤ} (h : m + n = k) :
    f ▷ (twistingSheaf S E m).obj ▷ (twistingSheaf S E n).obj ≫
        (tensorTwistingSheafIso S E G h).hom =
      (tensorTwistingSheafIso S E F h).hom ≫ f ▷ (twistingSheaf S E k).obj := by
  simp [tensorTwistingSheafIso_hom, whisker_exchange]

open MonoidalCategory in
/-- The isomorphism `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪` for `m + n = 0`. -/
private def twistingSheafObjTensorUnitIso {m n : ℤ} (h : m + n = 0) :
    (twistingSheaf S E m).obj ⊗ (twistingSheaf S E n).obj ≅ 𝟙_ (projectiveBundle S E).Modules :=
  twistingSheafObjTensorIso S E h ≪≫
    ((SheafOfModules.isInvertible _).ι.mapIso (tensorUnitIsoTwistingSheafZero S E)).symm

open MonoidalCategory in
/-- For `m + n = 0`, twisting by `𝒪(m)` is left adjoint to twisting by `𝒪(n)`. The counit is the
isomorphism `(F ⊗ 𝒪(n)) ⊗ 𝒪(m) ≅ F` (`tensorTwistingSheafAdjunction_counit_app`). The unit is an
isomorphism as well, by `CategoryTheory.Adjunction.instIsIsoFunctorUnitOfIsEquivalence`, since
tensoring with an invertible sheaf is an equivalence of categories. -/
def tensorTwistingSheafAdjunction {m n : ℤ} (h : m + n = 0) :
    tensorRight (twistingSheaf S E m).obj ⊣ tensorRight (twistingSheaf S E n).obj :=
  (tensorRightEquivalenceOfIso (twistingSheafObjTensorUnitIso S E h)
    (twistingSheafObjTensorUnitIso S E (add_comm n m ▸ h))).toAdjunction

/-- The counit of `tensorTwistingSheafAdjunction` is `(F ⊗ 𝒪(n)) ⊗ 𝒪(m) ≅ F ⊗ 𝒪(0) ≅ F`. -/
@[reassoc (attr := simp)]
theorem tensorTwistingSheafAdjunction_counit_app {m n : ℤ} (h : m + n = 0)
    (F : (projectiveBundle S E).Modules) :
    (tensorTwistingSheafAdjunction S E h).counit.app F =
      (tensorTwistingSheafIso S E F (add_comm n m ▸ h)).hom ≫
        (tensorRightTwistingSheafZeroIso S E).hom.app F := by
  simp [tensorTwistingSheafAdjunction, tensorTwistingSheafIso_hom, twistingSheafObjTensorUnitIso]

open MonoidalCategory in
/-- The unit `F ⟶ (F ⊗ 𝒪(m)) ⊗ 𝒪(n)` of `tensorTwistingSheafAdjunction`, twisted by `𝒪(m)`, is the
inverse of `((F ⊗ 𝒪(m)) ⊗ 𝒪(n)) ⊗ 𝒪(m) ≅ (F ⊗ 𝒪(m)) ⊗ 𝒪(0) ≅ F ⊗ 𝒪(m)`. This determines the unit, as
twisting is faithful. -/
@[reassoc]
theorem tensorTwistingSheafAdjunction_unit_app_whiskerRight {m n : ℤ} (h : m + n = 0)
    (F : (projectiveBundle S E).Modules) :
    (tensorTwistingSheafAdjunction S E h).unit.app F ▷ (twistingSheaf S E m).obj ≫
        (tensorTwistingSheafIso S E (F ⊗ (twistingSheaf S E m).obj) (add_comm n m ▸ h)).hom ≫
          (tensorRightTwistingSheafZeroIso S E).hom.app (F ⊗ (twistingSheaf S E m).obj) =
      𝟙 (F ⊗ (twistingSheaf S E m).obj) := by
  rw [← tensorTwistingSheafAdjunction_counit_app S E h]
  exact (tensorTwistingSheafAdjunction S E h).left_triangle_components F

open MonoidalCategory in
/-- The functor `N ↦ π^* N ⊗ 𝒪(-n)` is left adjoint to `F ↦ π_*(F ⊗ 𝒪(n))`. -/
def pullbackTwistAdjunction (n : ℤ) :
    Scheme.Modules.pullback (projection S E) ⋙ tensorRight (twistingSheaf S E (-n)).obj ⊣
      tensorRight (twistingSheaf S E n).obj ⋙ Scheme.Modules.pushforward (projection S E) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (projection S E)).comp
    (tensorTwistingSheafAdjunction S E (neg_add_cancel n))

open MonoidalCategory in
/-- The unit `N ⟶ π_*((π^* N ⊗ 𝒪(-n)) ⊗ 𝒪(n))` is the unit `N ⟶ π_* π^* N`, up to an
isomorphism. -/
@[reassoc (attr := simp)]
theorem pullbackTwistAdjunction_unit_app (n : ℤ) (N : S.Modules) :
    (pullbackTwistAdjunction S E n).unit.app N =
      (Scheme.Modules.pullbackPushforwardAdjunction (projection S E)).unit.app N ≫
        (Scheme.Modules.pushforward (projection S E)).map
          ((tensorTwistingSheafAdjunction S E (neg_add_cancel n)).unit.app
            ((Scheme.Modules.pullback (projection S E)).obj N)) :=
  Adjunction.comp_unit_app _ _ N

open MonoidalCategory in
/-- The evaluation `π^* π_*(F ⊗ 𝒪(n)) ⊗ 𝒪(-n) ⟶ F` is the counit for `F ⊗ 𝒪(n)`, twisted by
`𝒪(-n)`, up to an isomorphism. -/
@[reassoc (attr := simp)]
theorem pullbackTwistAdjunction_counit_app (n : ℤ) (F : (projectiveBundle S E).Modules) :
    (pullbackTwistAdjunction S E n).counit.app F =
      (Scheme.Modules.pullbackPushforwardAdjunction (projection S E)).counit.app
        (F ⊗ (twistingSheaf S E n).obj) ▷ (twistingSheaf S E (-n)).obj ≫
          (tensorTwistingSheafAdjunction S E (neg_add_cancel n)).counit.app F :=
  Adjunction.comp_counit_app _ _ F

open MonoidalCategory in
/-- The tensor powers of a twisting sheaf: `𝒪(m)ⁿ ≅ 𝒪(n * m)` for `m ∈ ℤ` and `n ∈ ℕ`. -/
def tensorPowTwistingSheafIso (m : ℤ) : (n : ℕ) →
    (TauCeti.tensorPow (twistingSheaf S E m).obj n ≅ (twistingSheaf S E (n * m)).obj)
  | 0 => (SheafOfModules.isInvertible (projectiveBundle S E)).ι.mapIso
      (tensorUnitIsoTwistingSheafZero S E ≪≫
        eqToIso (congrArg (twistingSheaf S E) (by simp : (0 : ℤ) = (0 : ℕ) * m)))
  | n + 1 => whiskerLeftIso _ (tensorPowTwistingSheafIso m n) ≪≫
      twistingSheafObjTensorIso S E (by push_cast; ring)

/-- The isomorphism `𝒪(m)⁰ ≅ 𝒪(0 * m)` is the identification `𝒪 ≅ 𝒪(0)`. -/
@[simp]
theorem tensorPowTwistingSheafIso_zero (m : ℤ) :
    tensorPowTwistingSheafIso S E m 0 =
      (SheafOfModules.isInvertible (projectiveBundle S E)).ι.mapIso
        (tensorUnitIsoTwistingSheafZero S E ≪≫
          eqToIso (congrArg (twistingSheaf S E) (by simp : (0 : ℤ) = (0 : ℕ) * m))) :=
  (rfl)

open MonoidalCategory in
/-- The isomorphism `𝒪(m)ⁿ⁺¹ ≅ 𝒪((n + 1) * m)` is multiplication by `𝒪(m)` after
`𝒪(m)ⁿ ≅ 𝒪(n * m)`. -/
theorem tensorPowTwistingSheafIso_succ (m : ℤ) (n : ℕ) :
    tensorPowTwistingSheafIso S E m (n + 1) =
      whiskerLeftIso _ (tensorPowTwistingSheafIso S E m n) ≪≫
        twistingSheafObjTensorIso S E (by push_cast; ring) :=
  (rfl)

open MonoidalCategory in
/-- For a vector bundle `V` on `S`, the twists `π^* V ⊗ 𝒪(n)` are vector bundles. -/
theorem isFiniteLocallyFree_pullback_tensor_twistingSheaf (V : FiniteLocallyFreeSheaf S) (n : ℤ) :
    Scheme.Modules.isFiniteLocallyFree (projectiveBundle S E)
      ((Scheme.Modules.pullback (projection S E)).obj V.obj ⊗ (twistingSheaf S E n).obj) :=
  (Scheme.Modules.isFiniteLocallyFree (projectiveBundle S E)).prop_tensor
    (Scheme.Modules.isFiniteLocallyFree_pullback _ V.property)
    ((InvertibleSheaf.toFiniteLocallyFree _).obj (twistingSheaf S E n)).property

/-- **`𝒪(m) ≅ 𝒪(1)^{⊗ m}` on a projective bundle**: in the group of line-bundle classes of `P(E)`,
the class of `𝒪(m)` is the `m`-th power of the class of `𝒪(1)`, for every `m ∈ ℤ`. -/
theorem lineBundleClass_twistingSheaf_eq_zpow (m : ℤ) :
    LineBundleClass.mk (twistingSheaf S E m) = LineBundleClass.mk (twistingSheaf S E 1) ^ m :=
  CommMon.lineBundleClass_relativeProjTwistingSheaf_eq_zpow _
    (isGeneratedInDegreeOne_gradedSymmetricAlgebra ⟨E, inferInstance⟩) m

/-- **Positive twists on a scheme affine over a projective bundle are relatively ample.** If
`g : Y ⟶ P(E)` is an affine morphism, `Y` is quasi-compact over `S` and `n > 0`, the pullback to `Y`
of the twisting sheaf `𝒪(n)` of `P(E)` is relatively ample over `S`. The projective bundle itself
need not be quasi-compact over `S`. -/
theorem _root_.AlgebraicGeometry.Scheme.isRelativelyAmple_pullback_twistingSheaf {Y : Scheme.{u}}
    (g : Y ⟶ projectiveBundle S E) [IsAffineHom g] [QuasiCompact (g ≫ projection S E)]
    {n : ℤ} (hn : 0 < n) :
    (LineBundleClass.pullback g (LineBundleClass.mk (twistingSheaf S E n))).IsRelativelyAmple
      (g ≫ projection S E) :=
  -- The projection of `P(E)` is that of the relative `Proj` of `Sym E`.
  (@CommMon.isRelativelyAmple_pullback_relativeProjTwistingSheaf_iff_of_iSup_eq_top _ _ _
    (iSup_basicOpen_symAlg_eq_top S E) _ g ‹IsAffineHom g› _ hn).mpr
    ‹QuasiCompact (g ≫ projection S E)›

/-- **The positive twists of a projective bundle quasi-compact over the base are relatively
ample.** If the projection `P(E) ⟶ S` is quasi-compact, for instance if `E` is of finite type, and
`n > 0`, the twisting sheaf `𝒪(n)` of `P(E)` is relatively ample for this projection. -/
theorem isRelativelyAmple_twistingSheaf [QuasiCompact (projection S E)] {n : ℤ} (hn : 0 < n) :
    (LineBundleClass.mk (twistingSheaf S E n)).IsRelativelyAmple (projection S E) :=
  -- `Sym E` is generated in degree one, and the projection is that of its relative `Proj`.
  (CommMon.isRelativelyAmple_relativeProjTwistingSheaf_iff _
    (isGeneratedInDegreeOne_gradedSymmetricAlgebra ⟨E, inferInstance⟩) hn).mpr
      ‹QuasiCompact (projection S E)›

end projectiveBundle

end TauCeti.AlgebraicGeometry.ProjectiveBundles
