/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Power
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Ample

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

When the projection `P(E) ⟶ S` is quasi-compact, for instance when `E` is of finite type, the
positive twists `𝒪(n)` are relatively ample for it.

## Main results

* `twistingSheafTensorObjIso_right_unitality`: tensoring `𝒪 ≅ 𝒪(0)` with `𝒪(m)` on the left and
  then multiplying, `𝒪(m) ⊗ 𝒪 ≅ 𝒪(m) ⊗ 𝒪(0) ≅ 𝒪(m)`, is the right unitor.
* `lineBundleClass_twistingSheaf_eq_zpow`: the class of `𝒪(m)` is the `m`-th power of the class of
  `𝒪(1)`.
* `isRelativelyAmple_twistingSheaf`: if the projection `P(E) ⟶ S` is quasi-compact and `n > 0`, the
  twist `𝒪(n)` is relatively ample for it.
* `isRelativelyAmple_pullback_twistingSheaf`: if `Y` is affine over `P(E)` and quasi-compact over
  `S`, and `n > 0`, the pullback of `𝒪(n)` to `Y` is relatively ample over `S`.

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
theorem isRelativelyAmple_pullback_twistingSheaf {Y : Scheme.{u}} (g : Y ⟶ projectiveBundle S E)
    [IsAffineHom g] [QuasiCompact (g ≫ projection S E)] {n : ℤ} (hn : 0 < n) :
    (LineBundleClass.pullback g (LineBundleClass.mk (twistingSheaf S E n))).IsRelativelyAmple
      (g ≫ projection S E) :=
  -- `Sym E` is generated in degree one, and the projection is that of its relative `Proj`.
  (@CommMon.isRelativelyAmple_pullback_relativeProjTwistingSheaf_iff_of_iSup_eq_top _ _ _
    (fun U hU ↦ Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _ (CommMon.isGeneratedInDegreeOne_iff.mp
      (isGeneratedInDegreeOne_gradedSymmetricAlgebra ⟨E, inferInstance⟩) U hU))
    _ g ‹IsAffineHom g› _ hn).mpr ‹QuasiCompact (g ≫ projection S E)›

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
