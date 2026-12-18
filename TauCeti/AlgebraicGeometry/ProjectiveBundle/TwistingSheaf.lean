/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.TensorProduct
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Unit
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
  standard opens of the sections of `E` cover every chart of `P(E)`.

No finiteness or flatness hypothesis on `E` is needed. In particular `𝒪(1) ⊗ 𝒪(-1) ≅ 𝒪`, and in the
group of line-bundle classes of `P(E)` the class of `𝒪(m)` is the `m`-th power of the class of
`𝒪(1)`.

## Main definitions

In the namespace `TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle`:

* `unitIsoTwistingSheafZero S E`: the isomorphism `𝒪 ≅ 𝒪(0)` on `P(E)`, the one of the relative
  `Proj` of `Sym E` (`unitIsoTwistingSheafZero_def`).
* `twistingSheafTensorProductIso S E m n`: the isomorphism `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)` on `P(E)`,
  given by multiplication of sections (`twistingSheafTensorProductIso_hom_tmul`).

When `E` is of finite type, the projection `P(E) ⟶ S` is proper, in particular quasi-compact, so
the positive twists `𝒪(n)` are relatively ample for it.

## Main results

* `lineBundleClass_twistingSheaf_eq_zpow`: the class of `𝒪(m)` is the `m`-th power of the class of
  `𝒪(1)`.
* `isRelativelyAmple_twistingSheaf`: for `E` of finite type and `n > 0`, the twist `𝒪(n)` is
  relatively ample for the projection `P(E) ⟶ S`.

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
  CommMon.relativeProjTwistingSheafTensorProductIso _ m n fun U hU ↦
    Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _ (CommMon.isGeneratedInDegreeOne_iff.mp
      (isGeneratedInDegreeOne_gradedSymmetricAlgebra ⟨E, inferInstance⟩) U hU)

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

/-- **`𝒪(m) ≅ 𝒪(1)^{⊗ m}` on a projective bundle**: in the group of line-bundle classes of `P(E)`,
the class of `𝒪(m)` is the `m`-th power of the class of `𝒪(1)`, for every `m ∈ ℤ`. -/
theorem lineBundleClass_twistingSheaf_eq_zpow (m : ℤ) :
    LineBundleClass.mk (twistingSheaf S E m) = LineBundleClass.mk (twistingSheaf S E 1) ^ m :=
  CommMon.lineBundleClass_relativeProjTwistingSheaf_eq_zpow _
    (isGeneratedInDegreeOne_gradedSymmetricAlgebra ⟨E, inferInstance⟩) m

/-- **The positive twists of the projective bundle of a finite-type module are relatively
ample.** For `E` of finite type and `n > 0`, the twisting sheaf `𝒪(n)` of `P(E)` is relatively
ample for the projection `P(E) ⟶ S`: the graded symmetric algebra `Sym E` is generated in degree
one, and the projection is proper, in particular quasi-compact. -/
theorem isRelativelyAmple_twistingSheaf [E.IsFiniteType] {n : ℤ} (hn : 0 < n) :
    (LineBundleClass.mk (twistingSheaf S E n)).IsRelativelyAmple (projection S E) :=
  (CommMon.isRelativelyAmple_relativeProjTwistingSheaf_iff _
    (isGeneratedInDegreeOne_gradedSymmetricAlgebra ⟨E, inferInstance⟩) hn).mpr <|
    have : IsProper (projection S E) :=
      isProper_relativeProjToBase_gradedSymmetricAlgebra ⟨E, inferInstance⟩
    inferInstance

end projectiveBundle

end TauCeti.AlgebraicGeometry.ProjectiveBundles
