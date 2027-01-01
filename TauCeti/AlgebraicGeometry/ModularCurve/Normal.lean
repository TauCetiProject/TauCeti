/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Regular
public import TauCeti.AlgebraicGeometry.ModularCurve.YFull
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Normal

/-!
# Normality of a moduli problem

Let `𝒫` be a relatively representable moduli problem over `Ell/B`, with representing schemes
`𝒫_{E/S}`. Following Katz and Mazur (KM 4.12, 7.1.3 and 8.1.2), `𝒫` is **normal**
(`ModuliProblem.RelRepData.IsNormal`) when, for every representable rigidifying problem `δ` which is
étale over `Ell/B`, the scheme `𝕄(𝒫, δ)` representing the simultaneous problem `(𝒫, δ)` is a normal
scheme. If `δ` is represented by the object `U = (E_U/M)` of `Ell/B`, then `𝕄(𝒫, δ)` is the
representing scheme `𝒫_U` over `M` (`ModuliProblem.RelRepData.tensorRepresentableBy`), and this is
how the condition is stated.

Unlike regularity of a given dimension, normality imposes nothing on an empty scheme, so the
rigidifiers need not be surjective over `Ell/B`. This matters over a base `B` on which no integer
`N ≥ 3` is invertible: the naive problem `[Γ(N)]` is then étale but not surjective over `Ell/B`,
and it is still a test object.

Normality can be tested on any single rigidifier which is étale and surjective over `Ell/B`
(`ModuliProblem.RelRepData.isNormal_iff_of_representableBy`). Indeed, for two rigidifiers `δ₁` and
`δ₂`, represented by `U₁` and `U₂`, the scheme `𝕄(𝒫, δ₁, δ₂)` maps to `𝕄(𝒫, δ₁)` and to
`𝕄(𝒫, δ₂)` by base changes of the forgetful projections `𝕄(δ₁, δ₂) ⟶ 𝕄(δᵢ)`. The first of these
is étale when `δ₂` is, and normality ascends along it; the second is étale and surjective when `δ₁`
is, and normality descends along it. In particular a problem which is regular of some dimension in
the sense of KM 4.12 (`ModuliProblem.RelRepData.IsRegularOfDim`) is normal, as soon as `Ell/B` has
an étale surjective rigidifier. Where some `N ≥ 3` is invertible on `B`, the naive problem `[Γ(N)]`,
represented by `Y_full(N)`, is such a rigidifier. As `Y_full(N)` is smooth over `B`, a problem
which is smooth over `Ell/B`, for instance étale, is normal when `B` is.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.IsNormal`: the relatively representable
  problem is normal.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isNormalScheme_rep_of_hom`: along an arrow of
  `Ell/B` whose morphism of bases is smooth, normality of the representing schemes ascends.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isNormalScheme_rep_of_hom_of_surjective`:
  along an arrow of `Ell/B` whose morphism of bases is flat and surjective, normality of the
  representing schemes descends.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isNormal_iff_of_representableBy`:
  normality is detected by any single étale surjective rigidifier.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isNormal_of_isRegularOfDim`: a problem which
  is regular of dimension `d` is normal, if there is an étale surjective rigidifier.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isNormal_of_smooth`: over a normal base on
  which some `N ≥ 3` is invertible, a problem which is smooth over `Ell/B` is normal. This applies,
  for instance, to the naive problems `[Γ(N)]` and `[Γ₁(N)]`, which are étale over `Ell/B` there.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 4.12, 7.1.3 and 8.1.2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData

variable {B : Scheme.{u}} {P : ModuliProblem B} (D : P.RelRepData)

/-- **Normality of representing schemes ascends along smooth base changes.** If `a : V ⟶ U` is an
arrow of `Ell/B` whose morphism of bases is smooth, and the representing scheme `𝒫_U` is normal,
then so is `𝒫_V`, which is the base change of `𝒫_U` along `a.base`. -/
theorem isNormalScheme_rep_of_hom {U V : EllObj B} (a : V ⟶ U) [Smooth a.base]
    [IsNormalScheme (D.rep U).left] : IsNormalScheme (D.rep V).left :=
  have : Smooth (D.repBaseChange a) :=
    MorphismProperty.of_isPullback (P := @Smooth) (D.isPullback a).flip ‹_›
  .of_smooth (D.repBaseChange a)

/-- **Normality of representing schemes descends along faithfully flat base changes.** If
`a : V ⟶ U` is an arrow of `Ell/B` whose morphism of bases is flat and surjective, and the
representing scheme `𝒫_V` is normal, then so is `𝒫_U`. -/
theorem isNormalScheme_rep_of_hom_of_surjective {U V : EllObj B} (a : V ⟶ U) [Flat a.base]
    [Surjective a.base] [IsNormalScheme (D.rep V).left] : IsNormalScheme (D.rep U).left :=
  have h := D.isPullback a
  have : Flat (D.repBaseChange a) := MorphismProperty.of_isPullback (P := @Flat) h.flip ‹_›
  have : Surjective (D.repBaseChange a) :=
    MorphismProperty.of_isPullback (P := @Surjective) h.flip ‹_›
  .of_flat_of_surjective (D.repBaseChange a)

/-- **Independence of the rigidifier.** Let `δ₁` and `δ₂` be moduli problems which are represented
by objects `U₁` and `U₂` of `Ell/B` and are relatively representable and étale over `Ell/B`, and
suppose that `δ₁` is also surjective over `Ell/B`. If the representing scheme `𝒫_{U₁} = 𝕄(𝒫, δ₁)`
is normal, then so is `𝒫_{U₂} = 𝕄(𝒫, δ₂)`. -/
theorem isNormalScheme_rep_of_representableBy {Q₁ Q₂ : ModuliProblem B} {U₁ U₂ : EllObj B}
    (R₁ : Q₁.RepresentableBy U₁) (R₂ : Q₂.RepresentableBy U₂) (D₁ : Q₁.RelRepData)
    (D₂ : Q₂.RelRepData) (he₁ : D₁.HasProperty @Etale) (hs₁ : D₁.HasProperty @Surjective)
    (he₂ : D₂.HasProperty @Etale) [IsNormalScheme (D.rep U₁).left] :
    IsNormalScheme (D.rep U₂).left := by
  -- `V = U₁` base changed to `δ₂_{U₁}` represents `(δ₂, δ₁)`, and projects to `U₁` and to `U₂`
  let S := D₂.tensorRepresentableBy R₁
  let a₁ := U₁.baseChangeFunctorHom (D₂.rep U₁)
  let a₂ := R₂.homEquiv.symm (S.homEquiv (𝟙 _)).1
  have : Etale a₁.base := by
    rw [EllObj.baseChangeFunctorHom_base]
    exact D₂.hasProperty_iff.mp he₂ U₁
  have ha₂ : R₂.homEquiv a₂ = (S.homEquiv (𝟙 _)).1 := R₂.homEquiv.apply_symm_apply _
  -- Fixing the universe lets instance search find isomorphism invariance.
  have : MorphismProperty.RespectsIso @Etale.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : Etale a₂.base := D₁.mem_base_of_forget_snd R₂ S a₂ ha₂ (D₁.hasProperty_iff.mp he₁ U₂)
  have : Surjective a₂.base :=
    D₁.mem_base_of_forget_snd R₂ S a₂ ha₂ (D₁.hasProperty_iff.mp hs₁ U₂)
  have := D.isNormalScheme_rep_of_hom a₁
  exact D.isNormalScheme_rep_of_hom_of_surjective a₂

/-- A relatively representable moduli problem `𝒫` over `Ell/B` is **normal** (Katz–Mazur 4.12,
7.1.3 and 8.1.2) when, for every moduli problem `δ` represented by an object `U` of `Ell/B` and
relatively representable and étale over `Ell/B`, the scheme `𝕄(𝒫, δ) = 𝒫_U` is a normal scheme.
By `isNormal_iff_of_representableBy` it suffices to test a single such `δ` which is also surjective
over `Ell/B`. -/
def IsNormal : Prop :=
  ∀ ⦃Q : ModuliProblem B⦄ ⦃U : EllObj B⦄ (_ : Q.RepresentableBy U) (DQ : Q.RelRepData),
    DQ.HasProperty @Etale → IsNormalScheme (D.rep U).left

/-- The defining condition of `IsNormal`: for every moduli problem `δ` represented by an object `U`
of `Ell/B` and relatively representable and étale over `Ell/B`, the scheme `𝕄(𝒫, δ) = 𝒫_U` is
normal. -/
theorem isNormal_def :
    D.IsNormal ↔
      ∀ ⦃Q : ModuliProblem B⦄ ⦃U : EllObj B⦄ (_ : Q.RepresentableBy U) (DQ : Q.RelRepData),
        DQ.HasProperty @Etale → IsNormalScheme (D.rep U).left :=
  (Iff.rfl)

/-- **Normality is detected by a single rigidifier.** If `δ` is represented by `U` and is
relatively representable, étale and surjective over `Ell/B`, then `𝒫` is normal exactly when
`𝕄(𝒫, δ) = 𝒫_U` is a normal scheme. -/
theorem isNormal_iff_of_representableBy {Q : ModuliProblem B} {U : EllObj B}
    (R : Q.RepresentableBy U) (DQ : Q.RelRepData) (he : DQ.HasProperty @Etale)
    (hs : DQ.HasProperty @Surjective) :
    D.IsNormal ↔ IsNormalScheme (D.rep U).left :=
  ⟨fun h ↦ h R DQ he, fun _ _ _ R' DQ' he' ↦
    D.isNormalScheme_rep_of_representableBy R R' DQ DQ' he hs he'⟩

/-- **A regular problem is normal.** If `𝒫` is regular of dimension `d` (KM 4.12) and `Ell/B` has
a rigidifier `δ`, represented by `U` and relatively representable, étale and surjective over
`Ell/B`, then `𝒫` is normal. -/
theorem isNormal_of_isRegularOfDim {d : ℕ} (h : D.IsRegularOfDim d) {Q : ModuliProblem B}
    {U : EllObj B} (R : Q.RepresentableBy U) (DQ : Q.RelRepData) (he : DQ.HasProperty @Etale)
    (hs : DQ.HasProperty @Surjective) : D.IsNormal :=
  have := ((D.isRegularOfDim_iff_of_representableBy R DQ he hs).mp h).isNormalScheme
  (D.isNormal_iff_of_representableBy R DQ he hs).mpr this

/-- **Smooth problems over a normal base are normal.** Let `B` be a normal scheme on which some
`N ≥ 3` is invertible. If the representing morphisms of `𝒫` are smooth, for instance étale, then
`𝒫` is normal: `𝕄(𝒫, [Γ(N)])` is smooth over `Y_full(N)`, which is smooth over `B`. -/
theorem isNormal_of_smooth [IsNormalScheme B] {N : ℕ} (h3 : 3 ≤ N)
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (hs : D.HasProperty @Smooth) : D.IsNormal := by
  have : NeZero N := ⟨by omega⟩
  refine (D.isNormal_iff_of_representableBy (gammaNaiveRepresentableBy B h3)
    (gammaNaiveRelRepData (N := N)) hasProperty_etale_gammaNaiveRelRepData
    (hasProperty_surjective_gammaNaiveRelRepData hN)).mpr ?_
  have : Smooth (EllObj.yFull B N h3).structureMap := SmoothOfRelativeDimension.smooth 1 _
  have : IsNormalScheme (EllObj.yFull B N h3).base := .of_smooth (EllObj.yFull B N h3).structureMap
  have : Smooth (D.rep (EllObj.yFull B N h3)).hom := D.hasProperty_iff.mp hs _
  exact .of_smooth (D.rep (EllObj.yFull B N h3)).hom

end TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData
