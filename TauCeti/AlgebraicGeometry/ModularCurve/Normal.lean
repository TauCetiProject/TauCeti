/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Restrict
public import TauCeti.AlgebraicGeometry.ModularCurve.Regular
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Smooth
import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.Existence
import TauCeti.AlgebraicGeometry.Morphisms.Flat.IntegrallyClosed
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

Normality can be tested on any single rigidifier which is étale and surjective over `Ell/B`
(`ModuliProblem.RelRepData.isNormal_iff_of_representableBy`), and such a rigidifier exists over
every base
(`TauCeti.AlgebraicGeometry.ModuliProblem.exists_representableBy_etale_surjective_quasiCompact`).
Requiring the rigidifiers in the definition to be surjective would therefore give the same notion.
They are not required to be, as a convenience: a rigidifier étale over `Ell/B` can be used as a test
object directly, for instance the naive problem `[Γ(N)]` with `N ≥ 3`, which is surjective over
`Ell/B` only where `N` is invertible on `B`. Unlike regularity of a given dimension, normality
imposes nothing on an empty scheme, so this does not change the notion either.

For two rigidifiers `δ₁` and `δ₂`, represented by `U₁` and `U₂`, the scheme `𝕄(𝒫, δ₁, δ₂)` maps to
`𝕄(𝒫, δ₁)` and to `𝕄(𝒫, δ₂)` by base changes of the forgetful projections `𝕄(δ₁, δ₂) ⟶ 𝕄(δᵢ)`
(`ModuliProblem.exists_span_of_representableBy`). The first of these is smooth when `δ₂` is, and
normality ascends along it; the second is flat and surjective when `δ₁` is, and normality descends
along it. Since an étale surjective rigidifier always exists, a problem which is regular of some
dimension in the sense of KM 4.12 (`ModuliProblem.RelRepData.IsRegularOfDim`) is normal. Every
rigidifier étale over `Ell/B` is represented over a smooth `B`-scheme
(`ModuliProblem.RelRepData.smoothOfRelativeDimension_one_structureMap`), so a problem which is
smooth over `Ell/B`, for instance étale, is normal when `B` is.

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
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isNormal_congr` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isNormal_iff_of_iso`: normality does not
  depend on the choice of representing schemes, and is invariant under isomorphism of problems.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.IsNormal.restrict`: the restriction of a
  normal problem along a smooth morphism `B' ⟶ B`, for instance an open immersion, is normal.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isNormal_of_isRegularOfDim`: a problem which
  is regular of dimension `d` is normal.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isNormal_of_smooth`: over a normal base, a
  problem which is smooth over `Ell/B` is normal. This applies, for instance, to the naive problems
  `[Γ(N)]` and `[Γ₁(N)]` where they are étale over `Ell/B`.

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
by objects `U₁` and `U₂` of `Ell/B` and are relatively representable over `Ell/B`. Suppose that
`δ₁` is flat and surjective over `Ell/B`, and that `δ₂` is smooth over `Ell/B`, for instance étale.
If the representing scheme `𝒫_{U₁} = 𝕄(𝒫, δ₁)` is normal, then so is `𝒫_{U₂} = 𝕄(𝒫, δ₂)`. -/
theorem isNormalScheme_rep_of_representableBy {Q₁ Q₂ : ModuliProblem B} {U₁ U₂ : EllObj B}
    (R₁ : Q₁.RepresentableBy U₁) (R₂ : Q₂.RepresentableBy U₂) (D₁ : Q₁.RelRepData)
    (D₂ : Q₂.RelRepData) (hf₁ : D₁.HasProperty @Flat) (hs₁ : D₁.HasProperty @Surjective)
    (hs₂ : D₂.HasProperty @Smooth) [IsNormalScheme (D.rep U₁).left] :
    IsNormalScheme (D.rep U₂).left := by
  -- the object representing `(δ₂, δ₁)` projects to `U₁` and to `U₂`
  obtain ⟨V, a₁, a₂, h⟩ := exists_span_of_representableBy R₁ R₂ D₁ D₂
  -- Instance search does not find isomorphism invariance of smooth and flat morphisms by itself.
  have : MorphismProperty.RespectsIso @Smooth.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso @Flat.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : Smooth a₁.base := (h @Smooth).1 hs₂
  have : Flat a₂.base := (h @Flat).2 hf₁
  have : Surjective a₂.base := (h @Surjective).2 hs₁
  have := D.isNormalScheme_rep_of_hom a₁
  exact D.isNormalScheme_rep_of_hom_of_surjective a₂

/-- A relatively representable moduli problem `𝒫` over `Ell/B` is **normal** (Katz–Mazur 4.12,
7.1.3 and 8.1.2) when, for every moduli problem `δ` represented by an object `U` of `Ell/B` and
relatively representable and étale over `Ell/B`, the scheme `𝕄(𝒫, δ) = 𝒫_U` is a normal scheme.
By `isNormal_iff_of_representableBy` it suffices to test a single such `δ` which is also surjective
over `Ell/B`, and such a `δ` exists over every base. -/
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
    D.isNormalScheme_rep_of_representableBy R R' DQ DQ'
      (he.mono fun _ _ f (_ : Etale f) ↦ (inferInstance : Flat f)) hs
      (he'.mono fun _ _ f (_ : Etale f) ↦ (inferInstance : Smooth f))⟩

/-- `IsNormal` does not depend on the choice of representing schemes. -/
theorem isNormal_congr (D' : P.RelRepData) : D.IsNormal ↔ D'.IsNormal := by
  suffices ∀ D D' : P.RelRepData, D.IsNormal → D'.IsNormal from ⟨this D D', this D' D⟩
  intro D D' h Q U R DQ he
  have := h R DQ he
  exact .of_isOpenImmersion (Y := (D.rep U).left)
    ((Over.forget _).mapIso ((D'.representableBy U).uniqueUpToIso (D.representableBy U))).hom

/-- Isomorphic moduli problems are simultaneously normal or not. -/
theorem isNormal_iff_of_iso {Q : ModuliProblem B} (D' : Q.RelRepData) (e : P ≅ Q) :
    D.IsNormal ↔ D'.IsNormal := by
  rw [← (D.ofIso e).isNormal_congr D']
  simp only [isNormal_def, ofIso_rep]

variable {D} in
/-- **Normality passes to smooth base changes of the base scheme.** If `𝒫` is normal over `Ell/B`
and `p : B' ⟶ B` is smooth, for instance an open immersion, then the restriction of `𝒫` to
`Ell/B'` is normal. -/
theorem IsNormal.restrict (hn : D.IsNormal) {B' : Scheme.{u}} (p : B' ⟶ B) [Smooth p] :
    (D.restrict p).IsNormal := by
  obtain ⟨Q, U, DQ, ⟨R⟩, he, hs, -⟩ := exists_representableBy_etale_surjective_quasiCompact B
  refine ((D.restrict p).isNormal_iff_of_representableBy (restrictRepresentableBy p R)
    (DQ.restrict p) (he.restrict p) (hs.restrict p)).mpr ?_
  have := D.isNormal_def.mp hn R DQ he
  have : Smooth (U.pullbackHom p).base :=
    MorphismProperty.of_isPullback (P := @Smooth) (U.isPullback_pullbackHom_base p).flip ‹_›
  rw [restrict_rep]
  exact D.isNormalScheme_rep_of_hom (U.pullbackHom p)

/-- **A regular problem is normal.** If `𝒫` is regular of dimension `d` (KM 4.12), then `𝒫` is
normal: both are tested on an étale surjective rigidifier, which exists over every base. -/
theorem isNormal_of_isRegularOfDim {d : ℕ} (h : D.IsRegularOfDim d) : D.IsNormal := by
  obtain ⟨Q, U, DQ, ⟨R⟩, he, hs, -⟩ := exists_representableBy_etale_surjective_quasiCompact B
  have := ((D.isRegularOfDim_iff_of_representableBy R DQ he hs).mp h).isNormalScheme
  exact (D.isNormal_iff_of_representableBy R DQ he hs).mpr this

/-- **Smooth problems over a normal base are normal.** Let `B` be a normal scheme. If the
representing morphisms of `𝒫` are smooth, for instance étale, then `𝒫` is normal: for an étale
surjective rigidifier `δ`, represented over a `B`-scheme which is smooth since `δ` is étale,
`𝕄(𝒫, δ)` is smooth over that scheme, which is normal. -/
theorem isNormal_of_smooth [IsNormalScheme B] (hs : D.HasProperty @Smooth) : D.IsNormal := by
  obtain ⟨Q, U, DQ, ⟨R⟩, he, hsurj, -⟩ := exists_representableBy_etale_surjective_quasiCompact B
  refine (D.isNormal_iff_of_representableBy R DQ he hsurj).mpr ?_
  have := DQ.smoothOfRelativeDimension_one_structureMap he R
  have : Smooth U.structureMap := SmoothOfRelativeDimension.smooth 1 _
  have : IsNormalScheme U.base := .of_smooth U.structureMap
  have : Smooth (D.rep U).hom := D.hasProperty_iff.mp hs U
  exact .of_smooth (D.rep U).hom

end TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData
