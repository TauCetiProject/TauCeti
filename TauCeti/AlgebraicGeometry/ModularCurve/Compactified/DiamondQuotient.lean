/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Compactified.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.DiamondQuotient
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.RingTheory.Nagata.Polynomial

/-!
# The compactified modular curves `X_H` between `X₁(N)` and `X₀(N)`

Let `N ≥ 4` be invertible in a ring `R`, let `H` be a subgroup of `(ℤ/Nℤ)ˣ`, and let
`Y_H = Y₁(N)/H` be the modular curve `TauCeti.AlgebraicGeometry.yOneQuotient` over `R`. Its
**compactification** `X_H` is the normalization of the projective `j`-line `ℙ¹_j` over `R` in `Y_H`.
For `H = 1` it is `X₁(N)`, and for `H = (ℤ/Nℤ)ˣ` it is `X₀(N)`.

The curve `Y_H` is an open subscheme of `X_H`: it is the part of `X_H` over the affine `j`-line, and
its complement is the fibre over infinity. If `R` is reduced and `R[X]` is a Nagata ring, for
instance if `R = ℤ[1/N]`, then `X_H` is finite over `ℙ¹_j`, and so proper over `R`.

The subgroups of `(ℤ/Nℤ)ˣ/{±1}` correspond to the subgroups `H` which contain `-1`, and `Y_H` is
then the quotient of `Y₁(N)` by the subgroup of `(ℤ/Nℤ)ˣ/{±1}`
(`TauCeti.AlgebraicGeometry.isCategoricalQuotient_yOneQuotientπ_comap`). Nothing is asserted here on
connectedness of `X_H`, nor on its smoothness over `R`, which needs a calculation at the boundary.

## Main definitions

* `TauCeti.AlgebraicGeometry.xOneQuotient`: the compactified modular curve `X_H`, with its morphism
  `TauCeti.AlgebraicGeometry.xOneQuotientToProjectiveJLine` to `ℙ¹_j`, its structure morphism
  `TauCeti.AlgebraicGeometry.xOneQuotientToBase` and the inclusion
  `TauCeti.AlgebraicGeometry.yOneQuotientToXOneQuotient` of `Y_H`.
* `TauCeti.AlgebraicGeometry.xOneQuotientIsoNormalization`: the identification of `X_H` with
  Mathlib's relative normalization of `ℙ¹_j` in `Y_H`.
* `TauCeti.AlgebraicGeometry.xOneQuotientMap`: the projection `X_H ⟶ X_K` for `H ≤ K`.
* `TauCeti.AlgebraicGeometry.xOneQuotientBotIso` and
  `TauCeti.AlgebraicGeometry.xOneQuotientTopIso`: the two ends are the compactifications of the fine
  moduli scheme `Y₁(N)` of `[Γ₁(N)]` and of the coarse moduli scheme `Y₀(N)` of `[Γ₀(N)]`. Under
  them, the projection between the two ends is the one induced by `[Γ₁(N)] ⟶ [Γ₀(N)]`
  (`TauCeti.AlgebraicGeometry.xOneQuotientMap_comp_xOneQuotientTopIso_hom`).

## Main results

* `TauCeti.AlgebraicGeometry.existsUnique_yOneQuotientToXOneQuotient_comp_eq`: the universal
  property of `X_H`.
* `TauCeti.AlgebraicGeometry.isNormalScheme_xOneQuotient`: `X_H` is a normal scheme, over a
  Noetherian normal ring.
* `TauCeti.AlgebraicGeometry.exists_isPullback_xOneQuotientToProjectiveJLine_of_smooth`: the
  formation of `X_H` commutes with smooth base change.
* `TauCeti.AlgebraicGeometry.isPullback_yOneQuotientToXOneQuotient` and
  `TauCeti.AlgebraicGeometry.compl_range_yOneQuotientToXOneQuotient`: `Y_H` is the part of `X_H`
  over the affine `j`-line, the complement of the fibre over infinity.
* `TauCeti.AlgebraicGeometry.isSchemeTheoreticallyDominant_yOneQuotientToXOneQuotient` and
  `TauCeti.AlgebraicGeometry.isDominant_yOneQuotientToXOneQuotient`: `Y_H` is dense in `X_H`.
* `TauCeti.AlgebraicGeometry.isIntegralHom_xOneQuotientMap` and
  `TauCeti.AlgebraicGeometry.isFinite_xOneQuotientMap`: the projections `X_H ⟶ X_K` are integral,
  and finite if `R` is reduced and `R[X]` is a Nagata ring.
* `TauCeti.AlgebraicGeometry.isFinite_xOneQuotientToProjectiveJLine` and
  `TauCeti.AlgebraicGeometry.isProper_xOneQuotientToBase`: `X_H` is finite over `ℙ¹_j` and proper
  over `R`. The case `R = ℤ[1/N]` is
  `TauCeti.AlgebraicGeometry.isFinite_xOneQuotientToProjectiveJLine_away` and
  `TauCeti.AlgebraicGeometry.isProper_xOneQuotientToBase_away`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 8.2.2 and 8.6.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Polynomial

universe u

namespace TauCeti.AlgebraicGeometry

open ModuliProblem CoarseModuliData

variable {R : Type u} [CommRing R] {N : ℕ} [NeZero N]
  (hN : ∀ b : Spec (.of R), (N : (Spec (.of R)).residueField b) ≠ 0) (h4 : 4 ≤ N)

section Curve

variable (H : Subgroup (ZMod N)ˣ)

/-! ### The curve `X_H` -/

/-- The **compactified modular curve `X_H`** over a ring `R` in which `N ≥ 4` is invertible, for a
subgroup `H` of `(ℤ/Nℤ)ˣ` (Katz–Mazur 8.6): the normalization of the projective `j`-line in
`Y_H = Y₁(N)/H`. -/
noncomputable def xOneQuotient : Scheme.{u} :=
  (yOneQuotientCoarseModuliData hN h4 H).compactification

/-- The morphism `X_H ⟶ ℙ¹_j` to the projective `j`-line. -/
noncomputable def xOneQuotientToProjectiveJLine : xOneQuotient hN h4 H ⟶ projectiveLine R :=
  (yOneQuotientCoarseModuliData hN h4 H).compactificationToProjectiveJLine

/-- A property of morphisms holds for `X_H ⟶ ℙ¹_j` if and only if it holds for the morphism to
`ℙ¹_j` from the compactification of the coarse moduli scheme of `[Γ₁(N)]/H`, which is `X_H` by
definition. So results on compactified coarse moduli schemes apply to `X_H`. -/
theorem morphismProperty_xOneQuotientToProjectiveJLine_iff (W : MorphismProperty Scheme.{u}) :
    W (xOneQuotientToProjectiveJLine hN h4 H) ↔
      W (yOneQuotientCoarseModuliData hN h4 H).compactificationToProjectiveJLine :=
  .rfl

/-- The structure morphism `X_H ⟶ Spec R`. -/
noncomputable def xOneQuotientToBase : xOneQuotient hN h4 H ⟶ Spec (.of R) :=
  xOneQuotientToProjectiveJLine hN h4 H ≫ (projectiveLine R ↘ Spec (.of R))

/-- The inclusion `Y_H ⟶ X_H`. It is an open immersion
(`isOpenImmersion_yOneQuotientToXOneQuotient`). -/
noncomputable def yOneQuotientToXOneQuotient : yOneQuotient hN h4 H ⟶ xOneQuotient hN h4 H :=
  -- the source is `Y_H` by `yOneQuotientCoarseModuliData_M`, which holds by definition
  (yOneQuotientCoarseModuliData hN h4 H).toCompactification

@[reassoc (attr := simp)]
theorem xOneQuotientToProjectiveJLine_over :
    xOneQuotientToProjectiveJLine hN h4 H ≫ (projectiveLine R ↘ Spec (.of R)) =
      xOneQuotientToBase hN h4 H :=
  (rfl)

/-- The morphism `X_H ⟶ ℙ¹_j` extends the `j`-map of `Y_H`. -/
@[reassoc (attr := simp)]
theorem yOneQuotientToXOneQuotient_comp_xOneQuotientToProjectiveJLine :
    yOneQuotientToXOneQuotient hN h4 H ≫ xOneQuotientToProjectiveJLine hN h4 H =
      yOneQuotientToJLine hN h4 H ≫ projectiveLine.polynomialChartι R 0 := by
  rw [← yOneQuotientCoarseModuliData_toJLine]
  -- the goal differs from this equation only in the source, by `yOneQuotientCoarseModuliData_M`
  exact (toCompactification_comp_compactificationToProjectiveJLine _).trans
    (toProjectiveJLine_def _)

/-- The canonical morphism `Y_H ⟶ X_H` is a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem yOneQuotientToXOneQuotient_comp_xOneQuotientToBase :
    yOneQuotientToXOneQuotient hN h4 H ≫ xOneQuotientToBase hN h4 H =
      yOneQuotientToBase hN h4 H := by
  rw [← xOneQuotientToProjectiveJLine_over,
    yOneQuotientToXOneQuotient_comp_xOneQuotientToProjectiveJLine_assoc,
    projectiveLine.polynomialChartι_over, algebraMap_eq, yOneQuotientToJLine_comp_SpecMap_C]

/-- The morphism `X_H ⟶ ℙ¹_j` is integral, over every ring in which `N` is invertible. -/
instance isIntegralHom_xOneQuotientToProjectiveJLine :
    IsIntegralHom (xOneQuotientToProjectiveJLine hN h4 H) :=
  inferInstanceAs (IsIntegralHom (Scheme.Hom.fromNormalization _))

/-- **The universal property of `X_H`.** Every factorization of the `j`-map `Y_H ⟶ ℙ¹_j` through a
scheme `T` integral over `ℙ¹_j` receives a unique morphism from `X_H`. -/
theorem existsUnique_yOneQuotientToXOneQuotient_comp_eq {T : Scheme.{u}} (t : T ⟶ projectiveLine R)
    [IsIntegralHom t] (τ : yOneQuotient hN h4 H ⟶ T)
    (hτ : τ ≫ t = yOneQuotientToJLine hN h4 H ≫ projectiveLine.polynomialChartι R 0) :
    ∃! β : xOneQuotient hN h4 H ⟶ T, β ≫ t = xOneQuotientToProjectiveJLine hN h4 H ∧
      yOneQuotientToXOneQuotient hN h4 H ≫ β = τ :=
  (yOneQuotientCoarseModuliData hN h4 H).existsUnique_toCompactification_comp_eq t τ <| by
    rw [toProjectiveJLine_def, yOneQuotientCoarseModuliData_toJLine]
    -- the goal differs from `hτ` only in the source, by `yOneQuotientCoarseModuliData_M`
    exact hτ

variable {H} in
/-- Two morphisms from `X_H` to a scheme affine over `ℙ¹_j` agree if they agree on `Y_H` and lie
over the same morphism to `ℙ¹_j`. -/
theorem xOneQuotient_hom_ext {T : Scheme.{u}} (t : T ⟶ projectiveLine R) [IsAffineHom t]
    {β γ : xOneQuotient hN h4 H ⟶ T}
    (h : yOneQuotientToXOneQuotient hN h4 H ≫ β = yOneQuotientToXOneQuotient hN h4 H ≫ γ)
    (hβ : β ≫ t = xOneQuotientToProjectiveJLine hN h4 H)
    (hγ : γ ≫ t = xOneQuotientToProjectiveJLine hN h4 H) : β = γ :=
  Scheme.Hom.normalization.hom_ext _ _ _ t h hβ hγ

/-! ### Comparison with the relative normalization, normality and smooth base change -/

/-- The morphism from `Y_H`, as a coarse moduli scheme, to `ℙ¹_j`, with source `yOneQuotient`. The
two sources agree by `yOneQuotientCoarseModuliData_M`, which holds by definition. -/
private noncomputable def yOneQuotientToProjectiveJLine :
    yOneQuotient hN h4 H ⟶ projectiveLine R :=
  (yOneQuotientCoarseModuliData hN h4 H).toProjectiveJLine

private instance : IsAffineHom (yOneQuotientToProjectiveJLine hN h4 H) :=
  (yOneQuotientCoarseModuliData hN h4 H).isAffineHom_toProjectiveJLine

private theorem id_comp_yOneQuotientToJLine_comp_polynomialChartι :
    𝟙 _ ≫ yOneQuotientToJLine hN h4 H ≫ projectiveLine.polynomialChartι R 0 =
      yOneQuotientToProjectiveJLine hN h4 H := by
  rw [Category.id_comp, yOneQuotientToProjectiveJLine, toProjectiveJLine_def,
    yOneQuotientCoarseModuliData_toJLine]
  -- the two sides differ only in the source, by `yOneQuotientCoarseModuliData_M`
  rfl

/-- The curve `X_H` is Mathlib's relative normalization of `ℙ¹_j` in `Y_H`, along the `j`-map of
`Y_H`. -/
noncomputable def xOneQuotientIsoNormalization : xOneQuotient hN h4 H ≅
    (yOneQuotientToJLine hN h4 H ≫ projectiveLine.polynomialChartι R 0).normalization :=
  -- `X_H` is the normalization of `yOneQuotientToProjectiveJLine hN h4 H`, by definition
  let e := asIso ((yOneQuotientToProjectiveJLine hN h4 H).normalizationMap _ (𝟙 _)
    (id_comp_yOneQuotientToJLine_comp_polynomialChartι hN h4 H))
  e

/-- The identification of `X_H` with a relative normalization is a morphism over `ℙ¹_j`. -/
@[reassoc (attr := simp)]
theorem xOneQuotientIsoNormalization_hom_comp_fromNormalization :
    (xOneQuotientIsoNormalization hN h4 H).hom ≫ Scheme.Hom.fromNormalization _ =
      xOneQuotientToProjectiveJLine hN h4 H :=
  (yOneQuotientToProjectiveJLine hN h4 H).normalizationMap_fromNormalization _ _
    (id_comp_yOneQuotientToJLine_comp_polynomialChartι hN h4 H)

/-- The identification of `X_H` with a relative normalization is compatible with the canonical
morphisms from `Y_H`. -/
@[reassoc (attr := simp)]
theorem yOneQuotientToXOneQuotient_comp_xOneQuotientIsoNormalization_hom :
    yOneQuotientToXOneQuotient hN h4 H ≫ (xOneQuotientIsoNormalization hN h4 H).hom =
      Scheme.Hom.toNormalization _ :=
  ((yOneQuotientToProjectiveJLine hN h4 H).toNormalization_normalizationMap _ _
    (id_comp_yOneQuotientToJLine_comp_polynomialChartι hN h4 H)).trans (Category.id_comp _)

/-- **The compactified modular curve `X_H` is a normal scheme**, over a Noetherian ring `R` whose
spectrum is a normal scheme. -/
instance isNormalScheme_xOneQuotient [IsNoetherianRing R] [IsNormalScheme (Spec (.of R))] :
    IsNormalScheme (xOneQuotient hN h4 H) :=
  have : IsLocallyNoetherian (yOneQuotient hN h4 H) :=
    LocallyOfFiniteType.isLocallyNoetherian (yOneQuotientToBase hN h4 H)
  .of_isOpenImmersion (xOneQuotientIsoNormalization hN h4 H).hom

/-- **The formation of `X_H` commutes with smooth base change.** For a smooth morphism
`g : T ⟶ ℙ¹_j`, the base change of `X_H` to `T` is the normalization of `T` in the base change of
`Y_H`, compatibly with the canonical morphisms from the base change of `Y_H`. -/
theorem exists_isPullback_xOneQuotientToProjectiveJLine_of_smooth {T : Scheme.{u}}
    (g : T ⟶ projectiveLine R) [Smooth g] :
    let q := pullback.snd (yOneQuotientToJLine hN h4 H ≫ projectiveLine.polynomialChartι R 0) g
    ∃ e : q.normalization ⟶ xOneQuotient hN h4 H,
      q.toNormalization ≫ e = pullback.fst _ g ≫ yOneQuotientToXOneQuotient hN h4 H ∧
        IsPullback e q.fromNormalization (xOneQuotientToProjectiveJLine hN h4 H) g := by
  intro q
  let f := yOneQuotientToJLine hN h4 H ≫ projectiveLine.polynomialChartι R 0
  let i := xOneQuotientIsoNormalization hN h4 H
  refine ⟨f.normalizationPullback g ≫ pullback.fst _ _ ≫ i.inv, ?_, ?_⟩
  · rw [f.toNormalization_normalizationPullback_fst_assoc, ← Category.assoc, Iso.comp_inv_eq,
      Category.assoc, yOneQuotientToXOneQuotient_comp_xOneQuotientIsoNormalization_hom]
  · refine .of_iso (IsPullback.of_hasPullback f.fromNormalization g)
      (asIso (f.normalizationPullback g)).symm i.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp [q, f]
    · simp [i, Iso.eq_inv_comp, f]
    · simp

/-! ### The open part `Y_H` -/

/-- **The part of `X_H` over the affine `j`-line is `Y_H`.** -/
theorem isPullback_yOneQuotientToXOneQuotient :
    IsPullback (yOneQuotientToXOneQuotient hN h4 H) (yOneQuotientToJLine hN h4 H)
      (xOneQuotientToProjectiveJLine hN h4 H) (projectiveLine.polynomialChartι R 0) := by
  rw [← yOneQuotientCoarseModuliData_toJLine]
  -- the goal differs from this square only in the corner `Y_H`, by `yOneQuotientCoarseModuliData_M`
  exact (yOneQuotientCoarseModuliData hN h4 H).isPullback_toCompactification

/-- The curve `Y_H` is an open subscheme of `X_H`. -/
instance isOpenImmersion_yOneQuotientToXOneQuotient :
    IsOpenImmersion (yOneQuotientToXOneQuotient hN h4 H) :=
  (yOneQuotientCoarseModuliData hN h4 H).isOpenImmersion_toCompactification

/-- The curve `Y_H` is scheme-theoretically dense in `X_H`. -/
instance isSchemeTheoreticallyDominant_yOneQuotientToXOneQuotient :
    IsSchemeTheoreticallyDominant (yOneQuotientToXOneQuotient hN h4 H) :=
  inferInstanceAs (IsSchemeTheoreticallyDominant
    (yOneQuotientCoarseModuliData hN h4 H).toCompactification)

/-- The curve `Y_H` is dense in `X_H`. -/
instance isDominant_yOneQuotientToXOneQuotient :
    IsDominant (yOneQuotientToXOneQuotient hN h4 H) :=
  inferInstanceAs (IsDominant (yOneQuotientCoarseModuliData hN h4 H).toCompactification)

/-- **The curve `Y_H` is the complement in `X_H` of the fibre over infinity.** -/
theorem compl_range_yOneQuotientToXOneQuotient :
    (Set.range (yOneQuotientToXOneQuotient hN h4 H))ᶜ =
      xOneQuotientToProjectiveJLine hN h4 H ⁻¹' Set.range (projectiveLine.infinitySection R) :=
  (yOneQuotientCoarseModuliData hN h4 H).compl_range_toCompactification

/-! ### Finiteness and properness -/

section Finite

variable [_root_.IsReduced R] [Ring.IsNagata R[X]]

/-- **The curve `X_H` is finite over the projective `j`-line**, over a reduced ring `R` for which
`R[X]` is a Nagata ring. -/
instance isFinite_xOneQuotientToProjectiveJLine :
    IsFinite (xOneQuotientToProjectiveJLine hN h4 H) :=
  have : IsNoetherianRing R :=
    isNoetherianRing_of_surjective R[X] R (evalRingHom 0) (eval_surjective 0)
  have : IsFinite (yOneQuotientCoarseModuliData hN h4 H).toJLine := by
    rw [yOneQuotientCoarseModuliData_toJLine]
    exact isFinite_yOneQuotientToJLine hN h4 H
  have : AlgebraicGeometry.IsReduced (yOneQuotientCoarseModuliData hN h4 H).M := by
    rw [yOneQuotientCoarseModuliData_M]
    infer_instance
  (yOneQuotientCoarseModuliData hN h4 H).isFinite_compactificationToProjectiveJLine

/-- **The curve `X_H` is proper over `R`**, being finite over the projective `j`-line. -/
instance isProper_xOneQuotientToBase : IsProper (xOneQuotientToBase hN h4 H) := by
  rw [← xOneQuotientToProjectiveJLine_over]
  infer_instance

end Finite

end Curve

/-! ### Change of the subgroup -/

section Map

variable {H K L : Subgroup (ZMod N)ˣ}

/-- For `H ≤ K`, the projection `X_H ⟶ X_K` which extends the projection `Y_H ⟶ Y_K`. For `H = 1`
and `K = (ℤ/Nℤ)ˣ` this is the projection `X₁(N) ⟶ X₀(N)`. -/
noncomputable def xOneQuotientMap (h : H ≤ K) : xOneQuotient hN h4 H ⟶ xOneQuotient hN h4 K :=
  (yOneQuotientCoarseModuliData hN h4 H).compactificationMapOfHom
    (yOneQuotientCoarseModuliData hN h4 K) (yOneQuotientMap hN h4 h) <| by
      rw [toProjectiveJLine_def, toProjectiveJLine_def, yOneQuotientCoarseModuliData_toJLine,
        yOneQuotientCoarseModuliData_toJLine]
      -- the goal differs from this equation only in the source and the middle object, by
      -- `yOneQuotientCoarseModuliData_M`
      exact yOneQuotientMap_comp_yOneQuotientToJLine_assoc hN h4 h _

/-- The projection `X_H ⟶ X_K` is integral. -/
instance isIntegralHom_xOneQuotientMap (h : H ≤ K) : IsIntegralHom (xOneQuotientMap hN h4 h) :=
  isIntegralHom_compactificationMapOfHom _ _ _ _

/-- The projection `X_H ⟶ X_K` is a morphism over the projective `j`-line. -/
@[reassoc (attr := simp)]
theorem xOneQuotientMap_comp_xOneQuotientToProjectiveJLine (h : H ≤ K) :
    xOneQuotientMap hN h4 h ≫ xOneQuotientToProjectiveJLine hN h4 K =
      xOneQuotientToProjectiveJLine hN h4 H :=
  compactificationMapOfHom_comp_compactificationToProjectiveJLine _ _ _ _

/-- The projection `X_H ⟶ X_K` is a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem xOneQuotientMap_comp_xOneQuotientToBase (h : H ≤ K) :
    xOneQuotientMap hN h4 h ≫ xOneQuotientToBase hN h4 K = xOneQuotientToBase hN h4 H := by
  rw [← xOneQuotientToProjectiveJLine_over,
    xOneQuotientMap_comp_xOneQuotientToProjectiveJLine_assoc, xOneQuotientToProjectiveJLine_over]

/-- **The projection `X_H ⟶ X_K` is finite**, over a reduced ring `R` for which `R[X]` is a Nagata
ring. -/
instance isFinite_xOneQuotientMap [_root_.IsReduced R] [Ring.IsNagata R[X]] (h : H ≤ K) :
    IsFinite (xOneQuotientMap hN h4 h) :=
  have : IsFinite (xOneQuotientMap hN h4 h ≫ xOneQuotientToProjectiveJLine hN h4 K) := by
    rw [xOneQuotientMap_comp_xOneQuotientToProjectiveJLine]
    infer_instance
  .of_comp _ (xOneQuotientToProjectiveJLine hN h4 K)

/-- The projection `X_H ⟶ X_K` extends the projection `Y_H ⟶ Y_K`. -/
@[reassoc (attr := simp)]
theorem yOneQuotientToXOneQuotient_comp_xOneQuotientMap (h : H ≤ K) :
    yOneQuotientToXOneQuotient hN h4 H ≫ xOneQuotientMap hN h4 h =
      yOneQuotientMap hN h4 h ≫ yOneQuotientToXOneQuotient hN h4 K :=
  toCompactification_comp_compactificationMapOfHom _ _ _ _

@[simp]
theorem xOneQuotientMap_refl : xOneQuotientMap hN h4 (le_refl H) = 𝟙 _ :=
  xOneQuotient_hom_ext hN h4 (xOneQuotientToProjectiveJLine hN h4 H) (by simp) (by simp) (by simp)

/-- The projections between the curves `X_H` are transitive. -/
@[reassoc (attr := simp)]
theorem xOneQuotientMap_comp_xOneQuotientMap (h : H ≤ K) (h' : K ≤ L) :
    xOneQuotientMap hN h4 h ≫ xOneQuotientMap hN h4 h' = xOneQuotientMap hN h4 (h.trans h') :=
  xOneQuotient_hom_ext hN h4 (xOneQuotientToProjectiveJLine hN h4 L) (by simp) (by simp) (by simp)

end Map

/-! ### The two ends `X₁(N)` and `X₀(N)` -/

private theorem yOneQuotientπ_comp_toProjectiveJLine (H : Subgroup (ZMod N)ˣ) :
    yOneQuotientπ hN h4 H ≫ (yOneQuotientCoarseModuliData hN h4 H).toProjectiveJLine =
      (yOneCoarseModuliData hN h4).toProjectiveJLine := by
  rw [← map_yOneQuotientCoarseModuliData]
  -- the goal differs from this equation only in the middle object, by
  -- `yOneQuotientCoarseModuliData_M`
  exact map_toProjectiveJLine _ _ _

/-- For the trivial subgroup `H`, `X_H` is **`X₁(N)`**, the compactification of the fine moduli
scheme `Y₁(N)`. -/
noncomputable def xOneQuotientBotIso :
    xOneQuotient hN h4 ⊥ ≅ (yOneCoarseModuliData hN h4).compactification :=
  -- the target of `e` is the scheme of the coarse moduli data, by `yOneQuotientCoarseModuliData_M`
  let e : (EllObj.yOne (Spec (.of R)) N).base ≅ yOneQuotient hN h4 ⊥ :=
    asIso (yOneQuotientπ hN h4 ⊥)
  ((yOneCoarseModuliData hN h4).compactificationIsoOfIso (yOneQuotientCoarseModuliData hN h4 ⊥) e
    (yOneQuotientπ_comp_toProjectiveJLine hN h4 ⊥)).symm

private theorem xOneQuotientBotIso_inv : (xOneQuotientBotIso hN h4).inv =
    (yOneCoarseModuliData hN h4).compactificationMapOfHom (yOneQuotientCoarseModuliData hN h4 ⊥)
      (yOneQuotientπ hN h4 ⊥) (yOneQuotientπ_comp_toProjectiveJLine hN h4 ⊥) :=
  compactificationIsoOfIso_hom _ _ _ _

/-- The identification of `X_H` for `H = 1` with the compactification of `Y₁(N)` is a morphism over
the projective `j`-line. -/
@[reassoc (attr := simp)]
theorem xOneQuotientBotIso_hom_comp_compactificationToProjectiveJLine :
    (xOneQuotientBotIso hN h4).hom ≫
        (yOneCoarseModuliData hN h4).compactificationToProjectiveJLine =
      xOneQuotientToProjectiveJLine hN h4 ⊥ := by
  rw [← Iso.eq_inv_comp, xOneQuotientBotIso_inv]
  exact (compactificationMapOfHom_comp_compactificationToProjectiveJLine _ _ _ _).symm

/-- The identification of `X_H` for `H = 1` with the compactification of `Y₁(N)` is compatible with
the morphisms from `Y₁(N)`, which maps to `X_H` through its quotient by the trivial group. -/
@[reassoc (attr := simp)]
theorem yOneQuotientπ_comp_yOneQuotientToXOneQuotient_comp_xOneQuotientBotIso_hom :
    yOneQuotientπ hN h4 ⊥ ≫ yOneQuotientToXOneQuotient hN h4 ⊥ ≫ (xOneQuotientBotIso hN h4).hom =
      (yOneCoarseModuliData hN h4).toCompactification := by
  have h : (yOneCoarseModuliData hN h4).toCompactification ≫ (xOneQuotientBotIso hN h4).inv =
      yOneQuotientπ hN h4 ⊥ ≫ yOneQuotientToXOneQuotient hN h4 ⊥ := by
    rw [xOneQuotientBotIso_inv]
    exact toCompactification_comp_compactificationMapOfHom _ _ _ _
  exact (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).mp h).symm

section Top

variable (C : CoarseModuliData (gammaZero (Spec (.of R)) N))

private theorem yOneQuotientTopIso_hom_comp_toProjectiveJLine :
    (yOneQuotientTopIso hN h4 C).hom ≫ C.toProjectiveJLine =
      (yOneQuotientCoarseModuliData hN h4 ⊤).toProjectiveJLine := by
  rw [toProjectiveJLine_def, toProjectiveJLine_def, yOneQuotientCoarseModuliData_toJLine]
  -- the goal differs from this equation only in the source, by `yOneQuotientCoarseModuliData_M`
  exact yOneQuotientTopIso_hom_comp_toJLine_assoc hN h4 C _

variable [IsAffineHom C.structureMap]

/-- For the whole group `(ℤ/Nℤ)ˣ`, `X_H` is **`X₀(N)`**: the compactification of every coarse moduli
scheme `Y₀(N)` of `[Γ₀(N)]` which is affine over `Spec R`. -/
noncomputable def xOneQuotientTopIso : xOneQuotient hN h4 ⊤ ≅ C.compactification :=
  -- the source of `yOneQuotientTopIso` is the scheme of the coarse moduli data, by
  -- `yOneQuotientCoarseModuliData_M`
  (yOneQuotientCoarseModuliData hN h4 ⊤).compactificationIsoOfIso C (yOneQuotientTopIso hN h4 C)
    (yOneQuotientTopIso_hom_comp_toProjectiveJLine hN h4 C)

private theorem xOneQuotientTopIso_hom : (xOneQuotientTopIso hN h4 C).hom =
    (yOneQuotientCoarseModuliData hN h4 ⊤).compactificationMapOfHom C
      (yOneQuotientTopIso hN h4 C).hom (yOneQuotientTopIso_hom_comp_toProjectiveJLine hN h4 C) :=
  compactificationIsoOfIso_hom _ _ _ _

/-- The identification of `X_H` for `H = (ℤ/Nℤ)ˣ` with `X₀(N)` is a morphism over the projective
`j`-line. -/
@[reassoc (attr := simp)]
theorem xOneQuotientTopIso_hom_comp_compactificationToProjectiveJLine :
    (xOneQuotientTopIso hN h4 C).hom ≫ C.compactificationToProjectiveJLine =
      xOneQuotientToProjectiveJLine hN h4 ⊤ := by
  rw [xOneQuotientTopIso_hom]
  exact compactificationMapOfHom_comp_compactificationToProjectiveJLine _ _ _ _

/-- The identification of `X_H` for `H = (ℤ/Nℤ)ˣ` with `X₀(N)` extends the isomorphism from the
quotient of `Y₁(N)` by all diamond operators to `Y₀(N)`. -/
@[reassoc (attr := simp)]
theorem yOneQuotientToXOneQuotient_comp_xOneQuotientTopIso_hom :
    yOneQuotientToXOneQuotient hN h4 ⊤ ≫ (xOneQuotientTopIso hN h4 C).hom =
      (yOneQuotientTopIso hN h4 C).hom ≫ C.toCompactification := by
  rw [xOneQuotientTopIso_hom]
  exact toCompactification_comp_compactificationMapOfHom _ _ _ _

/-- **The projection `X_H ⟶ X_K` for `H = 1` and `K = (ℤ/Nℤ)ˣ` is the projection
`X₁(N) ⟶ X₀(N)`**: under the identifications of the two ends, it is the morphism of
compactifications induced by `[Γ₁(N)] ⟶ [Γ₀(N)]`. -/
@[reassoc]
theorem xOneQuotientMap_comp_xOneQuotientTopIso_hom :
    xOneQuotientMap hN h4 (bot_le (a := ⊤)) ≫ (xOneQuotientTopIso hN h4 C).hom =
      (xOneQuotientBotIso hN h4).hom ≫
        (yOneCoarseModuliData hN h4).compactificationMap C (gammaOneToGammaZero _ N) := by
  refine xOneQuotient_hom_ext hN h4 C.compactificationToProjectiveJLine ?_ (by simp) (by simp)
  rw [← cancel_epi (yOneQuotientπ hN h4 ⊥),
    yOneQuotientπ_comp_yOneQuotientToXOneQuotient_comp_xOneQuotientBotIso_hom_assoc,
    yOneQuotientToXOneQuotient_comp_xOneQuotientMap_assoc, yOneQuotientπ_comp_yOneQuotientMap_assoc,
    yOneQuotientToXOneQuotient_comp_xOneQuotientTopIso_hom,
    yOneQuotientπ_comp_yOneQuotientTopIso_hom_assoc]
  exact (toCompactification_comp_compactificationMap _ _ _).symm

end Top

/-! ### The curves `X_H` over `ℤ[1/N]` -/

section Away

variable (H : Subgroup (ZMod N)ˣ)

/-- **The curve `X_H` over `ℤ[1/N]` is finite over the projective `j`-line**, for every `N ≥ 4` and
every subgroup `H` of `(ℤ/Nℤ)ˣ`. -/
theorem isFinite_xOneQuotientToProjectiveJLine_away :
    IsFinite (xOneQuotientToProjectiveJLine
      (Scheme.natCast_residueField_Spec_localizationAway_ne_zero (R := ℤ) (n := N)) h4 H) :=
  inferInstance

/-- **The curve `X_H` over `ℤ[1/N]` is proper**, for every `N ≥ 4` and every subgroup `H` of
`(ℤ/Nℤ)ˣ`. -/
theorem isProper_xOneQuotientToBase_away :
    IsProper (xOneQuotientToBase
      (Scheme.natCast_residueField_Spec_localizationAway_ne_zero (R := ℤ) (n := N)) h4 H) :=
  inferInstance

end Away

end TauCeti.AlgebraicGeometry
