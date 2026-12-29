/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.Compactified.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.DiamondQuotient
import Mathlib.RingTheory.LocalProperties.Reduced
import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.FiniteOverJLine
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.BaseChange
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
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
* `TauCeti.AlgebraicGeometry.xOneQuotientMap`: the projection `X_H ⟶ X_K` for `H ≤ K`.
* `TauCeti.AlgebraicGeometry.xOneQuotientBotIso` and
  `TauCeti.AlgebraicGeometry.xOneQuotientTopIso`: the two ends are the compactifications of the fine
  moduli scheme `Y₁(N)` of `[Γ₁(N)]` and of the coarse moduli scheme `Y₀(N)` of `[Γ₀(N)]`.

## Main results

* `TauCeti.AlgebraicGeometry.existsUnique_yOneQuotientToXOneQuotient_comp_eq`: the universal
  property of `X_H`.
* `TauCeti.AlgebraicGeometry.isPullback_yOneQuotientToXOneQuotient` and
  `TauCeti.AlgebraicGeometry.compl_range_yOneQuotientToXOneQuotient`: `Y_H` is the part of `X_H`
  over the affine `j`-line, the complement of the fibre over infinity.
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

instance isAffineHom_yOneCoarseModuliData_structureMap :
    IsAffineHom (yOneCoarseModuliData hN h4).structureMap := by
  rw [ofRepresentableBy_structureMap]
  exact EllObj.isAffineHom_yOne_structureMap _ N

instance isAffineHom_yOneQuotientCoarseModuliData_structureMap (H : Subgroup (ZMod N)ˣ) :
    IsAffineHom (yOneQuotientCoarseModuliData hN h4 H).structureMap := by
  rw [yOneQuotientCoarseModuliData_structureMap]
  exact isAffineHom_yOneQuotientToBase hN h4 H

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

/-- The structure morphism `X_H ⟶ Spec R`. -/
noncomputable def xOneQuotientToBase : xOneQuotient hN h4 H ⟶ Spec (.of R) :=
  xOneQuotientToProjectiveJLine hN h4 H ≫ (projectiveLine R ↘ Spec (.of R))

/-- The inclusion `Y_H ⟶ X_H`. It is an open immersion
(`isOpenImmersion_yOneQuotientToXOneQuotient`). -/
noncomputable def yOneQuotientToXOneQuotient : yOneQuotient hN h4 H ⟶ xOneQuotient hN h4 H :=
  -- the scheme underlying `yOneQuotientCoarseModuliData hN h4 H` is `Y_H`, by definition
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

/-! ### The open part `Y_H` -/

/-- The `j`-map of the coarse moduli scheme `Y_H` is integral, over every ring in which `N` is
invertible. -/
instance isIntegralHom_toJLine_yOneQuotientCoarseModuliData :
    IsIntegralHom (yOneQuotientCoarseModuliData hN h4 H).toJLine :=
  isIntegralHom_toJLine _ (gammaOneQuotientRelRepData hN H) <|
    (RelRepData.hasProperty_iff _).mpr fun X ↦
      have := (RelRepData.hasProperty_iff _).mp
        (hasProperty_isFinite_gammaOneQuotientRelRepData hN H) X
      inferInstance

/-- **The part of `X_H` over the affine `j`-line is `Y_H`.** -/
theorem isPullback_yOneQuotientToXOneQuotient :
    IsPullback (yOneQuotientToXOneQuotient hN h4 H) (yOneQuotientToJLine hN h4 H)
      (xOneQuotientToProjectiveJLine hN h4 H) (projectiveLine.polynomialChartι R 0) := by
  rw [← yOneQuotientCoarseModuliData_toJLine]
  exact (yOneQuotientCoarseModuliData hN h4 H).isPullback_toCompactification

/-- The curve `Y_H` is an open subscheme of `X_H`. -/
instance isOpenImmersion_yOneQuotientToXOneQuotient :
    IsOpenImmersion (yOneQuotientToXOneQuotient hN h4 H) :=
  (yOneQuotientCoarseModuliData hN h4 H).isOpenImmersion_toCompactification

/-- **The curve `Y_H` is the complement in `X_H` of the fibre over infinity.** -/
theorem compl_range_yOneQuotientToXOneQuotient :
    (Set.range (yOneQuotientToXOneQuotient hN h4 H))ᶜ =
      xOneQuotientToProjectiveJLine hN h4 H ⁻¹' Set.range (projectiveLine.infinitySection R) :=
  (yOneQuotientCoarseModuliData hN h4 H).compl_range_toCompactification

/-! ### Finiteness and properness -/

section Finite

variable [_root_.IsReduced R]

/-- The modular curve `Y_H` is reduced over a reduced ring: its functions are functions on `Y₁(N)`,
which is smooth over `R`. -/
instance isReduced_yOneQuotient : AlgebraicGeometry.IsReduced (yOneQuotient hN h4 H) := by
  have := EllObj.smooth_yOne_structureMap (Spec (.of R)) N hN h4
  have : AlgebraicGeometry.IsReduced (EllObj.yOne (Spec (.of R)) N).base :=
    (EllObj.yOne (Spec (.of R)) N).structureMap.isReduced_of_smooth
  have : IsAffine (yOneQuotient hN h4 H) := isAffine_of_isAffineHom (yOneQuotientToBase hN h4 H)
  have : _root_.IsReduced Γ(yOneQuotient hN h4 H, ⊤) :=
    _root_.isReduced_of_injective (yOneQuotientπ hN h4 H).appTop.hom
      (yOneQuotientπ hN h4 H).appTop_injective_of_epi
  exact isReduced_of_isAffine_isReduced _

variable [Ring.IsNagata R[X]]

/-- **The curve `X_H` is finite over the projective `j`-line**, over a reduced ring `R` for which
`R[X]` is a Nagata ring. -/
instance isFinite_xOneQuotientToProjectiveJLine :
    IsFinite (xOneQuotientToProjectiveJLine hN h4 H) :=
  have : IsNoetherianRing R :=
    isNoetherianRing_of_surjective R[X] R (evalRingHom 0) (eval_surjective 0)
  have : IsFinite (yOneQuotientCoarseModuliData hN h4 H).toJLine := by
    rw [yOneQuotientCoarseModuliData_toJLine]
    exact isFinite_yOneQuotientToJLine hN h4 H
  have : AlgebraicGeometry.IsReduced (yOneQuotientCoarseModuliData hN h4 H).M :=
    isReduced_yOneQuotient hN h4 H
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
      exact yOneQuotientMap_comp_yOneQuotientToJLine_assoc hN h4 h _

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
  exact map_toProjectiveJLine _ _ _

/-- For the trivial subgroup `H`, `X_H` is **`X₁(N)`**, the compactification of the fine moduli
scheme `Y₁(N)`. -/
noncomputable def xOneQuotientBotIso :
    (yOneCoarseModuliData hN h4).compactification ≅ xOneQuotient hN h4 ⊥ :=
  let e : (EllObj.yOne (Spec (.of R)) N).base ≅ yOneQuotient hN h4 ⊥ :=
    asIso (yOneQuotientπ hN h4 ⊥)
  (yOneCoarseModuliData hN h4).compactificationIsoOfIso (yOneQuotientCoarseModuliData hN h4 ⊥) e
    (yOneQuotientπ_comp_toProjectiveJLine hN h4 ⊥)

/-- The identification of the compactification of `Y₁(N)` with `X_H` for `H = 1` is a morphism over
the projective `j`-line. -/
@[reassoc (attr := simp)]
theorem xOneQuotientBotIso_hom_comp_xOneQuotientToProjectiveJLine :
    (xOneQuotientBotIso hN h4).hom ≫ xOneQuotientToProjectiveJLine hN h4 ⊥ =
      (yOneCoarseModuliData hN h4).compactificationToProjectiveJLine :=
  compactificationMapOfHom_comp_compactificationToProjectiveJLine _ _ _ _

/-- The identification of the compactification of `Y₁(N)` with `X_H` for `H = 1` extends the
projection from `Y₁(N)` to its quotient by the trivial group. -/
@[reassoc (attr := simp)]
theorem toCompactification_comp_xOneQuotientBotIso_hom :
    (yOneCoarseModuliData hN h4).toCompactification ≫ (xOneQuotientBotIso hN h4).hom =
      yOneQuotientπ hN h4 ⊥ ≫ yOneQuotientToXOneQuotient hN h4 ⊥ :=
  toCompactification_comp_compactificationMapOfHom _ _ _ _

section Top

variable (C : CoarseModuliData (gammaZero (Spec (.of R)) N))

/-- The isomorphism from the quotient of `Y₁(N)` by all diamond operators to a coarse moduli scheme
of `[Γ₀(N)]`. -/
noncomputable def yOneQuotientTopIso : yOneQuotient hN h4 ⊤ ≅ C.M :=
  (yOneQuotientTopCoarseModuliData hN h4).mapIso C (Iso.refl _)

/-- The identification of `Y₁(N)/(ℤ/Nℤ)ˣ` with `Y₀(N)` sends the class of the point classifying
`(E, P)` to the point classifying `E` with the cyclic subgroup generated by `P`. -/
@[reassoc (attr := simp)]
theorem yOneQuotientπ_comp_yOneQuotientTopIso_hom :
    yOneQuotientπ hN h4 ⊤ ≫ (yOneQuotientTopIso hN h4 C).hom =
      (yOneCoarseModuliData hN h4).map C (gammaOneToGammaZero (Spec (.of R)) N) := by
  rw [← map_yOneQuotientTopCoarseModuliData, yOneQuotientTopIso, mapIso_hom, Iso.refl_hom]
  exact (map_comp_map _ _ _ _ _).trans (by rw [Category.comp_id])

/-- The identification of `Y₁(N)/(ℤ/Nℤ)ˣ` with `Y₀(N)` is compatible with the `j`-maps. -/
@[reassoc (attr := simp)]
theorem yOneQuotientTopIso_hom_comp_toJLine :
    (yOneQuotientTopIso hN h4 C).hom ≫ C.toJLine = yOneQuotientToJLine hN h4 ⊤ := by
  rw [← yOneQuotientTopCoarseModuliData_toJLine, yOneQuotientTopIso, mapIso_hom]
  exact map_toJLine _ _ _

private theorem yOneQuotientTopIso_hom_comp_toProjectiveJLine :
    (yOneQuotientTopIso hN h4 C).hom ≫ C.toProjectiveJLine =
      (yOneQuotientCoarseModuliData hN h4 ⊤).toProjectiveJLine := by
  rw [toProjectiveJLine_def, toProjectiveJLine_def, yOneQuotientCoarseModuliData_toJLine]
  exact yOneQuotientTopIso_hom_comp_toJLine_assoc hN h4 C _

variable [IsAffineHom C.structureMap]

/-- For the whole group `(ℤ/Nℤ)ˣ`, `X_H` is **`X₀(N)`**: the compactification of every coarse moduli
scheme `Y₀(N)` of `[Γ₀(N)]` which is affine over `Spec R`. -/
noncomputable def xOneQuotientTopIso : xOneQuotient hN h4 ⊤ ≅ C.compactification :=
  (yOneQuotientCoarseModuliData hN h4 ⊤).compactificationIsoOfIso C (yOneQuotientTopIso hN h4 C)
    (yOneQuotientTopIso_hom_comp_toProjectiveJLine hN h4 C)

/-- The identification of `X_H` for `H = (ℤ/Nℤ)ˣ` with `X₀(N)` is a morphism over the projective
`j`-line. -/
@[reassoc (attr := simp)]
theorem xOneQuotientTopIso_hom_comp_compactificationToProjectiveJLine :
    (xOneQuotientTopIso hN h4 C).hom ≫ C.compactificationToProjectiveJLine =
      xOneQuotientToProjectiveJLine hN h4 ⊤ :=
  compactificationMapOfHom_comp_compactificationToProjectiveJLine _ _ _ _

/-- The identification of `X_H` for `H = (ℤ/Nℤ)ˣ` with `X₀(N)` extends the isomorphism from the
quotient of `Y₁(N)` by all diamond operators to `Y₀(N)`. -/
@[reassoc (attr := simp)]
theorem yOneQuotientToXOneQuotient_comp_xOneQuotientTopIso_hom :
    yOneQuotientToXOneQuotient hN h4 ⊤ ≫ (xOneQuotientTopIso hN h4 C).hom =
      (yOneQuotientTopIso hN h4 C).hom ≫ C.toCompactification :=
  toCompactification_comp_compactificationMapOfHom _ _ _ _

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
