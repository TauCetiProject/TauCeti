/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Average
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FrameDilation
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.RealAndFinitePoints
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.SplitChar
public import TauCeti.RepresentationTheory.Automorphic.Bessel.Tensor
import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
import TauCeti.Topology.Algebra.Group.Equiv.Pi
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Pi

/-!
# The archimedean Bessel group as a product over the infinite places

Let `E` be a CM field with CM type `Φ`, `V = (J, x)` a framed hermitian space over `E` with signs
`s`, and `Y` an odd-length grading of `J` with definite block `X` and `ϱ` hyperbolic planes
(`V.gram.Grading X (2 * ϱ + 1) N c`).

Reading an archimedean element `g ∈ G_∞(s)` in the split-form coordinates
`V.infiniteSplitCoords Y (ofInfinite E s g)`, projecting to `ℂ` at each infinite place `v` through
`Φ_v`, and conjugating by a family of frame dilations `besselFrameDilation (r v)` that normalise
`splitGram ϱ (middleGram (Φ.embedding v N))` to `splitGram ϱ (middleGram 1)` gives a topological
group isomorphism

`G_∞(s) ≃ₜ* ∀ v : InfinitePlace E, U(splitGram ϱ (middleGram 1))`

(`TauCeti.FramedHermitianSpace.infiniteSplitPlaceEquiv`). An element `g ∈ G_∞(s)` lies in the
archimedean Bessel subgroup `R_∞ = V.besselInfinite Y` if and only if its component at every
infinite place lies in the local Bessel subgroup `S = besselS ϱ (middleGram 1)`
(`mem_besselInfinite_iff_forall_infiniteSplitPlaceEquiv_mem_besselS`), giving a topological group
isomorphism `R_∞ ≃ₜ* ∀ v, S` (`besselInfinitePlaceEquiv`).

Under this isomorphism:

* The local Levi projection `besselSProj ϱ X 1` at `v` recovers the `Φ_v`-component
  `V.besselLeviAt Y Φ v` of the global Levi projection `V.besselLevi Y`
  (`besselSProj_besselInfinitePlaceEquiv`).
* When the consecutive frame-scale ratios satisfy `r v a.succ / r v a.castSucc = -2πi Φ_v(c_scale)`
  for a scalar `c_scale ∈ E`, the product over `v` of the local characters
  `besselAddChar (-σ(g_v))` equals the inverse of the standard adelic character
  `adeleAddChar E (c_scale * V.besselSimpleRootSum Y (ofInfinite E s g))`
  (`prod_besselAddChar_neg_besselSimpleRootSum_infiniteSplitPlaceEquiv`).
* Applying `TauCeti.exists_apply_besselAverage_eq_smul_integral` turns any continuous multilinear
  map applied to local Bessel averages at the infinite places into a single integral over `R_∞`
  against its Haar measure (`exists_apply_besselAverage_eq_smul_integral_besselInfinite`).

## Main definitions

* `TauCeti.FramedHermitianSpace.besselLeviAt`: the `Φ_v`-component `R_∞ →* U(X)` of the Levi
  projection.
* `TauCeti.FramedHermitianSpace.infiniteSplitPlaceEquiv`: `G_∞(s) ≃ₜ* ∏_v G₁`.
* `TauCeti.FramedHermitianSpace.besselInfinitePlaceEquiv`: `R_∞ ≃ₜ* ∏_v S`.

## Main results

* `TauCeti.FramedHermitianSpace.mem_besselInfinite_iff_forall_infiniteSplitPlaceEquiv_mem_besselS`:
  membership in `R_∞` is membership in `S` at every infinite place.
* `TauCeti.FramedHermitianSpace.besselSProj_besselInfinitePlaceEquiv`: compatibility of local and
  global Levi projections.
* `TauCeti.FramedHermitianSpace.prod_besselAddChar_neg_besselSimpleRootSum_infiniteSplitPlaceEquiv`:
  factorisation of the inverse adelic Bessel character into local Bessel characters.
* `TauCeti.FramedHermitianSpace.exists_apply_besselAverage_eq_smul_integral_besselInfinite`:
  a multilinear map applied to local Bessel averages as one integral over `R_∞`.

## Attribution

Adapted from `New.Filling.Fits.realCoords`, `New.Filling.Fits.besselRealToPi`,
`New.Filling.Fits.besselRealEquiv`, `New.Filling.Fits.besselChar_inl_inv`, and
`New.Filling.Fits.exists_besselFn_eq_integral` in `src/New/Spanning/Unfolding/BesselFormula.lean`
of [grh-lean](https://github.com/lsernau/grh-lean) (revision
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC). Here the
construction is formulated for any framed hermitian space with an odd-length grading and any family
of normalising frame dilations, using `TauCeti.exists_apply_besselAverage_eq_smul_integral`.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField TauCeti adelicUnitaryGroup
open scoped NumberField.AdeleRing ComplexConjugate

universe u

namespace TauCeti.FramedHermitianSpace

variable {E : Type u} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {X : Type*} [Fintype X]
  [DecidableEq X] {ϱ : ℕ} {N c : E} (Y : V.gram.Grading X (2 * ϱ + 1) N c)

/-! ### The Levi projection at an infinite place -/

/-- The `Φ_v`-component in `U(X)` of the Levi projection `V.besselLevi Y` on `R_∞`. -/
def besselLeviAt (Φ : CMType E) (v : InfinitePlace E) :
    V.besselInfinite Y →* unitaryGroup X ℂ :=
  (unitaryEquivOfEq (by simp [unitaryGroupOf_one])).toMonoidHom.comp <|
    (Φ.unitaryAt v 1).comp <| (infinitePart E 1).comp <| (V.besselLevi Y).comp <|
      ((ofInfinite E s).comp (V.besselInfinite Y).subtype).codRestrict (V.besselGroup Y)
        fun g ↦ (V.mem_besselInfinite_iff Y).1 g.property

/-- The matrix of `V.besselLeviAt Y Φ v g` is the `Φ_v`-component of the infinite part of
`V.besselLevi Y (ofInfinite E s g)`. -/
@[simp]
theorem coe_besselLeviAt (Φ : CMType E) (v : InfinitePlace E) (g : V.besselInfinite Y) :
    (V.besselLeviAt Y Φ v g : Matrix X X ℂ) =
      ((Φ.unitaryAt v 1 (infinitePart E 1
        (V.besselLevi Y ⟨ofInfinite E s g.val, (V.mem_besselInfinite_iff Y).1 g.property⟩)) :
        GL X ℂ) : Matrix X X ℂ) := by
  simp [besselLeviAt, coe_unitaryEquivOfEq]

/-! ### The normalised split-coordinate isomorphism over the infinite places -/

/-- The split-form coordinates on `G_∞(s)` as an isomorphism of topological groups onto
`U(splitGram ϱ (middleGram N))(E_∞)`. -/
private def infiniteSplitCoordsEquiv :
    infiniteAdelicUnitaryGroup E s ≃ₜ*
      unitaryGroupOf
        (splitGram ϱ (middleGram (κ := X) (algebraMap E (InfiniteAdeleRing E) N))) where
  toFun g := V.infiniteSplitCoords Y (ofInfinite E s g)
  invFun u :=
    infinitePart E s (V.ofGradedCoords Y ((splitGramGrading X ϱ _).unitaryGroupEquiv u, 1))
  left_inv g := by
    dsimp only
    have h := V.ofGradedCoords_gradedCoords Y (ofInfinite E s g)
    rw [finiteGradedCoords_ofInfinite,
      ← splitGramGrading_unitaryGroupEquiv_infiniteSplitCoords] at h
    rw [h, infinitePart_ofInfinite]
  right_inv u := by
    dsimp only
    have h1 : V.infiniteGradedCoords Y
        (ofInfinite E s (infinitePart E s
          (V.ofGradedCoords Y ((splitGramGrading X ϱ _).unitaryGroupEquiv u, 1)))) =
        (splitGramGrading X ϱ _).unitaryGroupEquiv u := by
      rw [infiniteGradedCoords_ofInfinite_infinitePart, infiniteGradedCoords_ofGradedCoords]
    rw [infiniteSplitCoords_apply, h1, MulEquiv.symm_apply_apply]
  map_mul' g₁ g₂ := by rw [map_mul, map_mul]
  continuous_toFun := by
    have h1 : Continuous fun g : infiniteAdelicUnitaryGroup E s ↦
        ((V.infiniteGradedCoords Y (ofInfinite E s g) :
          GL (X ⊕ Fin (2 * ϱ + 1)) (InfiniteAdeleRing E)) :
          Matrix (X ⊕ Fin (2 * ϱ + 1)) (X ⊕ Fin (2 * ϱ + 1)) (InfiniteAdeleRing E)) :=
      unitaryGroupOf.continuous_val.comp
        ((V.continuous_infiniteGradedCoords Y).comp (continuous_ofInfinite s))
    exact (MonoidHom.continuous_iff_continuous_val_subgroup
      ((V.infiniteSplitCoords Y).comp (ofInfinite E s))).2 <| by
      simp only [MonoidHom.coe_comp, Function.comp_apply, infiniteSplitCoords_apply,
        Grading.coe_unitaryGroupEquiv_symm]
      fun_prop
  continuous_invFun := by
    have h_eq : Continuous fun u : unitaryGroupOf
        (splitGram ϱ (middleGram (κ := X) (algebraMap E (InfiniteAdeleRing E) N))) ↦
        (splitGramGrading X ϱ _).unitaryGroupEquiv u :=
      (MonoidHom.continuous_iff_continuous_val_subgroup
        (splitGramGrading X ϱ _).unitaryGroupEquiv.toMonoidHom).2 <| by
        simp only [MulEquiv.coe_toMonoidHom, Grading.coe_unitaryGroupEquiv]
        exact unitaryGroupOf.continuous_val.matrix_submatrix _ _
    exact (continuous_infinitePart s).comp <|
      (V.continuous_ofGradedCoords Y).comp (h_eq.prodMk continuous_const)

omit [NumberField E] [IsCMField E] in
private theorem piCongrRight_completionRingEquiv_apply (Φ : CMType E) (a : InfiniteAdeleRing E)
    (v : InfinitePlace E) :
    RingEquiv.piCongrRight Φ.completionRingEquiv a v = Φ.infiniteAdeleToComplex v a :=
  (Φ.completionRingEquiv_apply v (a v)).trans (Φ.infiniteAdeleToComplex_apply v a).symm

/-- The components of the split-form coordinates at the infinite places, read in `ℂ` through `Φ`,
as an isomorphism of topological groups. -/
private def infiniteSplitCoordsPiEquiv (Φ : CMType E) :
    infiniteAdelicUnitaryGroup E s ≃ₜ*
      ∀ v : InfinitePlace E,
        unitaryGroupOf (splitGram ϱ (middleGram (κ := X) (Φ.embedding v N))) :=
  (V.infiniteSplitCoordsEquiv Y).trans <|
    unitaryGroupOf.piContinuousMulEquiv (RingEquiv.piCongrRight Φ.completionRingEquiv)
      (continuous_pi fun v ↦ (Φ.continuous_infiniteAdeleToComplex v).congr fun a ↦
        (piCongrRight_completionRingEquiv_apply Φ a v).symm)
      (continuous_pi fun v ↦
        (Φ.continuous_completionRingEquiv_symm v).comp (continuous_apply v))
      (fun a v ↦ by
        rw [piCongrRight_completionRingEquiv_apply, piCongrRight_completionRingEquiv_apply,
          Φ.infiniteAdeleToComplex_star v a])
      (fun v ↦ by
        rw [funext (piCongrRight_completionRingEquiv_apply Φ · v), map_splitGram, map_middleGram,
          Φ.infiniteAdeleToComplex_algebraMap])

private theorem coe_infiniteSplitCoordsPiEquiv (Φ : CMType E) (g : infiniteAdelicUnitaryGroup E s)
    (v : InfinitePlace E) :
    ((V.infiniteSplitCoordsPiEquiv Y Φ g v : GL (BesselIndex ϱ X) ℂ) :
        Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) ℂ) =
      ((V.infiniteSplitCoords Y (ofInfinite E s g) :
        GL (BesselIndex ϱ X) (InfiniteAdeleRing E)) :
        Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) (InfiniteAdeleRing E)).map
        (Φ.infiniteAdeleToComplex v) := by
  ext i j
  rw [infiniteSplitCoordsPiEquiv, ContinuousMulEquiv.trans_apply,
    unitaryGroupOf.coe_piContinuousMulEquiv, unitaryGroupOf.coe_piEquiv_apply]
  exact piCongrRight_completionRingEquiv_apply Φ _ v

/-- A diagonal change of frame by `besselFrameDilation d` preserves membership in the local Bessel
subgroup. -/
private theorem frameEquiv_besselFrameDilation_mem_besselS_iff {d : Fin (ϱ + 1) → ℂˣ} {a b : ℂ}
    (h : star (besselFrameDilation (X := X) d : Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) ℂ) *
        splitGram ϱ (middleGram (κ := X) a) *
        (besselFrameDilation (X := X) d : Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) ℂ) =
      splitGram ϱ (middleGram (κ := X) b))
    {g : unitaryGroupOf (splitGram ϱ (middleGram (κ := X) a))} :
    unitaryGroupOf.frameEquiv h g ∈ besselS ϱ (middleGram (κ := X) b) ↔
      g ∈ besselS ϱ (middleGram (κ := X) a) := by
  obtain ⟨t, ht⟩ := mem_range_diagGL_iff.2 <|
    (besselFrameDilation_coe (X := X) d).symm ▸ isDiag_diagonal _
  generalize besselFrameDilation (X := X) d = x at h ht
  subst ht
  exact frameEquiv_diagonal_mem_partialUnitriangularSubgroup_iff h

section FrameDilation

variable (Φ : CMType E) (r : InfinitePlace E → Fin (ϱ + 1) → ℂˣ)
  (hr_self : ∀ v (i : Fin ϱ), star (r v i.castSucc : ℂ) = r v i.castSucc)
  (hr_last : ∀ v, star (r v (Fin.last ϱ) : ℂ) * Φ.embedding v N * r v (Fin.last ϱ) = 1)

omit [NumberField E] [IsCMField E] in
include hr_self hr_last in
private theorem star_besselFrameDilation_mul_splitGram_mul (v : InfinitePlace E) :
    star (besselFrameDilation (X := X) (r v) : Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) ℂ) *
        splitGram ϱ (middleGram (κ := X) (Φ.embedding v N)) *
        (besselFrameDilation (X := X) (r v) : Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) ℂ) =
      splitGram ϱ (middleGram (κ := X) (1 : ℂ)) := by
  rw [star_eq_conjTranspose, besselFrameDilation_conjTranspose_mul_mul (r v) (hr_self v),
    hr_last v]

/-- **The archimedean unitary group `G_∞(s)` as a product of normalised split unitary groups.**
Composes `V.infiniteSplitCoords Y`, the CM-type place decomposition, and conjugation by
`besselFrameDilation (r v)` at each infinite place `v`. -/
def infiniteSplitPlaceEquiv :
    infiniteAdelicUnitaryGroup E s ≃ₜ*
      (InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := X) (1 : ℂ)))) :=
  (V.infiniteSplitCoordsPiEquiv Y Φ).trans <| ContinuousMulEquiv.piCongrRight fun v ↦
    let h := star_besselFrameDilation_mul_splitGram_mul (X := X) Φ r hr_self hr_last v
    let x : GL (BesselIndex ϱ X) ℂ := besselFrameDilation (r v)
    { __ := unitaryGroupOf.frameEquiv h
      continuous_toFun := Continuous.subgroupHom (φ := (MulAut.conj x⁻¹).toMonoidHom)
        (IsTopologicalGroup.continuous_conj x⁻¹)
        (ψ := (unitaryGroupOf.frameEquiv h).toMonoidHom) fun g ↦ by simp [x]
      continuous_invFun := Continuous.subgroupHom (φ := (MulAut.conj x).toMonoidHom)
        (IsTopologicalGroup.continuous_conj x)
        (ψ := (unitaryGroupOf.frameEquiv h).symm.toMonoidHom) fun g ↦ by simp [x] }

private theorem infiniteSplitPlaceEquiv_apply (g : infiniteAdelicUnitaryGroup E s)
    (v : InfinitePlace E) :
    V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last g v =
      unitaryGroupOf.frameEquiv
        (star_besselFrameDilation_mul_splitGram_mul (X := X) Φ r hr_self hr_last v)
        (V.infiniteSplitCoordsPiEquiv Y Φ g v) :=
  ContinuousMulEquiv.piCongrRight_apply _ _ v

/-- Matrix formula for `infiniteSplitPlaceEquiv`: at each infinite place `v`, it maps
`V.infiniteSplitCoords Y (ofInfinite E s g)` into `ℂ` via `Φ_v` and conjugates by
`besselFrameDilation (r v)`. -/
theorem coe_infiniteSplitPlaceEquiv (g : infiniteAdelicUnitaryGroup E s) (v : InfinitePlace E) :
    ((V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last g v : GL (BesselIndex ϱ X) ℂ) :
        Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) ℂ) =
      (((besselFrameDilation (X := X) (r v))⁻¹ : GL (BesselIndex ϱ X) ℂ) :
        Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) ℂ) *
        ((V.infiniteSplitCoords Y (ofInfinite E s g) :
          GL (BesselIndex ϱ X) (InfiniteAdeleRing E)) :
          Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) (InfiniteAdeleRing E)).map
          (Φ.infiniteAdeleToComplex v) *
        ((besselFrameDilation (X := X) (r v) : GL (BesselIndex ϱ X) ℂ) :
          Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) ℂ) := by
  rw [infiniteSplitPlaceEquiv_apply, unitaryGroupOf.coe_frameEquiv, Units.val_mul, Units.val_mul,
    coe_infiniteSplitCoordsPiEquiv]

/-! ### The archimedean Bessel subgroup `R_∞` as a product over the infinite places -/

/-- An element `g ∈ G_∞(s)` lies in `R_∞ = V.besselInfinite Y` if and only if its component under
`infiniteSplitPlaceEquiv` lies in `besselS ϱ (middleGram 1)` at every infinite place. -/
theorem mem_besselInfinite_iff_forall_infiniteSplitPlaceEquiv_mem_besselS
    {g : infiniteAdelicUnitaryGroup E s} :
    g ∈ V.besselInfinite Y ↔
      ∀ v, V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last g v ∈
        besselS ϱ (middleGram (κ := X) (1 : ℂ)) := by
  have hfin : V.finiteSplitCoords Y (ofInfinite E s g) = 1 := by
    rw [finiteSplitCoords_apply, finiteGradedCoords_ofInfinite, map_one]
  rw [mem_besselInfinite_iff, mem_besselGroup_iff_splitCoords_mem_besselS, hfin,
    and_iff_left (one_mem _)]
  have hplace (v : InfinitePlace E) :
      V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last g v ∈ besselS ϱ (middleGram (κ := X) 1) ↔
        V.infiniteSplitCoordsPiEquiv Y Φ g v ∈ besselS ϱ (middleGram (Φ.embedding v N)) := by
    rw [infiniteSplitPlaceEquiv_apply]
    exact frameEquiv_besselFrameDilation_mem_besselS_iff _
  simp only [hplace, mem_partialUnitriangularSubgroup, coe_infiniteSplitCoordsPiEquiv,
    Matrix.map_apply, lt_irrefl, or_false, and_imp]
  constructor
  · intro h v i j hle hf hl
    rw [h i j hle hf hl]
    rcases eq_or_ne i j with rfl | hne
    · simp
    · simp [hne]
  · intro h i j hle hf hl
    apply Φ.infiniteAdeleHomeomorphPi.injective
    funext v
    rw [Φ.infiniteAdeleHomeomorphPi_apply, h v i j hle hf hl, Φ.infiniteAdeleHomeomorphPi_apply]
    rcases eq_or_ne i j with rfl | hne
    · simp
    · simp [hne]

/-- **The archimedean Bessel subgroup `R_∞` is the product of the local Bessel subgroups `S` over
the infinite places**, as a topological group. -/
def besselInfinitePlaceEquiv :
    V.besselInfinite Y ≃ₜ*
      (InfinitePlace E → besselS ϱ (middleGram (κ := X) (1 : ℂ))) :=
  ((V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last).ofSubgroups _
    (Subgroup.pi Set.univ fun _ ↦ besselS ϱ (middleGram (κ := X) (1 : ℂ))) <| by
      rw [MulEquiv.toMonoidHom_eq_coe]
      refine Subgroup.map_equiv_eq_of_forall_mem_iff _ fun g ↦ ?_
      rw [V.mem_besselInfinite_iff_forall_infiniteSplitPlaceEquiv_mem_besselS Y Φ r hr_self hr_last]
      simp only [Subgroup.mem_pi, Set.mem_univ, true_imp_iff, ContinuousMulEquiv.toMulEquiv_eq_coe,
        ContinuousMulEquiv.coe_toMulEquiv]).trans
    (Subgroup.piContinuousMulEquiv _)

/-- The underlying element of `G₁` at `v` of `besselInfinitePlaceEquiv g v` is
`infiniteSplitPlaceEquiv g v`. -/
@[simp]
theorem coe_besselInfinitePlaceEquiv (g : V.besselInfinite Y) (v : InfinitePlace E) :
    (V.besselInfinitePlaceEquiv Y Φ r hr_self hr_last g v :
        unitaryGroupOf (splitGram ϱ (middleGram (κ := X) (1 : ℂ)))) =
      V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last g.val v := by
  rw [besselInfinitePlaceEquiv, ContinuousMulEquiv.trans_apply,
    Subgroup.coe_piContinuousMulEquiv_apply, ContinuousMulEquiv.coe_ofSubgroups_apply]

/-! ### Compatibility with the Levi projection and the additive character -/

/-- The local Levi projection `besselSProj ϱ X 1` at `v` of `besselInfinitePlaceEquiv g v` equals
the global Levi component `V.besselLeviAt Y Φ v g`. -/
@[simp]
theorem besselSProj_besselInfinitePlaceEquiv (g : V.besselInfinite Y) (v : InfinitePlace E) :
    besselSProj ϱ X 1 (V.besselInfinitePlaceEquiv Y Φ r hr_self hr_last g v) =
      V.besselLeviAt Y Φ v g := by
  ext i j
  rw [coe_besselSProj, submatrix_apply, coe_besselInfinitePlaceEquiv,
    V.coe_infiniteSplitPlaceEquiv Y Φ r hr_self hr_last, coe_besselLeviAt, Φ.coe_unitaryAt,
    infinitePart_besselLevi]
  rw [coe_inv_of_coe_eq_diagonal (besselFrameDilation_coe (r v)), besselFrameDilation_coe,
    mul_diagonal, diagonal_mul]
  simp only [Pi.inv_apply, Sum.elim_inr, Sum.elim_inl, inv_one, one_mul, mul_one, Matrix.map_apply]
  have hgrad :
      ((V.infiniteSplitCoords Y (ofInfinite E s g.val) :
        GL (BesselIndex ϱ X) (InfiniteAdeleRing E)) :
        Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) (InfiniteAdeleRing E))
        (.inr (.inl (.inl i))) (.inr (.inl (.inl j))) =
      ((V.infiniteGradedCoords Y (ofInfinite E s g.val) :
        GL (X ⊕ Fin (2 * ϱ + 1)) (InfiniteAdeleRing E)) :
        Matrix (X ⊕ Fin (2 * ϱ + 1)) (X ⊕ Fin (2 * ϱ + 1)) (InfiniteAdeleRing E))
        (.inl i) (.inl j) := by
    simp [infiniteSplitCoords_apply, Grading.coe_unitaryGroupEquiv_symm,
      splitGramGrading_indexEquiv]
  rw [hgrad]
  simp [coe_unitaryEquivOfEq_symm, Matrix.toBlocks₁₁]

/-- When the consecutive frame-scale ratios at `v` are `-2πi Φ_v(c_scale)`, the local simple-root
sum at `v` of `infiniteSplitPlaceEquiv g v` is `-2πi Φ_v(c_scale)` times the `Φ_v`-image of the
infinite simple-root sum of `g`. -/
theorem besselSimpleRootSum_infiniteSplitPlaceEquiv {c_scale : E}
    (hr_ratio : ∀ v (a : Fin ϱ),
      (r v a.succ : ℂ) / (r v a.castSucc : ℂ) = -2 * Real.pi * Complex.I * Φ.embedding v c_scale)
    (g : infiniteAdelicUnitaryGroup E s) (v : InfinitePlace E) :
    TauCeti.besselSimpleRootSum (V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last g v) =
      -2 * Real.pi * Complex.I * Φ.embedding v c_scale *
        Φ.infiniteAdeleToComplex v
          (TauCeti.besselSimpleRootSum (V.infiniteSplitCoords Y (ofInfinite E s g))) := by
  rw [TauCeti.besselSimpleRootSum_def, TauCeti.besselSimpleRootSum_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [V.coe_infiniteSplitPlaceEquiv Y Φ r hr_self hr_last, mul_besselFrameDilation_apply,
    coe_inv_of_coe_eq_diagonal (besselFrameDilation_coe (r v)), diagonal_mul, ← hr_ratio v a,
    Matrix.map_apply, besselFrame_castSucc, Pi.inv_apply, Sum.elim_inl, div_eq_inv_mul]
  ring

/-- **Factorisation of the inverse adelic Bessel character.** When the consecutive frame-scale
ratios at each infinite place `v` are `-2πi Φ_v(c_scale)`, the product over `v` of the local
characters `besselAddChar (-σ(g_v))` equals the inverse of the standard adelic character at
`c_scale * V.besselSimpleRootSum Y (ofInfinite E s g)`. -/
theorem prod_besselAddChar_neg_besselSimpleRootSum_infiniteSplitPlaceEquiv {c_scale : E}
    (hr_ratio : ∀ v (a : Fin ϱ),
      (r v a.succ : ℂ) / (r v a.castSucc : ℂ) = -2 * Real.pi * Complex.I * Φ.embedding v c_scale)
    (g : infiniteAdelicUnitaryGroup E s) :
    ∏ v : InfinitePlace E,
        besselAddChar (-TauCeti.besselSimpleRootSum
          (V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last g v)) =
      ((GlobalNumberFields.adeleAddChar E
        (algebraMap E 𝔸[E] c_scale * V.besselSimpleRootSum Y (ofInfinite E s g)) : Circle) :
        ℂ)⁻¹ := by
  set z : 𝔸[E] := algebraMap E 𝔸[E] c_scale * V.besselSimpleRootSum Y (ofInfinite E s g)
  have hz_fin : z.2 = 0 := by
    have hfin : V.finiteSplitCoords Y (ofInfinite E s g) = 1 := by
      rw [finiteSplitCoords_apply, finiteGradedCoords_ofInfinite, map_one]
    simp [z, besselSimpleRootSum_apply, hfin]
  have hz_re (v : InfinitePlace E) :
      (Φ.infiniteAdeleToComplex v z.1).re =
        (InfinitePlace.Completion.extensionEmbedding v (z.1 v)).re := by
    rw [CMType.infiniteAdeleToComplex_apply, CMType.re_completionEmbedding]
  have hterm (v : InfinitePlace E) :
      besselAddChar (-TauCeti.besselSimpleRootSum
        (V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last g v)) =
        Complex.exp (2 * Real.pi * Complex.I *
          (2 * (InfinitePlace.Completion.extensionEmbedding v (z.1 v)).re : ℝ)) := by
    rw [V.besselSimpleRootSum_infiniteSplitPlaceEquiv Y Φ r hr_self hr_last hr_ratio g v,
      besselAddChar_apply]
    have hw : -(-2 * Real.pi * Complex.I * Φ.embedding v c_scale *
        Φ.infiniteAdeleToComplex v
          (TauCeti.besselSimpleRootSum (V.infiniteSplitCoords Y (ofInfinite E s g)))) =
        2 * Real.pi * Complex.I * Φ.infiniteAdeleToComplex v z.1 := by
      have hz1 : Φ.infiniteAdeleToComplex v z.1 = Φ.embedding v c_scale *
          Φ.infiniteAdeleToComplex v
            (TauCeti.besselSimpleRootSum (V.infiniteSplitCoords Y (ofInfinite E s g))) := by
        simp [z, besselSimpleRootSum_apply]
      rw [hz1]
      ring
    rw [hw, ← hz_re v]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    have hadd : Φ.infiniteAdeleToComplex v z.1 + conj (Φ.infiniteAdeleToComplex v z.1) =
        ((2 * (Φ.infiniteAdeleToComplex v z.1).re : ℝ) : ℂ) := by
      rw [Complex.add_conj]
    linear_combination 2 * Real.pi * Complex.I * hadd
  simp only [hterm, ← Complex.exp_sum, GlobalNumberFields.adeleAddChar_apply_of_isTotallyComplex,
    hz_fin, AddChar.map_zero_eq_one, mul_one, Real.fourierChar_apply, ← Complex.exp_neg]
  congr 1
  push_cast
  simp only [mul_neg, neg_mul, neg_neg, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

/-! ### Multilinear maps of local Bessel averages as an integral over `R_∞` -/

/-- **A multilinear map of local Bessel averages as one integral over `R_∞`.** Let `ν_v` be Haar
measures on the local Bessel subgroup `S = besselS ϱ (middleGram 1)` and `μ` a Haar measure on
`R_∞ = V.besselInfinite Y`. When the frame-dilation scales satisfy the consecutive-ratio condition
for `c_scale ∈ E`, there is a constant `C > 0` such that any continuous multilinear map `L` applied
to local Bessel averages at the infinite places equals `C` times a single integral over `R_∞`,
with the inverse adelic Bessel character factored out and the local unitary representations
evaluated on `V.besselLeviAt Y Φ v`. -/
theorem exists_apply_besselAverage_eq_smul_integral_besselInfinite {c_scale : E}
    (hr_ratio : ∀ v (a : Fin ϱ),
      (r v a.succ : ℂ) / (r v a.castSucc : ℂ) = -2 * Real.pi * Complex.I * Φ.embedding v c_scale)
    {F : InfinitePlace E → Type*} [∀ v, NormedAddCommGroup (F v)] [∀ v, NormedSpace ℂ (F v)]
    [∀ v, CompleteSpace (F v)] {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [CompleteSpace M]
    [MeasurableSpace (besselS ϱ (middleGram (κ := X) (1 : ℂ)))]
    [BorelSpace (besselS ϱ (middleGram (κ := X) (1 : ℂ)))]
    (ν : InfinitePlace E → Measure (besselS ϱ (middleGram (κ := X) (1 : ℂ))))
    [∀ v, (ν v).IsHaarMeasure]
    [MeasurableSpace (V.besselInfinite Y)] [BorelSpace (V.besselInfinite Y)]
    (μ : Measure (V.besselInfinite Y)) [μ.IsHaarMeasure] :
    ∃ C : NNReal, 0 < C ∧
      ∀ (L : ContinuousMultilinearMap ℂ F M)
        (π : ∀ v : InfinitePlace E, unitaryGroup X ℂ →* (F v ≃ₗᵢ[ℂ] F v))
        (k : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := X) (1 : ℂ))) → ℂ)
        (u : ∀ v, F v)
        (x y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := X) (1 : ℂ)))),
        (∀ v, Integrable (fun q : besselS ϱ (middleGram (κ := X) (1 : ℂ)) ↦
            k v ((x v)⁻¹ * q.val * y v) • besselSRepresentation (π v) q⁻¹ (u v)) (ν v)) →
          L (fun v ↦ besselAverage (ν v) (besselS ϱ (middleGram (κ := X) (1 : ℂ))).subtype
              (besselSRepresentation (π v)) (k v) (u v) (x v) (y v)) =
            C • ∫ g : V.besselInfinite Y,
              ((GlobalNumberFields.adeleAddChar E
                (algebraMap E 𝔸[E] c_scale * V.besselSimpleRootSum Y (ofInfinite E s g.val)) :
                Circle) : ℂ)⁻¹ •
              L (fun v ↦
                k v ((x v)⁻¹ * V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last g.val v * y v) •
                (π v (V.besselLeviAt Y Φ v g))⁻¹ (u v)) ∂μ := by
  have : LocallyCompactSpace (besselS ϱ (middleGram (κ := X) (1 : ℂ))) :=
    (Matrix.isClosed_partialUnitriangularSubgroup (middleGram (κ := X) (1 : ℂ))
      (ϱ + 1)).isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨C, hC, h_int⟩ := TauCeti.exists_apply_besselAverage_eq_smul_integral
    (G := fun _ ↦ unitaryGroupOf (splitGram ϱ (middleGram (κ := X) (1 : ℂ))))
    (E := F) (F := M) (V.besselInfinitePlaceEquiv Y Φ r hr_self hr_last) ν μ
  refine ⟨C, hC, fun L π k u x y h_integ ↦ ?_⟩
  rw [h_int L (fun _ ↦ (besselS ϱ (middleGram (κ := X) (1 : ℂ))).subtype)
    (fun v ↦ besselSRepresentation (π v)) k u x y h_integ]
  congr 1
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  have h_fac (v : InfinitePlace E) :
      k v ((x v)⁻¹ * (V.besselInfinitePlaceEquiv Y Φ r hr_self hr_last g v).val * y v) •
        besselSRepresentation (π v)
          (V.besselInfinitePlaceEquiv Y Φ r hr_self hr_last g v)⁻¹ (u v) =
      besselAddChar (-TauCeti.besselSimpleRootSum
          (V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last g.val v)) •
        (k v ((x v)⁻¹ * V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last g.val v * y v) •
          (π v (V.besselLeviAt Y Φ v g))⁻¹ (u v)) := by
    rw [besselSRepresentation_apply, Subgroup.coe_inv,
      TauCeti.besselSimpleRootSum_inv
        (V.besselInfinitePlaceEquiv Y Φ r hr_self hr_last g v).property,
      map_inv, V.besselSProj_besselInfinitePlaceEquiv Y Φ r hr_self hr_last, map_inv,
      coe_besselInfinitePlaceEquiv, smul_comm]
  have h_fun :
      (fun v : InfinitePlace E ↦
        k v ((x v)⁻¹ * (V.besselInfinitePlaceEquiv Y Φ r hr_self hr_last g v).val * y v) •
          besselSRepresentation (π v)
            (V.besselInfinitePlaceEquiv Y Φ r hr_self hr_last g v)⁻¹ (u v)) =
      (fun v : InfinitePlace E ↦
        besselAddChar (-TauCeti.besselSimpleRootSum
            (V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last g.val v)) •
          (k v ((x v)⁻¹ * V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last g.val v * y v) •
            (π v (V.besselLeviAt Y Φ v g))⁻¹ (u v))) :=
    funext h_fac
  dsimp only [Subgroup.coe_subtype]
  rw [h_fun, L.map_smul_univ,
    V.prod_besselAddChar_neg_besselSimpleRootSum_infiniteSplitPlaceEquiv Y Φ r hr_self hr_last
      hr_ratio g.val]

end FrameDilation

end TauCeti.FramedHermitianSpace
