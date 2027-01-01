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
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Pi
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.RootSum
import TauCeti.NumberTheory.NumberField.CMField.AddChar
import TauCeti.Topology.Algebra.Group.Equiv.Pi
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Grading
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
group isomorphism (with `G₁ = U(splitGram ϱ (middleGram 1))` over `ℂ`)

`G_∞(s) ≃ₜ* ∀ v : InfinitePlace E, G₁`

(`TauCeti.FramedHermitianSpace.infiniteSplitPlaceEquiv`). An element `g ∈ G_∞(s)` lies in the
archimedean Bessel subgroup `R_∞ = V.besselInfinite Y` if and only if its component at every
infinite place lies in the local Bessel subgroup `S = besselS ϱ (middleGram 1)`
(`mem_besselInfinite_iff_forall_infiniteSplitPlaceEquiv_mem_besselS`), giving a topological group
isomorphism `R_∞ ≃ₜ* ∀ v, S` (`besselInfinitePlaceEquiv`).

Under this isomorphism:

* The local Levi projection `besselSProj ϱ X 1` at `v` recovers the `Φ_v`-component
  `V.besselLeviAt Y Φ v` of the global Levi projection `V.besselLevi Y`
  (`besselSProj_besselInfinitePlaceEquiv`).
* When the consecutive frame-scale ratios satisfy
  `r v a.succ / r v a.castSucc = -2πi Φ_v(c_scale.1)` for an adele `c_scale ∈ 𝔸[E]`, the product
  over `v` of the local characters `besselAddChar (-σ(g_v))` equals the inverse of the standard
  adelic character `adeleAddChar E (c_scale * V.besselSimpleRootSum Y (ofInfinite E s g))`
  (`prod_besselAddChar_neg_besselSimpleRootSum_infiniteSplitPlaceEquiv`).
* Under the same ratio condition, applying `TauCeti.exists_apply_besselAverage_eq_smul_integral`
  turns any continuous multilinear map from complex Banach spaces to a complex Banach space,
  applied to local Bessel averages at the infinite places with integrable local integrands, into a
  single integral over `R_∞` against its Haar measure, up to a positive constant `C`
  (`exists_apply_besselAverage_eq_smul_integral_besselInfinite`).

## Main definitions

* `TauCeti.FramedHermitianSpace.infiniteSplitCoordsEquiv`: the unnormalised split-form coordinate
  isomorphism `G_∞(s) ≃ₜ* U(splitGram ϱ (middleGram N))(E_∞)`.
* `TauCeti.FramedHermitianSpace.infiniteSplitCoordsPiEquiv`: the unnormalised place-product
  isomorphism `G_∞(s) ≃ₜ* ∏_v U(splitGram ϱ (middleGram (Φ_v(N))))`.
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

/-! ### The normalised split-coordinate isomorphism over the infinite places -/

/-- The finite split-form coordinates of an archimedean element `(g, 1)` are trivial. -/
@[simp]
theorem finiteSplitCoords_ofInfinite (g : infiniteAdelicUnitaryGroup E s) :
    V.finiteSplitCoords Y (ofInfinite E s g) = 1 := by
  rw [finiteSplitCoords_apply, finiteGradedCoords_ofInfinite, map_one]

/-- The split-form coordinates on `G_∞(s)` as an isomorphism of topological groups onto
`U(splitGram ϱ (middleGram N))(E_∞)`. -/
def infiniteSplitCoordsEquiv :
    infiniteAdelicUnitaryGroup E s ≃ₜ*
      unitaryGroupOf
        (splitGram ϱ (middleGram (κ := X) (algebraMap E (InfiniteAdeleRing E) N))) :=
  (V.infiniteGradedCoordsEquiv Y).trans
    (splitGramGrading X ϱ
      (algebraMap E (InfiniteAdeleRing E) N)).unitaryGroupContinuousMulEquiv.symm

/-- `V.infiniteSplitCoordsEquiv Y g` is `V.infiniteSplitCoords Y (ofInfinite E s g)`. -/
@[simp]
theorem infiniteSplitCoordsEquiv_apply (g : infiniteAdelicUnitaryGroup E s) :
    V.infiniteSplitCoordsEquiv Y g = V.infiniteSplitCoords Y (ofInfinite E s g) := by
  rw [infiniteSplitCoordsEquiv, ContinuousMulEquiv.trans_apply,
    Grading.coe_unitaryGroupContinuousMulEquiv_symm, infiniteGradedCoordsEquiv_apply,
    infiniteSplitCoords_apply]

/-- The inverse of `V.infiniteSplitCoordsEquiv Y` embeds `(u, 1)` via `V.ofGradedCoords Y` and
takes its infinite part. -/
theorem infiniteSplitCoordsEquiv_symm_apply
    (u : unitaryGroupOf
      (splitGram ϱ (middleGram (κ := X) (algebraMap E (InfiniteAdeleRing E) N)))) :
    (V.infiniteSplitCoordsEquiv Y).symm u =
      infinitePart E s (V.ofGradedCoords Y ((splitGramGrading X ϱ _).unitaryGroupEquiv u, 1)) := by
  rw [infiniteSplitCoordsEquiv, ContinuousMulEquiv.symm_trans_apply, ContinuousMulEquiv.symm_symm,
    Grading.coe_unitaryGroupContinuousMulEquiv, infiniteGradedCoordsEquiv_symm_apply]

/-- The infinite split-form coordinates of `(V.infiniteSplitCoordsEquiv Y).symm u` are `u`. -/
@[simp]
theorem infiniteSplitCoords_ofInfinite_infiniteSplitCoordsEquiv_symm
    (u : unitaryGroupOf
      (splitGram ϱ (middleGram (κ := X) (algebraMap E (InfiniteAdeleRing E) N)))) :
    V.infiniteSplitCoords Y (ofInfinite E s ((V.infiniteSplitCoordsEquiv Y).symm u)) = u := by
  rw [← infiniteSplitCoordsEquiv_apply, ContinuousMulEquiv.apply_symm_apply]

/-- `(V.infiniteSplitCoordsEquiv Y).symm` recovers `g` from the infinite split-form coordinates of
`(g, 1)`. -/
@[simp]
theorem infiniteSplitCoordsEquiv_symm_infiniteSplitCoords_ofInfinite
    (g : infiniteAdelicUnitaryGroup E s) :
    (V.infiniteSplitCoordsEquiv Y).symm (V.infiniteSplitCoords Y (ofInfinite E s g)) = g := by
  rw [← infiniteSplitCoordsEquiv_apply, ContinuousMulEquiv.symm_apply_apply]

/-- The components of the split-form coordinates at the infinite places, read in `ℂ` through `Φ`,
as an isomorphism of topological groups. -/
def infiniteSplitCoordsPiEquiv (Φ : CMType E) :
    infiniteAdelicUnitaryGroup E s ≃ₜ*
      ∀ v : InfinitePlace E,
        unitaryGroupOf (splitGram ϱ (middleGram (κ := X) (Φ.embedding v N))) :=
  (V.infiniteSplitCoordsEquiv Y).trans <|
    unitaryGroupOf.piContinuousMulEquiv (RingEquiv.piCongrRight Φ.completionRingEquiv)
      (continuous_pi fun v ↦ (Φ.continuous_infiniteAdeleToComplex v).congr fun a ↦
        (Φ.piCongrRight_completionRingEquiv_apply a v).symm)
      (continuous_pi fun v ↦
        (Φ.continuous_completionRingEquiv_symm v).comp (continuous_apply v))
      (fun a v ↦ by
        rw [Φ.piCongrRight_completionRingEquiv_apply, Φ.piCongrRight_completionRingEquiv_apply,
          Φ.infiniteAdeleToComplex_star v a])
      (fun v ↦ by
        rw [funext (Φ.piCongrRight_completionRingEquiv_apply · v), map_splitGram, map_middleGram,
          Φ.infiniteAdeleToComplex_algebraMap])

/-- The matrix of `V.infiniteSplitCoordsPiEquiv Y Φ g v` is the entrywise `Φ_v`-image of
`V.infiniteSplitCoords Y (ofInfinite E s g)`. -/
@[simp]
theorem coe_infiniteSplitCoordsPiEquiv (Φ : CMType E) (g : infiniteAdelicUnitaryGroup E s)
    (v : InfinitePlace E) :
    ((V.infiniteSplitCoordsPiEquiv Y Φ g v : GL (BesselIndex ϱ X) ℂ) :
        Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) ℂ) =
      ((V.infiniteSplitCoords Y (ofInfinite E s g) :
        GL (BesselIndex ϱ X) (InfiniteAdeleRing E)) :
        Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) (InfiniteAdeleRing E)).map
        (Φ.infiniteAdeleToComplex v) := by
  ext i j
  rw [infiniteSplitCoordsPiEquiv, ContinuousMulEquiv.trans_apply,
    unitaryGroupOf.coe_piContinuousMulEquiv, unitaryGroupOf.coe_piEquiv_apply,
    infiniteSplitCoordsEquiv_apply]
  exact Φ.piCongrRight_completionRingEquiv_apply _ v

/-- The `Φ_v`-image of the split-form coordinates of `(V.infiniteSplitCoordsPiEquiv Y Φ).symm u`
is `u v`. -/
@[simp]
theorem coe_infiniteSplitCoords_ofInfinite_infiniteSplitCoordsPiEquiv_symm (Φ : CMType E)
    (u : ∀ v : InfinitePlace E,
      unitaryGroupOf (splitGram ϱ (middleGram (κ := X) (Φ.embedding v N))))
    (v : InfinitePlace E) :
    ((V.infiniteSplitCoords Y (ofInfinite E s ((V.infiniteSplitCoordsPiEquiv Y Φ).symm u)) :
        GL (BesselIndex ϱ X) (InfiniteAdeleRing E)) :
        Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) (InfiniteAdeleRing E)).map
        (Φ.infiniteAdeleToComplex v) =
      ((u v : GL (BesselIndex ϱ X) ℂ) : Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) ℂ) := by
  rw [← V.coe_infiniteSplitCoordsPiEquiv Y Φ, ContinuousMulEquiv.apply_symm_apply]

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
@[simp]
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

/-- The `Φ_v`-image of the split-form coordinates of
`(V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last).symm u` conjugates `u v` by
`(besselFrameDilation (r v))⁻¹`. -/
@[simp]
theorem coe_infiniteSplitCoords_ofInfinite_infiniteSplitPlaceEquiv_symm
    (u : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := X) (1 : ℂ))))
    (v : InfinitePlace E) :
    ((V.infiniteSplitCoords Y
        (ofInfinite E s ((V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last).symm u)) :
        GL (BesselIndex ϱ X) (InfiniteAdeleRing E)) :
        Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) (InfiniteAdeleRing E)).map
        (Φ.infiniteAdeleToComplex v) =
      ((besselFrameDilation (X := X) (r v) : GL (BesselIndex ϱ X) ℂ) :
        Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) ℂ) *
        ((u v : GL (BesselIndex ϱ X) ℂ) : Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) ℂ) *
        (((besselFrameDilation (X := X) (r v))⁻¹ : GL (BesselIndex ϱ X) ℂ) :
          Matrix (BesselIndex ϱ X) (BesselIndex ϱ X) ℂ) := by
  have h := V.coe_infiniteSplitPlaceEquiv Y Φ r hr_self hr_last
    ((V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last).symm u) v
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
    Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-! ### The archimedean Bessel subgroup `R_∞` as a product over the infinite places -/

/-- An element `g ∈ G_∞(s)` lies in `R_∞ = V.besselInfinite Y` if and only if its component under
`infiniteSplitPlaceEquiv` lies in `besselS ϱ (middleGram 1)` at every infinite place. -/
theorem mem_besselInfinite_iff_forall_infiniteSplitPlaceEquiv_mem_besselS
    {g : infiniteAdelicUnitaryGroup E s} :
    g ∈ V.besselInfinite Y ↔
      ∀ v, V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last g v ∈
        besselS ϱ (middleGram (κ := X) (1 : ℂ)) := by
  rw [mem_besselInfinite_iff, mem_besselGroup_iff_splitCoords_mem_besselS,
    finiteSplitCoords_ofInfinite, and_iff_left (one_mem _)]
  have hplace (v : InfinitePlace E) :
      V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last g v ∈ besselS ϱ (middleGram (κ := X) 1) ↔
        V.infiniteSplitCoordsPiEquiv Y Φ g v ∈ besselS ϱ (middleGram (Φ.embedding v N)) := by
    rw [infiniteSplitPlaceEquiv_apply]
    exact frameEquiv_besselFrameDilation_mem_partialUnitriangularSubgroup_iff _
  have hpi := mem_partialUnitriangularSubgroup_iff_forall_piEquiv (R := InfiniteAdeleRing E)
    (l := ϱ + 1) (e := RingEquiv.piCongrRight Φ.completionRingEquiv)
    (T' := fun v ↦ middleGram (κ := X) (Φ.embedding v N))
    (fun a v ↦ by
      rw [Φ.piCongrRight_completionRingEquiv_apply, Φ.piCongrRight_completionRingEquiv_apply,
        Φ.infiniteAdeleToComplex_star v a])
    (fun v ↦ by
      rw [funext (Φ.piCongrRight_completionRingEquiv_apply · v), map_middleGram,
        Φ.infiniteAdeleToComplex_algebraMap])
    (V.infiniteSplitCoords Y (ofInfinite E s g))
  simpa only [hplace, besselS, infiniteSplitCoordsPiEquiv, ContinuousMulEquiv.trans_apply,
    unitaryGroupOf.coe_piContinuousMulEquiv, infiniteSplitCoordsEquiv_apply] using hpi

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

/-- The underlying element of `unitaryGroupOf (splitGram ϱ (middleGram 1))` at `v` of
`besselInfinitePlaceEquiv g v` is `infiniteSplitPlaceEquiv g v`. -/
@[simp]
theorem coe_besselInfinitePlaceEquiv (g : V.besselInfinite Y) (v : InfinitePlace E) :
    (V.besselInfinitePlaceEquiv Y Φ r hr_self hr_last g v :
        unitaryGroupOf (splitGram ϱ (middleGram (κ := X) (1 : ℂ)))) =
      V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last g.val v := by
  rw [besselInfinitePlaceEquiv, ContinuousMulEquiv.trans_apply,
    Subgroup.coe_piContinuousMulEquiv_apply, ContinuousMulEquiv.coe_ofSubgroups_apply]

/-- The underlying element of `G_∞(s)` of `(besselInfinitePlaceEquiv).symm u` is
`(infiniteSplitPlaceEquiv).symm (fun v ↦ (u v).val)`. -/
@[simp]
theorem coe_besselInfinitePlaceEquiv_symm
    (u : InfinitePlace E → besselS ϱ (middleGram (κ := X) (1 : ℂ))) :
    (((V.besselInfinitePlaceEquiv Y Φ r hr_self hr_last).symm u : V.besselInfinite Y) :
        infiniteAdelicUnitaryGroup E s) =
      (V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last).symm fun v ↦ (u v).val := by
  apply (V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last).injective
  ext v : 1
  rw [ContinuousMulEquiv.apply_symm_apply, ← V.coe_besselInfinitePlaceEquiv Y Φ r hr_self hr_last,
    ContinuousMulEquiv.apply_symm_apply]

/-! ### Compatibility with the Levi projection and the additive character -/

/-- The local Levi projection `besselSProj ϱ X 1` at `v` of `besselInfinitePlaceEquiv g v` equals
the global Levi component `V.besselLeviAt Y Φ v g`. -/
@[simp]
theorem besselSProj_besselInfinitePlaceEquiv (g : V.besselInfinite Y) (v : InfinitePlace E) :
    besselSProj ϱ X 1 (V.besselInfinitePlaceEquiv Y Φ r hr_self hr_last g v) =
      V.besselLeviAt Y Φ v g := by
  ext i j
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
  rw [coe_besselSProj, submatrix_apply, coe_besselInfinitePlaceEquiv,
    V.coe_infiniteSplitPlaceEquiv Y Φ r hr_self hr_last, coe_besselLeviAt, Φ.coe_unitaryAt,
    infinitePart_besselLevi]
  simp [besselFrameDilation_coe, hgrad, coe_unitaryEquivOfEq_symm, Matrix.toBlocks₁₁]

/-- When the consecutive frame-scale ratios at an infinite place `v` all equal `t`, the local
simple-root sum at `v` of `infiniteSplitPlaceEquiv g v` is `t` times the `Φ_v`-image of the
infinite simple-root sum of `g`. -/
theorem besselSimpleRootSum_infiniteSplitPlaceEquiv (v : InfinitePlace E) {t : ℂ}
    (hr_ratio : ∀ a : Fin ϱ, (r v a.succ : ℂ) / (r v a.castSucc : ℂ) = t)
    (g : infiniteAdelicUnitaryGroup E s) :
    TauCeti.besselSimpleRootSum (V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last g v) =
      t * Φ.infiniteAdeleToComplex v
        (TauCeti.besselSimpleRootSum (V.infiniteSplitCoords Y (ofInfinite E s g))) := by
  rw [TauCeti.besselSimpleRootSum_def]
  simp only [V.coe_infiniteSplitPlaceEquiv Y Φ r hr_self hr_last]
  exact sum_inv_besselFrameDilation_mul_mul_apply_besselFrame
    (V.infiniteSplitCoords Y (ofInfinite E s g)) (Φ.infiniteAdeleToComplex v) (r v) fun a ↦ by
      rw [Units.val_inv_eq_inv_val, ← div_eq_inv_mul, hr_ratio a]

/-- **Factorisation of the inverse adelic Bessel character.** When the consecutive frame-scale
ratios at each infinite place `v` are `-2πi Φ_v(c_scale.1)` for an adele `c_scale ∈ 𝔸[E]`, the
product over `v` of the local characters `besselAddChar (-σ(g_v))` equals the inverse of the
standard adelic character at `c_scale * V.besselSimpleRootSum Y (ofInfinite E s g)`. -/
theorem prod_besselAddChar_neg_besselSimpleRootSum_infiniteSplitPlaceEquiv {c_scale : 𝔸[E]}
    (hr_ratio : ∀ v (a : Fin ϱ),
      (r v a.succ : ℂ) / (r v a.castSucc : ℂ) =
        -2 * Real.pi * Complex.I * Φ.infiniteAdeleToComplex v c_scale.1)
    (g : infiniteAdelicUnitaryGroup E s) :
    ∏ v : InfinitePlace E,
        besselAddChar (-TauCeti.besselSimpleRootSum
          (V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last g v)) =
      ((GlobalNumberFields.adeleAddChar E
        (c_scale * V.besselSimpleRootSum Y (ofInfinite E s g)) : Circle) : ℂ)⁻¹ := by
  set z : 𝔸[E] := c_scale * V.besselSimpleRootSum Y (ofInfinite E s g)
  have hz_fin : z.2 = 0 := by simp [z, besselSimpleRootSum_apply]
  rw [GlobalNumberFields.adeleAddChar_apply, hz_fin, AddChar.map_zero_eq_one, mul_one,
    ← Φ.prod_exp_two_pi_I_mul_sub_conj_eq_infiniteAdeleAddChar_inv z.1]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [besselAddChar_apply]
  have hz1 : Φ.infiniteAdeleToComplex v z.1 = Φ.infiniteAdeleToComplex v c_scale.1 *
      Φ.infiniteAdeleToComplex v
        (TauCeti.besselSimpleRootSum (V.infiniteSplitCoords Y (ofInfinite E s g))) := by
    simp [z, besselSimpleRootSum_apply]
  have harg : -TauCeti.besselSimpleRootSum
        (V.infiniteSplitPlaceEquiv Y Φ r hr_self hr_last g v) =
      2 * Real.pi * Complex.I * Φ.infiniteAdeleToComplex v z.1 := by
    rw [V.besselSimpleRootSum_infiniteSplitPlaceEquiv Y Φ r hr_self hr_last v (hr_ratio v) g, hz1]
    ring
  rw [harg]

/-! ### Multilinear maps of local Bessel averages as an integral over `R_∞` -/

/-- **A multilinear map of local Bessel averages as one integral over `R_∞`.** Let `ν_v` be Haar
measures on the local Bessel subgroup `S = besselS ϱ (middleGram 1)` and `μ` a Haar measure on
`R_∞ = V.besselInfinite Y`. When the frame-dilation scales satisfy the consecutive-ratio condition
for `c_scale ∈ 𝔸[E]`, there is a constant `C > 0` such that for any continuous multilinear map `L`
from complex Banach spaces `F v` to a complex Banach space `M` and any local Bessel averages at the
infinite places whose local integrands are integrable at every infinite place, `L` applied to those
local Bessel averages equals `C` times a single integral over `R_∞` whose integrand applies `L` to
the vectors `k_v(x_v⁻¹ g_v y_v) • (π_v(V.besselLeviAt Y Φ v g))⁻¹ u_v`, multiplied by the inverse
adelic Bessel character. -/
theorem exists_apply_besselAverage_eq_smul_integral_besselInfinite {c_scale : 𝔸[E]}
    (hr_ratio : ∀ v (a : Fin ϱ),
      (r v a.succ : ℂ) / (r v a.castSucc : ℂ) =
        -2 * Real.pi * Complex.I * Φ.infiniteAdeleToComplex v c_scale.1)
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
                (c_scale * V.besselSimpleRootSum Y (ofInfinite E s g.val)) :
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
        (V.besselInfinitePlaceEquiv Y Φ r hr_self hr_last g v).property, smul_comm]
    simp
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
