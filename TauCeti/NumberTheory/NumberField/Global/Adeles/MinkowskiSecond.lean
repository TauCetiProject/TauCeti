/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.FrameLattice
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Int.Log
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.LinearAlgebra.LinearIndependent.Extraction.Estimates
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MeasurePi
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Minkowski's second theorem over the adeles

Let `K` be a number field of degree `d = [K : ℚ]` with `f` infinite places, let `ι` be a finite
type of cardinality `n` and `y ∈ GL_ι(𝔸_K)`. The *lattice of `y`* is `L_y = Kⁿ ∩ y_f Ôⁿ`, the
rational vectors `ξ` with `y⁻¹ ξ` integral at every finite place; it is the frame lattice
`Matrix.GeneralLinearGroup.frameLattice` of the finite component `y_f` of `y`. The *length*
`ℓ_y(ξ)` (`Matrix.GeneralLinearGroup.frameLength`) is the Euclidean norm of the components of
`y⁻¹ ξ` at all infinite places and in all coordinates together.

Minkowski's second theorem over the adeles (the upper bound) states that `L_y` contains a basis
`v 0, …, v (n - 1)` of `Kⁿ`, ordered by length, with
`|det y|_𝔸 · ∏ j, ℓ_y(v j) ^ d ≤ √(f n) ^ (d n) · √|d_K| ^ n`
(`Matrix.GeneralLinearGroup.exists_linearIndependent_ideleNorm_det_mul_prod_frameLength_le`). For a
totally complex field, `d = 2 f` and the bound reads `(f n rd_K) ^ (f n)`, with `rd_K` the root
discriminant. Rounding the lengths up to powers `2 ^ x j` gives a rational basis `Y ∈ GL_ι(K)` with
`ℓ_y(Y_j) ≤ 2 ^ x j` and `|det y|_𝔸 · (2 ^ d) ^ ∑ j, x j ≤ (2 √(f n)) ^ (d n) · √|d_K| ^ n`
(`Matrix.GeneralLinearGroup.exists_frameLength_le_two_zpow`).

## Method

The components at the infinite places of the vectors `y⁻¹ ξ`, `ξ ∈ L_y`, read in the mixed space,
form a full lattice `Matrix.GeneralLinearGroup.mixedLattice y` of `(ℝ^{r₁} × ℂ^{r₂})ⁿ`. It is the
preimage of the mixed image of `L_y` (`Submodule.mixedImage`) under the action of the infinite
component of `y`, so it is a full lattice by
`Matrix.GeneralLinearGroup.isZLattice_mixedImage_frameLattice`.
Its covolume satisfies `|det y|_𝔸 · covol ≤ (2^{-r₂} √|d_K|) ^ n`: for a fundamental domain `F` of
this lattice, every translate of `y (F × Ôⁿ)` contains at most one rational vector, and
Blichfeldt's principle for `Kⁿ` in `𝔸ⁿ`
(`Matrix.GeneralLinearGroup.exists_ideleNorm_det_mul_measure_le_mul_encard`) compares the measure
of `y (F × Ôⁿ)` with the covolume of `Kⁿ`. Minkowski's second theorem for the
sup-norm unit ball (`ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume`) then
bounds the product of the successive minima by `√|d_K| ^ n / |det y|_𝔸`, and an extraction through
the tower `ℚ ⊆ K` (`TauCeti.exists_linearIndependent_comp_finrank_mul_prod_pow_le`) selects a
`K`-basis among the `d n` real minima. The Euclidean length is at most `√(f n)` times the sup norm.

## Main definitions

All declarations are in the namespace `Matrix.GeneralLinearGroup`.

* `frameLength`: the length `ℓ_y(ξ)`.
* `mixedLattice`: the lattice of the components of `y⁻¹ L_y` at the
  infinite places, in the mixed space.

## Main results

* `ideleNorm_det_mul_covolume_mixedLattice_le`: the covolume bound.
* `ideleNorm_det_mul_prod_successiveMin_mixedLattice_le`: the product of the successive minima.
* `exists_linearIndependent_ideleNorm_det_mul_prod_frameLength_le`: Minkowski's second theorem
  over the adeles.
* `exists_linearIndependent_ideleNorm_det_mul_prod_frameLength_le_rootDiscr`: its form
  `(f n rd_K) ^ (f n)` for totally complex fields.
* `exists_frameLength_le_two_zpow`: the dyadic form.

## References

* E. Bombieri and J. Vaaler, *On Siegel's lemma*, Invent. Math. 73 (1983), 11–32, Theorem 3
  (Minkowski's second theorem over a number field).
* The statements and the route through the lattice of infinite components and the unfolding over
  `𝔸ⁿ / Kⁿ` follow `New.Core.frameLattice`, `New.Core.frameLength`,
  `New.Core.minkowski_second_theorem` and `New.exists_basis_frameLength_le_two_zpow` in
  `src/Lib/Adelic/Reduction/MinkowskiTheorems.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
  descended from https://github.com/lsernau/grh-lean), stated there for CM fields with the
  constant `(2 f n rd_K) ^ (f n)`. Here they hold for every number field, the volume of the unit
  ball is used in full, and the constant is smaller by `2 ^ (f n)`.
-/

public section

noncomputable section

open IsDedekindDomain Module NumberField MeasureTheory
open scoped NumberField.AdeleRing ENNReal NNReal

namespace TauCeti.GlobalNumberFields

open InfiniteAdeleRing mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

open scoped Classical in
/-- For Lebesgue measure at the infinite places, transported from the mixed space, and an
σ-finite measure `μf` on the finite adeles, the vectors `x ∈ 𝔸ⁿ` whose infinite components, read in
the mixed space, lie in a set `A` and whose finite components lie in `B` form a set
of measure `vol(A) · μf(B) ^ n`. -/
theorem measure_pi_setOf_mem_and_mem (μf : Measure 𝔸ᶠ[K]) [SigmaFinite μf]
    (A : Set (ι → mixedSpace K)) (B : Set 𝔸ᶠ[K]) :
    Measure.pi (fun _ : ι ↦ ((volume.map (ringEquiv_mixedSpace K).symm).prod μf : Measure 𝔸[K]))
        {x | (fun i ↦ ringEquiv_mixedSpace K (x i).1) ∈ A ∧ ∀ i, (x i).2 ∈ B} =
      volume A * μf B ^ Fintype.card ι := by
  set μi : Measure K∞ := volume.map (ringEquiv_mixedSpace K).symm
  have : SigmaFinite μi :=
    ((ringEquiv_mixedSpace K).symm.toAddEquiv.isAddHaarMeasure_map volume
      (continuous_ringEquiv_mixedSpace_symm K) (continuous_ringEquiv_mixedSpace K)).sigmaFinite
  -- the coordinatewise measurable equivalence `K∞ⁿ ≃ (ℝ^{r₁} × ℂ^{r₂})ⁿ`
  let e : (ι → K∞) ≃ᵐ (ι → mixedSpace K) := .piCongrRight fun _ ↦
    ⟨(ringEquiv_mixedSpace K).toEquiv, (continuous_ringEquiv_mixedSpace K).measurable,
      (continuous_ringEquiv_mixedSpace_symm K).measurable⟩
  have hmix : MeasurePreserving e (Measure.pi fun _ ↦ μi) volume :=
    measurePreserving_pi _ _ fun _ ↦ ⟨(continuous_ringEquiv_mixedSpace K).measurable, by
      rw [Measure.map_map (continuous_ringEquiv_mixedSpace K).measurable
        (continuous_ringEquiv_mixedSpace_symm K).measurable]
      simp only [Function.comp_def, RingEquiv.apply_symm_apply, Measure.map_id']⟩
  -- `arrowProdEquivProdArrow` splits a vector of adeles into its infinite and finite parts
  have hS : {x : ι → 𝔸[K] | (fun i ↦ ringEquiv_mixedSpace K (x i).1) ∈ A ∧ ∀ i, (x i).2 ∈ B} =
      MeasurableEquiv.arrowProdEquivProdArrow K∞ 𝔸ᶠ[K] ι ⁻¹'
        ((e ⁻¹' A) ×ˢ Set.univ.pi fun _ ↦ B) :=
    Set.ext fun _ ↦ and_congr_right fun _ ↦ ⟨fun h i _ ↦ h i, fun h i ↦ h i trivial⟩
  refine (congrArg (Measure.pi fun _ : ι ↦ (μi.prod μf : Measure 𝔸[K])) hS).trans ?_
  rw [(measurePreserving_arrowProdEquivProdArrow K∞ 𝔸ᶠ[K] ι (fun _ ↦ μi)
    (fun _ ↦ μf)).measure_preimage_equiv, Measure.prod_prod, hmix.measure_preimage_equiv A,
    Measure.pi_pi, Finset.prod_const, Finset.card_univ]

end TauCeti.GlobalNumberFields

namespace Matrix.GeneralLinearGroup

open TauCeti.GlobalNumberFields InfiniteAdeleRing mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- Every component of an infinite adele has absolute value at most the norm of the adele in the
mixed space, the largest absolute value of its components. -/
theorem norm_apply_le_norm_ringEquiv_mixedSpace (x : K∞) (w : InfinitePlace K) :
    ‖x w‖ ≤ ‖ringEquiv_mixedSpace K x‖ := by
  by_cases hw : w.IsReal
  · calc ‖x w‖ = ‖(ringEquiv_mixedSpace K x).1 ⟨w, hw⟩‖ := by
          simp [InfinitePlace.Completion.abs_extensionEmbeddingOfIsReal]
      _ ≤ ‖ringEquiv_mixedSpace K x‖ := (norm_le_pi_norm _ _).trans (norm_fst_le _)
  · have hw' := InfinitePlace.not_isReal_iff_isComplex.mp hw
    calc ‖x w‖ = ‖(ringEquiv_mixedSpace K x).2 ⟨w, hw'⟩‖ := by
          simp [InfinitePlace.Completion.norm_extensionEmbedding]
      _ ≤ ‖ringEquiv_mixedSpace K x‖ := (norm_le_pi_norm _ _).trans (norm_snd_le _)

variable (y : GL ι 𝔸[K])

/-- A rational vector `ξ` lies in `Kⁿ ∩ y_f Ôⁿ`, the frame lattice of the finite component of `y`,
exactly when every finite component of `y⁻¹ ξ` is integral. -/
theorem mem_frameLattice_map_snd_iff {ξ : ι → K} :
    ξ ∈ (map (RingHom.snd K∞ 𝔸ᶠ[K]) y).frameLattice ↔
      ∀ i, (((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ)) i).2 ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K := by
  rw [mem_frameLattice_iff, ← map_inv]
  refine forall_congr' fun i ↦ ?_
  -- the finite component of `y⁻¹ ξ` is `y_f⁻¹ ξ`: `.2` is `RingHom.snd`, which commutes with `*ᵥ`
  change _ ↔ RingHom.snd K∞ 𝔸ᶠ[K] (((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ)) i) ∈ _
  rw [RingHom.map_mulVec]
  -- `map (RingHom.snd _ _) y⁻¹` has underlying matrix `(↑y⁻¹).map (RingHom.snd _ _)`, and
  -- `RingHom.snd _ _ ∘ algebraMap K 𝔸[K]` is `algebraMap K 𝔸ᶠ[K]`
  rfl

open scoped Classical in
/-- The action `z ↦ y_∞ z` of the infinite component of `y` on `(ℝ^{r₁} × ℂ^{r₂})ⁿ`, the mixed
space in every coordinate, as a continuous `ℝ`-linear equivalence. -/
def mixedMulVec : (ι → mixedSpace K) ≃L[ℝ] (ι → mixedSpace K) :=
  let g : 𝔸[K] →+* mixedSpace K := (ringEquiv_mixedSpace K).toRingHom.comp (RingHom.fst _ _)
  LinearEquiv.toContinuousLinearEquiv
    { toFun z := (y : Matrix ι ι 𝔸[K]).map g *ᵥ z
      invFun z := (↑y⁻¹ : Matrix ι ι 𝔸[K]).map g *ᵥ z
      map_add' := mulVec_add _
      map_smul' r z := mulVec_smul _ r z
      left_inv z := by
        dsimp only
        rw [mulVec_mulVec, ← Matrix.map_mul, ← coe_mul, inv_mul_cancel, coe_one,
          Matrix.map_one _ g.map_zero g.map_one, one_mulVec]
      right_inv z := by
        dsimp only
        rw [mulVec_mulVec, ← Matrix.map_mul, ← coe_mul, mul_inv_cancel, coe_one,
          Matrix.map_one _ g.map_zero g.map_one, one_mulVec] }

open scoped Classical in
/-- The `ℚ`-linear map `ξ ↦ (y⁻¹ ξ)_∞` from `Kⁿ` to `(ℝ^{r₁} × ℂ^{r₂})ⁿ`: the components of `y⁻¹ ξ`
at the infinite places, read in the mixed space (`mixedCoord_apply`). -/
def mixedCoord : (ι → K) →ₗ[ℚ] (ι → mixedSpace K) :=
  ((mixedMulVec y).symm.toLinearMap.restrictScalars ℚ).comp
    (LinearMap.piMap fun _ ↦ (mixedEmbedding K).toRatAlgHom.toLinearMap)

open scoped Classical in
/-- The action of `y_∞` carries `mixedCoord y ξ` to the mixed embedding of `ξ`. -/
theorem mixedMulVec_mixedCoord (ξ : ι → K) :
    mixedMulVec y (mixedCoord y ξ) = fun i ↦ mixedEmbedding K (ξ i) :=
  (mixedMulVec y).apply_symm_apply _

open scoped Classical in
/-- The components of `mixedCoord y ξ` are those of `y⁻¹ ξ` at the infinite places. -/
theorem mixedCoord_apply (ξ : ι → K) (i : ι) :
    mixedCoord y ξ i =
      ringEquiv_mixedSpace K (((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ)) i).1 := by
  let g : 𝔸[K] →+* mixedSpace K := (ringEquiv_mixedSpace K).toRingHom.comp (RingHom.fst _ _)
  have hg : (fun j ↦ mixedEmbedding K (ξ j)) = g ∘ (algebraMap K 𝔸[K] ∘ ξ) := by
    ext1 j
    rw [mixedEmbedding_eq_algebraMap_comp]
    -- the infinite component of the adele `ξ j` is `algebraMap K K∞ (ξ j)`
    rfl
  -- `mixedCoord y ξ` is `(y⁻¹)_∞` applied to the mixed embedding of `ξ`, by definition
  change ((↑y⁻¹ : Matrix ι ι 𝔸[K]).map g *ᵥ fun j ↦ mixedEmbedding K (ξ j)) i = g _
  rw [hg, RingHom.map_mulVec]

open scoped Classical in
/-- `ξ ↦ (y⁻¹ ξ)_∞` is injective on `Kⁿ`. -/
theorem mixedCoord_injective : Function.Injective (mixedCoord y) := fun ξ ξ' h ↦ by
  have h' := congrArg (mixedMulVec y) h
  rw [mixedMulVec_mixedCoord, mixedMulVec_mixedCoord] at h'
  exact funext fun i ↦ (mixedEmbedding_injective K) (congrFun h' i)

open scoped Classical in
/-- The lattice of the components at the infinite places of the vectors `y⁻¹ ξ` with `ξ` in
`Kⁿ ∩ y_f Ôⁿ`, in the mixed space (`mem_mixedLattice_iff`): the preimage of the mixed image of
`Kⁿ ∩ y_f Ôⁿ` under the action of `y_∞`. -/
def mixedLattice : Submodule ℤ (ι → mixedSpace K) :=
  ZLattice.comap ℝ (map (RingHom.snd K∞ 𝔸ᶠ[K]) y).frameLattice.mixedImage
    (mixedMulVec y).toLinearMap

open scoped Classical in
/-- The points of `mixedLattice y` are the `(y⁻¹ ξ)_∞` with `ξ ∈ Kⁿ ∩ y_f Ôⁿ`. -/
theorem mem_mixedLattice_iff {z : ι → mixedSpace K} :
    z ∈ mixedLattice y ↔
      ∃ ξ ∈ (map (RingHom.snd K∞ 𝔸ᶠ[K]) y).frameLattice, mixedCoord y ξ = z := by
  rw [mixedLattice, ← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage, SetLike.mem_coe,
    Submodule.mem_mixedImage]
  refine exists_congr fun ξ ↦ and_congr_right fun _ ↦ ?_
  rw [← mixedMulVec_mixedCoord y]
  exact (mixedMulVec y).injective.eq_iff

open scoped Classical in
/-- For `ξ ∈ Kⁿ ∩ y_f Ôⁿ`, `(y⁻¹ ξ)_∞` lies in `mixedLattice y`. -/
theorem mixedCoord_mem_mixedLattice {ξ : ι → K}
    (hξ : ξ ∈ (map (RingHom.snd K∞ 𝔸ᶠ[K]) y).frameLattice) : mixedCoord y ξ ∈ mixedLattice y :=
  (mem_mixedLattice_iff y).2 ⟨ξ, hξ, rfl⟩

open scoped Classical in
instance : DiscreteTopology (mixedLattice y) := by
  unfold mixedLattice
  infer_instance

open scoped Classical in
instance : IsZLattice ℝ (mixedLattice y) := by
  have := isZLattice_mixedImage_frameLattice (map (RingHom.snd K∞ 𝔸ᶠ[K]) y)
  unfold mixedLattice
  infer_instance

open scoped Classical in
/-- Let `b` be a real basis of `(ℝ^{r₁} × ℂ^{r₂})ⁿ` whose integral span contains `mixedLattice y`.
For every `v ∈ 𝔸ⁿ`, at most one `ξ ∈ Kⁿ` has `y⁻¹ (ξ + v)` with infinite components, read in the
mixed space, in the fundamental domain of `b` and with integral finite components. -/
theorem encard_setOf_inv_mulVec_add_mem_fundamentalDomain_le_one {κ : Type*} [Finite κ]
    {b : Module.Basis κ ℝ (ι → mixedSpace K)}
    (hb : mixedLattice y ≤ Submodule.span ℤ (Set.range b)) (v : ι → 𝔸[K]) :
    {ξ : ι → K | (fun i ↦ ringEquiv_mixedSpace K
        (((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ + v)) i).1) ∈
          ZSpan.fundamentalDomain b ∧
      ∀ i, (((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ + v)) i).2 ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K}.encard ≤ 1 := by
  rw [Set.encard_le_one_iff]
  intro ξ₁ ξ₂ h₁ h₂
  set x₁ := (↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ₁ + v)
  set x₂ := (↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ₂ + v)
  have hdiff : (↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ (ξ₁ - ξ₂)) = x₁ - x₂ := by
    rw [← mulVec_sub, add_sub_add_right_eq_sub]
    congr 1
    ext1 j
    simp
  -- `ξ₁ - ξ₂` lies in `Kⁿ ∩ y_f Ôⁿ`, so `(y⁻¹ (ξ₁ - ξ₂))_∞` lies in the span of `b`
  have hlat : ξ₁ - ξ₂ ∈ (map (RingHom.snd K∞ 𝔸ᶠ[K]) y).frameLattice :=
    (mem_frameLattice_map_snd_iff y).2 fun i ↦ by
      rw [hdiff]
      exact sub_mem (h₁.2 i) (h₂.2 i)
  have hmc : mixedCoord y (ξ₁ - ξ₂) =
      (fun i ↦ ringEquiv_mixedSpace K (x₁ i).1) - fun i ↦ ringEquiv_mixedSpace K (x₂ i).1 := by
    ext1 i
    rw [mixedCoord_apply, hdiff, Pi.sub_apply, Pi.sub_apply, AdeleRing.fst_sub, map_sub]
  have hmem := hb (mixedCoord_mem_mixedLattice y hlat)
  -- the infinite components of `x₂` and of its translate `x₁` both lie in the fundamental domain
  obtain ⟨w, -, hw⟩ :=
    ZSpan.exist_unique_vadd_mem_fundamentalDomain b fun i ↦ ringEquiv_mixedSpace K (x₂ i).1
  have hw₁ := hw ⟨_, hmem⟩ (by
    -- the translate by a lattice vector `w` is `w + x`
    change mixedCoord y (ξ₁ - ξ₂) + (fun i ↦ ringEquiv_mixedSpace K (x₂ i).1) ∈ _
    rw [hmc, sub_add_cancel]
    exact h₁.1)
  have hw₀ := hw 0 (by
    -- the translate by a lattice vector `w` is `w + x`
    change (0 : ι → mixedSpace K) + (fun i ↦ ringEquiv_mixedSpace K (x₂ i).1) ∈ _
    rw [zero_add]
    exact h₂.1)
  have h0 : mixedCoord y (ξ₁ - ξ₂) = 0 := congrArg Subtype.val (hw₁.trans hw₀.symm)
  exact sub_eq_zero.1 ((mixedCoord_injective y).eq_iff.1 (h0.trans (map_zero _).symm))

open scoped Classical in
/-- **The covolume of the lattice of infinite components.** For `y ∈ GL_ι(𝔸_K)`,
`|det y|_𝔸 · covol(mixedLattice y) ≤ (2^{-r₂} √|d_K|) ^ #ι`. -/
theorem ideleNorm_det_mul_covolume_mixedLattice_le :
    ((ideleNorm (det y) : ℝ≥0) : ℝ) * ZLattice.covolume (mixedLattice y) ≤
      ((2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)|) ^ Fintype.card ι := by
  set L := mixedLattice y
  set n := Fintype.card ι
  set Ô : Set 𝔸ᶠ[K] := (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K])
  -- a fundamental domain `F` of `L`
  set b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  set F := ZSpan.fundamentalDomain b
  have hFm : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet b
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume
    (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) volume)]
  -- the measure on `𝔸ⁿ`: Lebesgue measure at infinity, a Haar measure on the finite adeles
  set μf : Measure 𝔸ᶠ[K] := Measure.addHaar
  set μi : Measure K∞ := volume.map (ringEquiv_mixedSpace K).symm
  have : μi.IsAddHaarMeasure :=
    (ringEquiv_mixedSpace K).symm.toAddEquiv.isAddHaarMeasure_map _
      (continuous_ringEquiv_mixedSpace_symm K) (continuous_ringEquiv_mixedSpace K)
  have : (Measure.pi fun _ : ι ↦ μi.prod μf).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  -- the set `S` of `x` with infinite components in `F` and integral finite components
  set S : Set (ι → 𝔸[K]) := {x | (fun i ↦ ringEquiv_mixedSpace K (x i).1) ∈ F ∧ ∀ i, (x i).2 ∈ Ô}
  have hS : MeasurableSet S := by
    simp only [S, Set.ofPred_and, Set.ofPred_forall]
    refine .inter (hFm.preimage (f := fun x : ι → 𝔸[K] ↦ fun i ↦ ringEquiv_mixedSpace K (x i).1)
      (by fun_prop)) ?_
    exact .iInter fun i ↦ (FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).measurableSet.preimage
      (f := fun x : ι → 𝔸[K] ↦ (x i).2) (by fun_prop)
  have hÔ : μf Ô ≠ 0 ∧ μf Ô ≠ ∞ :=
    ⟨(FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).measure_ne_zero μf ⟨0, zero_mem _⟩,
      ((FiniteAdeleRing.isCompact_integralAdeles (R := 𝓞 K) (K := K)).measure_lt_top
        (μ := μf)).ne⟩
  have hF : volume F ≠ ∞ := (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have hμS : (Measure.pi fun _ : ι ↦ μi.prod μf) S = volume F * μf Ô ^ n :=
    measure_pi_setOf_mem_and_mem μf F Ô
  obtain ⟨v, hv⟩ := exists_ideleNorm_det_mul_measure_le_mul_encard
    (Measure.pi fun _ : ι ↦ μi.prod μf) y hS
    (by rw [hμS]; exact ENNReal.mul_ne_top hF (ENNReal.pow_ne_top hÔ.2))
  -- a translate of `S` contains at most one rational vector
  have hcount := encard_setOf_inv_mulVec_add_mem_fundamentalDomain_le_one y
    ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ L).ge v
  -- compare `|det y| vol(F) μf(Ô)ⁿ` with `μ((F_K × Ô)ⁿ) = (2^{-r₂} √|d_K| μf(Ô))ⁿ`
  rw [hμS, measure_pi_adeleFundamentalDomain] at hv
  have hv' : ((ideleNorm (det y) : ℝ≥0) : ℝ≥0∞) * volume F * μf Ô ^ n ≤
      ((2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K * NNReal.sqrt ‖discr K‖₊) ^ n *
        μf Ô ^ n := by
    refine (mul_assoc _ _ _).trans_le (hv.trans ?_)
    rw [← mul_pow]
    -- membership in `S` is the conjunction in `hcount`
    exact mul_le_of_le_one_right' (by exact_mod_cast hcount)
  rw [ENNReal.mul_le_mul_iff_left (pow_ne_zero n hÔ.1) (ENNReal.pow_ne_top hÔ.2)] at hv'
  simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, Real.coe_sqrt,
    Int.norm_eq_abs, measureReal_def] using ENNReal.toReal_mono (by finiteness) hv'

open scoped Classical in
/-- **Product of the successive minima of the lattice of infinite components.** For
`y ∈ GL_ι(𝔸_K)`, the successive minima of `mixedLattice y` for the closed unit ball of the sup norm
have product at most `√|d_K| ^ #ι / |det y|_𝔸`. -/
theorem ideleNorm_det_mul_prod_successiveMin_mixedLattice_le :
    ((ideleNorm (det y) : ℝ≥0) : ℝ) * ∏ i, ZLattice.successiveMin (mixedLattice y)
      (ConvexBody.closedBall (0 : ι → mixedSpace K) 1 zero_le_one) i ≤
      √|(discr K : ℝ)| ^ Fintype.card ι := by
  set n := Fintype.card ι
  set B := ConvexBody.closedBall (0 : ι → mixedSpace K) 1 zero_le_one
  set D : ℝ := ((ideleNorm (det y) : ℝ≥0) : ℝ)
  set t : ℝ := 2 ^ InfinitePlace.nrRealPlaces K * 2 ^ InfinitePlace.nrComplexPlaces K
  have hP : 0 ≤ ∏ i, ZLattice.successiveMin (mixedLattice y) B i :=
    Finset.prod_nonneg fun i _ ↦ ZLattice.successiveMin_nonneg _ _ i
  have hmink := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume
    (mixedLattice y) volume (K := B) fun _ hz ↦ by simpa [B] using hz
  -- the unit ball of the sup norm on `(ℝ^{r₁} × ℂ^{r₂})ⁿ` has volume at least `(2^{r₁} 2^{r₂})ⁿ`
  have hvol : t ^ n ≤ volume.real (B : Set (ι → mixedSpace K)) := by
    rw [ConvexBody.coe_closedBall, closedBall_pi _ zero_le_one, measureReal_def, volume_pi_pi,
      ENNReal.toReal_prod]
    simp only [Pi.zero_apply, ← measureReal_def, Finset.prod_const, Finset.card_univ]
    exact pow_le_pow_left₀ (by positivity)
      (TauCeti.NumberField.mixedEmbedding.two_pow_mul_two_pow_le_volume_real_closedBall K) n
  have h2 : (2 : ℝ) ^ finrank ℝ (ι → mixedSpace K) =
      t ^ n * (2 ^ InfinitePlace.nrComplexPlaces K) ^ n := by
    rw [mixedEmbedding.finrank_pi, ← InfinitePlace.card_add_two_mul_card_eq_rank]
    ring
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < t ^ n)
  calc D * (∏ i, ZLattice.successiveMin (mixedLattice y) B i) * t ^ n
      ≤ D * ((∏ i, ZLattice.successiveMin (mixedLattice y) B i) *
          volume.real (B : Set (ι → mixedSpace K))) := by
        rw [mul_assoc]
        gcongr
    _ ≤ D * (2 ^ finrank ℝ (ι → mixedSpace K) * ZLattice.covolume (mixedLattice y)) := by
        gcongr
    _ = 2 ^ finrank ℝ (ι → mixedSpace K) * (D * ZLattice.covolume (mixedLattice y)) := by ring
    _ ≤ 2 ^ finrank ℝ (ι → mixedSpace K) *
          ((2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)|) ^ n := by
        gcongr
        exact ideleNorm_det_mul_covolume_mixedLattice_le y
    _ = √|(discr K : ℝ)| ^ n * t ^ n := by
        have h1 : (2 : ℝ) ^ InfinitePlace.nrComplexPlaces K *
            2⁻¹ ^ InfinitePlace.nrComplexPlaces K = 1 := by
          rw [← mul_pow]
          norm_num
        rw [h2]
        calc _ = t ^ n * (2 ^ InfinitePlace.nrComplexPlaces K *
              2⁻¹ ^ InfinitePlace.nrComplexPlaces K) ^ n * √|(discr K : ℝ)| ^ n := by ring
          _ = _ := by rw [h1, one_pow, mul_one, mul_comm]

/-- The length `ℓ_y(ξ)` of a rational vector `ξ` at `y ∈ GL_ι(𝔸_K)`: the Euclidean norm of the
components of `y⁻¹ ξ` at all infinite places and in all coordinates together. -/
def frameLength (ξ : ι → K) : ℝ :=
  √(∑ i, ∑ w : InfinitePlace K,
    ‖(((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ)) i).1 w‖ ^ 2)

/-- Lengths are nonnegative. -/
theorem frameLength_nonneg (ξ : ι → K) : 0 ≤ frameLength y ξ := Real.sqrt_nonneg _

open scoped Classical in
/-- The length `ℓ_y(ξ)`, a Euclidean norm, is at most `√(f n)` times the sup norm of the
components of `y⁻¹ ξ` at the infinite places, `f` the number of infinite places and `n = #ι`. -/
theorem frameLength_le_sqrt_mul_norm_mixedCoord (ξ : ι → K) :
    frameLength y ξ ≤
      √(Fintype.card (InfinitePlace K) * Fintype.card ι) * ‖mixedCoord y ξ‖ := by
  rw [frameLength, ← Real.sqrt_sq (norm_nonneg (mixedCoord y ξ)), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ∑ w : InfinitePlace K,
        ‖(((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ)) i).1 w‖ ^ 2
      ≤ ∑ _i : ι, ∑ _w : InfinitePlace K, ‖mixedCoord y ξ‖ ^ 2 := by
        gcongr with i _ w _
        calc _ ≤ ‖mixedCoord y ξ i‖ := by
              rw [mixedCoord_apply]
              exact norm_apply_le_norm_ringEquiv_mixedSpace _ w
          _ ≤ ‖mixedCoord y ξ‖ := norm_le_pi_norm _ i
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

open scoped Classical in
/-- A nonzero rational vector has positive length. -/
theorem frameLength_pos {ξ : ι → K} (hξ : ξ ≠ 0) : 0 < frameLength y ξ := by
  -- some component of `y⁻¹ ξ` at some infinite place is nonzero
  have hne : mixedCoord y ξ ≠ 0 := fun h ↦
    hξ ((mixedCoord_injective y).eq_iff.1 (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  rw [mixedCoord_apply, Pi.zero_apply, ne_eq,
    map_eq_zero_iff _ (ringEquiv_mixedSpace K).injective] at hi
  obtain ⟨w, hw⟩ : ∃ w, (((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ)) i).1 w ≠ 0 := by
    by_contra! h
    exact hi (funext h)
  set z := (↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ)
  refine Real.sqrt_pos.2 (lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun i ↦ ∑ w : InfinitePlace K, ‖(z i).1 w‖ ^ 2)
    (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)))
  exact (pow_pos (norm_pos_iff.2 hw) 2).trans_le (Finset.single_le_sum
    (f := fun w : InfinitePlace K ↦ ‖(z i).1 w‖ ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ w))

/-- **Minkowski's second theorem over the adeles.** Let `K` be a number field of degree `d` with
`f` infinite places and `y ∈ GL_ι(𝔸_K)`, `n = #ι`. The lattice `Kⁿ ∩ y_f Ôⁿ` contains a basis
`v 0, …, v (n - 1)` of `Kⁿ` over `K`, ordered by length, with
`|det y|_𝔸 · ∏ j, ℓ_y(v j) ^ d ≤ √(f n) ^ (d n) · √|d_K| ^ n`. -/
theorem exists_linearIndependent_ideleNorm_det_mul_prod_frameLength_le :
    ∃ v : Fin (Fintype.card ι) → ι → K, LinearIndependent K v ∧
      (∀ j, v j ∈ (map (RingHom.snd K∞ 𝔸ᶠ[K]) y).frameLattice) ∧
      Monotone (fun j ↦ frameLength y (v j)) ∧
      ((ideleNorm (det y) : ℝ≥0) : ℝ) * ∏ j, frameLength y (v j) ^ finrank ℚ K ≤
        √(Fintype.card (InfinitePlace K) * Fintype.card ι) ^ (finrank ℚ K * Fintype.card ι) *
          √|(discr K : ℝ)| ^ Fintype.card ι := by
  classical
  set n := Fintype.card ι
  set d := finrank ℚ K
  set c := √(Fintype.card (InfinitePlace K) * n)
  set B := ConvexBody.closedBall (0 : ι → mixedSpace K) 1 zero_le_one
  set L := mixedLattice y
  -- independent vectors of `L` attaining the successive minima, reindexed by `Fin (d * n)`
  have hB : (0 : ι → mixedSpace K) ∈ interior (B : Set (ι → mixedSpace K)) :=
    ConvexBody.mem_interior_closedBall_self 0 zero_lt_one
  obtain ⟨a, ha, haL⟩ := ZLattice.exists_linearIndependent_gauge_eq_successiveMin L hB
  let e := Fin.castOrderIso (mixedEmbedding.finrank_pi (K := K) (ι := ι)).symm
  choose u hu_mem hu_eq using fun l ↦ (mem_mixedLattice_iff y).1 (haL (e l)).1
  have h_indep : LinearIndependent ℝ (mixedCoord y ∘ u) := by
    rw [show mixedCoord y ∘ u = a ∘ e from funext hu_eq]
    exact ha.comp e e.injective
  have h_norm (l : Fin (d * n)) : ‖mixedCoord y (u l)‖ ≤ ZLattice.successiveMin L B (e l) := by
    rw [hu_eq, ← (haL (e l)).2, ConvexBody.coe_closedBall, gauge_closedBall zero_le_one, div_one]
  -- extract a `K`-basis through the tower `ℚ ⊆ K`, and sort it by length
  obtain ⟨s, hs, -, hprod⟩ := TauCeti.exists_linearIndependent_comp_finrank_mul_prod_pow_le
    (F := ℚ) (K := K) (E := ℝ) (f := mixedCoord y) h_indep (fun _ ↦ norm_nonneg _) h_norm
    ((ZLattice.monotone_successiveMin L hB).comp e.monotone)
  let σ := Tuple.sort fun j ↦ frameLength y (u (s j))
  refine ⟨fun j ↦ u (s (σ j)), hs.comp σ σ.injective, fun j ↦ hu_mem _,
    Tuple.monotone_sort fun j ↦ frameLength y (u (s j)), ?_⟩
  set D : ℝ := ((ideleNorm (det y) : ℝ≥0) : ℝ)
  calc D * ∏ j, frameLength y (u (s (σ j))) ^ d
      = D * ∏ j, frameLength y (u (s j)) ^ d := by
        rw [Equiv.prod_comp σ fun j ↦ frameLength y (u (s j)) ^ d]
    _ ≤ D * ∏ j, (c * ‖mixedCoord y (u (s j))‖) ^ d := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
          (fun j _ ↦ pow_nonneg (frameLength_nonneg y _) d) fun j _ ↦ pow_le_pow_left₀
            (frameLength_nonneg y _) (frameLength_le_sqrt_mul_norm_mixedCoord y _) d) ?_
        exact NNReal.coe_nonneg _
    _ = c ^ (d * n) * (D * (∏ j, ‖mixedCoord y (u (s j))‖) ^ d) := by
        simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Finset.prod_pow]
        ring
    _ ≤ c ^ (d * n) * (D * ∏ l, ZLattice.successiveMin L B (e l)) := by gcongr
    _ = c ^ (d * n) * (D * ∏ i, ZLattice.successiveMin L B i) := by
        rw [show ∏ l, ZLattice.successiveMin L B (e l) = ∏ i, ZLattice.successiveMin L B i from
          e.toEquiv.prod_comp _]
    _ ≤ c ^ (d * n) * √|(discr K : ℝ)| ^ n := by
        gcongr
        exact ideleNorm_det_mul_prod_successiveMin_mixedLattice_le y

/-- **Minkowski's second theorem over the adeles of a totally complex field.** Let `K` be totally
complex with `f` infinite places and root discriminant `rd_K`, and `y ∈ GL_ι(𝔸_K)`, `n = #ι`. The
lattice `Kⁿ ∩ y_f Ôⁿ` contains a basis `v 0, …, v (n - 1)` of `Kⁿ` over `K`, ordered by length,
with `|det y|_𝔸 · ∏ j, ℓ_y(v j) ^ (2 f) ≤ (f n rd_K) ^ (f n)`. -/
theorem exists_linearIndependent_ideleNorm_det_mul_prod_frameLength_le_rootDiscr
    [IsTotallyComplex K] :
    ∃ v : Fin (Fintype.card ι) → ι → K, LinearIndependent K v ∧
      (∀ j, v j ∈ (map (RingHom.snd K∞ 𝔸ᶠ[K]) y).frameLattice) ∧
      Monotone (fun j ↦ frameLength y (v j)) ∧
      ((ideleNorm (det y) : ℝ≥0) : ℝ) *
          ∏ j, frameLength y (v j) ^ (2 * Fintype.card (InfinitePlace K)) ≤
        (Fintype.card (InfinitePlace K) * Fintype.card ι * rootDiscr K) ^
          (Fintype.card (InfinitePlace K) * Fintype.card ι) := by
  have hd : finrank ℚ K = 2 * Fintype.card (InfinitePlace K) := by
    rw [IsTotallyComplex.finrank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
  have hrd0 : 0 ≤ rootDiscr K := by
    rw [rootDiscr_def]
    positivity
  -- `√|d_K| = rd_K ^ f`, as `rd_K ^ (2 f) = |d_K|`
  have hrd : √|(discr K : ℝ)| = rootDiscr K ^ Fintype.card (InfinitePlace K) := by
    have hpow : rootDiscr K ^ (2 * Fintype.card (InfinitePlace K)) = |(discr K : ℝ)| := by
      rw [rootDiscr_def, ← hd, Int.cast_abs]
      exact Real.rpow_inv_natCast_pow (abs_nonneg _) finrank_pos.ne'
    rw [← hpow, pow_mul', Real.sqrt_sq (pow_nonneg hrd0 _)]
  obtain ⟨v, hv, hmem, hmono, hbound⟩ :=
    exists_linearIndependent_ideleNorm_det_mul_prod_frameLength_le y
  rw [hd, hrd] at hbound
  refine ⟨v, hv, hmem, hmono, hbound.trans_eq ?_⟩
  rw [mul_assoc, pow_mul, Real.sq_sqrt (by positivity), ← pow_mul, ← mul_pow]

/-- **Minkowski's second theorem over the adeles, with dyadic lengths.** Let `K` be a number field
of degree `d` with `f` infinite places and `y ∈ GL_ι(𝔸_K)`, `n = #ι`. There are `Y ∈ GL_ι(K)`,
whose columns lie in `Kⁿ ∩ y_f Ôⁿ`, and `x ∈ ℤ^ι` such that the `j`-th column of `Y` has length at
most `2 ^ x j` and `|det y|_𝔸 · (2 ^ d) ^ ∑ j, x j ≤ (2 √(f n)) ^ (d n) · √|d_K| ^ n`. -/
theorem exists_frameLength_le_two_zpow :
    ∃ (Y : GL ι K) (x : ι → ℤ),
      (∀ j, (Y : Matrix ι ι K).col j ∈ (map (RingHom.snd K∞ 𝔸ᶠ[K]) y).frameLattice) ∧
      (∀ j, frameLength y ((Y : Matrix ι ι K).col j) ≤ 2 ^ x j) ∧
      ((ideleNorm (det y) : ℝ≥0) : ℝ) * ((2 : ℝ) ^ finrank ℚ K) ^ ∑ j, x j ≤
        (2 * √(Fintype.card (InfinitePlace K) * Fintype.card ι)) ^ (finrank ℚ K * Fintype.card ι) *
          √|(discr K : ℝ)| ^ Fintype.card ι := by
  set n := Fintype.card ι
  set d := finrank ℚ K
  obtain ⟨v, hv, hmem, -, hbound⟩ :=
    exists_linearIndependent_ideleNorm_det_mul_prod_frameLength_le y
  let e := Fintype.equivFin ι
  -- the matrix with columns `v (e j)`, invertible since they are independent
  set M : Matrix ι ι K := of fun i j ↦ v (e j) i
  have hM : IsUnit M := linearIndependent_col_iff_isUnit.1 (by
    rw [col_of]
    exact hv.comp e e.injective)
  have hcol (j : ι) : (↑hM.unit : Matrix ι ι K).col j = v (e j) := by
    rw [IsUnit.unit_spec, col_of]
  -- round the lengths up to powers of `2`
  set ℓ : ι → ℝ := fun j ↦ frameLength y (v (e j))
  have hℓ (j : ι) : 0 < ℓ j := frameLength_pos y (hv.ne_zero (e j))
  have hup (j : ι) : ℓ j ≤ 2 ^ Int.clog 2 (ℓ j) := mod_cast Int.self_le_zpow_clog one_lt_two (ℓ j)
  have hdown (j : ι) : (2 : ℝ) ^ Int.clog 2 (ℓ j) ≤ 2 * ℓ j := by
    have h := Int.zpow_pred_clog_lt_self (R := ℝ) one_lt_two (hℓ j)
    rw [Nat.cast_ofNat, zpow_sub_one₀ two_ne_zero] at h
    linarith
  refine ⟨hM.unit, fun j ↦ Int.clog 2 (ℓ j), fun j ↦ by rw [hcol]; exact hmem (e j),
    fun j ↦ by rw [hcol]; exact hup j, ?_⟩
  set D : ℝ := ((ideleNorm (det y) : ℝ≥0) : ℝ)
  calc D * ((2 : ℝ) ^ d) ^ ∑ j, Int.clog 2 (ℓ j)
      = D * ∏ j, ((2 : ℝ) ^ Int.clog 2 (ℓ j)) ^ d := by
        rw [← Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (by simp)]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
    _ ≤ D * ∏ j, (2 * ℓ j) ^ d := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ ↦ by positivity)
          fun j _ ↦ pow_le_pow_left₀ (by positivity) (hdown j) d) (NNReal.coe_nonneg _)
    _ = 2 ^ (d * n) * (D * ∏ k, frameLength y (v k) ^ d) := by
        simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ℓ,
          ← e.prod_comp fun k ↦ frameLength y (v k) ^ d]
        rw [← pow_mul]
        ring
    _ ≤ 2 ^ (d * n) * (√(Fintype.card (InfinitePlace K) * n) ^ (d * n) *
          √|(discr K : ℝ)| ^ n) := by gcongr
    _ = _ := by rw [mul_pow]; ring

end Matrix.GeneralLinearGroup
