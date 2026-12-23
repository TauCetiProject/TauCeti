/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.FrameLattice
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Basic
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Int.Log
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.LinearAlgebra.LinearIndependent.Extraction.Estimates
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MeasurePi
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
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
Its covolume is `|det y|_𝔸 · covol = (2^{-r₂} √|d_K|) ^ n`: for a fundamental domain `F` of this
lattice, every translate of `y (F × Ôⁿ)` contains exactly one rational vector. At most one, as two
of them differ by a vector of `L_y`; at least one, as the torsion classes of `Kⁿ` exhaust
`(𝔸_f / Ô)ⁿ` (`Matrix.GeneralLinearGroup.torsionClass_surjective`), which fixes the finite
components, and a point of the lattice then moves the infinite components into `F`. So
`y (F × Ôⁿ)` is a fundamental domain of `Kⁿ` in `𝔸ⁿ`, and its measure is that of `(F_K × Ô)ⁿ`.
Minkowski's second theorem for the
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
* `ideleNorm_det_mul_covolume_mixedLattice`: the covolume,
  `|det y|_𝔸 · covol = (2^{-r₂} √|d_K|) ^ n`.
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
  constant `(2 f n rd_K) ^ (f n)`. Here they hold for every number field, and the constant is
  smaller by `2 ^ (f n)`. The volume of the sup-norm unit ball of `ℝ^{r₁} × ℂ^{r₂}` enters only
  through the lower bound `2 ^ r₁ · 2 ^ r₂`
  (`TauCeti.NumberField.mixedEmbedding.two_pow_mul_two_pow_le_volume_real_closedBall`), not
  through its exact value `2 ^ r₁ · π ^ r₂`.
* The exact covolume follows `New.exists_fundamental_domain_classLattice`,
  `New.existsUnique_mul_toRealVectors_add_mem` and `volume_real_mul_volÔ_pow_eq_ideleAbs_det` in
  `src/Lib/General/NumberTheory/LatticeCovolumes.lean` of the same repository and commit, where the
  lattice is `New.classLattice` in coordinates `(InfinitePlace E → ℂ)ⁿ` for a CM field `E`; here it
  is the lattice of infinite components in the mixed space, for every number field.
-/

public section

noncomputable section

open IsDedekindDomain Module NumberField MeasureTheory
open scoped NumberField.AdeleRing ENNReal NNReal

namespace Matrix.GeneralLinearGroup

open TauCeti.GlobalNumberFields InfiniteAdeleRing mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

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
  have hξ : (fun j ↦ algebraMap K 𝔸ᶠ[K] (ξ j)) = RingHom.snd K∞ 𝔸ᶠ[K] ∘ (algebraMap K 𝔸[K] ∘ ξ) :=
    funext fun j ↦ (AdeleRing.algebraMap_snd_def _ _ (ξ j)).symm
  have hmap : (↑(map (RingHom.snd K∞ 𝔸ᶠ[K]) y⁻¹) : Matrix ι ι 𝔸ᶠ[K]) =
      (↑y⁻¹ : Matrix ι ι 𝔸[K]).map (RingHom.snd K∞ 𝔸ᶠ[K]) :=
    Matrix.ext fun i j ↦ Matrix.GeneralLinearGroup.map_apply _ i j _
  rw [hξ, hmap, ← RingHom.map_mulVec, RingHom.coe_snd]

open scoped Classical in
/-- The action `z ↦ y_∞ z` of the infinite component of `y` on `(ℝ^{r₁} × ℂ^{r₂})ⁿ`, the mixed
space in every coordinate, as a continuous `ℝ`-linear equivalence (`mixedMulVec_apply`,
`mixedMulVec_symm_apply`). -/
def mixedMulVec : (ι → mixedSpace K) ≃L[ℝ] (ι → mixedSpace K) :=
  let y' := map ((ringEquiv_mixedSpace K).toRingHom.comp (RingHom.fst K∞ 𝔸ᶠ[K])) y
  ((toLin'OfInv (M := ↑y'⁻¹) (M' := ↑y') (by rw [← coe_mul, inv_mul_cancel, coe_one])
    (by rw [← coe_mul, mul_inv_cancel, coe_one])).restrictScalars ℝ).toContinuousLinearEquiv

open scoped Classical in
/-- The matrix of the infinite components of `y`, read in the mixed space, entry by entry. -/
private theorem coe_map_ringEquiv_mixedSpace_comp_fst :
    (↑(map ((ringEquiv_mixedSpace K).toRingHom.comp (RingHom.fst K∞ 𝔸ᶠ[K])) y) :
      Matrix ι ι (mixedSpace K)) =
      (↑y : Matrix ι ι 𝔸[K]).map (fun a ↦ ringEquiv_mixedSpace K a.1) :=
  Matrix.ext fun i j ↦ Matrix.GeneralLinearGroup.map_apply _ i j _

open scoped Classical in
/-- `mixedMulVec y` multiplies by the matrix of the infinite components of `y`, read in the mixed
space. -/
@[simp]
theorem mixedMulVec_apply (z : ι → mixedSpace K) :
    mixedMulVec y z = (↑y : Matrix ι ι 𝔸[K]).map (fun a ↦ ringEquiv_mixedSpace K a.1) *ᵥ z := by
  funext i
  simp only [mixedMulVec]
  rw [LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.restrictScalars_apply,
    toLin'OfInv_apply, coe_map_ringEquiv_mixedSpace_comp_fst]

open scoped Classical in
/-- The inverse of `mixedMulVec y` multiplies by the matrix of the infinite components of `y⁻¹`,
read in the mixed space. -/
@[simp]
theorem mixedMulVec_symm_apply (z : ι → mixedSpace K) :
    (mixedMulVec y).symm z =
      (↑y⁻¹ : Matrix ι ι 𝔸[K]).map (fun a ↦ ringEquiv_mixedSpace K a.1) *ᵥ z := by
  funext i
  simp only [mixedMulVec]
  rw [LinearEquiv.coe_toContinuousLinearEquiv_symm', LinearEquiv.restrictScalars_symm_apply,
    toLin'OfInv_symm_apply, ← map_inv, coe_map_ringEquiv_mixedSpace_comp_fst]

open scoped Classical in
/-- The `ℚ`-linear map `ξ ↦ (y⁻¹ ξ)_∞` from `Kⁿ` to `(ℝ^{r₁} × ℂ^{r₂})ⁿ`: the components of `y⁻¹ ξ`
at the infinite places, read in the mixed space (`mixedCoord_apply`). -/
def mixedCoord : (ι → K) →ₗ[ℚ] (ι → mixedSpace K) :=
  ((mixedMulVec y).symm.toLinearMap.restrictScalars ℚ).comp
    (LinearMap.piMap fun _ ↦ (mixedEmbedding K).toRatAlgHom.toLinearMap)

open scoped Classical in
/-- `mixedCoord y ξ` is the inverse of the action of `y_∞` applied to the mixed embedding of `ξ`. -/
theorem mixedCoord_eq (ξ : ι → K) :
    mixedCoord y ξ = (mixedMulVec y).symm fun i ↦ mixedEmbedding K (ξ i) := by
  rw [mixedCoord, LinearMap.comp_apply, LinearMap.coe_restrictScalars]
  simp only [ContinuousLinearEquiv.coe_toLinearEquiv, LinearEquiv.coe_toLinearMap,
    LinearMap.coe_piMap]
  refine congrArg (mixedMulVec y).symm (funext fun i ↦ ?_)
  simp only [Pi.map_apply, AlgHom.toLinearMap_apply, RingHom.toRatAlgHom_apply]

open scoped Classical in
/-- The action of `y_∞` carries `mixedCoord y ξ` to the mixed embedding of `ξ`. -/
theorem mixedMulVec_mixedCoord (ξ : ι → K) :
    mixedMulVec y (mixedCoord y ξ) = fun i ↦ mixedEmbedding K (ξ i) := by
  rw [mixedCoord_eq, ContinuousLinearEquiv.apply_symm_apply]

open scoped Classical in
/-- The components of `mixedCoord y ξ` are those of `y⁻¹ ξ` at the infinite places. -/
theorem mixedCoord_apply (ξ : ι → K) (i : ι) :
    mixedCoord y ξ i =
      ringEquiv_mixedSpace K (((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ)) i).1 := by
  let g : 𝔸[K] →+* mixedSpace K := (ringEquiv_mixedSpace K).toRingHom.comp (RingHom.fst _ _)
  have hg : ⇑g = fun a ↦ ringEquiv_mixedSpace K a.1 := rfl
  -- the infinite component of the adele `ξ j` is `algebraMap K K∞ (ξ j)`
  have hξ : (fun j ↦ mixedEmbedding K (ξ j)) = g ∘ (algebraMap K 𝔸[K] ∘ ξ) := by
    ext1 j
    simp only [Function.comp_apply, hg, AdeleRing.algebraMap_fst_def,
      mixedEmbedding_eq_algebraMap_comp]
  -- `(y⁻¹)_∞` applied to the image under `g` is the image under `g` of `y⁻¹ ξ`
  rw [mixedCoord_eq, mixedMulVec_symm_apply, hξ, ← hg, ← RingHom.map_mulVec]
  exact congrFun hg _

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
private theorem encard_setOf_inv_mulVec_add_mem_fundamentalDomain_le_one {κ : Type*} [Finite κ]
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
  -- the translate by a lattice vector `w` is `w + x`
  have hvadd (w : Submodule.span ℤ (Set.range b)) (x : ι → mixedSpace K) :
      w +ᵥ x = (w : ι → mixedSpace K) + x := by
    rw [Submodule.vadd_def, vadd_eq_add]
  have hw₁ := hw ⟨_, hmem⟩ (by
    beta_reduce
    rw [hvadd, Submodule.coe_mk, hmc, sub_add_cancel]
    exact h₁.1)
  have hw₀ := hw 0 (by
    beta_reduce
    rw [hvadd, ZeroMemClass.coe_zero, zero_add]
    exact h₂.1)
  have h0 : mixedCoord y (ξ₁ - ξ₂) = 0 := congrArg Subtype.val (hw₁.trans hw₀.symm)
  exact sub_eq_zero.1 ((mixedCoord_injective y).eq_iff.1 (h0.trans (map_zero _).symm))

/-- The finite components of `y⁻¹ w` are `y_f⁻¹` applied to the finite components of `w`. -/
private theorem inv_mulVec_apply_snd (w : ι → 𝔸[K]) (i : ι) :
    (((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ w) i).2 =
      ((↑(map (RingHom.snd K∞ 𝔸ᶠ[K]) y)⁻¹ : Matrix ι ι 𝔸ᶠ[K]) *ᵥ fun j ↦ (w j).2) i := by
  have hmap : (↑(map (RingHom.snd K∞ 𝔸ᶠ[K]) y⁻¹) : Matrix ι ι 𝔸ᶠ[K]) =
      (↑y⁻¹ : Matrix ι ι 𝔸[K]).map (RingHom.snd K∞ 𝔸ᶠ[K]) :=
    Matrix.ext fun i j ↦ Matrix.GeneralLinearGroup.map_apply _ i j _
  rw [← map_inv, hmap]
  exact RingHom.map_mulVec (RingHom.snd K∞ 𝔸ᶠ[K]) _ w i

open scoped Classical in
/-- Let `b` be a real basis of `(ℝ^{r₁} × ℂ^{r₂})ⁿ` whose integral span lies in `mixedLattice y`.
For every `v ∈ 𝔸ⁿ`, some `ξ ∈ Kⁿ` has `y⁻¹ (ξ + v)` with infinite components, read in the mixed
space, in the fundamental domain of `b` and with integral finite components. -/
private theorem exists_inv_mulVec_add_mem_fundamentalDomain {κ : Type*} [Finite κ]
    {b : Module.Basis κ ℝ (ι → mixedSpace K)}
    (hb : Submodule.span ℤ (Set.range b) ≤ mixedLattice y) (v : ι → 𝔸[K]) :
    ∃ ξ : ι → K, (fun i ↦ ringEquiv_mixedSpace K
        (((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ + v)) i).1) ∈
          ZSpan.fundamentalDomain b ∧
      ∀ i, (((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ + v)) i).2 ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K := by
  set g := map (RingHom.snd K∞ 𝔸ᶠ[K]) y
  -- a rational `ξ₀` with `y_f⁻¹ (ξ₀ + v_f)` integral: `ξ₀` has the torsion class of `-v_f`
  obtain ⟨ξ₀, hξ₀⟩ := g.torsionClass_surjective fun i ↦
    Submodule.Quotient.mk (-((↑g⁻¹ : Matrix ι ι 𝔸ᶠ[K]) *ᵥ fun j ↦ (v j).2) i)
  have h_fin₀ (i : ι) : (((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ₀ + v)) i).2 ∈
      FiniteAdeleRing.integralAdeles (𝓞 K) K := by
    have h := congrFun hξ₀ i
    rw [torsionClass_apply, Submodule.Quotient.eq, sub_neg_eq_add] at h
    have h_arg : (fun j ↦ ((algebraMap K 𝔸[K] ∘ ξ₀ + v) j).2) =
        (fun j ↦ algebraMap K 𝔸ᶠ[K] (ξ₀ j)) + fun j ↦ (v j).2 := by
      ext1 j
      simp [AdeleRing.algebraMap_snd_def]
    rw [inv_mulVec_apply_snd, h_arg, mulVec_add, Pi.add_apply]
    exact h
  -- move the infinite components into the fundamental domain by a point of the lattice
  set x : ι → mixedSpace K := fun i ↦ ringEquiv_mixedSpace K
    (((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ₀ + v)) i).1
  obtain ⟨l, hl, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
  obtain ⟨ξ₁, hξ₁, hl_eq⟩ := (mem_mixedLattice_iff y).1 (hb l.property)
  have h_split : algebraMap K 𝔸[K] ∘ (ξ₁ + ξ₀) + v =
      algebraMap K 𝔸[K] ∘ ξ₁ + (algebraMap K 𝔸[K] ∘ ξ₀ + v) := by
    ext1 j
    simp [add_assoc]
  refine ⟨ξ₁ + ξ₀, ?_, fun i ↦ ?_⟩
  · convert hl using 1
    ext1 i
    rw [h_split, mulVec_add, Pi.add_apply, AdeleRing.fst_add, map_add, ← mixedCoord_apply, hl_eq,
      Submodule.vadd_def, vadd_eq_add, Pi.add_apply]
  · rw [h_split, mulVec_add, Pi.add_apply, AdeleRing.snd_add]
    exact add_mem ((mem_frameLattice_map_snd_iff y).1 hξ₁ i) (h_fin₀ i)

open scoped Classical in
/-- Let `b` be a real basis of `(ℝ^{r₁} × ℂ^{r₂})ⁿ` with integral span `mixedLattice y`. The
vectors `x ∈ 𝔸ⁿ` such that `y⁻¹ x` has infinite components, read in the mixed space, in the
fundamental domain of `b` and integral finite components, form a fundamental domain of `Kⁿ`: each
translate contains exactly one rational vector. -/
private theorem isAddFundamentalDomain_preimage_inv_mulVec {κ : Type*} [Finite κ]
    {b : Module.Basis κ ℝ (ι → mixedSpace K)} (hb : Submodule.span ℤ (Set.range b) = mixedLattice y)
    (μ : Measure (ι → 𝔸[K])) :
    IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K)
      ((fun v ↦ ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ v) ⁻¹'
        {x | (fun i ↦ ringEquiv_mixedSpace K (x i).1) ∈ ZSpan.fundamentalDomain b ∧
          ∀ i, (x i).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K}) μ := by
  set Γ := AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K
  have ht : MeasurableSet ((fun v ↦ ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ v) ⁻¹'
      {x : ι → 𝔸[K] | (fun i ↦ ringEquiv_mixedSpace K (x i).1) ∈ ZSpan.fundamentalDomain b ∧
        ∀ i, (x i).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K}) :=
    (measurableSet_setOf_ringEquiv_mixedSpace_mem_and_snd_mem
      (ZSpan.fundamentalDomain_measurableSet b)
      (FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).measurableSet).preimage
        (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  -- every point of `Γ` is a rational vector `c g`
  have hΓ (g : Γ) : ∃ ξ : ι → K, algebraMap K 𝔸[K] ∘ ξ = g := by
    choose ξ hξ using fun i ↦ RingHom.mem_range.mp (g.property i (Set.mem_univ i))
    exact ⟨ξ, funext hξ⟩
  choose c hc using hΓ
  refine .mk' ht.nullMeasurableSet fun v ↦ ?_
  obtain ⟨ξ, hξ⟩ := exists_inv_mulVec_add_mem_fundamentalDomain y hb.le v
  refine ⟨⟨_, fun i _ ↦ ⟨ξ i, rfl⟩⟩, hξ, fun g hg ↦ Subtype.ext ?_⟩
  -- two rational vectors in the same translate are equal
  have hg' : c g ∈ {ξ : ι → K | (fun i ↦ ringEquiv_mixedSpace K
      (((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ + v)) i).1) ∈
        ZSpan.fundamentalDomain b ∧ ∀ i, (((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ
          (algebraMap K 𝔸[K] ∘ ξ + v)) i).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K} := by
    rw [Set.mem_ofPred_eq, hc]
    exact hg
  have h_eq : c g = ξ :=
    Set.encard_le_one_iff.1 (encard_setOf_inv_mulVec_add_mem_fundamentalDomain_le_one y hb.ge v)
      _ _ hg' hξ
  -- both sides are `ξ` read in the adeles
  rw [← hc g, h_eq]
  rfl

open scoped Classical Pointwise in
/-- **The covolume of the lattice of infinite components.** For `y ∈ GL_ι(𝔸_K)`,
`|det y|_𝔸 · covol(mixedLattice y) = (2^{-r₂} √|d_K|) ^ #ι`. -/
theorem ideleNorm_det_mul_covolume_mixedLattice :
    ((ideleNorm (det y) : ℝ≥0) : ℝ) * ZLattice.covolume (mixedLattice y) =
      ((2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)|) ^ Fintype.card ι := by
  set L := mixedLattice y
  set n := Fintype.card ι
  set Ô : Set 𝔸ᶠ[K] := (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set 𝔸ᶠ[K])
  set b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  set F := ZSpan.fundamentalDomain b
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume
    (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) volume)]
  -- the measure on `𝔸ⁿ`: Lebesgue measure at infinity, a Haar measure on the finite adeles
  set μf : Measure 𝔸ᶠ[K] := Measure.addHaar
  set μi : Measure K∞ := volume.map (ringEquiv_mixedSpace K).symm
  have : (Measure.pi fun _ : ι ↦ μi.prod μf).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  set μ : Measure (ι → 𝔸[K]) := Measure.pi fun _ : ι ↦ μi.prod μf
  set S : Set (ι → 𝔸[K]) := {x | (fun i ↦ ringEquiv_mixedSpace K (x i).1) ∈ F ∧ ∀ i, (x i).2 ∈ Ô}
  have hÔ : μf Ô ≠ 0 ∧ μf Ô ≠ ∞ :=
    ⟨(FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).measure_ne_zero μf ⟨0, zero_mem _⟩,
      ((FiniteAdeleRing.isCompact_integralAdeles (R := 𝓞 K) (K := K)).measure_lt_top
        (μ := μf)).ne⟩
  have hμS : μ S = volume F * μf Ô ^ n :=
    measure_pi_setOf_ringEquiv_mixedSpace_mem_and_snd_mem μf F Ô
  -- the translate `t = y S` has measure `|det y| μ(S)` and is a fundamental domain of `Kⁿ`
  set t : Set (ι → 𝔸[K]) := (fun v ↦ ((y⁻¹ : GL ι 𝔸[K]) : Matrix ι ι 𝔸[K]) *ᵥ v) ⁻¹' S
  have hμt : μ t = ideleNorm (det y) * μ S := by
    have : t = y • S := by
      rw [← Set.preimage_smul_inv]
      simp only [Units.smul_def, Matrix.smul_eq_mulVec, t]
    rw [this, Measure.addHaar_smul_adeleRing]
  -- `Kⁿ` is countable
  have : Countable (AddSubgroup.pi Set.univ fun _ : ι ↦ AdeleRing.principalSubgroup (𝓞 K) K) := by
    refine Function.Injective.countable (f := fun g i ↦ (g.property i (Set.mem_univ i)).choose)
      fun g g' h ↦ Subtype.ext (funext fun i ↦ ?_)
    rw [← (g.property i (Set.mem_univ i)).choose_spec,
      ← (g'.property i (Set.mem_univ i)).choose_spec]
    exact congrArg (algebraMap K 𝔸[K]) (congrFun h i)
  have h_eq := (isAddFundamentalDomain_preimage_inv_mulVec y
    ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ L) μ).measure_eq
      (isAddFundamentalDomain_pi_adeleFundamentalDomain K μ)
  -- the left side is the measure of `t`, written out
  change μ t = _ at h_eq
  rw [hμt, hμS, measure_pi_adeleFundamentalDomain, ← mul_assoc, mul_pow] at h_eq
  rw [ENNReal.mul_left_inj (pow_ne_zero n hÔ.1) (ENNReal.pow_ne_top hÔ.2)] at h_eq
  have h := congrArg ENNReal.toReal h_eq
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def] at h
  refine h.trans ?_
  simp [Int.norm_eq_abs, n]

open scoped Classical in
/-- **The covolume bound.** For `y ∈ GL_ι(𝔸_K)`,
`|det y|_𝔸 · covol(mixedLattice y) ≤ (2^{-r₂} √|d_K|) ^ #ι`. -/
theorem ideleNorm_det_mul_covolume_mixedLattice_le :
    ((ideleNorm (det y) : ℝ≥0) : ℝ) * ZLattice.covolume (mixedLattice y) ≤
      ((2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)|) ^ Fintype.card ι :=
  (ideleNorm_det_mul_covolume_mixedLattice y).le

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
components of `y⁻¹ ξ` at all infinite places and in all coordinates together
(`frameLength_def`). -/
def frameLength (ξ : ι → K) : ℝ :=
  √(∑ i, ∑ w : InfinitePlace K,
    ‖(((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ)) i).1 w‖ ^ 2)

/-- The length `ℓ_y(ξ)` is the square root of the sum of the squared absolute values of the
components of `y⁻¹ ξ` at all infinite places and in all coordinates. -/
theorem frameLength_def (ξ : ι → K) :
    frameLength y ξ = √(∑ i, ∑ w : InfinitePlace K,
      ‖(((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ)) i).1 w‖ ^ 2) := by
  rw [frameLength]

/-- Lengths are nonnegative. -/
theorem frameLength_nonneg (ξ : ι → K) : 0 ≤ frameLength y ξ := by
  rw [frameLength_def]
  exact Real.sqrt_nonneg _

/-- Every component of `y⁻¹ ξ` at an infinite place has absolute value at most the length
`ℓ_y(ξ)`. -/
theorem norm_apply_le_frameLength (ξ : ι → K) (i : ι) (w : InfinitePlace K) :
    ‖(((↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ)) i).1 w‖ ≤ frameLength y ξ := by
  rw [frameLength_def]
  refine Real.le_sqrt_of_sq_le ?_
  set v := (↑y⁻¹ : Matrix ι ι 𝔸[K]) *ᵥ (algebraMap K 𝔸[K] ∘ ξ)
  -- one term of a double sum of squares is at most the whole double sum
  have hw := Finset.single_le_sum (f := fun w ↦ ‖(v i).1 w‖ ^ 2)
    (fun _ _ ↦ by positivity) (Finset.mem_univ w)
  exact hw.trans (Finset.single_le_sum (f := fun i ↦ ∑ w : InfinitePlace K, ‖(v i).1 w‖ ^ 2)
    (fun _ _ ↦ by positivity) (Finset.mem_univ i))

/-- The zero vector has length `0`. -/
@[simp]
theorem frameLength_zero : frameLength y 0 = 0 := by
  simp [frameLength_def, Function.comp_def, ← Pi.zero_def, mulVec_zero]

open scoped Classical in
/-- The length `ℓ_y(ξ)`, a Euclidean norm, is at most `√(f n)` times the sup norm of the
components of `y⁻¹ ξ` at the infinite places, `f` the number of infinite places and `n = #ι`. -/
theorem frameLength_le_sqrt_mul_norm_mixedCoord (ξ : ι → K) :
    frameLength y ξ ≤
      √(Fintype.card (InfinitePlace K) * Fintype.card ι) * ‖mixedCoord y ξ‖ := by
  rw [frameLength_def, ← Real.sqrt_sq (norm_nonneg (mixedCoord y ξ)),
    ← Real.sqrt_mul (by positivity)]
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
  rw [frameLength_def]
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
  have hd : finrank ℚ K = 2 * Fintype.card (InfinitePlace K) :=
    IsTotallyComplex.finrank_eq_two_mul_card_infinitePlace K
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
