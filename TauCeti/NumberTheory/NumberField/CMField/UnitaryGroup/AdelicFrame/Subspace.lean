/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.HeisenbergDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Subspace
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The adelic points of an isotropic subspace in frame coordinates

Let `V = (J, x)` be a hermitian space over a CM field `E` with an adelic frame of signs `s`, and
let `Z` be a subspace of `E^ι` that is isotropic for `J`. In the coordinates
`x⁻¹ a = V.frameCoords.symm a` the adelic Heisenberg datum `β_s` is trivial on the adelic points
`Z(𝔸)`: the frame equations turn `(x⁻¹)* diag(s) x⁻¹` and `(x⁻¹)* x⁻¹` into `J` at the infinite
and the finite places, and the pairing `(u, v) ↦ star u ⬝ᵥ J *ᵥ v` of `J` vanishes on pairs of
projections of adelic points of `Z` to each component of the adeles
(`Submodule.star_comp_dotProduct_mulVec_comp_eq_zero`).

This triviality is what makes averaging over `Z(𝔸)` possible. The Heisenberg operators satisfy
`ϱ(u) ϱ(v) = β_s(u, v) ϱ(u + v)`, so on the coordinates of `Z(𝔸)`, where `β_s = 1`, they form an
additive action of `Z(𝔸)`. A form invariant under the operators of the rational points `Z(E)` is
then constant on the cosets of `Z(E)`, so it descends to the compact quotient `Z(𝔸) / Z(E)` and
can be averaged there (`TauCeti.HeisenbergDatum.Representation.isotropicMean`).

## Main definitions

* `TauCeti.FramedHermitianSpace.frameCoordsSymmLinearMap`: `w ↦ x⁻¹ w` on `𝔸^ι`, as an `𝔸`-linear
  map.
* `TauCeti.FramedHermitianSpace.adelicPointsFrameCoords`: `a ↦ x⁻¹ a` on the adelic points of a
  subspace, as a continuous additive homomorphism.

## Main results

* `TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_adelicPointsFrameCoords_eq_one`: on the
  adelic points of an isotropic subspace, `β_s (x⁻¹ a, x⁻¹ b) = 1`.
* `TauCeti.FramedHermitianSpace.mem_range_adelicPointsFrameCoords_iff`: the coordinates `u` are
  those `x⁻¹ a` of an adelic point `a` of `Z` exactly when `x u ∈ Z(𝔸)`.

## Provenance

Ported from the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/Lib/Weil/DualPair/ShortIsotropicVectors.lean`, lines 253-412 (`New.Space.adelicPoints`,
`New.Space.rho_add_of_mem_adelicPoints`). There the adelic points carry the factor `x⁻¹`; here
they are Tau Ceti's `Submodule.adelicPoints` and the factor `x⁻¹` is
`FramedHermitianSpace.frameCoords.symm`.
-/

public section
noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The coordinates `w ↦ x⁻¹ w` of `𝔸^ι`, read back in `𝔸^ι` through `TauCeti.adelicVectorEquiv`,
as an `𝔸`-linear map: the image of the `𝔸`-submodule `Z(𝔸)` under it is an `𝔸`-submodule. -/
def frameCoordsSymmLinearMap : (ι → 𝔸[E]) →ₗ[𝔸[E]] (ι → 𝔸[E]) where
  toFun w := adelicVectorEquiv (𝓞 E) E ι (V.frameCoords.symm w)
  map_add' w w' := by simp only [map_add]
  map_smul' r w := by
    -- `x⁻¹` acts componentwise by matrices, which commute with scalars of `𝔸 = E_∞ × 𝔸_f`.
    funext i
    refine Prod.ext ?_ ?_ <;>
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, AdeleRing.fst_mul,
        AdeleRing.snd_mul, adelicVectorEquiv_apply, frameCoords_symm_apply, mulVec, dotProduct,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

/-- The linear map of coordinates sends `w` to `x⁻¹ w`, read in `𝔸^ι`. -/
@[simp]
theorem frameCoordsSymmLinearMap_apply (w : ι → 𝔸[E]) :
    V.frameCoordsSymmLinearMap w = adelicVectorEquiv (𝓞 E) E ι (V.frameCoords.symm w) :=
  (rfl)

/-- The coordinates `x⁻¹ a` of the adelic points `a` of a subspace `Z`. -/
def adelicPointsFrameCoords (Z : Submodule E (ι → E)) :
    Z.adelicPoints →ₜ+ (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E]) :=
  V.frameCoords.symm.toContinuousAddMonoidHom.comp (.ofClass Z.adelicPoints.subtypeL)

/-- The coordinates `x⁻¹ a` of an adelic point `a` of `Z` are those of `a` as an adelic
vector. -/
@[simp]
theorem adelicPointsFrameCoords_apply (Z : Submodule E (ι → E)) (a : Z.adelicPoints) :
    V.adelicPointsFrameCoords Z a = V.frameCoords.symm a := by
  simp [adelicPointsFrameCoords]

/-- **The adelic points of an isotropic subspace are isotropic for the adelic datum.** If `Z` is
isotropic for the form of `J`, then the datum is trivial on the coordinates of its adelic points:
`β_s (x⁻¹ a, x⁻¹ b) = 1` for all adelic points `a, b` of `Z` and every adelic Heisenberg datum
`β_s`. -/
theorem adelicHeisenbergDatum_adelicPointsFrameCoords_eq_one (t : E) (ht : t ∈ skewAdjoint E)
    {Z : Submodule E (ι → E)} (hZ : ∀ γ ∈ Z, ∀ η ∈ Z, V.gramForm γ η = 0) (a b : Z.adelicPoints) :
    adelicHeisenbergDatum ι t ht s (V.adelicPointsFrameCoords Z a)
      (V.adelicPointsFrameCoords Z b) = 1 := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  have hZ' : ∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.gram *ᵥ η = 0 := fun γ hγ η hη ↦ by
    rw [← gramForm_apply, hZ γ hγ η hη]
  -- `𝔸[E]` is the product `E_∞ × 𝔸_f`, with the `E`-algebra projections `AlgHom.fst` and
  -- `AlgHom.snd`, whose composites with the embedding of `E` are its embeddings in each factor
  -- (`AlgHom.comp_algebraMap`). `AlgHom.fst ∘ b` is `fun i ↦ (b i).1` by definition, which `rwa`
  -- closes up to; Mathlib's `AlgHom.fst_apply` does not fire on it, as `𝔸[E]` is a `def` for the
  -- product (and so for `snd`).
  have h_fst : star (fun i ↦ (b i).1) ⬝ᵥ V.gram.map (algebraMap E (InfiniteAdeleRing E)) *ᵥ
      (fun i ↦ (a i).1) = 0 := by
    have := Z.star_comp_dotProduct_mulVec_comp_eq_zero
      (AlgHom.fst E (InfiniteAdeleRing E) 𝔸ᶠ[E] :
        InfiniteAdeleRing E × 𝔸ᶠ[E] →+* InfiniteAdeleRing E)
      (fun c ↦ by simpa only [AlgHom.comp_algebraMap] using algebraMap_star_comm c) hZ' ha hb
    rwa [AlgHom.comp_algebraMap] at this
  have h_snd : star (fun i ↦ (b i).2) ⬝ᵥ V.gram.map (algebraMap E 𝔸ᶠ[E]) *ᵥ
      (fun i ↦ (a i).2) = 0 := by
    have := Z.star_comp_dotProduct_mulVec_comp_eq_zero
      (AlgHom.snd E (InfiniteAdeleRing E) 𝔸ᶠ[E] : InfiniteAdeleRing E × 𝔸ᶠ[E] →+* 𝔸ᶠ[E])
      (fun c ↦ by simpa only [AlgHom.comp_algebraMap] using algebraMap_star_comm c) hZ' ha hb
    rwa [AlgHom.comp_algebraMap] at this
  -- The frame equations `(x⁻¹)* diag(s) = J x` and `(x⁻¹)* = J x` carry the datum in the
  -- coordinates `x⁻¹ a` to the form of `J` in each component.
  have h_inf : star ((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ fun i ↦ (b i).1) ⬝ᵥ
      diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *ᵥ
        ((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ fun i ↦ (a i).1) = 0 := by
    rw [star_mulVec_dotProduct_mulVec_of_conjTranspose_mul_eq V.star_inv_frame_fst_mul_diagonal]
    simpa [Matrix.mul_assoc] using h_fst
  have h_fin : star ((↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ fun i ↦ (b i).2) ⬝ᵥ
      ((↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ fun i ↦ (a i).2) = 0 := by
    rw [← star_dotProduct_conjTranspose_mul_mulVec, ← star_eq_conjTranspose, V.star_inv_frame_snd]
    simpa [Matrix.mul_assoc] using h_snd
  rw [adelicPointsFrameCoords_apply, adelicPointsFrameCoords_apply, adelicHeisenbergDatum_apply,
    frameCoords_symm_apply, frameCoords_symm_apply, h_inf, h_fin]
  simp

/-- The coordinates `u` are those `x⁻¹ a` of an adelic point `a` of `Z` exactly when
`x u ∈ Z(𝔸)`. -/
theorem mem_range_adelicPointsFrameCoords_iff (Z : Submodule E (ι → E))
    (u : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    u ∈ Set.range (V.adelicPointsFrameCoords Z) ↔ V.frameCoords u ∈ Z.adelicPoints := by
  rw [congrArg Set.range (funext (V.adelicPointsFrameCoords_apply Z)), Set.range_comp',
    Subtype.range_coe]
  exact Set.mem_image_equiv (f := V.frameCoords.symm.toEquiv)

end TauCeti.FramedHermitianSpace
