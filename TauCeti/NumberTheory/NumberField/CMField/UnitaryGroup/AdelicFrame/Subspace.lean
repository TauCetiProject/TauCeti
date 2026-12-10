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

## Main definitions

* `TauCeti.FramedHermitianSpace.adelicPointsFrameCoords`: `a ↦ x⁻¹ a` on the adelic points of a
  subspace, as a continuous additive homomorphism.

## Main results

* `TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_frameCoords_symm_eq_one`: on the adelic
  points of an isotropic subspace, `β_s (x⁻¹ a, x⁻¹ b) = 1`.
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

/-- **The adelic points of an isotropic subspace are isotropic for the adelic datum.** If `Z` is
isotropic for the form of `J`, then `β_s (x⁻¹ a, x⁻¹ b) = 1` for all adelic points `a, b` of `Z`
and every adelic Heisenberg datum `β_s`. -/
theorem adelicHeisenbergDatum_frameCoords_symm_eq_one (t : E) (ht : t ∈ skewAdjoint E)
    {Z : Submodule E (ι → E)} (hZ : ∀ γ ∈ Z, ∀ η ∈ Z, V.gramForm γ η = 0) {a b : ι → 𝔸[E]}
    (ha : a ∈ Z.adelicPoints) (hb : b ∈ Z.adelicPoints) :
    adelicHeisenbergDatum ι t ht s (V.frameCoords.symm a) (V.frameCoords.symm b) = 1 := by
  have hZ' : ∀ γ ∈ Z, ∀ η ∈ Z, star γ ⬝ᵥ V.gram *ᵥ η = 0 := fun γ hγ η hη ↦ by
    rw [← gramForm_apply, hZ γ hγ η hη]
  -- `𝔸[E]` is the product `E_∞ × 𝔸_f`: its components are the ring homomorphisms `RingHom.fst`
  -- and `RingHom.snd`, whose restrictions to `E` are its embeddings in `E_∞` and in `𝔸_f`.
  -- `RingHom.fst ∘ b` is `fun i ↦ (b i).1` by definition, which `rwa` closes up to; Mathlib's
  -- `RingHom.coe_fst` does not fire on it, as `𝔸[E]` is a `def` for the product (and so for `snd`).
  have h_alg₁ : (RingHom.fst (InfiniteAdeleRing E) 𝔸ᶠ[E]).comp (algebraMap E 𝔸[E]) =
      algebraMap E (InfiniteAdeleRing E) :=
    RingHom.ext (AdeleRing.algebraMap_fst_def (𝓞 E) E)
  have h_alg₂ : (RingHom.snd (InfiniteAdeleRing E) 𝔸ᶠ[E]).comp (algebraMap E 𝔸[E]) =
      algebraMap E 𝔸ᶠ[E] :=
    RingHom.ext (AdeleRing.algebraMap_snd_def (𝓞 E) E)
  have h_fst : star (fun i ↦ (b i).1) ⬝ᵥ V.gram.map (algebraMap E (InfiniteAdeleRing E)) *ᵥ
      (fun i ↦ (a i).1) = 0 := by
    have := Z.star_comp_dotProduct_mulVec_comp_eq_zero (RingHom.fst _ 𝔸ᶠ[E])
      (fun c ↦ by simpa only [← RingHom.comp_apply, h_alg₁] using algebraMap_star_comm c) hZ' ha hb
    rwa [h_alg₁] at this
  have h_snd : star (fun i ↦ (b i).2) ⬝ᵥ V.gram.map (algebraMap E 𝔸ᶠ[E]) *ᵥ
      (fun i ↦ (a i).2) = 0 := by
    have := Z.star_comp_dotProduct_mulVec_comp_eq_zero (RingHom.snd _ 𝔸ᶠ[E])
      (fun c ↦ by simpa only [← RingHom.comp_apply, h_alg₂] using algebraMap_star_comm c) hZ' ha hb
    rwa [h_alg₂] at this
  -- The frame equations `(x⁻¹)* diag(s) = J x` and `(x⁻¹)* = J x` carry the datum in the
  -- coordinates `x⁻¹ a` to the form of `J` in each component.
  have h_inf : star ((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ fun i ↦ (b i).1) ⬝ᵥ
      diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *ᵥ
        ((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ fun i ↦ (a i).1) = 0 := by
    rw [star_mulVec_dotProduct_mulVec_of_conjTranspose_mul_eq V.star_inv_frame_fst_mul_diagonal,
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, h_fst]
  have h_fin : star ((↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ fun i ↦ (b i).2) ⬝ᵥ
      ((↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ fun i ↦ (a i).2) = 0 := by
    rw [← star_dotProduct_conjTranspose_mul_mulVec, ← star_eq_conjTranspose, V.star_inv_frame_snd,
      Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, h_snd]
  rw [adelicHeisenbergDatum_apply, frameCoords_symm_apply, frameCoords_symm_apply, h_inf, h_fin]
  simp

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

/-- The coordinates `u` are those `x⁻¹ a` of an adelic point `a` of `Z` exactly when
`x u ∈ Z(𝔸)`. -/
theorem mem_range_adelicPointsFrameCoords_iff (Z : Submodule E (ι → E))
    (u : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    u ∈ Set.range (V.adelicPointsFrameCoords Z) ↔ V.frameCoords u ∈ Z.adelicPoints := by
  refine ⟨?_, fun h ↦ ⟨⟨_, h⟩, by simp⟩⟩
  rintro ⟨a, rfl⟩
  rw [adelicPointsFrameCoords_apply, ContinuousAddEquiv.apply_symm_apply]
  exact a.property

end TauCeti.FramedHermitianSpace
