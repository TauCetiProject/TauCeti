/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Kronecker
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicVectors

/-!
# The induced splitting of a space of maps

Let `D = (k, l, ι)` be an isotropic splitting of a framed hermitian space `V = (J, x)` of signs `s`
on `n` over `V₀ = (J₀, x₀)` of signs `s₀` on `n₀`, along `p`, and let `T = (J_T, x_T)` be a
framed hermitian space of signs `s′` on `n′`. The splitting induces a splitting of the space of
maps `Hom(V, T)` over `Hom(V₀, T)` (`TauCeti.IsotropicSplitting.kroneckerSource`).

Adelic vectors of `Hom(V, T)` are adelic `n′ × n` matrices, by their archimedean and finite
components, in the frame coordinates of `Hom(V, T)` (`TauCeti.adelicUncurry`).

## Main definitions

* `TauCeti.IsotropicSplitting.homSource`: the induced splitting of `Hom(V, T)` over `Hom(V₀, T)`.

## Main results

* `TauCeti.IsotropicSplitting.homSource_lVec`, `TauCeti.IsotropicSplitting.homSource_kVec`,
  `TauCeti.IsotropicSplitting.homSource_coreVec`: the adelic vectors of the induced splitting are
  the maps `X kCoord x`, `Z lCoord x` and `W x₀⁻¹ ιCoord x`.
* `TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_adelicUncurry_frame_mul`: read through the
  frame of `T`, the Heisenberg datum of the standard signs on `𝔸^{n′ × p}` is the datum of the
  signs `(i, c) ↦ s′_i`.

## References

Ported from `New.Space.Splitting.homSource`, `New.Space.Splitting.homSource_kAdelic`,
`New.Space.Splitting.homSource_lAdelic` and `New.Space.Splitting.homSource_iAdelic` in
`src/Lib/Weil/DualPair/MixedModel.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open Matrix NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n' p : Type*} [Fintype n']
  [DecidableEq n'] [Fintype p] [DecidableEq p] {s' : n' → ℤˣ} (T : FramedHermitianSpace E s')

/-- **The Heisenberg datum on the vectors `x_T Z`**: the datum `β_1` of the standard signs on
`𝔸^{n′ × p}` at `x_T Z` and `J_T x_T Z′` is the datum of the signs `(i, c) ↦ s′_i` at `Z` and
`Z′`, for any skew-adjoint `t ∈ E`. -/
theorem adelicHeisenbergDatum_adelicUncurry_frame_mul (t : E) (ht : t ∈ skewAdjoint E)
    (Z Z' : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    adelicHeisenbergDatum (n' × p) t ht 1
        (adelicUncurry E n' p
          ((T.frame.1 : Matrix n' n' _) * Z.1, (T.frame.2 : Matrix n' n' _) * Z.2))
        (adelicUncurry E n' p (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) * Z'.1,
          T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) * Z'.2)) =
      adelicHeisenbergDatum (n' × p) t ht (pairSigns s' 1)
        (adelicUncurry E n' p Z) (adelicUncurry E n' p Z') := by
  rw [adelicUncurry_mul, adelicUncurry_mul]
  refine adelicHeisenbergDatum_adelicMulVec _ _ ?_ ?_ _ _
  · rw [diagonal_pairSigns]
    simp only [Pi.one_apply, Units.val_one, Int.cast_one, diagonal_one, Matrix.mul_one,
      conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, conjTranspose_mul,
      ← conjTranspose_map _ (fun r ↦ algebraMap_star_comm r), T.isHermitian_gram.eq]
    rw [← star_eq_conjTranspose, T.star_mul_gram_mul_fst]
  · simp only [conjTranspose_kronecker, ← mul_kronecker_mul,
      conjTranspose_one, Matrix.one_mul, conjTranspose_mul,
      ← conjTranspose_map _ (fun r ↦ algebraMap_star_comm r), T.isHermitian_gram.eq]
    rw [← star_eq_conjTranspose, T.star_mul_gram_mul_snd, one_kronecker_one]

end FramedHermitianSpace

namespace IsotropicSplitting

open FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s')

/-! ### The induced splittings -/

/-- The splitting of the space of maps `Hom(V, T)` over `Hom(V₀, T)` along `n′ × p` induced by a
splitting `D` of `V` over `V₀`: the frame `k` consists of the maps `Z ↦ J_T⁻¹ Z lCoord`, the frame
`l` of the maps `Z ↦ Z kCoord`, and the core embedding is `W ↦ W ιCoord`. -/
def homSource : IsotropicSplitting (V.hom T).gram (V₀.hom T).gram (n' × p) :=
  (D.kroneckerSource T.isHermitian_gram T.isUnit_gram).copy (gram_hom V T) (gram_hom V₀ T)

/-- The frame `k` of the induced splitting of `Hom(V, T)` is `J_T⁻¹ ⊗ lCoordᵀ`. -/
@[simp] theorem homSource_k : (D.homSource T).k = T.gram⁻¹ ⊗ₖ D.lCoordᵀ := by
  rw [homSource, copy_k, kroneckerSource_k]

/-- The frame `l` of the induced splitting of `Hom(V, T)` is `1 ⊗ kCoordᵀ`. -/
@[simp] theorem homSource_l : (D.homSource T).l = 1 ⊗ₖ D.kCoordᵀ := by
  rw [homSource, copy_l, kroneckerSource_l]

/-- The core embedding of the induced splitting of `Hom(V, T)` is `1 ⊗ ιCoordᵀ`. -/
@[simp] theorem homSource_ι : (D.homSource T).ι = 1 ⊗ₖ D.ιCoordᵀ := by
  rw [homSource, copy_ι, kroneckerSource_ι]

/-- The coordinate `kCoord` of the induced splitting of `Hom(V, T)` is `J_T ⊗ lᵀ`. -/
@[simp] theorem homSource_kCoord : (D.homSource T).kCoord = T.gram ⊗ₖ D.lᵀ := by
  rw [kCoord_def, homSource_l, gram_hom, ← kroneckerSource_l D T.isHermitian_gram T.isUnit_gram,
    ← kCoord_def, kroneckerSource_kCoord]

/-- The coordinate `lCoord` of the induced splitting of `Hom(V, T)` is `1 ⊗ kᵀ`. -/
@[simp] theorem homSource_lCoord : (D.homSource T).lCoord = 1 ⊗ₖ D.kᵀ := by
  rw [lCoord_def, homSource_k, gram_hom, ← kroneckerSource_k D T.isHermitian_gram T.isUnit_gram,
    ← lCoord_def, kroneckerSource_lCoord]

/-- The coordinate `ιCoord` of the induced splitting of `Hom(V, T)` is `1 ⊗ ιᵀ`. -/
@[simp] theorem homSource_ιCoord : (D.homSource T).ιCoord = 1 ⊗ₖ D.ιᵀ := by
  rw [ιCoord_def, homSource_ι, gram_hom, gram_hom,
    ← kroneckerSource_ι D T.isHermitian_gram T.isUnit_gram, ← ιCoord_def, kroneckerSource_ιCoord]

/-! ### The adelic vectors of the induced splitting of `Hom(V, T)` -/

/-- The vector `x⁻¹ l ξ` of the induced splitting of `Hom(V, T)` at `ξ = x_T X` is the map
`X kCoord x`. -/
theorem homSource_lVec (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    (D.homSource T).lVec (adelicUncurry E n' p
        ((T.frame.1 : Matrix n' n' _) * X.1, (T.frame.2 : Matrix n' n' _) * X.2)) =
      adelicUncurry E n' n (X.1 * (D.kCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
        X.2 * (D.kCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n _))) := by
  rw [lVec_apply, infiniteSplitting_l, finiteSplitting_l, homSource_l,
    mulVec_inv_frame_hom_mul_map_kronecker]
  -- `x_T⁻¹ (x_T X) = X`.
  simp only [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]

/-- The vector `x⁻¹ k b` of the induced splitting of `Hom(V, T)` at `b = J_T x_T Z` is the map
`Z lCoord x`. -/
theorem homSource_kVec (Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    (D.homSource T).kVec (adelicUncurry E n' p
        (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) * Z.1,
          T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) * Z.2)) =
      adelicUncurry E n' n (Z.1 * (D.lCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
        Z.2 * (D.lCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n _))) := by
  rw [kVec_apply, infiniteSplitting_k, finiteSplitting_k, homSource_k,
    mulVec_inv_frame_hom_mul_map_kronecker]
  -- `x_T⁻¹ J_T⁻¹ (J_T x_T Z) = Z`.
  simp only [← Matrix.mul_assoc, mul_inv_gram_map_mul_gram_map, Units.inv_mul, Matrix.one_mul]

/-- The vector `x⁻¹ ι x₀ W` of the core of the induced splitting of `Hom(V, T)` is the map
`W x₀⁻¹ ιCoord x`. -/
theorem homSource_coreVec (Y : Matrix n' n₀ (InfiniteAdeleRing E) × Matrix n' n₀ 𝔸ᶠ[E]) :
    (D.homSource T).coreVec (adelicUncurry E n' n₀ Y) =
      adelicUncurry E n' n (Y.1 * ((V₀.frame.1 : Matrix n₀ n₀ _)⁻¹ *
          D.ιCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
        Y.2 * ((V₀.frame.2 : Matrix n₀ n₀ _)⁻¹ * D.ιCoord.map (algebraMap E _) *
          (V.frame.2 : Matrix n n _))) := by
  rw [coreVec_apply, infiniteSplitting_ι, finiteSplitting_ι, homSource_ι,
    ← coe_units_inv (V.hom T).frame.1, ← coe_units_inv (V.hom T).frame.2,
    coe_frame_fst_hom V₀ T, coe_frame_snd_hom V₀ T, map_kronecker, map_kronecker, transpose_map,
    transpose_map,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _)]
  -- `(1 ⊗ ιCoordᵀ) (x_T ⊗ (x₀⁻¹)ᵀ) = x_T ⊗ (x₀⁻¹ ιCoord)ᵀ`.
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← transpose_mul, ← transpose_mul, Matrix.one_mul,
    Matrix.one_mul]
  rw [mulVec_inv_frame_hom_mul_kronecker]
  simp only [← coe_units_inv, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

end IsotropicSplitting

end TauCeti
