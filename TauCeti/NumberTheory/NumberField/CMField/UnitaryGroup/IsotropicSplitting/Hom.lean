/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Kronecker
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.HomTarget
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Matrix.OrthoIntegral

/-!
# The induced splittings of spaces of maps

Let `D = (k, l, ι)` be an isotropic splitting of a framed hermitian space `V = (J, x)` of signs `s`
on `n` over `V₀ = (J₀, x₀)` of signs `s₀` on `n₀`, along `p`, and let `T = (J_T, x_T)` be a
framed hermitian space of signs `s′` on `n′`. The splitting induces splittings of the spaces of
maps `Hom(V, T)` over `Hom(V₀, T)` (`TauCeti.IsotropicSplitting.kroneckerSource`) and `Hom(T, V)`
over `Hom(T, V₀)` (`TauCeti.IsotropicSplitting.homTarget`).

Adelic vectors of `Hom(V, T)` are adelic `n′ × n` matrices, by their archimedean and finite
components, in the frame coordinates of `Hom(V, T)` (`TauCeti.adelicUncurry`); likewise adelic
vectors of `Hom(T, V)` are adelic `n × n′` matrices.

## Main definitions

* `TauCeti.IsotropicSplitting.homSource`: the induced splitting of `Hom(V, T)` over `Hom(V₀, T)`.

## Main results

* `TauCeti.IsotropicSplitting.homSource_lVec`, `TauCeti.IsotropicSplitting.homSource_kVec`,
  `TauCeti.IsotropicSplitting.homSource_coreVec`: the adelic vectors of the induced splitting are
  the maps `X kCoord x`, `Z lCoord x` and `W x₀⁻¹ ιCoord x`.
* `TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_adelicUncurry_frame_mul`: read through the
  frame of `T`, the Heisenberg datum of the standard signs on `𝔸^{n′ × p}` is the datum of the
  signs `(i, c) ↦ s′_i`.
* `TauCeti.IsotropicSplitting.adelicFramesAt_homSource_one_homScaling`: the adelic frames of the
  induced splitting at the point `1` scaled by `t = (x_T*)⁻¹ ⊗ 1`
  (`TauCeti.FramedHermitianSpace.homScaling`, a point of `GL_{n′ × p}(𝔸)`) are the Kronecker
  products of the identity with the transposed coordinates of the adelic frames of `D`, except for
  the archimedean `k` block (the `lCoordᵀ` block), which is `diag(s′) ⊗ lCoord_∞ᵀ`.
* `TauCeti.IsotropicSplitting.isAdapted_homSource`: if `D` is base-adapted, the induced splitting
  is adapted at the point `1` to `t`.
* `TauCeti.FramedHermitianSpace.isUnit_gram_map_mul_frame_fst`,
  `TauCeti.FramedHermitianSpace.isUnit_gram_map_mul_frame_snd`: the matrices `J_T x_T` are
  invertible.
* `TauCeti.IsotropicSplitting.mul_k_of_smul_kVec`: if `g` maps the adelic frame `k` to `k a`, then
  `g x⁻¹ k = x⁻¹ k a` in each component.
* `TauCeti.adelicUnitaryGroup.onHom_smul_adelicUncurry`: the pair `(g, h)` acts on adelic
  `n′ × n` matrices by `X ↦ h X g⁻¹`.
* `TauCeti.IsotropicSplitting.onHom_smul_homSource_kVec`,
  `TauCeti.IsotropicSplitting.onHom_smul_homSource_coreVec`: if `g` acts on the `k`-vectors of `D`
  by `m` and on the core vectors by `g₀` modulo `k`-vectors, then `(g, h)` acts on the vectors
  `x_T Z kCoord x` by `Z ↦ h Z m*` and on the core vectors of `Hom(V, T)` by `(g₀, h)` modulo
  `k`-vectors.
* `TauCeti.IsotropicSplitting.exists_onHom_smul_homSource_kVec`: `(g, h)` then maps the frame `k`
  of the induced splitting to `k M` with `det M = (det h)^{|p|} conj(det m)^{|n′|}`.
* `TauCeti.IsotropicSplitting.homTarget_kVec`, `TauCeti.IsotropicSplitting.homTarget_coreVec`:
  the adelic vectors of the induced splitting of `Hom(T, V)` are the maps `x⁻¹ k Z J_T x_T` and
  `x⁻¹ ι x₀ W`.
* `TauCeti.IsotropicSplitting.exists_onHom_smul_homTarget_kVec`,
  `TauCeti.IsotropicSplitting.onHom_smul_homTarget_coreVec`: if `g` acts on the `k`-vectors of `D`
  by `m` and on the core vectors by `g₀` modulo `k`-vectors, then `(h, g)` maps the frame `k` of
  the induced splitting of `Hom(T, V)` to `k M` with `det M = (det m)^{|n′|} (det h)^{−|p|}`, and
  acts on its core vectors by `(h, g₀)` modulo `k`-vectors.

## References

Ported from `New.Space.Splitting.homSource`, `New.Space.Splitting.homSource_kAdelic`,
`New.Space.Splitting.homSource_lAdelic`, `New.Space.Splitting.homSource_iAdelic`,
`New.Space.Splitting.homTarget_kAdelic`, `New.Space.Splitting.homTarget_iAdelic` and the action
computations in the proofs of
`New.Space.Splitting.homSource_zeroTerm_pairWeil` and
`New.Space.Splitting.homTarget_zeroTerm_pairWeil` in
`src/Lib/Weil/DualPair/MixedModel.lean`, and from `New.Exchange.adaptedHomBasis`,
`New.Exchange.frameAt_homSource` and `New.Exchange.isAdapted_homSource` in
`src/Lib/Weil/MixedModel/AdaptedSplitting.lean`, of the community Riemann Hypothesis repository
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

/-- The matrix `J_T x_{T,∞}` is invertible. -/
theorem isUnit_gram_map_mul_frame_fst :
    IsUnit (T.gram.map (algebraMap E (InfiniteAdeleRing E)) * (T.frame.1 : Matrix n' n' _)) :=
  (T.isUnit_gram.map (algebraMap E (InfiniteAdeleRing E)).mapMatrix).mul T.frame.1.isUnit

/-- The matrix `J_T x_{T,f}` is invertible. -/
theorem isUnit_gram_map_mul_frame_snd :
    IsUnit (T.gram.map (algebraMap E 𝔸ᶠ[E]) * (T.frame.2 : Matrix n' n' _)) :=
  (T.isUnit_gram.map (algebraMap E 𝔸ᶠ[E]).mapMatrix).mul T.frame.2.isUnit

end FramedHermitianSpace

namespace adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ}

/-- On the adelic vector of an adelic `n′ × n` matrix `X`, the action `x ↦ h x g⁻¹` of `(g, h)` is
`X ↦ h X g⁻¹`, componentwise. -/
theorem onHom_smul_adelicUncurry (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (X : Matrix n' n (InfiniteAdeleRing E) × Matrix n' n 𝔸ᶠ[E]) :
    onHom E s s' p • adelicUncurry E n' n X = adelicUncurry E n' n
      (((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 : Matrix n' n' _) * X.1 *
          (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1⁻¹ : GL n _) : Matrix n n _),
        ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 : Matrix n' n' _) * X.2 *
          (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2⁻¹ : GL n _) : Matrix n n _)) := by
  have h := adelicMulVec_kronecker_adelicUncurry
    ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 : Matrix n' n' _)
    (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1⁻¹ : GL n _) : Matrix n n _)ᵀ
    ((p.2 : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 : Matrix n' n' _)
    (((p.1 : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2⁻¹ : GL n _) : Matrix n n _)ᵀ X
  rw [Prod.adelicMulVec_apply, transpose_transpose, transpose_transpose] at h
  rw [smul_eq_mulVec, coe_onHom_fst, coe_onHom_snd, h]

end adelicUnitaryGroup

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

/-! ### The induced splitting of a base-adapted splitting -/

/-- **The frames of the induced splitting seen from `1` and scaled by `t = (x_T*)⁻¹ ⊗ 1`** are the
transposed coordinates of the adelic frames of `D`: `1 ⊗ kCoord_∞ᵀ`, `diag(s′) ⊗ lCoord_∞ᵀ` and
`1 ⊗ ιCoord_∞ᵀ` at the infinite places, and `1 ⊗ kCoord_fᵀ`, `1 ⊗ lCoord_fᵀ` and
`1 ⊗ ιCoord_fᵀ` at the finite places. -/
theorem adelicFramesAt_homSource_one_homScaling :
    (D.homSource T).adelicFramesAt 1 (T.homScaling p) =
      (fromCols (fromCols ((1 : Matrix n' n' (InfiniteAdeleRing E)) ⊗ₖ D.infiniteSplitting.kCoordᵀ)
          ((diagonal fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) ⊗ₖ
            D.infiniteSplitting.lCoordᵀ))
          ((1 : Matrix n' n' (InfiniteAdeleRing E)) ⊗ₖ D.infiniteSplitting.ιCoordᵀ),
        fromCols (fromCols ((1 : Matrix n' n' 𝔸ᶠ[E]) ⊗ₖ D.finiteSplitting.kCoordᵀ)
          ((1 : Matrix n' n' 𝔸ᶠ[E]) ⊗ₖ D.finiteSplitting.lCoordᵀ))
          ((1 : Matrix n' n' 𝔸ᶠ[E]) ⊗ₖ D.finiteSplitting.ιCoordᵀ)) := by
  -- `x_T⁻¹ J_T⁻¹ (x_T*)⁻¹` is `diag(s′)` at the infinite places and `1` at the finite places, in
  -- the form `simp` reaches.
  have hC_inf := T.inv_frame_fst_mul_inv_gram_map_mul_inv_star
  have hC_fin := T.inv_frame_snd_mul_inv_gram_map_mul_inv_star
  rw [Matrix.mul_assoc, star_eq_conjTranspose] at hC_inf hC_fin
  refine Prod.ext ?_ ?_
  on_goal 1 =>
    rw [adelicFramesAt_fst, adelicFrames_fst, frameScaling_def, coe_inv_homScaling_fst,
      coe_homScaling_fst, coe_inv_frame_fst_hom, coe_frame_fst_hom, homSource_l, homSource_k,
      homSource_ι, infiniteSplitting_kCoord, infiniteSplitting_lCoord, infiniteSplitting_ιCoord]
  on_goal 2 =>
    rw [adelicFramesAt_snd, adelicFrames_snd, frameScaling_def, coe_inv_homScaling_snd,
      coe_homScaling_snd, coe_inv_frame_snd_hom, coe_frame_snd_hom, homSource_l, homSource_k,
      homSource_ι, finiteSplitting_kCoord, finiteSplitting_lCoord, finiteSplitting_ιCoord]
  -- The same block calculation at both places.
  all_goals simp only [inv_one, OneMemClass.coe_one, Prod.fst_one, Prod.snd_one, Units.val_one,
    Matrix.one_mul, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one,
    map_kronecker, transpose_map, Matrix.map_one _ (map_zero _) (map_one _),
    conjTranspose_kronecker, star_eq_conjTranspose, conjTranspose_conjTranspose,
    conjTranspose_one, ← mul_kronecker_mul, ← transpose_mul, coe_units_inv, Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnits_det_units _), hC_inf, hC_fin]

/-- **The induced splitting of a base-adapted splitting is adapted**: if `D` is base-adapted, the
point `1` is adapted to the scaling `t = (x_T*)⁻¹ ⊗ 1` for the induced splitting of `Hom(V, T)`
over `Hom(V₀, T)`. -/
theorem isAdapted_homSource (hD : IsBaseAdapted V V₀ D) :
    (D.homSource T).IsAdapted 1 (T.homScaling p) := by
  rw [isBaseAdapted_iff, ← Prod.mk.eta (p := adelicFrames V V₀ D),
    adelicFrames_fst_eq_fromCols_infiniteSplitting,
    adelicFrames_snd_eq_fromCols_finiteSplitting] at hD
  -- The transposed coordinates `(kCoordᵀ, lCoordᵀ, ιCoordᵀ)` of the adelic frames are their
  -- entrywise conjugates `(l, k, ι)` read through `diag(s)`, times `diag(1, diag(s₀))`, at the
  -- infinite places, and the conjugates themselves at the finite places.
  have h_coords : IsOrthoIntegral
      (fromCols (fromCols D.infiniteSplitting.kCoordᵀ D.infiniteSplitting.lCoordᵀ)
          D.infiniteSplitting.ιCoordᵀ,
        fromCols (fromCols D.finiteSplitting.kCoordᵀ D.finiteSplitting.lCoordᵀ)
          D.finiteSplitting.ιCoordᵀ) := by
    have h := ((isOrthoIntegral_diagonal_intCast (E := E) s).mul hD.map_star).mul
      ((IsOrthoIntegral.one (E := E) (n := p ⊕ p)).fromBlocks
        (isOrthoIntegral_diagonal_intCast (E := E) s₀))
    dsimp only at h
    convert h using 2
    · simp only [kCoord_def, lCoord_def, ιCoord_def, transpose_mul, conjTranspose_transpose,
        diagonal_transpose,
        inv_eq_left_inv (diagonal_intCast_units_mul_self (R := InfiniteAdeleRing E) s₀),
        fromCols_map, mul_fromCols, fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero,
        add_zero, zero_add, Matrix.mul_assoc]
    · simp only [kCoord_def, lCoord_def, ιCoord_def, conjTranspose_transpose, inv_one,
        fromCols_map, fromCols_mul_fromBlocks, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_zero, add_zero, zero_add]
  -- So are the Kronecker products `1 ⊗ kCoordᵀ`, `1 ⊗ lCoordᵀ` and `1 ⊗ ιCoordᵀ` side by side:
  -- reorder the columns `n′ × ((p ⊕ p) ⊕ n₀)` of `1 ⊗ (kCoordᵀ, lCoordᵀ, ιCoordᵀ)`.
  let e : ((n' × p) ⊕ (n' × p)) ⊕ (n' × n₀) ≃ n' × ((p ⊕ p) ⊕ n₀) :=
    ((Equiv.prodSumDistrib n' p p).symm.sumCongr (Equiv.refl _)).trans
      (Equiv.prodSumDistrib n' (p ⊕ p) n₀).symm
  have h_kron : IsOrthoIntegral
      (fromCols (fromCols ((1 : Matrix n' n' _) ⊗ₖ D.infiniteSplitting.kCoordᵀ)
          ((1 : Matrix n' n' _) ⊗ₖ D.infiniteSplitting.lCoordᵀ))
          ((1 : Matrix n' n' _) ⊗ₖ D.infiniteSplitting.ιCoordᵀ),
        fromCols (fromCols ((1 : Matrix n' n' _) ⊗ₖ D.finiteSplitting.kCoordᵀ)
          ((1 : Matrix n' n' _) ⊗ₖ D.finiteSplitting.lCoordᵀ))
          ((1 : Matrix n' n' _) ⊗ₖ D.finiteSplitting.ιCoordᵀ)) := by
    convert ((IsOrthoIntegral.one (E := E) (n := n')).kronecker h_coords).submatrix
      (Equiv.refl _) e.injective using 2 <;>
      ext ⟨i, j⟩ ((⟨k, x⟩ | ⟨k, x⟩) | ⟨k, x⟩) <;> simp [e]
  -- The frames are these products times `diag(1, diag(s′) ⊗ 1, 1)`.
  have h_signs := ((IsOrthoIntegral.one (E := E) (n := n' × p)).fromBlocks
    ((isOrthoIntegral_diagonal_intCast s').kronecker (IsOrthoIntegral.one (n := p)))).fromBlocks
      (IsOrthoIntegral.one (n := n' × n₀))
  have h := h_kron.mul h_signs
  dsimp only at h
  rw [isAdapted_iff, adelicFramesAt_homSource_one_homScaling]
  convert h using 2 <;>
    simp only [fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add,
      ← mul_kronecker_mul, Matrix.one_mul, one_kronecker_one]

/-! ### The action of the pair on the induced splitting of `Hom(V, T)` -/

/-- If `g ∈ G(s)` maps the adelic frame `k` to `k a`, that is `g (x⁻¹ k v) = x⁻¹ k (a v)` for all
`v`, then in each component `g` maps the frame `x⁻¹ k` to `x⁻¹ k a`. -/
theorem mul_k_of_smul_kVec {g : adelicUnitaryGroup E s}
    {a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
    (hk : ∀ v, g • D.kVec v =
      D.kVec (Prod.adelicMulVec ((a.1 : Matrix p p (InfiniteAdeleRing E)),
        (a.2 : Matrix p p 𝔸ᶠ[E])) v)) :
    ((adelicUnitaryGroup.infinitePart E s g : GL n (InfiniteAdeleRing E)) : Matrix n n _) *
        D.infiniteSplitting.k = D.infiniteSplitting.k * (a.1 : Matrix p p _) ∧
      ((MulEquiv.subgroupCongr unitaryGroupOf_one.symm
        (adelicUnitaryGroup.finitePart E s g) : GL n 𝔸ᶠ[E]) : Matrix n n _) *
          D.finiteSplitting.k = D.finiteSplitting.k * (a.2 : Matrix p p _) := by
  simp only [adelicUnitaryGroup.smul_eq_mulVec, kVec_apply, Prod.adelicMulVec_apply,
    Prod.ext_iff] at hk
  exact ⟨mulVec_injective (funext fun v ↦ by
      simpa only [mulVec_mulVec, adelicUnitaryGroup.coe_infinitePart] using (hk (v, 0)).1),
    mulVec_injective (funext fun v ↦ by
      simpa only [mulVec_mulVec, MulEquiv.subgroupCongr_apply,
        adelicUnitaryGroup.coe_finitePart] using (hk (0, v)).2)⟩

/-- If `g ∈ G(s)` maps the adelic frame `k` to `k a`, that is `g (x⁻¹ k v) = x⁻¹ k (a v)` for all
`v`, then `x ↦ h x g⁻¹` maps the vector `x⁻¹ k (J_T x_T Z)` of the induced splitting of
`Hom(V, T)` to `x⁻¹ k (J_T x_T h Z a*)`. -/
theorem onHom_smul_homSource_kVec {g : adelicUnitaryGroup E s}
    {a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
    (hk : ∀ v, g • D.kVec v =
      D.kVec (Prod.adelicMulVec ((a.1 : Matrix p p (InfiniteAdeleRing E)),
        (a.2 : Matrix p p 𝔸ᶠ[E])) v))
    (h : adelicUnitaryGroup E s') (Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    adelicUnitaryGroup.onHom E s s' (g, h) • (D.homSource T).kVec (adelicUncurry E n' p
        (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) * Z.1,
          T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) * Z.2)) =
      (D.homSource T).kVec (adelicUncurry E n' p
        (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) *
            (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 : Matrix n' n' _) * Z.1 *
              (a.1 : Matrix p p _)ᴴ),
          T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) *
            (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 : Matrix n' n' _) * Z.2 *
              (a.2 : Matrix p p _)ᴴ))) := by
  obtain ⟨hk₁, hk₂⟩ := D.mul_k_of_smul_kVec hk
  have h₁ := D.infiniteSplitting.lCoord_mul_inv_of_mul_k _ _ hk₁
  have h₂ := D.finiteSplitting.lCoord_mul_inv_of_mul_k _ _ hk₂
  simp only [adelicUnitaryGroup.coe_infinitePart, MulEquiv.subgroupCongr_apply,
    adelicUnitaryGroup.coe_finitePart, infiniteSplitting_lCoord, finiteSplitting_lCoord,
    Matrix.mul_assoc] at h₁ h₂
  rw [homSource_kVec, homSource_kVec D T (_ * Z.1 * _, _ * Z.2 * _),
    adelicUnitaryGroup.onHom_smul_adelicUncurry]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp only [Matrix.mul_assoc, h₁, h₂]

/-- If `g ∈ G(s)` maps the adelic frame `k` to `k m`, then `x ↦ h x g⁻¹` maps the frame `k` of the
induced splitting of `Hom(V, T)` to `k M` for some `M ∈ GL_{n′ × p}(𝔸)` with
`det M = (det h)^{|p|} conj(det m)^{|n′|}` in each component: namely
`M = (J_T x_T) h (J_T x_T)⁻¹ ⊗ conj(m)`. -/
theorem exists_onHom_smul_homSource_kVec {g : adelicUnitaryGroup E s}
    {m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
    (hk : ∀ v, g • D.kVec v =
      D.kVec (Prod.adelicMulVec ((m.1 : Matrix p p (InfiniteAdeleRing E)),
        (m.2 : Matrix p p 𝔸ᶠ[E])) v))
    (h : adelicUnitaryGroup E s') :
    ∃ M : GL (n' × p) (InfiniteAdeleRing E) × GL (n' × p) 𝔸ᶠ[E],
      (∀ u, adelicUnitaryGroup.onHom E s s' (g, h) • (D.homSource T).kVec u =
        (D.homSource T).kVec (Prod.adelicMulVec ((M.1 : Matrix (n' × p) (n' × p) _),
          (M.2 : Matrix (n' × p) (n' × p) 𝔸ᶠ[E])) u)) ∧
      GeneralLinearGroup.det M.1 =
        GeneralLinearGroup.det (h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 ^
          Fintype.card p * star (GeneralLinearGroup.det m.1) ^ Fintype.card n' ∧
      GeneralLinearGroup.det M.2 =
        GeneralLinearGroup.det (h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 ^
          Fintype.card p * star (GeneralLinearGroup.det m.2) ^ Fintype.card n' := by
  -- The frames `J_T x_T` of `T`, as invertible matrices.
  obtain ⟨c₁, hc₁⟩ := T.isUnit_gram_map_mul_frame_fst
  obtain ⟨c₂, hc₂⟩ := T.isUnit_gram_map_mul_frame_snd
  refine ⟨(GeneralLinearGroup.kroneckerHom (c₁ * (h : GL n' _ × GL n' 𝔸ᶠ[E]).1 * c₁⁻¹,
        GeneralLinearGroup.inverseTranspose (star m.1)⁻¹),
      GeneralLinearGroup.kroneckerHom (c₂ * (h : GL n' (InfiniteAdeleRing E) × GL n' _).2 * c₂⁻¹,
        GeneralLinearGroup.inverseTranspose (star m.2)⁻¹)), fun u ↦ ?_, ?_, ?_⟩
  · obtain ⟨Z, rfl⟩ : ∃ Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E],
        u = adelicUncurry E n' p (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) * Z.1,
          T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) * Z.2) :=
      ⟨(((c₁⁻¹ : GL n' _) : Matrix n' n' _) * ((adelicUncurry E n' p).symm u).1,
        ((c₂⁻¹ : GL n' _) : Matrix n' n' _) * ((adelicUncurry E n' p).symm u).2), by
        rw [← hc₁, ← hc₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Units.mul_inv,
          Matrix.one_mul, Matrix.one_mul]
        exact ((adelicUncurry E n' p).apply_symm_apply u).symm⟩
    rw [D.onHom_smul_homSource_kVec T hk h Z, GeneralLinearGroup.coe_kroneckerHom,
      GeneralLinearGroup.coe_kroneckerHom, adelicMulVec_kronecker_adelicUncurry, ← hc₁, ← hc₂]
    congr 1
    simp only [Units.val_mul, GeneralLinearGroup.coe_inverseTranspose, inv_inv,
      transpose_transpose, Units.coe_star, star_eq_conjTranspose, Matrix.mul_assoc]
    rw [coe_units_inv, coe_units_inv, nonsing_inv_mul_cancel_left _ _ (isUnits_det_units _),
      nonsing_inv_mul_cancel_left _ _ (isUnits_det_units _)]
  all_goals
    ext1
    simp only [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.coe_kroneckerHom,
      det_kronecker, Units.val_mul, det_units_conj, GeneralLinearGroup.coe_inverseTranspose,
      inv_inv, det_transpose, Units.coe_star, star_eq_conjTranspose, det_conjTranspose,
      Units.val_pow_eq_pow_val]

/-- If `g ∈ G(s)` acts on the core modulo the adelic frame `k` by `g₀`, then in each component
`g` maps the core frame `x⁻¹ ι x₀` to `x⁻¹ ι x₀ g₀` plus a matrix in the frame `x⁻¹ k`. -/
theorem exists_mul_ι_of_smul_coreVec {g : adelicUnitaryGroup E s} {g₀ : adelicUnitaryGroup E s₀}
    (hcore : ∀ w, ∃ b, g • D.coreVec w = D.coreVec (g₀ • w) + D.kVec b) :
    (∃ B, ((adelicUnitaryGroup.infinitePart E s g : GL n (InfiniteAdeleRing E)) :
      Matrix n n _) * D.infiniteSplitting.ι = D.infiniteSplitting.ι *
        ((adelicUnitaryGroup.infinitePart E s₀ g₀ : GL n₀ (InfiniteAdeleRing E)) : Matrix n₀ n₀ _) +
          D.infiniteSplitting.k * B) ∧
    ∃ B, ((MulEquiv.subgroupCongr unitaryGroupOf_one.symm
      (adelicUnitaryGroup.finitePart E s g) : GL n 𝔸ᶠ[E]) : Matrix n n _) * D.finiteSplitting.ι =
        D.finiteSplitting.ι * ((MulEquiv.subgroupCongr unitaryGroupOf_one.symm
          (adelicUnitaryGroup.finitePart E s₀ g₀) : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ _) +
          D.finiteSplitting.k * B := by
  simp only [adelicUnitaryGroup.smul_eq_mulVec, kVec_apply, coreVec_apply, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add] at hcore
  refine ⟨⟨D.infiniteSplitting.kCoord *
      (((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n _) * D.infiniteSplitting.ι -
        D.infiniteSplitting.ι *
          ((g₀ : GL n₀ (InfiniteAdeleRing E) × GL n₀ 𝔸ᶠ[E]).1 : Matrix n₀ n₀ _)),
      mulVec_injective (funext fun w ↦ ?_)⟩, ⟨D.finiteSplitting.kCoord *
      (((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n _) * D.finiteSplitting.ι -
        D.finiteSplitting.ι *
          ((g₀ : GL n₀ (InfiniteAdeleRing E) × GL n₀ 𝔸ᶠ[E]).2 : Matrix n₀ n₀ _)),
      mulVec_injective (funext fun w ↦ ?_)⟩⟩
  · obtain ⟨b, hb, -⟩ := hcore (w, 0)
    simp only [adelicUnitaryGroup.coe_infinitePart, add_mulVec, sub_mulVec,
      ← mulVec_mulVec] at hb ⊢
    rw [hb, add_sub_cancel_left, mulVec_mulVec (M := D.infiniteSplitting.kCoord), kCoord_mul_k,
      one_mulVec]
  · obtain ⟨b, -, hb⟩ := hcore (0, w)
    simp only [MulEquiv.subgroupCongr_apply, adelicUnitaryGroup.coe_finitePart, add_mulVec,
      sub_mulVec, ← mulVec_mulVec] at hb ⊢
    rw [hb, add_sub_cancel_left, mulVec_mulVec (M := D.finiteSplitting.kCoord), kCoord_mul_k,
      one_mulVec]

/-- If `g ∈ G(s)` acts on the core modulo the adelic frame `k` by `g₀`, that is
`g (x⁻¹ ι x₀ w) = x⁻¹ ι x₀ (g₀ w)` plus a vector of `k`, then `x ↦ h x g⁻¹` acts on the core of the
induced splitting of `Hom(V, T)` modulo its frame `k` by `x ↦ h x g₀⁻¹`. -/
theorem onHom_smul_homSource_coreVec {g : adelicUnitaryGroup E s} {g₀ : adelicUnitaryGroup E s₀}
    (hcore : ∀ w, ∃ b, g • D.coreVec w = D.coreVec (g₀ • w) + D.kVec b)
    (h : adelicUnitaryGroup E s') (w : (n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) :
    ∃ b, adelicUnitaryGroup.onHom E s s' (g, h) • (D.homSource T).coreVec w =
      (D.homSource T).coreVec (adelicUnitaryGroup.onHom E s₀ s' (g₀, h) • w) +
        (D.homSource T).kVec b := by
  obtain ⟨⟨B₁, hB₁⟩, B₂, hB₂⟩ := D.exists_mul_ι_of_smul_coreVec hcore
  have h₁ := D.infiniteSplitting.ιCoord_mul_inv_of_mul_ι _ _ _ hB₁
  have h₂ := D.finiteSplitting.ιCoord_mul_inv_of_mul_ι _ _ _ hB₂
  simp only [adelicUnitaryGroup.coe_infinitePart, MulEquiv.subgroupCongr_apply,
    adelicUnitaryGroup.coe_finitePart, infiniteSplitting_lCoord, finiteSplitting_lCoord,
    infiniteSplitting_ιCoord, finiteSplitting_ιCoord, Matrix.mul_assoc] at h₁ h₂
  obtain ⟨Y, rfl⟩ := (adelicUncurry E n' n₀).surjective w
  refine ⟨adelicUncurry E n' p
    (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) *
      (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 : Matrix n' n' _) * Y.1 *
        ((diagonal fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E))⁻¹ * B₁ᴴ)),
    T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) *
      (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 : Matrix n' n' _) * Y.2 *
        ((1 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * B₂ᴴ))), ?_⟩
  rw [homSource_kVec D T (_ * Y.1 * _, _ * Y.2 * _), homSource_coreVec,
    adelicUnitaryGroup.onHom_smul_adelicUncurry, adelicUnitaryGroup.onHom_smul_adelicUncurry,
    homSource_coreVec, ← map_add]
  congr 1
  refine Prod.ext ?_ ?_ <;>
    simp only [Matrix.mul_assoc, Matrix.mul_add, Prod.fst_add, Prod.snd_add, h₁, h₂]

/-! ### The induced splitting of `Hom(T, V)` and the action of the pair on it -/

/-- The vector `x⁻¹ k b` of the induced splitting of `Hom(T, V)` at `b = Z` is the map
`x⁻¹ k Z J_T x_T`. -/
theorem homTarget_kVec (Z : Matrix p n' (InfiniteAdeleRing E) × Matrix p n' 𝔸ᶠ[E]) :
    (D.homTarget T).kVec (adelicUncurry E p n' Z) =
      adelicUncurry E n n'
        (D.infiniteSplitting.k * Z.1 * (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _)),
          D.finiteSplitting.k * Z.2 *
            (T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _))) := by
  rw [kVec_apply, infiniteSplitting_k, finiteSplitting_k, homTarget_k,
    mulVec_inv_frame_hom_mul_map_kronecker, infiniteSplitting_k, finiteSplitting_k, coe_units_inv,
    coe_units_inv]

/-- The vector `x⁻¹ ι x₀ W` of the core of the induced splitting of `Hom(T, V)` is the map
`x⁻¹ ι x₀ W`. -/
theorem homTarget_coreVec (Y : Matrix n₀ n' (InfiniteAdeleRing E) × Matrix n₀ n' 𝔸ᶠ[E]) :
    (D.homTarget T).coreVec (adelicUncurry E n₀ n' Y) =
      adelicUncurry E n n' (D.infiniteSplitting.ι * Y.1, D.finiteSplitting.ι * Y.2) := by
  rw [coreVec_apply, infiniteSplitting_ι, finiteSplitting_ι, homTarget_ι,
    ← coe_units_inv (T.hom V).frame.1, ← coe_units_inv (T.hom V).frame.2,
    coe_frame_fst_hom T V₀, coe_frame_snd_hom T V₀, map_kronecker, map_kronecker,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _),
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
    mulVec_inv_frame_hom_mul_kronecker, infiniteSplitting_ι, finiteSplitting_ι]
  -- `x_T⁻¹ x_T = 1`.
  simp only [← coe_units_inv, ← Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

/-- If `g ∈ G(s)` maps the adelic frame `k` to `k m`, then `x ↦ g x h⁻¹` maps the frame `k` of the
induced splitting of `Hom(T, V)` to `k M` for some `M ∈ GL_{p × n′}(𝔸)` with
`det M = (det m)^{|n′|} (det h)^{−|p|}` in each component: namely
`M = m ⊗ ((J_T x_T) h⁻¹ (J_T x_T)⁻¹)ᵀ`. -/
theorem exists_onHom_smul_homTarget_kVec {g : adelicUnitaryGroup E s}
    {m : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}
    (hk : ∀ v, g • D.kVec v =
      D.kVec (Prod.adelicMulVec ((m.1 : Matrix p p (InfiniteAdeleRing E)),
        (m.2 : Matrix p p 𝔸ᶠ[E])) v))
    (h : adelicUnitaryGroup E s') :
    ∃ M : GL (p × n') (InfiniteAdeleRing E) × GL (p × n') 𝔸ᶠ[E],
      (∀ u, adelicUnitaryGroup.onHom E s' s (h, g) • (D.homTarget T).kVec u =
        (D.homTarget T).kVec (Prod.adelicMulVec ((M.1 : Matrix (p × n') (p × n') _),
          (M.2 : Matrix (p × n') (p × n') 𝔸ᶠ[E])) u)) ∧
      GeneralLinearGroup.det M.1 = GeneralLinearGroup.det m.1 ^ Fintype.card n' *
        (GeneralLinearGroup.det (h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1)⁻¹ ^
          Fintype.card p ∧
      GeneralLinearGroup.det M.2 = GeneralLinearGroup.det m.2 ^ Fintype.card n' *
        (GeneralLinearGroup.det (h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2)⁻¹ ^
          Fintype.card p := by
  -- The frames `J_T x_T` of `T`, as invertible matrices.
  obtain ⟨c₁, hc₁⟩ := T.isUnit_gram_map_mul_frame_fst
  obtain ⟨c₂, hc₂⟩ := T.isUnit_gram_map_mul_frame_snd
  obtain ⟨hk₁, hk₂⟩ := D.mul_k_of_smul_kVec hk
  simp only [adelicUnitaryGroup.coe_infinitePart, MulEquiv.subgroupCongr_apply,
    adelicUnitaryGroup.coe_finitePart] at hk₁ hk₂
  refine ⟨(GeneralLinearGroup.kroneckerHom (m.1, GeneralLinearGroup.inverseTranspose
        (c₁ * (h : GL n' _ × GL n' 𝔸ᶠ[E]).1 * c₁⁻¹)),
      GeneralLinearGroup.kroneckerHom (m.2, GeneralLinearGroup.inverseTranspose
        (c₂ * (h : GL n' (InfiniteAdeleRing E) × GL n' _).2 * c₂⁻¹))), fun u ↦ ?_, ?_, ?_⟩
  · obtain ⟨Z, rfl⟩ := (adelicUncurry E p n').surjective u
    rw [homTarget_kVec, adelicUnitaryGroup.onHom_smul_adelicUncurry,
      GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_kroneckerHom,
      adelicMulVec_kronecker_adelicUncurry, homTarget_kVec, ← hc₁, ← hc₂]
    congr 1
    simp only [GeneralLinearGroup.coe_inverseTranspose, transpose_transpose, _root_.mul_inv_rev,
      inv_inv, Units.val_mul, ← Matrix.mul_assoc, hk₁, hk₂]
    rw [coe_units_inv c₁, coe_units_inv c₂, nonsing_inv_mul_cancel_right _ _ (isUnits_det_units _),
      nonsing_inv_mul_cancel_right _ _ (isUnits_det_units _)]
  all_goals
    ext1
    simp only [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.coe_kroneckerHom,
      det_kronecker, GeneralLinearGroup.coe_inverseTranspose, det_transpose, _root_.mul_inv_rev,
      inv_inv, Units.val_mul, Units.val_pow_eq_pow_val, coe_units_inv, det_mul, det_nonsing_inv]
    -- `det (c h⁻¹ c⁻¹) = det h⁻¹`.
    rw [← Ring.inverse_unit, GeneralLinearGroup.val_det_apply, mul_left_comm,
      Ring.mul_inverse_cancel _ ((isUnit_iff_isUnit_det _).mp (Units.isUnit _)), mul_one]

/-- If `g ∈ G(s)` acts on the core modulo the adelic frame `k` by `g₀`, that is
`g (x⁻¹ ι x₀ w) = x⁻¹ ι x₀ (g₀ w)` plus a vector of `k`, then `x ↦ g x h⁻¹` acts on the core of the
induced splitting of `Hom(T, V)` modulo its frame `k` by `x ↦ g₀ x h⁻¹`. -/
theorem onHom_smul_homTarget_coreVec {g : adelicUnitaryGroup E s} {g₀ : adelicUnitaryGroup E s₀}
    (hcore : ∀ w, ∃ b, g • D.coreVec w = D.coreVec (g₀ • w) + D.kVec b)
    (h : adelicUnitaryGroup E s') (w : (n₀ × n' → InfiniteAdeleRing E) × (n₀ × n' → 𝔸ᶠ[E])) :
    ∃ b, adelicUnitaryGroup.onHom E s' s (h, g) • (D.homTarget T).coreVec w =
      (D.homTarget T).coreVec (adelicUnitaryGroup.onHom E s' s₀ (h, g₀) • w) +
        (D.homTarget T).kVec b := by
  obtain ⟨⟨B₁, hB₁⟩, B₂, hB₂⟩ := D.exists_mul_ι_of_smul_coreVec hcore
  simp only [adelicUnitaryGroup.coe_infinitePart, MulEquiv.subgroupCongr_apply,
    adelicUnitaryGroup.coe_finitePart] at hB₁ hB₂
  -- The frames `J_T x_T` of `T` are invertible.
  have hc₁ := (isUnit_iff_isUnit_det _).mp T.isUnit_gram_map_mul_frame_fst
  have hc₂ := (isUnit_iff_isUnit_det _).mp T.isUnit_gram_map_mul_frame_snd
  obtain ⟨Y, rfl⟩ := (adelicUncurry E n₀ n').surjective w
  refine ⟨adelicUncurry E p n'
    (B₁ * Y.1 *
        (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
          (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _))⁻¹,
      B₂ * Y.2 *
        (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
          (T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _))⁻¹), ?_⟩
  rw [homTarget_coreVec, adelicUnitaryGroup.onHom_smul_adelicUncurry,
    adelicUnitaryGroup.onHom_smul_adelicUncurry, homTarget_coreVec, homTarget_kVec, ← map_add]
  congr 1
  refine Prod.ext ?_ ?_ <;>
    simp only [Prod.fst_add, Prod.snd_add, ← Matrix.mul_assoc, hB₁, hB₂, Matrix.add_mul,
      nonsing_inv_mul_cancel_right _ _ hc₁, nonsing_inv_mul_cancel_right _ _ hc₂]

end IsotropicSplitting

end TauCeti
