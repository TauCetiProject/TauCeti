/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.Kronecker
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Fourier
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Stages
import TauCeti.LinearAlgebra.Matrix.Kronecker.Uncurry

/-!
# The mixed model of a space of maps with a split source

Let `D = (k, l, ι)` be an isotropic splitting of a framed hermitian space `V = (J, x)` of signs `s`
on `n` over `V₀ = (J₀, x₀)` of signs `s₀` on `n₀`, along `p`, and let `T = (J_T, x_T)` be a
framed hermitian space of signs `s′` on `n′`. The splitting induces a splitting of the space of
maps `Hom(V, T)` over `Hom(V₀, T)` (`TauCeti.IsotropicSplitting.kroneckerSource`).

Adelic vectors of `Hom(V, T)` are adelic `n′ × n` matrices `y`, by their archimedean and finite
components, in the frame coordinates of `Hom(V, T)` (`TauCeti.adelicUncurry`). We write
`yk`, `yι` and `yl` for the products of `y` with the adelic frames `x⁻¹ k`, `x⁻¹ ι x₀` and `x⁻¹ l`
of `D`. The **matrix slice** `f[X]` of `f ∈ 𝒮(Hom(V, T))` at an adelic `n′ × p` matrix `X` is the
slice of the induced splitting at the vector `x_T X`, that is the zero term of `ϱ(X kCoord x) f`.

## Main definitions

* `TauCeti.adelicUncurry`: adelic matrices read as adelic vectors.
* `TauCeti.IsotropicSplitting.homSource`: the induced splitting of `Hom(V, T)` over `Hom(V₀, T)`.
* `TauCeti.IsotropicSplitting.homSlice`: the matrix slices `f ↦ f[X]`.

## Main results

* `TauCeti.IsotropicSplitting.homSource_lVec`, `TauCeti.IsotropicSplitting.homSource_kVec`,
  `TauCeti.IsotropicSplitting.homSource_coreVec`: the adelic vectors of the induced splitting are
  the maps `X kCoord x`, `Z lCoord x` and `W x₀⁻¹ ιCoord x`.
* `TauCeti.IsotropicSplitting.hasSum_apply_homSlice`: if the theta values of the rational matrix
  slices are summable, `θ(f) = Σ_{ξ ∈ M_{n′×p}(E)} θ₀(f[x_T⁻¹ ξ])`.
* `TauCeti.IsotropicSplitting.zeroTerm_swap_homSource`: the zero term of `Hom(V, T)` for the
  splitting of `V` with `k` and `l` exchanged is the zero term of the induced splitting with `k`
  and `l` exchanged.
* `TauCeti.FramedHermitianSpace.adelicHeisenbergDatum_adelicUncurry_frame_mul`: read through the
  frame of `T`, the Heisenberg datum of the standard signs on `𝔸^{n′ × p}` is the datum of the
  signs `(i, c) ↦ s′_i`.
* `TauCeti.IsotropicSplitting.homSlice_dataHeisenbergRep`: the law of the matrix slices under the
  Heisenberg operators, `(ϱ(y) f)[X] = ψ(½ j · tr((yl)* ε′ (2X + yk))) · ϱ(yι) f[X + yk]`, the phase
  being the Heisenberg datum of the signs `(i, c) ↦ s′_i` on `𝔸^{n′ × p}`.

## References

Ported from `New.Space.Splitting.homSource`, `New.Space.Splitting.homSource_kAdelic`,
`New.Space.Splitting.homSource_lAdelic`, `New.Space.Splitting.homSource_iAdelic`,
`New.Space.Splitting.homSlice`, `New.Space.Splitting.homSlice_eq_slice`,
`New.Space.Splitting.hasSum_theta_homSlice`, `New.Space.Splitting.homSlice_rho` and the first
step of `New.Space.Splitting.symm_homSource_zeroTerm_eq_integral` in
`src/Lib/Weil/DualPair/MixedModel.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The source fixes `θ` to be the theta
functional and proves the expansion from its summation formula; here `θ` is any lattice invariant
form, the measures are those of `TauCeti.IsotropicSplitting.zeroTerm`, and the expansion assumes
the summability of the rational slices.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

/-- An adelic `m × q` matrix, by its archimedean and finite components, read as the adelic vector
`(i, j) ↦ X i j` indexed by `m × q`. -/
def adelicUncurry (E : Type*) [Field E] [NumberField E] (m q : Type*) :
    (Matrix m q (InfiniteAdeleRing E) × Matrix m q 𝔸ᶠ[E]) ≃+
      ((m × q → InfiniteAdeleRing E) × (m × q → 𝔸ᶠ[E])) where
  toFun X := (Function.uncurry X.1, Function.uncurry X.2)
  invFun u := (Function.curry u.1, Function.curry u.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The adelic vector of an adelic matrix `X` is `(i, j) ↦ X i j` in each component. -/
@[simp]
theorem adelicUncurry_apply {E : Type*} [Field E] [NumberField E] {m q : Type*}
    (X : Matrix m q (InfiniteAdeleRing E) × Matrix m q 𝔸ᶠ[E]) :
    adelicUncurry E m q X = (Function.uncurry X.1, Function.uncurry X.2) :=
  (rfl)

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n' p : Type*} [Fintype n']
  [DecidableEq n'] {s' : n' → ℤˣ} (T : FramedHermitianSpace E s')

/-- The vectors `x_T X` add with `X`. -/
theorem adelicUncurry_frame_mul_add
    (X Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    adelicUncurry E n' p ((T.frame.1 : Matrix n' n' _) * X.1, (T.frame.2 : Matrix n' n' _) * X.2) +
        adelicUncurry E n' p
          ((T.frame.1 : Matrix n' n' _) * Z.1, (T.frame.2 : Matrix n' n' _) * Z.2) =
      adelicUncurry E n' p ((T.frame.1 : Matrix n' n' _) * (X + Z).1,
        (T.frame.2 : Matrix n' n' _) * (X + Z).2) := by
  rw [← map_add, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.mul_add]

variable [Fintype p] [DecidableEq p]

/-- On the adelic `n′ × p` matrices, the map `X ↦ x_T X` is the Kronecker product
`x_T ⊗ 1` acting on their vectors. -/
theorem adelicUncurry_frame_mul (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    adelicUncurry E n' p ((T.frame.1 : Matrix n' n' _) * X.1, (T.frame.2 : Matrix n' n' _) * X.2) =
      Prod.adelicMulVec ((T.frame.1 : Matrix n' n' _) ⊗ₖ (1 : Matrix p p _),
        (T.frame.2 : Matrix n' n' _) ⊗ₖ (1 : Matrix p p _)) (adelicUncurry E n' p X) := by
  rw [Prod.adelicMulVec_apply]
  simp only [adelicUncurry_apply, kronecker_mulVec_uncurry, transpose_one, Matrix.mul_one]

/-- On the adelic `n′ × p` matrices, the map `Z ↦ J_T x_T Z` is the Kronecker product
`J_T x_T ⊗ 1` acting on their vectors. -/
theorem adelicUncurry_gram_mul_frame_mul
    (Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    adelicUncurry E n' p (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) * Z.1,
        T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) * Z.2) =
      Prod.adelicMulVec
        ((T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _)) ⊗ₖ (1 : Matrix p p _),
          (T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _)) ⊗ₖ (1 : Matrix p p _))
        (adelicUncurry E n' p Z) := by
  rw [Prod.adelicMulVec_apply]
  simp only [adelicUncurry_apply, kronecker_mulVec_uncurry, transpose_one, Matrix.mul_one]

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
  rw [adelicUncurry_frame_mul, adelicUncurry_gram_mul_frame_mul]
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

open ReproducingModel WeilData FramedHermitianSpace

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

/-! ### The adelic vectors of the induced splitting of `Hom(V, T)` -/

/-- The vector `x⁻¹ l ξ` of the induced splitting of `Hom(V, T)` at `ξ = x_T X` is the map
`X kCoord x`. -/
theorem homSource_lVec (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    (D.homSource T).lVec (adelicUncurry E n' p
        ((T.frame.1 : Matrix n' n' _) * X.1, (T.frame.2 : Matrix n' n' _) * X.2)) =
      adelicUncurry E n' n (X.1 * (D.kCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
        X.2 * (D.kCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n _))) := by
  rw [lVec_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [adelicUncurry_apply, infiniteSplitting_l, finiteSplitting_l, homSource_l,
      ← coe_units_inv, coe_inv_frame_fst_hom, coe_inv_frame_snd_hom, map_kronecker,
      Matrix.map_one _ (map_zero _) (map_one _), transpose_map, ← mul_kronecker_mul,
      kronecker_mulVec_uncurry, Matrix.mul_one, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
      transpose_mul, transpose_transpose]

/-- The vector `x⁻¹ k b` of the induced splitting of `Hom(V, T)` at `b = J_T x_T Z` is the map
`Z lCoord x`. -/
theorem homSource_kVec (Z : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    (D.homSource T).kVec (adelicUncurry E n' p
        (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) * Z.1,
          T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) * Z.2)) =
      adelicUncurry E n' n (Z.1 * (D.lCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
        Z.2 * (D.lCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n _))) := by
  rw [kVec_apply]
  -- After expanding the frames, `x_T⁻¹ J_T⁻¹ J_T x_T Z = Z`.
  refine Prod.ext ?_ ?_ <;>
    simp only [adelicUncurry_apply, infiniteSplitting_k, finiteSplitting_k, homSource_k,
      ← coe_units_inv, coe_inv_frame_fst_hom, coe_inv_frame_snd_hom, map_kronecker,
      transpose_map, ← mul_kronecker_mul, kronecker_mulVec_uncurry, ← Matrix.mul_assoc,
      transpose_mul, transpose_transpose] <;>
    rw [Matrix.mul_assoc _ (T.gram⁻¹.map _), ← Matrix.map_mul,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp T.isUnit_gram),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Units.inv_mul, Matrix.one_mul]

/-- The vector `x⁻¹ ι x₀ W` of the core of the induced splitting of `Hom(V, T)` is the map
`W x₀⁻¹ ιCoord x`. -/
theorem homSource_coreVec (Y : Matrix n' n₀ (InfiniteAdeleRing E) × Matrix n' n₀ 𝔸ᶠ[E]) :
    (D.homSource T).coreVec (adelicUncurry E n' n₀ Y) =
      adelicUncurry E n' n (Y.1 * ((V₀.frame.1 : Matrix n₀ n₀ _)⁻¹ *
          D.ιCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
        Y.2 * ((V₀.frame.2 : Matrix n₀ n₀ _)⁻¹ * D.ιCoord.map (algebraMap E _) *
          (V.frame.2 : Matrix n n _))) := by
  rw [coreVec_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [adelicUncurry_apply, infiniteSplitting_ι, finiteSplitting_ι, homSource_ι,
      ← coe_units_inv] <;>
    simp only [coe_inv_frame_fst_hom, coe_inv_frame_snd_hom, coe_frame_fst_hom, coe_frame_snd_hom,
      map_kronecker, Matrix.map_one _ (map_zero _) (map_one _), transpose_map, ← mul_kronecker_mul,
      kronecker_mulVec_uncurry, Matrix.one_mul, ← Matrix.mul_assoc, Units.inv_mul, transpose_mul,
      transpose_transpose]

/-! ### The matrix slices -/

section Slice

variable {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ) (θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ)

/-- The **matrix slice** `f ↦ f[X]` of `Hom(V, T)` at an adelic `n′ × p` matrix `X`: the slice of
the induced splitting `TauCeti.IsotropicSplitting.homSource` at the vector `x_T X`, that is the
zero term of `ϱ(X kCoord x) f` (`TauCeti.IsotropicSplitting.homSlice_apply`). -/
def homSlice (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    W.spaceOfData (pairSigns s' s) →L[ℂ] W.spaceOfData (pairSigns s' s₀) :=
  (D.homSource T).slice W μ θ θ₀ (adelicUncurry E n' p
    ((T.frame.1 : Matrix n' n' _) * X.1, (T.frame.2 : Matrix n' n' _) * X.2))

/-- The matrix slice at `X` is the zero term of `ϱ(X kCoord x) f`. -/
theorem homSlice_apply (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    D.homSlice T W μ θ θ₀ X f = (D.homSource T).zeroTerm W μ θ θ₀
      (W.dataHeisenbergRep (pairSigns s' s) (adelicUncurry E n' n
        (X.1 * (D.kCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
          X.2 * (D.kCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n _)))) f) := by
  rw [homSlice, slice_apply, homSource_lVec]

/-- The matrix slice at `x_T⁻¹ ξ`, for a rational matrix `ξ`, is the slice of the induced
splitting at the rational vector of `ξ`. -/
theorem homSlice_inv_frame_mul_map (ξ : Matrix n' p E) :
    D.homSlice T W μ θ θ₀ (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) =
      (D.homSource T).slice W μ θ θ₀
        ((FramedHermitianSpace.standard E (n' × p)).rationalVectors (Function.uncurry ξ)) := by
  rw [homSlice, rationalVectors_standard]
  simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  -- Both vectors are the entrywise images of `ξ`.
  rfl

variable {θ θ₀}

section Expansion

variable [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ h₄ h₇ hθ₀ in
/-- **The theta value is the sum of the theta values of the rational matrix slices**: if the
family `θ₀(f[x_T⁻¹ ξ])`, `ξ ∈ M_{n′×p}(E)`, is summable, its sum is `θ(f)`. Here `E` contains
primitive fourth and seventh roots of unity, `θ` is invariant under the rational vectors of
`Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for a right-invariant probability measure
on its core quotient, and the slices are taken against a right-invariant probability measure `μ`
on `𝔸^{n′ × p} / E^{n′ × p}`. -/
theorem hasSum_apply_homSlice {f : W.spaceOfData (pairSigns s' s)}
    (hf : Summable fun ξ : Matrix n' p E ↦ θ₀ (D.homSlice T W μ θ θ₀
      (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) f)) :
    HasSum (fun ξ : Matrix n' p E ↦ θ₀ (D.homSlice T W μ θ θ₀
      (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) f)) (θ f) := by
  -- Reindex the sum over `n′ × p → E` of main's expansion by `Function.uncurry`.
  let e : Matrix n' p E ≃ (n' × p → E) := (Equiv.curry n' p E).symm
  simp only [homSlice_inv_frame_mul_map] at hf ⊢
  exact (e.hasSum_iff (f := fun η ↦ θ₀ ((D.homSource T).slice W μ θ θ₀
    ((FramedHermitianSpace.standard E (n' × p)).rationalVectors η) f))).2
    ((D.homSource T).hasSum_apply_slice W μ hθ h₄ h₇ hθ₀ ((e.summable_iff).1 hf))

include hθ h₄ h₇ hθ₀ in
/-- **Exchanging the frames commutes with inducing the splitting**: the zero term of `Hom(V, T)`
for the splitting of `V` with `k` and `l` exchanged is the zero term of the induced splitting with
`k` and `l` exchanged. Here `E` contains primitive fourth and seventh roots of unity, `θ` is
invariant under the rational vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)`
for a right-invariant probability measure on its core quotient, and the zero terms are taken
against a right-invariant probability measure `μ` on `𝔸^{n′ × p} / E^{n′ × p}`. -/
theorem zeroTerm_swap_homSource :
    (D.swap.homSource T).zeroTerm W μ θ θ₀ = (D.homSource T).swap.zeroTerm W μ θ θ₀ := by
  refine (D.homSource T).swap.zeroTerm_eq_of_ι_eq W μ μ hθ h₄ h₇ hθ₀ ?_ ?_
  · rw [homSource_ι, swap_ι, homSource_ι, swap_ιCoord]
  · -- The frames are `1 ⊗ kCoordᵀ` and `J_T⁻¹ ⊗ kCoordᵀ`, orthogonal as `l` is isotropic.
    rw [swap_k, homSource_l, homSource_k, swap_lCoord, gram_hom, kCoord_def,
      conjTranspose_kronecker_mul_kronecker_mul_kronecker D.isHermitian D.isUnit,
      conjTranspose_conjTranspose, D.gram_ll, transpose_zero, kronecker_zero]

end Expansion

end Slice

section Law

omit [Fintype n'] [DecidableEq n'] in
/-- An adelic `n′ × n` matrix `Y` is `(Y x⁻¹ k)(kCoord x) + (Y x⁻¹ ι x₀)(x₀⁻¹ ιCoord x) +
(Y x⁻¹ l)(lCoord x)`, for invertible `x` and `x₀` over any ring receiving `E`. -/
theorem eq_mul_k_mul_kCoord_add_mul_ι_mul_ιCoord_add_mul_l_mul_lCoord {R : Type*} [CommRing R]
    (φ : E →+* R) (x : GL n R) (x₀ : GL n₀ R) (Y : Matrix n' n R) :
    Y = Y * ((x : Matrix n n R)⁻¹ * D.k.map φ) * (D.kCoord.map φ * (x : Matrix n n R)) +
      Y * ((x : Matrix n n R)⁻¹ * (D.ι.map φ * (x₀ : Matrix n₀ n₀ R))) *
        ((x₀ : Matrix n₀ n₀ R)⁻¹ * D.ιCoord.map φ * (x : Matrix n n R)) +
      Y * ((x : Matrix n n R)⁻¹ * D.l.map φ) * (D.lCoord.map φ * (x : Matrix n n R)) := by
  have h_sum : D.k.map φ * D.kCoord.map φ + D.ι.map φ * D.ιCoord.map φ +
      D.l.map φ * D.lCoord.map φ = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add φ),
      ← Matrix.map_add _ (map_add φ), D.k_mul_kCoord_add_ι_mul_ιCoord_add_l_mul_lCoord,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  -- Factor the right side as `Y x⁻¹ (k kCoord + ι ιCoord + l lCoord) x`.
  calc Y = Y * ((x : Matrix n n R)⁻¹ * ((D.k.map φ * D.kCoord.map φ +
        D.ι.map φ * D.ιCoord.map φ + D.l.map φ * D.lCoord.map φ) * (x : Matrix n n R))) := by
        rw [h_sum, Matrix.one_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp x.isUnit),
          Matrix.mul_one]
    _ = _ := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
          mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp x₀.isUnit)]

variable {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)) [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ hθ₀ in
/-- **The Heisenberg law of the matrix slices**: for an adelic `n′ × n` matrix `y`, with
`yk = y x⁻¹ k`, `yι = y x⁻¹ ι x₀` and `yl = y x⁻¹ l`,
`(ϱ(y) f)[X] = ψ(½ j · tr((yl)* ε′ (2X + yk))) · ϱ(yι) f[X + yk]`, the phase being the Heisenberg
datum of the signs `(i, c) ↦ s′_i` on `𝔸^{n′ × p}`. Here `θ` is invariant under the rational
vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for a finite right-invariant
measure on its core quotient, and the slices are taken against a right-invariant measure `μ` on
`𝔸^{n′ × p} / E^{n′ × p}`. -/
theorem homSlice_dataHeisenbergRep (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (Y : Matrix n' n (InfiniteAdeleRing E) × Matrix n' n 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    D.homSlice T W μ θ θ₀ X (W.dataHeisenbergRep (pairSigns s' s) (adelicUncurry E n' n Y) f) =
      adelicHeisenbergDatum (n' × p) (W.j / 2) W.half_j_mem_skewAdjoint (pairSigns s' 1)
          (adelicUncurry E n' p
            (X + (X + (Y.1 * D.infiniteSplitting.k, Y.2 * D.finiteSplitting.k))))
          (adelicUncurry E n' p (Y.1 * D.infiniteSplitting.l, Y.2 * D.finiteSplitting.l)) •
        W.dataHeisenbergRep (pairSigns s' s₀)
          (adelicUncurry E n' n₀ (Y.1 * D.infiniteSplitting.ι, Y.2 * D.finiteSplitting.ι))
          (D.homSlice T W μ θ θ₀
            (X + (Y.1 * D.infiniteSplitting.k, Y.2 * D.finiteSplitting.k)) f) := by
  -- `y` is `l (x_T yk) + ι (yι) + k (J_T x_T yl)` in the induced splitting.
  have h_dec : adelicUncurry E n' n Y =
      (D.homSource T).lVec (adelicUncurry E n' p
          ((T.frame.1 : Matrix n' n' _) * (Y.1 * D.infiniteSplitting.k),
            (T.frame.2 : Matrix n' n' _) * (Y.2 * D.finiteSplitting.k))) +
        (D.homSource T).coreVec
          (adelicUncurry E n' n₀ (Y.1 * D.infiniteSplitting.ι, Y.2 * D.finiteSplitting.ι)) +
        (D.homSource T).kVec (adelicUncurry E n' p
          (T.gram.map (algebraMap E _) * (T.frame.1 : Matrix n' n' _) *
              (Y.1 * D.infiniteSplitting.l),
            T.gram.map (algebraMap E _) * (T.frame.2 : Matrix n' n' _) *
              (Y.2 * D.finiteSplitting.l))) := by
    rw [homSource_lVec D T (Y.1 * D.infiniteSplitting.k, Y.2 * D.finiteSplitting.k),
      homSource_coreVec,
      homSource_kVec D T (Y.1 * D.infiniteSplitting.l, Y.2 * D.finiteSplitting.l),
      ← map_add, ← map_add]
    congr 1
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.snd_add, infiniteSplitting_k, finiteSplitting_k,
        infiniteSplitting_ι, finiteSplitting_ι, infiniteSplitting_l, finiteSplitting_l]
    · exact D.eq_mul_k_mul_kCoord_add_mul_ι_mul_ιCoord_add_mul_l_mul_lCoord _ V.frame.1 V₀.frame.1 _
    · exact D.eq_mul_k_mul_kCoord_add_mul_ι_mul_ιCoord_add_mul_l_mul_lCoord _ V.frame.2 V₀.frame.2 _
  have hT := (D.homSource T).isMixedLaw_slice W μ hθ hθ₀
  rw [isMixedLaw_iff] at hT
  rw [homSlice, h_dec, hT,
    adelicUncurry_frame_mul_add T X (Y.1 * D.infiniteSplitting.k, Y.2 * D.finiteSplitting.k),
    adelicUncurry_frame_mul_add T X,
    adelicHeisenbergDatum_adelicUncurry_frame_mul T _ _
      (X + (X + (Y.1 * D.infiniteSplitting.k, Y.2 * D.finiteSplitting.k)))
      (Y.1 * D.infiniteSplitting.l, Y.2 * D.finiteSplitting.l)]
  -- The remaining factor is `homSlice` at `X + yk`, unfolded.
  rfl

end Law

end IsotropicSplitting

end TauCeti
