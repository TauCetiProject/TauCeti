/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Stages
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Determinant
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Vacuum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Fourier
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Integrable
import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar.Prod

/-!
# The mixed model of a space of maps with a split source

Let `D = (k, l, ι)` be an isotropic splitting of a framed hermitian space `V = (J, x)` of signs `s`
on `n` over `V₀ = (J₀, x₀)` of signs `s₀` on `n₀`, along `p`, and let `T = (J_T, x_T)` be a
framed hermitian space of signs `s′` on `n′`. The splitting induces a splitting of the space of
maps `Hom(V, T)` over `Hom(V₀, T)` (`TauCeti.IsotropicSplitting.homSource`), whose adelic vectors
are adelic `n′ × n` matrices (`TauCeti.adelicUncurry`). We write `yk`, `yι` and `yl` for the
products of an adelic `n′ × n` matrix `y` with the adelic frames `x⁻¹ k`, `x⁻¹ ι x₀` and `x⁻¹ l`
of `D`. The **matrix slice** `f[X]` of `f ∈ 𝒮(Hom(V, T))` at an adelic `n′ × p` matrix `X` is the
slice of the induced splitting at the vector `x_T X`, that is the zero term of `ϱ(X kCoord x) f`.

## Main definitions

* `TauCeti.IsotropicSplitting.homSlice`: the matrix slices `f ↦ f[X]`.

## Main results

* `TauCeti.IsotropicSplitting.homSlice_eq_slice_adelicMulVec`: the matrix slice at `X` is the
  slice of the induced splitting at `t^{-*} X`, where `t = (x_T⁻¹)* ⊗ 1` is the point to which the
  induced splitting of a base-adapted `D` is adapted.
* `TauCeti.IsotropicSplitting.hasSum_apply_homSlice`: the theta expansion
  `θ(f) = ∑_{ξ ∈ M_{n′×p}(E)} θ₀(f[x_T⁻¹ ξ])`.
* `TauCeti.IsotropicSplitting.zeroTerm_homSource_swap`: the zero term of `Hom(V, T)` for the
  splitting of `V` with `k` and `l` exchanged is the zero term of the induced splitting with `k`
  and `l` exchanged.
* `TauCeti.IsotropicSplitting.measureReal_smul_zeroTerm_homSource_swap`: that zero term is the
  integral of the matrix slices, `ν(𝓕) · ev(f) = ∫ f[x] dν(x)` for a Haar measure `ν` on
  `𝔸^{n′ × p}` and a fundamental domain `𝓕` of `E^{n′ × p}`.
* `TauCeti.IsotropicSplitting.homSlice_dataHeisenbergRep`: the law of the matrix slices under the
  Heisenberg operators, `(ϱ(y) f)[X] = ψ(½ j · tr((yl)* ε′ (2X + yk))) · ϱ(yι) f[X + yk]`, the phase
  being the Heisenberg datum of the signs `(i, c) ↦ s′_i` on `𝔸^{n′ × p}`.

## References

Ported from `New.Space.Splitting.homSlice`, `New.Space.Splitting.homSlice_eq_slice`,
`New.Space.Splitting.hasSum_theta_homSlice`, `New.Space.Splitting.homSlice_rho` and
`New.Space.Splitting.symm_homSource_zeroTerm_eq_integral` in
`src/Lib/Weil/DualPair/MixedModel.lean`, and from `New.Exchange.homSlice_eq_adapted_slice` in
`src/Lib/Weil/MixedModel/AdaptedSplitting.lean`, of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The source fixes `θ` to be the theta
functional; here `θ` is any lattice invariant form, and the measures are those of
`TauCeti.IsotropicSplitting.zeroTerm`. The source integrates against the Haar measure for which
`E^{n′ × p}` has covolume one; here `ν` is any Haar measure and its covolume `ν(𝓕)` appears as a
factor.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s')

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

/-- The matrix slice at `X` is the slice of the induced splitting at the vector `x_T X`. -/
theorem homSlice_def (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    D.homSlice T W μ θ θ₀ X = (D.homSource T).slice W μ θ θ₀ (adelicUncurry E n' p
      ((T.frame.1 : Matrix n' n' _) * X.1, (T.frame.2 : Matrix n' n' _) * X.2)) :=
  (rfl)

/-- **The matrix slice is the slice at the scaled vector**: `f[X]` is the slice of the induced
splitting at `t^{−*} X`, for the scaling `t = (x_T*)⁻¹ ⊗ 1`
(`TauCeti.FramedHermitianSpace.homScaling`), to which `1` is adapted when the splitting of `V` is
base-adapted (`TauCeti.IsotropicSplitting.isAdapted_homSource`). -/
theorem homSlice_eq_slice_adelicMulVec
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    D.homSlice T W μ θ θ₀ X = (D.homSource T).slice W μ θ θ₀ (Prod.adelicMulVec
      ((((T.homScaling p).1⁻¹ : GL (n' × p) _) : Matrix (n' × p) (n' × p) _)ᴴ,
        (((T.homScaling p).2⁻¹ : GL (n' × p) _) : Matrix (n' × p) (n' × p) _)ᴴ)
      (adelicUncurry E n' p X)) := by
  rw [homSlice_def, coe_inv_homScaling_fst, coe_inv_homScaling_snd, conjTranspose_kronecker,
    conjTranspose_kronecker, star_eq_conjTranspose, star_eq_conjTranspose,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose, conjTranspose_one, conjTranspose_one,
    ← adelicUncurry_mul]

/-- The matrix slice at `X` is the zero term of `ϱ(X kCoord x) f`. -/
theorem homSlice_apply (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    D.homSlice T W μ θ θ₀ X f = (D.homSource T).zeroTerm W μ θ θ₀
      (W.dataHeisenbergRep (pairSigns s' s) (adelicUncurry E n' n
        (X.1 * (D.kCoord.map (algebraMap E _) * (V.frame.1 : Matrix n n _)),
          X.2 * (D.kCoord.map (algebraMap E _) * (V.frame.2 : Matrix n n _)))) f) := by
  rw [homSlice_def, slice_apply, homSource_lVec]

/-- The matrix slice at `x_T⁻¹ ξ`, for a rational matrix `ξ`, is the slice of the induced
splitting at the rational vector of `ξ`. -/
theorem homSlice_inv_frame_mul_map (ξ : Matrix n' p E) :
    D.homSlice T W μ θ θ₀ (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) =
      (D.homSource T).slice W μ θ θ₀
        ((FramedHermitianSpace.standard E (n' × p)).rationalVectors (vec ξᵀ)) := by
  rw [homSlice_def, rationalVectors_standard]
  simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, adelicUncurry_map]

variable {θ θ₀}

section Expansion

variable [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ h₄ h₇ hθ₀ in
/-- **The theta value is the sum of the theta values of the rational matrix slices**:
`θ(f) = ∑_{ξ ∈ M_{n′×p}(E)} θ₀(f[x_T⁻¹ ξ])`. Here `E` contains primitive fourth and seventh roots
of unity, `θ` is invariant under the rational vectors of `Hom(V, T)`, `θ₀` is a theta functional
of `Hom(V₀, T)` for a right-invariant probability measure on its core quotient, and the slices are
taken against a right-invariant probability measure `μ` on `𝔸^{n′ × p} / E^{n′ × p}`. -/
theorem hasSum_apply_homSlice (f : W.spaceOfData (pairSigns s' s)) :
    HasSum (fun ξ : Matrix n' p E ↦ θ₀ (D.homSlice T W μ θ θ₀
      (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) f)) (θ f) := by
  -- Wiener's bound for the slices of the induced splitting makes the theta values summable.
  have h_sum : Summable fun η : n' × p → E ↦ θ₀ ((D.homSource T).slice W μ θ θ₀
      ((FramedHermitianSpace.standard E (n' × p)).rationalVectors η) f) :=
    ((((D.homSource T).isMixedLaw_slice W μ hθ hθ₀).summable_norm_rationalVectors W h₄ h₇
      f).mul_left ‖θ₀‖).of_norm_bounded fun _ ↦ θ₀.le_opNorm _
  -- Reindex the expansion over `n′ × p → E` by the bijection `ξ ↦ vec ξᵀ`.
  simp only [homSlice_inv_frame_mul_map]
  exact (Equiv.ofBijective _ (vec_bijective.comp (transposeAddEquiv n' p E).bijective)).hasSum_iff
    |>.2 ((D.homSource T).hasSum_apply_slice W μ hθ h₄ h₇ hθ₀ h_sum)

include hθ h₄ h₇ hθ₀ in
/-- **Exchanging the frames commutes with inducing the splitting**: the zero term of `Hom(V, T)`
for the splitting of `V` with `k` and `l` exchanged is the zero term of the induced splitting with
`k` and `l` exchanged. Here `E` contains primitive fourth and seventh roots of unity, `θ` is
invariant under the rational vectors of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)`
for a right-invariant probability measure on its core quotient, and the zero terms are taken
against a right-invariant probability measure `μ` on `𝔸^{n′ × p} / E^{n′ × p}`. -/
theorem zeroTerm_homSource_swap :
    (D.swap.homSource T).zeroTerm W μ θ θ₀ = (D.homSource T).swap.zeroTerm W μ θ θ₀ := by
  refine (D.homSource T).swap.zeroTerm_eq_of_ι_eq W μ μ hθ h₄ h₇ hθ₀ ?_ ?_
  · rw [homSource_ι, swap_ι, homSource_ι, swap_ιCoord]
  · -- The frames are `1 ⊗ kCoordᵀ` and `J_T⁻¹ ⊗ kCoordᵀ`, orthogonal as `l` is isotropic.
    rw [swap_k, ← kCoord_def, homSource_kCoord, homSource_k, swap_lCoord, ← mul_kronecker_mul,
      ← transpose_mul, kCoord_mul_l, transpose_zero, kronecker_zero]

end Expansion

section Integral

variable [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)
  (ν : Measure ((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E]))) [ν.IsAddHaarMeasure]
  {𝓕 : Set ((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E]))}

include hθ h₄ h₇ hθ₀ in
/-- **The exchanged zero term is the integral of the matrix slices**: the zero term `ev` of
`Hom(V, T)` for the splitting of `V` with `k` and `l` exchanged satisfies
`ν(𝓕) · ev(f) = ∫ f[x] dν(x)`, the integral running over adelic `n′ × p` matrices `x`, read
as vectors of `𝔸^{n′ × p}`. Here `ν` is a Haar measure on `𝔸^{n′ × p}`, `𝓕` is a fundamental
domain of the rational vectors `E^{n′ × p}` (one exists by
`TauCeti.FramedHermitianSpace.exists_isAddFundamentalDomain_range_rationalVectors`), `E`
contains primitive fourth and seventh roots of unity, `θ` is invariant under the rational vectors
of `Hom(V, T)`, `θ₀` is a theta functional of `Hom(V₀, T)` for a right-invariant probability
measure on its core quotient, and the zero terms are taken against the Haar probability measure
`μ` on `𝔸^{n′ × p} / E^{n′ × p}`. -/
theorem measureReal_smul_zeroTerm_homSource_swap
    (h𝓕 : IsAddFundamentalDomain
      (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range.op 𝓕 ν)
    (f : W.spaceOfData (pairSigns s' s)) :
    ν.real 𝓕 • (D.swap.homSource T).zeroTerm W μ θ θ₀ f =
      ∫ x, D.homSlice T W μ θ θ₀ ((adelicUncurry E n' p).symm x) f ∂ν := by
  -- The matrix slice at `x` is the slice at `(x_T ⊗ 1) x`, and `|det (x_T ⊗ 1)| = |det x_T|^p = 1`.
  have hdet {R : Type} [CommRing R] (y : GL n' R) :
      GeneralLinearGroup.det (GeneralLinearGroup.kroneckerHom (y, (1 : GL p R))) =
        GeneralLinearGroup.det y ^ Fintype.card p :=
    Units.ext (by simp [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.coe_kroneckerHom,
      det_kronecker])
  have h := MeasureTheory.Measure.integral_comp_adelicMulVec ν
    (GeneralLinearGroup.kroneckerHom (T.frame.1, 1), GeneralLinearGroup.kroneckerHom (T.frame.2, 1))
    fun x ↦ (D.homSource T).slice W μ θ θ₀ x f
  simp only [GeneralLinearGroup.coe_kroneckerHom, Units.val_one, hdet, map_pow, ← mul_pow,
    T.ideleNorm_det_frame, one_pow, NNReal.coe_one, inv_one, one_smul] at h
  rw [zeroTerm_homSource_swap D T W μ hθ h₄ h₇ hθ₀,
    (D.homSource T).measureReal_smul_zeroTerm_swap W h₄ h₇ ν μ hθ hθ₀ h𝓕, ← h]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [homSlice_def, adelicUncurry_mul, AddEquiv.apply_symm_apply]

end Integral

end Slice

section Law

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
  rw [homSlice_def, h_dec, hT]
  -- Collect the vectors `x_T X + x_T X + x_T yk = x_T (2X + yk)`.
  simp only [← map_add, Prod.mk_add_mk, ← Matrix.mul_add]
  rw [adelicHeisenbergDatum_adelicUncurry_frame_mul T _ _
      (X.1 + (X.1 + Y.1 * D.infiniteSplitting.k), X.2 + (X.2 + Y.2 * D.finiteSplitting.k))
      (Y.1 * D.infiniteSplitting.l, Y.2 * D.finiteSplitting.l)]
  have h_two :
      (X.1 + (X.1 + Y.1 * D.infiniteSplitting.k), X.2 + (X.2 + Y.2 * D.finiteSplitting.k)) =
        X + (X + (Y.1 * D.infiniteSplitting.k, Y.2 * D.finiteSplitting.k)) :=
    Prod.ext (by simp only [Prod.fst_add]) (by simp only [Prod.snd_add])
  simp only [h_two, homSlice_def, Prod.fst_add, Prod.snd_add]

end Law

end IsotropicSplitting

end TauCeti
