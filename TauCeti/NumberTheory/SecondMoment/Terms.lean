/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SharedVectors.Adjugate
public import TauCeti.NumberTheory.SecondMoment.BesselFunction
public import TauCeti.NumberTheory.SecondMoment.LatticeGroup
public import TauCeti.NumberTheory.SecondMoment.LevelForms
public import TauCeti.NumberTheory.SecondMoment.Scales
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Normed.Lp.PiLp.Topology
import TauCeti.Data.Matrix.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

/-!
# Rational terms, rescaled infinite embedding, Bessel kernels, and integrality of frame products

Fix filling data `S` over a CM field `E` (`TauCeti.SecondMoment.Filling`), with `ϱ` hyperbolic
planes, definite index set `κ`, prime `N`, level primes `p₀, p₁`, and a Bessel system at each
infinite place. This file introduces the objects that index and form the integrands of the
unfolded second-moment amplitude sums:

* For a CM type `Φ`, `TauCeti.SecondMoment.Filling.ratToInf` embeds the rational unitary group
  `G(E)` into the product of the normalised real groups `∏_v G₁` by applying `Φ.embedding v` and
  conjugating by the diagonal rescaling `S.basisScaleGL Φ v`. It is injective, and scales the
  frame Gram matrix and its principal minors by the frame scales `κ_v^{ϱ - a} / √N` and
  `S.frameScaleSq`.
* For a distinguished index `k₀ : κ`, `TauCeti.SecondMoment.Filling.classRep` chooses a
  representative `h_c ∈ GFin` of each class `c : S.Classes`. The rational terms over a block
  `(c, s, c')` (`TauCeti.SecondMoment.Filling.termsOver`) are the `γ ∈ G(E)` for which
  `h_c⁻¹ γ h_{c'}` lies in the lattice stabiliser `K` and reduces to `s ∈ S.ResidueGL`. The
  level-restricted rational unipotent subgroups `U_c(M)` (`classUnipotent`) and `U⁰_c(M)`
  (`classUnipotent₀`) consist of the rational elements of `besselU` (respectively `besselU0`) whose
  conjugate by `h_c` lies in the principal level `K(M)`; they act on `termsOver` from the left and
  right without changing the block.
* In the lattice basis `S.classBasis k₀ c = ι(c.out) · besselLatticeBasis`, the translate
  `h_c⁻¹ γ h_{c'}` has the same frame Gram matrix as `γ` (`frameGram_translateByClassReps`), and
  the `e_a`-rows of its frame image `(h_c⁻¹ γ h_{c'}).submatrix id besselFrame` agree with those
  of the frame image of `γ`. Consequently, for every term `γ ∈ S.termsOver k₀ c s c'`, both the
  frame Gram matrix `frameGram (middleGram S.N) γ` and the shared-vectors matrix
  `besselSharedVectors (middleGram S.N) j γ` have entries integral over `ℤ`.
* `TauCeti.SecondMoment.Filling.besselKernel` and `besselKernelCut` form the tensor products
  `W(y) ⊗ W(γ⁻¹ y)^*` and `W♭(y) ⊗ W♭(γ⁻¹ y)^*` in `EuclideanSpace ℂ (BesselCoord × BesselCoord)`.

## Main definitions

* `TauCeti.SecondMoment.Filling.ratToInf`: the rescaled infinite embedding `G(E) →* ∏_v G₁`.
* `TauCeti.SecondMoment.Filling.classRep`: the lattice-basis representative `h_c` of a class `c`.
* `TauCeti.SecondMoment.Filling.classBasis`: the change-of-basis matrix
  `ι(c.out) · besselLatticeBasis`.
* `TauCeti.SecondMoment.Filling.translateByClassReps`: `h_c⁻¹ γ h_{c'}` in `GFin`.
* `TauCeti.SecondMoment.Filling.termsOver`: the rational terms over a block `(c, s, c')`.
* `TauCeti.SecondMoment.Filling.classUnipotent`, `classUnipotent₀`: the level-restricted rational
  unipotent subgroups `U_c(M)` and `U⁰_c(M)`.
* `TauCeti.SecondMoment.Filling.besselKernel`, `besselKernelCut`: the full and cut Bessel tensor
  kernels `W(y) ⊗ W(γ⁻¹ y)^*` and `W♭(y) ⊗ W♭(γ⁻¹ y)^*`.

## Main results

* `TauCeti.SecondMoment.Filling.ratToInf_apply_entry`, `ratToInf_injective`: entrywise formula and
  injectivity of `ratToInf`.
* `TauCeti.SecondMoment.Filling.frameGram_ratToInf`, `det_submatrix_frameGram_ratToInf`: the frame
  Gram matrix and its principal minors under `ratToInf`.
* `TauCeti.SecondMoment.Filling.mem_termsOver_iff`, `one_mem_termsOver_one`, `mul_mem_termsOver`,
  `inv_mem_termsOver`, `mul_mem_termsOver_cancel_left`, `mul_mem_termsOver_cancel_right`,
  `eq_of_mem_termsOver`: block algebra for `termsOver`.
* `TauCeti.SecondMoment.Filling.mem_termsOver_one_iff`: the identity block is cut out by `K(M)`.
* `TauCeti.SecondMoment.Filling.translateByClassReps_mem_latticeStabilizer_of_mem_termsOver`,
  `translateByClassReps_apply_mem_integralAdeles_of_mem_termsOver`: integrality of translates of
  terms.
* `TauCeti.SecondMoment.Filling.mem_classUnipotent_iff`, `mem_classUnipotent₀_iff`,
  `mem_termsOver_one_of_mem_classUnipotent`, `mul_mem_termsOver_left_of_mem_classUnipotent`,
  `mul_mem_termsOver_right_of_mem_classUnipotent`,
  `mul_mem_termsOver_left_of_mem_classUnipotent₀`,
  `mul_mem_termsOver_right_of_mem_classUnipotent₀`: properties of `U_c(M)` and `U⁰_c(M)`.
* `TauCeti.SecondMoment.Filling.classBasis_mem_columnRowFixingSubgroup`,
  `classBasis_mem_columnRowFixingSubgroup_range_besselFrame`, `classBasis_apply_inl`,
  `classBasis_inv_apply_inl`: action of `classBasis` on the standard frame and isotropic rows.
* `TauCeti.SecondMoment.Filling.submatrix_besselFrame_translateByClassReps`,
  `frameGram_translateByClassReps`: the frame image and frame Gram matrix of `h_c⁻¹ γ h_{c'}`.
* `TauCeti.SecondMoment.Filling.isIntegral_frameGram_of_mem_termsOver`,
  `isIntegral_apply_inl_besselFrame_of_mem_termsOver`,
  `isIntegral_besselSharedVectors_of_mem_termsOver`: integrality over `ℤ` of the frame Gram
  entries, isotropic frame coordinates, and shared-vector entries of a term.
* `TauCeti.SecondMoment.Filling.continuous_besselKernel`, `continuous_besselKernelCut`:
  continuity of the Bessel tensor kernels.

## References

* Adapted from `New.Filling.ratToInf`, `New.Filling.ratToInf_apply`,
  `New.Filling.realFrameGram_ratToInf`, `New.Filling.det_submatrix_realFrameGram_ratToInf`,
  `New.Filling.classRep`, `New.Filling.translateByClassReps`, `New.Filling.termsOver`,
  `New.Filling.classUnipotent`, `New.Filling.classUnipotent₀`, and `New.Filling.besselKernel` in
  `grh/src/New/Spanning/Unfolding/Setup.lean`; from `New.Filling.frameImage_translateByClassReps`,
  `New.Filling.frameGram_translateByClassReps`, and `New.Filling.isIntegral_frameProducts` in
  `grh/src/New/Spanning/Unfolding/Terms.lean`; and from
  `New.Filling.mul_mem_termsOver_of_mem_classUnipotent₀` and `New.Filling.isIntegral_sharedVectors`
  in `grh/src/New/Spanning/RemainingTerms/FramesOverLattice.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), revision
  `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : MeasureTheory.Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)

/-! ### The rescaled infinite embedding `ratToInf` -/

/-- The rescaled infinite embedding `G(E) →* ∏_v G₁` of the rational unitary group into the
product of the normalised real groups, applying `Φ.embedding v` at each infinite place `v` and
conjugating by the diagonal change of coordinates `S.basisScaleGL Φ v`. -/
def ratToInf (Φ : CMType E) :
    unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E))) →*
      (InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :=
  MonoidHom.pi fun v ↦
    (unitaryGroupOf.frameEquiv
      (S.conjTranspose_basisScaleGL_mul_splitGram_mul Φ v)).toMonoidHom.comp
      <| (MulEquiv.subgroupCongr (congrArg unitaryGroupOf <| by
          rw [map_splitGram, map_middleGram, map_natCast])).toMonoidHom.comp
        (unitaryGroupOf.map (f := Φ.embedding v) (complexEmbedding_star (Φ.embedding v)))

/-- The component of `ratToInf Φ γ` at an infinite place `v` is the conjugate by
`S.basisScaleGL Φ v` of the image of `γ` under `Φ.embedding v`. -/
@[simp]
theorem coe_ratToInf_apply (Φ : CMType E)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) (v : InfinitePlace E) :
    (S.ratToInf Φ γ v : GL (BesselIndex ϱ κ) ℂ) =
      (S.basisScaleGL Φ v)⁻¹ *
        GeneralLinearGroup.map (Φ.embedding v) (γ : GL (BesselIndex ϱ κ) E) *
        S.basisScaleGL Φ v := by
  simp [ratToInf]

/-- Entrywise formula for `ratToInf`: the `(i, j)` entry at `v` is `Φ.embedding v (γ i j)`
multiplied by `S.basisScale Φ v j / S.basisScale Φ v i`. -/
theorem ratToInf_apply_entry (Φ : CMType E)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) (v : InfinitePlace E)
    (i j : BesselIndex ϱ κ) :
    ((S.ratToInf Φ γ v : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
        i j =
      Φ.embedding v (((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E)
          i j) *
        (S.basisScale Φ v j / S.basisScale Φ v i) := by
  simp only [coe_ratToInf_apply, Units.val_mul, coe_inv_of_coe_eq_diagonal (S.coe_basisScaleGL Φ v),
    S.coe_basisScaleGL Φ v, mul_diagonal, diagonal_mul, GeneralLinearGroup.map_apply, Pi.inv_apply]
  ring

/-- The rescaled infinite embedding `ratToInf` is injective. -/
theorem ratToInf_injective (Φ : CMType E) : Function.Injective (S.ratToInf Φ) := by
  refine MonoidHom.pi_injective _ fun v ↦ ?_
  rw [MonoidHom.coe_comp, MonoidHom.coe_comp]
  refine (MulEquiv.injective _).comp <| (MulEquiv.injective _).comp fun _ _ h ↦ ?_
  exact Subtype.ext <| GeneralLinearGroup.map_injective (Φ.embedding v).injective <| by
    simpa only [unitaryGroupOf.coe_map] using congrArg Subtype.val h

/-- The `(a, b)` entry of the frame Gram matrix of `ratToInf Φ γ v` is
`(κ_v^{ϱ - a} κ_v^{ϱ - b} / N)` times the `Φ.embedding v`-image of the `(a, b)` entry of the
rational frame Gram matrix of `γ`. -/
theorem frameGram_ratToInf (Φ : CMType E)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) (v : InfinitePlace E)
    (a b : Fin (ϱ + 1)) :
    frameGram (middleGram (κ := κ) (1 : ℂ))
        ((S.ratToInf Φ γ v : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
        a b =
      ((S.kappa Φ v ^ (ϱ - (a : ℕ)) * S.kappa Φ v ^ (ϱ - (b : ℕ)) / S.N : ℝ) : ℂ) *
        Φ.embedding v (frameGram (middleGram (κ := κ) (S.N : E))
          ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) a b) := by
  have hN : (Real.sqrt S.N : ℂ) ^ 2 = (S.N : ℂ) := by
    rw [sq, Complex.mul_self_ofReal_sqrt_natCast]
  have hsq : (Real.sqrt S.N : ℂ) ≠ 0 :=
    Complex.ofReal_sqrt_ne_zero (Nat.cast_pos.mpr S.prime_N.pos)
  induction a using Fin.lastCases with
  | last =>
    simp only [frameGram_middleGram_apply_last, ratToInf_apply_entry, basisScale_z,
      basisScale_besselFrame, map_neg, map_mul, map_natCast, Fin.val_last, Nat.sub_self, pow_zero,
      one_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_one,
      ← hN]
    field_simp
  | cast j =>
    simp only [frameGram_apply_castSucc, ratToInf_apply_entry, basisScale_inr_inr, basisScale_inl,
      basisScale_besselFrame, div_inv_eq_mul, Fin.val_castSucc, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, ← hN]
    field_simp

/-- The principal minor on frame indices `e` of the frame Gram matrix of `ratToInf Φ γ v` is the
product `∏ a, S.frameScaleSq v (e a)` times the `Φ.embedding v`-image of the principal minor on `e`
of the rational frame Gram matrix of `γ`. -/
theorem det_submatrix_frameGram_ratToInf (Φ : CMType E)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) (v : InfinitePlace E)
    {n : Type*} [Fintype n] [DecidableEq n] (e : n → Fin (ϱ + 1)) :
    ((frameGram (middleGram (κ := κ) (1 : ℂ))
        ((S.ratToInf Φ γ v : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).submatrix e e).det =
      ((∏ a : n, S.frameScaleSq v (e a) : ℝ) : ℂ) *
        Φ.embedding v ((frameGram (middleGram (κ := κ) (S.N : E))
          ((γ : GL (BesselIndex ϱ κ) E) :
            Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E)).submatrix e e).det := by
  have h : (frameGram (middleGram (κ := κ) (1 : ℂ))
        ((S.ratToInf Φ γ v : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)).submatrix e e =
      of fun i j ↦ (S.kappa Φ v : ℂ) ^ (ϱ - (e i : ℕ)) *
        of (fun i j ↦ (S.kappa Φ v : ℂ) ^ (ϱ - (e j : ℕ)) / S.N *
          ((frameGram (middleGram (κ := κ) (S.N : E))
            ((γ : GL (BesselIndex ϱ κ) E) :
              Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E)).map
                (Φ.embedding v)).submatrix e e i j) i j := by
    ext i j
    simp only [submatrix_apply, of_apply, map_apply, S.frameGram_ratToInf]
    push_cast
    ring
  rw [h, det_mul_column, det_mul_row, ← RingHom.map_det_submatrix, ← mul_assoc,
    ← Finset.prod_mul_distrib]
  simp [S.frameScaleSq_eq_kappa Φ, two_mul, pow_add, mul_div_assoc]

/-! ### Class representatives, class basis, rational terms, and level unipotent subgroups -/

/-- A chosen representative `h_c ∈ GFin` of a class `c : S.Classes`, obtained by embedding a
double-coset representative of `c` via `S.inclHFin k₀`. -/
def classRep (k₀ : κ) (c : S.Classes) : S.latticeUnitaryGroup k₀ :=
  S.inclHFin k₀ (Quotient.out c)

/-- Unfolding lemma for `classRep`. -/
theorem classRep_def (k₀ : κ) (c : S.Classes) :
    S.classRep k₀ c = S.inclHFin k₀ (Quotient.out c) :=
  (rfl)

/-- The matrix `ι(c.out) · besselLatticeBasis` in `GL_r(𝔸_f)` whose columns, in standard
coordinates, are the translates by `ι(c.out)` of the lattice basis `besselLatticeBasis κ k₀ ϱ S.π`;
their integral span is the translate by `ι(c.out)` of the lattice stabilised by
`S.latticeStabilizer k₀`. -/
def classBasis (k₀ : κ) (c : S.Classes) : GL (BesselIndex ϱ κ) 𝔸ᶠ[E] :=
  (splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv (Quotient.out c)) :
    GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) * besselLatticeBasis κ k₀ ϱ S.π

/-- Unfolding lemma for `TauCeti.SecondMoment.Filling.classBasis`. -/
theorem classBasis_def (k₀ : κ) (c : S.Classes) :
    S.classBasis k₀ c =
      (splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv (Quotient.out c)) :
        GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) * besselLatticeBasis κ k₀ ϱ S.π :=
  (rfl)

/-- The matrix of `S.classRep k₀ c` in `GL_r(𝔸_f)` is `besselLatticeBasis⁻¹ * classBasis`. -/
@[simp]
theorem coe_classRep (k₀ : κ) (c : S.Classes) :
    (S.classRep k₀ c : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (besselLatticeBasis κ k₀ ϱ S.π)⁻¹ * S.classBasis k₀ c := by
  rw [classRep_def, coe_inclHFin, classBasis_def, mul_assoc]

/-- The change of basis `S.classBasis k₀ c` intertwines the standard and lattice Gram matrices. -/
theorem conjTranspose_classBasis_mul_splitGram_mul (k₀ : κ) (c : S.Classes) :
    ((S.classBasis k₀ c : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E])ᴴ *
        splitGram ϱ (middleGram (κ := κ) (S.N : 𝔸ᶠ[E])) *
      ((S.classBasis k₀ c : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      splitGram ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])) := by
  have hh := mem_unitaryGroupOf_iff.1
    (splitInclusion ϱ (S.N : 𝔸ᶠ[E]) (unitarySubgroupUnitsEquiv (Quotient.out c))).property
  rw [classBasis_def, Units.val_mul,
    Matrix.conjTranspose_mul_mul_mul_of_star_mul_mul_eq hh,
    conjTranspose_besselLatticeBasis_mul_splitGram_mul κ k₀ ϱ S.π (S.N : 𝔸ᶠ[E])
      (by rw [mul_comm, S.π_mul_star])]

/-- The finite adelic translate `h_c⁻¹ γ h_{c'}` of a rational element `γ ∈ G(E)` by the class
representatives `h_c` and `h_{c'}`. -/
def translateByClassReps (k₀ : κ) (c c' : S.Classes)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    S.latticeUnitaryGroup k₀ :=
  (S.classRep k₀ c)⁻¹ * S.ratToFin k₀ γ * S.classRep k₀ c'

/-- Unfolding lemma for `translateByClassReps`. -/
theorem translateByClassReps_def (k₀ : κ) (c c' : S.Classes)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    S.translateByClassReps k₀ c c' γ =
      (S.classRep k₀ c)⁻¹ * S.ratToFin k₀ γ * S.classRep k₀ c' :=
  (rfl)

/-- Translating `1` by the same class representative on both sides gives `1`. -/
@[simp]
theorem translateByClassReps_one (k₀ : κ) (c : S.Classes) :
    S.translateByClassReps k₀ c c 1 = 1 := by
  simp [translateByClassReps_def]

/-- Class-representative translation is multiplicative across composable pairs of classes. -/
theorem translateByClassReps_mul (k₀ : κ) (c c' c'' : S.Classes)
    (γ δ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    S.translateByClassReps k₀ c c'' (γ * δ) =
      S.translateByClassReps k₀ c c' γ * S.translateByClassReps k₀ c' c'' δ := by
  simp [translateByClassReps_def, mul_assoc]

/-- Inversion swaps the classes in `translateByClassReps`. -/
@[simp]
theorem translateByClassReps_inv (k₀ : κ) (c c' : S.Classes)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    S.translateByClassReps k₀ c' c γ⁻¹ = (S.translateByClassReps k₀ c c' γ)⁻¹ := by
  simp [translateByClassReps_def, mul_assoc]

/-- In `GL_r(𝔸_f)`, `h_c⁻¹ γ h_{c'}` is `(classBasis c)⁻¹ * γ * classBasis c'`. -/
@[simp]
theorem coe_translateByClassReps (k₀ : κ) (c c' : S.Classes)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    (S.translateByClassReps k₀ c c' γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (S.classBasis k₀ c)⁻¹ *
        GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL (BesselIndex ϱ κ) E) *
        S.classBasis k₀ c' := by
  simp [translateByClassReps_def, coe_classRep, coe_ratToFin, mul_assoc]

/-- The **rational terms over a block** `(c, s, c')`: those `γ ∈ G(E)` for which
`h_c⁻¹ γ h_{c'}` lies in the lattice stabiliser `K` and reduces to `s ∈ S.ResidueGL`. -/
def termsOver (k₀ : κ) (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    Set (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :=
  {γ | ∃ k : S.latticeStabilizer k₀,
    S.reduction k₀ k = s ∧ (k : S.latticeUnitaryGroup k₀) = S.translateByClassReps k₀ c c' γ}

/-- Unfolding lemma for `termsOver`. -/
theorem termsOver_def (k₀ : κ) (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    S.termsOver k₀ c s c' =
      {γ | ∃ k : S.latticeStabilizer k₀,
        S.reduction k₀ k = s ∧
          (k : S.latticeUnitaryGroup k₀) = S.translateByClassReps k₀ c c' γ} :=
  (rfl)

/-- Membership in `termsOver k₀ c s c'`: `h_c⁻¹ γ h_{c'}` lies in `K` and reduces to `s`. -/
theorem mem_termsOver_iff {k₀ : κ} {c c' : S.Classes} {s : S.ResidueGL}
    {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))} :
    γ ∈ S.termsOver k₀ c s c' ↔
      ∃ hk : S.translateByClassReps k₀ c c' γ ∈ S.latticeStabilizer k₀,
        S.reduction k₀ ⟨S.translateByClassReps k₀ c c' γ, hk⟩ = s :=
  Set.ext_iff.mp (Subtype.coe_image (s := {k : S.latticeStabilizer k₀ | S.reduction k₀ k = s}))
    (S.translateByClassReps k₀ c c' γ)

/-- The terms over an identity block `(c, 1, c')` are the `γ` with `h_c⁻¹ γ h_{c'} ∈ K(M)`. -/
theorem mem_termsOver_one_iff {k₀ : κ} {c c' : S.Classes}
    {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))} :
    γ ∈ S.termsOver k₀ c 1 c' ↔ S.translateByClassReps k₀ c c' γ ∈ S.principalLevel k₀ :=
  S.mem_termsOver_iff.trans S.mem_principalLevel_iff.symm

/-- The identity `1` is a term over `(c, 1, c)`. -/
@[simp]
theorem one_mem_termsOver_one (k₀ : κ) (c : S.Classes) :
    (1 : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) ∈
      S.termsOver k₀ c 1 c :=
  ⟨1, map_one _, (S.translateByClassReps_one k₀ c).symm⟩

/-- Multiplying a term over `(c, s, c')` by a term over `(c', t, c'')` yields a term over
`(c, s * t, c'')`. -/
theorem mul_mem_termsOver {k₀ : κ} {c c' c'' : S.Classes} {s t : S.ResidueGL}
    {γ δ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hγ : γ ∈ S.termsOver k₀ c s c') (hδ : δ ∈ S.termsOver k₀ c' t c'') :
    γ * δ ∈ S.termsOver k₀ c (s * t) c'' := by
  rcases hγ with ⟨k₁, rfl, hk₁⟩
  rcases hδ with ⟨k₂, rfl, hk₂⟩
  exact ⟨k₁ * k₂, map_mul _ _ _, by rw [Subgroup.coe_mul, hk₁, hk₂, translateByClassReps_mul]⟩

/-- Inverting a term over `(c, s, c')` yields a term over `(c', s⁻¹, c)`. -/
theorem inv_mem_termsOver {k₀ : κ} {c c' : S.Classes} {s : S.ResidueGL}
    {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hγ : γ ∈ S.termsOver k₀ c s c') :
    γ⁻¹ ∈ S.termsOver k₀ c' s⁻¹ c := by
  rcases hγ with ⟨k, rfl, hk⟩
  exact ⟨k⁻¹, map_inv _ _, by simp [hk]⟩

/-- Left multiplication by a term over `(c, r, c')` carries the terms over `(c', s, c'')` exactly to
the terms over `(c, r * s, c'')`. -/
theorem mul_mem_termsOver_cancel_left {k₀ : κ} {c c' c'' : S.Classes} {r s : S.ResidueGL}
    {u γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hu : u ∈ S.termsOver k₀ c r c') :
    u * γ ∈ S.termsOver k₀ c (r * s) c'' ↔ γ ∈ S.termsOver k₀ c' s c'' :=
  ⟨fun h ↦ by simpa using S.mul_mem_termsOver (S.inv_mem_termsOver hu) h, S.mul_mem_termsOver hu⟩

/-- Right multiplication by a term over `(c', r, c'')` carries the terms over `(c, s, c')` exactly
to the terms over `(c, s * r, c'')`. -/
theorem mul_mem_termsOver_cancel_right {k₀ : κ} {c c' c'' : S.Classes} {r s : S.ResidueGL}
    {u γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hu : u ∈ S.termsOver k₀ c' r c'') :
    γ * u ∈ S.termsOver k₀ c (s * r) c'' ↔ γ ∈ S.termsOver k₀ c s c' :=
  ⟨fun h ↦ by simpa using S.mul_mem_termsOver h (S.inv_mem_termsOver hu),
    fun h ↦ S.mul_mem_termsOver h hu⟩

/-- A rational element lies over at most one residue element `s` for a fixed pair of classes. -/
@[grind →]
theorem eq_of_mem_termsOver {k₀ : κ} {c c' : S.Classes} {s t : S.ResidueGL}
    {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hs : γ ∈ S.termsOver k₀ c s c') (ht : γ ∈ S.termsOver k₀ c t c') : s = t := by
  rcases hs with ⟨k₁, rfl, hk₁⟩
  rcases ht with ⟨k₂, rfl, hk₂⟩
  exact congrArg (S.reduction k₀) (Subtype.ext (hk₁.trans hk₂.symm))

/-- The translate `h_c⁻¹ γ h_{c'}` of a term over `(c, s, c')` lies in `S.latticeStabilizer k₀`. -/
theorem translateByClassReps_mem_latticeStabilizer_of_mem_termsOver {k₀ : κ} {c c' : S.Classes}
    {s : S.ResidueGL} {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (h : γ ∈ S.termsOver k₀ c s c') :
    S.translateByClassReps k₀ c c' γ ∈ S.latticeStabilizer k₀ :=
  (S.mem_termsOver_iff.1 h).1

/-- Every entry of `h_c⁻¹ γ h_{c'}` is an integral finite adele for `γ ∈ S.termsOver k₀ c s c'`. -/
theorem translateByClassReps_apply_mem_integralAdeles_of_mem_termsOver {k₀ : κ} {c c' : S.Classes}
    {s : S.ResidueGL} {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (h : γ ∈ S.termsOver k₀ c s c') (i j : BesselIndex ϱ κ) :
    ((S.translateByClassReps k₀ c c' γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) i j ∈
      FiniteAdeleRing.integralAdeles (𝓞 E) E :=
  S.mem_latticeStabilizer_iff.1
    (S.translateByClassReps_mem_latticeStabilizer_of_mem_termsOver h) i j

/-- The **level-restricted rational unipotent subgroup** `U_c(M)`: rational elements `u ∈ besselU`
whose conjugate `h_c⁻¹ u h_c` lies in the principal level `K(M)`. -/
def classUnipotent (k₀ : κ) (c : S.Classes) :
    Subgroup (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :=
  besselU ϱ (middleGram (κ := κ) (S.N : E)) ⊓
    ((S.principalLevel k₀).comap (MulAut.conj (S.classRep k₀ c)⁻¹).toMonoidHom).comap
      (S.ratToFin k₀)

/-- Unfolding lemma for `classUnipotent`. -/
theorem classUnipotent_def (k₀ : κ) (c : S.Classes) :
    S.classUnipotent k₀ c =
      besselU ϱ (middleGram (κ := κ) (S.N : E)) ⊓
        ((S.principalLevel k₀).comap (MulAut.conj (S.classRep k₀ c)⁻¹).toMonoidHom).comap
          (S.ratToFin k₀) :=
  (rfl)

/-- Membership in `classUnipotent k₀ c`: `u ∈ besselU` and `h_c⁻¹ u h_c ∈ K(M)`. -/
theorem mem_classUnipotent_iff {k₀ : κ} {c : S.Classes}
    {u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))} :
    u ∈ S.classUnipotent k₀ c ↔
      u ∈ besselU ϱ (middleGram (κ := κ) (S.N : E)) ∧
        S.translateByClassReps k₀ c c u ∈ S.principalLevel k₀ := by
  simp [classUnipotent, translateByClassReps_def]

/-- The **frame-fixing level-restricted rational unipotent subgroup** `U⁰_c(M)`: elements of
`U_c(M)` that fix every frame vector (`besselU0`). -/
def classUnipotent₀ (k₀ : κ) (c : S.Classes) :
    Subgroup (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :=
  S.classUnipotent k₀ c ⊓ besselU0 ϱ (middleGram (κ := κ) (S.N : E))

/-- Unfolding lemma for `classUnipotent₀`. -/
theorem classUnipotent₀_def (k₀ : κ) (c : S.Classes) :
    S.classUnipotent₀ k₀ c =
      S.classUnipotent k₀ c ⊓ besselU0 ϱ (middleGram (κ := κ) (S.N : E)) :=
  (rfl)

/-- Membership in `classUnipotent₀ k₀ c`: `u ∈ U_c(M)` and `u ∈ besselU0`. -/
theorem mem_classUnipotent₀_iff {k₀ : κ} {c : S.Classes}
    {u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))} :
    u ∈ S.classUnipotent₀ k₀ c ↔
      u ∈ S.classUnipotent k₀ c ∧ u ∈ besselU0 ϱ (middleGram (κ := κ) (S.N : E)) :=
  Iff.rfl

/-- `U⁰_c(M)` is contained in `U_c(M)`. -/
theorem classUnipotent₀_le_classUnipotent (k₀ : κ) (c : S.Classes) :
    S.classUnipotent₀ k₀ c ≤ S.classUnipotent k₀ c :=
  inf_le_left

/-- Every move in `U⁰_c(M)` lies in `besselU0` and hence fixes the standard frame. -/
theorem classUnipotent₀_le_besselU0 (k₀ : κ) (c : S.Classes) :
    S.classUnipotent₀ k₀ c ≤ besselU0 ϱ (middleGram (κ := κ) (S.N : E)) :=
  inf_le_right

/-- Every element of `U_c(M)` is a term over `(c, 1, c)`. -/
theorem mem_termsOver_one_of_mem_classUnipotent {k₀ : κ} {c : S.Classes}
    {u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hu : u ∈ S.classUnipotent k₀ c) :
    u ∈ S.termsOver k₀ c 1 c :=
  S.mem_termsOver_one_iff.2 (S.mem_classUnipotent_iff.1 hu).2

/-- Left multiplication by `U_c(M)` preserves `termsOver k₀ c s c'`. -/
theorem mul_mem_termsOver_left_of_mem_classUnipotent {k₀ : κ} {c c' : S.Classes}
    {s : S.ResidueGL} {u γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hu : u ∈ S.classUnipotent k₀ c) :
    u * γ ∈ S.termsOver k₀ c s c' ↔ γ ∈ S.termsOver k₀ c s c' := by
  simpa using
    S.mul_mem_termsOver_cancel_left (s := s) (S.mem_termsOver_one_of_mem_classUnipotent hu)

/-- Right multiplication by `U_{c'}(M)` preserves `termsOver k₀ c s c'`. -/
theorem mul_mem_termsOver_right_of_mem_classUnipotent {k₀ : κ} {c c' : S.Classes}
    {s : S.ResidueGL} {u γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hu : u ∈ S.classUnipotent k₀ c') :
    γ * u ∈ S.termsOver k₀ c s c' ↔ γ ∈ S.termsOver k₀ c s c' := by
  simpa using
    S.mul_mem_termsOver_cancel_right (s := s) (S.mem_termsOver_one_of_mem_classUnipotent hu)

/-- Left multiplication by a move `u ∈ U⁰_c(M)` preserves `termsOver k₀ c s c'`. -/
theorem mul_mem_termsOver_left_of_mem_classUnipotent₀ {k₀ : κ} {c c' : S.Classes}
    {s : S.ResidueGL} {u γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hu : u ∈ S.classUnipotent₀ k₀ c) :
    u * γ ∈ S.termsOver k₀ c s c' ↔ γ ∈ S.termsOver k₀ c s c' :=
  S.mul_mem_termsOver_left_of_mem_classUnipotent (S.classUnipotent₀_le_classUnipotent k₀ c hu)

/-- Right multiplication by a move `u ∈ U⁰_{c'}(M)` preserves `termsOver k₀ c s c'`. -/
theorem mul_mem_termsOver_right_of_mem_classUnipotent₀ {k₀ : κ} {c c' : S.Classes}
    {s : S.ResidueGL} {u γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hu : u ∈ S.classUnipotent₀ k₀ c') :
    γ * u ∈ S.termsOver k₀ c s c' ↔ γ ∈ S.termsOver k₀ c s c' :=
  S.mul_mem_termsOver_right_of_mem_classUnipotent (S.classUnipotent₀_le_classUnipotent k₀ c' hu)

/-! ### Frame images, frame Gram matrices, and integrality for terms -/

/-- `S.classBasis k₀ c` fixes every basis vector of floor at most `ϱ` (in particular every vector
of the standard frame `besselFrame`) and acts as the identity on the isotropic rows `.inl`. -/
theorem classBasis_mem_columnRowFixingSubgroup (k₀ : κ) (c : S.Classes) :
    S.classBasis k₀ c ∈
      columnRowFixingSubgroup 𝔸ᶠ[E] {j : BesselIndex ϱ κ | besselFloor j < ϱ + 1}
        (Set.range Sum.inl) := by
  rw [mem_columnRowFixingSubgroup_iff]
  refine ⟨?_, ?_⟩
  · have hcol : S.classBasis k₀ c ∈
        columnRowFixingSubgroup 𝔸ᶠ[E] {j : BesselIndex ϱ κ | besselFloor j < ϱ + 1} ∅ := by
      rw [classBasis_def]
      refine Subgroup.mul_mem _ (mem_columnRowFixingSubgroup_iff.2 ⟨fun j hj i ↦ ?_, by simp⟩)
        (besselLatticeBasis_mem_columnRowFixingSubgroup κ k₀ ϱ S.π)
      exact (mem_floorFixingSubgroup ϱ _).1
        (splitInclusion_mem_floorFixingSubgroup (S.N : 𝔸ᶠ[E])
          (unitarySubgroupUnitsEquiv (Quotient.out c))) i j hj
    exact (mem_columnRowFixingSubgroup_iff.1 hcol).1
  · rintro _ ⟨i, rfl⟩ j
    rw [classBasis_def, Units.val_mul, coe_splitInclusion, coe_besselLatticeBasis,
      fromBlocks_multiply]
    rcases j with b | j <;> simp [Matrix.one_apply]

/-- `S.classBasis k₀ c` fixes every vector of the standard frame `besselFrame` and acts as the
identity on the isotropic rows `.inl`. -/
theorem classBasis_mem_columnRowFixingSubgroup_range_besselFrame (k₀ : κ) (c : S.Classes) :
    S.classBasis k₀ c ∈
      columnRowFixingSubgroup 𝔸ᶠ[E] (Set.range besselFrame) (Set.range Sum.inl) :=
  columnRowFixingSubgroup_le
    (by rintro _ ⟨b, rfl⟩; rw [Set.mem_ofPred_eq, besselFloor_besselFrame]; exact b.isLt)
    subset_rfl (S.classBasis_mem_columnRowFixingSubgroup k₀ c)

/-- `S.classBasis k₀ c` acts as the identity on the first isotropic block `.inl`. -/
@[simp]
theorem classBasis_apply_inl (k₀ : κ) (c : S.Classes) (i : Fin ϱ) (j : BesselIndex ϱ κ) :
    ((S.classBasis k₀ c : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) (.inl i) j =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) (.inl i) j :=
  (mem_columnRowFixingSubgroup_iff.1 (S.classBasis_mem_columnRowFixingSubgroup k₀ c)).2
    (.inl i) ⟨i, rfl⟩ j

/-- The inverse `(S.classBasis k₀ c)⁻¹` acts as the identity on the first isotropic block `.inl`. -/
theorem classBasis_inv_apply_inl (k₀ : κ) (c : S.Classes) (i : Fin ϱ) (j : BesselIndex ϱ κ) :
    (((S.classBasis k₀ c)⁻¹ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) (.inl i) j =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) (.inl i) j :=
  (mem_columnRowFixingSubgroup_iff.1 (inv_mem (S.classBasis_mem_columnRowFixingSubgroup k₀ c))).2
    (.inl i) ⟨i, rfl⟩ j

/-- The frame image of `h_c⁻¹ γ h_{c'}` in the lattice basis is `(classBasis c)⁻¹` times the
finite adelic image of the frame image of `γ`. -/
theorem submatrix_besselFrame_translateByClassReps (k₀ : κ) (c c' : S.Classes)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    ((S.translateByClassReps k₀ c c' γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]).submatrix id besselFrame =
      (((S.classBasis k₀ c)⁻¹ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
        (((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E).submatrix
          id besselFrame).map (algebraMap E 𝔸ᶠ[E]) := by
  refine Matrix.ext fun i a ↦ ?_
  rw [submatrix_apply, id_eq, coe_translateByClassReps, Units.val_mul, Units.val_mul,
    mul_coe_apply_of_mem_columnRowFixingSubgroup
      (S.classBasis_mem_columnRowFixingSubgroup_range_besselFrame k₀ c') _ i ⟨a, rfl⟩]
  simp [Matrix.mul_apply]

/-- The frame Gram matrix of `h_c⁻¹ γ h_{c'}` in the lattice basis is the finite adelic image of the
frame Gram matrix of `γ`. -/
theorem frameGram_translateByClassReps (k₀ : κ) (c c' : S.Classes)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    frameGram (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E]))
        ((S.translateByClassReps k₀ c c' γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (frameGram (middleGram (κ := κ) (S.N : E))
        ((γ : GL (BesselIndex ϱ κ) E) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E)).map (algebraMap E 𝔸ᶠ[E]) := by
  have hmem (d : S.Classes) :
      S.classBasis k₀ d ∈ columnRowFixingSubgroup 𝔸ᶠ[E] (Set.range besselFrame) ∅ :=
    columnRowFixingSubgroup_le subset_rfl (Set.empty_subset _)
      (S.classBasis_mem_columnRowFixingSubgroup_range_besselFrame k₀ d)
  rw [← frameGram_map (f := algebraMap E 𝔸ᶠ[E]), map_middleGram, map_natCast,
    coe_translateByClassReps, Units.val_mul, Units.val_mul, GeneralLinearGroup.val_map_apply]
  exact frameGram_inv_mul_mul_of_mem_columnRowFixingSubgroup
    (by simpa [star_eq_conjTranspose] using S.conjTranspose_classBasis_mul_splitGram_mul k₀ c)
    (hmem c) (hmem c') _

/-- If `γ` is a term over `(c, s, c')`, then every entry of its frame Gram matrix
`frameGram (middleGram S.N) γ` is integral over `ℤ`. -/
theorem isIntegral_frameGram_of_mem_termsOver {k₀ : κ} {c c' : S.Classes} {s : S.ResidueGL}
    {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hγ : γ ∈ S.termsOver k₀ c s c') (a b : Fin (ϱ + 1)) :
    IsIntegral ℤ (frameGram (middleGram (κ := κ) (S.N : E))
      ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) a b) := by
  refine (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff_isIntegral (R := 𝓞 E) ℤ).1 ?_
  have hmap := congrFun (congrFun (S.frameGram_translateByClassReps k₀ c c' γ) a) b
  rw [Matrix.map_apply] at hmap
  rw [← hmap, frameGram_apply]
  have hgram : ∀ i j, splitGram ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])) i j ∈
      FiniteAdeleRing.integralAdeles (𝓞 E) E :=
    Subring.mem_matrix.1 <|
      hyperbolicGram_mem_matrix
        (𝒪 := (FiniteAdeleRing.integralAdeles (𝓞 E) E).toSubring)
        (latticeMiddleGram_mem_matrix κ k₀ (natCast_mem _ S.N))
  exact Matrix.mul_apply_mem hgram
    (S.translateByClassReps_apply_mem_integralAdeles_of_mem_termsOver hγ)
    (besselFrame a) (besselFrame b)

/-- If `γ` is a term over `(c, s, c')`, then the isotropic coordinates `γ (.inl a) (besselFrame b)`
of its frame image are integral over `ℤ`. -/
theorem isIntegral_apply_inl_besselFrame_of_mem_termsOver {k₀ : κ} {c c' : S.Classes}
    {s : S.ResidueGL} {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hγ : γ ∈ S.termsOver k₀ c s c') (a : Fin ϱ) (b : Fin (ϱ + 1)) :
    IsIntegral ℤ (((γ : GL (BesselIndex ϱ κ) E) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) (.inl a) (besselFrame b)) := by
  refine (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff_isIntegral (R := 𝓞 E) ℤ).1 ?_
  have hentry :=
    S.translateByClassReps_apply_mem_integralAdeles_of_mem_termsOver hγ (.inl a) (besselFrame b)
  have hsub := congrFun
    (congrFun (S.submatrix_besselFrame_translateByClassReps k₀ c c' γ) (.inl a)) b
  rw [submatrix_apply, id_eq,
    coe_mul_apply_of_mem_columnRowFixingSubgroup
      (inv_mem (S.classBasis_mem_columnRowFixingSubgroup k₀ c)) _ ⟨a, rfl⟩ b,
    Matrix.map_apply, submatrix_apply, id_eq] at hsub
  rwa [← hsub]

/-- If `γ` is a term over `(c, s, c')`, then every entry of its shared-vectors matrix
`besselSharedVectors (middleGram S.N) j γ` is integral over `ℤ`. -/
theorem isIntegral_besselSharedVectors_of_mem_termsOver {k₀ : κ} {c c' : S.Classes}
    {s : S.ResidueGL} {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hγ : γ ∈ S.termsOver k₀ c s c') (j : Fin (ϱ + 2)) (a : Fin ϱ) (b : Fin (ϱ + 1)) :
    IsIntegral ℤ (besselSharedVectors (middleGram (κ := κ) (S.N : E)) j
      ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E) a b) :=
  (mem_integralClosure_iff ℤ E).1 <| besselSharedVectors_apply_mem (O := integralClosure ℤ E)
    (fun a b ↦ (mem_integralClosure_iff ℤ E).2 (S.isIntegral_frameGram_of_mem_termsOver hγ a b))
    (fun a b ↦ (mem_integralClosure_iff ℤ E).2
      (S.isIntegral_apply_inl_besselFrame_of_mem_termsOver hγ a b)) a b

/-! ### The Bessel tensor kernels -/

/-- The **full Bessel tensor kernel** `W(y) ⊗ W(γ⁻¹ y)^*` in
`EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord)`, with `(i, j)` coordinate
`W_i(y) · conj(W_j(γ⁻¹ y))`. -/
def besselKernel (Φ : CMType E)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E))))
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :
    EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
  WithLp.toLp 2 fun i ↦ S.besselFn y i.1 * star (S.besselFn ((S.ratToInf Φ γ)⁻¹ * y) i.2)

/-- The **cut Bessel tensor kernel** `W♭(y) ⊗ W♭(γ⁻¹ y)^*` in
`EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord)`, with `(i, j)` coordinate
`W♭_i(y) · conj(W♭_j(γ⁻¹ y))`. -/
def besselKernelCut (Φ : CMType E)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E))))
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :
    EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
  WithLp.toLp 2 fun i ↦ S.besselFnCut y i.1 * star (S.besselFnCut ((S.ratToInf Φ γ)⁻¹ * y) i.2)

/-- Coordinate formula for `besselKernel`. -/
@[simp]
theorem besselKernel_apply (Φ : CMType E)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E))))
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))
    (i : S.BesselCoord × S.BesselCoord) :
    S.besselKernel Φ γ y i =
      S.besselFn y i.1 * star (S.besselFn ((S.ratToInf Φ γ)⁻¹ * y) i.2) :=
  (rfl)

/-- Coordinate formula for `besselKernelCut`. -/
@[simp]
theorem besselKernelCut_apply (Φ : CMType E)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E))))
    (y : InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))
    (i : S.BesselCoord × S.BesselCoord) :
    S.besselKernelCut Φ γ y i =
      S.besselFnCut y i.1 * star (S.besselFnCut ((S.ratToInf Φ γ)⁻¹ * y) i.2) :=
  (rfl)

/-- The full Bessel tensor kernel is continuous in `y`. -/
@[fun_prop]
theorem continuous_besselKernel (Φ : CMType E)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    Continuous (S.besselKernel Φ γ) :=
  PiLp.continuous_toLp_mul_star S.continuous_besselFn
    fun i ↦ (S.continuous_besselFn i).comp (continuous_const_mul _)

/-- The cut Bessel tensor kernel is continuous in `y`. -/
@[fun_prop]
theorem continuous_besselKernelCut (Φ : CMType E)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    Continuous (S.besselKernelCut Φ γ) :=
  PiLp.continuous_toLp_mul_star S.continuous_besselFnCut
    fun i ↦ (S.continuous_besselFnCut i).comp (continuous_const_mul _)

end TauCeti.SecondMoment.Filling
