/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SecondMoment.BesselFunction
public import TauCeti.NumberTheory.SecondMoment.LatticeGroup
public import TauCeti.NumberTheory.SecondMoment.LevelForms
public import TauCeti.NumberTheory.SecondMoment.Scales
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Normed.Lp.PiLp.Topology
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Heisenberg

/-!
# Rational terms, rescaled infinite embedding, and Bessel kernels of filling data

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
* `TauCeti.SecondMoment.Filling.besselKernel` and `besselKernelCut` form the tensor products
  `W(y) ⊗ W(γ⁻¹ y)^*` and `W♭(y) ⊗ W♭(γ⁻¹ y)^*` in `EuclideanSpace ℂ (BesselCoord × BesselCoord)`.

## Main definitions

* `TauCeti.SecondMoment.Filling.ratToInf`: the rescaled infinite embedding `G(E) →* ∏_v G₁`.
* `TauCeti.SecondMoment.Filling.classRep`: the lattice-basis representative `h_c` of a class `c`.
* `TauCeti.SecondMoment.Filling.translateByClassReps`: `h_c⁻¹ γ h_{c'}` in `GFin`.
* `TauCeti.SecondMoment.Filling.termsOver`: the rational terms over a block `(c, s, c')`.
* `TauCeti.SecondMoment.Filling.classUnipotent`, `classUnipotent₀`: the level-restricted rational
  unipotent subgroups `U_c(M)` and `U⁰_c(M)`.
* `TauCeti.SecondMoment.Filling.besselKernel`, `besselKernelCut`: the full and cut Bessel tensor
  kernels `W(y) ⊗ W(γ⁻¹ y)^*` and `W♭(y) ⊗ W♭(γ⁻¹ y)^*`.

## Main results

* `TauCeti.SecondMoment.Filling.ratToInf_apply_entry`, `ratToInf_injective`: entrywise formula and
  injectivity of `ratToInf`.
* `TauCeti.SecondMoment.Filling.ratToInf_apply_mem_besselU_iff`: at each infinite place `v`,
  `S.ratToInf Φ u v` lies in the real Bessel unipotent group iff `u` belongs to the rational Bessel
  unipotent group `U(E)`.
* `TauCeti.SecondMoment.Filling.frameGram_ratToInf`, `det_submatrix_frameGram_ratToInf`: the frame
  Gram matrix and its principal minors under `ratToInf`.
* `TauCeti.SecondMoment.Filling.mem_termsOver_iff`, `one_mem_termsOver_one`, `mul_mem_termsOver`,
  `inv_mem_termsOver`, `mul_mem_termsOver_cancel_left`, `mul_mem_termsOver_cancel_right`,
  `eq_of_mem_termsOver`: block algebra for `termsOver`.
* `TauCeti.SecondMoment.Filling.mem_termsOver_one_iff`: the identity block is cut out by `K(M)`.
* `TauCeti.SecondMoment.Filling.mem_classUnipotent_iff`, `mem_classUnipotent₀_iff`,
  `mem_termsOver_one_of_mem_classUnipotent`, `mul_mem_termsOver_left_of_mem_classUnipotent`,
  `mul_mem_termsOver_right_of_mem_classUnipotent`, `eq_and_mem_classUnipotent_of_besselS`:
  properties and class separation for `U_c(M)` and `U⁰_c(M)`.
* `TauCeti.SecondMoment.Filling.continuous_besselKernel`, `continuous_besselKernelCut`:
  continuity of the Bessel tensor kernels.

## References

* Adapted from `New.Filling.ratToInf`, `New.Filling.ratToInf_apply`,
  `New.Filling.realFrameGram_ratToInf`, `New.Filling.det_submatrix_realFrameGram_ratToInf`,
  `New.Filling.classRep`, `New.Filling.translateByClassReps`, `New.Filling.termsOver`,
  `New.Filling.classUnipotent`, `New.Filling.classUnipotent₀`, and `New.Filling.besselKernel` in
  `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
  revision `72fead102f663d5c7a407964a13dc0cf9d977207`, file
  `grh/src/New/Spanning/Unfolding/Setup.lean`.
* `TauCeti.SecondMoment.Filling.eq_and_mem_classUnipotent_of_besselS` is adapted from
  `New.Filling.eq_and_mem_classUnipotent_of_besselS` in
  `grh/src/New/Spanning/Unfolding/BesselLevelStructure.lean` of the same repository and revision.
-/

public section
noncomputable section

open Matrix NumberField NumberField.IsCMField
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

/-- At every infinite place `v`, `S.ratToInf Φ u v` lies in the real Bessel unipotent group if and
only if `u` belongs to the rational Bessel unipotent group `U(E)`. -/
@[simp high] -- before the general `mem_besselU`
theorem ratToInf_apply_mem_besselU_iff (Φ : CMType E)
    {u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))} (v : InfinitePlace E) :
    S.ratToInf Φ u v ∈ besselU ϱ (middleGram (κ := κ) (1 : ℂ)) ↔
      u ∈ besselU ϱ (middleGram (κ := κ) (S.N : E)) := by
  simp only [mem_besselU_iff_forall_le, S.ratToInf_apply_entry]
  refine forall₃_congr fun i j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [div_self (S.basisScale_ne_zero Φ v i), mul_one, Matrix.one_apply_eq, Matrix.one_apply_eq,
      ← map_one (Φ.embedding v), (Φ.embedding v).injective.eq_iff]
  · simp [Matrix.one_apply_ne hij, S.basisScale_ne_zero Φ v i, S.basisScale_ne_zero Φ v j]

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

/-! ### Class representatives, rational terms over blocks, and level unipotent subgroups -/

/-- A chosen representative `h_c ∈ GFin` of a class `c : S.Classes`, obtained by embedding a
double-coset representative of `c` via `S.inclHFin k₀`. -/
def classRep (k₀ : κ) (c : S.Classes) : S.latticeUnitaryGroup k₀ :=
  S.inclHFin k₀ (Quotient.out c)

/-- Unfolding lemma for `classRep`. -/
theorem classRep_def (k₀ : κ) (c : S.Classes) :
    S.classRep k₀ c = S.inclHFin k₀ (Quotient.out c) :=
  (rfl)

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

/-- **Class separation in the lattice basis.** Assume `ι⁻¹(K(M)) ≤ K_X`. If a rational element `γ`
of `besselS` satisfies `h_c⁻¹ γ h_d ∈ K(M)` (where `h_c = S.classRep k₀ c`), then `c = d` and
`γ ∈ U_c(M)`. -/
theorem eq_and_mem_classUnipotent_of_besselS {k₀ : κ}
    (hlevel : (S.principalLevel k₀).comap (S.inclHFin k₀) ≤ S.level)
    {c d : S.Classes} {γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))}
    (hγ : γ ∈ besselS ϱ (middleGram (κ := κ) (S.N : E)))
    (hγ_level : S.translateByClassReps k₀ c d γ ∈ S.principalLevel k₀) :
    c = d ∧ γ ∈ S.classUnipotent k₀ c := by
  obtain ⟨u, hu, _, hh, rfl⟩ := (mem_besselS_iff_exists_mul (isHermitian_middleGram (by simp))).1 hγ
  obtain ⟨a, rfl⟩ :=
    (range_splitInclusion (isRegular_iff_ne_zero.2 (Nat.cast_ne_zero.2 S.prime_N.ne_zero)).left).ge
      hh
  let e : unitaryGroupOf (FramedHermitianSpace.standard E κ).gram ≃* unitaryGroup κ E :=
    unitaryEquivOfEq (by rw [FramedHermitianSpace.gram_standard]; exact unitaryGroupOf_one)
  let a' := e.symm a
  have hsplit : S.translateByClassReps k₀ c d (u * splitInclusion ϱ (S.N : E) a) =
      S.translateByClassReps k₀ c c u *
        S.inclHFin k₀ ((Quotient.out c)⁻¹ *
          (FramedHermitianSpace.standard E κ).finiteRationalEmbedding a' * Quotient.out d) := by
    simp only [translateByClassReps_def, classRep_def, map_mul, map_inv,
      S.ratToFin_splitInclusion k₀ a, a', e, mul_assoc, mul_inv_cancel_left]
  have hu_lat : S.translateByClassReps k₀ c c u ∈
      besselU ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])) := by
    have hc_S : S.classRep k₀ c ∈ besselS ϱ (latticeMiddleGram κ k₀ (S.N : 𝔸ᶠ[E])) :=
      S.classRep_def k₀ c ▸ besselH_le_besselS (S.inclHFin_mem_besselH k₀ (Quotient.out c))
    simpa [translateByClassReps_def, mul_assoc] using
      conj_mem_besselU_of_mem_besselS (inv_mem hc_S) (S.ratToFin_mem_besselU k₀ hu)
  have ha_level : (Quotient.out c)⁻¹ *
      (FramedHermitianSpace.standard E κ).finiteRationalEmbedding a' * Quotient.out d ∈ S.level :=
    hlevel (S.mem_principalLevel_of_besselU_mul hu_lat (S.inclHFin_mem_besselH k₀ _)
      (hsplit ▸ hγ_level))
  have ha'_mem : (FramedHermitianSpace.standard E κ).finiteRationalEmbedding a' ∈
      (FramedHermitianSpace.standard E κ).finiteRationalPoints :=
    (FramedHermitianSpace.standard E κ).finiteRationalPoints_def ▸ ⟨a', rfl⟩
  have hcd : c = d := by
    rw [← Quotient.out_eq c, ← Quotient.out_eq d]
    exact Quotient.sound (DoubleCoset.rel_iff.2 ⟨_, inv_mem ha'_mem, _, ha_level, by group⟩)
  subst hcd
  have hm : (FramedHermitianSpace.standard E κ).finiteRationalEmbedding a' ∈
      mackeySubgroup (Quotient.out c) S.level
        (FramedHermitianSpace.standard E κ).finiteRationalPoints :=
    mem_mackeySubgroup_iff.2 ⟨ha'_mem, by simpa [mul_assoc] using ha_level⟩
  rw [S.free (Quotient.out c), Subgroup.mem_bot] at hm
  have ha_eq : a = 1 := by
    simpa [a'] using congrArg e <|
      (FramedHermitianSpace.standard E κ).finiteRationalEmbedding_injective
        (hm.trans (map_one _).symm)
  subst ha_eq
  exact ⟨rfl, S.mem_classUnipotent_iff.2 ⟨by simpa using hu, by simpa using hγ_level⟩⟩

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
