/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal

/-!
# Real coordinates of rational vectors and the first minimum

Let `V` be a framed hermitian space over the CM field `E`, with rational vectors
`V.rationalVectors y = x⁻¹ y` and first minimum `λ(V)`, and let `W` be Weil data with real scales
`κ_w = (2π |j|_w)^{-1/2}`. The real coordinates `W.realCoord⁻¹ (x⁻¹ y)_∞` of a rational vector
are its archimedean coordinates divided by `κ_w` at `w`
(`TauCeti.WeilData.norm_realCoord_symm_rationalVectors_apply`). Hence, if `c ≠ 0` and `m`
satisfy `m |c|_w ≤ √(2π |j|_w) λ(V)` at every infinite place, every nonzero `y` with `c y` in the
lattice of `V` has real coordinates of Euclidean norm at least `m`
(`TauCeti.WeilData.le_norm_realCoord_symm_rationalVectors`).

This holds in particular when the finite coordinates `α⁻¹ (x⁻¹ y)_f` lie in the completion `NÔ`
of an ideal `N` and `c α z` is integral for `z ∈ NÔ`
(`TauCeti.WeilData.le_norm_realCoord_symm_rationalVectors_of_mem_completedIdeal`). With
`V = Hom(S, T) · (g, h)` (`TauCeti.FramedHermitianSpace.rationalVectors_op_smul`) this is the
short-vector hypothesis of the kernel estimate modulo `𝔪` of §4.4 (c) of the roadmap
NormsOfThetaLiftsAndExchangeIdentities.

## Attribution

Adapted from `New.Rows.le_norm_realCoord` in
`src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean). There the space is a hermitian
space with an adelic point and the hypothesis is stated with the lattice of the space; here it is
stated for main's framed hermitian spaces, with the lattice condition also derived from the
finite coordinates.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open scoped NumberField.AdeleRing Real

namespace TauCeti

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The rational vectors of the moved space `V · g` are those of `V` moved by `g⁻¹`:
`(x g)⁻¹ y = g⁻¹ (x⁻¹ y)`. -/
theorem rationalVectors_op_smul (g : adelicUnitaryGroup E s) (y : ι → E) :
    (MulOpposite.op g • V).rationalVectors y = g⁻¹ • V.rationalVectors y := by
  rw [rationalVectors_apply, rationalVectors_apply, adelicUnitaryGroup.smul_eq_mulVec, frame_smul]
  simp only [MulOpposite.unop_op, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, Units.val_mul,
    ← mulVec_mulVec, Subgroup.coe_inv, Prod.fst_inv, Prod.snd_inv]

end FramedHermitianSpace

namespace WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The inverse real scale is `√(2π |j|_w)`. -/
theorem inv_realScale (w : InfinitePlace E) : (W.realScale w)⁻¹ = √(2 * π * w W.j) := by
  rw [realScale_eq, Real.rpow_neg (by positivity), inv_inv, Real.sqrt_eq_rpow]
  norm_num

/-- The real coordinates of a rational vector are its archimedean coordinates in the inverse
frame divided by the real scale: `|κ⁻¹ (x⁻¹ y)_∞|_{w,i} = √(2π |j|_w) |(x⁻¹ y)_{i,w}|`. -/
theorem norm_realCoord_symm_rationalVectors_apply (y : ι → E) (w : InfinitePlace E) (i : ι) :
    ‖W.realCoord.symm (V.rationalVectors y).1 (w, i)‖ =
      √(2 * π * w W.j) * ‖V.archCoords y (i, w)‖ := by
  rw [realCoord_symm_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (W.realScale_pos w).le, inv_realScale, Φ.norm_completionEmbedding,
    FramedHermitianSpace.archCoords_apply, FramedHermitianSpace.rationalVectors_apply,
    (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _)]

variable {W V}

/-- **Short vectors in real coordinates.** If `c ≠ 0` and `m` satisfy
`m |c|_w ≤ √(2π |j|_w) λ(V)` at every infinite place `w`, then every nonzero `y` with `c y` in
the lattice of `V` has real coordinates `κ⁻¹ (x⁻¹ y)_∞` of Euclidean norm at least `m`. -/
theorem le_norm_realCoord_symm_rationalVectors {c : E} (hc : c ≠ 0) {m : ℝ}
    (hmc : ∀ w : InfinitePlace E, m * w c ≤ √(2 * π * w W.j) * V.firstMinimum)
    {y : ι → E} (hy : c • y ∈ V.lattice) (hy₀ : y ≠ 0) :
    m ≤ ‖WithLp.toLp 2 (W.realCoord.symm (V.rationalVectors y).1)‖ := by
  rcases le_or_gt m 0 with hm | hm
  · exact hm.trans (norm_nonneg _)
  have hfm := V.firstMinimum_pos
  -- Coordinate by coordinate, `m |c y|` is at most `λ(V)` times the real coordinate of `y`.
  have hcoord (i : ι) (w : InfinitePlace E) :
      m * ‖V.archCoords (c • y) (i, w)‖ ≤
        V.firstMinimum * ‖W.realCoord.symm (V.rationalVectors y).1 (w, i)‖ := by
    have hnorm : ‖InfinitePlace.Completion.extensionEmbedding w
        (algebraMap E (InfiniteAdeleRing E) c w)‖ = w c := by
      simp [InfinitePlace.norm_embedding_eq]
    rw [FramedHermitianSpace.archCoords_smul_apply, norm_mul, hnorm,
      norm_realCoord_symm_rationalVectors_apply, ← mul_assoc, ← mul_assoc,
      mul_comm V.firstMinimum]
    exact mul_le_mul_of_nonneg_right (hmc w) (norm_nonneg _)
  have hsq : (m * V.vectorLength (c • y)) ^ 2 ≤
      (V.firstMinimum * ‖WithLp.toLp 2 (W.realCoord.symm (V.rationalVectors y).1)‖) ^ 2 := by
    rw [mul_pow, mul_pow, FramedHermitianSpace.vectorLength_def, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
    calc ∑ p, m ^ 2 * ‖V.archCoords (c • y) p‖ ^ 2
        ≤ ∑ p : ι × InfinitePlace E, V.firstMinimum ^ 2 *
            ‖W.realCoord.symm (V.rationalVectors y).1 p.swap‖ ^ 2 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [← mul_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (hcoord p.1 p.2) 2
      _ = _ := (Equiv.prodComm ι (InfinitePlace E)).sum_comp
          fun q ↦ V.firstMinimum ^ 2 * ‖W.realCoord.symm (V.rationalVectors y).1 q‖ ^ 2
  refine le_of_mul_le_mul_right ?_ hfm
  calc m * V.firstMinimum ≤ m * V.vectorLength (c • y) := by
        gcongr
        exact V.firstMinimum_le_vectorLength hy (smul_ne_zero hc hy₀)
    _ ≤ V.firstMinimum * ‖WithLp.toLp 2 (W.realCoord.symm (V.rationalVectors y).1)‖ :=
        (pow_le_pow_iff_left₀ (mul_nonneg hm.le (V.vectorLength_nonneg _))
          (mul_nonneg hfm.le (norm_nonneg _)) two_ne_zero).1 hsq
    _ = _ := mul_comm _ _

variable (V) in
/-- If the finite coordinates `α⁻¹ (x⁻¹ y)_f` of a rational vector lie in the completion `NÔ` of
an ideal `N`, and `c α z` is integral for every `z ∈ NÔ`, then `c y` lies in the lattice of
`V`. -/
theorem smul_mem_lattice_of_mem_completedIdeal {N : Ideal (𝓞 E)} {c : E}
    (hc : ∀ z ∈ completedIdeal E N,
      algebraMap E 𝔸ᶠ[E] c * ((W.α : 𝔸ᶠ[E]) * z) ∈ integralAdeles (𝓞 E) E)
    {y : ι → E} {z : ι → integralAdeles (𝓞 E) E} (hz : ∀ i, z i ∈ completedIdeal E N)
    (hzy : (fun i ↦ (z i : 𝔸ᶠ[E])) = W.α⁻¹ • (V.rationalVectors y).2) :
    c • y ∈ V.lattice := by
  rw [FramedHermitianSpace.mem_lattice_iff]
  intro i
  have hαz : (W.α : 𝔸ᶠ[E]) * z i = (V.rationalVectors y).2 i := by
    rw [show (z i : 𝔸ᶠ[E]) = (W.α⁻¹ • (V.rationalVectors y).2) i from congrFun hzy i,
      Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.mul_inv_cancel_left]
  have hcy : algebraMap E 𝔸ᶠ[E] ∘ (c • y) =
      algebraMap E 𝔸ᶠ[E] c • (algebraMap E 𝔸ᶠ[E] ∘ y) := by
    funext j
    simp
  rw [hcy, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  convert hc _ (hz i) using 2
  rw [hαz, FramedHermitianSpace.rationalVectors_apply]

/-- **The short-vector hypothesis from the first minimum.** Let `N` be an ideal and `c ≠ 0` such
that `c α z` is integral for every `z ∈ NÔ`, and let `m` satisfy
`m |c|_w ≤ √(2π |j|_w) λ(V)` at every infinite place `w`. If `y ≠ 0` and the finite coordinates
`α⁻¹ (x⁻¹ y)_f` lie in `NÔ`, then the real coordinates `κ⁻¹ (x⁻¹ y)_∞` have Euclidean norm at
least `m`. -/
theorem le_norm_realCoord_symm_rationalVectors_of_mem_completedIdeal {N : Ideal (𝓞 E)} {c : E}
    (hc₀ : c ≠ 0)
    (hc : ∀ z ∈ completedIdeal E N,
      algebraMap E 𝔸ᶠ[E] c * ((W.α : 𝔸ᶠ[E]) * z) ∈ integralAdeles (𝓞 E) E)
    {m : ℝ} (hmc : ∀ w : InfinitePlace E, m * w c ≤ √(2 * π * w W.j) * V.firstMinimum)
    {y : ι → E} (hy₀ : y ≠ 0)
    (hy : ∃ z : ι → integralAdeles (𝓞 E) E, (∀ i, z i ∈ completedIdeal E N) ∧
      (fun i ↦ (z i : 𝔸ᶠ[E])) = W.α⁻¹ • (V.rationalVectors y).2) :
    m ≤ ‖WithLp.toLp 2 (W.realCoord.symm (V.rationalVectors y).1)‖ :=
  let ⟨_, hz, hzy⟩ := hy
  le_norm_realCoord_symm_rationalVectors hc₀ hmc
    (smul_mem_lattice_of_mem_completedIdeal V hc hz hzy) hy₀

end WeilData

end TauCeti
