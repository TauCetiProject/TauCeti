/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
-- Non-public: `PiLp.norm_le_mul_of_forall_norm_le_mul` and `PiLp.norm_toLp_comp_equiv` pass from
-- the coordinates to the Euclidean norms.
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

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

For a finite idele `α`, `c y` lies in the lattice when the finite coordinates `α⁻¹ (x⁻¹ y)_f` lie
in the completion `NÔ` of an ideal `N` and `c α z` is integral for `z ∈ NÔ`
(`TauCeti.FramedHermitianSpace.smul_mem_lattice_of_mem_completedIdeal`); with the idele `α` of
the Weil data this gives the bound in that form
(`TauCeti.WeilData.le_norm_realCoord_symm_rationalVectors_of_mem_completedIdeal`). This is the
lower bound on the nonzero rational vectors needed to compare a sum over the vectors with finite
coordinates in `NÔ` with its term at `y = 0`.

## Attribution

Adapted from `New.Rows.le_norm_realCoord` in
`src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean). There the space is a hermitian
space with an adelic point and the hypothesis is stated with the lattice of the space; here it is
stated for `TauCeti.FramedHermitianSpace`, with the lattice condition also derived from the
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

/-- Let `α` be a finite idele. If the finite coordinates `α⁻¹ (x⁻¹ y)_f` of a rational vector lie
in the completion `NÔ` of an ideal `N`, and `c α z` is integral for every `z ∈ NÔ`, then `c y`
lies in the lattice of `V`. -/
theorem smul_mem_lattice_of_mem_completedIdeal {α : (𝔸ᶠ[E])ˣ} {N : Ideal (𝓞 E)} {c : E}
    (hc : ∀ z ∈ completedIdeal E N,
      algebraMap E 𝔸ᶠ[E] c * ((α : 𝔸ᶠ[E]) * z) ∈ integralAdeles (𝓞 E) E)
    {y : ι → E} {z : ι → integralAdeles (𝓞 E) E} (hz : ∀ i, z i ∈ completedIdeal E N)
    (hzy : (fun i ↦ (z i : 𝔸ᶠ[E])) = α⁻¹ • (V.rationalVectors y).2) :
    c • y ∈ V.lattice := by
  rw [mem_lattice_iff]
  intro i
  have hαz : (α : 𝔸ᶠ[E]) * z i = (V.rationalVectors y).2 i := by
    rw [show (z i : 𝔸ᶠ[E]) = (α⁻¹ • (V.rationalVectors y).2) i from congrFun hzy i,
      Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.mul_inv_cancel_left]
  have hcy : algebraMap E 𝔸ᶠ[E] ∘ (c • y) =
      algebraMap E 𝔸ᶠ[E] c • (algebraMap E 𝔸ᶠ[E] ∘ y) := by
    funext j
    simp
  rw [hcy, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  convert hc _ (hz i) using 2
  rw [hαz, rationalVectors_apply]

end FramedHermitianSpace

namespace WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The real coordinates of a rational vector are its archimedean coordinates in the inverse
frame divided by the real scale: `|κ⁻¹ (x⁻¹ y)_∞|_{w,i} = √(2π |j|_w) |(x⁻¹ y)_{i,w}|`. -/
theorem norm_realCoord_symm_rationalVectors_apply (y : ι → E) (w : InfinitePlace E) (i : ι) :
    ‖W.realCoord.symm (V.rationalVectors y).1 (w, i)‖ =
      √(2 * π * w W.j) * ‖V.archCoords y (i, w)‖ := by
  rw [norm_realCoord_symm_apply, inv_realScale, FramedHermitianSpace.archCoords_apply,
    FramedHermitianSpace.rationalVectors_apply, InfinitePlace.Completion.norm_extensionEmbedding]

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
  -- Coordinate by coordinate, `|c y|` is at most `λ(V) / m` times the real coordinate of `y`.
  have hcoord (p : ι × InfinitePlace E) : ‖V.archCoords (c • y) p‖ ≤
      V.firstMinimum / m * ‖W.realCoord.symm (V.rationalVectors y).1 (p.2, p.1)‖ := by
    rw [FramedHermitianSpace.archCoords_smul_apply, norm_mul,
      InfinitePlace.Completion.norm_extensionEmbedding, InfiniteAdeleRing.norm_algebraMap_apply,
      norm_realCoord_symm_rationalVectors_apply, div_mul_eq_mul_div, le_div_iff₀ hm]
    nlinarith [hmc p.2, norm_nonneg (V.archCoords y p)]
  have hlen : V.vectorLength (c • y) ≤
      V.firstMinimum / m * ‖WithLp.toLp 2 (W.realCoord.symm (V.rationalVectors y).1)‖ := by
    rw [FramedHermitianSpace.vectorLength_def, ← PiLp.norm_toLp_comp_equiv
      (Equiv.prodComm ι (InfinitePlace E)) (W.realCoord.symm (V.rationalVectors y).1)]
    exact PiLp.norm_le_mul_of_forall_norm_le_mul hcoord
  have hfl := V.firstMinimum_le_vectorLength hy (smul_ne_zero hc hy₀)
  rw [div_mul_eq_mul_div, le_div_iff₀ hm] at hlen
  refine le_of_mul_le_mul_left ?_ hfm
  nlinarith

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
    (V.smul_mem_lattice_of_mem_completedIdeal hc hz hzy) hy₀

end WeilData

end TauCeti
