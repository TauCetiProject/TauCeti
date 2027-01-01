/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.Connection.LocalPotential
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Compression
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Bounds for global potentials of rough connections

In dimension `d ≥ 3`, let `D` be a rough connection on a ball `X`. Suppose that the cover of its
bundle has the Lebesgue number `ℓ > 0`: for every `x ∈ X`, some member of the cover contains
`B(x, ℓ) ∩ X`. Suppose that the local potentials are bounded by `M` on the members of the cover.
Then `D` has a global potential on `X` which is bounded by a constant that depends on `X`, `M` and
`ℓ`, and on the structure group, but not on `D`.

The number of the members of the cover and the multiplicity of their overlaps do not matter, and no
bound on the transition maps is assumed: as `O;x = Ad(O) A_j - A_i`, they are controlled by the
local potentials.

The bounds are first proved for the critical norm `‖A‖_{L^d} + ‖DA‖_{L^{d/2}}`
(`TauCeti.eLpNormW1`), and for all bounded open sets `X` which are *solid* in an orthonormal basis:
`X` contains the segment from each of its points to the projection of the point on each coordinate
hyperplane. The steps are as follows.

* An open subset of `X` which is short in all coordinates lies in one member of the cover.
* A set `Y` which is long in the coordinate `t` is the union of two sets `{t < b'}` and `{t > a}`
  with `0 ≤ a < b'`. A map which decreases `t`, and fixes the other coordinates, sends the second
  into the intersection, and fixes the points with `t ≤ (a + b') / 2`. So potentials on the two sets
  patch to one on `Y`, with a bound
  (`TauCeti.CompactMatrixStructureGroup.ConnectionOn.IsPotentialOn.exists_sup`).
* So there are bounded potentials on sets that are long in more and more coordinates.

For a ball and a cover by traces of unit balls, the hypothesis and the conclusion can be stated for
the `W^{1,d/2}` norm, by the Sobolev inequality. Its constant is the same for all the traces, as
they are convex, of bounded diameter, and contain balls of a fixed radius.

## Main results

In the namespace `TauCeti.CompactMatrixStructureGroup.RoughConnection`:

* `exists_forall_isPotentialOn_eLpNormW1_le`:
  the bound in the critical norm, on solid sets.
* `exists_forall_isEquivalent_ofPotential_le`:
  the bound in `W^{1,d/2}` on a ball, for covers by traces of unit balls.
* `exists_forall_isEquivalent_ofPotential_le_of_half_ball`:
  the case in which the concentric balls of radius `1/2` cover.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3, Propositions 3.9
  and 3.10.
-/

public section

noncomputable section

open Bornology MeasureTheory Metric Module Set TopologicalSpace ClosedSubgroup
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.CompactMatrixStructureGroup.RoughConnection

universe w w₁

/-! ### Solid sets and half-spaces -/

section Solid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c e f x : E} {r : ℝ}
  {Y : Opens E}

/-- `Y` contains the segment from each of its points to the projection of the point on the
hyperplane through `c` orthogonal to the unit vector `e`. -/
private def IsSolidAlong (c e : E) (Y : Set E) : Prop :=
  ∀ x ∈ Y, ∀ θ ∈ Icc (0 : ℝ) 1, x - (θ * ⟪e, x - c⟫) • e ∈ Y

private theorem IsSolidAlong.neg {Y : Set E} (h : IsSolidAlong c e Y) : IsSolidAlong c (-e) Y :=
  fun x hx θ hθ => by simpa using h x hx θ hθ

private theorem isSolidAlong_ball (he : ‖e‖ = 1) (R : ℝ) : IsSolidAlong c e (ball c R) :=
  fun x hx θ hθ => by
    refine mem_ball_iff_norm.2 (lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hx))
    have ht := real_inner_comm (x - c) e
    set t := ⟪e, x - c⟫
    rw [sub_right_comm]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, ← ht]
    nlinarith [mul_nonneg (mul_nonneg hθ.1 (sub_nonneg.2 hθ.2)) (sq_nonneg t),
      mul_nonneg hθ.1 (sq_nonneg t)]

/-- The open half-space `{x | ⟪e, x - c⟫ < r}`. -/
private def halfSpace (c e : E) (r : ℝ) : Opens E :=
  ⟨{x | ⟪e, x - c⟫ < r}, isOpen_lt (by fun_prop) continuous_const⟩

private theorem mem_halfSpace : x ∈ halfSpace c e r ↔ ⟪e, x - c⟫ < r := Iff.rfl

private theorem IsSolidAlong.inf_halfSpace_of_inner_eq_zero (h : IsSolidAlong c e Y)
    (hfe : ⟪f, e⟫ = 0) (r : ℝ) : IsSolidAlong c e (Y ⊓ halfSpace c f r : Opens E) :=
  fun x hx θ hθ => ⟨h x hx.1 θ hθ, mem_halfSpace.2 <| by
    rw [sub_right_comm, inner_sub_right, inner_smul_right, hfe, mul_zero, sub_zero]
    exact hx.2⟩

private theorem IsSolidAlong.inf_halfSpace (h : IsSolidAlong c e Y) (he : ‖e‖ = 1) (hr : 0 < r) :
    IsSolidAlong c e (Y ⊓ halfSpace c e r : Opens E) :=
  fun x hx θ hθ => ⟨h x hx.1 θ hθ, mem_halfSpace.2 <| by
    have hx' : ⟪e, x - c⟫ < r := hx.2
    rw [sub_right_comm, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
    have h₁ : ⟪e, x - c⟫ - θ * ⟪e, x - c⟫ * 1 ^ 2 = (1 - θ) * ⟪e, x - c⟫ := by ring
    rw [h₁]
    rcases le_or_gt ⟪e, x - c⟫ 0 with h₀ | h₀
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hθ.2) h₀).trans_lt hr
    · nlinarith [hθ.1]⟩

/-! ### Compression of a coordinate -/

/-- The map which applies `φ` to the coordinate `⟪e, x - c⟫` and fixes the orthogonal ones. -/
private def compress (c e : E) (φ : ℝ → ℝ) (x : E) : E :=
  x + (φ ⟪e, x - c⟫ - ⟪e, x - c⟫) • e

variable {φ : ℝ → ℝ}

private theorem inner_compress (he : ‖e‖ = 1) : ⟪e, compress c e φ x - c⟫ = φ ⟪e, x - c⟫ := by
  rw [compress, add_sub_right_comm, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    he]
  ring

private theorem compress_eq_self (h : φ ⟪e, x - c⟫ = ⟪e, x - c⟫) : compress c e φ x = x := by
  rw [compress, h, sub_self, zero_smul, add_zero]

private theorem contDiff_compress (hφ : ContDiff ℝ 2 φ) : ContDiff ℝ 2 (compress c e φ) := by
  have h : ContDiff ℝ 2 fun x : E => ⟪e, x - c⟫ := contDiff_const.inner ℝ (contDiff_id.sub
    contDiff_const)
  exact contDiff_id.add (((hφ.comp h).sub h).smul contDiff_const)

private theorem injective_compress (he : ‖e‖ = 1) (hφ : Function.Injective φ) :
    Function.Injective (compress c e φ) := fun x y h => by
  have h₁ : ⟪e, x - c⟫ = ⟪e, y - c⟫ := hφ ((inner_compress he).symm.trans
    ((congrArg (fun z => ⟪e, z - c⟫) h).trans (inner_compress he)))
  simpa [compress, h₁] using h

private theorem det_fderiv_compress_ne_zero [FiniteDimensional ℝ E] (he : ‖e‖ = 1)
    (hφ : ∀ t, deriv φ t ≠ 0) (x : E) : (fderiv ℝ (compress c e φ) x).det ≠ 0 := by
  have hc : HasFDerivAt (fun x : E => ⟪e, x - c⟫) (innerSL ℝ e) x := by
    simpa [Function.comp_def] using
      (innerSL ℝ e).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
  have hφd := (differentiableAt_of_deriv_ne_zero (hφ ⟪e, x - c⟫)).hasDerivAt
  have h := (hasFDerivAt_id x).add
    (((hφd.comp_hasFDerivAt x hc).sub hc).smul_const e)
  have h' : fderiv ℝ (compress c e φ) x = _ := h.fderiv
  rw [h', ContinuousLinearMap.det, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hv' : v + (deriv φ ⟪e, x - c⟫ * ⟪e, v⟫ - ⟪e, v⟫) • e = 0 := by simpa using hv
  have h₀ := congrArg (fun y => ⟪e, y⟫) hv'
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he,
    inner_zero_right] at h₀
  have h₁ : ⟪e, v⟫ = 0 := (mul_eq_zero.1 (show deriv φ ⟪e, x - c⟫ * ⟪e, v⟫ = 0 by
    linarith)).resolve_left (hφ _)
  simpa [h₁] using hv'

/-- Compression by `φ` with `φ t ≤ t` keeps a solid set invariant, where it does not change the sign
of the coordinate. -/
private theorem compress_mem {Y : Set E} (hY : IsSolidAlong c e Y) (hx : x ∈ Y)
    (h₀ : 0 < ⟪e, x - c⟫) (h₁ : 0 ≤ φ ⟪e, x - c⟫) (h₂ : φ ⟪e, x - c⟫ ≤ ⟪e, x - c⟫) :
    compress c e φ x ∈ Y := by
  have h := hY x hx ((⟪e, x - c⟫ - φ ⟪e, x - c⟫) / ⟪e, x - c⟫)
    ⟨div_nonneg (sub_nonneg.2 h₂) h₀.le, (div_le_one h₀).2 (by linarith)⟩
  rwa [div_mul_cancel₀ _ h₀.ne', sub_eq_add_neg, ← neg_smul, neg_sub] at h

/-- A bounded set `Y`, solid along `e`, has a compression `Φ` along `e` which fixes the points with
`t ≤ b`, where `t = ⟪e, x - c⟫`, and maps the part `{a < t}` of `Y` into its part `{a < t < b'}`. -/
private theorem exists_compression [FiniteDimensional ℝ E] (hYb : IsBounded (Y : Set E))
    (he : ‖e‖ = 1) (hY : IsSolidAlong c e Y) {a b b' : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b < b') :
    ∃ Φ : E → E, ContDiff ℝ 2 Φ ∧ (∀ x, (fderiv ℝ Φ x).det ≠ 0) ∧ Function.Injective Φ ∧
      (∀ x ∈ halfSpace c e b, Φ x = x) ∧
      MapsTo Φ (Y ⊓ halfSpace c (-e) (-a) : Opens E)
        (Y ⊓ halfSpace c e b' ⊓ (Y ⊓ halfSpace c (-e) (-a)) : Opens E) := by
  obtain ⟨q, hq⟩ := hYb.subset_closedBall c
  obtain ⟨φ, hφ, hφ', hφle, hid, hmaps⟩ := exists_contDiff_deriv_pos_eqOn_Iic_mapsTo_Iio hb q
  have hmono := strictMono_of_deriv_pos hφ'
  refine ⟨compress c e φ, contDiff_compress (contDiff_infty.1 hφ 2),
    det_fderiv_compress_ne_zero he fun t => (hφ' t).ne', injective_compress he hmono.injective,
    fun x hx => compress_eq_self (hid _ (mem_halfSpace.1 hx).le), fun x hx => ?_⟩
  have hax : a < ⟪e, x - c⟫ := by
    have := mem_halfSpace.1 hx.2
    rwa [inner_neg_left, neg_lt_neg_iff] at this
  have hxq : ⟪e, x - c⟫ ≤ q := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [he, one_mul, ← dist_eq_norm]
    exact hq hx.1
  have haφ : a < φ ⟪e, x - c⟫ := (hid a hab.le).symm.trans_lt (hmono hax)
  have hY' := compress_mem hY hx.1 (ha.trans_lt hax) (ha.trans haφ.le) (hφle _)
  refine ⟨⟨hY', mem_halfSpace.2 ?_⟩, hY', mem_halfSpace.2 ?_⟩
  · rw [inner_compress he]
    exact hmaps hxq
  · rwa [inner_neg_left, inner_compress he, neg_lt_neg_iff]

end Solid

/-! ### Families of connections with bounded potentials -/

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {X Y Y' : Opens E} {μ : Measure E} [μ.IsAddHaarMeasure]
  {𝒟 : Set (RoughConnection.{w} S X μ)} {c e : E}

/-- All connections of the family `𝒟` have potentials over `Y` which are bounded in the critical
norm by one constant. -/
private def HasBoundedPotentials (𝒟 : Set (RoughConnection.{w} S X μ)) (Y : Opens E) : Prop :=
  ∃ C : ℝ≥0, ∀ D ∈ 𝒟, ∃ T A, D.connection.IsPotentialOn Y T A ∧
    eLpNormW1 (finrank ℝ E) (finrank ℝ E / 2) Y A μ ≤ C

omit [μ.IsAddHaarMeasure] in
private theorem HasBoundedPotentials.mono (h : HasBoundedPotentials 𝒟 Y) (hY : Y' ≤ Y) :
    HasBoundedPotentials 𝒟 Y' :=
  let ⟨C, hC⟩ := h
  ⟨C, fun D hD => let ⟨T, A, hA, hAC⟩ := hC D hD
    ⟨T, A, hA.mono hY, (eLpNormW1_mono hY).trans hAC⟩⟩

/-- **Patching across a slab.** If there are bounded potentials over the parts `{t < b'}` and
`{a < t}` of a bounded set `Y`, where `t = ⟪e, x - c⟫` and `0 ≤ a < b'`, then there are bounded
potentials over `Y`. -/
private theorem hasBoundedPotentials_of_halfSpace (hd : 3 ≤ finrank ℝ E) (hYX : Y ≤ X)
    (hYb : IsBounded (Y : Set E)) (he : ‖e‖ = 1) (hY : IsSolidAlong c e Y) {a b' : ℝ} (ha : 0 ≤ a)
    (hab : a < b') (h₁ : HasBoundedPotentials 𝒟 (Y ⊓ halfSpace c e b'))
    (h₂ : HasBoundedPotentials 𝒟 (Y ⊓ halfSpace c (-e) (-a))) : HasBoundedPotentials 𝒟 Y := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  obtain ⟨b, hab, hb⟩ := exists_between hab
  -- Compress the coordinate `t` by a map `Φ` which is the identity for `t < b`.
  obtain ⟨Φ, hΦ, hdet, hinj, hid, hΦmaps⟩ := exists_compression hYb he hY ha hab hb
  have hp : (1 : ℝ≥0∞) ≤ finrank ℝ E / 2 := (ENNReal.one_lt_natCast_div_two_iff.2 hd).le
  obtain ⟨K, hK⟩ := exists_eLpNormW1_comp_fderiv_le (F := S.NormedLieAlgebra) (μ := μ) hp
    ENNReal.half_le_self isOpen_univ hΦ.contDiffOn hYb.isCompact_closure (subset_univ _)
    (fun x _ => hdet x) hinj.injOn
  have hcover : Y ≤ Y ⊓ halfSpace c e b ⊔ Y ⊓ halfSpace c (-e) (-a) := fun x hx => by
    rcases lt_or_ge ⟪e, x - c⟫ b with h | h
    · exact Opens.mem_sup.2 (.inl ⟨hx, h⟩)
    · refine Opens.mem_sup.2 (.inr ⟨hx, mem_halfSpace.2 ?_⟩)
      rw [inner_neg_left, neg_lt_neg_iff]
      exact hab.trans_le h
  -- All the norms in `IsPotentialOn.exists_sup` are at most `M`.
  let M : ℝ≥0 := C₁ + C₂ + K * C₁ + K * C₂
  refine ⟨4 * M + 4 * ‖lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra‖₊ * M ^ 2, fun D hD => ?_⟩
  obtain ⟨T₁, A₁, hA₁, hC₁⟩ := h₁ D hD
  obtain ⟨T₂, A₂, hA₂, hC₂⟩ := h₂ D hD
  have hV : Y ⊓ halfSpace c e b ≤ Y ⊓ halfSpace c e b' :=
    inf_le_inf_left _ fun x hx => (mem_halfSpace.1 hx).trans hb
  have hsub : ((Y ⊓ halfSpace c (-e) (-a) : Opens E) : Set E) ⊆ closure Y :=
    fun x hx => subset_closure hx.1
  have hM₁ : (C₁ : ℝ≥0∞) ≤ M := by
    exact_mod_cast (show C₁ ≤ M by simp only [M, add_assoc]; exact le_self_add)
  have hM₂ : (C₂ : ℝ≥0∞) ≤ M := by
    exact_mod_cast (show C₂ ≤ M from (le_add_self.trans le_self_add).trans le_self_add)
  have hM₃ : (K * C₁ : ℝ≥0∞) ≤ M := by
    exact_mod_cast (show K * C₁ ≤ M from le_add_self.trans le_self_add)
  have hM₄ : (K * C₂ : ℝ≥0∞) ≤ M := by
    exact_mod_cast (show K * C₂ ≤ M from le_add_self)
  obtain ⟨T, A, hA, -, -, hAM⟩ := hA₁.exists_sup hA₂ hd hV (inf_le_left.trans hYX)
    (inf_le_left.trans hYX) hΦ.contDiffOn (fun x _ => hdet x) hΦmaps
    (fun x hxV _ => hid x hxV.2) ENNReal.coe_ne_top
    (((eLpNormW1_mono hV).trans hC₁).trans hM₁) (hC₂.trans hM₂)
    (((hK hsub (fun x hx => (hΦmaps hx).1) A₁).trans (by gcongr)).trans hM₃)
    (((hK hsub (fun x hx => (hΦmaps hx).2) A₂).trans (by gcongr)).trans hM₄)
  refine ⟨T, A, hA.mono hcover, (eLpNormW1_mono hcover).trans (hAM.trans_eq ?_)⟩
  push_cast
  ring

/-- **Patching along a coordinate.** If there are bounded potentials over the part `{t < δ}` of a
bounded set `Y`, where `t = ⟪e, x - c⟫`, and over the slabs `{a < t < a + δ}` with `a ≥ 0`, then
there are bounded potentials over `Y`. -/
private theorem hasBoundedPotentials_of_slabs (hd : 3 ≤ finrank ℝ E) (hYX : Y ≤ X)
    (hYb : IsBounded (Y : Set E)) (he : ‖e‖ = 1) (hY : IsSolidAlong c e Y) {δ : ℝ} (hδ : 0 < δ)
    (h₀ : HasBoundedPotentials 𝒟 (Y ⊓ halfSpace c e δ))
    (h : ∀ a, 0 ≤ a → HasBoundedPotentials 𝒟
      (Y ⊓ halfSpace c e (a + δ) ⊓ halfSpace c (-e) (-a))) : HasBoundedPotentials 𝒟 Y := by
  have key (m : ℕ) : HasBoundedPotentials 𝒟 (Y ⊓ halfSpace c e ((m + 2) * (δ / 2))) := by
    induction m with
    | zero => convert h₀ using 3; push_cast; ring
    | succ m ih =>
      have ha : (0 : ℝ) ≤ (m + 1) * (δ / 2) := by positivity
      refine hasBoundedPotentials_of_halfSpace hd (inf_le_left.trans hYX)
        (hYb.subset inf_le_left) he (hY.inf_halfSpace he (by positivity)) ha
        (b' := (m + 2) * (δ / 2)) (by linarith) (ih.mono (inf_le_inf_right _ inf_le_left)) ?_
      convert h _ ha using 4
      push_cast
      ring
  obtain ⟨q, hq⟩ := hYb.subset_closedBall c
  obtain ⟨m, hm⟩ := exists_nat_gt (q / (δ / 2))
  refine (key m).mono fun x hx => ⟨hx, mem_halfSpace.2 ?_⟩
  calc ⟪e, x - c⟫ ≤ ‖e‖ * ‖x - c‖ := real_inner_le_norm _ _
    _ ≤ q := by rw [he, one_mul, ← dist_eq_norm]; exact hq hx
    _ < m * (δ / 2) := (div_lt_iff₀ (half_pos hδ)).1 hm
    _ ≤ (m + 2) * (δ / 2) := by gcongr; linarith

/-- **Reduction to short sets.** Let `X` be bounded and solid in an orthonormal basis. If there are
bounded potentials over every open `Y ⊆ X` on which all coordinates vary by less than `ε`, then
there are bounded potentials over `X`. -/
private theorem hasBoundedPotentials_of_short {ι : Type*} [Fintype ι] (hd : 3 ≤ finrank ℝ E)
    (hXb : IsBounded (X : Set E)) (b : OrthonormalBasis ι ℝ E)
    (hX : ∀ i, IsSolidAlong c (b i) (X : Set E)) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ Y ≤ X, (∀ i, ∀ x ∈ Y, ∀ y ∈ Y, ⟪b i, x - c⟫ - ⟪b i, y - c⟫ < ε) →
      HasBoundedPotentials 𝒟 Y) : HasBoundedPotentials 𝒟 X := by
  classical
  -- Allow more and more coordinates in which the set is long.
  have key (s : Finset ι) : ∀ Y ≤ X, (∀ i ∈ s, IsSolidAlong c (b i) (Y : Set E)) →
      (∀ i ∉ s, ∀ x ∈ Y, ∀ y ∈ Y, ⟪b i, x - c⟫ - ⟪b i, y - c⟫ < ε) →
      HasBoundedPotentials 𝒟 Y := by
    induction s using Finset.induction_on with
    | empty => exact fun Y hY _ hs => h Y hY fun i => hs i (Finset.notMem_empty i)
    | insert j s hj ih =>
      intro Y hY hsol hshort
      have hn : ‖b j‖ = 1 := b.orthonormal.norm_eq_one j
      have hn' : ‖-b j‖ = 1 := by rw [norm_neg, hn]
      have hYj := hsol j (Finset.mem_insert_self j s)
      have hYb := hXb.subset hY
      -- The part of `Y` between two hyperplanes orthogonal to `b j` at distance at most `ε`.
      have hslab {r r' : ℝ} (hr : r + r' ≤ ε) :
          HasBoundedPotentials 𝒟 (Y ⊓ halfSpace c (b j) r ⊓ halfSpace c (-b j) r') := by
        refine ih _ (inf_le_left.trans (inf_le_left.trans hY)) (fun i hi => ?_)
          fun i hi x hx y hy => ?_
        · have hij : ⟪b j, b i⟫ = 0 := b.orthonormal.inner_eq_zero fun h => hj (h ▸ hi)
          exact ((hsol i (Finset.mem_insert_of_mem hi)).inf_halfSpace_of_inner_eq_zero hij
            r).inf_halfSpace_of_inner_eq_zero (by rw [inner_neg_left, hij, neg_zero]) r'
        · rcases eq_or_ne i j with rfl | hij
          · have h₁ := mem_halfSpace.1 hx.1.2
            have h₂ := mem_halfSpace.1 hy.2
            rw [inner_neg_left] at h₂
            linarith
          · exact hshort i (by simp [hij, hi]) x hx.1.1 y hy.1.1
      have hslab' {r r' : ℝ} (hr : r + r' ≤ ε) :
          HasBoundedPotentials 𝒟 (Y ⊓ halfSpace c (-b j) r' ⊓ halfSpace c (b j) r) :=
        inf_right_comm Y _ _ ▸ hslab hr
      refine hasBoundedPotentials_of_slabs hd hY hYb hn hYj (half_pos hε) ?_ fun a _ =>
        hslab (by linarith)
      refine hasBoundedPotentials_of_slabs hd (inf_le_left.trans hY) (hYb.subset inf_le_left) hn'
        (hYj.inf_halfSpace hn (half_pos hε)).neg (half_pos hε) (hslab (by linarith)) fun a _ => ?_
      rw [neg_neg]
      exact (hslab' (r := -a) (r' := a + ε / 2) (by linarith)).mono
        (inf_le_inf_right _ (inf_le_inf_right _ inf_le_left))
  exact key Finset.univ X le_rfl (fun i _ => hX i) fun i hi => absurd (Finset.mem_univ i) hi

/-! ### The bounds -/

/-- **Global potentials with bounds, in the critical norm.** In dimension `d ≥ 3`, let `X` be a
bounded open set which, for an orthonormal basis `b` and a point `c`, contains the segment from each
of its points `x` to the projection of `x` on each hyperplane `⟪b i, x - c⟫ = 0`. Let `ℓ > 0` and
`M` be given. There is a constant `C` such that every rough connection on `X`

* whose cover has the Lebesgue number `ℓ`, that is, every `B(x, ℓ) ∩ X` with `x ∈ X` lies in some
  member of the cover,
* and whose local potentials have `‖A‖_{L^d} + ‖DA‖_{L^{d/2}} ≤ M` on the members of the cover,

has a potential over `X` with `‖A‖_{L^d(X)} + ‖DA‖_{L^{d/2}(X)} ≤ C`. -/
theorem exists_forall_isPotentialOn_eLpNormW1_le {ι : Type*} [Fintype ι] (hd : 3 ≤ finrank ℝ E)
    (hXb : IsBounded (X : Set E)) (b : OrthonormalBasis ι ℝ E) (c : E)
    (hX : ∀ x ∈ X, ∀ i, ∀ θ ∈ Icc (0 : ℝ) 1, x - (θ * ⟪b i, x - c⟫) • b i ∈ X) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ D : RoughConnection.{w} S X μ,
      (∀ x ∈ X, ∃ i, ball x ℓ ∩ X ⊆ D.bundle.cover i) →
      (∀ i, eLpNormW1 (finrank ℝ E) (finrank ℝ E / 2) (D.bundle.cover i)
        (D.connection.potential i) μ ≤ M) →
      ∃ T A, D.connection.IsPotentialOn X T A ∧
        eLpNormW1 (finrank ℝ E) (finrank ℝ E / 2) X A μ ≤ C := by
  let 𝒟 : Set (RoughConnection.{w} S X μ) := {D |
    (∀ x ∈ X, ∃ i, ball x ℓ ∩ X ⊆ D.bundle.cover i) ∧
    ∀ i, eLpNormW1 (finrank ℝ E) (finrank ℝ E / 2) (D.bundle.cover i)
      (D.connection.potential i) μ ≤ M}
  suffices h : HasBoundedPotentials 𝒟 X by
    obtain ⟨C, hC⟩ := h
    exact ⟨C, fun D h₁ h₂ => hC D ⟨h₁, h₂⟩⟩
  have hε : 0 < ℓ / (Fintype.card ι + 1) := by positivity
  refine hasBoundedPotentials_of_short hd hXb b (fun i x hx => hX x hx i) hε fun Y hY hs =>
    ⟨M, fun D hD => ?_⟩
  rcases (Y : Set E).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [Opens.coe_eq_empty.1 he]
    refine ⟨0, 0, D.connection.isPotentialOn_bot 0 0, ?_⟩
    rw [(hasWeakFDerivOn_zero (F := E →L[ℝ] S.NormedLieAlgebra)).eLpNormW1_eq]
    simp
  · obtain ⟨i, hi⟩ := hD.1 x (hY hx)
    have hYi : Y ≤ D.bundle.cover i := fun y hy => hi ⟨?_, hY hy⟩
    · exact ⟨_, _, (D.connection.isPotentialOn_transition i).mono hYi,
        (eLpNormW1_mono hYi).trans (hD.2 i)⟩
    · -- All coordinates of `y - x` are less than `ℓ / (d + 1)`.
      rw [mem_ball, dist_eq_norm, ← b.sum_repr (y - x)]
      calc ‖∑ i, b.repr (y - x) i • b i‖ ≤ ∑ i : ι, ℓ / (Fintype.card ι + 1) := by
            refine norm_sum_le_of_le _ fun k _ => ?_
            rw [norm_smul, b.orthonormal.norm_eq_one, mul_one, b.repr_apply_apply, Real.norm_eq_abs,
              ← sub_sub_sub_cancel_right y x c, inner_sub_right]
            exact (abs_sub_lt_iff.2 ⟨hs k y hy x hx, hs k x hx y hy⟩).le
        _ = Fintype.card ι * (ℓ / (Fintype.card ι + 1)) := by simp
        _ < ℓ := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            linarith

/-- The trace on `B(c, R)` of a unit ball centred in `B(c, R)` contains a ball whose radius depends
only on `R`. -/
private theorem exists_ball_subset_ball_inter_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c z : E} {R : ℝ} (hz : z ∈ ball c R) :
    ∃ y, ball y (min 1 R / 2) ⊆ ball z 1 ∩ ball c R := by
  have hR : 0 < R := pos_of_mem_ball hz
  set r := min 1 R / 2 with hr
  have hr₀ : 0 < r := by positivity
  have h₁ : 2 * r ≤ 1 := by rw [hr]; linarith [min_le_left 1 R]
  have h₂ : 2 * r ≤ R := by rw [hr]; linarith [min_le_right 1 R]
  have hz' : ‖z - c‖ ≤ R := by rw [← dist_eq_norm]; exact (mem_ball.1 hz).le
  have hrR : r / R ≤ 1 := (div_le_one hR).2 (by linarith)
  have hrR₀ : 0 ≤ r / R := by positivity
  -- Move `z` towards `c`.
  refine ⟨z - (r / R) • (z - c), subset_inter (ball_subset_ball' ?_) (ball_subset_ball' ?_)⟩
  · have : dist (z - (r / R) • (z - c)) z ≤ r := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hrR₀]
      calc r / R * ‖z - c‖ ≤ r / R * R := by gcongr
        _ = r := div_mul_cancel₀ _ hR.ne'
    linarith
  · have : dist (z - (r / R) • (z - c)) c ≤ R - r := by
      have h : z - (r / R) • (z - c) - c = (1 - r / R) • (z - c) := by
        rw [sub_smul, one_smul]; abel
      rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hrR)]
      calc (1 - r / R) * ‖z - c‖ ≤ (1 - r / R) * R := by
            gcongr
        _ = R - r := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hR.ne']
    linarith

/-- **Global potentials with bounds, in `W^{1,d/2}` on a ball.** In dimension `d ≥ 3`, let `R`,
`ℓ > 0` and `M` be given. There is a constant `C`, depending also on the structure group, such that
every rough connection on the ball `B(c, R)`

* whose cover consists of the traces `B(z, 1) ∩ B(c, R)` of unit balls with centres `z ∈ B(c, R)`,
* such that every `B(x, ℓ) ∩ B(c, R)` with `x ∈ B(c, R)` lies in some member of the cover,
* and whose local potentials have `W^{1,d/2}` norms at most `M` on the members of the cover,

is equivalent to the connection of a global potential whose `W^{1,d/2}` norm on `B(c, R)` is at most
`C`. There is no bound on the number of members of the cover. The norm
`‖A‖_{L^{d/2}} + ‖DA‖_{L^{d/2}}` is `TauCeti.eLpNormW1 (d/2) (d/2)`. -/
theorem exists_forall_isEquivalent_ofPotential_le (hd : 3 ≤ finrank ℝ E) (c : E) (R : ℝ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ D : RoughConnection.{w} S ⟨ball c R, isOpen_ball⟩ μ,
      (∀ i, ∃ z ∈ ball c R, (D.bundle.cover i : Set E) = ball z 1 ∩ ball c R) →
      (∀ x ∈ ball c R, ∃ i, ball x ℓ ∩ ball c R ⊆ D.bundle.cover i) →
      (∀ i, eLpNormW1 (finrank ℝ E / 2) (finrank ℝ E / 2) (D.bundle.cover i)
        (D.connection.potential i) μ ≤ M) →
      ∃ (A : E → E →L[ℝ] S.NormedLieAlgebra)
        (hA : S.IsRoughPotential ⟨ball c R, isOpen_ball⟩ A μ),
        D.IsEquivalent (ofPotential.{w₁} hA) ∧
          eLpNormW1 (finrank ℝ E / 2) (finrank ℝ E / 2) ⟨ball c R, isOpen_ball⟩ A μ ≤ C := by
  have hp : (1 : ℝ≥0∞) ≤ finrank ℝ E / 2 := (ENNReal.one_lt_natCast_div_two_iff.2 hd).le
  have hexp : (finrank ℝ E : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = (finrank ℝ E / 2 : ℝ≥0∞)⁻¹ := by
    have := ENNReal.HolderTriple.div_two (finrank ℝ E)
    exact ENNReal.HolderTriple.inv_add_inv_eq_inv _ _ _
  -- The Sobolev inequality, with one constant for all members of the cover.
  obtain ⟨m, hm, hmle⟩ : ∃ m : ℝ, 0 < m ∧ (0 < R → m ≤ μ.real (ball (0 : E) (min 1 R / 2))) := by
    rcases lt_or_ge 0 R with hR | hR
    · exact ⟨_, measureReal_ball_pos μ 0 (by positivity), fun _ => le_rfl⟩
    · exact ⟨1, one_pos, fun h => absurd h hR.not_gt⟩
  obtain ⟨K, hK⟩ := exists_eLpNormW1_le_mul_eLpNormW1_of_convex (F := E →L[ℝ] S.NormedLieAlgebra)
    (μ := μ) hp (ENNReal.natCast_ne_top _) hexp hm 2
  obtain ⟨C, hC⟩ := exists_forall_isPotentialOn_eLpNormW1_le.{w} (S := S) (μ := μ)
    (X := ⟨ball c R, isOpen_ball⟩) hd isBounded_ball (stdOrthonormalBasis ℝ E) c
    (fun x hx i => isSolidAlong_ball ((stdOrthonormalBasis ℝ E).orthonormal.norm_eq_one i) R x hx)
    hℓ (K * M)
  let C' : ℝ≥0∞ := (μ (ball c R) ^
    (1 / (finrank ℝ E / 2 : ℝ≥0∞).toReal - 1 / (finrank ℝ E : ℝ≥0∞).toReal) + 1) * C
  have hC' : C' ≠ ∞ := by
    have h : (0 : ℝ) ≤ 1 / (finrank ℝ E / 2 : ℝ≥0∞).toReal - 1 / (finrank ℝ E : ℝ≥0∞).toReal := by
      have : (0 : ℝ) < finrank ℝ E := by exact_mod_cast (by omega : 0 < finrank ℝ E)
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, one_div_div, ← sub_div]
      norm_num
    have := ENNReal.rpow_ne_top_of_nonneg h (measure_ball_lt_top (μ := μ) (x := c) (r := R)).ne
    simp only [C']
    finiteness
  refine ⟨C'.toNNReal, fun D hcov hleb hM => ?_⟩
  obtain ⟨T, A, hA, hAC⟩ := hC D hleb fun i => by
    obtain ⟨z, hz, hzi⟩ := hcov i
    obtain ⟨y, hy⟩ := exists_ball_subset_ball_inter_ball hz
    have hdiam : diam (ball z 1 ∩ ball c R) ≤ 2 :=
      (diam_mono inter_subset_left isBounded_ball).trans ((diam_ball zero_le_one).trans_eq
        (mul_one 2))
    rw [ENNReal.coe_mul]
    refine (hK (hzi ▸ (convex_ball z 1).inter (convex_ball c R))
      (hzi ▸ isBounded_ball.subset inter_subset_left) (hzi ▸ hdiam) ?_ _).trans
      (by gcongr; exact hM i)
    refine (hmle (pos_of_mem_ball hz)).trans ?_
    rw [← Measure.addHaar_real_ball_center μ y, hzi]
    exact measureReal_mono hy (isBounded_ball.subset inter_subset_left).measure_lt_top.ne
  refine ⟨A, hA.isRoughPotential hd le_rfl,
    (isEquivalent_ofPotential_iff_isPotentialOn _ hd).2 ⟨T, hA⟩, ?_⟩
  rw [ENNReal.coe_toNNReal hC']
  exact (eLpNormW1_le_mul_of_exponent_le ENNReal.half_le_self).trans (mul_le_mul' le_rfl hAC)

/-- **Covers by balls of radius `1/2`.** If the balls `B(z_i, 1/2)` cover `B(c, R)`, then the unit
balls `B(z_i, 1)` have the Lebesgue number `1/2` required in
`TauCeti.CompactMatrixStructureGroup.RoughConnection.exists_forall_isEquivalent_ofPotential_le`. -/
theorem exists_forall_isEquivalent_ofPotential_le_of_half_ball (hd : 3 ≤ finrank ℝ E) (c : E)
    (R : ℝ) (M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (D : RoughConnection.{w} S ⟨ball c R, isOpen_ball⟩ μ) (z : D.bundle.ι → E),
      (∀ i, z i ∈ ball c R) → (∀ i, (D.bundle.cover i : Set E) = ball (z i) 1 ∩ ball c R) →
      ball c R ⊆ ⋃ i, ball (z i) (1 / 2) →
      (∀ i, eLpNormW1 (finrank ℝ E / 2) (finrank ℝ E / 2) (D.bundle.cover i)
        (D.connection.potential i) μ ≤ M) →
      ∃ (A : E → E →L[ℝ] S.NormedLieAlgebra)
        (hA : S.IsRoughPotential ⟨ball c R, isOpen_ball⟩ A μ),
        D.IsEquivalent (ofPotential.{w₁} hA) ∧
          eLpNormW1 (finrank ℝ E / 2) (finrank ℝ E / 2) ⟨ball c R, isOpen_ball⟩ A μ ≤ C := by
  obtain ⟨C, hC⟩ := exists_forall_isEquivalent_ofPotential_le.{w, w₁} (S := S) (μ := μ) hd c R
    (ℓ := 1 / 2) (by norm_num) M
  refine ⟨C, fun D z hz hcov hhalf hM => hC D (fun i => ⟨z i, hz i, hcov i⟩) (fun x hx => ?_) hM⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hhalf hx)
  refine ⟨i, (hcov i).symm ▸ inter_subset_inter_left _ (ball_subset_ball' ?_)⟩
  linarith [mem_ball.1 hi]

end TauCeti.CompactMatrixStructureGroup.RoughConnection
