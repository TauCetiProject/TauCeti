/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.MeasureTheory.Group.FundamentalDomain
public import TauCeti.LinearAlgebra.Matrix.BilinearForm

import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import TauCeti.Algebra.Module.ZLattice.BilinFormDual
import TauCeti.Analysis.InnerProductSpace.Gram.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# The covolume of a lattice in an inner product space

In a finite-dimensional real inner product space, equipped with the volume measure of its inner
product, the square of the covolume of a `ℤ`-lattice is the determinant of the Gram matrix of any
of its `ℤ`-bases. This is the metric form of `ZLattice.covolume_eq_det`, which computes the
covolume in the coordinate space `ι → ℝ` as the absolute determinant of a basis.

The Gram determinant is computed from inner products alone, so this identity expresses the
covolume, a measure-theoretic invariant of the lattice, through the metric data of any of its
bases. In particular the covolume does not depend on a choice of coordinates, and two lattices
with the same Gram matrix in some bases have the same covolume.

The covolume of the dual lattice `L^∨ = ZLattice.dual L` is the inverse of the covolume of `L`
(`ZLattice.covolume_dual`). This is the inner-product case, in an orthonormal basis, of the
covolume formula `LinearMap.BilinForm.covolume_dualSubmodule_mul_covolume` for a general
bilinear form. The same holds in lower rank: a discrete subgroup `L` is a full lattice
in its real span `W`, and `L^∨ ∩ W`, its dual inside `W`, has the reciprocal covolume for the volume
of `W` (`ZLattice.covolume_comap_dual_span`).

Independently of any inner product, pulling a full lattice back along a continuous linear
automorphism `A` of a finite-dimensional real normed space divides its covolume by `|det A|`, for
every Haar measure (`ZLattice.covolume_comap_continuousLinearEquiv`). Since Mathlib writes the
image `A L` as the pullback `ZLattice.comap ℝ L A⁻¹`, this says `covolume (A L) = |det A| *
covolume L`. Likewise, the image of a set `s` under the coordinates of any `ℤ`-basis of `L` has
Lebesgue measure `μ s / covolume L μ` for every Haar measure `μ`
(`ZLattice.volume_image_eq_measure_div_covolume`): the coordinates carry `μ` to `covolume L μ` times
Lebesgue measure. This reduces volume estimates for `L` to estimates for `ℤⁿ ⊆ ℝⁿ`.

The covolume of a full sublattice `L₁ ≤ L₂` is `[L₂ : L₁] * covolume L₂`, for every Haar measure
(`ZLattice.covolume_eq_relIndex_mul_covolume`).

The covolume is antitone in the lattice: a full sublattice has covolume at least that of the
ambient lattice, for every Haar measure (`ZLattice.covolume_le_covolume_of_le`). Applied to the
`ℤ`-span of a real basis `b` made of lattice vectors, this bounds the covolume of a full lattice by
the volume of the parallelepiped of `b`; in an inner product space that volume is `|det_o b|` for
any orthonormal basis `o` (`ZLattice.covolume_le_abs_det`). This is the covolume bound in the lower
half of Minkowski's second theorem, where `b` attains the successive minima but need not be a
`ℤ`-basis.

Mathlib's asymptotic lattice-point count `ZLattice.covolume.tendsto_card_le_div''`, applied to the
dilates of the unit ball, shows that a full lattice in a real normed space of dimension `n` has
`O(R^n)` points in the ball of radius `R` (`ZLattice.ncard_closedBall_inter_isBigO`).

## Main results

* `ZLattice.covolume_nonneg`: the covolume of any `ℤ`-submodule is nonnegative.
* `ZLattice.covolume_sq_eq_det_gram`: `covolume L ^ 2` is the determinant of the Gram matrix of
  any `ℤ`-basis of `L`.
* `ZLattice.covolume_span_sq_eq_det_gram`: in particular `covolume (span ℤ (range b)) ^ 2` is the
  Gram determinant of the basis `b` of the ambient space.
* `ZLattice.covolume_dual`: `covolume L^∨ = (covolume L)⁻¹`.
* `ZLattice.covolume_comap_dual_span`: for a discrete subgroup `L` with real span `W`, the
  covolumes of `L^∨ ∩ W` and `L` in `W` are reciprocal.
* `ZLattice.covolume_comap_continuousLinearEquiv`: the covolume of the pullback of `L` along a
  continuous linear automorphism `A` is `|det A|⁻¹ * covolume L`.
* `ZLattice.volume_image_eq_measure_div_covolume`: the image of `s` under the coordinates of a
  `ℤ`-basis of `L` has Lebesgue measure `μ s / covolume L μ`.
* `ZLattice.covolume_eq_relIndex_mul_covolume`: a full sublattice `L₁ ≤ L₂` has
  `covolume L₁ μ = [L₂ : L₁] * covolume L₂ μ`.
* `ZLattice.covolume_le_covolume_of_le`: a full sublattice `L₁ ≤ L₂` has
  `covolume L₂ μ ≤ covolume L₁ μ`.
* `ZLattice.covolume_le_abs_det_mul_measureReal`: a real basis `b` of lattice vectors has
  `covolume L μ ≤ |det_{b₀} b| * μ.real (fundamentalDomain b₀)` for any Haar measure `μ` and any
  real basis `b₀`.
* `ZLattice.covolume_le_abs_det`: a real basis `b` of lattice vectors has `covolume L ≤ |det_o b|`
  for any orthonormal basis `o`.
* `ZLattice.ncard_closedBall_inter_isBigO`: a full lattice has `O(R^n)` points in the ball of
  radius `R`.
* `Submodule.instVAddInvariantMeasure`: translation by a `ℤ`-submodule preserves any
  left-invariant measure.

## References

* J.-H. Evertse, *Geometry of Numbers*, §2.3, lower-bound proof of Theorem 2.9,
  printed p.27: <https://pub.math.leidenuniv.nl/~evertsejh/dio19-2.pdf>. This is the source of
  `ZLattice.covolume_le_covolume_of_le` and `ZLattice.covolume_le_abs_det`.
-/

public section

open Asymptotics Filter Metric Module MeasureTheory Submodule
open LinearMap (BilinForm)

namespace TauCeti

/-- Translation by vectors in a `ℤ`-submodule preserves any left-invariant measure. -/
instance _root_.Submodule.instVAddInvariantMeasure {E : Type*} [AddCommGroup E] [Module ℤ E]
    [MeasurableSpace E] [MeasurableConstVAdd E E] (L : Submodule ℤ E) (μ : Measure E)
    [μ.IsAddLeftInvariant] :
    VAddInvariantMeasure L E μ :=
  inferInstanceAs (VAddInvariantMeasure L.toAddSubmonoid E μ)

/-- The covolume of a `ℤ`-submodule is nonnegative, with no finite-dimensionality or lattice
hypotheses. -/
@[simp]
theorem _root_.ZLattice.covolume_nonneg {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (L : Submodule ℤ E) (μ : Measure E := by volume_tac) : 0 ≤ ZLattice.covolume L μ :=
  ENNReal.toReal_nonneg

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pulling a full lattice back along a continuous linear automorphism `A` divides its covolume
by `|det A|`, for any Haar measure. Read through images, `covolume (A L) = |det A| * covolume L`.
Mathlib's `ZLattice.covolume_comap` is the measure-preserving case. -/
theorem _root_.ZLattice.covolume_comap_continuousLinearEquiv (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (A : E ≃L[ℝ] E) (μ : Measure E := by volume_tac)
    [μ.IsAddHaarMeasure] :
    ZLattice.covolume (ZLattice.comap ℝ L A.toLinearMap) μ =
      |A.toLinearMap.det|⁻¹ * ZLattice.covolume L μ := by
  let b := Free.chooseBasis ℤ L
  -- The fundamental domain of the pulled-back basis is the image of that of `b` under `A⁻¹`.
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ μ
      (ZLattice.isAddFundamentalDomain b μ),
    ZLattice.covolume_eq_measure_fundamentalDomain _ μ
      (ZLattice.isAddFundamentalDomain (b.ofZLatticeComap ℝ L A.toLinearEquiv) μ),
    Basis.ofZLatticeBasis_comap, ← ZSpan.map_fundamentalDomain, measureReal_def, measureReal_def]
  simp only [ContinuousLinearEquiv.coe_toLinearEquiv, Measure.addHaar_image_continuousLinearEquiv,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.det_coe_symm, abs_inv]

/-- The coordinates of a `ℤ`-basis `b` of a full lattice `L` carry any Haar measure `μ` to
`covolume L μ` times Lebesgue measure on `ι → ℝ`: the image of any set `s` has volume
`μ s / covolume L μ`. This is Mathlib's `ZLattice.volume_image_eq_volume_div_covolume'` for an
arbitrary Haar measure on a normed space and an arbitrary set. -/
theorem _root_.ZLattice.volume_image_eq_measure_div_covolume (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {ι : Type*} [Fintype ι] (b : Basis ι ℤ L)
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] (s : Set E) :
    volume ((b.ofZLatticeBasis ℝ).equivFun '' s) =
      μ s / ENNReal.ofReal (ZLattice.covolume L μ) := by
  -- The coordinates carry `μ` to Lebesgue measure scaled by the covolume, which is the measure of
  -- the fundamental domain.
  have hfin := (ZSpan.fundamentalDomain_isBounded (b.ofZLatticeBasis ℝ)).measure_lt_top (μ := μ)
  rw [(b.ofZLatticeBasis ℝ).addHaar_eq_measure_fundamentalDomain_mul_volume_image μ s,
    ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b μ),
    measureReal_def, ENNReal.ofReal_toReal hfin.ne, mul_comm,
    ENNReal.mul_div_cancel_right (ZSpan.measure_fundamentalDomain_ne_zero _) hfin.ne]

/-- **The covolume of a sublattice is the index times the covolume of the lattice**, for any Haar
measure. This is Mathlib's `ZLattice.covolume_div_covolume_eq_relIndex'` without an inner product
and for an arbitrary Haar measure. -/
theorem _root_.ZLattice.covolume_eq_relIndex_mul_covolume {L₁ L₂ : Submodule ℤ E}
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ ≤ L₂)
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] :
    ZLattice.covolume L₁ μ =
      L₁.toAddSubgroup.relIndex L₂.toAddSubgroup * ZLattice.covolume L₂ μ := by
  classical
  let b₂ := Free.chooseBasis ℤ L₂
  let b₁ : Basis (Free.ChooseBasisIndex ℤ L₂) ℤ L₁ := (Free.chooseBasis ℤ L₁).reindex <|
    Fintype.equivOfCardEq <| by
      rw [← finrank_eq_card_chooseBasisIndex, ← finrank_eq_card_chooseBasisIndex,
        ZLattice.rank ℝ L₁, ZLattice.rank ℝ L₂]
  -- Both covolumes are determinants relative to the real basis given by `b₂`.
  have h₂ : ((↑) ∘ b₂ : _ → E) = b₂.ofZLatticeBasis ℝ L₂ := by
    ext i
    simp
  let v (j : Free.ChooseBasisIndex ℤ L₂) : L₂ := ⟨b₁ j, h (SetLike.coe_mem _)⟩
  have hv : (b₂.ofZLatticeBasis ℝ L₂).det ((↑) ∘ b₁) = ((b₂.det v : ℤ) : ℝ) := by
    rw [Basis.det_apply, Basis.det_apply, Int.cast_det]
    congr 1
    ext i j
    rw [Matrix.map_apply, Basis.toMatrix_apply, Basis.toMatrix_apply]
    exact b₂.ofZLatticeBasis_repr_apply ℝ L₂ (v j) i
  have hi : L₁.toAddSubgroup.relIndex L₂.toAddSubgroup = (b₂.det v).natAbs :=
    AddSubgroup.relIndex_eq_natAbs_det L₁.toAddSubgroup L₂.toAddSubgroup h b₁ b₂
  rw [ZLattice.covolume_eq_det_mul_measureReal L₁ μ b₁ (b₂.ofZLatticeBasis ℝ L₂),
    ZLattice.covolume_eq_det_mul_measureReal L₂ μ b₂ (b₂.ofZLatticeBasis ℝ L₂), h₂,
    Basis.det_self, abs_one, one_mul, hi, hv, Nat.cast_natAbs, Int.cast_abs]

/-- **The covolume is antitone in the lattice.** If a full lattice `L₁` is contained in a discrete
`ℤ`-submodule `L₂`, then `covolume L₂ μ ≤ covolume L₁ μ` for any Haar measure `μ`. The submodule
`L₂` is then full as well. -/
theorem _root_.ZLattice.covolume_le_covolume_of_le {L₁ L₂ : Submodule ℤ E} [DiscreteTopology L₁]
    [IsZLattice ℝ L₁] [DiscreteTopology L₂] (h : L₁ ≤ L₂) (μ : Measure E := by volume_tac)
    [μ.IsAddHaarMeasure] :
    ZLattice.covolume L₂ μ ≤ ZLattice.covolume L₁ μ := by
  have : IsZLattice ℝ L₂ :=
    ⟨eq_top_iff.2 (IsZLattice.span_top (K := ℝ) (L := L₁) ▸ span_mono h)⟩
  -- A fundamental parallelepiped of `L₂` is disjoint from its translates by the nonzero vectors
  -- of `L₁`, so it is no larger than a fundamental domain of `L₁`.
  let b₂ := (Free.chooseBasis ℤ L₂).ofZLatticeBasis ℝ L₂
  have h₁ := ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L₁) μ
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L₁ μ h₁,
    ZLattice.covolume_eq_measure_fundamentalDomain L₂ μ
      (ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L₂) μ), measureReal_def,
    measureReal_def]
  refine ENNReal.toReal_mono (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne ?_
  have : MeasurableVAdd L₁ E := (inferInstance : MeasurableVAdd L₁.toAddSubgroup E)
  refine h₁.measure_le_of_aedisjoint_vadd
    (ZSpan.fundamentalDomain_measurableSet b₂).nullMeasurableSet
    fun g hg ↦ Disjoint.aedisjoint <| Set.disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ hgx
  -- Both `0` and `g`, viewed in the `ℤ`-span of `b₂`, translate `x` into the parallelepiped.
  have hg₂ : (g : E) ∈ span ℤ (Set.range b₂) := by
    rw [Basis.ofZLatticeBasis_span]
    exact h g.property
  have hx₀ : (0 : span ℤ (Set.range b₂)) +ᵥ x ∈ ZSpan.fundamentalDomain b₂ := by
    rwa [zero_vadd]
  have hg₀ := (ZSpan.exist_unique_vadd_mem_fundamentalDomain b₂ x).unique
    (y₁ := ⟨g, hg₂⟩) hgx hx₀
  exact hg (Subtype.ext (congrArg Subtype.val hg₀ :))

omit [FiniteDimensional ℝ E] in
/-- If a finite real basis `b` of `E` consists of vectors of a discrete `ℤ`-submodule `L`, then the
covolume of `L` is at most `|det_{b₀} b|` times the measure of the fundamental parallelepiped of
any real basis `b₀`, for any Haar measure. The right side is the covolume of the full sublattice
spanned by `b`, as in `ZLattice.covolume_eq_det_mul_measureReal`. The finite basis `b` already
forces `E` to be finite-dimensional. -/
theorem _root_.ZLattice.covolume_le_abs_det_mul_measureReal (L : Submodule ℤ E)
    [DiscreteTopology L] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (hb : ∀ i, b i ∈ L) (b₀ : Basis ι ℝ E) (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] :
    ZLattice.covolume L μ ≤ |b₀.det b| * μ.real (ZSpan.fundamentalDomain b₀) := by
  have := Module.Finite.of_basis b
  calc ZLattice.covolume L μ ≤ ZLattice.covolume (span ℤ (Set.range b)) μ :=
        ZLattice.covolume_le_covolume_of_le (span_le.2 (Set.range_subset_iff.2 hb)) μ
    _ = |b₀.det b| * μ.real (ZSpan.fundamentalDomain b₀) := by
      rw [ZLattice.covolume_eq_measure_fundamentalDomain _ μ (ZSpan.isAddFundamentalDomain b μ),
        ZSpan.measureReal_fundamentalDomain b μ b₀]

end NormedSpace

section Growth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A full lattice in a real normed space of dimension `n` has `O(R^n)` points in the closed ball
of radius `R` about the origin, as `R → ∞`. -/
theorem _root_.ZLattice.ncard_closedBall_inter_isBigO (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    (fun R : ℝ ↦ ((closedBall (0 : E) R ∩ L).ncard : ℝ)) =O[atTop]
      fun R ↦ R ^ finrank ℝ E := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine IsBigO.of_bound 1 (Eventually.of_forall fun R ↦ ?_)
    simp only [finrank_zero_of_subsingleton, pow_zero, norm_one, mul_one, Real.norm_natCast]
    exact_mod_cast Set.ncard_le_one_of_subsingleton _
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set n := finrank ℝ E
  have hn : n ≠ 0 := finrank_pos.ne'
  -- The sublevel sets of `x ↦ ‖x‖ ^ n` are the closed balls.
  have hball : ∀ R, 0 ≤ R → {x : E | ‖x‖ ^ n ≤ R ^ n} = closedBall 0 R := by
    intro R hR
    ext x
    simp [pow_le_pow_iff_left₀ (norm_nonneg x) hR hn]
  have h1 : {x : E | x ∈ Set.univ ∧ ‖x‖ ^ n ≤ 1} = closedBall 0 1 := by
    simpa using hball 1 zero_le_one
  -- Mathlib's asymptotic count of lattice points in the dilates of the unit ball, in the
  -- coordinates of a `ℤ`-basis `b` of `L`.
  let b := Free.chooseBasis ℤ L
  have : Nonempty (Free.ChooseBasisIndex ℤ L) := by
    have : Nontrivial L := Submodule.nontrivial_iff_ne_bot.2 (IsZLattice.ne_bot ℝ L)
    infer_instance
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ L) = n := by
    rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L]
  -- The image of the unit ball in the coordinates of `b` is convex, so its frontier is null.
  have hnull :
      volume (frontier ((b.ofZLatticeBasis ℝ L).equivFun '' closedBall (0 : E) 1)) = 0 :=
    ((convex_closedBall (0 : E) 1).linear_image
      (b.ofZLatticeBasis ℝ L).equivFun.toLinearMap).addHaar_frontier volume
  have key := ZLattice.covolume.tendsto_card_le_div'' b (X := Set.univ) (F := fun x ↦ ‖x‖ ^ n)
    (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun x r hr ↦ by rw [hcard, norm_smul, Real.norm_of_nonneg hr, mul_pow])
    (h1 ▸ isBounded_closedBall) (h1 ▸ measurableSet_closedBall) (h1 ▸ hnull)
  have hO : (fun c : ℝ ↦ (Nat.card ({x : E | x ∈ Set.univ ∧ ‖x‖ ^ n ≤ c} ∩ L : Set E) : ℝ))
      =O[atTop] fun c ↦ c :=
    isBigO_of_div_tendsto_nhds ((eventually_gt_atTop 0).mono fun c hc h0 ↦ absurd h0 hc.ne') _ key
  refine (hO.comp_tendsto (tendsto_pow_atTop hn)).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 0] with R hR
  simp only [Function.comp_apply, Nat.card_coe_set_eq, Set.mem_univ, true_and, hball R hR]

end Growth

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The fundamental parallelepiped of an orthonormal basis has volume `1`. -/
@[simp]
theorem _root_.OrthonormalBasis.volume_fundamentalDomain {ι : Type*} [Fintype ι]
    (o : OrthonormalBasis ι ℝ E) : volume (ZSpan.fundamentalDomain o.toBasis) = 1 := by
  rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume),
    OrthonormalBasis.coe_toBasis, o.volume_parallelepiped]

/-- The fundamental parallelepiped of an orthonormal basis has real volume `1`. -/
@[simp]
theorem _root_.OrthonormalBasis.volume_real_fundamentalDomain {ι : Type*} [Fintype ι]
    (o : OrthonormalBasis ι ℝ E) : volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
  simp [measureReal_def]

/-- The square of the covolume of a lattice in a finite-dimensional real inner product space is
the determinant of the Gram matrix of any `ℤ`-basis of the lattice. -/
theorem _root_.ZLattice.covolume_sq_eq_det_gram (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L) :
    ZLattice.covolume L ^ 2 = (Matrix.gram ℝ fun i ↦ (b i : E)).det := by
  have hcard : finrank ℝ E = Fintype.card ι := by
    rw [← ZLattice.rank ℝ L, finrank_eq_card_basis b]
  let o : OrthonormalBasis ι ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (Fintype.equivFinOfCardEq hcard.symm).symm
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume b o.toBasis,
    o.volume_real_fundamentalDomain, mul_one, o.det_gram_eq_norm_det_sq]
  simp [Function.comp_def]

/-- The square of the covolume of the `ℤ`-span of a basis of a finite-dimensional real inner
product space is the determinant of the Gram matrix of the basis. -/
theorem _root_.ZLattice.covolume_span_sq_eq_det_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) : ZLattice.covolume (span ℤ (Set.range b)) ^ 2 = (Matrix.gram ℝ b).det := by
  rw [ZLattice.covolume_sq_eq_det_gram _ (b.restrictScalars ℤ)]
  simp only [Basis.restrictScalars_apply]

/-- The covolume of the dual of a full lattice is the inverse of the covolume of the lattice. -/
@[simp]
theorem _root_.ZLattice.covolume_dual (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume (ZLattice.dual L) = (ZLattice.covolume L)⁻¹ := by
  classical
  -- The covolume of `L^∨ = L^⊥` for the inner product, computed in an orthonormal basis: its
  -- fundamental domain has volume one and the Gram matrix of the inner product in it is `1`.
  let o := stdOrthonormalBasis ℝ E
  have h := BilinForm.covolume_dualSubmodule_mul_covolume (innerₗ E) nondegenerate_inner L volume
    o.toBasis
  rw [o.volume_real_fundamentalDomain, BilinForm.toMatrix_innerₗ_orthonormalBasis, Matrix.det_one,
    abs_one, one_pow, div_one, ← ZLattice.dual_def] at h
  exact eq_inv_of_mul_eq_one_left h

/-- **The reciprocal dual covolume in lower rank.** A discrete subgroup `L` is a full lattice in
its real span `W`, and the ambient dual `L^∨` meets `W` in the dual of `L` taken inside `W`. The
covolumes of `L` and of `L^∨ ∩ W`, both for the volume of `W`, are reciprocal. -/
@[simp]
theorem _root_.ZLattice.covolume_comap_dual_span (L : Submodule ℤ E) [DiscreteTopology L] :
    ZLattice.covolume (ZLattice.comap ℝ (ZLattice.dual L) (span ℝ (L : Set E)).subtype) =
      (ZLattice.covolume (ZLattice.comap ℝ L (span ℝ (L : Set E)).subtype))⁻¹ := by
  convert ZLattice.covolume_dual (ZLattice.comap ℝ L (span ℝ (L : Set E)).subtype) using 2
  exact (ZLattice.dual_comap_subtype_of_le _ subset_span).symm

/-- **The covolume is at most the volume of any lattice parallelepiped.** If a real basis `b` of
`E` consists of vectors of a discrete `ℤ`-submodule `L`, then `covolume L ≤ |det_o b|` for any
orthonormal basis `o`, the covolume being taken for the volume of the inner product. -/
theorem _root_.ZLattice.covolume_le_abs_det (L : Submodule ℤ E) [DiscreteTopology L] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E) (hb : ∀ i, b i ∈ L)
    (o : OrthonormalBasis ι ℝ E) :
    ZLattice.covolume L ≤ |o.toBasis.det b| := by
  simpa using ZLattice.covolume_le_abs_det_mul_measureReal L b hb o.toBasis volume

end InnerProductSpace

end TauCeti
