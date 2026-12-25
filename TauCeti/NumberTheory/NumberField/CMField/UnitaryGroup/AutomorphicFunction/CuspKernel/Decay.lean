/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.MeanZero
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.CuspKernel.Oscillation
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.CuspKernel.Radical
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FiniteDimensional
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Growth
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.KernelBound
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.CuspCovering
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Radical
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.RationalRadical
import TauCeti.Data.Real.Supremum
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.MeasurableConvolution
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete

/-!
# Decay of the forms of a cusp kernel

Let `E` be a CM field, `V` a framed hermitian space over `E` of signature `s` with Gram matrix `J`,
and `e` a cusp kernel on the archimedean adelic unitary group `G_∞(s)`. A form of type `e` is a
bounded automorphic function `F` with `R(e) F = F`. This file shows that such forms decay at the
cusps, faster than every power of the height, and so make up a finite-dimensional space at each
level (AdelicUnitaryGroupsAndAlgebraicModularForms §5.4 (d), (e)). As a consequence, `R(e)F` is a
form of type `e` for every automorphic `F`, bounded or not, along which `e` is integrable (5.4 (f)).

The proof runs through a cusp: an adelic matrix `a` whose infinite components have totally
isotropic columns, with its adelic unipotent radical `N = adelicUnipotentRadical s a`. A function
fixed by `R(e)` is orthogonal to the functions invariant under the real points of `N`
(`IsIdempotentKernel.integral_mul_comp_mul_left_eq_zero_of_unipotentRadical`), so its mean along
`N` vanishes, and it is bounded by its oscillation along `N`. If `N` is covered by a discrete
subgroup `Λ` up to the box `levelBox s δ J`, the oscillation of `F` on that box is small: at most
half of any bound of `F`, which halving improves to `(δ / δ₀) ^ j` times it. The covering of
`Unipotent/CuspCovering.lean` gives, at every point of large height, such a cusp with `δ ^ n`
proportional to the inverse height.

## Main results

* `TauCeti.IsIdempotentKernel.integral_mul_eq_zero_of_adelicUnipotentRadical`: an idempotent
  kernel kills the functions on `G_∞(s)` invariant under the real points of `N`.
* `TauCeti.IsIdempotentKernel.norm_le_of_forall_dist_le_of_adelicUnipotentRadical`: a function
  fixed by an idempotent kernel and left invariant under `Λ` is bounded on the infinite part by its
  oscillation along `N`.
* `TauCeti.adelicUnitaryGroup.isCompact_levelBox`: the box `levelBox s δ J` is compact for compact
  `J`.
* `TauCeti.IsCuspKernel.exists_norm_le_of_forall_exists_mul_mem_levelBox`: decay in a covered
  cusp, `‖F(1)‖ ≤ (δ / δ₀) ^ j T` for a function bounded by `T`.
* `TauCeti.FramedHermitianSpace.exists_level_covered_cusp`: below every open subgroup `K` of `G_f`
  a compact open level `J` and `κ ≥ 1` with a cusp covered up to `levelBox s δ J` at every point
  where `κ λ < 1`.
* `TauCeti.FramedHermitianSpace.exists_norm_le_of_covered_cusp`: the decay in a covered cusp of a
  framed space, for functions left invariant under the rational points of its radical.
* `TauCeti.FramedHermitianSpace.exists_norm_mul_height_pow_le_of_isCuspKernel`: the forms of type
  `e` and level `K` satisfy `‖F g‖ ht_V(g) ^ A ≤ ‖F‖ R`.
* `TauCeti.FramedHermitianSpace.finiteDimensional_formsOfTypeOfLevel_of_isCuspKernel`: they make
  up a finite-dimensional space.
* `TauCeti.FramedHermitianSpace.exists_mem_formsOfTypeOfLevel_coe_eq_infiniteConv`: `R(e)F` is a
  form of type `e` and level `K` for measurable `F` of level `K`, invariant under the rational
  points, with `z ↦ e(z) F(g (z, 1))` integrable for every `g`.

The statements are adapted from `New.Space.norm_le_of_dist_le` in
`src/Lib/Adelic/AutomorphicForms/UnipotentRadical.lean` and `New.Space.norm_le_of_oscillation`,
`New.Space.exists_norm_le_of_radicalCovered`, `New.Space.exists_norm_mul_height_pow_le`,
`New.Space.finite_levelSpace` and `New.Space.isForm_realConv` in
`src/Lib/Adelic/AutomorphicForms/Cuspidality.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There a cusp is a `CuspFrame` and the
height is that of its frame; here a cusp is any adelic matrix with isotropic infinite part, and
the mean along the radical uses main's cutoff measures.
-/

public section

noncomputable section

section MeanZero

open MeasureTheory NumberField Matrix Filter Topology Set
open scoped Pointwise BoundedContinuousFunction NumberField.AdeleRing

namespace TauCeti

variable {E ι m : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Finite m] {s : ι → ℤˣ} [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)] [MeasurableSpace (adelicUnitaryGroup E s)]
  [BorelSpace (adelicUnitaryGroup E s)] {μ : Measure (infiniteAdelicUnitaryGroup E s)}
  [μ.IsHaarMeasure]

open infiniteAdelicUnitaryGroup adelicUnitaryGroup

omit [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)] in
/-- **An idempotent kernel kills the functions invariant under a real unipotent radical.** Let the
infinite components of an adelic matrix `a` have totally isotropic columns for `diag(s)`, not all
zero. If a bounded continuous `Ψ` on `G_∞(s)` is left invariant under the real points `r` with
`(r, 1) ∈ adelicUnipotentRadical s a`, then `∫ e(x) Ψ(y x) dx = 0`. -/
theorem IsIdempotentKernel.integral_mul_eq_zero_of_adelicUnipotentRadical
    {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsIdempotentKernel e μ) {a : Matrix ι m 𝔸[E]}
    (ha_iso : (a.map Prod.fst)ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
      a.map Prod.fst = 0)
    (ha_ne : a.map Prod.fst ≠ 0) (Ψ : infiniteAdelicUnitaryGroup E s →ᵇ ℂ)
    (hΨ : ∀ r, ofInfinite E s r ∈ adelicUnipotentRadical s a → ∀ x, Ψ (r * x) = Ψ x)
    (y : infiniteAdelicUnitaryGroup E s) :
    ∫ x, e x * Ψ (y * x) ∂μ = 0 := by
  -- Read the isotropy of `a` and `a ≠ 0` at the infinite places.
  have hiso (w : InfinitePlace E) : ((a.map Prod.fst).map (infiniteAdeleToComplex E w))ᴴ *
      diagonal (fun i ↦ ((s i : ℤ) : ℂ)) * (a.map Prod.fst).map (infiniteAdeleToComplex E w) =
        0 := by
    have h := congrArg (Matrix.map · (infiniteAdeleToComplex E w)) ha_iso
    simpa only [Matrix.map_mul, conjTranspose_map _ (infiniteAdeleToComplex_star w),
      diagonal_map (map_zero _), map_intCast, Matrix.map_zero _ (map_zero _)] using h
  have hne : ∃ w, (a.map Prod.fst).map (infiniteAdeleToComplex E w) ≠ 0 := by
    by_contra! h
    exact ha_ne (Matrix.ext_map_infiniteAdeleToComplex fun w ↦ by
      rw [h w, Matrix.map_zero _ (map_zero _)])
  exact he.integral_mul_comp_mul_left_eq_zero_of_unipotentRadical
    (fun w ↦ by simpa only [Matrix.mul_assoc] using hiso w) hne Ψ
    (fun r hr x ↦ hΨ r (ofInfinite_mem_adelicUnipotentRadical hr) x) y

/-- The mean over a finite measure `ν` on a subgroup `N` of `G(s)` of `R(e)F(v (y, 1))` is the
convolution by `e` of the mean of `F(v (y, 1) ·)`, for `F` bounded and continuous. -/
theorem IsIdempotentKernel.integral_infiniteConv_mul_ofInfinite
    {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsIdempotentKernel e μ)
    {N : Subgroup (adelicUnitaryGroup E s)}
    {F : adelicUnitaryGroup E s → ℂ} (hF : Continuous F) {T : ℝ} (hT : ∀ x, ‖F x‖ ≤ T)
    (ν : Measure N) [IsFiniteMeasure ν] (y : infiniteAdelicUnitaryGroup E s) :
    ∫ v : N, infiniteConv μ e F ((v : adelicUnitaryGroup E s) * ofInfinite E s y) ∂ν =
      ∫ x, e x * ∫ v : N, F ((v : adelicUnitaryGroup E s) * ofInfinite E s y *
        ofInfinite E s x) ∂ν ∂μ := by
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  have hint : Integrable (fun p : N × infiniteAdelicUnitaryGroup E s ↦
      e p.2 * F ((p.1 : adelicUnitaryGroup E s) * ofInfinite E s y * ofInfinite E s p.2))
      (ν.prod μ) := by
    refine ((integrable_const T).mul_prod he.integrable.norm).mono' ?_ (.of_forall fun p ↦ ?_)
    · exact (he.continuous.comp continuous_snd).mul (hF.comp
        (((continuous_subtypeVal.comp continuous_fst).mul continuous_const).mul
        ((continuous_ofInfinite s).comp continuous_snd))) |>.aestronglyMeasurable
    · rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hT _) (norm_nonneg _)
  simp_rw [infiniteConv_apply, ← integral_const_mul]
  exact integral_integral_swap hint

/-- **A function fixed by an idempotent kernel is bounded by its oscillation along a unipotent
radical.** Let the infinite components of an adelic matrix `a` have totally isotropic columns
for `diag(s)` at every infinite place, not all zero, and let `N = adelicUnipotentRadical s a`. Let
`Λ` be a discrete subgroup of `N` with `Λ K ⊇ N` for a compact `K`. If `F` is bounded, continuous,
left `Λ`-invariant and fixed by `R(e)` for an idempotent kernel `e`, and `F(x (y, 1))` stays
within `D` of `F((y, 1))` for `x ∈ K ∩ N`, then `‖F((y, 1))‖ ≤ D`: the mean of `F(v (y, 1))` over
`Λ \ N` is zero. -/
theorem IsIdempotentKernel.norm_le_of_forall_dist_le_of_adelicUnipotentRadical
    {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsIdempotentKernel e μ)
    {a : Matrix ι m 𝔸[E]}
    (ha_iso : (a.map Prod.fst)ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
      a.map Prod.fst = 0)
    (ha_ne : a.map Prod.fst ≠ 0)
    (Λ : Subgroup (adelicUnipotentRadical s a)) [DiscreteTopology Λ]
    {K : Set (adelicUnitaryGroup E s)} (hK : IsCompact K)
    (hcover : ∀ u : adelicUnipotentRadical s a, ∃ γ ∈ Λ, ((γ * u : adelicUnipotentRadical s a) :
      adelicUnitaryGroup E s) ∈ K)
    {F : adelicUnitaryGroup E s → ℂ} (hF : Continuous F) {T : ℝ} (hT : ∀ x, ‖F x‖ ≤ T)
    (hfix : infiniteConv μ e F = F)
    (hinv : ∀ γ ∈ Λ, ∀ x, F ((γ : adelicUnitaryGroup E s) * x) = F x)
    (y : infiniteAdelicUnitaryGroup E s) {D : ℝ}
    (hD : ∀ x ∈ K, x ∈ adelicUnipotentRadical (m := m) s a →
      dist (F (x * ofInfinite E s y)) (F (ofInfinite E s y)) ≤ D) :
    ‖F (ofInfinite E s y)‖ ≤ D := by
  classical
  -- The radical, as a local name; `let` keeps the hypotheses as they are.
  let N := adelicUnipotentRadical (m := m) s a
  have hN : IsClosed (N : Set (adelicUnitaryGroup E s)) := isClosed_adelicUnipotentRadical
  have : LocallyCompactSpace N := hN.locallyCompactSpace
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  set C : Set N := Subtype.val ⁻¹' K
  have hC : IsCompact C := hN.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hΛC : (Λ : Set N) * C = univ := eq_univ_of_forall fun u ↦ by
    obtain ⟨γ, hγ, hγu⟩ := hcover u
    exact ⟨γ⁻¹, inv_mem hγ, γ * u, hγu, by simp⟩
  set ν : Measure N := Λ.cutoffMeasure Measure.haar
  have : IsFiniteMeasure ν := Λ.isFiniteMeasure_cutoffMeasure_of_isCompact hC hΛC
  have : (Measure.haar : Measure N).IsMulRightInvariant :=
    Λ.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure
  -- The mean `Ψ(x)` of `F(v (x, 1))` over `Λ \ N`.
  have hinvN (x : infiniteAdelicUnitaryGroup E s) :
      ∀ γ ∈ Λ, ∀ v : N, F (((γ * v : N) : adelicUnitaryGroup E s) * ofInfinite E s x) =
        F ((v : adelicUnitaryGroup E s) * ofInfinite E s x) := fun γ hγ v ↦ by
    rw [Subgroup.coe_mul, mul_assoc, hinv γ hγ]
  have hcontΨ :
      Continuous fun x ↦ ∫ v : N, F ((v : adelicUnitaryGroup E s) * ofInfinite E s x) ∂ν :=
    Λ.continuous_integral_cutoffMeasure_of_isCompact hC hΛC
      (f := fun x (v : N) ↦ F ((v : adelicUnitaryGroup E s) * ofInfinite E s x))
      (hF.comp ((continuous_subtypeVal.comp continuous_snd).mul
        ((continuous_ofInfinite s).comp continuous_fst))) fun x γ hγ v ↦ hinvN x γ hγ v
  let Ψ : infiniteAdelicUnitaryGroup E s →ᵇ ℂ :=
    .ofNormedAddCommGroup _ hcontΨ (T * ν.real univ) fun x ↦
      norm_integral_le_of_norm_le_const (.of_forall fun _ ↦ hT _)
  have hΨ (x) : Ψ x = ∫ v : N, F ((v : adelicUnitaryGroup E s) * ofInfinite E s x) ∂ν := rfl
  -- `Ψ` is invariant under the real points of `N` and fixed by `e`, so `Ψ(y) = 0`.
  have hzero : Ψ y = 0 := by
    calc Ψ y = ∫ v : N, infiniteConv μ e F ((v : adelicUnitaryGroup E s) * ofInfinite E s y) ∂ν :=
          by rw [hfix, hΨ]
      _ = ∫ x, e x * Ψ (y * x) ∂μ := by
          rw [he.integral_infiniteConv_mul_ofInfinite hF hT]
          simp only [hΨ, map_mul, mul_assoc]
      _ = 0 := he.integral_mul_eq_zero_of_adelicUnipotentRadical ha_iso ha_ne Ψ (fun r hrN x ↦ by
          rw [hΨ, hΨ]
          have := Λ.integral_cutoffMeasure_mul_right (μ := Measure.haar) ⟨_, hrN⟩
            (F := fun v : N ↦ F ((v : adelicUnitaryGroup E s) * ofInfinite E s x))
            (hF.comp (continuous_subtypeVal.mul continuous_const)).measurable
            fun γ v ↦ hinvN x γ γ.property v
          simpa only [Subgroup.coe_mul, map_mul, mul_assoc] using this) y
  -- The mean of `v ↦ F(v (y, 1))` is zero and its values on `C` are within `D` of `F((y, 1))`.
  refine Λ.norm_le_of_integral_cutoffMeasure_eq_zero (μ := Measure.haar) hC hΛC
    (f := fun v : N ↦ F ((v : adelicUnitaryGroup E s) * ofInfinite E s y))
    (hF.comp (continuous_subtypeVal.mul continuous_const)).aestronglyMeasurable
    (hinvN y) hzero fun v hv ↦ hD v hv v.property

end TauCeti

end MeanZero

section CoveredCusp

open MeasureTheory NumberField Matrix Filter Topology Set
open scoped Matrix.Norms.L2Operator NumberField.AdeleRing

namespace TauCeti

variable {E ι m : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Finite m] {s : ι → ℤˣ}

open infiniteAdelicUnitaryGroup adelicUnitaryGroup

/-- For a compact subgroup `J` of `G_f`, the box `levelBox s δ J` is compact. -/
theorem adelicUnitaryGroup.isCompact_levelBox (δ : ℝ) {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ : IsCompact (J : Set (finiteAdelicUnitaryGroup E ι))) : IsCompact (levelBox s δ J) := by
  let e := (adelicUnitaryGroup.prodEquiv E s).toHomeomorph.trans
    ((infiniteAdelicUnitaryGroup.placeEquiv E s).toHomeomorph.prodCongr (Homeomorph.refl _))
  have hset : levelBox s δ J = e ⁻¹' ((Set.univ.pi fun _ ↦
      {u : unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) |
        ‖((u : GL ι ℂ) : Matrix ι ι ℂ) - 1‖ ≤ δ}) ×ˢ (J : Set (finiteAdelicUnitaryGroup E ι))) := by
    ext k
    simp [e, mem_levelBox, adelicUnitaryGroup.archMatrixAt_eq_coe_proj_infinitePart]
  rw [hset, e.isCompact_preimage]
  refine (isCompact_univ_pi fun _ ↦ ?_).prod hJ
  refine (unitaryGroupOf.isCompact_setOf_norm_le (isUnit_diagonal_intCast_units s)
    (‖(1 : Matrix ι ι ℂ)‖ + δ)).of_isClosed_subset
    (isClosed_le (((Units.continuous_val.comp continuous_subtypeVal).sub continuous_const).norm)
      continuous_const) fun u (hu : _ ≤ δ) ↦ ?_
  calc ‖((u : GL ι ℂ) : Matrix ι ι ℂ)‖ = ‖((u : GL ι ℂ) : Matrix ι ι ℂ) - 1 + 1‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖(1 : Matrix ι ι ℂ)‖ + δ := (norm_add_le _ _).trans (by linarith)

/-- Moving a point `x` of `G` past `(z, 1)`: `x (z, 1) = (z, 1) (z⁻¹ x_∞ z, 1) (1, x_f)`. -/
theorem adelicUnitaryGroup.mul_ofInfinite_eq (x : adelicUnitaryGroup E s)
    (z : infiniteAdelicUnitaryGroup E s) :
    x * ofInfinite E s z = ofInfinite E s z * ofInfinite E s (z⁻¹ * infinitePart E s x * z) *
      ofFinite E s (finitePart E s x) := by
  conv_lhs => rw [← ofFinite_finitePart_mul_ofInfinite_infinitePart x]
  simp only [map_mul, map_inv, mul_assoc, ← ofInfinite_mul_ofFinite, mul_inv_cancel_left]

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)] [MeasurableSpace (adelicUnitaryGroup E s)]
  [BorelSpace (adelicUnitaryGroup E s)] {μ : Measure (infiniteAdelicUnitaryGroup E s)}
  [μ.IsHaarMeasure]

/-- **Decay in a covered cusp.** For a cusp kernel `e` and `j : ℕ` there is `δ₀ > 0` with the
following property. Let the infinite components of `a` have totally isotropic columns, not all
zero, let `Λ` be a discrete subgroup of `N = adelicUnipotentRadical s a` with
`N ⊆ Λ · levelBox s δ J` for a compact subgroup `J` of `G_f`, and let `F` be bounded by `T`,
continuous, fixed by `R(e)`, right invariant under `J` and left invariant under `Λ`. Then
`‖F(1)‖ ≤ (δ / δ₀) ^ j T`. -/
theorem IsCuspKernel.exists_norm_le_of_forall_exists_mul_mem_levelBox [Nonempty ι] {B : ℕ}
    {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsCuspKernel μ B e) (j : ℕ) :
    ∃ δ₀ > 0, ∀ (a : Matrix ι m 𝔸[E]),
      (a.map Prod.fst)ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *
        a.map Prod.fst = 0 → a.map Prod.fst ≠ 0 →
      ∀ (Λ : Subgroup (adelicUnipotentRadical s a)) [DiscreteTopology Λ] (δ : ℝ)
        (J : Subgroup (finiteAdelicUnitaryGroup E ι)),
      IsCompact (J : Set (finiteAdelicUnitaryGroup E ι)) →
      (∀ u : adelicUnipotentRadical s a, ∃ γ ∈ Λ,
        ((γ * u : adelicUnipotentRadical s a) : adelicUnitaryGroup E s) ∈ levelBox s δ J) →
      ∀ (F : adelicUnitaryGroup E s → ℂ) (T : ℝ), Continuous F → (∀ x, ‖F x‖ ≤ T) →
      infiniteConv μ e F = F → (∀ k ∈ J, ∀ x, F (x * ofFinite E s k) = F x) →
      (∀ γ ∈ Λ, ∀ x, F ((γ : adelicUnitaryGroup E s) * x) = F x) →
      ‖F 1‖ ≤ (δ / δ₀) ^ j * T := by
  -- Every bound of `‖F((z, 1))‖ ‖z‖ ^ (-2 j)` can be halved, until it reaches `(δ / δ₀) ^ j T`.
  obtain ⟨δ₀, hδ₀, hosc⟩ := he.exists_norm_mul_ofInfinite_sub_le (2 * j) one_half_pos
  refine ⟨δ₀, hδ₀, fun a ha_iso ha_ne Λ _ δ J hJ hcover F T hF hT hfix hlevel hinv ↦ ?_⟩
  have hweight (z : infiniteAdelicUnitaryGroup E s) : 0 < size z ^ (2 * j) :=
    pow_pos (zero_lt_one.trans_le (one_le_size z)) _
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT 1)
  have hδ : 0 ≤ δ := by
    obtain ⟨γ, -, hγ⟩ := hcover 1
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
    exact (norm_nonneg _).trans ((mem_levelBox.1 hγ).1 w)
  suffices h : ∀ z : infiniteAdelicUnitaryGroup E s,
      ‖F (ofInfinite E s z)‖ / size z ^ (2 * j) ≤ (δ / δ₀) ^ j * T by
    simpa [size_one] using h 1
  refine Real.le_of_forall_le_half_or_le (B := T)
    (fun z ↦ (div_le_self (norm_nonneg _) (one_le_pow₀ (one_le_size z))).trans (hT _))
    (by positivity) fun M _ hM z ↦ ?_
  rcases le_total (size z ^ 2 * δ) δ₀ with hsmall | hlarge
  · -- Halving: for `x` in the box, `x (z, 1) = (z, 1) (z⁻¹ x_∞ z, 1)` up to `J`.
    refine .inl ((div_le_iff₀ (hweight z)).2 ?_)
    refine IsIdempotentKernel.norm_le_of_forall_dist_le_of_adelicUnipotentRadical
      he.toIsIdempotentKernel ha_iso ha_ne Λ (isCompact_levelBox δ hJ) hcover hF hT hfix hinv z
      fun x hx _ ↦ ?_
    have hnear (w : InfinitePlace E) : ‖((proj s w (z⁻¹ * infinitePart E s x * z) : GL ι ℂ) :
        Matrix ι ι ℂ) - 1‖ ≤ δ₀ := by
      refine (norm_proj_conj_sub_one_le z _ w).trans (hsmall.trans' ?_)
      have := (mem_levelBox.1 hx).1 w
      rw [archMatrixAt_eq_coe_proj_infinitePart] at this
      exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
    have hgrowth (v : infiniteAdelicUnitaryGroup E s) :
        ‖F (ofInfinite E s z * ofInfinite E s v)‖ ≤
          M * size z ^ (2 * j) * size v ^ (2 * j) := by
      calc ‖F (ofInfinite E s z * ofInfinite E s v)‖ = ‖F (ofInfinite E s (z * v))‖ := by
            rw [map_mul]
        _ ≤ M * size (z * v) ^ (2 * j) := (div_le_iff₀ (hweight _)).1 (hM _)
        _ ≤ M * (size z * size v) ^ (2 * j) := by
            gcongr
            · exact size_nonneg _
            · exact size_mul_le z v
        _ = M * size z ^ (2 * j) * size v ^ (2 * j) := by rw [mul_pow, mul_assoc]
    rw [dist_eq_norm, mul_ofInfinite_eq, hlevel _ (mem_levelBox.1 hx).2, div_mul_eq_mul_div]
    exact (hosc F T _ (ofInfinite E s z) _ hF.measurable hT hfix hgrowth hnear).trans_eq (by ring)
  · -- For the other `z` the weight is at most `(δ / δ₀) ^ j`.
    refine .inr ((div_le_iff₀ (hweight z)).2 ?_)
    have hw : 1 ≤ (δ / δ₀) ^ j * size z ^ (2 * j) := by
      rw [pow_mul, ← mul_pow]
      exact one_le_pow₀ (by rw [div_mul_eq_mul_div, one_le_div hδ₀, mul_comm]; exact hlarge)
    calc ‖F (ofInfinite E s z)‖ ≤ T := hT _
      _ ≤ (δ / δ₀) ^ j * size z ^ (2 * j) * T := le_mul_of_one_le_left hT0 hw
      _ = (δ / δ₀) ^ j * T * size z ^ (2 * j) := by ring

end TauCeti

end CoveredCusp

open MeasureTheory NumberField Matrix Filter Topology Set Module
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type} {ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι]
  [DecidableEq ι]

variable (E ι) in
/-- **A level with covered cusps.** For an open subgroup `K` of `G_f` there are a compact open
subgroup `J ≤ K` and `κ ≥ 1` such that every space `V` with `κ λ(V) < 1` has a cusp `X`,
`0 < δ ≤ 1` with `δ ^ n = κ λ(V)` and the data of `exists_covered_cusp_of_mul_firstMinimum_lt_one`,
whose adelic unipotent radical is covered by its rational points up to `levelBox s δ J`. -/
theorem exists_level_covered_cusp (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)) :
    ∃ J : Subgroup (finiteAdelicUnitaryGroup E ι), IsOpen (J : Set (finiteAdelicUnitaryGroup E ι)) ∧
      IsCompact (J : Set (finiteAdelicUnitaryGroup E ι)) ∧ J ≤ K.toSubgroup ∧
      ∃ κ : ℝ, 1 ≤ κ ∧ ∀ {s : ι → ℤˣ} (V : FramedHermitianSpace E s), κ * V.firstMinimum < 1 →
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ^ Fintype.card ι = κ * V.firstMinimum ∧
          ∃ (X Y : Matrix ι ι E) (r R : ℝ), X ≠ 0 ∧ Xᴴ * V.gram * X = 0 ∧
            Xᴴ * V.gram * Y = 0 ∧ (∃ e f : Matrix ι ι E, Y * e + f * (Xᴴ * V.gram) = 1) ∧
            (∀ j, X.col j ∈ V.lattice) ∧ (∀ j, Y.col j ∈ V.lattice) ∧
            (∀ j, V.vectorLength (X.col j) ≤ r) ∧ (∀ j, V.vectorLength (Y.col j) ≤ R) ∧
            r * R ≤ δ ∧
            ∀ u ∈ adelicUnipotentRadical s (V.adelicFrameInvMul X),
              ∃ γ ∈ V.rationalPoints ⊓ adelicUnipotentRadical s (V.adelicFrameInvMul X),
                γ * u ∈ adelicUnitaryGroup.levelBox s δ J := by
  obtain ⟨M, hM, hMK⟩ :=
    (hasBasis_nhds_one_principalUnitaryLevel_natCast (E := E) (ι := ι)).mem_iff.1 K.mem_nhds_one
  have hJo := isOpen_principalUnitaryLevel (E := E) (ι := ι) (N := Ideal.span {(M : 𝓞 E)})
    (by simpa using hM)
  exact ⟨_, hJo, (isCompact_integralAdelicUnitaryGroup E ι).of_isClosed_subset
      (Subgroup.isClosed_of_isOpen _ hJo)
      (principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι _), fun _ hk ↦ hMK hk,
    exists_covered_cusp_of_mul_firstMinimum_lt_one E ι hM⟩

variable {s : ι → ℤˣ}

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)] {μ : Measure (infiniteAdelicUnitaryGroup E s)}
  [μ.IsHaarMeasure]

/-- **Decay in a covered cusp of a framed space.** For a cusp kernel `e` and `j : ℕ` there is
`δ₀ > 0` with the following property. Let `X ≠ 0` with `X* J X = 0` be a cusp of `V` whose adelic
unipotent radical is covered by its rational points up to `levelBox s δ J` for a compact `J`, and
let `F` be bounded by `T`, continuous, fixed by `R(e)`, right invariant under `J` and left
invariant under the rational points of that radical. Then `‖F(1)‖ ≤ (δ / δ₀) ^ j T`. -/
theorem exists_norm_le_of_covered_cusp [Nonempty ι] {B : ℕ}
    {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsCuspKernel μ B e) (j : ℕ) :
    ∃ δ₀ > 0, ∀ (V : FramedHermitianSpace E s) (X : Matrix ι ι E), X ≠ 0 →
      Xᴴ * V.gram * X = 0 → ∀ (δ : ℝ) (J : Subgroup (finiteAdelicUnitaryGroup E ι)),
      IsCompact (J : Set (finiteAdelicUnitaryGroup E ι)) →
      (∀ u ∈ adelicUnipotentRadical s (V.adelicFrameInvMul X),
        ∃ γ ∈ V.rationalPoints ⊓ adelicUnipotentRadical s (V.adelicFrameInvMul X),
          γ * u ∈ adelicUnitaryGroup.levelBox s δ J) →
      ∀ (F : adelicUnitaryGroup E s → ℂ) (T : ℝ), Continuous F → (∀ x, ‖F x‖ ≤ T) →
      adelicUnitaryGroup.infiniteConv μ e F = F →
      (∀ k ∈ J, ∀ x, F (x * adelicUnitaryGroup.ofFinite E s k) = F x) →
      (∀ ν : unitaryGroupOf V.gram,
        V.rationalEmbedding ν ∈ adelicUnipotentRadical s (V.adelicFrameInvMul X) →
          ∀ x, F (V.rationalEmbedding ν * x) = F x) →
      ‖F 1‖ ≤ (δ / δ₀) ^ j * T := by
  let : MeasurableSpace (adelicUnitaryGroup E s) := borel _
  have : BorelSpace (adelicUnitaryGroup E s) := ⟨rfl⟩
  obtain ⟨δ₀, hδ₀, hcov⟩ := he.exists_norm_le_of_forall_exists_mul_mem_levelBox (m := ι) j
  refine ⟨δ₀, hδ₀, fun V X hX hXX δ J hJc hcover F T hF hT hfix hJ hinv ↦ ?_⟩
  set a := V.adelicFrameInvMul X
  let Λ : Subgroup (adelicUnipotentRadical s a) := V.rationalPoints.subgroupOf _
  have : DiscreteTopology Λ :=
    DiscreteTopology.of_continuous_injective
      (f := fun x : Λ ↦ (⟨x.val.val, Subgroup.mem_subgroupOf.1 x.property⟩ : V.rationalPoints))
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
      fun x y h ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))
  refine hcov a (by rw [map_fst_adelicFrameInvMul, V.pairing_rationalFrameCoords_fst, hXX,
      Matrix.map_zero _ (map_zero _)]) (V.map_fst_adelicFrameInvMul_ne_zero hX) Λ δ J hJc
    (fun u ↦ ?_) F T hF hT hfix hJ fun γ hγ x ↦ ?_
  · obtain ⟨γ, hγ, hγu⟩ := hcover u u.property
    exact ⟨⟨γ, hγ.2⟩, Subgroup.mem_subgroupOf.2 hγ.1, hγu⟩
  · obtain ⟨ν, hν⟩ := (rationalPoints_def V ▸ Subgroup.mem_subgroupOf.1 hγ :
      (γ : adelicUnitaryGroup E s) ∈ V.rationalEmbedding.range)
    rw [← hν]
    exact hinv ν (hν ▸ γ.property) x

/-- **Decay of the forms of a cusp kernel.** For a cusp kernel `e`, an open subgroup `K` of `G_f`
and `A : ℕ` there is `R` such that every form `F` of type `e` and level `K` satisfies
`‖F(g)‖ ht_V(g) ^ A ≤ ‖F‖ R` for all `g`. -/
theorem exists_norm_mul_height_pow_le_of_isCuspKernel (V : FramedHermitianSpace E s) {B : ℕ}
    {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsCuspKernel μ B e)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)) (A : ℕ) :
    ∃ R : ℝ, ∀ F ∈ V.formsOfTypeOfLevel μ e K, ∀ g, ‖F g‖ * V.height g ^ A ≤ ‖F‖ * R := by
  classical
  let : MeasurableSpace (adelicUnitaryGroup E s) := borel _
  have : BorelSpace (adelicUnitaryGroup E s) := ⟨rfl⟩
  obtain ⟨J, -, hJc, hJK, κ, hκ, hcusp⟩ := exists_level_covered_cusp E ι K
  -- At the points of height at most `κ` the bound is `κ ^ A`.
  have hbounded (F : V.BoundedAutomorphicFunction) (g : adelicUnitaryGroup E s)
      (hg : 1 ≤ κ * (MulOpposite.op g • V).firstMinimum) :
      ‖F g‖ * V.height g ^ A ≤ ‖F‖ * κ ^ A := by
    have hh : V.height g ≤ κ := by
      rw [height_def, inv_le_iff_one_le_mul₀ (MulOpposite.op g • V).firstMinimum_pos]
      exact hg
    exact mul_le_mul (F.val.norm_coe_le_norm g) (pow_le_pow_left₀ (V.height_pos g).le hh A)
      (pow_nonneg (V.height_pos g).le A) (norm_nonneg _)
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨κ ^ A, fun F _ g ↦ hbounded F g (not_lt.1 fun h ↦ ?_)⟩
    have := (MulOpposite.op g • V).two_le_card_of_firstMinimum_lt_one
      ((le_mul_of_one_le_left (MulOpposite.op g • V).firstMinimum_pos.le hκ).trans_lt h)
    simp at this
  obtain ⟨δ₀, hδ₀, hcov⟩ := exists_norm_le_of_covered_cusp he (A * Fintype.card ι)
  refine ⟨κ ^ A + κ ^ A / δ₀ ^ (A * Fintype.card ι), fun F hF g ↦ ?_⟩
  obtain ⟨hFe, hFK⟩ := (mem_formsOfTypeOfLevel_iff K F).1 hF
  rcases le_or_gt 1 (κ * (MulOpposite.op g • V).firstMinimum) with hg | hg
  · exact (hbounded F g hg).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (by positivity)) (norm_nonneg _))
  -- In a covered cusp of the moved space `W = V g`, apply the decay to `F(g ·)`.
  set W := MulOpposite.op g • V
  obtain ⟨δ, -, -, hδpow, X, -, -, -, hX, hXX, -, -, -, -, -, -, -, hcover⟩ := hcusp W hg
  have hdecay := hcov W X hX hXX δ J hJc hcover (fun x ↦ F (g * x)) ‖F‖
    (F.continuous.comp (continuous_const.mul continuous_id)) (fun x ↦ F.val.norm_coe_le_norm _)
    (funext fun x ↦ by rw [adelicUnitaryGroup.infiniteConv_comp_mul_left,
      (mem_formsOfType_iff F).1 hFe he.integrable])
    (fun k hk x ↦ by rw [← mul_assoc]; exact hFK k (hJK hk) _)
    fun ν _ x ↦ by
      have h := F.rationalPoint_mul (γ := V.rationalEmbedding ν)
        (by rw [rationalPoints_def]; exact ⟨ν, rfl⟩) (g * x)
      rw [show W.rationalEmbedding ν = g⁻¹ * V.rationalEmbedding ν * g from
        V.rationalEmbedding_op_smul g ν]
      simpa only [mul_assoc, mul_inv_cancel_left] using h
  rw [mul_one] at hdecay
  -- `δ ^ n = κ λ(W)` and `ht_V(g) = λ(W)⁻¹`.
  have hh : V.height g = W.firstMinimum⁻¹ := height_def V g
  calc ‖F g‖ * V.height g ^ A ≤ (δ / δ₀) ^ (A * Fintype.card ι) * ‖F‖ * V.height g ^ A :=
        mul_le_mul_of_nonneg_right hdecay (pow_nonneg (V.height_pos g).le _)
    _ = ‖F‖ * (κ ^ A / δ₀ ^ (A * Fintype.card ι)) := by
        rw [div_pow, mul_comm A, pow_mul, hδpow, hh, pow_mul, inv_pow, mul_pow]
        have hmin := W.firstMinimum_pos
        field_simp
    _ ≤ ‖F‖ * (κ ^ A + κ ^ A / δ₀ ^ (A * Fintype.card ι)) := by
        gcongr
        exact le_add_of_nonneg_left (by positivity)

/-- **Rapid decay of the forms of a cusp kernel.** A form of type a cusp kernel `e` decays
rapidly: it has some open level `K`, at which the bounds above hold for every power of the
height. -/
theorem hasRapidDecay_of_mem_formsOfType {V : FramedHermitianSpace E s} {B : ℕ}
    {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsCuspKernel μ B e)
    {F : V.BoundedAutomorphicFunction} (hF : F ∈ V.formsOfType μ e) : V.HasRapidDecay F := by
  obtain ⟨-, K, hK⟩ := (V.mem_boundedAutomorphicFunctions_iff F.val).1 F.property
  refine V.hasRapidDecay_iff.2 fun A ↦ ?_
  obtain ⟨R, hR⟩ := V.exists_norm_mul_height_pow_le_of_isCuspKernel he K A
  exact ⟨‖F‖ * R, hR F ((mem_formsOfTypeOfLevel_iff _ _).2 ⟨hF, hK⟩)⟩

/-- **Finite dimension of the forms of a cusp kernel.** For a cusp kernel `e` and an open subgroup
`K` of `G_f`, the forms of type `e` and level `K` make up a finite-dimensional space. -/
theorem finiteDimensional_formsOfTypeOfLevel_of_isCuspKernel (V : FramedHermitianSpace E s)
    {B : ℕ} {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsCuspKernel μ B e)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)) :
    FiniteDimensional ℂ (V.formsOfTypeOfLevel μ e K) := by
  obtain ⟨R, hR⟩ := V.exists_norm_mul_height_pow_le_of_isCuspKernel he K 1
  exact V.finiteDimensional_formsOfTypeOfLevel_of_decay he.integrable K R
    fun F hF g ↦ by simpa using hR F hF g

variable [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]

open adelicUnitaryGroup in
/-- **Convolution with a cusp kernel gives a form** (AdelicUnitaryGroupsAndAlgebraicModularForms
§5.4 (f)). Let `F` be a measurable function on `G(s)`, invariant under the rational points and
right invariant under an open subgroup `K` of `G_f`, such that `z ↦ e(z) F(g (z, 1))` is integrable
for every `g`. For a cusp kernel `e`, `R(e)F` is a form of type `e` and level `K`. The function `F`
need not be bounded: `R(e)F` is the pointwise limit of `R(e)` of the truncations of `F`, which are
forms of level `K`, and these make up a finite-dimensional, hence closed, space of functions. -/
theorem exists_mem_formsOfTypeOfLevel_coe_eq_infiniteConv (V : FramedHermitianSpace E s)
    {B : ℕ} {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsCuspKernel μ B e)
    {F : adelicUnitaryGroup E s → ℂ} (hF : Measurable F)
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, F (γ * g) = F g)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι))
    (hK : ∀ k ∈ K, ∀ g, F (g * ofFinite E s k) = F g)
    (hint : ∀ g, Integrable (fun z ↦ e z * F (g * ofInfinite E s z)) μ) :
    ∃ G ∈ V.formsOfTypeOfLevel μ e K, ⇑G = infiniteConv μ e F := by
  -- The truncation of `F` to the set where `‖F‖ ≤ t`.
  let T (t : ℝ) : adelicUnitaryGroup E s → ℂ := {g | ‖F g‖ ≤ t}.indicator F
  have hTb (t : ℝ) (g) : ‖T t g‖ ≤ |t| := by
    by_cases h : ‖F g‖ ≤ t
    · simpa [T, h] using h.trans (le_abs_self t)
    · simp [T, h]
  -- The forms of level `K`, as a space of functions.
  let L : V.BoundedAutomorphicFunction →ₗ[ℂ] adelicUnitaryGroup E s → ℂ :=
    LinearMap.pi fun g ↦ (BoundedContinuousFunction.evalCLM ℂ g).toLinearMap ∘ₗ
      V.boundedAutomorphicFunctions.toSubmodule.subtype
  have := V.finiteDimensional_formsOfTypeOfLevel_of_isCuspKernel he K
  have hT (t : ℝ) : infiniteConv μ e (T t) ∈ (V.formsOfTypeOfLevel μ e K).map L :=
    ⟨_, infiniteConvOfMeasurable_mem_formsOfTypeOfLevel he.toIsIdempotentKernel
      (hF.indicator (measurableSet_le hF.norm measurable_const)) (hTb t)
      (fun γ hγ g ↦ by simp only [indicator, mem_ofPred_eq, hΓ γ hγ g])
      K (fun k hk g ↦ by simp only [indicator, mem_ofPred_eq, hK k hk g]),
      funext fun g ↦ by simpa [L] using congrFun (coe_infiniteConvOfMeasurable _ _ _ _ _ _) g⟩
  -- `R(e)(T t) → R(e)F` pointwise, since the sets `‖F(g (z, 1))‖ ≤ t` exhaust `G_∞(s)`.
  have hlim : Tendsto (fun t : ℝ ↦ infiniteConv μ e (T t)) atTop (𝓝 (infiniteConv μ e F)) := by
    refine tendsto_pi_nhds.2 fun g ↦ ?_
    rw [infiniteConv_apply]
    have hc : AECover μ atTop fun t : ℝ ↦ {z | ‖F (g * ofInfinite E s z)‖ ≤ t} :=
      ⟨.of_forall fun z ↦ eventually_ge_atTop _, fun t ↦ measurableSet_le
        (hF.comp (continuous_const.mul (continuous_ofInfinite s)).measurable).norm
        measurable_const⟩
    refine (hc.integral_tendsto_of_countably_generated (hint g)).congr fun t ↦ ?_
    rw [← integral_indicator (hc.measurableSet t), infiniteConv_apply]
    congr 1 with z
    by_cases h : ‖F (g * ofInfinite E s z)‖ ≤ t <;> simp [T, h]
  obtain ⟨G, hG, hGF⟩ :=
    ((V.formsOfTypeOfLevel μ e K).map L).isClosed_of_finiteDimensional.mem_of_tendsto hlim
      (.of_forall hT)
  exact ⟨G, hG, by rw [← hGF]; exact funext fun g ↦ by simp [L]⟩

end TauCeti.FramedHermitianSpace
