/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.CuspKernel.Radical
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.CuspCovering
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete

import TauCeti.MeasureTheory.Group.OrbitCutoff.MeanZero
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.MeasurableConvolution
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete

/-!
# Cuspidal automorphic functions and explicit cusp bounds

Let `E` be a CM field, `V` a hermitian space with an adelic frame of signs `s` over `E`, and
`G(s) = G_∞(s) × G_f` its adelic unitary group. A continuous left `Γ_V`-invariant function
`F : G(s) → ℂ` is **cuspidal** (`TauCeti.FramedHermitianSpace.IsCuspidal`) if its constant terms
along the unipotent radicals of all nonzero rational isotropic subspaces vanish: for every
`g ∈ G(s)` and every nonzero `X : Matrix ι ι E` with `Xᴴ * V.gram * X = 0`, the integral of
`v ↦ F (g * v)` over `(Γ_{V · g} ∩ N_X) \ N_X` is zero, where `N_X` is the adelic unipotent
radical of `X` in the frame of `V · g`.

Every form of type `e` for an idempotent kernel `e` on `G_∞(s)` (in particular for any cusp
kernel) is cuspidal (`TauCeti.FramedHermitianSpace.isCuspidal_of_mem_formsOfType`): the rational
points `Γ_{V · g} ∩ N_X` are cocompact in `N_X`, so the constant term is a bounded continuous
function on `G_∞(s)` invariant under the real points of `N_X` and fixed by `R(e)`, hence zero.

High in a cusp — where the first minimum of the moved space `V · g` lies below the explicit
threshold `(δ / (M · κ(N)²)) ^ n` with `κ(N) = 8 f n · rd_E + 48 n⁶ f² N + 1` — a cuspidal
function of principal level `K(M)` is bounded at `g` by its oscillation under real right
translations within `δ` of the identity
(`TauCeti.FramedHermitianSpace.IsCuspidal.norm_le_of_firstMinimum_lt`).

## Main definitions

* `TauCeti.FramedHermitianSpace.IsCuspidal`: cuspidal functions on `G(s)`.

## Main results

* `TauCeti.FramedHermitianSpace.isCuspidal_of_mem_formsOfType`: every form of type `e` for an
  idempotent kernel `e` is cuspidal.
* `TauCeti.FramedHermitianSpace.IsCuspidal.norm_le_of_firstMinimum_lt`: explicit cusp bound for
  a cuspidal function of principal level `K(M)`.
* `TauCeti.FramedHermitianSpace.norm_le_of_firstMinimum_lt_of_mem_formsOfType`: the same explicit
  cusp bound for forms of type `e` and principal level `K(M)`.

## Attribution

Adapted from `New.Space.IsCuspidal`, `New.Space.IsForm.isCuspidal`,
`New.Space.IsCuspidal.norm_le_of_firstMinimum_lt` and `New.Space.IsForm.norm_le_of_firstMinimum_lt`
in `src/Lib/Adelic/AutomorphicForms/Cuspidality.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean). Here `IsCuspidal` uses the cutoff measure
`Subgroup.cutoffMeasure Measure.haar`, and `isCuspidal_of_mem_formsOfType` needs only that `e` is
an idempotent kernel.
-/

public section

noncomputable section

open IsDedekindDomain Matrix MeasureTheory NumberField Set
open scoped BoundedContinuousFunction Matrix.Norms.L2Operator NumberField.AdeleRing Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ}

/-- A continuous left `Γ_V`-invariant function `F : G(s) → ℂ` is **cuspidal** if its constant terms
along the unipotent radicals of all nonzero rational isotropic subspaces vanish: for every
`g ∈ G(s)` and every nonzero `X : Matrix ι ι E` with `Xᴴ * V.gram * X = 0`, the integral of
`v ↦ F (g * v)` over `(Γ_{V · g} ∩ N_X) \ N_X` vanishes against the cutoff Haar measure. -/
structure IsCuspidal [MeasurableSpace (adelicUnitaryGroup E s)]
    [BorelSpace (adelicUnitaryGroup E s)]
    (V : FramedHermitianSpace E s) (F : adelicUnitaryGroup E s → ℂ) : Prop where
  /-- `F` is continuous. -/
  continuous : Continuous F
  /-- `F` is left invariant under the rational points `Γ_V`. -/
  rationalPoint_mul : ∀ γ ∈ V.rationalPoints, ∀ g, F (γ * g) = F g
  /-- The constant term along the unipotent radical of every nonzero rational isotropic subspace
  vanishes. -/
  integral_radical_eq_zero (g : adelicUnitaryGroup E s) (X : Matrix ι ι E) (hX : X ≠ 0)
      (hXX : Xᴴ * V.gram * X = 0) :
      letI : LocallyCompactSpace
          (adelicUnipotentRadical s ((MulOpposite.op g • V).adelicFrameInvMul X)) :=
        isClosed_adelicUnipotentRadical.locallyCompactSpace
      ∫ v : adelicUnipotentRadical s ((MulOpposite.op g • V).adelicFrameInvMul X),
        F (g * (v : adelicUnitaryGroup E s))
        ∂(((MulOpposite.op g • V).rationalPoints.subgroupOf _).cutoffMeasure Measure.haar) = 0

/-- Left invariance under `Γ_V` transfers to left invariance of `x ↦ F (g * x)` under
`Γ_{V · g}`. -/
private theorem rationalPoint_mul_op_smul {V : FramedHermitianSpace E s}
    {F : adelicUnitaryGroup E s → ℂ} (hF : ∀ γ ∈ V.rationalPoints, ∀ x, F (γ * x) = F x)
    (g : adelicUnitaryGroup E s) :
    ∀ γ ∈ (MulOpposite.op g • V).rationalPoints, ∀ x, F (g * (γ * x)) = F (g * x) := by
  intro γ hγ x
  obtain ⟨ν, rfl⟩ := ((MulOpposite.op g • V).rationalPoints_def ▸ hγ :
    γ ∈ (MulOpposite.op g • V).rationalEmbedding.range)
  rw [V.rationalEmbedding_op_smul g ν]
  have h := hF _ (V.rationalEmbedding_mem_rationalPoints ν) (g * x)
  simpa only [mul_assoc, mul_inv_cancel_left] using h

section Basic

variable [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
  {V : FramedHermitianSpace E s} {F F' : adelicUnitaryGroup E s → ℂ}

/-- The zero function is cuspidal. -/
@[simp]
theorem isCuspidal_zero (V : FramedHermitianSpace E s) : V.IsCuspidal 0 :=
  ⟨continuous_const, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ by simp⟩

/-- A scalar multiple of a cuspidal function is cuspidal. -/
theorem IsCuspidal.smul (hF : V.IsCuspidal F) (c : ℂ) : V.IsCuspidal (c • F) :=
  ⟨hF.continuous.const_smul c,
    fun γ hγ g ↦ by simp only [Pi.smul_apply, hF.rationalPoint_mul γ hγ g],
    fun g X hX hXX ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul,
        hF.integral_radical_eq_zero g X hX hXX, mul_zero]⟩

/-- The negative of a cuspidal function is cuspidal. -/
theorem IsCuspidal.neg (hF : V.IsCuspidal F) : V.IsCuspidal (-F) := by
  simpa only [neg_one_smul] using hF.smul (-1)

/-- The sum of two cuspidal functions is cuspidal. -/
theorem IsCuspidal.add (hF : V.IsCuspidal F) (hF' : V.IsCuspidal F') :
    V.IsCuspidal (F + F') := by
  refine ⟨hF.continuous.add hF'.continuous,
    fun γ hγ g ↦ by simp only [Pi.add_apply, hF.rationalPoint_mul γ hγ g,
      hF'.rationalPoint_mul γ hγ g], fun g X hX hXX ↦ ?_⟩
  let W := MulOpposite.op g • V
  let N := adelicUnipotentRadical s (W.adelicFrameInvMul X)
  have : LocallyCompactSpace N := isClosed_adelicUnipotentRadical.locallyCompactSpace
  let Λ : Subgroup N := W.rationalPoints.subgroupOf N
  have : DiscreteTopology Λ := Subgroup.discreteTopology_subgroupOf W.rationalPoints N
  obtain ⟨C, hC, hΛC⟩ :=
    W.exists_isCompact_rationalPoints_subgroupOf_adelicUnipotentRadical_mul_eq_univ hXX
  have hint {G : adelicUnitaryGroup E s → ℂ} (hG : V.IsCuspidal G) :
      Integrable (fun v : N ↦ G (g * (v : adelicUnitaryGroup E s)))
        (Λ.cutoffMeasure Measure.haar) :=
    Λ.integrable_cutoffMeasure_of_isCompact hC hΛC
      (hG.continuous.comp (continuous_const.mul continuous_subtypeVal)) fun γ hγ v ↦ by
        rw [Subgroup.coe_mul,
          rationalPoint_mul_op_smul hG.rationalPoint_mul g _ (Subgroup.mem_subgroupOf.1 hγ)]
  simp only [Pi.add_apply]
  rw [integral_add (hint hF) (hint hF'), hF.integral_radical_eq_zero g X hX hXX,
    hF'.integral_radical_eq_zero g X hX hXX, add_zero]

/-- The difference of two cuspidal functions is cuspidal. -/
theorem IsCuspidal.sub (hF : V.IsCuspidal F) (hF' : V.IsCuspidal F') :
    V.IsCuspidal (F - F') := by
  simpa only [sub_eq_add_neg] using hF.add hF'.neg

end Basic

section FormsAreCuspidal

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
  {μ : Measure (infiniteAdelicUnitaryGroup E s)} [μ.IsHaarMeasure]

/-- **Forms of an idempotent kernel are cuspidal.** Let `e` be an idempotent kernel on `G_∞(s)`
(in particular any cusp kernel). Then every form `F` of type `e` on `V` is cuspidal. -/
theorem isCuspidal_of_mem_formsOfType (V : FramedHermitianSpace E s)
    {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsIdempotentKernel e μ)
    {F : V.BoundedAutomorphicFunction} (hF : F ∈ V.formsOfType μ e) :
    V.IsCuspidal F := by
  refine ⟨F.continuous, fun γ hγ g ↦ F.rationalPoint_mul hγ g, fun g X hX hXX ↦ ?_⟩
  let W := MulOpposite.op g • V
  let N := adelicUnipotentRadical s (W.adelicFrameInvMul X)
  have : LocallyCompactSpace N := isClosed_adelicUnipotentRadical.locallyCompactSpace
  let Λ : Subgroup N := W.rationalPoints.subgroupOf N
  have : DiscreteTopology Λ := Subgroup.discreteTopology_subgroupOf W.rationalPoints N
  obtain ⟨C, hC, hΛC⟩ :=
    W.exists_isCompact_rationalPoints_subgroupOf_adelicUnipotentRadical_mul_eq_univ hXX
  set ν : Measure N := Λ.cutoffMeasure Measure.haar
  have : IsFiniteMeasure ν := Λ.isFiniteMeasure_cutoffMeasure_of_isCompact hC hΛC
  have : (Measure.haar : Measure N).IsMulRightInvariant :=
    Λ.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure
  let f (x : infiniteAdelicUnitaryGroup E s) (v : N) : ℂ :=
    F (g * ((v : adelicUnitaryGroup E s) * adelicUnitaryGroup.ofInfinite E s x))
  have hinvN (x : infiniteAdelicUnitaryGroup E s) (γ) (hγ : γ ∈ Λ) (v : N) :
      f x (γ * v) = f x v := by
    simp only [f, Subgroup.coe_mul, mul_assoc]
    exact rationalPoint_mul_op_smul (fun γ' hγ' y ↦ F.rationalPoint_mul hγ' y) g _
      (Subgroup.mem_subgroupOf.1 hγ) _
  let Ψ : infiniteAdelicUnitaryGroup E s →ᵇ ℂ :=
    .ofNormedAddCommGroup _
      (Λ.continuous_integral_cutoffMeasure_of_isCompact hC hΛC (f := f)
        (F.continuous.comp (continuous_const.mul ((continuous_subtypeVal.comp continuous_snd).mul
          ((adelicUnitaryGroup.continuous_ofInfinite s).comp continuous_fst)))) hinvN)
      (‖F‖ * ν.real univ) fun x ↦
        norm_integral_le_of_norm_le_const (.of_forall fun _ ↦ F.val.norm_coe_le_norm _)
  have hzero : Ψ 1 = 0 :=
    calc Ψ 1 = ∫ v : N, adelicUnitaryGroup.infiniteConv μ e F
            (g * ((v : adelicUnitaryGroup E s) * adelicUnitaryGroup.ofInfinite E s 1)) ∂ν := by
          rw [funext ((mem_formsOfType_iff F).1 hF he.integrable)]; rfl
      _ = ∫ x, e x * Ψ (1 * x) ∂μ := by
          rw [adelicUnitaryGroup.integral_infiniteConv_comp ν he.integrable
            (m := fun v : N ↦ g * ((v : adelicUnitaryGroup E s) *
              adelicUnitaryGroup.ofInfinite E s 1))
            (continuous_const.mul (continuous_subtypeVal.mul continuous_const)).measurable
            F.continuous.measurable (fun x ↦ F.val.norm_coe_le_norm x)]
          simp only [Ψ, ν, f, BoundedContinuousFunction.coe_ofNormedAddCommGroup, map_mul,
            mul_assoc]
      _ = 0 := he.integral_mul_eq_zero_of_adelicUnipotentRadical
          (by rw [W.map_fst_adelicFrameInvMul, W.pairing_rationalFrameCoords_fst,
            show W.gram = V.gram from rfl, hXX, Matrix.map_zero _ (map_zero _)])
          (W.map_fst_adelicFrameInvMul_ne_zero hX) Ψ (fun r hrN x ↦ by
            have := Λ.integral_cutoffMeasure_mul_right (μ := Measure.haar) ⟨_, hrN⟩ (F := f x)
              (F.continuous.comp (continuous_const.mul
                (continuous_subtypeVal.mul continuous_const))).measurable
              fun γ v ↦ hinvN x γ γ.property v
            simpa only [Ψ, f, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Subgroup.coe_mul,
              map_mul, mul_assoc] using this) 1
  simpa only [Ψ, f, BoundedContinuousFunction.coe_ofNormedAddCommGroup, map_one, mul_one] using
    hzero

end FormsAreCuspidal

section CuspBound

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- **Explicit oscillation bound high in a cusp for cuspidal functions.** Let `F` be cuspidal for
`V` and right invariant under the principal level `K(M)`. Let `N ≠ 0` lie in the different of `E`
and `0 ≤ δ ≤ 1`. If `λ(V · g) < (δ / (M · cuspConst E ι N ^ 2)) ^ |ι|` (which forces `M ≠ 0` and
`0 < δ`), then `‖F g‖` is at most the oscillation of `F` at `g` under real right translations
within `δ` of the identity at every infinite place. -/
theorem IsCuspidal.norm_le_of_firstMinimum_lt
    [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
    {V : FramedHermitianSpace E s} {F : adelicUnitaryGroup E s → ℂ} (hF : V.IsCuspidal F)
    {N : ℕ} (hN : N ≠ 0) (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    {M : ℕ} (hlevel : ∀ k ∈ principalUnitaryLevel E ι (Ideal.span {(M : 𝓞 E)}),
      ∀ x, F (x * adelicUnitaryGroup.ofFinite E s k) = F x)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) {g : adelicUnitaryGroup E s} {C : ℝ}
    (hshort : (MulOpposite.op g • V).firstMinimum <
      (δ / (M * cuspConst E ι N ^ 2)) ^ Fintype.card ι)
    (hC : ∀ z : infiniteAdelicUnitaryGroup E s,
      (∀ w : InfinitePlace E,
        ‖((infiniteAdelicUnitaryGroup.proj s w z : GL ι ℂ) : Matrix ι ι ℂ) - 1‖ ≤ δ) →
      ‖F (g * adelicUnitaryGroup.ofInfinite E s z) - F g‖ ≤ C) :
    ‖F g‖ ≤ C := by
  let W := MulOpposite.op g • V
  obtain ⟨X, -, -, -, hX, hXX, -, -, -, -, -, -, -, -, hcover⟩ :=
    W.exists_covered_cusp_of_firstMinimum_lt hN hNd hδ hδ₁ hshort
  have hM : M ≠ 0 := by
    rintro rfl
    have hcard : Fintype.card ι ≠ 0 :=
      (Fintype.card_pos_iff.2 ⟨(Function.ne_iff.1 hX).choose⟩).ne'
    simp only [Nat.cast_zero, zero_mul, div_zero, zero_pow hcard] at hshort
    exact W.firstMinimum_pos.not_gt hshort
  let N_X := adelicUnipotentRadical s (W.adelicFrameInvMul X)
  have : LocallyCompactSpace N_X := isClosed_adelicUnipotentRadical.locallyCompactSpace
  let Λ : Subgroup N_X := W.rationalPoints.subgroupOf N_X
  have : DiscreteTopology Λ := Subgroup.discreteTopology_subgroupOf W.rationalPoints N_X
  have hJ := isUnitaryLevel_principalUnitaryLevel (E := E) (ι := ι)
    (N := Ideal.span {(M : 𝓞 E)}) (by simpa using hM)
  let K : Set (adelicUnitaryGroup E s) :=
    adelicUnitaryGroup.levelBox s δ (principalUnitaryLevel E ι (Ideal.span {(M : 𝓞 E)}))
  have hK : IsCompact K := adelicUnitaryGroup.isCompact_levelBox δ hJ.isCompact
  have hC₀ : IsCompact (Subtype.val ⁻¹' K : Set N_X) :=
    isClosed_adelicUnipotentRadical.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hΛC₀ : (Λ : Set N_X) * (Subtype.val ⁻¹' K) = Set.univ := Set.eq_univ_of_forall fun u ↦ by
    obtain ⟨γ, ⟨hγ_rat, hγ_rad⟩, hγu⟩ := hcover u u.property
    let γ' : N_X := ⟨γ, hγ_rad⟩
    exact Set.mem_mul.2 ⟨γ'⁻¹, inv_mem (Subgroup.mem_subgroupOf.2 hγ_rat), γ' * u, hγu,
      inv_mul_cancel_left γ' u⟩
  refine Λ.norm_le_of_integral_cutoffMeasure_eq_zero (μ := Measure.haar) hC₀ hΛC₀
    (f := fun v : N_X ↦ F (g * (v : adelicUnitaryGroup E s)))
    (hF.continuous.comp (continuous_const.mul continuous_subtypeVal)).aestronglyMeasurable
    (fun γ hγ v ↦ by
      rw [Subgroup.coe_mul,
        rationalPoint_mul_op_smul hF.rationalPoint_mul g _ (Subgroup.mem_subgroupOf.1 hγ)])
    (hF.integral_radical_eq_zero g X hX hXX) fun v hv ↦ ?_
  have hsplit : g * (v : adelicUnitaryGroup E s) =
      g * adelicUnitaryGroup.ofInfinite E s (adelicUnitaryGroup.infinitePart E s v) *
        adelicUnitaryGroup.ofFinite E s (adelicUnitaryGroup.finitePart E s v) := by
    rw [mul_assoc, adelicUnitaryGroup.ofInfinite_mul_ofFinite,
      adelicUnitaryGroup.ofFinite_finitePart_mul_ofInfinite_infinitePart]
  rw [hsplit, hlevel _ (adelicUnitaryGroup.mem_levelBox.1 hv).2, dist_eq_norm]
  exact hC (adelicUnitaryGroup.infinitePart E s v) fun w ↦ by
    simpa only [← adelicUnitaryGroup.archMatrixAt_eq_coe_proj_infinitePart] using
      (adelicUnitaryGroup.mem_levelBox.1 hv).1 w

/-- **Explicit oscillation bound high in a cusp for forms of an idempotent kernel.** Let `e` be an
idempotent kernel on `G_∞(s)` (in particular any cusp kernel), and let `F` be a form of type `e`
and principal level `K(M)`. Let `N ≠ 0` lie in the different of `E` and `0 ≤ δ ≤ 1`. If
`λ(V · g) < (δ / (M · cuspConst E ι N ^ 2)) ^ |ι|`, then `‖F g‖` is at most the oscillation of
`F` at `g` under real right translations within `δ` of the identity at every infinite place. -/
theorem norm_le_of_firstMinimum_lt_of_mem_formsOfType
    [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [BorelSpace (infiniteAdelicUnitaryGroup E s)]
    {μ : Measure (infiniteAdelicUnitaryGroup E s)} [μ.IsHaarMeasure]
    (V : FramedHermitianSpace E s) {e : infiniteAdelicUnitaryGroup E s → ℂ}
    (he : IsIdempotentKernel e μ) {F : V.BoundedAutomorphicFunction} (hF : F ∈ V.formsOfType μ e)
    {N : ℕ} (hN : N ≠ 0) (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    {M : ℕ} (hlevel : ∀ k ∈ principalUnitaryLevel E ι (Ideal.span {(M : 𝓞 E)}),
      ∀ x, F (x * adelicUnitaryGroup.ofFinite E s k) = F x)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) {g : adelicUnitaryGroup E s} {C : ℝ}
    (hshort : (MulOpposite.op g • V).firstMinimum <
      (δ / (M * cuspConst E ι N ^ 2)) ^ Fintype.card ι)
    (hC : ∀ z : infiniteAdelicUnitaryGroup E s,
      (∀ w : InfinitePlace E,
        ‖((infiniteAdelicUnitaryGroup.proj s w z : GL ι ℂ) : Matrix ι ι ℂ) - 1‖ ≤ δ) →
      ‖F (g * adelicUnitaryGroup.ofInfinite E s z) - F g‖ ≤ C) :
    ‖F g‖ ≤ C := by
  let : MeasurableSpace (adelicUnitaryGroup E s) := borel _
  have : BorelSpace (adelicUnitaryGroup E s) := ⟨rfl⟩
  exact (V.isCuspidal_of_mem_formsOfType he hF).norm_le_of_firstMinimum_lt hN hNd hlevel hδ hδ₁
    hshort hC

end CuspBound

end TauCeti.FramedHermitianSpace
