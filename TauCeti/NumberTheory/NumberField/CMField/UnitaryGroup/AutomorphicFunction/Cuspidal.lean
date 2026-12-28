/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.FormOfType
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.CuspCovering
public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.Basic
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete

import TauCeti.MeasureTheory.Group.OrbitCutoff.MeanZero
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.CuspKernel.ConstantTerm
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
threshold `(δ / (M · κ(N)²)) ^ n` with `κ(N) = 8 f n · rd_E + 48 n⁶ f² N + 1`, for `0 ≤ δ ≤ 1` and
a positive integer `N` in the different of `E` — a cuspidal function of principal level `K(M)` is
bounded at `g` by its oscillation under real right translations within `δ` of the identity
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
    (V : FramedHermitianSpace E s) (F : adelicUnitaryGroup E s → ℂ) : Prop
    extends V.IsAutomorphicFunction F where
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

/-- For an automorphic function `F` and a rational isotropic matrix `X`, the cutoff Haar measure on
`(Γ_{V · g} ∩ N_X) \ N_X` is finite and `v ↦ F (g * v)` is integrable against it. -/
private theorem isFiniteMeasure_and_integrable_cutoffMeasure
    [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
    {V : FramedHermitianSpace E s} {F : adelicUnitaryGroup E s → ℂ}
    (hF : V.IsAutomorphicFunction F) (g : adelicUnitaryGroup E s) {X : Matrix ι ι E}
    (hXX : Xᴴ * V.gram * X = 0) :
    letI : LocallyCompactSpace
        (adelicUnipotentRadical s ((MulOpposite.op g • V).adelicFrameInvMul X)) :=
      isClosed_adelicUnipotentRadical.locallyCompactSpace
    let μ := (((MulOpposite.op g • V).rationalPoints.subgroupOf
      (adelicUnipotentRadical s ((MulOpposite.op g • V).adelicFrameInvMul X))).cutoffMeasure
        Measure.haar)
    IsFiniteMeasure μ ∧
      Integrable (fun v : adelicUnipotentRadical s ((MulOpposite.op g • V).adelicFrameInvMul X) ↦
        F (g * (v : adelicUnitaryGroup E s))) μ := by
  let W := MulOpposite.op g • V
  have hXX' : Xᴴ * W.gram * X = 0 := by rwa [V.gram_smul]
  let N := adelicUnipotentRadical s (W.adelicFrameInvMul X)
  have : LocallyCompactSpace N := isClosed_adelicUnipotentRadical.locallyCompactSpace
  let Λ : Subgroup N := W.rationalPoints.subgroupOf N
  have : DiscreteTopology Λ := Subgroup.discreteTopology_subgroupOf W.rationalPoints N
  obtain ⟨C, hC, hΛC⟩ :=
    W.exists_isCompact_rationalPoints_subgroupOf_adelicUnipotentRadical_mul_eq_univ hXX'
  exact ⟨Λ.isFiniteMeasure_cutoffMeasure_of_isCompact hC hΛC,
    Λ.integrable_cutoffMeasure_of_isCompact hC hΛC
      (hF.continuous.comp (continuous_const.mul continuous_subtypeVal)) fun γ hγ v ↦ by
        rw [Subgroup.coe_mul,
          rationalPoint_mul_op_smul (fun _ h ↦ hF.rationalPoint_mul h) g _
            (Subgroup.mem_subgroupOf.1 hγ)]⟩

section Basic

variable [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]
  {V : FramedHermitianSpace E s} {F F' : adelicUnitaryGroup E s → ℂ}

/-- The zero function is cuspidal. -/
@[simp]
theorem isCuspidal_zero (V : FramedHermitianSpace E s) : V.IsCuspidal 0 :=
  ⟨V.isAutomorphicFunction_const 0, fun _ _ _ _ ↦ by simp⟩

/-- A scalar multiple of a cuspidal function is cuspidal. -/
theorem IsCuspidal.smul (hF : V.IsCuspidal F) (c : ℂ) : V.IsCuspidal (c • F) :=
  ⟨hF.toIsAutomorphicFunction.map (continuous_const_smul c),
    fun g X hX hXX ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul,
        hF.integral_radical_eq_zero g X hX hXX, mul_zero]⟩

/-- The negative of a cuspidal function is cuspidal. -/
theorem IsCuspidal.neg (hF : V.IsCuspidal F) : V.IsCuspidal (-F) := by
  simpa only [neg_one_smul] using hF.smul (-1)

/-- The sum of two cuspidal functions is cuspidal. -/
theorem IsCuspidal.add (hF : V.IsCuspidal F) (hF' : V.IsCuspidal F') :
    V.IsCuspidal (F + F') := by
  refine ⟨hF.toIsAutomorphicFunction.map₂ hF'.toIsAutomorphicFunction continuous_add,
    fun g X hX hXX ↦ ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add
    (isFiniteMeasure_and_integrable_cutoffMeasure hF.toIsAutomorphicFunction g hXX).2
    (isFiniteMeasure_and_integrable_cutoffMeasure hF'.toIsAutomorphicFunction g hXX).2,
    hF.integral_radical_eq_zero g X hX hXX, hF'.integral_radical_eq_zero g X hX hXX, add_zero]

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
  -- The σ-algebra of `G(s)` is the Borel one, that of the instance `Subtype.instMeasurableSpace`.
  obtain rfl : ‹MeasurableSpace (adelicUnitaryGroup E s)› = Subtype.instMeasurableSpace :=
    BorelSpace.measurable_eq.trans
      (@BorelSpace.measurable_eq _ _ Subtype.instMeasurableSpace _).symm
  refine ⟨F.isAutomorphicFunction, fun g X hX hXX ↦ ?_⟩
  let W := MulOpposite.op g • V
  have hXX' : Xᴴ * W.gram * X = 0 := by rwa [V.gram_smul]
  let N := adelicUnipotentRadical s (W.adelicFrameInvMul X)
  have : LocallyCompactSpace N := isClosed_adelicUnipotentRadical.locallyCompactSpace
  let Λ : Subgroup N := W.rationalPoints.subgroupOf N
  have : DiscreteTopology Λ := Subgroup.discreteTopology_subgroupOf W.rationalPoints N
  have : IsFiniteMeasure (Λ.cutoffMeasure Measure.haar) :=
    (isFiniteMeasure_and_integrable_cutoffMeasure F.isAutomorphicFunction g hXX).1
  simpa only [map_one, mul_one] using he.integral_adelicUnipotentRadical_eq_zero
    (ν := Measure.haar) (Γ := Λ)
    (by rw [W.map_fst_adelicFrameInvMul, W.pairing_rationalFrameCoords_fst, hXX',
      Matrix.map_zero _ (map_zero _)])
    (W.map_fst_adelicFrameInvMul_ne_zero hX) F.val
    (funext ((mem_formsOfType_iff F).1 hF he.integrable)) g
    (fun γ hγ ↦ rationalPoint_mul_op_smul (fun _ hγ' y ↦ F.rationalPoint_mul hγ' y) g _
      (Subgroup.mem_subgroupOf.1 hγ)) 1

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
  have hM : M ≠ 0 := W.ne_zero_of_firstMinimum_lt_div_mul_pow hshort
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
        rationalPoint_mul_op_smul (fun _ h ↦ hF.rationalPoint_mul h) g _
          (Subgroup.mem_subgroupOf.1 hγ)])
    (hF.integral_radical_eq_zero g X hX (by rwa [V.gram_smul] at hXX)) fun v hv ↦ ?_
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
