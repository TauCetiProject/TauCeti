/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Group.FoelnerFilter
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.Dynamics.Ergodic.Action.AEInvariants
public import TauCeti.RepresentationTheory.Continuous.LpKoopman
import TauCeti.Algebra.Group.Action.Pointwise.Finset
import TauCeti.Analysis.InnerProductSpace.MeanErgodic.Foelner
import TauCeti.Dynamics.Ergodic.Action.AEInvariants.CondExp
import TauCeti.MeasureTheory.Group.Foelner.Basic
import TauCeti.MeasureTheory.Group.Foelner.Count
import TauCeti.RepresentationTheory.Continuous.LpKoopman.Invariants

/-!
# Mean ergodic theorems along Følner families

Let `M` be a left cancellative monoid acting on `X` and preserving a measure `μ`, and let `F i ⊆ M`
be finite sets, eventually nonempty along a filter `l`, with `|mF i ∆ F i| / |F i| → 0` for every
`m`. For `f ∈ L²(μ)` the averages

```text
x ↦ |F i|⁻¹ ∑_{m ∈ F i} f (m • x)
```

converge in `L²(μ)` to the `L²` conditional expectation `condExpL2` of `f` onto the invariant
σ-algebra `TauCeti.aeSMulInvariants M μ`, for any invariant measure `μ`. If `f` is also integrable
and `μ` is σ-finite on the invariant σ-algebra, as it is when `μ` is finite, then this limit is the
conditional expectation `μ[f | TauCeti.aeSMulInvariants M μ]`.

This is the mean ergodic theorem `ContRepresentation.tendsto_average_op_starProjection` for the
pullback representation `f ↦ f ∘ (m • ·)`, whose invariant vectors are the classes measurable for
the invariant σ-algebra. Values in a real Hilbert space are allowed.

For a group the hypothesis says that `F` is a Følner family for left translation and counting
measure. For the iterates of a map `T` it allows averages over any finite sets of times with
vanishing relative boundary, in particular over windows `{a i, …, a i + n i - 1}` with
`n i → ∞` and arbitrary starting points.

## Main results

* `TauCeti.tendsto_average_lpPullback_condExpL2`: convergence of the averages of the pullback
  operators on `L²`, for an arbitrary invariant measure.
* `IsFoelner.tendsto_average_lpKoopman_condExpL2`: the same for the Koopman representation of a
  group and a Følner family.
* `TauCeti.tendsto_eLpNorm_average_smul_sub_condExp`,
  `TauCeti.tendsto_eLpNorm_average_vadd_sub_condExp`: the form for integrable square-integrable
  functions, when `μ` is σ-finite on the invariant σ-algebra.
* `IsFoelner.tendsto_eLpNorm_average_smul_sub_condExp`,
  `IsFoelner.tendsto_eLpNorm_average_smul_sub_integral`: the case of a Følner family in a group,
  under the same hypotheses on `f` and `μ`, and of an ergodic action on a probability space, where
  the limit is `∫ f`.
* `MeasureTheory.MeasurePreserving.tendsto_eLpNorm_average_iterate_sub_condExp`,
  `MeasureTheory.MeasurePreserving.tendsto_eLpNorm_average_Ico_iterate_sub_condExp`: averages along
  finite sets of iterates, and along windows, of a map `T` preserving `μ`, when `μ` is σ-finite on
  the `T`-invariant σ-algebra.

## References

* D. Creutz, [*Ergodic Theory of Group
  Actions*](https://www.dcreutz.com/publications/Ergodic_Theory_of_Group_Actions.pdf), Theorem 12.2
  (for an ergodic action and a Følner sequence).
-/

public section

open Filter Finset MeasureTheory MulOpposite Topology
open scoped Pointwise symmDiff ENNReal

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {l : Filter ι}

/-! ## Convergence in the space `L²` -/

section L2

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- **Mean ergodic theorem for the pullback operators.** For a measure-preserving action of a left
cancellative monoid and finite sets `F i`, eventually nonempty, with vanishing relative boundaries,
the averages `|F i|⁻¹ ∑ m ∈ F i, C_m f` of the operators `C_m f = f ∘ (m • ·)` on `L²` converge to
the `L²` conditional expectation of `f` onto the invariant σ-algebra. No finiteness of `μ` is
needed. -/
theorem TauCeti.tendsto_average_lpPullback_condExpL2 {M : Type*} [Monoid M] [IsLeftCancelMul M]
    [DecidableEq M] [MulAction M X] {hμ : ∀ m : M, MeasurePreserving (m • ·) μ μ}
    {F : ι → Finset M} (hne : ∀ᶠ i in l, (F i).Nonempty)
    (hF : ∀ m : M, Tendsto (fun i ↦ (#((m • F i) ∆ F i) : ℝ) / #(F i)) l (𝓝 0)) (f : Lp E 2 μ) :
    Tendsto (fun i ↦ (#(F i) : 𝕜)⁻¹ • ∑ m ∈ F i, lpPullback 𝕜 E 2 μ hμ (op m) f) l
      (𝓝 (condExpL2 E 𝕜 (aeSMulInvariants_le (M := M) (μ := μ)) f : Lp E 2 μ)) := by
  rw [← starProjection_invariants_lpPullback (hμ := hμ)]
  exact (lpPullback 𝕜 E 2 μ hμ).tendsto_average_op_starProjection
    (fun m ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by simp) hne hF f

/-- **The Følner mean ergodic theorem for the Koopman representation.** For a measure-preserving
action of a group `G`, with `π(g) f = f ∘ (g⁻¹ • ·)` on `L²`, and a family `F` of finite subsets of
`G` that is Følner for left translation and counting measure, the averages
`|F i|⁻¹ ∑ g ∈ F i, π(g⁻¹) f` converge to the `L²` conditional expectation of `f` onto the invariant
σ-algebra. No finiteness of `μ` is needed. -/
theorem IsFoelner.tendsto_average_lpKoopman_condExpL2 {G : Type*} [Group G] [MeasurableSpace G]
    [MulAction G X] {hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ} {F : ι → Finset G}
    (hF : IsFoelner G Measure.count l fun i ↦ (F i : Set G)) (f : Lp E 2 μ) :
    Tendsto (fun i ↦ (#(F i) : 𝕜)⁻¹ • ∑ g ∈ F i, TauCeti.lpKoopman 𝕜 E 2 μ hμ g⁻¹ f) l
      (𝓝 (condExpL2 E 𝕜 (TauCeti.aeSMulInvariants_le (M := G) (μ := μ)) f : Lp E 2 μ)) := by
  rw [← TauCeti.starProjection_invariants_lpKoopman (hμ := hμ)]
  exact TauCeti.isUnitary_lpKoopman.tendsto_foelner_average_starProjection hF f

end L2

/-! ## Convergence for functions

The functions `f` take values in a real Hilbert space `E`. -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : X → E}

namespace TauCeti

/-- **Mean ergodic theorem for monoid actions.** For an action of a left cancellative monoid `M`
preserving a measure `μ` that is σ-finite on the invariant σ-algebra (for example a finite measure),
and finite sets `F i ⊆ M`, eventually nonempty, with `|mF i ∆ F i| / |F i| → 0` for every `m`, the
averages `x ↦ |F i|⁻¹ ∑ m ∈ F i, f (m • x)` of an integrable square-integrable `f` converge in `L²`
to its conditional expectation onto the invariant σ-algebra. -/
theorem tendsto_eLpNorm_average_smul_sub_condExp {M : Type*} [Monoid M] [IsLeftCancelMul M]
    [DecidableEq M] [MulAction M X] [MeasurableConstSMul M X] [SMulInvariantMeasure M X μ]
    [SigmaFinite (μ.trim (aeSMulInvariants_le (M := M) (μ := μ)))] {F : ι → Finset M}
    (hne : ∀ᶠ i in l, (F i).Nonempty)
    (hF : ∀ m : M, Tendsto (fun i ↦ (#((m • F i) ∆ F i) : ℝ) / #(F i)) l (𝓝 0))
    (hf : MemLp f 2 μ) (hfi : Integrable f μ) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ (#(F i) : ℝ)⁻¹ • ∑ m ∈ F i, f (m • x) -
      (μ[f | aeSMulInvariants M μ]) x) 2 μ) l (𝓝 0) := by
  have hμ (m : M) : MeasurePreserving (m • ·) μ μ := measurePreserving_smul m μ
  have h := tendsto_average_lpPullback_condExpL2 (𝕜 := ℝ) (hμ := hμ) hne hF (hf.toLp f)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h
  refine h.congr fun i ↦ eLpNorm_congr_ae ?_
  have hterm (m : M) : lpPullback ℝ E 2 μ hμ (op m) (hf.toLp f) =ᵐ[μ] fun x ↦ f (m • x) := by
    have h₁ := coeFn_lpPullback (𝕜 := ℝ) (hμ := hμ) (op m) (hf.toLp f)
    rw [unop_op] at h₁
    exact h₁.trans ((hμ m).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  have hsum : ⇑(∑ m ∈ F i, lpPullback ℝ E 2 μ hμ (op m) (hf.toLp f)) =ᵐ[μ]
      ∑ m ∈ F i, fun x ↦ f (m • x) :=
    (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun m _ ↦ hterm m)
  filter_upwards [hsum, Lp.coeFn_smul (#(F i) : ℝ)⁻¹
    (∑ m ∈ F i, lpPullback ℝ E 2 μ hμ (op m) (hf.toLp f)),
    hf.condExpL2_ae_eq_condExp' (𝕜 := ℝ) (aeSMulInvariants_le (M := M) (μ := μ)) hfi]
    with x h₁ h₂ h₃
  rw [Pi.sub_apply, h₂, Pi.smul_apply, h₁, h₃, Finset.sum_apply]

/-- **Mean ergodic theorem for additive monoid actions.** For an additive action of a left
cancellative additive monoid `A` preserving a measure `μ` that is σ-finite on the invariant
σ-algebra (for example a finite measure), and finite sets `F i ⊆ A`, eventually nonempty, with
`|(a + F i) ∆ F i| / |F i| → 0` for every `a`, the averages `x ↦ |F i|⁻¹ ∑ a ∈ F i, f (a +ᵥ x)` of
an integrable square-integrable `f` converge in `L²` to its conditional expectation onto the
invariant σ-algebra. -/
theorem tendsto_eLpNorm_average_vadd_sub_condExp {A : Type*} [AddMonoid A] [IsLeftCancelAdd A]
    [DecidableEq A] [AddAction A X] [MeasurableConstVAdd A X] [VAddInvariantMeasure A X μ]
    [SigmaFinite (μ.trim (aeVAddInvariants_le (M := A) (μ := μ)))] {F : ι → Finset A}
    (hne : ∀ᶠ i in l, (F i).Nonempty)
    (hF : ∀ a : A, Tendsto (fun i ↦ (#((a +ᵥ F i) ∆ F i) : ℝ) / #(F i)) l (𝓝 0))
    (hf : MemLp f 2 μ) (hfi : Integrable f μ) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ (#(F i) : ℝ)⁻¹ • ∑ a ∈ F i, f (a +ᵥ x) -
      (μ[f | aeVAddInvariants A μ]) x) 2 μ) l (𝓝 0) := by
  classical
  have hinv : aeSMulInvariants (Multiplicative A) μ = aeVAddInvariants A μ := by
    ext s
    simp [measurableSet_aeSMulInvariants, measurableSet_aeVAddInvariants, Multiplicative.forall]
  have : MeasurableConstSMul (Multiplicative A) X :=
    ⟨fun a ↦ by simpa only [toAdd_vadd] using measurable_const_vadd (α := X) a.toAdd⟩
  have : SMulInvariantMeasure (Multiplicative A) X μ :=
    ⟨fun a _ hs ↦ by
      simpa only [toAdd_vadd] using VAddInvariantMeasure.measure_preimage_vadd (μ := μ) a.toAdd hs⟩
  have : SigmaFinite (μ.trim (aeSMulInvariants_le (M := Multiplicative A) (μ := μ))) :=
    sigmaFiniteTrim_mono _ hinv.ge
  have h := tendsto_eLpNorm_average_smul_sub_condExp (M := Multiplicative A)
    (F := fun i ↦ (F i).map Multiplicative.ofAdd.toEmbedding) (by simpa using hne)
    (fun m ↦ (hF m.toAdd).congr fun i ↦ by
      rw [card_map, card_smul_finset_map_symmDiff (a := m.toAdd)]
      simp [ofAdd_add]) hf hfi
  simpa [hinv] using h

attribute [to_additive existing] tendsto_eLpNorm_average_smul_sub_condExp

end TauCeti

namespace IsFoelner

variable {G : Type*} [Group G] [MeasurableSpace G] [MulAction G X] [MeasurableConstSMul G X]
  {F : ι → Finset G}

/-- **The Følner mean ergodic theorem.** For an action of a group `G` preserving a measure `μ` that
is σ-finite on the invariant σ-algebra (for example a finite measure), and a family `F` of finite
subsets of `G` that is Følner for left translation and counting measure, the averages
`x ↦ |F i|⁻¹ ∑ g ∈ F i, f (g • x)` of an integrable square-integrable `f` converge in `L²` to its
conditional expectation onto the invariant σ-algebra. -/
@[to_additive /-- **The Følner mean ergodic theorem.** For an action of an additive group `G`
preserving a measure `μ` that is σ-finite on the invariant σ-algebra (for example a finite measure),
and a family `F` of finite subsets of `G` that is Følner for left translation and counting measure,
the averages `x ↦ |F i|⁻¹ ∑ g ∈ F i, f (g +ᵥ x)` of an integrable square-integrable `f` converge in
`L²` to its conditional expectation onto the invariant σ-algebra. -/]
theorem tendsto_eLpNorm_average_smul_sub_condExp [SMulInvariantMeasure G X μ]
    [SigmaFinite (μ.trim (TauCeti.aeSMulInvariants_le (M := G) (μ := μ)))]
    (hF : IsFoelner G Measure.count l fun i ↦ (F i : Set G)) (hf : MemLp f 2 μ)
    (hfi : Integrable f μ) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ (#(F i) : ℝ)⁻¹ • ∑ g ∈ F i, f (g • x) -
      (μ[f | TauCeti.aeSMulInvariants G μ]) x) 2 μ) l (𝓝 0) := by
  classical
  exact TauCeti.tendsto_eLpNorm_average_smul_sub_condExp
    (hF.eventually_nonempty.mono fun _ h ↦ coe_nonempty.1 h)
    hF.tendsto_card_smul_symmDiff_div_card hf hfi

/-- **The Følner mean ergodic theorem for an ergodic action.** For an ergodic action of a group `G`
preserving a probability measure `μ` and a family `F` of finite subsets of `G` that is Følner for
left translation and counting measure, the averages `x ↦ |F i|⁻¹ ∑ g ∈ F i, f (g • x)` of
`f ∈ L²(μ)` converge in `L²` to the constant `∫ f`. -/
@[to_additive /-- **The Følner mean ergodic theorem for an ergodic action.** For an ergodic action
of an additive group `G` preserving a probability measure `μ` and a family `F` of finite subsets of
`G` that is Følner for left translation and counting measure, the averages
`x ↦ |F i|⁻¹ ∑ g ∈ F i, f (g +ᵥ x)` of `f ∈ L²(μ)` converge in `L²` to the constant `∫ f`. -/]
theorem tendsto_eLpNorm_average_smul_sub_integral [ErgodicSMul G X μ] [IsProbabilityMeasure μ]
    (hF : IsFoelner G Measure.count l fun i ↦ (F i : Set G)) (hf : MemLp f 2 μ) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ (#(F i) : ℝ)⁻¹ • ∑ g ∈ F i, f (g • x) - ∫ y, f y ∂μ) 2 μ) l
      (𝓝 0) := by
  refine (hF.tendsto_eLpNorm_average_smul_sub_condExp hf (hf.integrable one_le_two)).congr
    fun i ↦ eLpNorm_congr_ae ?_
  filter_upwards [TauCeti.condExp_aeSMulInvariants_ae_eq_integral G (μ := μ) f] with x hx
  rw [hx]

end IsFoelner

/-! ## Iterates of a map -/

namespace MeasureTheory.MeasurePreserving

variable {T : X → X}

/-- **Mean ergodic theorem along finite sets of iterates.** For a map `T` preserving a measure `μ`
that is σ-finite on the `T`-invariant σ-algebra (for example a finite measure), and finite sets
`F i ⊆ ℕ`, eventually nonempty, with `|(k + F i) ∆ F i| / |F i| → 0` for every `k`, the averages
`x ↦ |F i|⁻¹ ∑ n ∈ F i, f (T^[n] x)` of an integrable square-integrable `f` converge in `L²` to its
conditional expectation onto the `T`-invariant σ-algebra. -/
theorem tendsto_eLpNorm_average_iterate_sub_condExp (hT : MeasurePreserving T μ μ)
    [SigmaFinite (μ.trim (MeasurableSpace.invariants_le T))] {F : ι → Finset ℕ}
    (hne : ∀ᶠ i in l, (F i).Nonempty)
    (hF : ∀ k : ℕ, Tendsto (fun i ↦ (#((k +ᵥ F i) ∆ F i) : ℝ) / #(F i)) l (𝓝 0))
    (hf : MemLp f 2 μ) (hfi : Integrable f μ) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ (#(F i) : ℝ)⁻¹ • ∑ n ∈ F i, f (T^[n] x) -
      (μ[f | MeasurableSpace.invariants T]) x) 2 μ) l (𝓝 0) := by
  classical
  -- Mathlib has no lemma for the value of a product, which is the sum of the values by definition.
  have hval (a b : IterateMulAct T) : (a * b).val = a.val + b.val := rfl
  have : IsLeftCancelMul (IterateMulAct T) :=
    ⟨fun a b c h ↦ IterateMulAct.ext <| Nat.add_left_cancel (n := a.val) <| by
      rw [← hval, ← hval]
      exact congrArg IterateMulAct.val h⟩
  have := hT.measurable.measurableSMul₂_iterateMulAct
  have := hT.smulInvariantMeasure_iterateMulAct
  have : SigmaFinite (μ.trim (TauCeti.aeSMulInvariants_le (M := IterateMulAct T) (μ := μ))) :=
    sigmaFiniteTrim_mono _ (TauCeti.invariants_le_aeSMulInvariants_iterateMulAct T)
  let e : ℕ ↪ IterateMulAct T := ⟨.mk, fun _ _ h ↦ congrArg IterateMulAct.val h⟩
  have he (n : ℕ) : e n = .mk n := congrFun (Function.Embedding.coeFn_mk _ _) n
  have h := TauCeti.tendsto_eLpNorm_average_smul_sub_condExp (F := fun i ↦ (F i).map e)
    (by simpa using hne) (fun m ↦ (hF m.val).congr fun i ↦ by
      rw [card_map, card_smul_finset_map_symmDiff e (a := m.val) fun n ↦ IterateMulAct.ext ?_]
      simp [he, hval]) hf hfi
  refine h.congr fun i ↦ eLpNorm_congr_ae ?_
  filter_upwards [TauCeti.condExp_aeSMulInvariants_iterateMulAct_ae_eq_condExp_invariants
    hT.measurable hT.quasiMeasurePreserving f] with x hx
  simp only [hx, card_map, sum_map, he, IterateMulAct.mk_smul]

/-- **Mean ergodic theorem along windows of iterates.** For a map `T` preserving a measure `μ` that
is σ-finite on the `T`-invariant σ-algebra (for example a finite measure), arbitrary starting times
`a i` and lengths `n i → ∞`, the averages
`x ↦ (n i)⁻¹ ∑ k ∈ [a i, a i + n i), f (T^[k] x)` of an integrable square-integrable `f` converge in
`L²` to its conditional expectation onto the `T`-invariant σ-algebra. -/
theorem tendsto_eLpNorm_average_Ico_iterate_sub_condExp (hT : MeasurePreserving T μ μ)
    [SigmaFinite (μ.trim (MeasurableSpace.invariants_le T))] {a n : ι → ℕ}
    (hn : Tendsto n l atTop) (hf : MemLp f 2 μ) (hfi : Integrable f μ) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ (n i : ℝ)⁻¹ • ∑ k ∈ Ico (a i) (a i + n i), f (T^[k] x) -
      (μ[f | MeasurableSpace.invariants T]) x) 2 μ) l (𝓝 0) := by
  have h := hT.tendsto_eLpNorm_average_iterate_sub_condExp (l := l)
    (F := fun i ↦ Ico (a i) (a i + n i)) ?_ (fun k ↦ ?_) hf hfi
  · simpa using h
  · filter_upwards [hn.eventually_gt_atTop 0] with i hi
    simpa using hi
  · -- Translating a window by `k` moves at most `k` points out of it.
    refine squeeze_zero (fun i ↦ by positivity) (fun i ↦ ?_)
      ((tendsto_natCast_atTop_atTop.comp hn).const_div_atTop (2 * k : ℝ))
    have hsub : (k +ᵥ Ico (a i) (a i + n i)) \ Ico (a i) (a i + n i) ⊆
        Ico (a i + n i) (a i + n i + k) := by
      intro x hx
      simp only [Finset.mem_sdiff, mem_vadd_finset, mem_Ico, vadd_eq_add] at hx ⊢
      lia
    have hcard := card_le_card hsub
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hcard
    rw [card_vadd_finset_symmDiff, Nat.card_Ico, Nat.add_sub_cancel_left, Function.comp_apply]
    gcongr
    exact_mod_cast Nat.mul_le_mul_left 2 hcard

end MeasureTheory.MeasurePreserving
