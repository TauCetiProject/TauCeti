/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import TauCeti.Analysis.CStarAlgebra.Trace.Basic

/-!
# Lower semicontinuity, semifiniteness and density of traces

For a trace `τ : B → ℝ≥0∞` on a C⋆-algebra `B` (`TauCeti.IsTrace`) we consider three regularity
conditions:

* `τ` is **lower semicontinuous** when it is `LowerSemicontinuousOn` the positive cone `B₊` for
  the norm topology;
* `τ` is **semifinite** (`TauCeti.IsSemifinite`) when
  `τ(x) = sup{τ(y) : y ∈ B₊, y ≤ x, τ(y) < ∞}` for every `x ∈ B₊` (Dixmier 1963, Définition 2,
  p. 224);
* `τ` is **densely defined** (`TauCeti.IsDenselyDefined`) when `𝔪_τ⁺` is dense in `B₊`.

For a lower semicontinuous trace and an increasing sequence or net `xᵢ → x` of positive elements
converging in norm, `τ(xᵢ) → τ(x)` (`TauCeti.IsTrace.tendsto_comp_of_monotone`, Dixmier 1963,
Remarque 2, p. 225): the positive cone is closed, so `xᵢ ≤ x` and `τ(xᵢ) ≤ τ(x)` by monotonicity,
while lower semicontinuity at `x` gives the reverse inequality for the supremum. For every
`p ≥ 0`, the absolute moment `b ↦ τ(|b|^p)` is lower semicontinuous on all of `B`.
The case `p = 2` gives lower semicontinuity of `b ↦ τ(b⋆b)`.

## Main definitions

* `TauCeti.IsSemifinite`: semifinite traces.
* `TauCeti.IsDenselyDefined`: densely defined traces.

## Main results

* `TauCeti.IsTrace.iSup_eq_of_monotone`, `TauCeti.IsTrace.tendsto_comp_of_monotone`: continuity
  along increasing nets of positive elements of a lower semicontinuous trace.
* `TauCeti.IsTrace.tendsto_map_star_mul_mul`: for `d ∈ 𝔫_τ`, the compression `v ↦ τ(d⋆vd)` is
  continuous on `B₊`, for every trace `τ`.
* `LowerSemicontinuousOn.comp_abs_nnrpow` gives lower semicontinuity of `b ↦ τ(|b|^p)`.
* `TauCeti.lowerSemicontinuous_star_mul_self`: `x ↦ τ(x⋆x)` is lower semicontinuous.
* `LowerSemicontinuousOn.comp_nonUnitalStarAlgHom`: lower semicontinuity on the positive cone
  is preserved by pullback along star homomorphisms.
* `TauCeti.IsTrace.isSemifinite_of_lt_top`, `TauCeti.isDenselyDefined_of_lt_top`: traces finite
  on `B₊` are semifinite and densely defined.
* `TauCeti.IsDenselyDefined.mono`, `TauCeti.IsDenselyDefined.const_mul`: density passes to maps
  with a larger finite part and to finite multiples.

## References

* Jacques Dixmier, *Traces sur les C*-algèbres*, Ann. Inst. Fourier (Grenoble) 13 (1963),
  219–262. Chapitre I: Définition 2, p. 224; Remarque 2, p. 225.
-/

public section

open scoped ENNReal NNReal
open Filter Topology

namespace TauCeti

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : B → ℝ≥0∞}

/-- A trace is **semifinite** if `τ(x) = sup{τ(y) : y ∈ B₊, y ≤ x, τ(y) < ∞}` for every `x ∈ B₊`
(Dixmier 1963, Définition 2, p. 224). -/
def IsSemifinite (τ : B → ℝ≥0∞) : Prop :=
  ∀ ⦃x : B⦄, 0 ≤ x → τ x = ⨆ (y : B) (_ : 0 ≤ y ∧ y ≤ x ∧ τ y < ∞), τ y

/-- A trace is **densely defined** if its finite part `𝔪_τ⁺` is dense in `B₊`. -/
def IsDenselyDefined (τ : B → ℝ≥0∞) : Prop :=
  {x : B | 0 ≤ x} ⊆ closure (finitePart τ)

omit [StarOrderedRing B] in
/-- Unfolds `IsSemifinite`. -/
theorem isSemifinite_iff :
    IsSemifinite τ ↔ ∀ ⦃x : B⦄, 0 ≤ x → τ x = ⨆ (y : B) (_ : 0 ≤ y ∧ y ≤ x ∧ τ y < ∞), τ y :=
  Iff.rfl

omit [StarOrderedRing B] in
/-- Unfolds `IsDenselyDefined`. -/
theorem isDenselyDefined_iff : IsDenselyDefined τ ↔ {x : B | 0 ≤ x} ⊆ closure (finitePart τ) :=
  Iff.rfl

omit [StarOrderedRing B] in
/-- A map whose finite part contains that of a densely defined map is densely defined. -/
theorem IsDenselyDefined.mono {σ : B → ℝ≥0∞} (hτ : IsDenselyDefined τ)
    (h : finitePart τ ⊆ finitePart σ) : IsDenselyDefined σ :=
  hτ.trans (closure_mono h)

omit [StarOrderedRing B] in
/-- A multiple `c τ` of a densely defined map by `c ∈ [0, ∞)` is densely defined. -/
theorem IsDenselyDefined.const_mul (hd : IsDenselyDefined τ) (c : ℝ≥0) :
    IsDenselyDefined fun x ↦ (c : ℝ≥0∞) * τ x :=
  hd.mono fun _ hx ↦ mem_finitePart.2
    ⟨(mem_finitePart.1 hx).1, ENNReal.mul_lt_top ENNReal.coe_lt_top (mem_finitePart.1 hx).2⟩

omit [StarOrderedRing B] in
/-- A trace finite on `B₊` is densely defined. -/
theorem isDenselyDefined_of_lt_top (hfin : ∀ x : B, 0 ≤ x → τ x < ∞) : IsDenselyDefined τ :=
  fun x hx ↦ subset_closure (mem_finitePart.2 ⟨hx, hfin x hx⟩)

/-- Lower semicontinuity on the cone gives lower semicontinuity of every absolute moment. -/
theorem _root_.LowerSemicontinuousOn.comp_abs_nnrpow
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) (p : ℝ≥0) :
    LowerSemicontinuous fun b : B ↦ τ (CFC.abs b ^ p) := by
  rw [← lowerSemicontinuousOn_univ_iff]
  exact hlsc.comp ((CFC.continuousOn_nnrpow p).comp CFC.continuous_abs.continuousOn
    fun b _ ↦ CFC.abs_nonneg b) fun _ _ ↦ CFC.nnrpow_nonneg

/-- If `τ` is lower semicontinuous on `B₊`, then `x ↦ τ(x⋆x)` is lower semicontinuous on `B`. -/
theorem lowerSemicontinuous_star_mul_self (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) :
    LowerSemicontinuous fun x : B ↦ τ (star x * x) := by
  simpa only [CFC.abs_nnrpow_two] using hlsc.comp_abs_nnrpow 2

open scoped _root_.CStarAlgebra in
/-- The pullback `τ ∘ φ` of a map lower semicontinuous on `B₊` along a star homomorphism of
C⋆-algebras is lower semicontinuous on `A₊`. -/
theorem _root_.LowerSemicontinuousOn.comp_nonUnitalStarAlgHom {A F : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FunLike F A B]
    [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) (φ : F) :
    LowerSemicontinuousOn (τ ∘ φ) {x : A | 0 ≤ x} :=
  hlsc.comp (map_continuous φ).continuousOn fun _ hx ↦ map_nonneg φ hx

namespace IsTrace

/-- A trace finite on `B₊` is semifinite. -/
theorem isSemifinite_of_lt_top (hτ : IsTrace τ) (hfin : ∀ x : B, 0 ≤ x → τ x < ∞) :
    IsSemifinite τ :=
  fun x hx ↦ le_antisymm (le_iSup₂_of_le x ⟨hx, le_rfl, hfin x hx⟩ le_rfl)
    (iSup₂_le fun _ hy ↦ hτ.mono hy.1 hy.2.1)

/-- For a lower semicontinuous trace and an increasing net `xᵢ → x` of positive elements,
`τ(x) = sup τ(xᵢ)` (Dixmier 1963, Remarque 2, p. 225). -/
theorem iSup_eq_of_monotone (hτ : IsTrace τ) (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x})
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {f : ι → B} (hf : Monotone f)
    (hf₀ : ∀ i, 0 ≤ f i) {x : B} (hx : Tendsto f atTop (𝓝 x)) : ⨆ i, τ (f i) = τ x := by
  have hx₀ : 0 ≤ x := ge_of_tendsto' hx hf₀
  refine le_antisymm (iSup_le fun i ↦ hτ.mono (hf₀ i) (hf.ge_of_tendsto hx i)) ?_
  refine le_of_forall_lt fun y hy ↦ ?_
  have hxw : Tendsto f atTop (𝓝[{x | 0 ≤ x}] x) :=
    tendsto_nhdsWithin_iff.2 ⟨hx, Eventually.of_forall hf₀⟩
  obtain ⟨i, hi⟩ := ((hxw.eventually (hlsc x hx₀ y hy)).exists)
  exact hi.trans_le (le_iSup (fun i ↦ τ (f i)) i)

/-- **Continuity along increasing nets.** For a lower semicontinuous trace and an increasing net
`xᵢ → x` of positive elements, `τ(xᵢ) → τ(x)` (Dixmier 1963, Remarque 2, p. 225). -/
theorem tendsto_comp_of_monotone (hτ : IsTrace τ) (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x})
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {f : ι → B} (hf : Monotone f)
    (hf₀ : ∀ i, 0 ≤ f i) {x : B} (hx : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun i ↦ τ (f i)) atTop (𝓝 (τ x)) := by
  rw [← hτ.iSup_eq_of_monotone hlsc hf hf₀ hx]
  exact tendsto_atTop_iSup fun i j hij ↦ hτ.mono (hf₀ i) (hf hij)

/-- **Continuity of compressions.** For `d ∈ 𝔫_τ`, the map `v ↦ τ(d⋆vd)` is continuous on
`B₊`, being Lipschitz there (`TauCeti.IsTrace.map_star_mul_mul_le_add`). -/
theorem tendsto_map_star_mul_mul (hτ : IsTrace τ) {d : B} (hd : d ∈ sqIntegrable τ) {ι : Type*}
    {l : Filter ι} {v : ι → B} {w : B} (hv : ∀ᶠ i in l, 0 ≤ v i) (hvw : Tendsto v l (𝓝 w)) :
    Tendsto (fun i ↦ τ (star d * v i * d)) l (𝓝 (τ (star d * w * d))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hw : 0 ≤ w := ge_of_tendsto hvw hv
  have hC : τ (star d * d) ≠ ∞ := (mem_sqIntegrable.1 hd).ne
  have hfin : τ (star d * w * d) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := (‖w‖₊ : ℝ≥0∞) * τ (star d * d))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hC)
      ((hτ.map_star_mul_mul_le_add d hw le_rfl).trans_eq ?_)
    simp [hτ.map_zero]
  -- The Lipschitz constants `‖v i - w‖ τ(d⋆d)` tend to zero.
  have hε : Tendsto (fun i ↦ (‖v i - w‖₊ : ℝ≥0∞) * τ (star d * d)) l (𝓝 0) := by
    have h : Tendsto (fun i ↦ (‖v i - w‖₊ : ℝ≥0∞)) l (𝓝 0) := by
      rw [← ENNReal.coe_zero, ENNReal.tendsto_coe, ← NNReal.tendsto_coe]
      simpa using tendsto_iff_norm_sub_tendsto_zero.1 hvw
    simpa using ENNReal.Tendsto.mul_const h (Or.inr hC)
  rw [ENNReal.tendsto_nhds hfin]
  intro ε hε₀
  filter_upwards [hv, hε.eventually (Iic_mem_nhds (pos_iff_ne_zero.2 hε₀.ne'))] with i hvi hi
  refine ⟨tsub_le_iff_right.2 ?_, ?_⟩
  · calc τ (star d * w * d) ≤ τ (star d * v i * d) + ‖w - v i‖₊ * τ (star d * d) :=
          hτ.map_star_mul_mul_le_add d hw hvi
      _ ≤ τ (star d * v i * d) + ε := by
          rw [show ‖w - v i‖₊ = ‖v i - w‖₊ from NNReal.eq (norm_sub_rev _ _)]
          gcongr
  · exact (hτ.map_star_mul_mul_le_add d hvi hw).trans (by gcongr)

end IsTrace

end TauCeti
