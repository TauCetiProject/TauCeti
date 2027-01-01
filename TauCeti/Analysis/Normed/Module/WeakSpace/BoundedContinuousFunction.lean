/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.ContinuousMap
import TauCeti.Analysis.Normed.Module.WeakSpace.DoubleLimit
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.ContinuousMap.Bounded.StoneCech

/-!
# Weak compactness in the space of bounded continuous functions

Let `X` be a topological space and let `𝕜` be `ℝ` or `ℂ`. This file describes the relatively weakly
compact subsets of the Banach space `X →ᵇ 𝕜` through values at points of `X`, although not every
continuous linear functional on `X →ᵇ 𝕜` is given by a measure on `X`.

**Grothendieck's double-limit criterion** says that a bounded set `S` has weakly compact closure if
and only if `limₙ limₘ f n (x m) = limₘ limₙ f n (x m)` for all sequences `f` in `S` and `x` in a
given dense subset of `X` such that both iterated limits exist. It follows from the criterion for
`C(K, 𝕜)` with `K` the Stone–Čech compactification of `X`, in which `X` is dense.

The criterion is symmetric in functions and points. So if a function of two variables is given both
as a family `F : X → Y →ᵇ 𝕜` and as a family `G : Y → X →ᵇ 𝕜`, then `F` has relatively weakly
compact range exactly when `G` does, and it suffices to look at `F` on a dense subset of `X`. For
`F x y = G y x = f (x * y)`, with `f` a function on a topological group, this compares the left and
the right translates of `f`.

## Main declarations

* `BoundedContinuousFunction.iterated_limits_eval_eq_of_isCompact_closure_toWeakSpace`: iterated
  limits of point evaluations agree on relatively weakly compact sets.
* `BoundedContinuousFunction.isCompact_closure_toWeakSpace_iff_forall_tendsto`: Grothendieck's
  criterion.
* `BoundedContinuousFunction.isCompact_closure_toWeakSpace_range_comm`: the exchange of functions
  and points.
* `BoundedContinuousFunction.isCompact_closure_toWeakSpace_image_iff_range_of_dense`: restriction
  to a dense set of parameters.
* `BoundedContinuousFunction.isCompact_closure_toWeakSpace_mul`: the pointwise products of the
  elements of two relatively weakly compact sets form a relatively weakly compact set.

## References

* A. Grothendieck, *Critères de compacité dans les espaces fonctionnels généraux*,
  Amer. J. Math. 74 (1952), 168–186, Théorème 6.
* J. F. Berglund, H. D. Junghenn and P. Milnes, *Analysis on Semigroups*, Wiley (1989),
  Appendix A.
-/

public section

open Bornology Filter Set Topology
open scoped BoundedContinuousFunction Pointwise

namespace BoundedContinuousFunction

variable {X Y 𝕜 : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `S ⊆ X →ᵇ 𝕜` has weakly compact closure, then the iterated limits of `f n (x m)` agree
whenever they exist, for all families `f` in `S` and `x` in `X`. Here `𝕜` is any proper nontrivially
normed field. This is `IsCompact.iterated_limits_eq_of_closure_toWeakSpace` for the point
evaluations. -/
theorem iterated_limits_eval_eq_of_isCompact_closure_toWeakSpace [NontriviallyNormedField 𝕜]
    [ProperSpace 𝕜] {S : Set (X →ᵇ 𝕜)}
    (hS : IsCompact (closure (toWeakSpace 𝕜 (X →ᵇ 𝕜) '' S)))
    {ι κ : Type*} {l : Filter ι} [l.NeBot] {l' : Filter κ} [l'.NeBot] {f : ι → X →ᵇ 𝕜}
    (hf : ∀ n, f n ∈ S) {x : κ → X} {u : ι → 𝕜} {v : κ → 𝕜} {a b : 𝕜}
    (hu : ∀ n, Tendsto (fun m ↦ f n (x m)) l' (𝓝 (u n))) (ha : Tendsto u l (𝓝 a))
    (hv : ∀ m, Tendsto (fun n ↦ f n (x m)) l (𝓝 (v m))) (hb : Tendsto v l' (𝓝 b)) :
    a = b :=
  hS.iterated_limits_eq_of_closure_toWeakSpace hf (φ := fun m ↦ evalCLM 𝕜 (x m))
    (isBounded_iff_forall_norm_le.2 ⟨1, forall_mem_range.2 fun m ↦
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ by
        simpa using h.norm_coe_le_norm (x m)⟩) hu ha hv hb

variable [RCLike 𝕜]

/-- A set of bounded continuous functions is relatively weakly compact if and only if the set of
their extensions to the Stone–Čech compactification is. -/
private theorem isCompact_closure_toWeakSpace_image_stoneCech_iff {S : Set (X →ᵇ 𝕜)} :
    IsCompact (closure (toWeakSpace 𝕜 C(StoneCech X, 𝕜) ''
      (stoneCechLinearIsometryEquiv X 𝕜 𝕜 '' S))) ↔
      IsCompact (closure (toWeakSpace 𝕜 (X →ᵇ 𝕜) '' S)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.closure_toWeakSpace_image
    (stoneCechLinearIsometryEquiv X 𝕜 𝕜).toContinuousLinearEquiv.toContinuousLinearMap⟩
  simpa [image_image] using h.closure_toWeakSpace_image
    (stoneCechLinearIsometryEquiv X 𝕜 𝕜).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- **Grothendieck's double-limit criterion** for bounded continuous functions. Let `D` be a dense
subset of a topological space `X` and let `S ⊆ X →ᵇ 𝕜` be bounded. Then `S` has weakly compact
closure if and only if, for all sequences `f` in `S` and `x` in `D` such that the iterated limits
`limₙ limₘ f n (x m)` and `limₘ limₙ f n (x m)` both exist, these limits are equal. -/
theorem isCompact_closure_toWeakSpace_iff_forall_tendsto {D : Set X} (hD : Dense D)
    {S : Set (X →ᵇ 𝕜)} (hS : IsBounded S) :
    IsCompact (closure (toWeakSpace 𝕜 (X →ᵇ 𝕜) '' S)) ↔
      ∀ (f : ℕ → X →ᵇ 𝕜) (x : ℕ → X), (∀ n, f n ∈ S) → (∀ m, x m ∈ D) →
        ∀ (u v : ℕ → 𝕜) (a b : 𝕜),
          (∀ n, Tendsto (fun m ↦ f n (x m)) atTop (𝓝 (u n))) → Tendsto u atTop (𝓝 a) →
          (∀ m, Tendsto (fun n ↦ f n (x m)) atTop (𝓝 (v m))) → Tendsto v atTop (𝓝 b) →
          a = b := by
  refine ⟨fun h f x hf _ u v a b hu ha hv hb ↦
    iterated_limits_eval_eq_of_isCompact_closure_toWeakSpace h hf hu ha hv hb, fun h ↦ ?_⟩
  rw [← isCompact_closure_toWeakSpace_image_stoneCech_iff,
    (denseRange_stoneCechUnit.dense_image continuous_stoneCechUnit
      hD).isCompact_closure_toWeakSpace_iff_forall_tendsto
      ((stoneCechLinearIsometryEquiv X 𝕜 𝕜).lipschitzWith.isBounded_image hS)]
  intro F z hF hz u v a b hu ha hv hb
  choose f hf hfF using hF
  choose x hx hxz using hz
  simp only [← hfF, ← hxz, stoneCechLinearIsometryEquiv_apply_stoneCechUnit] at hu hv
  exact h f x hf hx u v a b hu ha hv hb

/-- If `S` and `T` are relatively weakly compact subsets of `X →ᵇ 𝕜`, then so is the set `S * T` of
products `f * g` with `f ∈ S` and `g ∈ T`. -/
theorem isCompact_closure_toWeakSpace_mul {S T : Set (X →ᵇ 𝕜)}
    (hS : IsCompact (closure (toWeakSpace 𝕜 (X →ᵇ 𝕜) '' S)))
    (hT : IsCompact (closure (toWeakSpace 𝕜 (X →ᵇ 𝕜) '' T))) :
    IsCompact (closure (toWeakSpace 𝕜 (X →ᵇ 𝕜) '' (S * T))) := by
  rw [← isCompact_closure_toWeakSpace_image_stoneCech_iff] at hS hT ⊢
  rw [← coe_stoneCechStarAlgEquiv] at hS hT ⊢
  rw [image_mul]
  exact ContinuousMap.isCompact_closure_toWeakSpace_mul hS hT

/-- If two families `F` and `G` in `X →ᵇ 𝕜` with the same index set have relatively weakly compact
ranges, then so does the family of products `F i * G i`. -/
theorem isCompact_closure_toWeakSpace_range_mul {ι : Type*} {F G : ι → X →ᵇ 𝕜}
    (hF : IsCompact (closure (toWeakSpace 𝕜 (X →ᵇ 𝕜) '' range F)))
    (hG : IsCompact (closure (toWeakSpace 𝕜 (X →ᵇ 𝕜) '' range G))) :
    IsCompact (closure (toWeakSpace 𝕜 (X →ᵇ 𝕜) '' range fun i ↦ F i * G i)) :=
  (isCompact_closure_toWeakSpace_mul hF hG).of_isClosed_subset isClosed_closure <|
    closure_mono <| image_mono <| range_subset_iff.2 fun i ↦
      mul_mem_mul (mem_range_self i) (mem_range_self i)

/-- Let `φ` be a family of continuous maps `Y → X`. If the families of compositions `f ∘ φ i` and
`g ∘ φ i` have relatively weakly compact ranges in `Y →ᵇ 𝕜`, then so does the family of compositions
`(f * g) ∘ φ i`. -/
theorem isCompact_closure_toWeakSpace_range_compContinuous_mul {ι : Type*} (φ : ι → C(Y, X))
    {f g : X →ᵇ 𝕜}
    (hf : IsCompact (closure (toWeakSpace 𝕜 (Y →ᵇ 𝕜) '' range fun i ↦ f.compContinuous (φ i))))
    (hg : IsCompact (closure (toWeakSpace 𝕜 (Y →ᵇ 𝕜) '' range fun i ↦ g.compContinuous (φ i)))) :
    IsCompact (closure (toWeakSpace 𝕜 (Y →ᵇ 𝕜) ''
      range fun i ↦ (f * g).compContinuous (φ i))) := by
  have h (i : ι) : (f * g).compContinuous (φ i) =
      f.compContinuous (φ i) * g.compContinuous (φ i) := by
    ext; simp
  simpa only [h] using isCompact_closure_toWeakSpace_range_mul hf hg

/-! ### Functions of two variables -/

section Swap

variable {F : X → Y →ᵇ 𝕜} {G : Y → X →ᵇ 𝕜}

/-- Let `F x y = G y x`. If `F` maps a dense set to a relatively weakly compact set, then `G` has
relatively weakly compact range. -/
private theorem isCompact_closure_toWeakSpace_range_of_image (hFG : ∀ x y, F x y = G y x)
    {D : Set X} (hD : Dense D) (h : IsCompact (closure (toWeakSpace 𝕜 (Y →ᵇ 𝕜) '' (F '' D)))) :
    IsCompact (closure (toWeakSpace 𝕜 (X →ᵇ 𝕜) '' range G)) := by
  have hb : IsBounded (F '' D) := (TauCeti.NormedSpace.isVonNBounded_toWeakSpace_iff 𝕜).1
    ((h.isVonNBounded 𝕜).subset subset_closure)
  obtain ⟨C, hC₀, hC⟩ := hb.exists_pos_norm_le
  have hG : IsBounded (range G) := isBounded_iff_forall_norm_le.2 ⟨C, forall_mem_range.2 fun y ↦
    (norm_le hC₀.le).2 fun x ↦ hD.induction (P := fun x ↦ ‖G y x‖ ≤ C) (fun x hx ↦ by
      rw [← hFG]
      exact ((F x).norm_coe_le_norm y).trans (hC _ (mem_image_of_mem F hx)))
      (isClosed_le (G y).continuous.norm continuous_const) x⟩
  refine (isCompact_closure_toWeakSpace_iff_forall_tendsto hD hG).2
    fun g x hg hx u v a b hu ha hv hb ↦ ?_
  choose y hy using hg
  simp only [← hy, ← hFG] at hu hv
  exact (iterated_limits_eval_eq_of_isCompact_closure_toWeakSpace h
    (fun m ↦ mem_image_of_mem F (hx m)) hv hb hu ha).symm

/-- **Exchange of functions and points.** Let a function of two variables be given as two families
of bounded continuous functions, `F x y = G y x`. Then `F` has relatively weakly compact range if
and only if `G` does. -/
theorem isCompact_closure_toWeakSpace_range_comm (hFG : ∀ x y, F x y = G y x) :
    IsCompact (closure (toWeakSpace 𝕜 (Y →ᵇ 𝕜) '' range F)) ↔
      IsCompact (closure (toWeakSpace 𝕜 (X →ᵇ 𝕜) '' range G)) := by
  simp only [← image_univ (f := F), ← image_univ (f := G)]
  constructor <;> intro h
  · simpa using isCompact_closure_toWeakSpace_range_of_image hFG dense_univ h
  · simpa using isCompact_closure_toWeakSpace_range_of_image (fun y x ↦ (hFG x y).symm) dense_univ h

/-- Let a function of two variables be given as two families of bounded continuous functions,
`F x y = G y x`, and let `D` be dense in the first variable. Then `F` has relatively weakly compact
range as soon as it maps `D` to a relatively weakly compact set. -/
theorem isCompact_closure_toWeakSpace_image_iff_range_of_dense (hFG : ∀ x y, F x y = G y x)
    {D : Set X} (hD : Dense D) :
    IsCompact (closure (toWeakSpace 𝕜 (Y →ᵇ 𝕜) '' (F '' D))) ↔
      IsCompact (closure (toWeakSpace 𝕜 (Y →ᵇ 𝕜) '' range F)) :=
  ⟨fun h ↦ (isCompact_closure_toWeakSpace_range_comm hFG).2
      (isCompact_closure_toWeakSpace_range_of_image hFG hD h),
    fun h ↦ h.of_isClosed_subset isClosed_closure
      (closure_mono (image_mono (image_subset_range F D)))⟩

end Swap

end BoundedContinuousFunction
