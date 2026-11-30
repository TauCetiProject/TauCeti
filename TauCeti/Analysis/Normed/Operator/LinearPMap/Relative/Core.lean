/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearPMap.Relative.Bound
public import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Cores under relatively bounded perturbations

Let `V` be relatively bounded with respect to a partial linear map `A` between normed spaces:
`dom A ⊆ dom V` and `‖V x‖ ≤ a ‖x‖ + b ‖A x‖` on `dom A`. If `S` is a core of `A` and `A + V`
is closed, then `S` is a core of `A + V`
(`LinearPMap.HasCore.add_of_isRelativelyBounded`). No condition on the constants is needed: if
`x_n ∈ S` converge to `x ∈ dom A` with `A x_n → A x`, the relative bound applied to `x_n - x`
gives `V x_n → V x`, so `(A + V) x_n → (A + V) x`.

By the Kato–Rellich theorem (`IsSelfAdjoint.add_of_isRelativelyBounded`) this applies to a
self-adjoint `A` and a symmetric `V` with relative bound `b < 1`, and in particular to a bounded
self-adjoint `V` (`ContinuousLinearMap.isRelativelyBounded_toPMap`): every core of `A` is a core
of `A + V`.

## Main results

* `LinearPMap.IsRelativelyBounded.tendsto_apply`: an `A`-bounded `V` is continuous for the graph
  norm of `A`.
* `LinearPMap.HasCore.add_of_isRelativelyBounded`: cores of `A` are cores of a closed `A + V`.
* `LinearPMap.vadd_eq_add_toPMap_top`, `LinearPMap.HasCore.vadd_of_isClosed`: the same for a
  bounded perturbation written `T +ᵥ A`.
-/

public section

open Filter Topology

namespace LinearPMap

variable {𝕜 E F : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {A V : E →ₗ.[𝕜] F} {a b : ℝ}

/-- An `A`-bounded partial linear map is continuous for the graph norm of `A`: if `u n → x` and
`A (u n) → A x` along a filter, then `V (u n) → V x`. -/
theorem IsRelativelyBounded.tendsto_apply (h : V.IsRelativelyBounded A a b) {ι : Type*}
    {l : Filter ι} {u : ι → A.domain} {x : A.domain}
    (hu : Tendsto (fun i ↦ (u i : E)) l (𝓝 x)) (hAu : Tendsto (fun i ↦ A (u i)) l (𝓝 (A x))) :
    Tendsto (fun i ↦ V ⟨u i, h.domain_le (u i).property⟩) l
      (𝓝 (V ⟨x, h.domain_le x.property⟩)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hu hAu ⊢
  have hbound (i : ι) : ‖V ⟨u i, h.domain_le (u i).property⟩ - V ⟨x, h.domain_le x.property⟩‖ ≤
      a * ‖(u i : E) - x‖ + b * ‖A (u i) - A x‖ := by
    have hsub := h.norm_apply_le (u i - x)
    have hw : ‖((u i - x : A.domain) : E)‖ = ‖(u i : E) - x‖ := by rw [Submodule.coe_sub]
    have hAw : A (u i - x) = A (u i) - A x := map_sub ..
    have hV : V ⟨((u i - x : A.domain) : E), h.domain_le (u i - x).property⟩ =
        V ⟨u i, h.domain_le (u i).property⟩ - V ⟨x, h.domain_le x.property⟩ := by
      rw [← map_sub]
      rfl
    rw [hw, hAw, hV] at hsub
    exact hsub
  refine squeeze_zero (fun i ↦ norm_nonneg _) hbound ?_
  simpa using (hu.const_mul a).add (hAu.const_mul b)

/-- **Cores survive relatively bounded perturbations.** If `V` is relatively bounded with respect
to `A`, `S` is a core of `A` and `A + V` is closed, then `S` is a core of `A + V`. -/
theorem HasCore.add_of_isRelativelyBounded {S : Submodule 𝕜 E} (hS : A.HasCore S)
    (hAV : V.IsRelativelyBounded A a b) (hT : (A + V).IsClosed) : (A + V).HasCore S := by
  have hSle : S ≤ (A + V).domain := hAV.domain_add ▸ hS.le_domain
  rw [hT.hasCore_iff_graph_subset_closure hSle]
  intro p hp
  obtain ⟨x, hx₁, hx₂⟩ := (A + V).mem_graph_iff.1 hp
  obtain rfl : p = ((x : E), (A + V) x) := Prod.ext hx₁.symm hx₂.symm
  have hxA : (x : E) ∈ A.domain := hAV.domain_add ▸ x.property
  -- Approximate `(x, A x)` by points `(z n, A (z n))` with `z n ∈ S`.
  have hmem : ((x : E), A ⟨x, hxA⟩) ∈ _root_.closure ((A.domRestrict S).graph : Set (E × F)) :=
    hS.graph_subset_of_isClosed isClosed_closure subset_closure (A.mem_graph ⟨x, hxA⟩)
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
  choose z hz₁ hz₂ using fun n ↦ (A.domRestrict S).mem_graph_iff.1 (hp n)
  have hzS (n : ℕ) : (z n : E) ∈ S := (z n).property.1
  have hzA (n : ℕ) : (z n : E) ∈ A.domain := (z n).property.2
  have hzT (n : ℕ) : (z n : E) ∈ ((A + V).domRestrict S).domain := ⟨hzS n, hAV.domain_add ▸ hzA n⟩
  have hfst : Tendsto (fun n ↦ (z n : E)) atTop (𝓝 x) := by
    simpa only [hz₁] using hlim.fst_nhds
  have hsnd : Tendsto (fun n ↦ A ⟨z n, hzA n⟩) atTop (𝓝 (A ⟨x, hxA⟩)) := by
    refine (show Tendsto (fun n ↦ A.domRestrict S (z n)) atTop (𝓝 (A ⟨x, hxA⟩)) by
      simpa only [← hz₂] using hlim.snd_nhds).congr fun n ↦ ?_
    exact domRestrict_apply (x := z n) (y := ⟨(z n : E), hzA n⟩) rfl
  have hVlim := hAV.tendsto_apply (u := fun n ↦ ⟨z n, hzA n⟩) (x := ⟨x, hxA⟩) hfst hsnd
  refine mem_closure_of_tendsto (f := fun n ↦ ((z n : E), (A + V).domRestrict S ⟨z n, hzT n⟩))
    (hfst.prodMk_nhds ?_) (.of_forall fun n ↦ ((A + V).domRestrict S).mem_graph ⟨z n, hzT n⟩)
  have hx : (A + V) x = A ⟨x, hxA⟩ + V ⟨x, hAV.domain_le hxA⟩ := add_apply ..
  rw [hx]
  refine (hsnd.add hVlim).congr fun n ↦ ?_
  have hT' : (z n : E) ∈ (A + V).domain := hAV.domain_add ▸ hzA n
  exact ((domRestrict_apply (f := A + V)
    (x := (⟨z n, hzT n⟩ : ((A + V).domRestrict S).domain))
    (y := (⟨z n, hT'⟩ : (A + V).domain)) rfl).trans (add_apply ..)).symm

/-- Adding an everywhere defined linear map `T` to a partial linear map `A` by `T +ᵥ A` is the sum
`A + T` with `T` read as a partial map on `⊤`. -/
theorem vadd_eq_add_toPMap_top (T : E →ₗ[𝕜] F) (A : E →ₗ.[𝕜] F) :
    T +ᵥ A = A + T.toPMap ⊤ := by
  refine ext (inf_top_eq _).symm fun x hx hx' ↦ ?_
  rw [vadd_apply, add_apply, add_comm]
  rfl

section Bounded

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {A : E →ₗ.[𝕜] F}

/-- **Cores survive bounded perturbations.** If `T` is a bounded operator, `S` is a core of `A`
and `T +ᵥ A` is closed, then `S` is a core of `T +ᵥ A`. -/
theorem HasCore.vadd_of_isClosed {S : Submodule 𝕜 E} (hS : A.HasCore S) (T : E →L[𝕜] F)
    (hT : ((T : E →ₗ[𝕜] F) +ᵥ A).IsClosed) : ((T : E →ₗ[𝕜] F) +ᵥ A).HasCore S := by
  rw [vadd_eq_add_toPMap_top] at hT ⊢
  exact hS.add_of_isRelativelyBounded (T.isRelativelyBounded_toPMap le_top) hT

end Bounded

end LinearPMap
