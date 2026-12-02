/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Tensoriality
public import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.LinearAlgebra.BilinearMap.Sum
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Operators linear over smooth functions are bounded on compact sets

Let `T` be an `ℝ`-linear operator from the smooth `k`-forms to the smooth `l`-forms on a
finite-dimensional Hausdorff manifold `M` with a continuous Riemannian metric. If `T` is linear
over smooth functions, it acts at each point `x` by a linear map `T_x` of the fibres
(`TauCeti.SmoothForm.fiberMap`). This file shows that these fibre maps are bounded uniformly on
compact sets, for the pointwise inner product of forms `⟨·, ·⟩_x`
(`TauCeti.alternatingFormInner`): for every compact `K` there is `C ≥ 0` with

`⟨T_x a, T_x a⟩_x ≤ C ⟨a, a⟩_x` for all `x ∈ K` and all `k`-forms `a` at `x`

(`TauCeti.SmoothForm.exists_alternatingFormInner_fiberMap_le`). For an operator from `k`-forms to
`k`-forms, the Cauchy–Schwarz inequality turns this into a bound on the quadratic form,
`|⟨T_x a, a⟩_x| ≤ C ⟨a, a⟩_x` (`TauCeti.SmoothForm.exists_abs_alternatingFormInner_fiberMap_le`).
This is the bound needed to treat a zeroth-order term, such as the Hessian term of the Witten
Laplacian, as a bounded perturbation in energy estimates.

The bound is local. Near a point `x₀`, choose smooth forms `αᵢ` whose values at `x₀` form a basis
of the fibre (`TauCeti.SmoothForm.exists_val_eq`). The squared lengths of `∑ᵢ cᵢ αᵢ(x)` and of
`T_x (∑ᵢ cᵢ αᵢ(x)) = ∑ᵢ cᵢ (T αᵢ)(x)` are quadratic forms in `c` whose coefficients are continuous
in `x`. On the unit sphere of coefficients the first is positive at `x₀`, hence bounded below by
some `ε > 0` near `x₀` by compactness of the sphere, and the second is bounded above. So near `x₀`
the `αᵢ(x)` are still a basis of the fibre and the bound holds with `C = B / ε`; a finite cover
of `K` gives the uniform bound. No trivialization of the bundle of forms is used: only the
continuity of the inner products of smooth forms enters.
-/

public section

noncomputable section

open Bundle Filter Function Set Topology
open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {k l : ℕ}

omit [T2Space M] in
/-- The squared length of `∑ᵢ cᵢ αᵢ(x)` is jointly continuous in `x` and the coefficients `c`. -/
private theorem continuous_alternatingFormInner_sum_smul {ι : Type*} [Fintype ι]
    (α : ι → SmoothForm I M ℝ k) :
    Continuous fun p : M × (ι → ℝ) ↦ alternatingFormInner (TangentSpace I p.1) k
      (∑ i, p.2 i • (α i).val p.1) (∑ i, p.2 i • (α i).val p.1) := by
  simp only [LinearMap.apply_sum_smul_sum_smul, smul_eq_mul]
  have hG (i j : ι) : Continuous fun x ↦
      alternatingFormInner (TangentSpace I x) k ((α i).val x) ((α j).val x) :=
    ((α i).isSmoothForm.of_le (by simp)).continuous_alternatingFormInner
      ((α j).isSmoothForm.of_le (by simp))
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    ((continuous_apply i).comp continuous_snd).mul (((continuous_apply j).comp
      continuous_snd).mul ((hG i j).comp continuous_fst))

/-- The squared length of `∑ᵢ cᵢ uᵢ` is homogeneous of degree two in `c`. -/
private theorem alternatingFormInner_sum_smul_smul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    (u : ι → V [⋀^Fin k]→L[ℝ] ℝ) (r : ℝ) (c : ι → ℝ) :
    alternatingFormInner V k (∑ i, (r • c) i • u i) (∑ i, (r • c) i • u i) =
      r ^ 2 * alternatingFormInner V k (∑ i, c i • u i) (∑ i, c i • u i) := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
    LinearMap.smul_apply]
  ring

/-- The local form of `TauCeti.SmoothForm.exists_alternatingFormInner_fiberMap_le`: the fibre maps
of `T` are uniformly bounded near each point. -/
private theorem eventually_alternatingFormInner_fiberMap_le
    {T : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l}
    (hT : ∀ (g : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ k), T (funSMulₗ g α) = funSMulₗ g (T α))
    (x₀ : M) :
    ∃ C, ∀ᶠ x in 𝓝 x₀, ∀ a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ,
      alternatingFormInner (TangentSpace I x) l (fiberMap x T hT a) (fiberMap x T hT a) ≤
        C * alternatingFormInner (TangentSpace I x) k a a := by
  -- Extend a basis of the fibre at `x₀` to smooth forms `αᵢ`, and compare the squared lengths of
  -- `∑ᵢ cᵢ αᵢ(x)` and of `T_x (∑ᵢ cᵢ αᵢ(x)) = ∑ᵢ cᵢ (T αᵢ)(x)`.
  let b := Module.finBasis ℝ (E [⋀^Fin k]→L[ℝ] ℝ)
  choose α hα using fun i ↦ exists_val_eq (I := I) x₀ (b i)
  have hTsum (x : M) (c : Fin _ → ℝ) :
      fiberMap x T hT (∑ i, c i • (α i).val x) = ∑ i, c i • (T (α i)).val x := by
    simp only [map_sum, map_smul, apply_eq_fiberMap hT]
  obtain ⟨C, hC⟩ := exists_eventually_forall_pos_and_le_mul
    (g := fun x c ↦ alternatingFormInner (TangentSpace I x) k
      (∑ i, c i • (α i).val x) (∑ i, c i • (α i).val x))
    (h := fun x c ↦ alternatingFormInner (TangentSpace I x) l
      (∑ i, c i • (T (α i)).val x) (∑ i, c i • (T (α i)).val x))
    (continuous_alternatingFormInner_sum_smul α) (continuous_alternatingFormInner_sum_smul _)
    (fun x r c ↦ alternatingFormInner_sum_smul_smul _ r c)
    (fun x r c ↦ alternatingFormInner_sum_smul_smul _ r c)
    (fun x c ↦ alternatingFormInner_self_nonneg _) (x₀ := x₀) fun c hc ↦ by
      -- At `x₀` the `αᵢ` form a basis, so `∑ᵢ cᵢ αᵢ(x₀) ≠ 0` for `c ≠ 0`.
      simp only [hα]
      refine lt_of_le_of_ne (alternatingFormInner_self_nonneg _) (Ne.symm ?_)
      rw [Ne, alternatingFormInner_self_eq_zero]
      exact fun h0 ↦ hc (funext ((Fintype.linearIndependent_iff.1 b.linearIndependent) c h0))
  refine ⟨C, hC.mono fun x hx ↦ ?_⟩
  -- Near `x₀` the `αᵢ(x)` are still linearly independent, hence a basis of the fibre at `x`.
  have hli : LinearIndependent ℝ fun i ↦ (α i).val x := by
    refine Fintype.linearIndependent_iff.2 fun c hc ↦ ?_
    by_contra! hne
    have hpos := (hx c (fun h0 ↦ by obtain ⟨i, hi⟩ := hne; exact hi (congrFun h0 i))).1
    simp [hc] at hpos
  -- `TangentSpace I x` is by definition `E`, so the fibre at `x` has the dimension of the model
  -- fibre `E [⋀^Fin k]→L[ℝ] ℝ` in which the basis `b` was chosen.
  have hdim : Fintype.card (Fin (Module.finrank ℝ (E [⋀^Fin k]→L[ℝ] ℝ))) =
      Module.finrank ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) := by
    rw [Fintype.card_fin]
    rfl
  have ha (a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
      a ∈ Submodule.span ℝ (range fun i ↦ (α i).val x) := by
    rw [hli.span_eq_top_of_card_eq_finrank' hdim]
    exact Submodule.mem_top
  intro a
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (ha a)
  rw [hTsum]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (hx c hc).2

/-- **Operators linear over smooth functions are bounded on compact sets**: if an `ℝ`-linear
operator `T` from smooth `k`-forms to smooth `l`-forms satisfies `T (g α) = g T α` for every smooth
function `g`, then on each compact set `K` its fibre maps `T_x` are uniformly bounded for the
pointwise inner product of forms: `⟨T_x a, T_x a⟩_x ≤ C ⟨a, a⟩_x` for all `x ∈ K`. -/
theorem exists_alternatingFormInner_fiberMap_le
    {T : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l}
    (hT : ∀ (g : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ k), T (funSMulₗ g α) = funSMulₗ g (T α))
    {K : Set M} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ,
      alternatingFormInner (TangentSpace I x) l (fiberMap x T hT a) (fiberMap x T hT a) ≤
        C * alternatingFormInner (TangentSpace I x) k a a := by
  refine hK.induction_on (p := fun s ↦ ∃ C, 0 ≤ C ∧ ∀ x ∈ s,
      ∀ a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ,
      alternatingFormInner (TangentSpace I x) l (fiberMap x T hT a) (fiberMap x T hT a) ≤
        C * alternatingFormInner (TangentSpace I x) k a a) ⟨0, le_rfl, by simp⟩
    (fun s t hst ⟨C, hC, h⟩ ↦ ⟨C, hC, fun x hx ↦ h x (hst hx)⟩)
    (fun s t ⟨C, hC, hs⟩ ⟨D, _, ht⟩ ↦ ⟨max C D, le_max_of_le_left hC, fun x hx a ↦ ?_⟩)
    fun x₀ _ ↦ ?_
  · have ha := alternatingFormInner_self_nonneg a (V := TangentSpace I x) (k := k)
    rcases hx with hx | hx
    · exact (hs x hx a).trans (mul_le_mul_of_nonneg_right (le_max_left C D) ha)
    · exact (ht x hx a).trans (mul_le_mul_of_nonneg_right (le_max_right C D) ha)
  · obtain ⟨C, hC⟩ := eventually_alternatingFormInner_fiberMap_le hT x₀
    refine ⟨{x | ∀ a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ,
      alternatingFormInner (TangentSpace I x) l (fiberMap x T hT a) (fiberMap x T hT a) ≤
        max C 0 * alternatingFormInner (TangentSpace I x) k a a}, mem_nhdsWithin_of_mem_nhds ?_,
      max C 0, le_max_right C 0, fun x hx ↦ hx⟩
    filter_upwards [hC] with x hx a
    exact (hx a).trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (alternatingFormInner_self_nonneg a))

/-- **The quadratic form of an operator linear over smooth functions is bounded on compact sets**:
if an `ℝ`-linear operator `T` on smooth `k`-forms satisfies `T (g α) = g T α` for every smooth
function `g`, then on each compact set `K`, `|⟨T_x a, a⟩_x| ≤ C ⟨a, a⟩_x` for all `x ∈ K`. -/
theorem exists_abs_alternatingFormInner_fiberMap_le
    {T : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ k}
    (hT : ∀ (g : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ k), T (funSMulₗ g α) = funSMulₗ g (T α))
    {K : Set M} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ,
      |alternatingFormInner (TangentSpace I x) k (fiberMap x T hT a) a| ≤
        C * alternatingFormInner (TangentSpace I x) k a a := by
  obtain ⟨C, hC, h⟩ := exists_alternatingFormInner_fiberMap_le hT hK
  refine ⟨√C, Real.sqrt_nonneg C, fun x hx a ↦ ?_⟩
  have ha := alternatingFormInner_self_nonneg a (V := TangentSpace I x) (k := k)
  calc |alternatingFormInner (TangentSpace I x) k (fiberMap x T hT a) a|
      ≤ √(alternatingFormInner (TangentSpace I x) k (fiberMap x T hT a) (fiberMap x T hT a)) *
          √(alternatingFormInner (TangentSpace I x) k a a) :=
        ContinuousAlternatingMap.abs_alternatingFormInner_le_sqrt_mul_sqrt _ _
    _ ≤ √(C * alternatingFormInner (TangentSpace I x) k a a) *
          √(alternatingFormInner (TangentSpace I x) k a a) := by
        gcongr
        exact h x hx a
    _ = √C * alternatingFormInner (TangentSpace I x) k a a := by
        rw [Real.sqrt_mul hC, mul_assoc, Real.mul_self_sqrt ha]

end TauCeti.SmoothForm
