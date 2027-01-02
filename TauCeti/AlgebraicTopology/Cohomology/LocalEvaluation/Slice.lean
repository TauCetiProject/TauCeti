/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.LocalEvaluation.Naturality

/-!
# Local evaluations of classes of the diagonal along the slices

Let `X` be a topological manifold of dimension `n`, oriented by `oX`, and let
`c ∈ Hⁿ(X × X, X × X ∖ Δ; V)` be a class supported on the diagonal. This file proves that the local
evaluation of `c` along the slice `x ↦ (x, x₀)` at `x₀` is a locally constant function of `x₀`.
Neither smoothness nor compactness of `X` is needed.

## Main results

* `TauCeti.HomologicalOrientation.isLocallyConstant_localEval_slice`: the local evaluations of a
  class of the diagonal along the slices are locally constant.

## References

* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics 139, Springer (1993),
  Chapter VI, §11.
-/

public section

noncomputable section

open CategoryTheory Filter Module Set Topology TopologicalSpace

namespace TauCeti

namespace HomologicalOrientation

variable {X EX : Type} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [FiniteDimensional ℝ EX] [ChartedSpace EX X] {n : ℕ} (oX : HomologicalOrientation X EX n)

/-- A parametrization of `X` by a ball of the model space, composed with a translation, has the same
local index at the centre of a smaller ball for every translation. -/
private theorem localIndex_comp_translation (hn : finrank ℝ EX = n)
    (oE : HomologicalOrientation EX EX n) {U V : Opens EX} {κ : C(V, X)}
    (hκ : Function.Injective κ) {u : ℤ}
    (hu : ∀ w, (oE.comap V.isOpenEmbedding').localIndex oX κ w = u) (τ : C(U, V)) (v : EX)
    (hτ : ∀ w : U, (τ w : EX) = w + v) (z : U) :
    (oE.comap U.isOpenEmbedding').localIndex oX (κ.comp τ) z = u := by
  have h₁ : (oE.comap U.isOpenEmbedding').localIndex (oE.comap V.isOpenEmbedding') τ z = 1 :=
    (oE.localIndex_comap oE hn U.isOpenEmbedding' V.isOpenEmbedding'
      (g := ContinuousMap.addRight v) (x := z) (.of_forall fun w ↦ (hτ w).symm)).trans
        (oE.localIndex_addRight hn v _)
  rw [(oE.comap U.isOpenEmbedding').localIndex_comp (oE.comap V.isOpenEmbedding') oX hn
    (f := τ) (g := κ) (eventually_nhdsWithin_of_forall fun w hw h ↦ hw (hκ h)), hu, h₁, mul_one]

/-- Two points of a ball of the model space, parametrizing `X` with constant local index, carry the
same local evaluation of a class of the diagonal along the slices through them, when the second is
within half the radius of the centre. -/
private theorem localEval_slice_eq_of_parametrization (hn : finrank ℝ EX = n)
    (oE : HomologicalOrientation EX EX n) (V : ModuleCat.{0} ℤ)
    (c : (TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n) {y₀ : EX} {r : ℝ} (hr : 0 < r)
    {B : Opens EX} (hB : (B : Set EX) = Metric.ball y₀ r) {κ : C(B, X)}
    (hκ : Function.Injective κ) {u : ℤˣ}
    (hu : ∀ w, (oE.comap B.isOpenEmbedding').localIndex oX κ w = u) (w₀ w₁ : B)
    (hw₀ : (w₀ : EX) = y₀) (hw₁ : ‖(w₁ : EX) - y₀‖ < r / 2) :
    oX.localEval V c ((ContinuousMap.id X).prodMk (.const X (κ w₀))) (κ w₀) =
      oX.localEval V c ((ContinuousMap.id X).prodMk (.const X (κ w₁))) (κ w₁) := by
  let U : Opens EX := ⟨Metric.ball y₀ (r / 2), Metric.isOpen_ball⟩
  let z : U := ⟨y₀, Metric.mem_ball_self (half_pos hr)⟩
  let v : EX := w₁ - y₀
  have hmem (w : U) (s : unitInterval) : (w : EX) + (s : ℝ) • v ∈ B := by
    have hw : ‖(w : EX) - y₀‖ < r / 2 := mem_ball_iff_norm.1 w.property
    have hs : ‖(s : ℝ) • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg s.property.1]
      exact mul_le_of_le_one_left (norm_nonneg v) s.property.2
    rw [← SetLike.mem_coe, hB, mem_ball_iff_norm, add_sub_right_comm]
    linarith [norm_add_le ((w : EX) - y₀) ((s : ℝ) • v)]
  let τ (s : unitInterval) : C(U, B) := ⟨fun w ↦ ⟨w + (s : ℝ) • v, hmem w s⟩, by fun_prop⟩
  let slice (x : X) : C(X, X × X) := (ContinuousMap.id X).prodMk (.const X x)
  have hz₀ : τ 0 z = w₀ := Subtype.ext <| by simp [τ, z, hw₀]
  have hz₁ : τ 1 z = w₁ := Subtype.ext <| by simp [τ, z, v]
  let G : ((slice (κ w₀)).comp (κ.comp (τ 0))).Homotopy
      ((slice (κ w₁)).comp (κ.comp (τ 1))) :=
    { toFun q := (κ (τ q.1 q.2), κ (τ q.1 z))
      continuous_toFun := by
        refine (κ.continuous.comp ?_).prodMk (κ.continuous.comp ?_) <;>
          refine Continuous.subtype_mk ?_ _ <;> fun_prop
      map_zero_left w := Prod.ext rfl (congrArg κ hz₀)
      map_one_left w := Prod.ext rfl (congrArg κ hz₁) }
  have h := (oE.comap U.isOpenEmbedding').localEval_eq_of_homotopy V c G (z := z)
    fun s w hw hdiag ↦ hw <| Subtype.ext <| add_right_cancel <| congrArg Subtype.val (hκ hdiag)
  have hslice (s : unitInterval) (x : X) (hx : κ (τ s z) = x) :
      (oE.comap U.isOpenEmbedding').localEval V c ((slice x).comp (κ.comp (τ s))) z =
        (u : ℤ) • oX.localEval V c (slice x) x := by
    have hx' : (κ.comp (τ s)) z = x := (ContinuousMap.comp_apply _ _ _).trans hx
    have hs : ∀ᶠ y in 𝓝[≠] ((κ.comp (τ s)) z), slice x y ∈ (diagonal X)ᶜ := by
      rw [hx']
      exact eventually_nhdsWithin_of_forall fun _ hy ↦ by simpa [slice] using hy
    rw [(oE.comap U.isOpenEmbedding').localEval_comp V c oX (κ.comp (τ s)) (slice x) hs,
      localIndex_comp_translation oX hn oE hκ hu (τ s) ((s : ℝ) • v) (fun _ ↦ rfl), hx']
  rw [hslice 0 _ (congrArg κ hz₀), hslice 1 _ (congrArg κ hz₁)] at h
  refine MulAction.injective u ?_
  simpa only [Units.smul_def] using h

/-- **The local evaluations of a class of the diagonal along the slices are locally constant.** For
`c ∈ Hⁿ(X × X, X × X ∖ Δ; V)`, the local evaluation of `c` along `x ↦ (x, x₀)` at `x₀` is a
locally constant function of `x₀`. -/
theorem isLocallyConstant_localEval_slice (hn : finrank ℝ EX = n) (V : ModuleCat.{0} ℤ)
    (c : (TopPair.ofSubset (X := TopCat.of (X × X)) (diagonal X)ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ V n) :
    IsLocallyConstant fun x₀ : X ↦
      oX.localEval V c ((ContinuousMap.id X).prodMk (.const X x₀)) x₀ := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x₀ ↦ ?_
  obtain ⟨oE⟩ := nonempty_of_simplyConnectedSpace (M := EX) hn
  let ψ := chartAt EX x₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ψ.open_target (ψ x₀) (mem_chart_target EX x₀)
  let B : Opens EX := ⟨Metric.ball (ψ x₀) r, Metric.isOpen_ball⟩
  let κ : C(B, X) := ⟨fun w ↦ ψ.symm w,
    ψ.continuousOn_symm.comp_continuous continuous_subtypeVal fun w ↦ hball w.property⟩
  have hκ : IsOpenEmbedding κ := ψ.symm.isOpenEmbedding_domRestrict Metric.isOpen_ball hball
  have : ConnectedSpace B := isConnected_iff_connectedSpace.1
    ((convex_ball (ψ x₀) r).isConnected (Metric.nonempty_ball.2 hr))
  obtain ⟨u, hu⟩ := (oE.comap B.isOpenEmbedding').exists_localIndex_eq_unit hn oX hκ
  filter_upwards [ψ.open_source.mem_nhds (mem_chart_source EX x₀),
    (ψ.continuousAt (mem_chart_source EX x₀)).eventually_mem
      (Metric.ball_mem_nhds (ψ x₀) (half_pos hr))] with x₁ hx₁ hy₁
  have h := localEval_slice_eq_of_parametrization oX hn oE V c hr (B := B) rfl hκ.injective hu
    ⟨ψ x₀, Metric.mem_ball_self hr⟩ ⟨ψ x₁, Metric.ball_subset_ball (half_le_self hr.le) hy₁⟩ rfl
    (mem_ball_iff_norm.1 hy₁)
  have h₀ : κ ⟨ψ x₀, Metric.mem_ball_self hr⟩ = x₀ := ψ.left_inv (mem_chart_source EX x₀)
  have h₁ : κ ⟨ψ x₁, Metric.ball_subset_ball (half_le_self hr.le) hy₁⟩ = x₁ := ψ.left_inv hx₁
  rw [h₀, h₁] at h
  exact h.symm

end HomologicalOrientation

end TauCeti
