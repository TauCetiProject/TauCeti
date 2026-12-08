/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Transport

/-!
# Homotopy invariance of orientation transport of Fredholm determinant lines

Along a path `T` of Fredholm operators between real Banach spaces, orientations of the
determinant lines `det (ker T t) ⊗ (det (F ⧸ range T t))^*` are transported by
`TauCeti.detLineOrientationTransport`. This file proves that the transport only depends on the
path up to homotopy relative to its endpoints.

Let `H : ℝ × ℝ → E →L[ℝ] F` be continuous and Fredholm on a rectangle
`[[s₀, s₁]] ×ˢ [[a, b]]`. Transporting an orientation of the determinant line at the corner
`H (s₀, a)` to the opposite corner `H (s₁, b)` along the left and top edges gives the same result
as transporting it along the bottom and right edges
(`TauCeti.detLineOrientationTransport_comm`). When the bottom and top edges are constant, that is,
when `H` is a homotopy of paths `t ↦ H (s₀, t)` and `t ↦ H (s₁, t)` relative to their endpoints,
the transports along the two paths agree (`TauCeti.detLineOrientationTransport_eq_of_homotopy`);
here the determinant lines of equal operators are identified by
`LinearMap.detLineCongrOfEq`, and transport along a path constant on the interval
of transport is this identification (`TauCeti.detLineOrientationTransport_eq_map_of_forall_eq`).

The proof is local. If a single kernel chart `ContinuousLinearMap.detLineChartEquiv` is valid
along a path, the transport keeps the reading of an orientation in that chart fixed
(`TauCeti.detLineOrientationTransport_detLineChartEquiv_symm`), so around a rectangle on which
one kernel chart is valid both ways of transporting read the same element of the chart. A
rectangle is cut into such small rectangles by two connectedness arguments: the set of `σ` for
which the law holds on `[[s₀, σ]] ×ˢ [[τ, τ']]` for all `τ'` near `τ` is open and closed in
`[[s₀, s₁]]`, since near each point of the edge at height `τ` there is a kernel chart; then the set
of `τ` for which the law holds on `[[s₀, s₁]] ×ˢ [[a, τ]]` is open and closed in `[[a, b]]`.
Small rectangles are combined by the concatenation and reversal laws of transport
(`TauCeti.detLineOrientationTransport_trans`, `TauCeti.detLineOrientationTransport_symm`).

## Main results

* `TauCeti.detLineOrientationTransport_detLineChartEquiv_symm`: transport within a kernel chart
  fixes the reading in the chart.
* `TauCeti.detLineOrientationTransport_eq_map_of_forall_eq`: transport along a path which is
  constant on the interval of transport is the identification of the determinant lines.
* `TauCeti.detLineOrientationTransport_comp_map_eq_map_comp_of_forall_eq`: commuting transports
  along two paths pass to paths pointwise equal to them.
* `TauCeti.detLineOrientationTransport_eq_map_of_comp_eq_of_forall_eq`: transport along a path
  that agrees with transport along a constant path is the identification of the determinant lines.
* `TauCeti.detLineOrientationTransport_comm`: transport around a rectangle commutes.
* `TauCeti.detLineOrientationTransport_eq_of_homotopy`,
  `TauCeti.detLineOrientationTransport_eq_of_homotopy_of_eq`: transport is invariant under
  homotopies relative to the endpoints.
* `TauCeti.detLineOrientationTransport_map_detLineCongrOfEq_of_eqOn`: transport along paths
  which agree on the interval of transport commutes with the identifications of the determinant
  lines of equal operators.
* `TauCeti.detLineOrientationTransport_comp_map_eq_of_eqOn`: the statement that transport along
  two paths depends only on the endpoints passes to paths agreeing with them on the interval of
  transport.
* `TauCeti.detLineOrientationTransport_comm_of_eqOn`: a commuting square of transports passes to
  paths agreeing with its sides on the intervals of transport.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
* A. Zinger, *The determinant line bundle for Fredholm operators: construction, properties, and
  classification*, Math. Scand. 118 (2016), 203–268, arXiv:1304.6368.
-/

public section

open Filter Set Topology ContinuousLinearMap TensorProduct Module

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

section Chart

variable {Λ G : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {D₂ : Λ →L[ℝ] F}
  {q : E × Λ →L[ℝ] G}

/-- **Orientation transport within a kernel chart.** If a kernel chart is valid along the whole
path, transport carries the orientation read in the chart as `w` at `T a` to the orientation read
in the chart as `w` at `T b`. -/
theorem detLineOrientationTransport_detLineChartEquiv_symm {T : ℝ → E →L[ℝ] F} {a b : ℝ}
    (hT : ContinuousOn T (uIcc a b)) (hF : ∀ t ∈ uIcc a b, IsFredholm (T t))
    (hq : ∀ t ∈ uIcc a b, (((T t).coprod D₂).prod q).IsInvertible)
    {w : TauCeti.detLine ℝ G ⊗[ℝ] Dual ℝ (TauCeti.detLine ℝ Λ)} (hw : w ≠ 0) :
    detLineOrientationTransport a b hT hF
        (rayOfNeZero ℝ ((detLineChartEquiv (T a) D₂ q (hq a left_mem_uIcc)).symm w)
          ((LinearEquiv.map_ne_zero_iff _).2 hw)) =
      rayOfNeZero ℝ ((detLineChartEquiv (T b) D₂ q (hq b right_mem_uIcc)).symm w)
        ((LinearEquiv.map_ne_zero_iff _).2 hw) := by
  classical
  -- The family read in the chart as `w` along the path.
  let v : ∀ t, (T t : E →ₗ[ℝ] F).detLine := fun t ↦
    if h : (((T t).coprod D₂).prod q).IsInvertible then (detLineChartEquiv (T t) D₂ q h).symm w
    else 0
  have hv (t : ℝ) (ht : t ∈ uIcc a b) : v t = (detLineChartEquiv (T t) D₂ q (hq t ht)).symm w :=
    dite_eq_left (hq t ht)
  have key := detLineOrientationTransport_rayOfNeZero hT hF
    (isDetLineCoherentOn_of_detLineChartEquiv_eq (v := v) hT hF hw fun t ht ↦
      ⟨hq t ht, by rw [hv t ht, LinearEquiv.apply_symm_apply]⟩)
  simp only [hv a left_mem_uIcc, hv b right_mem_uIcc] at key
  exact key

end Chart

section Constant

omit [CompleteSpace E] [CompleteSpace F] in
/-- A kernel chart reads an element of the determinant line of `A` and its image in the
determinant line of an equal operator `A'` alike. -/
private theorem detLineChartEquiv_detLineCongrOfEq {Λ G : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {D₂ : Λ →L[ℝ] F} {q : E × Λ →L[ℝ] G} {A A' : E →L[ℝ] F}
    (hAA' : A = A') (h : ((A.coprod D₂).prod q).IsInvertible)
    (h' : ((A'.coprod D₂).prod q).IsInvertible) (v : (A : E →ₗ[ℝ] F).detLine) :
    detLineChartEquiv A' D₂ q h' (LinearMap.detLineCongrOfEq (congrArg _ hAA') v) =
      detLineChartEquiv A D₂ q h v := by
  subst hAA'
  rw [LinearMap.detLineCongrOfEq_rfl, LinearEquiv.refl_apply]

/-- **Transport along a constant path.** If the path `T` is constant on the interval of
transport, transport from `a` to `b` is the identification of the determinant lines of the equal
operators `T a` and `T b`. -/
theorem detLineOrientationTransport_eq_map_of_forall_eq {T : ℝ → E →L[ℝ] F} {a b : ℝ}
    (hT : ContinuousOn T (uIcc a b)) (hF : ∀ t ∈ uIcc a b, IsFredholm (T t))
    (hTa : ∀ t ∈ uIcc a b, T t = T a) (o : Module.Ray ℝ (T a : E →ₗ[ℝ] F).detLine) :
    detLineOrientationTransport a b hT hF o =
      Module.Ray.map (LinearMap.detLineCongrOfEq (congrArg _ (hTa b right_mem_uIcc).symm)) o := by
  classical
  induction o using Module.Ray.ind with | h v₀ hv₀ => ?_
  -- The family of images of `v₀` in the determinant lines of the equal operators `T t`.
  let v : ∀ t, (T t : E →ₗ[ℝ] F).detLine := fun t ↦
    if ht : T t = T a then LinearMap.detLineCongrOfEq (congrArg _ ht.symm) v₀ else 0
  have hv (t : ℝ) (ht : t ∈ uIcc a b) :
      v t = LinearMap.detLineCongrOfEq (congrArg _ (hTa t ht).symm) v₀ :=
    dite_eq_left (hTa t ht)
  -- A kernel chart at `T a` is valid along the path and reads every member of the family as the
  -- reading of `v₀`.
  obtain ⟨S, hS, G, hG, q, U, -, haU, hinv⟩ := (hF a left_mem_uIcc).exists_isOpen_kernelChart
  have hq : (((T a).coprod S.subtypeL).prod q).IsInvertible := hinv _ haU
  have key := detLineOrientationTransport_rayOfNeZero hT hF
    (isDetLineCoherentOn_of_detLineChartEquiv_eq (v := v) hT hF
      ((LinearEquiv.map_ne_zero_iff (detLineChartEquiv (T a) S.subtypeL q hq)).2 hv₀)
      fun t ht ↦ ⟨by rw [hTa t ht]; exact hq, by
        rw [hv t ht]
        exact detLineChartEquiv_detLineCongrOfEq (hTa t ht).symm _ _ _⟩)
  have ha : v a = v₀ := by
    rw [hv a left_mem_uIcc, LinearMap.detLineCongrOfEq_rfl, LinearEquiv.refl_apply]
  simp only [ha, hv b right_mem_uIcc] at key
  rw [Module.Ray.map_apply, key]

/-- **Commuting transports along pointwise equal paths.** If transport along `T₁'` and along `T₂'`
commute with the identifications of the determinant lines of their equal operators at `a` and at
`b`, then so do transport along paths `T₁`, `T₂` pointwise equal to `T₁'`, `T₂'`. -/
theorem detLineOrientationTransport_comp_map_eq_map_comp_of_forall_eq
    {T₁ T₂ T₁' T₂' : ℝ → E →L[ℝ] F} (h₁ : ∀ t, T₁ t = T₁' t) (h₂ : ∀ t, T₂ t = T₂' t) {a b : ℝ}
    {hT₁ : ContinuousOn T₁ (uIcc a b)} {hF₁ : ∀ t ∈ uIcc a b, IsFredholm (T₁ t)}
    {hT₂ : ContinuousOn T₂ (uIcc a b)} {hF₂ : ∀ t ∈ uIcc a b, IsFredholm (T₂ t)}
    {hT₁' : ContinuousOn T₁' (uIcc a b)} {hF₁' : ∀ t ∈ uIcc a b, IsFredholm (T₁' t)}
    {hT₂' : ContinuousOn T₂' (uIcc a b)} {hF₂' : ∀ t ∈ uIcc a b, IsFredholm (T₂' t)}
    {ha : (T₁ a : E →ₗ[ℝ] F) = T₂ a} {hb : (T₁ b : E →ₗ[ℝ] F) = T₂ b}
    {ha' : (T₁' a : E →ₗ[ℝ] F) = T₂' a} {hb' : (T₁' b : E →ₗ[ℝ] F) = T₂' b}
    (h : detLineOrientationTransport a b hT₂' hF₂' ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq ha') =
      Module.Ray.map (LinearMap.detLineCongrOfEq hb') ∘ detLineOrientationTransport a b hT₁' hF₁') :
    detLineOrientationTransport a b hT₂ hF₂ ∘ Module.Ray.map (LinearMap.detLineCongrOfEq ha) =
      Module.Ray.map (LinearMap.detLineCongrOfEq hb) ∘ detLineOrientationTransport a b hT₁ hF₁ := by
  obtain rfl : T₁ = T₁' := funext h₁
  obtain rfl : T₂ = T₂' := funext h₂
  exact h

/-- **Transport that agrees with transport along a constant path.** Let `T'` be constant on the
interval of transport, and suppose transport from `a` to `b` along `T` agrees with transport along
`T'`, once the determinant lines of the equal operators at `a` and at `b` are identified. Then
transport along `T` is the identification of the determinant lines of the equal operators `T a`
and `T b`. -/
theorem detLineOrientationTransport_eq_map_of_comp_eq_of_forall_eq {T T' : ℝ → E →L[ℝ] F}
    {a b : ℝ} (hT : ContinuousOn T (uIcc a b)) (hF : ∀ t ∈ uIcc a b, IsFredholm (T t))
    (hT' : ContinuousOn T' (uIcc a b)) (hF' : ∀ t ∈ uIcc a b, IsFredholm (T' t))
    (hT'a : ∀ t ∈ uIcc a b, T' t = T' a) (ha : (T a : E →ₗ[ℝ] F) = T' a)
    (hb : (T b : E →ₗ[ℝ] F) = T' b)
    (h : detLineOrientationTransport a b hT' hF' ∘ Module.Ray.map (LinearMap.detLineCongrOfEq ha) =
      Module.Ray.map (LinearMap.detLineCongrOfEq hb) ∘ detLineOrientationTransport a b hT hF)
    (o : Module.Ray ℝ (T a : E →ₗ[ℝ] F).detLine) :
    detLineOrientationTransport a b hT hF o =
      Module.Ray.map (LinearMap.detLineCongrOfEq
        (ha.trans (hb.trans (congrArg _ (hT'a b right_mem_uIcc))).symm)) o := by
  have := congrFun h o
  rw [Function.comp_apply, Function.comp_apply,
    detLineOrientationTransport_eq_map_of_forall_eq _ _ hT'a] at this
  rw [← (Equiv.symm_apply_eq _).2 this, Module.Ray.map_symm, LinearMap.detLineCongrOfEq_symm]
  simp only [LinearMap.map_detLineCongrOfEq_map_detLineCongrOfEq]

end Constant

section Square

variable {H : ℝ × ℝ → E →L[ℝ] F}

/-- The commutation of orientation transport around the rectangle `[[σ, σ']] ×ˢ [[τ, τ']]`:
transport from the corner `(σ, τ)` along the left and top edges agrees with transport along the
bottom and right edges, whenever the operators are continuous and Fredholm along the edges. -/
private def SquareLaw (H : ℝ × ℝ → E →L[ℝ] F) (σ σ' τ τ' : ℝ) : Prop :=
  ∀ (hl : ContinuousOn (fun t ↦ H (σ, t)) (uIcc τ τ'))
    (hl' : ∀ t ∈ uIcc τ τ', IsFredholm (H (σ, t)))
    (hr : ContinuousOn (fun t ↦ H (σ', t)) (uIcc τ τ'))
    (hr' : ∀ t ∈ uIcc τ τ', IsFredholm (H (σ', t)))
    (hb : ContinuousOn (fun s ↦ H (s, τ)) (uIcc σ σ'))
    (hb' : ∀ s ∈ uIcc σ σ', IsFredholm (H (s, τ)))
    (ht : ContinuousOn (fun s ↦ H (s, τ')) (uIcc σ σ'))
    (ht' : ∀ s ∈ uIcc σ σ', IsFredholm (H (s, τ')))
    (o : Module.Ray ℝ (H (σ, τ) : E →ₗ[ℝ] F).detLine),
    detLineOrientationTransport (T := fun s ↦ H (s, τ')) σ σ' ht ht'
        (detLineOrientationTransport (T := fun t ↦ H (σ, t)) τ τ' hl hl' o) =
      detLineOrientationTransport (T := fun t ↦ H (σ', t)) τ τ' hr hr'
        (detLineOrientationTransport (T := fun s ↦ H (s, τ)) σ σ' hb hb' o)

/-- The law holds around a rectangle on which one kernel chart is valid, since transport along
each edge keeps the reading in the chart fixed. -/
private theorem squareLaw_of_kernelChart {Λ G : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {D₂ : Λ →L[ℝ] F} {q : E × Λ →L[ℝ] G} {σ σ' τ τ' : ℝ}
    (hq : ∀ x ∈ uIcc σ σ' ×ˢ uIcc τ τ', (((H x).coprod D₂).prod q).IsInvertible) :
    SquareLaw H σ σ' τ τ' := by
  intro hl hl' hr hr' hb hb' ht ht' o
  induction o using Module.Ray.ind with | h v₀ hv₀ => ?_
  have h₀ := hq (σ, τ) ⟨left_mem_uIcc, left_mem_uIcc⟩
  obtain ⟨w, rfl⟩ := (detLineChartEquiv (H (σ, τ)) D₂ q h₀).symm.surjective v₀
  have hw : w ≠ 0 := fun h ↦ hv₀ (by rw [h, map_zero])
  rw [detLineOrientationTransport_detLineChartEquiv_symm (T := fun t ↦ H (σ, t)) hl hl'
      (fun t ht ↦ hq _ ⟨left_mem_uIcc, ht⟩) hw,
    detLineOrientationTransport_detLineChartEquiv_symm (T := fun s ↦ H (s, τ')) ht ht'
      (fun s hs ↦ hq _ ⟨hs, right_mem_uIcc⟩) hw,
    detLineOrientationTransport_detLineChartEquiv_symm (T := fun s ↦ H (s, τ)) hb hb'
      (fun s hs ↦ hq _ ⟨hs, left_mem_uIcc⟩) hw,
    detLineOrientationTransport_detLineChartEquiv_symm (T := fun t ↦ H (σ', t)) hr hr'
      (fun t ht ↦ hq _ ⟨right_mem_uIcc, ht⟩) hw]

/-- The law holds around a rectangle of width zero. -/
private theorem squareLaw_self_left (σ τ τ' : ℝ) : SquareLaw H σ σ τ τ' := by
  intro hl hl' hr hr' hb hb' ht ht' o
  rw [detLineOrientationTransport_self, detLineOrientationTransport_self]
  rfl

/-- The law holds around a rectangle of height zero. -/
private theorem squareLaw_self_right (σ σ' τ : ℝ) : SquareLaw H σ σ' τ τ := by
  intro hl hl' hr hr' hb hb' ht ht' o
  rw [detLineOrientationTransport_self, detLineOrientationTransport_self]
  rfl

variable {s₀ s₁ a b : ℝ}

omit [CompleteSpace E] [CompleteSpace F] in
/-- Continuity along a vertical segment of the rectangle. -/
private theorem continuousOn_vertical (hH : ContinuousOn H (uIcc s₀ s₁ ×ˢ uIcc a b)) {σ τ τ' : ℝ}
    (hσ : σ ∈ uIcc s₀ s₁) (hτ : τ ∈ uIcc a b) (hτ' : τ' ∈ uIcc a b) :
    ContinuousOn (fun t ↦ H (σ, t)) (uIcc τ τ') :=
  hH.comp (Continuous.prodMk_right σ).continuousOn fun _ ht ↦ ⟨hσ, uIcc_subset_uIcc hτ hτ' ht⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- Continuity along a horizontal segment of the rectangle. -/
private theorem continuousOn_horizontal (hH : ContinuousOn H (uIcc s₀ s₁ ×ˢ uIcc a b))
    {σ σ' τ : ℝ} (hσ : σ ∈ uIcc s₀ s₁) (hσ' : σ' ∈ uIcc s₀ s₁) (hτ : τ ∈ uIcc a b) :
    ContinuousOn (fun s ↦ H (s, τ)) (uIcc σ σ') :=
  hH.comp (Continuous.prodMk_left τ).continuousOn fun _ hs ↦ ⟨uIcc_subset_uIcc hσ hσ' hs, hτ⟩

/-- **Horizontal concatenation.** The law around two rectangles side by side gives the law around
their union. -/
private theorem SquareLaw.trans_left (hH : ContinuousOn H (uIcc s₀ s₁ ×ˢ uIcc a b))
    (hF : ∀ x ∈ uIcc s₀ s₁ ×ˢ uIcc a b, IsFredholm (H x)) {σ σ' σ'' τ τ' : ℝ}
    (hσ : σ ∈ uIcc s₀ s₁) (hσ' : σ' ∈ uIcc s₀ s₁) (hσ'' : σ'' ∈ uIcc s₀ s₁)
    (hτ : τ ∈ uIcc a b) (hτ' : τ' ∈ uIcc a b)
    (h₁ : SquareLaw H σ σ' τ τ') (h₂ : SquareLaw H σ' σ'' τ τ') : SquareLaw H σ σ'' τ τ' := by
  intro hl hl' hr hr' hb hb' ht ht' o
  have hm := continuousOn_vertical hH hσ' hτ hτ'
  have hm' (t : ℝ) (htt : t ∈ uIcc τ τ') : IsFredholm (H (σ', t)) :=
    hF _ ⟨hσ', uIcc_subset_uIcc hτ hτ' htt⟩
  have hF₁ (t : ℝ) (σ₁ σ₂ : ℝ) (h₁ : σ₁ ∈ uIcc s₀ s₁) (h₂ : σ₂ ∈ uIcc s₀ s₁) (htt : t ∈ uIcc a b)
      (s : ℝ) (hs : s ∈ uIcc σ₁ σ₂) : IsFredholm (H (s, t)) :=
    hF _ ⟨uIcc_subset_uIcc h₁ h₂ hs, htt⟩
  rw [← detLineOrientationTransport_trans (T := fun s ↦ H (s, τ'))
      (continuousOn_horizontal hH hσ hσ' hτ') (continuousOn_horizontal hH hσ' hσ'' hτ') ht
      (hF₁ τ' σ σ' hσ hσ' hτ') (hF₁ τ' σ' σ'' hσ' hσ'' hτ') ht',
    h₁ hl hl' hm hm' (continuousOn_horizontal hH hσ hσ' hτ) (hF₁ τ σ σ' hσ hσ' hτ),
    h₂ hm hm' hr hr' (continuousOn_horizontal hH hσ' hσ'' hτ) (hF₁ τ σ' σ'' hσ' hσ'' hτ),
    detLineOrientationTransport_trans (T := fun s ↦ H (s, τ))
      (continuousOn_horizontal hH hσ hσ' hτ) (continuousOn_horizontal hH hσ' hσ'' hτ) hb
      (hF₁ τ σ σ' hσ hσ' hτ) (hF₁ τ σ' σ'' hσ' hσ'' hτ) hb']

/-- **Vertical concatenation.** The law around two rectangles one above the other gives the law
around their union. -/
private theorem SquareLaw.trans_right (hH : ContinuousOn H (uIcc s₀ s₁ ×ˢ uIcc a b))
    (hF : ∀ x ∈ uIcc s₀ s₁ ×ˢ uIcc a b, IsFredholm (H x)) {σ σ' τ τ' τ'' : ℝ}
    (hσ : σ ∈ uIcc s₀ s₁) (hσ' : σ' ∈ uIcc s₀ s₁) (hτ : τ ∈ uIcc a b) (hτ' : τ' ∈ uIcc a b)
    (hτ'' : τ'' ∈ uIcc a b)
    (h₁ : SquareLaw H σ σ' τ τ') (h₂ : SquareLaw H σ σ' τ' τ'') : SquareLaw H σ σ' τ τ'' := by
  intro hl hl' hr hr' hb hb' ht ht' o
  have hm := continuousOn_horizontal hH hσ hσ' hτ'
  have hm' (s : ℝ) (hs : s ∈ uIcc σ σ') : IsFredholm (H (s, τ')) :=
    hF _ ⟨uIcc_subset_uIcc hσ hσ' hs, hτ'⟩
  have hF₁ (s : ℝ) (τ₁ τ₂ : ℝ) (h₁ : τ₁ ∈ uIcc a b) (h₂ : τ₂ ∈ uIcc a b) (hs : s ∈ uIcc s₀ s₁)
      (t : ℝ) (htt : t ∈ uIcc τ₁ τ₂) : IsFredholm (H (s, t)) :=
    hF _ ⟨hs, uIcc_subset_uIcc h₁ h₂ htt⟩
  rw [← detLineOrientationTransport_trans (T := fun t ↦ H (σ, t))
      (continuousOn_vertical hH hσ hτ hτ') (continuousOn_vertical hH hσ hτ' hτ'') hl
      (hF₁ σ τ τ' hτ hτ' hσ) (hF₁ σ τ' τ'' hτ' hτ'' hσ) hl',
    h₂ (continuousOn_vertical hH hσ hτ' hτ'') (hF₁ σ τ' τ'' hτ' hτ'' hσ)
      (continuousOn_vertical hH hσ' hτ' hτ'') (hF₁ σ' τ' τ'' hτ' hτ'' hσ') hm hm' ht ht',
    h₁ (continuousOn_vertical hH hσ hτ hτ') (hF₁ σ τ τ' hτ hτ' hσ)
      (continuousOn_vertical hH hσ' hτ hτ') (hF₁ σ' τ τ' hτ hτ' hσ') hb hb' hm hm',
    detLineOrientationTransport_trans (T := fun t ↦ H (σ', t))
      (continuousOn_vertical hH hσ' hτ hτ') (continuousOn_vertical hH hσ' hτ' hτ'') hr
      (hF₁ σ' τ τ' hτ hτ' hσ') (hF₁ σ' τ' τ'' hτ' hτ'' hσ') hr']

/-- **Vertical reversal.** The law around a rectangle holds whichever horizontal edge is taken as
the bottom one. -/
private theorem SquareLaw.symm_right {σ σ' τ τ' : ℝ} (h : SquareLaw H σ σ' τ τ') :
    SquareLaw H σ σ' τ' τ := by
  intro hl hl' hr hr' hb hb' ht ht' o
  have hl₁ : ContinuousOn (fun t ↦ H (σ, t)) (uIcc τ τ') := uIcc_comm τ' τ ▸ hl
  have hl₁' : ∀ t ∈ uIcc τ τ', IsFredholm (H (σ, t)) := uIcc_comm τ' τ ▸ hl'
  have hr₁ : ContinuousOn (fun t ↦ H (σ', t)) (uIcc τ τ') := uIcc_comm τ' τ ▸ hr
  have hr₁' : ∀ t ∈ uIcc τ τ', IsFredholm (H (σ', t)) := uIcc_comm τ' τ ▸ hr'
  -- Write `o` as the transport of `p` from `τ` to `τ'` along the left edge.
  obtain ⟨p, rfl⟩ : ∃ p, detLineOrientationTransport (T := fun t ↦ H (σ, t)) τ τ' hl₁ hl₁' p = o :=
    ⟨_, detLineOrientationTransport_symm (T := fun t ↦ H (σ, t)) hl hl₁ hl' hl₁' o⟩
  rw [h hl₁ hl₁' hr₁ hr₁' ht ht' hb hb' p, detLineOrientationTransport_symm,
    detLineOrientationTransport_symm]

/-- Near every point `(σ, τ)` of the rectangle, the law holds around every rectangle with corner
`(σ, τ)` and the opposite corner close enough. -/
private theorem eventually_squareLaw (hH : ContinuousOn H (uIcc s₀ s₁ ×ˢ uIcc a b))
    (hF : ∀ x ∈ uIcc s₀ s₁ ×ˢ uIcc a b, IsFredholm (H x)) {σ τ : ℝ} (hσ : σ ∈ uIcc s₀ s₁)
    (hτ : τ ∈ uIcc a b) :
    ∃ δ > 0, ∀ σ' ∈ uIcc s₀ s₁, ∀ τ' ∈ uIcc a b, dist σ' σ < δ → dist τ' τ < δ →
      SquareLaw H σ σ' τ τ' ∧ SquareLaw H σ' σ τ τ' := by
  obtain ⟨S, hS, G, hG, q, U, hU, hxU, hinv⟩ := (hF (σ, τ) ⟨hσ, hτ⟩).exists_isOpen_kernelChart
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hH (σ, τ) ⟨hσ, hτ⟩).preimage_mem_nhdsWithin (hU.mem_nhds hxU))
  refine ⟨δ, hδ, fun σ' hσ' τ' hτ' hσσ' hττ' ↦ ?_⟩
  -- The rectangle with corners `(σ, τ)` and `(σ', τ')` lies in the `δ`-ball, where the kernel
  -- chart of `H (σ, τ)` is valid.
  have hsub {x y : ℝ} (hy : dist y x < δ) : uIcc x y ⊆ Metric.ball x δ :=
    (Real.ball_eq_Ioo x δ ▸ ordConnected_Ioo :).uIcc_subset (Metric.mem_ball_self hδ) hy
  have hq (x : ℝ × ℝ) (hx : x ∈ uIcc σ σ' ×ˢ uIcc τ τ') :
      (((H x).coprod S.subtypeL).prod q).IsInvertible := by
    refine hinv _ (hball ⟨?_, uIcc_subset_uIcc hσ hσ' hx.1, uIcc_subset_uIcc hτ hτ' hx.2⟩)
    rw [← ball_prod_same]
    exact ⟨hsub hσσ' hx.1, hsub hττ' hx.2⟩
  exact ⟨squareLaw_of_kernelChart hq, squareLaw_of_kernelChart (by rwa [uIcc_comm σ' σ])⟩

/-- **Thin strips.** The law holds around every rectangle spanning the whole width whose
horizontal edges are close enough. -/
private theorem eventually_squareLaw_strip (hH : ContinuousOn H (uIcc s₀ s₁ ×ˢ uIcc a b))
    (hF : ∀ x ∈ uIcc s₀ s₁ ×ˢ uIcc a b, IsFredholm (H x)) {τ : ℝ} (hτ : τ ∈ uIcc a b) :
    ∀ᶠ τ' in 𝓝[uIcc a b] τ, SquareLaw H s₀ s₁ τ τ' := by
  let P : ℝ → Prop := fun σ ↦ ∀ᶠ τ' in 𝓝[uIcc a b] τ, SquareLaw H s₀ σ τ τ'
  have hstep (σ : ℝ) (hσ : σ ∈ uIcc s₀ s₁) : ∀ᶠ σ' in 𝓝[uIcc s₀ s₁] σ, (P σ ↔ P σ') ∧
      (P σ' ↔ P σ) := by
    obtain ⟨δ, hδ, hsq⟩ := eventually_squareLaw hH hF hσ hτ
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds σ hδ)]
      with σ' hσ' hσσ'
    -- Paste the small rectangles between `σ` and `σ'` to the rectangles from `s₀`.
    have hP (σ₁ σ₂ : ℝ) (h₁ : σ₁ ∈ uIcc s₀ s₁) (h₂ : σ₂ ∈ uIcc s₀ s₁)
        (h₁₂ : ∀ᶠ τ' in 𝓝[uIcc a b] τ, SquareLaw H σ₁ σ₂ τ τ') : P σ₁ → P σ₂ := fun hP ↦ by
      filter_upwards [hP, h₁₂, self_mem_nhdsWithin] with τ' h h' hτ'
      exact h.trans_left hH hF left_mem_uIcc h₁ h₂ hτ hτ' h'
    have hsmall : ∀ᶠ τ' in 𝓝[uIcc a b] τ, SquareLaw H σ σ' τ τ' ∧ SquareLaw H σ' σ τ τ' := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds τ hδ)]
        with τ' hτ' hττ' using hsq σ' hσ' τ' hτ' hσσ' hττ'
    have h₁ := hP σ σ' hσ hσ' (hsmall.mono fun _ h ↦ h.1)
    have h₂ := hP σ' σ hσ' hσ (hsmall.mono fun _ h ↦ h.2)
    exact ⟨⟨h₁, h₂⟩, ⟨h₂, h₁⟩⟩
  have hP₀ : P s₀ := Eventually.of_forall fun τ' ↦ squareLaw_self_left s₀ τ τ'
  exact (isPreconnected_uIcc.induction₂' (fun x y ↦ P x ↔ P y) hstep
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) left_mem_uIcc right_mem_uIcc).1 hP₀

/-- The law holds around the whole rectangle. -/
private theorem squareLaw (hH : ContinuousOn H (uIcc s₀ s₁ ×ˢ uIcc a b))
    (hF : ∀ x ∈ uIcc s₀ s₁ ×ˢ uIcc a b, IsFredholm (H x)) : SquareLaw H s₀ s₁ a b := by
  let Q : ℝ → Prop := fun τ ↦ SquareLaw H s₀ s₁ a τ
  have hstep (τ : ℝ) (hτ : τ ∈ uIcc a b) : ∀ᶠ τ' in 𝓝[uIcc a b] τ, (Q τ ↔ Q τ') ∧
      (Q τ' ↔ Q τ) := by
    filter_upwards [eventually_squareLaw_strip hH hF hτ, self_mem_nhdsWithin] with τ' h hτ'
    have h₁ : Q τ → Q τ' := fun hQ ↦
      hQ.trans_right hH hF left_mem_uIcc right_mem_uIcc left_mem_uIcc hτ hτ' h
    have h₂ : Q τ' → Q τ := fun hQ ↦
      hQ.trans_right hH hF left_mem_uIcc right_mem_uIcc left_mem_uIcc hτ' hτ h.symm_right
    exact ⟨⟨h₁, h₂⟩, ⟨h₂, h₁⟩⟩
  exact (isPreconnected_uIcc.induction₂' (fun x y ↦ Q x ↔ Q y) hstep
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) left_mem_uIcc right_mem_uIcc).1
    (squareLaw_self_right s₀ s₁ a)

/-- **Orientation transport around a rectangle commutes.** For a family of operators `H` which is
continuous and Fredholm on the rectangle `[[s₀, s₁]] ×ˢ [[a, b]]`, transporting an orientation of
the determinant line of `H (s₀, a)` along the left edge `t ↦ H (s₀, t)` and then along the top
edge `s ↦ H (s, b)` agrees with transporting it along the bottom edge `s ↦ H (s, a)` and then
along the right edge `t ↦ H (s₁, t)`. -/
theorem detLineOrientationTransport_comm (hH : ContinuousOn H (uIcc s₀ s₁ ×ˢ uIcc a b))
    (hF : ∀ x ∈ uIcc s₀ s₁ ×ˢ uIcc a b, IsFredholm (H x))
    (o : Module.Ray ℝ (H (s₀, a) : E →ₗ[ℝ] F).detLine) :
    detLineOrientationTransport (T := fun s ↦ H (s, b)) s₀ s₁
        (hH.comp (Continuous.prodMk_left b).continuousOn fun _ hs ↦ ⟨hs, right_mem_uIcc⟩)
        (fun _ hs ↦ hF _ ⟨hs, right_mem_uIcc⟩)
        (detLineOrientationTransport (T := fun t ↦ H (s₀, t)) a b
          (hH.comp (Continuous.prodMk_right s₀).continuousOn fun _ ht ↦ ⟨left_mem_uIcc, ht⟩)
          (fun _ ht ↦ hF _ ⟨left_mem_uIcc, ht⟩) o) =
      detLineOrientationTransport (T := fun t ↦ H (s₁, t)) a b
        (hH.comp (Continuous.prodMk_right s₁).continuousOn fun _ ht ↦ ⟨right_mem_uIcc, ht⟩)
        (fun _ ht ↦ hF _ ⟨right_mem_uIcc, ht⟩)
        (detLineOrientationTransport (T := fun s ↦ H (s, a)) s₀ s₁
          (hH.comp (Continuous.prodMk_left a).continuousOn fun _ hs ↦ ⟨hs, left_mem_uIcc⟩)
          (fun _ hs ↦ hF _ ⟨hs, left_mem_uIcc⟩) o) :=
  squareLaw hH hF _ _ _ _ _ _ _ _ o

/-- **Homotopy invariance of orientation transport.** Let `H` be continuous and Fredholm on the
rectangle `[[s₀, s₁]] ×ˢ [[a, b]]`, and constant along its bottom and top edges: a homotopy from
the path `t ↦ H (s₀, t)` to the path `t ↦ H (s₁, t)` relative to the endpoints. Then transport
from `a` to `b` along the two paths agree, once the determinant lines of the equal operators at
their endpoints are identified by `LinearMap.detLineCongrOfEq`. -/
theorem detLineOrientationTransport_eq_of_homotopy (hH : ContinuousOn H (uIcc s₀ s₁ ×ˢ uIcc a b))
    (hF : ∀ x ∈ uIcc s₀ s₁ ×ˢ uIcc a b, IsFredholm (H x))
    (ha : ∀ s ∈ uIcc s₀ s₁, H (s, a) = H (s₀, a)) (hb : ∀ s ∈ uIcc s₀ s₁, H (s, b) = H (s₀, b))
    (o : Module.Ray ℝ (H (s₀, a) : E →ₗ[ℝ] F).detLine) :
    detLineOrientationTransport (T := fun t ↦ H (s₁, t)) a b
        (hH.comp (Continuous.prodMk_right s₁).continuousOn fun _ ht ↦ ⟨right_mem_uIcc, ht⟩)
        (fun _ ht ↦ hF _ ⟨right_mem_uIcc, ht⟩)
        (Module.Ray.map (LinearMap.detLineCongrOfEq (congrArg _ (ha s₁ right_mem_uIcc).symm)) o) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (congrArg _ (hb s₁ right_mem_uIcc).symm))
        (detLineOrientationTransport (T := fun t ↦ H (s₀, t)) a b
          (hH.comp (Continuous.prodMk_right s₀).continuousOn fun _ ht ↦ ⟨left_mem_uIcc, ht⟩)
          (fun _ ht ↦ hF _ ⟨left_mem_uIcc, ht⟩) o) := by
  have hbot := detLineOrientationTransport_eq_map_of_forall_eq (T := fun s ↦ H (s, a))
    (hH.comp (Continuous.prodMk_left a).continuousOn fun _ hs ↦ ⟨hs, left_mem_uIcc⟩)
    (fun _ hs ↦ hF _ ⟨hs, left_mem_uIcc⟩) ha
  have htop := detLineOrientationTransport_eq_map_of_forall_eq (T := fun s ↦ H (s, b))
    (hH.comp (Continuous.prodMk_left b).continuousOn fun _ hs ↦ ⟨hs, right_mem_uIcc⟩)
    (fun _ hs ↦ hF _ ⟨hs, right_mem_uIcc⟩) hb
  rw [← hbot, ← htop]
  exact (detLineOrientationTransport_comm hH hF o).symm

/-- **Homotopy invariance of orientation transport, for given paths.** Let `T₁` and `T₂` be paths
of operators, continuous and Fredholm between `a` and `b`, and let `H` be continuous and Fredholm
on the rectangle `[[s₀, s₁]] ×ˢ [[a, b]]`, equal to `T₁` along the edge `s = s₀` and to `T₂` along
the edge `s = s₁`, and constant along its bottom and top edges. Then transport from `a` to `b`
along `T₁` and along `T₂` agree, once the determinant lines of the equal operators at the
endpoints are identified by `LinearMap.detLineCongrOfEq`. -/
theorem detLineOrientationTransport_eq_of_homotopy_of_eq {T₁ T₂ : ℝ → E →L[ℝ] F}
    (hH : ContinuousOn H (uIcc s₀ s₁ ×ˢ uIcc a b))
    (hF : ∀ x ∈ uIcc s₀ s₁ ×ˢ uIcc a b, IsFredholm (H x)) (h₁ : ∀ t, H (s₀, t) = T₁ t)
    (h₂ : ∀ t, H (s₁, t) = T₂ t) (ha : ∀ s ∈ uIcc s₀ s₁, H (s, a) = H (s₀, a))
    (hb : ∀ s ∈ uIcc s₀ s₁, H (s, b) = H (s₀, b)) (hT₁ : ContinuousOn T₁ (uIcc a b))
    (hF₁ : ∀ t ∈ uIcc a b, IsFredholm (T₁ t)) (hT₂ : ContinuousOn T₂ (uIcc a b))
    (hF₂ : ∀ t ∈ uIcc a b, IsFredholm (T₂ t)) (hTa : (T₁ a : E →ₗ[ℝ] F) = T₂ a)
    (hTb : (T₁ b : E →ₗ[ℝ] F) = T₂ b) (o : Module.Ray ℝ (T₁ a : E →ₗ[ℝ] F).detLine) :
    detLineOrientationTransport a b hT₂ hF₂ (Module.Ray.map (LinearMap.detLineCongrOfEq hTa) o) =
      Module.Ray.map (LinearMap.detLineCongrOfEq hTb)
        (detLineOrientationTransport a b hT₁ hF₁ o) := by
  obtain rfl : T₁ = fun t ↦ H (s₀, t) := funext fun t ↦ (h₁ t).symm
  obtain rfl : T₂ = fun t ↦ H (s₁, t) := funext fun t ↦ (h₂ t).symm
  exact detLineOrientationTransport_eq_of_homotopy hH hF ha hb o

/-- **Transport along paths agreeing on the interval of transport.** Transport from `a` to `b`
along two paths of operators which agree on `[[a, b]]` agrees, once the determinant lines of the
equal operators at the endpoints are identified by `LinearMap.detLineCongrOfEq`. -/
theorem detLineOrientationTransport_map_detLineCongrOfEq_of_eqOn {T₁ T₂ : ℝ → E →L[ℝ] F}
    (h : EqOn T₁ T₂ (uIcc a b)) (hT₁ : ContinuousOn T₁ (uIcc a b))
    (hF₁ : ∀ t ∈ uIcc a b, IsFredholm (T₁ t)) (hT₂ : ContinuousOn T₂ (uIcc a b))
    (hF₂ : ∀ t ∈ uIcc a b, IsFredholm (T₂ t)) (o : Module.Ray ℝ (T₁ a : E →ₗ[ℝ] F).detLine) :
    detLineOrientationTransport a b hT₂ hF₂
        (Module.Ray.map (LinearMap.detLineCongrOfEq (congrArg _ (h left_mem_uIcc))) o) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (congrArg _ (h right_mem_uIcc)))
        (detLineOrientationTransport a b hT₁ hF₁ o) := by
  classical
  -- The homotopy which is `T₁` on the edge `s = 0` and `T₂` elsewhere: on the rectangle over
  -- `[[a, b]]` it is the path `T₁`, constant in `s`.
  let H : ℝ × ℝ → E →L[ℝ] F := fun p ↦ if p.1 = 0 then T₁ p.2 else T₂ p.2
  have hH : EqOn H (fun p ↦ T₁ p.2) (uIcc 0 1 ×ˢ uIcc a b) := fun p hp ↦ by
    by_cases hp₀ : p.1 = 0
    · simp [H, hp₀]
    · simp [H, hp₀, h hp.2]
  exact detLineOrientationTransport_eq_of_homotopy_of_eq (s₀ := 0) (s₁ := 1)
    ((hT₁.comp continuousOn_snd fun p (hp : p ∈ uIcc (0 : ℝ) 1 ×ˢ uIcc a b) ↦ hp.2).congr hH)
    (fun p hp ↦ by rw [hH hp]; exact hF₁ p.2 hp.2) (fun _ ↦ by simp [H])
    (fun _ ↦ by simp [H])
    (fun s hs ↦ (hH (x := (s, a)) ⟨hs, left_mem_uIcc⟩).trans
      (hH (x := (0, a)) ⟨left_mem_uIcc, left_mem_uIcc⟩).symm)
    (fun s hs ↦ (hH (x := (s, b)) ⟨hs, right_mem_uIcc⟩).trans
      (hH (x := (0, b)) ⟨left_mem_uIcc, right_mem_uIcc⟩).symm)
    hT₁ hF₁ hT₂ hF₂ _ _ o

/-- **Endpoint-only transport passes to paths agreeing on the interval of transport.** Let `T₁'`
and `T₂'` be paths of operators, continuous and Fredholm between `a` and `b`, along which transport
from `a` to `b` agrees once the determinant lines of the equal operators at the endpoints are
identified by `LinearMap.detLineCongrOfEq`. Then the same holds for any paths `T₁` and `T₂` that
agree with `T₁'` and `T₂'` on `[[a, b]]`. -/
theorem detLineOrientationTransport_comp_map_eq_of_eqOn {T₁ T₂ T₁' T₂' : ℝ → E →L[ℝ] F}
    (h₁ : EqOn T₁ T₁' (uIcc a b)) (h₂ : EqOn T₂ T₂' (uIcc a b))
    (hT₁ : ContinuousOn T₁ (uIcc a b)) (hF₁ : ∀ t ∈ uIcc a b, IsFredholm (T₁ t))
    (hT₂ : ContinuousOn T₂ (uIcc a b)) (hF₂ : ∀ t ∈ uIcc a b, IsFredholm (T₂ t))
    {hT₁' : ContinuousOn T₁' (uIcc a b)} {hF₁' : ∀ t ∈ uIcc a b, IsFredholm (T₁' t)}
    {hT₂' : ContinuousOn T₂' (uIcc a b)} {hF₂' : ∀ t ∈ uIcc a b, IsFredholm (T₂' t)}
    (hTa : (T₁ a : E →ₗ[ℝ] F) = T₂ a) (hTb : (T₁ b : E →ₗ[ℝ] F) = T₂ b)
    {hTa' : (T₁' a : E →ₗ[ℝ] F) = T₂' a} {hTb' : (T₁' b : E →ₗ[ℝ] F) = T₂' b}
    (h : detLineOrientationTransport a b hT₂' hF₂' ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq hTa') =
      Module.Ray.map (LinearMap.detLineCongrOfEq hTb') ∘
        detLineOrientationTransport a b hT₁' hF₁') :
    detLineOrientationTransport a b hT₂ hF₂ ∘ Module.Ray.map (LinearMap.detLineCongrOfEq hTa) =
      Module.Ray.map (LinearMap.detLineCongrOfEq hTb) ∘
        detLineOrientationTransport a b hT₁ hF₁ := by
  funext o
  have e₂ := detLineOrientationTransport_map_detLineCongrOfEq_of_eqOn h₂ hT₂ hF₂ hT₂' hF₂'
    (Module.Ray.map (LinearMap.detLineCongrOfEq hTa) o)
  have e₁ := congrFun h (Module.Ray.map
    (LinearMap.detLineCongrOfEq (congrArg _ (h₁ left_mem_uIcc))) o)
  rw [Function.comp_apply, Function.comp_apply,
    detLineOrientationTransport_map_detLineCongrOfEq_of_eqOn h₁ hT₁ hF₁] at e₁
  simp only [LinearMap.map_detLineCongrOfEq_map_detLineCongrOfEq] at e₁ e₂
  rw [e₂] at e₁
  apply (Module.Ray.map (LinearMap.detLineCongrOfEq (congrArg _ (h₂ right_mem_uIcc)))).injective
  simp only [Function.comp_apply, e₁, LinearMap.map_detLineCongrOfEq_map_detLineCongrOfEq]

/-- **Commuting squares of transports pass to paths agreeing on the intervals of transport.** Let
`Tl'` and `Tr'` be paths of operators, continuous and Fredholm between `a` and `b`, and `Tb'` and
`Tt'` paths continuous and Fredholm between `s₀` and `s₁`, such that transport along `Tl'` from `a`
to `b` and then along `Tt'` from `s₀` to `s₁` agrees with transport along `Tb'` and then along
`Tr'`, once the determinant lines of the equal operators at the four corners are identified by
`LinearMap.detLineCongrOfEq`. Then the same holds for any paths `Tl`, `Tr`, `Tb` and `Tt` that
agree with them on the intervals of transport. Applied to the edges of a rectangle
(`TauCeti.detLineOrientationTransport_comm`), this reads transport around the rectangle through
given paths along its edges. -/
theorem detLineOrientationTransport_comm_of_eqOn {Tl Tr Tb Tt Tl' Tr' Tb' Tt' : ℝ → E →L[ℝ] F}
    (hl : EqOn Tl Tl' (uIcc a b)) (hr : EqOn Tr Tr' (uIcc a b))
    (hb : EqOn Tb Tb' (uIcc s₀ s₁)) (ht : EqOn Tt Tt' (uIcc s₀ s₁))
    (hTl : ContinuousOn Tl (uIcc a b)) (hFl : ∀ t ∈ uIcc a b, IsFredholm (Tl t))
    (hTr : ContinuousOn Tr (uIcc a b)) (hFr : ∀ t ∈ uIcc a b, IsFredholm (Tr t))
    (hTb : ContinuousOn Tb (uIcc s₀ s₁)) (hFb : ∀ s ∈ uIcc s₀ s₁, IsFredholm (Tb s))
    (hTt : ContinuousOn Tt (uIcc s₀ s₁)) (hFt : ∀ s ∈ uIcc s₀ s₁, IsFredholm (Tt s))
    {hTl' : ContinuousOn Tl' (uIcc a b)} {hFl' : ∀ t ∈ uIcc a b, IsFredholm (Tl' t)}
    {hTr' : ContinuousOn Tr' (uIcc a b)} {hFr' : ∀ t ∈ uIcc a b, IsFredholm (Tr' t)}
    {hTb' : ContinuousOn Tb' (uIcc s₀ s₁)} {hFb' : ∀ s ∈ uIcc s₀ s₁, IsFredholm (Tb' s)}
    {hTt' : ContinuousOn Tt' (uIcc s₀ s₁)} {hFt' : ∀ s ∈ uIcc s₀ s₁, IsFredholm (Tt' s)}
    (hlb : (Tl a : E →ₗ[ℝ] F) = Tb s₀) (hbr : (Tb s₁ : E →ₗ[ℝ] F) = Tr a)
    (hlt : (Tl b : E →ₗ[ℝ] F) = Tt s₀) (hrt : (Tr b : E →ₗ[ℝ] F) = Tt s₁)
    {hlb' : (Tl' a : E →ₗ[ℝ] F) = Tb' s₀} {hbr' : (Tb' s₁ : E →ₗ[ℝ] F) = Tr' a}
    {hlt' : (Tl' b : E →ₗ[ℝ] F) = Tt' s₀} {hrt' : (Tr' b : E →ₗ[ℝ] F) = Tt' s₁}
    (h : ∀ o, detLineOrientationTransport s₀ s₁ hTt' hFt'
        (Module.Ray.map (LinearMap.detLineCongrOfEq hlt')
          (detLineOrientationTransport a b hTl' hFl' o)) =
      Module.Ray.map (LinearMap.detLineCongrOfEq hrt') (detLineOrientationTransport a b hTr' hFr'
        (Module.Ray.map (LinearMap.detLineCongrOfEq hbr') (detLineOrientationTransport s₀ s₁ hTb'
          hFb' (Module.Ray.map (LinearMap.detLineCongrOfEq hlb') o)))))
    (o : Module.Ray ℝ (Tl a : E →ₗ[ℝ] F).detLine) :
    detLineOrientationTransport s₀ s₁ hTt hFt
        (Module.Ray.map (LinearMap.detLineCongrOfEq hlt)
          (detLineOrientationTransport a b hTl hFl o)) =
      Module.Ray.map (LinearMap.detLineCongrOfEq hrt) (detLineOrientationTransport a b hTr hFr
        (Module.Ray.map (LinearMap.detLineCongrOfEq hbr) (detLineOrientationTransport s₀ s₁ hTb hFb
          (Module.Ray.map (LinearMap.detLineCongrOfEq hlb) o)))) := by
  have e := h (Module.Ray.map (LinearMap.detLineCongrOfEq (congrArg _ (hl left_mem_uIcc))) o)
  rw [detLineOrientationTransport_map_detLineCongrOfEq_of_eqOn hl hTl hFl] at e
  -- Read the top, bottom and right sides through `Tt`, `Tb` and `Tr`.
  have et := detLineOrientationTransport_map_detLineCongrOfEq_of_eqOn ht hTt hFt hTt' hFt'
    (Module.Ray.map (LinearMap.detLineCongrOfEq hlt) (detLineOrientationTransport a b hTl hFl o))
  have eb := detLineOrientationTransport_map_detLineCongrOfEq_of_eqOn hb hTb hFb hTb' hFb'
    (Module.Ray.map (LinearMap.detLineCongrOfEq hlb) o)
  have er := detLineOrientationTransport_map_detLineCongrOfEq_of_eqOn hr hTr hFr hTr' hFr'
    (Module.Ray.map (LinearMap.detLineCongrOfEq hbr) (detLineOrientationTransport s₀ s₁ hTb hFb
      (Module.Ray.map (LinearMap.detLineCongrOfEq hlb) o)))
  simp only [LinearMap.map_detLineCongrOfEq_map_detLineCongrOfEq] at e et eb er
  rw [et, eb] at e
  simp only [LinearMap.map_detLineCongrOfEq_map_detLineCongrOfEq] at e
  rw [er] at e
  simp only [LinearMap.map_detLineCongrOfEq_map_detLineCongrOfEq] at e
  apply (Module.Ray.map (LinearMap.detLineCongrOfEq (congrArg _ (ht right_mem_uIcc)))).injective
  simp only [LinearMap.map_detLineCongrOfEq_map_detLineCongrOfEq]
  exact e

end Square

end TauCeti
