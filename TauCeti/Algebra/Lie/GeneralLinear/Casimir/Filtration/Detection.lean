/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Filtration.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Unitary

/-!
# Matrix-unit word projections detect successive filtration layers

The coordinate indexed by a word is the projection to the compact cyclic span after applying
that word. The results assume that the representation is signature-adjoint, that is
`IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)`: the signed adjoint identity holds for all pairs. Then
the coordinates of degree `s + 1` are injective on the layer of step `s + 1` orthogonal to step `s`.
-/

public section

namespace TauCeti

open Matrix Submodule
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝕜 n H : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H} {ε : n → Bool} {x : H}

private theorem inner_wordAction_eq_zero_iff
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) (w : List (n × n)) (u v : H) :
    ⟪matrixWordAction ρ w u, v⟫_𝕜 = 0 ↔
      ⟪u, matrixWordAction ρ (w.reverse.map Prod.swap) v⟫_𝕜 = 0 := by
  induction w generalizing v with
  | nil => simp only [List.reverse_nil, List.map_nil, matrixWordAction_nil_apply]
  | cons p w ih =>
    rw [matrixWordAction_cons_apply, hρ.inner_eq_zero_iff trivial, ih, List.reverse_cons,
      List.map_append, matrixWordAction_append_apply]
    simp only [List.map_cons, List.map_nil, matrixWordAction_cons_apply, matrixWordAction_nil_apply,
      Prod.fst_swap, Prod.snd_swap]

private theorem mem_orthogonal_of_wordAction
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) (t : ℕ) {y : H}
    (h : ∀ w : List (n × n), w.length ≤ t → ∀ u ∈ glBlockSpan ρ ε x,
      ⟪matrixWordAction ρ w u, y⟫_𝕜 = 0) : y ∈ (glBlockFiltration ρ ε x t)ᗮ := by
  induction t generalizing y with
  | zero =>
    rw [glBlockFiltration_zero]
    intro u hu
    simpa only [matrixWordAction_nil_apply] using h [] (by simp) u hu
  | succ t ih =>
    let K : Submodule 𝕜 H := (𝕜 ∙ y)ᗮ
    have hK : glBlockFiltration ρ ε x (t + 1) ≤ K := by
      refine glBlockFiltration_succ_le_iff.mpr ⟨?_, ?_⟩
      · intro u hu
        exact mem_orthogonal_singleton_iff_inner_left.mpr
          (ih (fun w hw ↦ h w (Nat.le_succ_of_le hw)) u hu)
      · intro a b u hu
        apply mem_orthogonal_singleton_iff_inner_left.mpr
        refine (hρ.inner_eq_zero_iff trivial).mpr (ih (fun w hw v hv ↦ ?_) u hu)
        have hh := h ((a, b) :: w) (Nat.succ_le_succ hw) v hv
        rwa [matrixWordAction_cons_apply, hρ.inner_eq_zero_iff trivial] at hh
    exact fun u hu ↦ mem_orthogonal_singleton_iff_inner_left.mp (hK hu)

/-- The coordinate of a word applies the word and projects to the compact cyclic span. -/
noncomputable def glBlockWordProjectionList
    (ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H) (ε : n → Bool) (x : H)
    [(glBlockSpan ρ ε x).HasOrthogonalProjection] (w : List (n × n)) :
    H →ₗ[𝕜] glBlockSpan ρ ε x :=
  (orthogonalProjectionOnto (glBlockSpan ρ ε x)).toLinearMap.comp (matrixWordAction ρ w)

/-- The coordinate of a word evaluates to the projection of the word action. -/
@[simp]
theorem glBlockWordProjectionList_apply [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (w : List (n × n)) (y : H) :
    glBlockWordProjectionList ρ ε x w y =
      (glBlockSpan ρ ε x).orthogonalProjectionOnto (matrixWordAction ρ w y) := (rfl)

/-- Appending a letter applies its matrix unit before the remaining word projection. -/
theorem glBlockWordProjectionList_append_singleton_apply
    [(glBlockSpan ρ ε x).HasOrthogonalProjection] (w : List (n × n)) (p : n × n) (y : H) :
    glBlockWordProjectionList ρ ε x (w ++ [p]) y =
      glBlockWordProjectionList ρ ε x w (ρ (single p.1 p.2 1) y) := by
  simp

/-- The coordinates of all words of length `t`. -/
noncomputable def glBlockWordProjection (ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H)
    (ε : n → Bool) (x : H) (t : ℕ) [(glBlockSpan ρ ε x).HasOrthogonalProjection] :
    H →ₗ[𝕜] ({w : List (n × n) // w.length = t} → glBlockSpan ρ ε x) :=
  LinearMap.pi fun w ↦ glBlockWordProjectionList ρ ε x w.val

/-- Each coordinate is the projection of the corresponding word action. -/
@[simp]
theorem glBlockWordProjection_apply
    [(glBlockSpan ρ ε x).HasOrthogonalProjection] (t : ℕ) (y : H)
    (w : {w : List (n × n) // w.length = t}) :
    glBlockWordProjection ρ ε x t y w = glBlockWordProjectionList ρ ε x w.val y := (rfl)

/-- In a signature-adjoint representation, vanishing word projections in degree `s + 1` and
orthogonality to step `s` imply orthogonality to step `s + 1`. -/
theorem mem_orthogonal_of_glBlockWordProjection_eq_zero
    [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) {s : ℕ} {y : H}
    (hy : y ∈ (glBlockFiltration ρ ε x s)ᗮ)
    (hp : glBlockWordProjection ρ ε x (s + 1) y = 0) :
    y ∈ (glBlockFiltration ρ ε x (s + 1))ᗮ := by
  apply mem_orthogonal_of_wordAction hρ
  intro w hw u hu
  by_cases hws : w.length ≤ s
  · exact hy _ (glBlockFiltration_mono ρ ε x hws (matrixWordAction_mem_glBlockFiltration w hu))
  · have hw' : w.length = s + 1 := le_antisymm hw (Nat.lt_of_not_ge hws)
    let w' : {w : List (n × n) // w.length = s + 1} :=
      ⟨w.reverse.map Prod.swap, by simpa only [List.length_map, List.length_reverse] using hw'⟩
    have he := congrFun hp w'
    simp only [glBlockWordProjection_apply, glBlockWordProjectionList_apply, Pi.zero_apply] at he
    have ho := orthogonalProjectionOnto_eq_zero_iff.mp he
    exact (inner_wordAction_eq_zero_iff hρ w u y).mpr (ho _ hu)

/-- In a signature-adjoint representation, the degree-`s + 1` word projection is injective on the
successive orthogonal layer. -/
theorem injOn_glBlockWordProjection
    [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) (s : ℕ) :
    Set.InjOn (glBlockWordProjection ρ ε x (s + 1))
      (glBlockFiltration ρ ε x (s + 1) ⊓ (glBlockFiltration ρ ε x s)ᗮ : Submodule 𝕜 H) := by
  intro u hu v hv huv
  have hp : glBlockWordProjection ρ ε x (s + 1) (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have hperp := mem_orthogonal_of_glBlockWordProjection_eq_zero hρ
    (sub_mem hu.2 hv.2) hp
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hperp _ (sub_mem hu.1 hv.1)))

private theorem wordAction_mem_orthogonal_glBlockSpan
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) {s : ℕ} {y : H}
    (hy : y ∈ (glBlockFiltration ρ ε x s)ᗮ) (w : List (n × n)) (hw : w.length ≤ s) :
    matrixWordAction ρ w y ∈ (glBlockSpan ρ ε x)ᗮ := by
  intro v hv
  let w' := w.reverse.map Prod.swap
  have hw' : w'.length ≤ s := by simpa only [w', List.length_map, List.length_reverse] using hw
  have hrev : w'.reverse.map Prod.swap = w := by
    simp [w', Function.comp_def]
  have h := hy _ (glBlockFiltration_mono ρ ε x hw' (matrixWordAction_mem_glBlockFiltration w' hv))
  simpa only [hrev] using (inner_wordAction_eq_zero_iff hρ w' v y).mp h

/-- In a signature-adjoint representation, fixing the trailing slots of a positive-degree layer
gives a first-layer word projection. -/
theorem exists_first_layer_glBlockWordProjection_section
    [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    [(glBlockFiltration ρ ε x 1).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True))
    {s : ℕ} {y : H} (hy : y ∈ (glBlockFiltration ρ ε x s)ᗮ)
    (w : {w : List (n × n) // w.length = s}) :
    ∃ z ∈ glBlockFiltration ρ ε x 1 ⊓ (glBlockSpan ρ ε x)ᗮ, ∀ p : n × n,
      glBlockWordProjection ρ ε x (s + 1) y ⟨p :: w.val, by simp [w.property]⟩ =
        glBlockWordProjection ρ ε x 1 z ⟨[p], rfl⟩ := by
  let M₁ := glBlockFiltration ρ ε x 1
  let u := matrixWordAction ρ w.val y
  let z := M₁.starProjection u
  have hu : u ∈ (glBlockSpan ρ ε x)ᗮ :=
    wordAction_mem_orthogonal_glBlockSpan hρ hy w.val w.property.le
  have hsub : u - z ∈ M₁ᗮ := sub_starProjection_mem_orthogonal u
  have hle : glBlockSpan ρ ε x ≤ M₁ := by
    simpa only [glBlockFiltration_zero] using glBlockFiltration_mono ρ ε x (Nat.zero_le 1)
  have hz : z ∈ (glBlockSpan ρ ε x)ᗮ := by
    have hd := sub_mem hu (orthogonal_le hle hsub)
    simpa only [sub_sub_cancel] using hd
  refine ⟨z, ⟨M₁.starProjection_apply_mem u, hz⟩, fun p ↦ ?_⟩
  simp only [glBlockWordProjection_apply, glBlockWordProjectionList_apply,
    matrixWordAction_cons_apply, matrixWordAction_nil_apply]
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  apply orthogonalProjectionOnto_eq_zero_iff.mpr
  intro v hv
  have hv' : ρ (single p.2 p.1 1) v ∈ M₁ :=
    map_single_mem_glBlockFiltration_succ (s := 0)
      (by simpa only [glBlockFiltration_zero] using hv) p.2 p.1
  exact (hρ.inner_eq_zero_iff trivial).mp (hsub _ hv')

/-- In a signature-adjoint representation, swapping two adjacent letters leaves the projected word
unchanged on a vector orthogonal to the preceding step. The difference is the projection of a
shorter commutator word. -/
theorem glBlockWordProjection_swap_adjacent
    [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) {y : H}
    (pre post : List (n × n)) (p q : n × n)
    (hy : y ∈ (glBlockFiltration ρ ε x (pre.length + post.length + 1))ᗮ) :
    glBlockWordProjection ρ ε x (pre.length + post.length + 2) y
        ⟨pre ++ p :: q :: post, by simp [Nat.add_assoc]⟩ =
      glBlockWordProjection ρ ε x (pre.length + post.length + 2) y
        ⟨pre ++ q :: p :: post, by simp [Nat.add_assoc]⟩ := by
  let P := orthogonalProjectionOnto (glBlockSpan ρ ε x)
  let v := matrixWordAction ρ post y
  have hs (r : n × n) : P (matrixWordAction ρ pre (ρ (single r.1 r.2 1) v)) = 0 := by
    rw [show v = matrixWordAction ρ post y from rfl,
      ← matrixWordAction_cons_apply, ← matrixWordAction_append_apply]
    apply orthogonalProjectionOnto_eq_zero_iff.mpr
    exact wordAction_mem_orthogonal_glBlockSpan hρ hy _ (by simp [Nat.add_assoc])
  simp only [glBlockWordProjection_apply, glBlockWordProjectionList_apply,
    matrixWordAction_append_apply, matrixWordAction_cons_apply]
  -- Name the projection and the common trailing word applied to y.
  change P (matrixWordAction ρ pre (ρ (single p.1 p.2 1) (ρ (single q.1 q.2 1) v))) =
    P (matrixWordAction ρ pre (ρ (single q.1 q.2 1) (ρ (single p.1 p.2 1) v)))
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  rw [ρ.map_single_mul_sub_mul_apply p.1 p.2 q.1 q.2 v, map_sub, map_sub]
  split_ifs <;> simp only [hs (p.1, q.2), hs (q.1, p.2), map_zero, sub_self]

end TauCeti
