/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Filtration.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Unitary

import TauCeti.Algebra.Lie.Matrix.Single

/-!
# Matrix-unit word projections detect successive filtration layers

The coordinate indexed by a word is the projection to the compact cyclic span after applying
that word. On a successive orthogonal layer the family of coordinates is injective.
-/

public section

namespace TauCeti

open Matrix Submodule
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n H : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H} {ε : n → Bool} {x : H}

/-- The ordered product of matrix-unit actions in a word. -/
def matrixWordAction (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (w : List (n × n)) : Module.End ℂ H :=
  w.foldr (fun p T ↦ ρ (single p.1 p.2 1) * T) 1

/-- The empty word acts as the identity. -/
@[simp]
theorem matrixWordAction_nil (y : H) : matrixWordAction ρ [] y = y := (rfl)

/-- Prepending a letter composes its action on the left. -/
@[simp]
theorem matrixWordAction_cons (a : n × n) (w : List (n × n)) (y : H) :
    matrixWordAction ρ (a :: w) y = ρ (single a.1 a.2 1) (matrixWordAction ρ w y) := by
  simp only [matrixWordAction, List.foldr_cons, mul_apply_eq_comp]

/-- Concatenation composes the actions in word order. -/
theorem matrixWordAction_append (w u : List (n × n)) (y : H) :
    matrixWordAction ρ (w ++ u) y = matrixWordAction ρ w (matrixWordAction ρ u y) := by
  induction w with
  | nil => rfl
  | cons p w ih => rw [List.cons_append, matrixWordAction_cons, matrixWordAction_cons, ih]

omit [Fintype n] [DecidableEq n] in
private theorem signatureSign_ne_zero (ε : n → Bool) (a b : n) :
    (if ε a = ε b then (1 : ℂ) else -1) ≠ 0 := by
  split_ifs <;> simp

private theorem inner_wordAction_eq_zero_iff
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) (w : List (n × n)) (u v : H) :
    ⟪matrixWordAction ρ w u, v⟫_ℂ = 0 ↔
      ⟪u, matrixWordAction ρ (w.reverse.map Prod.swap) v⟫_ℂ = 0 := by
  induction w generalizing v with
  | nil => rfl
  | cons p w ih =>
    rw [matrixWordAction_cons, hρ.inner_eq trivial, List.reverse_cons, List.map_append,
      matrixWordAction_append]
    simp only [List.map_cons, List.map_nil]
    have hn := signatureSign_ne_zero ε p.1 p.2
    exact ⟨fun h ↦ (ih _).mp ((mul_eq_zero.mp h).resolve_left hn),
      fun h ↦ mul_eq_zero.mpr (Or.inr ((ih _).mpr h))⟩

private theorem wordAction_mem_glBlockFiltration
    (w : List (n × n)) {u : H} (hu : u ∈ glBlockSpan ρ ε x) :
    matrixWordAction ρ w u ∈ glBlockFiltration ρ ε x w.length := by
  induction w with
  | nil =>
    simpa only [List.length_nil, glBlockFiltration_zero, matrixWordAction, List.foldr_nil,
      one_apply_eq_self] using hu
  | cons p w ih =>
    rw [matrixWordAction_cons, List.length_cons]
    exact map_single_mem_glBlockFiltration_succ ih p.1 p.2

private theorem mem_orthogonal_of_wordAction
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) (t : ℕ) {y : H}
    (h : ∀ w : List (n × n), w.length ≤ t → ∀ u ∈ glBlockSpan ρ ε x,
      ⟪matrixWordAction ρ w u, y⟫_ℂ = 0) : y ∈ (glBlockFiltration ρ ε x t)ᗮ := by
  induction t generalizing y with
  | zero =>
    rw [glBlockFiltration_zero]
    exact fun u hu ↦ h [] (by simp) u hu
  | succ t ih =>
    let K : Submodule ℂ H := (ℂ ∙ y)ᗮ
    have hK : glBlockFiltration ρ ε x (t + 1) ≤ K := by
      refine glBlockFiltration_succ_le_iff.mpr ⟨?_, ?_⟩
      · intro u hu
        exact mem_orthogonal_singleton_iff_inner_left.mpr
          (ih (fun w hw ↦ h w (Nat.le_succ_of_le hw)) u hu)
      · intro a b u hu
        apply mem_orthogonal_singleton_iff_inner_left.mpr
        have hn := signatureSign_ne_zero ε a b
        have he : ρ (single b a 1) y ∈ (glBlockFiltration ρ ε x t)ᗮ := ih (by
          intro w hw v hv
          have hh := h ((a, b) :: w) (Nat.succ_le_succ hw) v hv
          rw [matrixWordAction_cons, hρ.inner_eq trivial] at hh
          exact (mul_eq_zero.mp hh).resolve_left hn)
        rw [hρ.inner_eq trivial, he _ hu, mul_zero]
    exact fun u hu ↦ mem_orthogonal_singleton_iff_inner_left.mp (hK hu)

/-- Each degree-`t` coordinate applies its word and projects to the compact cyclic span. -/
noncomputable def glBlockWordProjection (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H)
    (ε : n → Bool) (x : H) (t : ℕ) [(glBlockSpan ρ ε x).HasOrthogonalProjection] :
    H →ₗ[ℂ] ({w : List (n × n) // w.length = t} → glBlockSpan ρ ε x) :=
  LinearMap.pi fun w ↦
    (orthogonalProjectionOnto (glBlockSpan ρ ε x)).toLinearMap.comp (matrixWordAction ρ w.val)

/-- Each coordinate is the projection of the corresponding word action. -/
@[simp]
theorem glBlockWordProjection_apply
    [(glBlockSpan ρ ε x).HasOrthogonalProjection] (t : ℕ) (y : H)
    (w : {w : List (n × n) // w.length = t}) :
    glBlockWordProjection ρ ε x t y w =
      (glBlockSpan ρ ε x).orthogonalProjectionOnto (matrixWordAction ρ w.val y) := (rfl)

/-- Vanishing word projections in degree `s + 1` and orthogonality to step `s` imply
orthogonality to step `s + 1`. -/
theorem mem_orthogonal_of_glBlockWordProjection_eq_zero
    [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) {s : ℕ} {y : H}
    (hy : y ∈ (glBlockFiltration ρ ε x s)ᗮ)
    (hp : glBlockWordProjection ρ ε x (s + 1) y = 0) :
    y ∈ (glBlockFiltration ρ ε x (s + 1))ᗮ := by
  apply mem_orthogonal_of_wordAction hρ
  intro w hw u hu
  by_cases hws : w.length ≤ s
  · exact hy _ (glBlockFiltration_mono ρ ε x hws (wordAction_mem_glBlockFiltration w hu))
  · have hw' : w.length = s + 1 := le_antisymm hw (Nat.lt_of_not_ge hws)
    let w' : {w : List (n × n) // w.length = s + 1} :=
      ⟨w.reverse.map Prod.swap, by simpa only [List.length_map, List.length_reverse] using hw'⟩
    have he := congrFun hp w'
    simp only [glBlockWordProjection_apply, Pi.zero_apply] at he
    have ho := orthogonalProjectionOnto_eq_zero_iff.mp he
    exact (inner_wordAction_eq_zero_iff hρ w u y).mpr (ho _ hu)

/-- The degree-`s + 1` word projection is injective on the successive orthogonal layer. -/
theorem injOn_glBlockWordProjection
    [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (hρ : IsSignatureAdjointOn ρ ε (fun _ _ ↦ True)) (s : ℕ) :
    Set.InjOn (glBlockWordProjection ρ ε x (s + 1))
      (glBlockFiltration ρ ε x (s + 1) ⊓ (glBlockFiltration ρ ε x s)ᗮ : Submodule ℂ H) := by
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
  have h := hy _ (glBlockFiltration_mono ρ ε x hw' (wordAction_mem_glBlockFiltration w' hv))
  simpa only [hrev] using (inner_wordAction_eq_zero_iff hρ w' v y).mp h

/-- Fixing the trailing slots of a positive-degree layer gives a first-layer
word projection. -/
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
  simp only [glBlockWordProjection_apply, matrixWordAction_cons, matrixWordAction_nil]
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  apply orthogonalProjectionOnto_eq_zero_iff.mpr
  intro v hv
  have hv' : ρ (single p.2 p.1 1) v ∈ M₁ :=
    map_single_mem_glBlockFiltration_succ (s := 0)
      (by simpa only [glBlockFiltration_zero] using hv) p.2 p.1
  have h := hρ.inner_eq (a := p.2) (b := p.1) trivial v (u - z)
  rw [hsub _ hv', eq_comm, mul_eq_zero] at h
  exact h.resolve_left (signatureSign_ne_zero ε p.2 p.1)

/-- Swapping two adjacent letters leaves the projected word unchanged on a vector orthogonal
to the preceding step. The difference is the projection of a shorter commutator word. -/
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
      ← matrixWordAction_cons, ← matrixWordAction_append]
    apply orthogonalProjectionOnto_eq_zero_iff.mpr
    exact wordAction_mem_orthogonal_glBlockSpan hρ hy _ (by simp [Nat.add_assoc])
  simp only [glBlockWordProjection_apply, matrixWordAction_append, matrixWordAction_cons]
  -- Name the projection and the common trailing word applied to y.
  change P (matrixWordAction ρ pre (ρ (single p.1 p.2 1) (ρ (single q.1 q.2 1) v))) =
    P (matrixWordAction ρ pre (ρ (single q.1 q.2 1) (ρ (single p.1 p.2 1) v)))
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  rw [ρ.map_single_mul_sub_mul_apply p.1 p.2 q.1 q.2 v, map_sub, map_sub]
  split_ifs <;> simp only [hs (p.1, q.2), hs (q.1, p.2), map_zero, sub_self]

/-- The coordinate of a word at the degree determined by its length. -/
noncomputable def glBlockWordProjectionList
    (ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ H) (ε : n → Bool) (x : H)
    [(glBlockSpan ρ ε x).HasOrthogonalProjection] (w : List (n × n)) :
    H →ₗ[ℂ] glBlockSpan ρ ε x :=
  (LinearMap.proj ⟨w, rfl⟩).comp (glBlockWordProjection ρ ε x w.length)

/-- The fixed-length projection evaluated at its corresponding word. -/
theorem glBlockWordProjectionList_apply [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (w : List (n × n)) (y : H) :
    glBlockWordProjectionList ρ ε x w y =
      glBlockWordProjection ρ ε x w.length y ⟨w, rfl⟩ := (rfl)

/-- A word coordinate can be indexed using any proof of its length. -/
theorem glBlockWordProjectionList_eq [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (w : List (n × n)) (y : H) {t : ℕ} (hw : w.length = t) :
    glBlockWordProjectionList ρ ε x w y = glBlockWordProjection ρ ε x t y ⟨w, hw⟩ := by
  subst t
  exact glBlockWordProjectionList_apply w y

/-- The empty word coordinate is the projection itself. -/
@[simp]
theorem glBlockWordProjectionList_nil [(glBlockSpan ρ ε x).HasOrthogonalProjection] (y : H) :
    glBlockWordProjectionList ρ ε x [] y =
      (glBlockSpan ρ ε x).orthogonalProjectionOnto y := by
  rw [glBlockWordProjectionList_apply, glBlockWordProjection_apply, matrixWordAction_nil]

/-- Appending a letter applies its matrix unit before the remaining word projection. -/
theorem glBlockWordProjectionList_append_singleton [(glBlockSpan ρ ε x).HasOrthogonalProjection]
    (w : List (n × n)) (p : n × n) (y : H) :
    glBlockWordProjectionList ρ ε x (w ++ [p]) y =
      glBlockWordProjectionList ρ ε x w (ρ (single p.1 p.2 1) y) := by
  simp only [glBlockWordProjectionList_apply, glBlockWordProjection_apply,
    matrixWordAction_append, matrixWordAction_cons, matrixWordAction_nil]

end TauCeti
