/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible

/-!
# Derivatives along a family of vector fields

For a family of vector fields `V : ι → Π x, TangentSpace I x` on a manifold `M` and a function
`f : M → F` into a normed space, the *frame derivative* `L_j f x = df_x (V j x)` is the derivative
of `f` along `V j`. Iterating along a word `w = [j₁, …, jₙ]` in `ι` gives
`L_w f = L_{j₁} ⋯ L_{jₙ} f`. When `f` and the `V j` are smooth, so are all the `L_w f`.

## Main definitions

* `TauCeti.frameDeriv V j f`: the derivative `x ↦ df_x (V j x)` of `f` along the vector field
  `V j`.
* `TauCeti.frameDerivWord V w f`: the iterated derivative along a word `w`.

## Main results

* `ContMDiff.frameDeriv`, `ContMDiff.frameDerivWord`, `ContMDiffOn.frameDeriv`,
  `ContMDiffOn.frameDerivWord`: frame derivatives of smooth functions along smooth vector fields
  are smooth, globally or on an open set.
* `TauCeti.frameDerivWord_append`, `TauCeti.frameDerivWord_map`: iterated derivatives along a
  concatenated word and along the image of a word.
* `TauCeti.frameDeriv_sub`, `TauCeti.frameDerivWord_sub`: compatibility with differences.
* `TauCeti.fderiv_comp_extChartAt_symm_mpullback_eq_frameDeriv`: read in a chart, the frame
  derivative is the derivative along the inverse-chart pullback of the vector field.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {ι : Type*}

variable (I) in
/-- The derivative `x ↦ df_x (V j x)` of a function `f : M → F` along the vector field `V j`. -/
def frameDeriv (V : ι → Π x : M, TangentSpace I x) (j : ι) (f : M → F) : M → F :=
  fun x ↦ mvfderiv I f x (V j x)

theorem frameDeriv_apply (V : ι → Π x : M, TangentSpace I x) (j : ι) (f : M → F) (x : M) :
    frameDeriv I V j f x = mvfderiv I f x (V j x) :=
  (rfl)

variable (I) in
/-- The iterated derivative `L_w f = L_{j₁} (⋯ (L_{jₙ} f))` along a word `w = [j₁, …, jₙ]`;
the empty word gives `f`. -/
def frameDerivWord (V : ι → Π x : M, TangentSpace I x) : List ι → (M → F) → M → F
  | [] => fun f ↦ f
  | j :: w => fun f ↦ frameDeriv I V j (frameDerivWord V w f)

@[simp]
theorem frameDerivWord_nil (V : ι → Π x : M, TangentSpace I x) (f : M → F) :
    frameDerivWord I V [] f = f :=
  (rfl)

@[simp]
theorem frameDerivWord_cons (V : ι → Π x : M, TangentSpace I x) (j : ι) (w : List ι)
    (f : M → F) :
    frameDerivWord I V (j :: w) f = frameDeriv I V j (frameDerivWord I V w f) :=
  (rfl)

/-- Differentiating along a concatenated word is differentiating along the second word and then
along the first. -/
theorem frameDerivWord_append (V : ι → Π x : M, TangentSpace I x) (w v : List ι) (f : M → F) :
    frameDerivWord I V (w ++ v) f = frameDerivWord I V w (frameDerivWord I V v f) := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [List.cons_append, frameDerivWord_cons, frameDerivWord_cons, ih]

/-- Differentiating along the image of a word under `b` is differentiating along the word for the
reindexed family of vector fields `V ∘ b`. -/
theorem frameDerivWord_map {ι' : Type*} (V : ι → Π x : M, TangentSpace I x) (b : ι' → ι)
    (w : List ι') (f : M → F) :
    frameDerivWord I V (w.map b) f = frameDerivWord I (fun j ↦ V (b j)) w f := by
  induction w with
  | nil => simp
  | cons j w ih =>
    funext x
    rw [List.map_cons, frameDerivWord_cons, frameDerivWord_cons, ih, frameDeriv_apply,
      frameDeriv_apply]

variable [IsManifold I ∞ M]

/-- The derivative of a smooth function along a smooth vector field is smooth. -/
theorem _root_.ContMDiff.frameDeriv {V : ι → Π x : M, TangentSpace I x}
    (hV : ∀ j, ContMDiff I I.tangent ∞ (fun x ↦ (V j x : TangentBundle I M))) (j : ι)
    {f : M → F} (hf : ContMDiff I 𝓘(𝕜, F) ∞ f) :
    ContMDiff I 𝓘(𝕜, F) ∞ (TauCeti.frameDeriv I V j f) :=
  (hf.contMDiff_mvfderiv_apply (by simp)).comp (hV j)

omit [IsManifold I ∞ M] in
/-- The derivative along a vector field of a difference of differentiable functions. -/
theorem frameDeriv_sub (V : ι → Π x : M, TangentSpace I x) (j : ι) {f g : M → F}
    (hf : MDifferentiable I 𝓘(𝕜, F) f) (hg : MDifferentiable I 𝓘(𝕜, F) g) :
    TauCeti.frameDeriv I V j (f - g) = TauCeti.frameDeriv I V j f - TauCeti.frameDeriv I V j g := by
  funext x
  rw [Pi.sub_apply, frameDeriv_apply, frameDeriv_apply, frameDeriv_apply,
    mvfderiv_sub (hf x) (hg x), sub_apply]

/-- Iterated derivatives of a smooth function along smooth vector fields are smooth. -/
theorem _root_.ContMDiff.frameDerivWord {V : ι → Π x : M, TangentSpace I x}
    (hV : ∀ j, ContMDiff I I.tangent ∞ (fun x ↦ (V j x : TangentBundle I M))) (w : List ι)
    {f : M → F} (hf : ContMDiff I 𝓘(𝕜, F) ∞ f) :
    ContMDiff I 𝓘(𝕜, F) ∞ (TauCeti.frameDerivWord I V w f) := by
  induction w with
  | nil => exact hf
  | cons j w ih => exact ih.frameDeriv hV j

/-- Iterated derivatives of a difference of smooth functions along smooth vector fields. -/
theorem frameDerivWord_sub {V : ι → Π x : M, TangentSpace I x}
    (hV : ∀ j, ContMDiff I I.tangent ∞ (fun x ↦ (V j x : TangentBundle I M))) (w : List ι)
    {f g : M → F} (hf : ContMDiff I 𝓘(𝕜, F) ∞ f) (hg : ContMDiff I 𝓘(𝕜, F) ∞ g) :
    TauCeti.frameDerivWord I V w (f - g) =
      TauCeti.frameDerivWord I V w f - TauCeti.frameDerivWord I V w g := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [frameDerivWord_cons, ih, frameDeriv_sub V j
      ((hf.frameDerivWord hV w).mdifferentiable (by simp))
      ((hg.frameDerivWord hV w).mdifferentiable (by simp)), frameDerivWord_cons,
      frameDerivWord_cons]

/-- The derivative of a function smooth on an open set along vector fields smooth there is smooth
on that set. -/
theorem _root_.ContMDiffOn.frameDeriv {V : ι → Π x : M, TangentSpace I x} {s : Set M}
    (hs : IsOpen s)
    (hV : ∀ j, ContMDiffOn I I.tangent ∞ (fun x ↦ (V j x : TangentBundle I M)) s) (j : ι)
    {f : M → F} (hf : ContMDiffOn I 𝓘(𝕜, F) ∞ f s) :
    ContMDiffOn I 𝓘(𝕜, F) ∞ (TauCeti.frameDeriv I V j f) s :=
  hf.contMDiffOn_mvfderiv_apply hs (hV j) (by simp)

/-- Iterated derivatives of a function smooth on an open set along vector fields smooth there are
smooth on that set. -/
theorem _root_.ContMDiffOn.frameDerivWord {V : ι → Π x : M, TangentSpace I x} {s : Set M}
    (hs : IsOpen s)
    (hV : ∀ j, ContMDiffOn I I.tangent ∞ (fun x ↦ (V j x : TangentBundle I M)) s) (w : List ι)
    {f : M → F} (hf : ContMDiffOn I 𝓘(𝕜, F) ∞ f s) :
    ContMDiffOn I 𝓘(𝕜, F) ∞ (TauCeti.frameDerivWord I V w f) s := by
  induction w with
  | nil => exact hf
  | cons j w ih => exact ih.frameDeriv hs hV j

/-- Differentiating along a word of length `k` preserves `C^n` regularity on an open set
when the function and the vector fields are `C^(n + k)` there. -/
theorem _root_.ContMDiffOn.frameDerivWord_finite
    {W : ι → Π z : M, TangentSpace I z} {S : Set M} (hS : IsOpen S)
    (w : List ι) (n : ℕ)
    (hW : ∀ j, ContMDiffOn I I.tangent (n + w.length : ℕ)
      (fun z ↦ (W j z : TangentBundle I M)) S)
    {f : M → F} (hf : ContMDiffOn I 𝓘(𝕜, F) (n + w.length : ℕ) f S) :
    ContMDiffOn I 𝓘(𝕜, F) n (frameDerivWord I W w f) S := by
  induction w generalizing n with
  | nil => simpa only [frameDerivWord_nil, List.length_nil, add_zero] using hf
  | cons j w ih =>
    have hn : n + (j :: w).length = n + 1 + w.length := by simp; omega
    have hin := ih (n + 1) (fun k ↦ hn ▸ hW k) (hn ▸ hf)
    have hfield : ContMDiffOn I I.tangent n
        (fun z ↦ (W j z : TangentBundle I M)) _ :=
      (hW j).of_le (by exact_mod_cast Nat.le_add_right n (j :: w).length)
    simpa only [frameDerivWord_cons] using
      (hin.contMDiffOn_mvfderiv_apply hS hfield (by simp)).congr
        (fun z _ ↦ frameDeriv_apply W j (frameDerivWord I W w f) z)

/-- **Frame derivatives in a chart.** On a boundaryless manifold, in the chart `ψ = extChartAt I x`
the derivative of `f ∘ ψ⁻¹` at `y` along the inverse-chart pullback of `V j` is the frame
derivative `L_j f (ψ⁻¹ y)`. -/
theorem fderiv_comp_extChartAt_symm_mpullback_eq_frameDeriv [I.Boundaryless]
    (V : ι → Π x : M, TangentSpace I x) (j : ι) {f : M → F} {x : M} {y : E}
    (hy : y ∈ (extChartAt I x).target)
    (hf : MDifferentiableAt I 𝓘(𝕜, F) f ((extChartAt I x).symm y)) :
    fderiv 𝕜 (f ∘ (extChartAt I x).symm) y
        (VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm (V j) y) =
      frameDeriv I V j f ((extChartAt I x).symm y) := by
  have hsymm : MDifferentiableAt 𝓘(𝕜, E) I (extChartAt I x).symm y := by
    have := mdifferentiableWithinAt_extChartAt_symm (I := I) hy
    rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at this
  have hinv := isInvertible_mfderiv_extChartAt_symm (I := I) hy
  have h := mvfderiv_comp_apply y hf hsymm
    (VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm (V j) y)
  rw [mvfderiv_eq_fderiv] at h
  rw [frameDeriv_apply, ← hinv.self_apply_inverse (V j ((extChartAt I x).symm y))]
  exact h

end TauCeti
