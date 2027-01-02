/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Frame.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Operations on functions and derivatives along vector fields

This file records how the derivatives `L_j f x = df_x (V j x)` along a family of vector fields
(`TauCeti.frameDeriv`) and their iterates along words (`TauCeti.frameDerivWord`) interact with
operations on the function `f`.

## Main results

* `TauCeti.frameDeriv_comp`, `TauCeti.frameDerivWord_comp`: if `φ : M → N` carries the vector field
  `V j` to `V' (σ j)`, then `L_{V, w} (f ∘ φ) = (L_{V', σ w} f) ∘ φ`.
* `TauCeti.frameDerivWord_frameDerivWord_comp`: the same for iterated derivatives along two
  families of vector fields.
* `TauCeti.frameDeriv_const`, `IsLocallyConstant.frameDeriv_eq_zero`: the derivative of a constant
  or locally constant function is zero.
* `TauCeti.frameDeriv_zero`, `TauCeti.frameDerivWord_zero`: derivatives of the zero function.
* `TauCeti.frameDeriv_add`, `TauCeti.frameDerivWord_add`: derivatives of a sum.
* `TauCeti.frameDeriv_sub`, `TauCeti.frameDerivWord_sub`: derivatives of a difference.
* `TauCeti.frameDeriv_neg`: the derivative of the negative of a function.
* `TauCeti.frameDeriv_clm_comp`, `TauCeti.frameDerivWord_clm_comp`: derivatives commute with
  postcomposition with a continuous linear map.
* `TauCeti.frameDeriv_of_bilinear`, `TauCeti.frameDeriv_mul`: the product rule, for a continuous
  bilinear map and for the product of a normed algebra.
* `TauCeti.frameDeriv_const_smul`, `TauCeti.frameDerivWord_const_smul`: derivatives commute with
  multiplication by a constant; `TauCeti.frameDeriv_const_smul_field` needs no differentiability
  for a scalar from a division semiring.
* `TauCeti.tsupport_frameDerivWord_subset`: iterated derivatives do not enlarge supports.
-/

public section

open Function
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {ι ι' : Type*} {V : ι → Π x : M, TangentSpace I x} {V' : ι' → Π y : N, TangentSpace J y}

/-! ### Precomposition with a map relating two families of vector fields -/

/-- **Naturality of the derivative along a vector field.** If `dφ` carries the vector field `V j`
to `V' j'`, then the derivative of `f ∘ φ` along `V j` is that of `f` along `V' j'`, composed with
`φ`. -/
theorem frameDeriv_comp {j : ι} {j' : ι'} {φ : M → N} {f : N → F}
    (hf : MDifferentiable J 𝓘(𝕜, F) f) (hφ : MDifferentiable I J φ)
    (h : ∀ x, mfderiv I J φ x (V j x) = V' j' (φ x)) :
    frameDeriv I V j (f ∘ φ) = frameDeriv J V' j' f ∘ φ := by
  funext x
  rw [Function.comp_apply, frameDeriv_apply, frameDeriv_apply,
    mvfderiv_comp_apply x (hf _) (hφ x), h]

/-- **Naturality of iterated derivatives along vector fields.** If `dφ` carries each vector field
`V j` to `V' (σ j)`, then the iterated derivative of `f ∘ φ` along a word `w` is that of `f` along
the word `σ w`, composed with `φ`. -/
theorem frameDerivWord_comp [IsManifold J ∞ N]
    (hV' : ∀ j, ContMDiff J J.tangent ∞ (fun y ↦ (V' j y : TangentBundle J N)))
    (σ : ι → ι') {φ : M → N} {f : N → F} (hf : ContMDiff J 𝓘(𝕜, F) ∞ f)
    (hφ : MDifferentiable I J φ) (h : ∀ j x, mfderiv I J φ x (V j x) = V' (σ j) (φ x))
    (w : List ι) :
    frameDerivWord I V w (f ∘ φ) = frameDerivWord J V' (w.map σ) f ∘ φ := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [frameDerivWord_cons, ih, List.map_cons, frameDerivWord_cons]
    exact frameDeriv_comp ((hf.frameDerivWord hV' _).mdifferentiable (by simp)) hφ (h j)

/-- **Naturality of iterated derivatives along two families of vector fields.** If `dφ` carries
each vector field `V j` to `V' (σ j)` and each `W k` to `W' (τ k)`, then the iterated derivative of
`f ∘ φ` along a word `v` in the fields `W` and then a word `w` in the fields `V` is that of `f`
along the words `τ v` and `σ w`, composed with `φ`. -/
theorem frameDerivWord_frameDerivWord_comp [IsManifold J ∞ N] {κ κ' : Type*}
    {W : κ → Π x : M, TangentSpace I x} {W' : κ' → Π y : N, TangentSpace J y}
    (hV' : ∀ j, ContMDiff J J.tangent ∞ (fun y ↦ (V' j y : TangentBundle J N)))
    (hW' : ∀ k, ContMDiff J J.tangent ∞ (fun y ↦ (W' k y : TangentBundle J N)))
    (σ : ι → ι') (τ : κ → κ') {φ : M → N} {f : N → F} (hf : ContMDiff J 𝓘(𝕜, F) ∞ f)
    (hφ : MDifferentiable I J φ) (hV : ∀ j x, mfderiv I J φ x (V j x) = V' (σ j) (φ x))
    (hW : ∀ k x, mfderiv I J φ x (W k x) = W' (τ k) (φ x)) (w : List ι) (v : List κ) :
    frameDerivWord I V w (frameDerivWord I W v (f ∘ φ)) =
      frameDerivWord J V' (w.map σ) (frameDerivWord J W' (v.map τ) f) ∘ φ := by
  rw [frameDerivWord_comp hW' τ hf hφ hW,
    frameDerivWord_comp hV' σ (hf.frameDerivWord hW' _) hφ hV]

/-! ### Linear operations -/

/-- The derivative of a constant function along a vector field is zero. -/
@[simp]
theorem frameDeriv_const (V : ι → Π x : M, TangentSpace I x) (j : ι) (c : F) :
    frameDeriv I V j (fun _ : M ↦ c) = 0 := by
  funext x
  rw [frameDeriv_apply, mvfderiv_const, zero_apply, Pi.zero_apply]

/-- The derivative of a locally constant function along a vector field is zero. -/
theorem _root_.IsLocallyConstant.frameDeriv_eq_zero {f : M → F} (hf : IsLocallyConstant f)
    (V : ι → Π x : M, TangentSpace I x) (j : ι) : frameDeriv I V j f = 0 :=
  funext fun x ↦ by rw [frameDeriv_apply, hf.mvfderiv_eq_zero, zero_apply, Pi.zero_apply]

/-- The derivative of the zero function along a vector field is zero. -/
@[simp]
theorem frameDeriv_zero (V : ι → Π x : M, TangentSpace I x) (j : ι) :
    frameDeriv I V j (0 : M → F) = 0 :=
  frameDeriv_const V j 0

/-- Iterated derivatives of the zero function along vector fields are zero. -/
@[simp]
theorem frameDerivWord_zero (V : ι → Π x : M, TangentSpace I x) (w : List ι) :
    frameDerivWord I V w (0 : M → F) = 0 := by
  induction w with
  | nil => simp
  | cons j w ih => rw [frameDerivWord_cons, ih, frameDeriv_zero]

/-- The derivative of a sum of differentiable functions along a vector field. -/
theorem frameDeriv_add (V : ι → Π x : M, TangentSpace I x) (j : ι) {f g : M → F}
    (hf : MDifferentiable I 𝓘(𝕜, F) f) (hg : MDifferentiable I 𝓘(𝕜, F) g) :
    frameDeriv I V j (f + g) = frameDeriv I V j f + frameDeriv I V j g := by
  funext x
  rw [Pi.add_apply, frameDeriv_apply, frameDeriv_apply, frameDeriv_apply,
    mvfderiv_add (hf x) (hg x), add_apply]

/-- The derivative of a difference of differentiable functions along a vector field. -/
theorem frameDeriv_sub (V : ι → Π x : M, TangentSpace I x) (j : ι) {f g : M → F}
    (hf : MDifferentiable I 𝓘(𝕜, F) f) (hg : MDifferentiable I 𝓘(𝕜, F) g) :
    frameDeriv I V j (f - g) = frameDeriv I V j f - frameDeriv I V j g := by
  funext x
  rw [Pi.sub_apply, frameDeriv_apply, frameDeriv_apply, frameDeriv_apply,
    mvfderiv_sub (hf x) (hg x), sub_apply]

/-- The derivative along a vector field commutes with postcomposition with a continuous linear
map. -/
theorem frameDeriv_clm_comp (V : ι → Π x : M, TangentSpace I x) (j : ι) (L : F →L[𝕜] F')
    {f : M → F} (hf : MDifferentiable I 𝓘(𝕜, F) f) :
    frameDeriv I V j (L ∘ f) = L ∘ frameDeriv I V j f :=
  funext fun x ↦ by
    rw [comp_apply, frameDeriv_apply, frameDeriv_apply, L.mvfderiv_comp_apply (hf x)]

/-- **The product rule** for the derivative along a vector field of a continuous bilinear map `L`
applied to two functions: `L_j (L(f, g)) = L(f, L_j g) + L(L_j f, g)`. -/
theorem frameDeriv_of_bilinear {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace 𝕜 F'']
    (V : ι → Π x : M, TangentSpace I x) (j : ι) (L : F →L[𝕜] F' →L[𝕜] F'') {f : M → F}
    {g : M → F'} (hf : MDifferentiable I 𝓘(𝕜, F) f) (hg : MDifferentiable I 𝓘(𝕜, F') g) :
    frameDeriv I V j (fun x ↦ L (f x) (g x)) =
      (fun x ↦ L (f x) (frameDeriv I V j g x)) + fun x ↦ L (frameDeriv I V j f x) (g x) := by
  funext x
  have hLf : MDifferentiableAt I 𝓘(𝕜, F' →L[𝕜] F'') (L ∘ f) x :=
    L.differentiableAt.comp_mdifferentiableAt (hf x)
  have h := mvfderiv_clm_apply hLf (hg x) (V j x)
  rw [L.mvfderiv_comp_apply (hf x), add_comm] at h
  simpa only [Pi.add_apply, frameDeriv_apply, comp_apply] using h

/-- **The product rule** for the derivative along a vector field, for functions with values in a
normed algebra. -/
theorem frameDeriv_mul {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    (V : ι → Π x : M, TangentSpace I x) (j : ι) {f g : M → A}
    (hf : MDifferentiable I 𝓘(𝕜, A) f) (hg : MDifferentiable I 𝓘(𝕜, A) g) :
    frameDeriv I V j (f * g) = f * frameDeriv I V j g + frameDeriv I V j f * g := by
  funext x
  rw [frameDeriv_apply, ← smul_eq_mul f g, mvfderiv_smul_algebra (hf x) (hg x)]
  simp [frameDeriv_apply]

/-- The derivative along a vector field commutes with multiplication by a constant. -/
theorem frameDeriv_const_smul {R : Type*} [Monoid R] [DistribMulAction R F] [SMulCommClass 𝕜 R F]
    [ContinuousConstSMul R F] (V : ι → Π x : M, TangentSpace I x) (j : ι) (c : R) {f : M → F}
    (hf : MDifferentiable I 𝓘(𝕜, F) f) :
    frameDeriv I V j (c • f) = c • frameDeriv I V j f := by
  have h (g : M → F) : ⇑(c • ContinuousLinearMap.id 𝕜 F) ∘ g = c • g := funext fun x ↦ by
    rw [comp_apply, smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply]
  rw [← h, frameDeriv_clm_comp V j _ hf, h]

/-- A version of `TauCeti.frameDeriv_const_smul` without differentiability hypothesis, for a scalar
in a division semiring such as the base field: the derivative along a vector field commutes with
multiplication by any constant. -/
@[simp]
theorem frameDeriv_const_smul_field {R : Type*} [DivisionSemiring R] [Module R F]
    [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F] (V : ι → Π x : M, TangentSpace I x) (j : ι)
    (c : R) (f : M → F) :
    frameDeriv I V j (c • f) = c • frameDeriv I V j f :=
  funext fun x ↦ by
    rw [Pi.smul_apply, frameDeriv_apply, frameDeriv_apply, mvfderiv_const_smul_field, smul_apply]

/-- The derivative along a vector field commutes with negation, for every function `f`. -/
@[simp]
theorem frameDeriv_neg (V : ι → Π x : M, TangentSpace I x) (j : ι) (f : M → F) :
    frameDeriv I V j (-f) = -frameDeriv I V j f :=
  funext fun x ↦ by rw [Pi.neg_apply, frameDeriv_apply, frameDeriv_apply, mvfderiv_neg, neg_apply]

section Word

variable [IsManifold I ∞ M]
  (hV : ∀ j, ContMDiff I I.tangent ∞ (fun x ↦ (V j x : TangentBundle I M))) (w : List ι)
include hV

/-- Iterated derivatives of a sum of smooth functions along smooth vector fields. -/
theorem frameDerivWord_add {f g : M → F}
    (hf : ContMDiff I 𝓘(𝕜, F) ∞ f) (hg : ContMDiff I 𝓘(𝕜, F) ∞ g) :
    frameDerivWord I V w (f + g) = frameDerivWord I V w f + frameDerivWord I V w g := by
  induction w with
  | nil => simp
  | cons j w ih =>
    simp only [frameDerivWord_cons, ih]
    exact frameDeriv_add V j ((hf.frameDerivWord hV w).mdifferentiable (by simp))
      ((hg.frameDerivWord hV w).mdifferentiable (by simp))

/-- Iterated derivatives of a difference of smooth functions along smooth vector fields. -/
theorem frameDerivWord_sub {f g : M → F}
    (hf : ContMDiff I 𝓘(𝕜, F) ∞ f) (hg : ContMDiff I 𝓘(𝕜, F) ∞ g) :
    frameDerivWord I V w (f - g) = frameDerivWord I V w f - frameDerivWord I V w g := by
  induction w with
  | nil => simp
  | cons j w ih =>
    simp only [frameDerivWord_cons, ih]
    exact frameDeriv_sub V j ((hf.frameDerivWord hV w).mdifferentiable (by simp))
      ((hg.frameDerivWord hV w).mdifferentiable (by simp))

/-- Iterated derivatives along smooth vector fields commute with postcomposition with a continuous
linear map. -/
theorem frameDerivWord_clm_comp (L : F →L[𝕜] F') {f : M → F} (hf : ContMDiff I 𝓘(𝕜, F) ∞ f) :
    frameDerivWord I V w (L ∘ f) = L ∘ frameDerivWord I V w f := by
  induction w with
  | nil => simp
  | cons j w ih =>
    simp only [frameDerivWord_cons, ih]
    exact frameDeriv_clm_comp V j L ((hf.frameDerivWord hV w).mdifferentiable (by simp))

/-- Iterated derivatives along smooth vector fields commute with multiplication by a constant. -/
theorem frameDerivWord_const_smul {R : Type*} [Monoid R] [DistribMulAction R F]
    [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F] (c : R) {f : M → F}
    (hf : ContMDiff I 𝓘(𝕜, F) ∞ f) :
    frameDerivWord I V w (c • f) = c • frameDerivWord I V w f := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [frameDerivWord_cons, ih, frameDerivWord_cons,
      frameDeriv_const_smul V j c ((hf.frameDerivWord hV w).mdifferentiable (by simp))]

end Word

/-! ### Supports -/

/-- Iterated derivatives along vector fields do not enlarge the topological support. -/
theorem tsupport_frameDerivWord_subset (V : ι → Π x : M, TangentSpace I x) (w : List ι)
    (f : M → F) : tsupport (frameDerivWord I V w f) ⊆ tsupport f := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [frameDerivWord_cons, funext (frameDeriv_apply V j _)]
    exact (tsupport_mvfderiv_apply_subset _ (V j)).trans ih

end TauCeti
