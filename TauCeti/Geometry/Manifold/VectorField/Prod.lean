/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.IsManifold.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Product vector fields

Vector fields `X` on `M` and `Y` on `N` combine to the vector field `(X, Y)` on `M × N`, whose value
at `(x, y)` is `(X x, Y y)` under the identification of the tangent space of a product with the
product of the tangent spaces. Such a field is differentiable, respectively `C^n`, at `(x, y)` when
`X` is at `x` and `Y` is at `y`, and the Lie bracket of two product fields is computed factor by
factor: `[(X₁, X₂), (Y₁, Y₂)] = ([X₁, Y₁], [X₂, Y₂])`.

Product fields are the fields along which the geometry of a product manifold splits. The tangent
space at every point is spanned by values of product fields, and differential operators such as the
Levi-Civita connection of a product metric are computed on them.

A vector-valued function on `M` composed with the projection `M × N → M` differentiates a product
field `(X, Y)` along `X` only (`TauCeti.mvfderiv_comp_fst_apply`), and symmetrically for `N`; this
is what makes the bracket of product fields split.

## Main definitions

* `TauCeti.Manifold.prodVectorField`: the vector field `(X, Y)` on `M × N`.

## Main results

* `TauCeti.Manifold.prodVectorField_add`, `TauCeti.Manifold.prodVectorField_smul`,
  `TauCeti.Manifold.prodVectorField_neg`: product fields are linear in the pair of their factors.
* `TauCeti.Manifold.mdifferentiableAt_prodVectorField`,
  `TauCeti.Manifold.contMDiffAt_prodVectorField` and `TauCeti.Manifold.contMDiff_prodVectorField`:
  regularity of product fields.
* `TauCeti.Manifold.contMDiff_prodVectorField_chartedSpaceProd`: the same for the model
  `𝓘(𝕜, E × E')` in the product charts with values in `E × E'` (`TauCeti.chartedSpaceProd`).
* `IsMIntegralCurve.prodMk`: a pair of integral curves of the factors is an integral curve of the
  product field.
* `TauCeti.Manifold.mlieBracket_prodVectorField`: the Lie bracket of product fields is the product
  of the Lie brackets.
* `TauCeti.Manifold.mlieBracket_prodVectorField_horizontal_vertical`: horizontal and vertical
  lifts commute.
* `TauCeti.Manifold.mlieBracket_prodVectorField_vertical_vertical`: the bracket of vertical
  lifts is the vertical lift of the bracket.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 8
  (vector fields and Lie brackets).
-/

public section

noncomputable section

open Bundle FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-! ### Product vector fields -/

/-- The vector field on `M × N` whose value at `p` is `(X p.1, Y p.2)`. -/
def prodVectorField (X : Π x : M, TangentSpace I x) (Y : Π y : N, TangentSpace J y) :
    Π p : M × N, TangentSpace (I.prod J) p :=
  fun p ↦ (X p.1, Y p.2)

/-- The components of a product field are the values of its factors. Not a `simp` lemma, since
`simp` already removes `tangentSpaceProdEquiv` by `TauCeti.Manifold.tangentSpaceProdEquiv_apply`. -/
theorem tangentSpaceProdEquiv_prodVectorField (X : Π x : M, TangentSpace I x)
    (Y : Π y : N, TangentSpace J y) (p : M × N) :
    tangentSpaceProdEquiv p (prodVectorField X Y p) = (X p.1, Y p.2) := by
  rw [tangentSpaceProdEquiv_apply]
  rfl

/-- The tangent vector with components the values of two vector fields is the value of their product
field. -/
theorem tangentSpaceProdEquiv_symm_eq_prodVectorField (X : Π x : M, TangentSpace I x)
    (Y : Π y : N, TangentSpace J y) (p : M × N) :
    (tangentSpaceProdEquiv p).symm (X p.1, Y p.2) = prodVectorField X Y p := by
  rw [ContinuousLinearEquiv.symm_apply_eq, tangentSpaceProdEquiv_prodVectorField]

/-- Near `p`, the extension of a product tangent vector is the product of the two
factor extensions. -/
theorem extend_eventuallyEq_prodVectorField [IsManifold I 1 M] [IsManifold J 1 N]
    (p : M × N) (v : E × E') :
    FiberBundle.extend (E × E') (E := TangentSpace (I.prod J)) (x := p) v =ᶠ[𝓝 p]
      prodVectorField (FiberBundle.extend E (E := TangentSpace I) (x := p.1) v.1)
        (FiberBundle.extend E' (E := TangentSpace J) (x := p.2) v.2) := by
  filter_upwards [(chartAt (ModelProd H H') p).open_source.mem_nhds (mem_chart_source _ _)]
    with q hq
  obtain ⟨hb₁, hb₂⟩ := mem_baseSet_trivializationAt_factors (I := I) (J := J) hq
  have hb : q ∈ (trivializationAt (E × E') (TangentSpace (I.prod J)) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  apply (tangentSpaceProdEquiv q).injective
  simp only [tangentSpaceProdEquiv_prodVectorField]
  rw [congrFun (extend_eq_trivializationAt_symm (I := I.prod J) (x := p) v) q,
    congrFun (extend_eq_trivializationAt_symm (I := I) (x := p.1) v.1) q.1,
    congrFun (extend_eq_trivializationAt_symm (I := J) (x := p.2) v.2) q.2]
  simpa only [Trivialization.symmL_apply _ hb, Trivialization.symmL_apply _ hb₁,
    Trivialization.symmL_apply _ hb₂] using
    tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := J) hq v

/-- The first component of a product field is the value of its first factor. -/
@[simp]
theorem prodVectorField_fst (X : Π x : M, TangentSpace I x) (Y : Π y : N, TangentSpace J y)
    (p : M × N) : (prodVectorField X Y p).1 = X p.1 :=
  (rfl)

/-- The second component of a product field is the value of its second factor. -/
@[simp]
theorem prodVectorField_snd (X : Π x : M, TangentSpace I x) (Y : Π y : N, TangentSpace J y)
    (p : M × N) : (prodVectorField X Y p).2 = Y p.2 :=
  (rfl)

/-- Product fields are additive in the pair of their factors. -/
@[simp]
theorem prodVectorField_add (X X' : Π x : M, TangentSpace I x) (Y Y' : Π y : N, TangentSpace J y) :
    prodVectorField (X + X') (Y + Y') = prodVectorField X Y + prodVectorField X' Y' :=
  (rfl)

/-- Scaling both factors of a product field scales the field. -/
@[simp]
theorem prodVectorField_smul (c : 𝕜) (X : Π x : M, TangentSpace I x)
    (Y : Π y : N, TangentSpace J y) :
    prodVectorField (c • X) (c • Y) = c • prodVectorField X Y :=
  (rfl)

/-- Negating both factors of a product field negates the field. -/
@[simp]
theorem prodVectorField_neg (X : Π x : M, TangentSpace I x) (Y : Π y : N, TangentSpace J y) :
    prodVectorField (-X) (-Y) = -prodVectorField X Y :=
  (rfl)

section Regularity

variable [IsManifold I 1 M] [IsManifold J 1 N] {X : Π x : M, TangentSpace I x}
  {Y : Π y : N, TangentSpace J y} {p : M × N}

/-- A product of vector fields is `C^n` at `p` when the factors are `C^n` at `p.1` and `p.2`. -/
theorem contMDiffAt_prodVectorField {n : ℕ∞ω} (hX : ContMDiffAt I I.tangent n (T% X) p.1)
    (hY : ContMDiffAt J J.tangent n (T% Y) p.2) :
    ContMDiffAt (I.prod J) (I.prod J).tangent n (T% (prodVectorField X Y)) p :=
  (contMDiff_equivTangentBundleProd_symm (I := I) (M := M) (I' := J) (M' := N) _).comp p
    ((hX.comp p contMDiffAt_fst).prodMk (hY.comp p contMDiffAt_snd))

/-- A product of `C^n` vector fields is `C^n`. -/
theorem contMDiff_prodVectorField {n : ℕ∞ω} (hX : ContMDiff I I.tangent n (T% X))
    (hY : ContMDiff J J.tangent n (T% Y)) :
    ContMDiff (I.prod J) (I.prod J).tangent n (T% (prodVectorField X Y)) :=
  fun p ↦ contMDiffAt_prodVectorField (hX p.1) (hY p.2)

/-- A product field is `C^n` at a point exactly when each factor is `C^n` at its coordinate. -/
theorem contMDiffAt_prodVectorField_iff {n : ℕ∞ω} :
    ContMDiffAt (I.prod J) (I.prod J).tangent n (T% (prodVectorField X Y)) p ↔
      ContMDiffAt I I.tangent n (T% X) p.1 ∧ ContMDiffAt J J.tangent n (T% Y) p.2 := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ contMDiffAt_prodVectorField hx hy⟩
  have hs := (contMDiff_equivTangentBundleProd (I := I) (M := M) (I' := J) (M' := N)
    (n := n) _).comp p h
  exact ⟨hs.fst.comp p.1 (contMDiffAt_id.prodMk (contMDiffAt_const (c := p.2))),
    hs.snd.comp p.2 ((contMDiffAt_const (c := p.1)).prodMk contMDiffAt_id)⟩

/-- On a product of nonempty manifolds, a product field is `C^n` iff both factors are. -/
theorem contMDiff_prodVectorField_iff [Nonempty M] [Nonempty N] {n : ℕ∞ω} :
    ContMDiff (I.prod J) (I.prod J).tangent n (T% (prodVectorField X Y)) ↔
      ContMDiff I I.tangent n (T% X) ∧ ContMDiff J J.tangent n (T% Y) := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ contMDiff_prodVectorField hx hy⟩
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨y₀⟩ := ‹Nonempty N›
  exact ⟨fun x ↦ (contMDiffAt_prodVectorField_iff.1 (h (x, y₀))).1,
    fun y ↦ (contMDiffAt_prodVectorField_iff.1 (h (x₀, y))).2⟩

/-- A product of vector fields is differentiable at `p` when the factors are differentiable at
`p.1` and `p.2`. -/
theorem mdifferentiableAt_prodVectorField (hX : MDifferentiableAt I I.tangent (T% X) p.1)
    (hY : MDifferentiableAt J J.tangent (T% Y) p.2) :
    MDifferentiableAt (I.prod J) (I.prod J).tangent (T% (prodVectorField X Y)) p :=
  ((contMDiff_equivTangentBundleProd_symm (I := I) (M := M) (I' := J) (M' := N)
    (n := 1)).mdifferentiable one_ne_zero _).comp p
    ((hX.comp p mdifferentiableAt_fst).prodMk (hY.comp p mdifferentiableAt_snd))

end Regularity

/-! ### The Lie bracket of product vector fields -/

section LieBracket

variable [CompleteSpace E] [CompleteSpace E'] [IsManifold I (minSmoothness 𝕜 2) M]
  [IsManifold J (minSmoothness 𝕜 2) N] {X₁ Y₁ : Π x : M, TangentSpace I x}
  {X₂ Y₂ : Π y : N, TangentSpace J y} {p : M × N}

private theorem fst_mlieBracket_prodVectorField (hX₁ : MDifferentiableAt I I.tangent (T% X₁) p.1)
    (hY₁ : MDifferentiableAt I I.tangent (T% Y₁) p.1)
    (hX₂ : MDifferentiableAt J J.tangent (T% X₂) p.2)
    (hY₂ : MDifferentiableAt J J.tangent (T% Y₂) p.2) :
    (mlieBracket (I.prod J) (prodVectorField X₁ X₂) (prodVectorField Y₁ Y₂) p).1 =
      mlieBracket I X₁ Y₁ p.1 := by
  have h1 : (1 : ℕ∞ω) ≤ minSmoothness 𝕜 2 :=
    (show (1 : ℕ∞ω) ≤ 2 by norm_num).trans le_minSmoothness
  have : IsManifold I 1 M := .of_le h1
  have : IsManifold J 1 N := .of_le h1
  -- Test the bracket of the product fields against the chart of `M` at `p.1`, composed with
  -- the projection: this differentiates product fields through their `M`-component only.
  set φ := extChartAt I p.1
  have hφ : ContMDiffAt I 𝓘(𝕜, E) (minSmoothness 𝕜 2) φ p.1 := contMDiffAt_extChartAt
  have hprod := mvfderiv_mlieBracket (hφ.comp p contMDiffAt_fst) le_rfl
    (mdifferentiableAt_prodVectorField hX₁ hX₂) (mdifferentiableAt_prodVectorField hY₁ hY₂)
  have hW (W₁ : Π x : M, TangentSpace I x) (W₂ : Π y : N, TangentSpace J y) :
      (fun q ↦ mvfderiv (I.prod J) (φ ∘ Prod.fst) q (prodVectorField W₁ W₂ q)) =
        (fun x ↦ mvfderiv I φ x (W₁ x)) ∘ Prod.fst :=
    funext fun q ↦ mvfderiv_comp_fst_apply φ q _
  rw [hW, hW, mvfderiv_comp_fst_apply, mvfderiv_comp_fst_apply, mvfderiv_comp_fst_apply,
    prodVectorField_fst, prodVectorField_fst] at hprod
  exact eq_mlieBracket_of_mvfderiv_extChartAt hX₁ hY₁ hprod

private theorem snd_mlieBracket_prodVectorField (hX₁ : MDifferentiableAt I I.tangent (T% X₁) p.1)
    (hY₁ : MDifferentiableAt I I.tangent (T% Y₁) p.1)
    (hX₂ : MDifferentiableAt J J.tangent (T% X₂) p.2)
    (hY₂ : MDifferentiableAt J J.tangent (T% Y₂) p.2) :
    (mlieBracket (I.prod J) (prodVectorField X₁ X₂) (prodVectorField Y₁ Y₂) p).2 =
      mlieBracket J X₂ Y₂ p.2 := by
  have h1 : (1 : ℕ∞ω) ≤ minSmoothness 𝕜 2 :=
    (show (1 : ℕ∞ω) ≤ 2 by norm_num).trans le_minSmoothness
  have : IsManifold I 1 M := .of_le h1
  have : IsManifold J 1 N := .of_le h1
  -- Test the bracket of the product fields against the chart of `N` at `p.2`, composed with
  -- the projection: this differentiates product fields through their `N`-component only.
  set φ := extChartAt J p.2
  have hφ : ContMDiffAt J 𝓘(𝕜, E') (minSmoothness 𝕜 2) φ p.2 := contMDiffAt_extChartAt
  have hprod := mvfderiv_mlieBracket (hφ.comp p contMDiffAt_snd) le_rfl
    (mdifferentiableAt_prodVectorField hX₁ hX₂) (mdifferentiableAt_prodVectorField hY₁ hY₂)
  have hW (W₁ : Π x : M, TangentSpace I x) (W₂ : Π y : N, TangentSpace J y) :
      (fun q ↦ mvfderiv (I.prod J) (φ ∘ Prod.snd) q (prodVectorField W₁ W₂ q)) =
        (fun y ↦ mvfderiv J φ y (W₂ y)) ∘ Prod.snd :=
    funext fun q ↦ mvfderiv_comp_snd_apply φ q _
  rw [hW, hW, mvfderiv_comp_snd_apply, mvfderiv_comp_snd_apply, mvfderiv_comp_snd_apply,
    prodVectorField_snd, prodVectorField_snd] at hprod
  exact eq_mlieBracket_of_mvfderiv_extChartAt hX₂ hY₂ hprod

/-- The Lie bracket of two product vector fields is the product of the Lie brackets of their
factors: `[(X₁, X₂), (Y₁, Y₂)] = ([X₁, Y₁], [X₂, Y₂])` at every point where the four factors are
differentiable. -/
theorem mlieBracket_prodVectorField (hX₁ : MDifferentiableAt I I.tangent (T% X₁) p.1)
    (hY₁ : MDifferentiableAt I I.tangent (T% Y₁) p.1)
    (hX₂ : MDifferentiableAt J J.tangent (T% X₂) p.2)
    (hY₂ : MDifferentiableAt J J.tangent (T% Y₂) p.2) :
    mlieBracket (I.prod J) (prodVectorField X₁ X₂) (prodVectorField Y₁ Y₂) p =
      prodVectorField (mlieBracket I X₁ Y₁) (mlieBracket J X₂ Y₂) p :=
  Prod.ext (fst_mlieBracket_prodVectorField hX₁ hY₁ hX₂ hY₂)
    (snd_mlieBracket_prodVectorField hX₁ hY₁ hX₂ hY₂)

/-- Horizontal and vertical lifts of vector fields on a product manifold commute at every point
where the two fields are differentiable. -/
@[simp]
theorem mlieBracket_prodVectorField_horizontal_vertical
    {X : Π x : M, TangentSpace I x} {V : Π y : N, TangentSpace J y}
    (hX : MDifferentiableAt I I.tangent (T% X) p.1)
    (hV : MDifferentiableAt J J.tangent (T% V) p.2) :
    mlieBracket (I.prod J) (prodVectorField X 0) (prodVectorField 0 V) p = 0 := by
  have h1 : (1 : ℕ∞ω) ≤ minSmoothness 𝕜 2 :=
    (show (1 : ℕ∞ω) ≤ 2 by norm_num).trans le_minSmoothness
  have : IsManifold I 1 M := .of_le h1
  have : IsManifold J 1 N := .of_le h1
  have h0M : MDifferentiableAt I I.tangent (T% (0 : Π x : M, TangentSpace I x)) p.1 :=
    ((contMDiff_zeroSection 𝕜 (TangentSpace I)).mdifferentiableAt one_ne_zero)
  have h0N : MDifferentiableAt J J.tangent (T% (0 : Π y : N, TangentSpace J y)) p.2 :=
    ((contMDiff_zeroSection 𝕜 (TangentSpace J)).mdifferentiableAt one_ne_zero)
  rw [mlieBracket_prodVectorField hX h0M h0N hV]
  simp only [prodVectorField, mlieBracket_zero_right, mlieBracket_zero_left]
  exact Prod.mk_zero_zero

/-- The bracket of two vertical fields is the vertical lift of their bracket on the second
factor. -/
@[simp]
theorem mlieBracket_prodVectorField_vertical_vertical
    (hX : MDifferentiableAt J J.tangent (T% X₂) p.2)
    (hY : MDifferentiableAt J J.tangent (T% Y₂) p.2) :
    mlieBracket (I.prod J) (prodVectorField 0 X₂) (prodVectorField 0 Y₂) p =
      prodVectorField 0 (mlieBracket J X₂ Y₂) p := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hmin : (1 : ℕ∞ω) ≤ minSmoothness 𝕜 2 := h12.trans le_minSmoothness
  have : IsManifold I 1 M := .of_le hmin
  have h0 : MDifferentiableAt I I.tangent (T% (0 : Π x : M, TangentSpace I x)) p.1 :=
    (contMDiff_zeroSection 𝕜 (TangentSpace I)).mdifferentiableAt one_ne_zero
  rw [mlieBracket_prodVectorField h0 h0 hX hY, mlieBracket_self]

end LieBracket

end TauCeti.Manifold

/-! ### Integral curves of product vector fields -/

section IntegralCurve

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
  [ChartedSpace H' N]

/-- **A pair of integral curves is an integral curve of the product field.** If `γ` is an integral
curve of `X` and `δ` one of `Y`, then `t ↦ (γ t, δ t)` is an integral curve of
`TauCeti.Manifold.prodVectorField X Y`. -/
theorem IsMIntegralCurve.prodMk {X : Π x : M, TangentSpace I x} {Y : Π y : N, TangentSpace J y}
    {γ : ℝ → M} {δ : ℝ → N} (hγ : IsMIntegralCurve γ X) (hδ : IsMIntegralCurve δ Y) :
    IsMIntegralCurve (fun t ↦ (γ t, δ t)) (TauCeti.Manifold.prodVectorField X Y) := fun t ↦
  -- The derivative of the pair sends `c` to `(c • X (γ t), c • Y (δ t))`, which is
  -- `c • prodVectorField X Y (γ t, δ t)` by the definitions of `prodVectorField` and of the scalar
  -- action on a product.
  ((hγ t).prodMk (hδ t)).congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

end IntegralCurve

/-! ### Product vector fields for the model `𝓘(𝕜, E × E')` -/

namespace TauCeti.Manifold

variable {𝕜 E E' M N : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace M]
  [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(𝕜, E) 1 M]
  [IsManifold 𝓘(𝕜, E') 1 N]

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

/-- A product of `C^n` vector fields is `C^n` for the model `𝓘(𝕜, E × E')`, in the product charts
with values in `E × E'` (`TauCeti.chartedSpaceProd`). -/
theorem contMDiff_prodVectorField_chartedSpaceProd {n : ℕ∞ω}
    {X : Π x : M, TangentSpace 𝓘(𝕜, E) x} {Y : Π y : N, TangentSpace 𝓘(𝕜, E') y}
    (hX : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E).tangent n (T% X))
    (hY : ContMDiff 𝓘(𝕜, E') 𝓘(𝕜, E').tangent n (T% Y)) :
    ContMDiff 𝓘(𝕜, E × E') 𝓘(𝕜, E × E').tangent n
      (fun p ↦ (⟨p, prodVectorField X Y p⟩ : TangentBundle 𝓘(𝕜, E × E') (M × N))) := by
  -- `𝓘(𝕜, E × E')` equals the product model `𝓘(𝕜, E).prod 𝓘(𝕜, E')` but is not definitionally
  -- equal to it, and the tangent bundles of the two models carry their own manifold instances.
  -- So the equality is used through a model `I₀`, which is then substituted.
  suffices ∀ I₀ : ModelWithCorners 𝕜 (E × E') (E × E'), I₀ = 𝓘(𝕜, E).prod 𝓘(𝕜, E') →
      ∀ [IsManifold I₀ 1 (M × N)], ContMDiff I₀ I₀.tangent n
        (fun p ↦ (⟨p, prodVectorField X Y p⟩ : TangentBundle I₀ (M × N))) from
    this _ modelWithCornersSelf_prod
  rintro I₀ rfl _
  exact contMDiff_prodVectorField hX hY

end TauCeti.Manifold
