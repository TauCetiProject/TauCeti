/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Cone
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Isotropic.Basic
import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Isotropic.ComplexSectional
import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.QuarterPinching
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Compact
import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Analysis.Normed.Module.HalfSpace

/-!
# The cones of nonnegative isotropic curvature

On a real inner product space `V`, the four-frame conditions `TauCeti.FourTensor.IsPICFourFrame`
(nonnegative isotropic curvature) and `TauCeti.FourTensor.IsPIC2FourFrame` cut out closed convex
cones in the space `algebraicCurvatureSubmodule V` of algebraic curvature tensors. This file
packages them as `ProperCone ℝ` objects, the carrier of the other basic curvature cones
(`TauCeti.FourTensor.nonnegCurvatureOperatorCone` and its companions), and records their first
properties.

Both conditions quantify over orthonormal four-frames, so both cones are the whole space when
`dim V < 4`. In dimension at least four the PIC2 cone lies in the cone of nonnegative sectional
curvature, hence is salient. The cone of nonnegative isotropic curvature is not salient in
dimension four: for a symmetric bilinear form `h`, the isotropic expression of the Ricci-type
tensor `h ⊙ g` on an orthonormal four-frame `f` is `2 ∑ᵢ h(fᵢ, fᵢ)`, which in dimension four is
`2 tr h`, so `h ⊙ g` and `-(h ⊙ g)` both have nonnegative isotropic curvature when `h` is
traceless. The positive multiples of the round tensor lie in the interior of the PIC2 cone, hence
of both cones.

The PIC2 cone sits between the cone of nonnegative curvature operators and the cone of
nonnegative sectional curvature (Brendle–Schoen, Proposition 12). For the first inclusion, the
isotropic expression of `r` on vectors `f₀, f₁, f₂, f₃` is `⟪R α, α⟫ + ⟪R β, β⟫`, where
`R = curvatureEndomorphism r` and `α = f₀ ∧ f₂ - f₁ ∧ f₃`, `β = f₀ ∧ f₃ + f₁ ∧ f₂` are the real
and imaginary parts of the complex bivector `(f₀ + i f₁) ∧ (f₂ + i f₃)`. In particular the PIC2
cone contains every plane curvature tensor, and in dimension at least four its nonzero elements
have positive scalar curvature.

## Main definitions

* `TauCeti.FourTensor.picCone`: the cone of algebraic curvature tensors with nonnegative isotropic
  curvature.
* `TauCeti.FourTensor.pic2Cone`: the cone of algebraic curvature tensors satisfying PIC2.

## Main results

* `TauCeti.FourTensor.pic2Cone_le_picCone` and
  `TauCeti.FourTensor.pic2Cone_le_nonnegSectionalCurvatureCone`: the inclusions, the second in
  dimension at least four.
* `TauCeti.FourTensor.comap_algebraicCurvaturePullback_picCone` and
  `TauCeti.FourTensor.comap_algebraicCurvaturePullback_pic2Cone`: orthogonal invariance.
* `TauCeti.FourTensor.salient_pic2Cone`: the PIC2 cone is salient in dimension at least four.
* `TauCeti.FourTensor.IsAlgebraicCurvature.isotropicExpression_eq_inner_curvatureEndomorphism_add`:
  the isotropic expression as a sum of two values of the curvature operator.
* `TauCeti.FourTensor.nonnegCurvatureOperatorCone_le_pic2Cone`: a nonnegative curvature operator
  satisfies PIC2.
* `TauCeti.FourTensor.scalar_pos_of_mem_pic2Cone`: in dimension at least four, nonzero elements of
  the PIC2 cone have positive scalar curvature.
* `TauCeti.FourTensor.mem_interior_picCone` and `TauCeti.FourTensor.mem_interior_pic2Cone`: the
  interiors are the strict conditions.
* `TauCeti.FourTensor.nonempty_interior_pic2Cone` and
  `TauCeti.FourTensor.nonempty_interior_picCone`: both cones have nonempty interior.
* `TauCeti.FourTensor.isotropicExpression_kulkarniNomizu_innerₗ_of_finrank_eq_four`: in dimension
  four the isotropic expression of `h ⊙ g` on an orthonormal four-frame is `2 tr h`.
* `TauCeti.FourTensor.not_salient_picCone`: in dimension four the cone of nonnegative isotropic
  curvature contains a line.

## References

* M. Micallef and J. D. Moore, *Minimal two-spheres and the topology of manifolds with positive
  curvature on totally isotropic two-planes*, Ann. of Math. (2) 127 (1988), 199–227.
* S. Brendle and R. Schoen, *Manifolds with 1/4-pinched curvature are space forms*,
  J. Amer. Math. Soc. 22 (2009), 287–307, Section 2 and Proposition 12.
-/

public section

open Set
open LinearMap (BilinForm)
open scoped RealInnerProductSpace

noncomputable section

namespace TauCeti.FourTensor

section InnerProductSpace

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-! ### The defining functionals -/

/-- The value `pic2Expression r f l m`, as a continuous linear functional of the algebraic
curvature tensor `r`. -/
private def pic2ExpressionL (f : Fin 4 → V) (l m : ℝ) : algebraicCurvatureSubmodule V →L[ℝ] ℝ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 ↦ V) ℝ ![f 0, f 2, f 0, f 2] +
    l ^ 2 • ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 ↦ V) ℝ ![f 0, f 3, f 0, f 3] +
    m ^ 2 • ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 ↦ V) ℝ ![f 1, f 2, f 1, f 2] +
    (l ^ 2 * m ^ 2) • ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 ↦ V) ℝ
      ![f 1, f 3, f 1, f 3] -
    (2 * l * m) • ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 ↦ V) ℝ
      ![f 0, f 1, f 2, f 3]).comp (algebraicCurvatureSubmodule V).subtypeL

private theorem pic2ExpressionL_apply (f : Fin 4 → V) (l m : ℝ)
    (r : algebraicCurvatureSubmodule V) :
    pic2ExpressionL f l m r = pic2Expression r.val f l m := by
  simp [pic2ExpressionL, pic2Expression_def]

/-! ### The cones -/

variable (V) in
/-- The cone of algebraic curvature tensors with nonnegative isotropic curvature:
`isotropicExpression r f ≥ 0` on every orthonormal four-frame `f`. When `V` has no orthonormal
four-frame the condition is vacuous. -/
def picCone : ProperCone ℝ (algebraicCurvatureSubmodule V) :=
  ⨅ (f : Fin 4 → V) (_ : Orthonormal ℝ f), (ProperCone.positive ℝ ℝ).comap (pic2ExpressionL f 1 1)

variable (V) in
/-- The PIC2 cone of algebraic curvature tensors: `pic2Expression r f l m ≥ 0` on every
orthonormal four-frame `f` and all `l, m ∈ [-1, 1]`. When `V` has no orthonormal four-frame the
condition is vacuous. -/
def pic2Cone : ProperCone ℝ (algebraicCurvatureSubmodule V) :=
  ⨅ (f : Fin 4 → V) (_ : Orthonormal ℝ f) (l : Icc (-1 : ℝ) 1) (m : Icc (-1 : ℝ) 1),
    (ProperCone.positive ℝ ℝ).comap (pic2ExpressionL f l m)

@[simp]
theorem mem_picCone {r : algebraicCurvatureSubmodule V} :
    r ∈ picCone V ↔ IsPICFourFrame r.val := by
  simp [picCone, pic2ExpressionL_apply, isPICFourFrame_def, isotropicExpression_def]

@[simp]
theorem mem_pic2Cone {r : algebraicCurvatureSubmodule V} :
    r ∈ pic2Cone V ↔ IsPIC2FourFrame r.val := by
  simp [pic2Cone, pic2ExpressionL_apply, isPIC2FourFrame_def]

/-- The carrier of the cone of nonnegative isotropic curvature is the set of algebraic curvature
tensors satisfying `IsPICFourFrame`. -/
theorem coe_picCone :
    (picCone V : Set (algebraicCurvatureSubmodule V)) = {q | IsPICFourFrame q.val} :=
  Set.ext fun _ ↦ mem_picCone

/-- The carrier of the PIC2 cone is the set of algebraic curvature tensors satisfying
`IsPIC2FourFrame`. -/
theorem coe_pic2Cone :
    (pic2Cone V : Set (algebraicCurvatureSubmodule V)) = {q | IsPIC2FourFrame q.val} :=
  Set.ext fun _ ↦ mem_pic2Cone

/-! ### Inclusions and low dimensions -/

/-- PIC2 implies nonnegative isotropic curvature. -/
theorem pic2Cone_le_picCone : pic2Cone V ≤ picCone V := fun _ hr ↦
  mem_picCone.mpr (mem_pic2Cone.mp hr).isPICFourFrame

/-- In dimension less than four there is no orthonormal four-frame, so every algebraic curvature
tensor satisfies PIC2. -/
theorem pic2Cone_eq_top [FiniteDimensional ℝ V] (hn : Module.finrank ℝ V < 4) : pic2Cone V = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_pic2Cone.mpr <| (isPIC2FourFrame_def _).2 fun _ hf ↦ by
    have := hf.linearIndependent.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega

/-- In dimension less than four there is no orthonormal four-frame, so every algebraic curvature
tensor has nonnegative isotropic curvature. -/
theorem picCone_eq_top [FiniteDimensional ℝ V] (hn : Module.finrank ℝ V < 4) : picCone V = ⊤ :=
  top_unique <| (pic2Cone_eq_top hn).ge.trans pic2Cone_le_picCone

/-- In dimension at least four, PIC2 implies nonnegative sectional curvature: every orthonormal
pair `(u, v)` extends to an orthonormal four-frame, on which `pic2Expression` at `l = m = 0` is
`r(u, v, u, v)`. -/
theorem pic2Cone_le_nonnegSectionalCurvatureCone (hn : 4 ≤ Module.finrank ℝ V) :
    pic2Cone V ≤ nonnegSectionalCurvatureCone V := fun r hr ↦
  mem_nonnegSectionalCurvatureCone.mpr
    ((mem_pic2Cone.mp hr).apply_self_nonneg (mem_algebraicCurvatureSubmodule.mp r.property) hn)

/-- In dimension at least four the PIC2 cone contains no line through the origin: if `r` and `-r`
both satisfy PIC2, then `r = 0`. -/
theorem eq_zero_of_mem_pic2Cone_of_neg_mem (hn : 4 ≤ Module.finrank ℝ V)
    {r : algebraicCurvatureSubmodule V} (hr : r ∈ pic2Cone V) (hr' : -r ∈ pic2Cone V) : r = 0 :=
  eq_zero_of_mem_nonnegSectionalCurvatureCone_of_neg_mem
    (pic2Cone_le_nonnegSectionalCurvatureCone hn hr)
    (pic2Cone_le_nonnegSectionalCurvatureCone hn hr')

/-- In dimension at least four the PIC2 cone is salient. In lower dimensions it is the whole
space (`TauCeti.FourTensor.pic2Cone_eq_top`). -/
theorem salient_pic2Cone (hn : 4 ≤ Module.finrank ℝ V) :
    ConvexCone.Salient (R := ℝ) (G := algebraicCurvatureSubmodule V)
      (pic2Cone V : ConvexCone ℝ _) :=
  fun _ hr hr₀ hr' ↦ hr₀ (eq_zero_of_mem_pic2Cone_of_neg_mem hn hr hr')

/-! ### Orthogonal invariance -/

/-- The cone of nonnegative isotropic curvature is invariant under linear isometric
equivalences. -/
theorem comap_algebraicCurvaturePullback_picCone (e : W ≃ₗᵢ[ℝ] V) :
    (picCone W).comap (algebraicCurvaturePullback e.toLinearIsometry.toContinuousLinearMap) =
      picCone V := by
  ext r
  simp only [ProperCone.mem_comap, mem_picCone, coe_algebraicCurvaturePullback]
  exact isPICFourFrame_compContinuousLinearMap_linearIsometryEquiv e

/-- The PIC2 cone is invariant under linear isometric equivalences. -/
theorem comap_algebraicCurvaturePullback_pic2Cone (e : W ≃ₗᵢ[ℝ] V) :
    (pic2Cone W).comap (algebraicCurvaturePullback e.toLinearIsometry.toContinuousLinearMap) =
      pic2Cone V := by
  ext r
  simp only [ProperCone.mem_comap, mem_pic2Cone, coe_algebraicCurvaturePullback]
  exact isPIC2FourFrame_compContinuousLinearMap_linearIsometryEquiv e

end InnerProductSpace

section FiniteDimensional

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Interiors -/

/-- An algebraic curvature tensor lies in the interior of the cone of nonnegative isotropic
curvature exactly when its isotropic expression is positive on every orthonormal four-frame. -/
@[simp]
theorem mem_interior_picCone {r : algebraicCurvatureSubmodule V} :
    r ∈ interior (picCone V : Set (algebraicCurvatureSubmodule V)) ↔
      ∀ f : Fin 4 → V, Orthonormal ℝ f → 0 < isotropicExpression r.val f := by
  have hset : (picCone V : Set (algebraicCurvatureSubmodule V)) =
      {q | ∀ f ∈ {f : Fin 4 → V | Orthonormal ℝ f}, 0 ≤ pic2ExpressionL f 1 1 q} := by
    rw [coe_picCone]
    ext q
    simp [pic2ExpressionL_apply, isPICFourFrame_def, isotropicExpression_def]
  rw [hset, interior_setOf_forall_mem_nonneg_apply (E := algebraicCurvatureSubmodule V)
    isCompact_setOfPred_orthonormal
    (continuousOn_clm_apply.mpr fun q ↦ by
      simp only [pic2ExpressionL_apply]
      exact (continuous_pic2Expression.comp ((Continuous.prodMk_right q.val).comp
        (Continuous.prodMk_left ((1 : ℝ), (1 : ℝ))))).continuousOn)
    fun f hf h ↦ by
      have := congr($h ⟨constantCurvature V,
        mem_algebraicCurvatureSubmodule.mpr isAlgebraicCurvature_constantCurvature⟩)
      simp only [pic2ExpressionL_apply, pic2Expression_constantCurvature hf, zero_apply] at this
      norm_num at this]
  simp [pic2ExpressionL_apply, isotropicExpression_def]

/-- An algebraic curvature tensor lies in the interior of the PIC2 cone exactly when
`pic2Expression` is positive on every orthonormal four-frame and all `l, m ∈ [-1, 1]`. -/
@[simp]
theorem mem_interior_pic2Cone {r : algebraicCurvatureSubmodule V} :
    r ∈ interior (pic2Cone V : Set (algebraicCurvatureSubmodule V)) ↔
      ∀ f : Fin 4 → V, Orthonormal ℝ f → ∀ l ∈ Icc (-1 : ℝ) 1,
        ∀ m ∈ Icc (-1 : ℝ) 1, 0 < pic2Expression r.val f l m := by
  rw [coe_pic2Cone, mem_interior_isPIC2FourFrame_iff_forall_pos]

/-- Every positive multiple of the constant-curvature tensor of the unit sphere lies in the
interior of the PIC2 cone. -/
theorem smul_constantCurvature_mem_interior_pic2Cone {κ : ℝ} (hκ : 0 < κ) :
    (⟨κ • constantCurvature V, Submodule.smul_mem _ κ (mem_algebraicCurvatureSubmodule.mpr
      isAlgebraicCurvature_constantCurvature)⟩ : algebraicCurvatureSubmodule V) ∈
      interior (pic2Cone V : Set (algebraicCurvatureSubmodule V)) :=
  coe_pic2Cone (V := V) ▸ smul_constantCurvature_mem_interior_isPIC2FourFrame hκ

/-- Every positive multiple of the constant-curvature tensor of the unit sphere lies in the
interior of the cone of nonnegative isotropic curvature. -/
theorem smul_constantCurvature_mem_interior_picCone {κ : ℝ} (hκ : 0 < κ) :
    (⟨κ • constantCurvature V, Submodule.smul_mem _ κ (mem_algebraicCurvatureSubmodule.mpr
      isAlgebraicCurvature_constantCurvature)⟩ : algebraicCurvatureSubmodule V) ∈
      interior (picCone V : Set (algebraicCurvatureSubmodule V)) :=
  interior_mono pic2Cone_le_picCone (smul_constantCurvature_mem_interior_pic2Cone hκ)

/-- The PIC2 cone has nonempty interior. -/
theorem nonempty_interior_pic2Cone :
    (interior (pic2Cone V : Set (algebraicCurvatureSubmodule V))).Nonempty :=
  ⟨_, smul_constantCurvature_mem_interior_pic2Cone one_pos⟩

/-- The cone of nonnegative isotropic curvature has nonempty interior. -/
theorem nonempty_interior_picCone :
    (interior (picCone V : Set (algebraicCurvatureSubmodule V))).Nonempty :=
  ⟨_, smul_constantCurvature_mem_interior_picCone one_pos⟩

/-! ### Nonnegative curvature operators and positive scalar curvature -/

/-- **Isotropic curvature as a sum of two curvature-operator values.** For an algebraic curvature
tensor `r` with curvature operator `R = curvatureEndomorphism r` and vectors `f₀, f₁, f₂, f₃`,
the isotropic expression is `⟪R α, α⟫ + ⟪R β, β⟫` for the bivectors `α = f₀ ∧ f₂ - f₁ ∧ f₃` and
`β = f₀ ∧ f₃ + f₁ ∧ f₂`, the real and imaginary parts of `(f₀ + i f₁) ∧ (f₂ + i f₃)`. -/
theorem IsAlgebraicCurvature.isotropicExpression_eq_inner_curvatureEndomorphism_add
    {r : FourTensor V} (hr : IsAlgebraicCurvature r) (f : Fin 4 → V) :
    isotropicExpression r f =
      ⟪curvatureEndomorphism r
          (exteriorPower.ιMulti ℝ 2 ![f 0, f 2] - exteriorPower.ιMulti ℝ 2 ![f 1, f 3]),
        exteriorPower.ιMulti ℝ 2 ![f 0, f 2] - exteriorPower.ιMulti ℝ 2 ![f 1, f 3]⟫ +
      ⟪curvatureEndomorphism r
          (exteriorPower.ιMulti ℝ 2 ![f 0, f 3] + exteriorPower.ιMulti ℝ 2 ![f 1, f 2]),
        exteriorPower.ιMulti ℝ 2 ![f 0, f 3] + exteriorPower.ιMulti ℝ 2 ![f 1, f 2]⟫ := by
  simp only [map_sub, map_add, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    hr.inner_curvatureEndomorphism_ιMulti, isotropicExpression_apply]
  -- The mixed terms combine to `-2 r(f₀, f₁, f₂, f₃)` by pair interchange and first Bianchi.
  linarith [hr.cyclic_eq_zero (f 0) (f 1) (f 2) (f 3), hr.antisymm_first (f 2) (f 0) (f 1) (f 3),
    hr.swap_pairs (f 1) (f 2) (f 0) (f 3), hr.swap_pairs (f 1) (f 3) (f 0) (f 2),
    hr.antisymm_last (f 0) (f 3) (f 2) (f 1), hr.antisymm_first (f 3) (f 0) (f 1) (f 2),
    hr.swap_pairs (f 1) (f 2) (f 3) (f 0)]

/-- A nonnegative curvature operator satisfies PIC2: its isotropic expression on any four vectors
is a sum of two values of the curvature operator. -/
theorem nonnegCurvatureOperatorCone_le_pic2Cone : nonnegCurvatureOperatorCone V ≤ pic2Cone V :=
  fun r hr ↦ mem_pic2Cone.mpr <| isPIC2FourFrame_of_forall_isotropicExpression_nonneg fun f ↦ by
    have hR := mem_algebraicCurvatureSubmodule.mp r.property
    rw [hR.isotropicExpression_eq_inner_curvatureEndomorphism_add]
    exact add_nonneg (mem_nonnegCurvatureOperatorCone.mp hr _)
      (mem_nonnegCurvatureOperatorCone.mp hr _)

/-- In dimension at least four, a nonzero algebraic curvature tensor satisfying PIC2 has positive
scalar curvature. The dimension hypothesis is needed: below dimension four every algebraic
curvature tensor satisfies PIC2 (`TauCeti.FourTensor.pic2Cone_eq_top`). -/
theorem scalar_pos_of_mem_pic2Cone (hn : 4 ≤ Module.finrank ℝ V)
    {r : algebraicCurvatureSubmodule V} (hr : r ∈ pic2Cone V) (hr₀ : r ≠ 0) :
    0 < scalar r.val :=
  scalar_pos_of_mem_nonnegSectionalCurvatureCone (pic2Cone_le_nonnegSectionalCurvatureCone hn hr)
    hr₀

/-! ### Ricci-type tensors and the failure of salience in dimension four -/

/-- In dimension four, the isotropic expression of the Ricci-type tensor `h ⊙ g` on every
orthonormal four-frame is `2 tr h`. -/
theorem isotropicExpression_kulkarniNomizu_innerₗ_of_finrank_eq_four
    (hV : Module.finrank ℝ V = 4) (h : BilinForm ℝ V) {f : Fin 4 → V} (hf : Orthonormal ℝ f) :
    isotropicExpression (kulkarniNomizu h (innerₗ V)) f =
      2 * LinearMap.BilinMap.metricTrace h := by
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ V := by rw [Fintype.card_fin, hV]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    simpa using (basisOfOrthonormalOfCardEqFinrank hf hcard).span_eq.ge
  rw [isotropicExpression_kulkarniNomizu_innerₗ h hf,
    LinearMap.BilinMap.metricTrace_eq_sum h (OrthonormalBasis.mk hf hspan)]
  simp

/-- In dimension four, the Ricci-type tensor `h ⊙ g` of a symmetric bilinear form `h` has
nonnegative isotropic curvature exactly when `h` has nonnegative trace: its isotropic expression
is `2 tr h` on every orthonormal four-frame. In particular `h ⊙ g` and `-(h ⊙ g)` both have
nonnegative isotropic curvature when `h` is traceless. -/
theorem kulkarniNomizu_innerₗ_mem_picCone_iff (hV : Module.finrank ℝ V = 4)
    {h : BilinForm ℝ V} (hh : h.IsSymm) :
    (⟨kulkarniNomizu h (innerₗ V), mem_algebraicCurvatureSubmodule.mpr
      (isAlgebraicCurvature_kulkarniNomizu hh isSymm_innerₗ)⟩ : algebraicCurvatureSubmodule V) ∈
      picCone V ↔ 0 ≤ LinearMap.BilinMap.metricTrace h := by
  rw [mem_picCone, isPICFourFrame_def]
  refine ⟨fun H ↦ ?_, fun htr f hf ↦ ?_⟩
  · have := H _ ((stdOrthonormalBasis ℝ V).reindex (finCongr hV)).orthonormal
    rw [isotropicExpression_kulkarniNomizu_innerₗ_of_finrank_eq_four hV h
      ((stdOrthonormalBasis ℝ V).reindex (finCongr hV)).orthonormal] at this
    linarith
  · rw [isotropicExpression_kulkarniNomizu_innerₗ_of_finrank_eq_four hV h hf]
    linarith

end FiniteDimensional

section DimensionFour

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- In dimension four the cone of nonnegative isotropic curvature is not salient: for the
traceless form `h = e₀ ⊗ e₀ - e₁ ⊗ e₁` of an orthonormal basis, the nonzero tensors `h ⊙ g` and
`-(h ⊙ g)` both have nonnegative isotropic curvature. -/
theorem not_salient_picCone (hV : Module.finrank ℝ V = 4) :
    ¬ConvexCone.Salient (R := ℝ) (G := algebraicCurvatureSubmodule V)
      (picCone V : ConvexCone ℝ _) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let b : OrthonormalBasis (Fin 4) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  let h : BilinForm ℝ V := (innerₗ V (b 0)).smulRight (innerₗ V (b 0)) -
    (innerₗ V (b 1)).smulRight (innerₗ V (b 1))
  have happly (u v : V) : h u v = ⟪b 0, u⟫ * ⟪b 0, v⟫ - ⟪b 1, u⟫ * ⟪b 1, v⟫ := by
    simp [h]
  have hh : h.IsSymm := ⟨fun u v ↦ by simp only [happly]; ring⟩
  have htr : LinearMap.BilinMap.metricTrace h = 0 := by
    rw [LinearMap.BilinMap.metricTrace_eq_sum h b]
    simp [happly, b.inner_eq_ite]
  intro hsal
  refine hsal _ ((kulkarniNomizu_innerₗ_mem_picCone_iff hV hh).mpr htr.ge) ?_ ?_
  · intro h0
    have := congr(($h0).val ![b 0, b 2, b 0, b 2])
    simp [happly, b.inner_eq_ite] at this
  · refine mem_picCone.mpr <| (isPICFourFrame_def _).2 fun f hf ↦ ?_
    rw [NegMemClass.coe_neg, isotropicExpression_neg,
      isotropicExpression_kulkarniNomizu_innerₗ_of_finrank_eq_four hV h hf, htr, mul_zero, neg_zero]

end DimensionFour

end TauCeti.FourTensor
