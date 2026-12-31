/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.DiracType
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Dual.InnerProduct
import TauCeti.Analysis.PDE.DiracType.UniqueContinuation
import TauCeti.Geometry.Manifold.DifferentialOperator.ConnectionExpansion
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual
import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Weak unique continuation for operators of Dirac type

Let `V` and `W` be smooth real vector bundles of finite rank with smooth fibre metrics over a
boundaryless Riemannian manifold `M`, and let `D : Γ(V) → Γ(W)` be a first-order operator of Dirac
type (`TauCeti.IsDiracType`). If a smooth section `σ` satisfies `‖D σ‖ ≤ L ‖σ‖` near every point of
a connected set, with a bound `L` depending on the point, and vanishes near one point of the set,
then it vanishes near every point of the set
(`TauCeti.IsDiracType.eventually_eq_zero_of_isPreconnected`). In particular a solution of
`(D + B) σ = 0` on a connected manifold, for a locally essentially bounded potential `B`, which
vanishes on a nonempty open set is zero (`TauCeti.IsDiracType.eq_zero_of_ae_apply_add_eq_zero`).

The points near which `σ` vanishes form an open set, so it is enough to show that this set is
relatively closed. Near a limit point `q` take smooth orthonormal frames `eᵢ` of `TM`, `sₐ` of `V`
and `t_b` of `W` (`TauCeti.exists_nhds_orthonormal_sections`), and write `σ = ∑ₐ uₐ sₐ`. Then

`D σ - ∑ₐ uₐ D sₐ = ∑ₐ σ(D)(duₐ) sₐ = ∑ᵢ ∑ₐ duₐ(eᵢ) σ(D)(eᵢ♭) sₐ`,

where `σ(D)` is the principal symbol. In the frames and in a chart at `q` the right-hand side is an
operator `∑ᵢ cᵢ ∂_{eᵢ}` on functions with values in a Euclidean space
(`TauCeti.frameDiffOperator`), whose coefficients `cᵢ = σ(D)(eᵢ♭)` satisfy the Clifford relations
(`TauCeti.IsCliffordFrameOn`) since `D` is of Dirac type. It is bounded by a multiple of `‖u‖`, so
the Euclidean theorem, which rests on a Carleman estimate, applies
(`TauCeti.IsCliffordFrameOn.eqOn_zero_of_isPreconnected_of_eventuallyEq_zero`).

## Main results

* `TauCeti.IsDiracType.eventually_eq_zero_of_isPreconnected`: weak unique continuation on a
  preconnected set.
* `TauCeti.IsDiracType.eq_zero_of_eventually_eq_zero`: weak unique continuation on a connected
  manifold.
* `TauCeti.IsDiracType.dense_setOf_ne_zero`: a nonzero solution is nonzero on a dense set.
* `TauCeti.IsDiracType.eq_zero_of_ae_apply_add_eq_zero`: weak unique continuation with a locally
  essentially bounded potential.

## References

* B. Booß-Bavnbek and K. P. Wojciechowski, *Elliptic Boundary Problems for Dirac Operators*,
  Birkhäuser, 1993, Chapter 8 (unique continuation for operators of Dirac type).
* B. Booß-Bavnbek, M. Marcolli and B.-L. Wang, *Weak UCP and perturbed monopole equations*,
  Internat. J. Math. 13 (2002), 987–1008.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set Riemannian.Tensor
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti

/-! ### Reading functions and vector fields in a chart -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {q : M}

/-- A smooth function on `M` read in a chart is smooth. -/
private theorem contDiffOn_comp_extChartAt_symm {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : M → G} (hf : ContMDiff I 𝓘(ℝ, G) ∞ f) :
    ContDiffOn ℝ ∞ (fun x ↦ f ((extChartAt I q).symm x)) (extChartAt I q).target :=
  contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm q))

/-- A vector field on `M` read in the chart at `q`, as a map on the model space. -/
private def chartField (q : M) (e : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : E) : E :=
  mfderiv I 𝓘(ℝ, E) (extChartAt I q) ((extChartAt I q).symm x) (e ((extChartAt I q).symm x))

/-- A smooth vector field read in a chart is smooth. -/
private theorem contDiffOn_chartField (q : M) (e : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContDiffOn ℝ ∞ (chartField q e) (extChartAt I q).target := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  refine ((Manifold.contDiffOn_trivializationAt_extChartAt_symm (n := ∞) e q
    (V := univ) e.contMDiff.contMDiffOn).mono fun z hz ↦ ⟨hz, mem_univ _⟩).congr fun z hz ↦ ?_
  have hz' : (extChartAt I q).symm z ∈ (chartAt H q).source := by
    simpa using (extChartAt I q).map_target hz
  refine (congrArg (fun T ↦ T (e ((extChartAt I q).symm z)))
    (TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hz')).symm.trans ?_
  exact congrFun ((trivializationAt E (TangentSpace I : M → Type _) q).coe_linearMapAt_of_mem
    (R := ℝ) (by simpa using hz')) _

/-- The derivatives of smooth functions along a vector field, read in a chart. -/
private theorem fderiv_toLp_comp_extChartAt_symm {α : Type*} [Finite α] (u : α → C^∞⟮I, M; ℝ⟯)
    (e : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {x : E}
    (hx : (extChartAt I q).target ∈ 𝓝 x) :
    fderiv ℝ (fun x ↦ WithLp.toLp 2 fun a ↦ u a ((extChartAt I q).symm x)) x (chartField q e x) =
      WithLp.toLp 2 fun a ↦
        mvfderiv I (u a) ((extChartAt I q).symm x) (e ((extChartAt I q).symm x)) := by
  have := Fintype.ofFinite α
  have hxt := mem_of_mem_nhds hx
  have hd (a : α) : DifferentiableAt ℝ (u a ∘ (extChartAt I q).symm) x :=
    ((contDiffOn_comp_extChartAt_symm (u a).contMDiff).contDiffAt hx).differentiableAt
      (by simp)
  have hf : DifferentiableAt ℝ (fun x ↦ WithLp.toLp 2 fun a ↦ u a ((extChartAt I q).symm x)) x :=
    differentiableAt_euclidean.2 hd
  ext a
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  have h2 := mfderiv_eq_fderiv_comp_mfderiv_extChartAt ((extChartAt I q).map_target hxt)
    (by rw [(extChartAt I q).right_inv hxt]; exact hd a)
  rw [(extChartAt I q).right_inv hxt] at h2
  exact (congrArg (fun T ↦ T (chartField q e x)) h1).symm.trans
    (congrArg (fun T ↦ T (e ((extChartAt I q).symm x))) h2).symm

end Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]

section Local

variable [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]
  [BoundarylessManifold I M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ 1}
  {ι α β : Type*}

/-- The matrix coefficient `⟪t, σ(D)(e♭) s⟫` of the principal symbol in smooth sections `e` of
`TM`, `s` of `V` and `t` of `W`. -/
private def symbolCoeff (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ 1)
    (e : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (s : Cₛ^∞⟮I; F, V⟯) (t : Cₛ^∞⟮I; F', W⟯)
    (y : M) : ℝ :=
  ⟪t y, sectionPrincipalSymbol I BoundarylessManifold.isInteriorPoint D (innerSL ℝ (e y)) (s y)⟫

private theorem contMDiff_symbolCoeff
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ F' W]
    (e : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (s : Cₛ^∞⟮I; F, V⟯) (t : Cₛ^∞⟮I; F', W⟯) :
    ContMDiff I 𝓘(ℝ) ∞ (symbolCoeff D e s t) := by
  have he := (IsContMDiffRiemannianBundle.contMDiff_innerSL (I := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)).clm_bundle_apply e.contMDiff
  have hθ := contMDiff_sectionPrincipalCoefficient D
    (θ := fun x ↦ (innerSL ℝ (e x)).smulRight (s x))
    fun x ↦ (he x).clm_bundle_smulRight (s.contMDiff x)
  refine (t.contMDiff.inner_bundle hθ).congr fun x ↦ ?_
  rw [symbolCoeff, sectionPrincipalCoefficient_smulRight]

omit [BoundarylessManifold I M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- A first-order operator on a section which is `∑ₐ uₐ sₐ` near `x`. -/
private theorem apply_eq_sum_of_eventually_eq_sum {x : M} [Fintype α] (hx : I.IsInteriorPoint x)
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ 1)
    {σ : Cₛ^∞⟮I; F, V⟯} {u : α → C^∞⟮I, M; ℝ⟯} {s : α → Cₛ^∞⟮I; F, V⟯}
    (h : ∀ᶠ y in 𝓝 x, σ y = ∑ a, u a y • s a y) :
    (D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ x =
      ∑ a, u a x • (D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) (s a) x +
        ∑ a, sectionPrincipalSymbol I hx D (mvfderiv I (u a) x) (s a x) := by
  have h0 := differentialOperators_section_apply_eq_zero_of_eventuallyEq D.property
    (s := σ - ∑ a, u a • s a) (x := x) (h.mono fun y hy ↦ by
      simp [hy, ContMDiffSection.coe_sum, ContMDiffSection.smul_apply])
  rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero, map_sum,
    ContMDiffSection.coe_sum, Finset.sum_apply] at h0
  rw [h0, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [sectionPrincipalSymbol_mvfderiv_of_order_one]
    abel

variable [Fintype α] [Fintype β]

/-- The matrix of the symbol `σ(D)(e♭)` in the sections `s` of `V` and `t` of `W`, as a map between
Euclidean spaces. -/
private def symbolMatrix (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ 1)
    (e : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (s : α → Cₛ^∞⟮I; F, V⟯)
    (t : β → Cₛ^∞⟮I; F', W⟯) (y : M) : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β :=
  open scoped Classical in
  (Matrix.toEuclideanLin (Matrix.of fun b a ↦ symbolCoeff D e (s a) (t b) y)).toContinuousLinearMap

private theorem symbolMatrix_apply {e : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {s : α → Cₛ^∞⟮I; F, V⟯} {t : β → Cₛ^∞⟮I; F', W⟯} {y : M} (v : EuclideanSpace ℝ α) (b : β) :
    symbolMatrix D e s t y v b = ∑ a, symbolCoeff D e (s a) (t b) y * v a := by
  simp [symbolMatrix, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- In orthonormal bases, the matrix of the symbol acts as the symbol. -/
private theorem symbolMatrix_eq_repr {y : M}
    {e : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {s : α → Cₛ^∞⟮I; F, V⟯}
    {t : β → Cₛ^∞⟮I; F', W⟯} (S : OrthonormalBasis α ℝ (V y)) (hS : ∀ a, S a = s a y)
    (T : OrthonormalBasis β ℝ (W y)) (hT : ∀ b, T b = t b y) (v : EuclideanSpace ℝ α) :
    symbolMatrix D e s t y v =
      T.repr (sectionPrincipalSymbol I BoundarylessManifold.isInteriorPoint D
        (innerSL ℝ (e y)) (S.repr.symm v)) := by
  ext b
  rw [symbolMatrix_apply, T.repr_apply_apply, ← S.sum_repr_symm, map_sum, inner_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [map_smul, real_inner_smul_right, symbolCoeff, hT, hS, mul_comm]

/-- The symbols of an operator of Dirac type at orthonormal tangent vectors satisfy the Clifford
relations. -/
private theorem IsDiracType.inner_symbolMatrix_add_inner [DecidableEq ι] (hD : IsDiracType D)
    {y : M} {e : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} (he : Orthonormal ℝ (e · y))
    {s : α → Cₛ^∞⟮I; F, V⟯} {t : β → Cₛ^∞⟮I; F', W⟯}
    (S : OrthonormalBasis α ℝ (V y)) (hS : ∀ a, S a = s a y)
    (T : OrthonormalBasis β ℝ (W y)) (hT : ∀ b, T b = t b y) (i j : ι) (v w : EuclideanSpace ℝ α) :
    ⟪symbolMatrix D (e i) s t y v, symbolMatrix D (e j) s t y w⟫ +
        ⟪symbolMatrix D (e i) s t y w, symbolMatrix D (e j) s t y v⟫ =
      if i = j then 2 * ⟪v, w⟫ else 0 := by
  simp only [symbolMatrix_eq_repr S hS T hT, LinearIsometryEquiv.inner_map_map]
  rw [real_inner_comm (sectionPrincipalSymbol I _ D (innerSL ℝ (e j y)) (S.repr.symm v)),
    isDiracType_iff_inner_add_inner.1 hD, ← rieszDual_symm_apply, ← rieszDual_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    orthonormal_iff_ite.1 he i j, LinearIsometryEquiv.inner_map_map]
  split_ifs <;> simp

/-- **The operator in orthonormal frames**: with `u` the coordinates of the section `σ` in the
frame `s`, the matrices of the symbols applied to the derivatives of `u` along the frame `e` give
the coordinates of `D σ - ∑ₐ uₐ D sₐ`. -/
private theorem sum_symbolMatrix_mvfderiv [Fintype ι] {y : M}
    {e : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (B : OrthonormalBasis ι ℝ (TangentSpace I y)) (hB : ∀ i, B i = e i y)
    {s : α → Cₛ^∞⟮I; F, V⟯} {t : β → Cₛ^∞⟮I; F', W⟯}
    (S : OrthonormalBasis α ℝ (V y)) (hS : ∀ a, S a = s a y)
    (T : OrthonormalBasis β ℝ (W y)) (hT : ∀ b, T b = t b y)
    {σ : Cₛ^∞⟮I; F, V⟯} {u : α → C^∞⟮I, M; ℝ⟯} (h : ∀ᶠ z in 𝓝 y, σ z = ∑ a, u a z • s a z) :
    ∑ i, symbolMatrix D (e i) s t y (WithLp.toLp 2 fun a ↦ mvfderiv I (u a) y (e i y)) =
      T.repr ((D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ y -
        ∑ a, u a y • (D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) (s a) y) := by
  rw [apply_eq_sum_of_eventually_eq_sum BoundarylessManifold.isInteriorPoint D h,
    add_sub_cancel_left]
  simp only [symbolMatrix_eq_repr S hS T hT, ← map_sum]
  congr 1
  -- The differential `duₐ` is `∑ᵢ duₐ(eᵢ) eᵢ♭`, and the symbol is linear in the covector.
  have hu (a : α) : mvfderiv I (u a) y = ∑ i, mvfderiv I (u a) y (e i y) • innerSL ℝ (e i y) := by
    simpa [hB] using (B.sum_apply_smul_innerSL (mvfderiv I (u a) y)).symm
  calc _ = ∑ i, ∑ a, mvfderiv I (u a) y (e i y) •
        sectionPrincipalSymbolₗ I BoundarylessManifold.isInteriorPoint D (innerSL ℝ (e i y))
          (s a y) := Finset.sum_congr rfl fun i _ ↦ by
        rw [← S.sum_repr_symm, map_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, hS, sectionPrincipalSymbolₗ_apply]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← sectionPrincipalSymbolₗ_apply]
      conv_rhs => rw [hu a, map_sum, LinearMap.sum_apply]
      simp only [map_smul, LinearMap.smul_apply]

/-! ### Transfer to a chart -/

/-- Orthonormal frames over a subset of the chart domain turn the symbols of an operator of Dirac
type into a Clifford frame on a subset of the model space. -/
private theorem IsDiracType.isCliffordFrameOn (hD : IsDiracType D) {q : M} {A : Set M}
    {e : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {s : α → Cₛ^∞⟮I; F, V⟯}
    {t : β → Cₛ^∞⟮I; F', W⟯}
    (he : ∀ y ∈ A, Orthonormal ℝ (e · y) ∧ ⊤ ≤ Submodule.span ℝ (range (e · y)))
    (hs : ∀ y ∈ A, Orthonormal ℝ (s · y) ∧ ⊤ ≤ Submodule.span ℝ (range (s · y)))
    (ht : ∀ y ∈ A, Orthonormal ℝ (t · y) ∧ ⊤ ≤ Submodule.span ℝ (range (t · y)))
    {U : Set E} (hU : U ⊆ (extChartAt I q).target) (hUA : MapsTo (extChartAt I q).symm U A) :
    IsCliffordFrameOn (fun i x ↦ symbolMatrix D (e i) s t ((extChartAt I q).symm x))
      (fun i ↦ chartField q (e i)) U := by
  classical
  refine .of_inner_add_inner (fun x hx ↦ ?_) fun x hx i j v w ↦ ?_
  · obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := I)
      ((extChartAt I q).map_target (hU hx))
    have h := (he _ (hUA hx)).2
    rw [top_le_iff] at h
    have h' := congrArg (Submodule.map (mfderiv I 𝓘(ℝ, E) (extChartAt I q)
      ((extChartAt I q).symm x)).toLinearMap) h
    rwa [Submodule.map_span, ← range_comp, Submodule.map_top, LinearMap.range_eq_top.2
      (by rw [← hL]; exact L.surjective)] at h'
  · exact hD.inner_symbolMatrix_add_inner (he _ (hUA hx)).1
      _ (congrFun (OrthonormalBasis.coe_mk (hs _ (hUA hx)).1 (hs _ (hUA hx)).2))
      _ (congrFun (OrthonormalBasis.coe_mk (ht _ (hUA hx)).1 (ht _ (hUA hx)).2)) i j v w

/-- A bound `‖D σ‖ ≤ L ‖σ‖` at `y` bounds the operator in orthonormal frames by the coordinates of
`σ`. -/
private theorem norm_sum_symbolMatrix_le [Fintype ι] {y : M}
    {e : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (B : OrthonormalBasis ι ℝ (TangentSpace I y)) (hB : ∀ i, B i = e i y)
    {s : α → Cₛ^∞⟮I; F, V⟯} {t : β → Cₛ^∞⟮I; F', W⟯}
    (S : OrthonormalBasis α ℝ (V y)) (hS : ∀ a, S a = s a y)
    (T : OrthonormalBasis β ℝ (W y)) (hT : ∀ b, T b = t b y)
    {σ : Cₛ^∞⟮I; F, V⟯} {u : α → C^∞⟮I, M; ℝ⟯} (hu : ∀ a, u a y = ⟪σ y, s a y⟫)
    (h : ∀ᶠ z in 𝓝 y, σ z = ∑ a, u a z • s a z) {L C : ℝ}
    (hC : ∀ a, ‖(D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) (s a) y‖ ≤ C)
    (hL : ‖(D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ y‖ ≤ L * ‖σ y‖) :
    ‖∑ i, symbolMatrix D (e i) s t y (WithLp.toLp 2 fun a ↦ mvfderiv I (u a) y (e i y))‖ ≤
      (L + Fintype.card α * C) * ‖WithLp.toLp 2 fun a ↦ u a y‖ := by
  have hσ : (WithLp.toLp 2 fun a ↦ u a y) = S.repr (σ y) := by
    ext a
    simp [hu, S.repr_apply_apply, hS, real_inner_comm]
  rw [hσ, sum_symbolMatrix_mvfderiv B hB S hS T hT h, T.repr.norm_map, S.repr.norm_map]
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add hL ((norm_sum_le _ _).trans ?_)
  calc _ ≤ ∑ _a : α, ‖σ y‖ * C := Finset.sum_le_sum fun a _ ↦ by
        rw [norm_smul]
        refine mul_le_mul ?_ (hC a) (norm_nonneg _) (norm_nonneg _)
        have h1 := norm_inner_le_norm (𝕜 := ℝ) (σ y) (s a y)
        rwa [← hS, S.norm_eq_one, mul_one, hS, ← hu] at h1
    _ = _ := by simp; ring

/-- The matrix of the symbol, read in a chart, is smooth. -/
private theorem contDiffOn_symbolMatrix_comp_extChartAt_symm
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ F' W] (q : M)
    (e : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (s : α → Cₛ^∞⟮I; F, V⟯)
    (t : β → Cₛ^∞⟮I; F', W⟯) :
    ContDiffOn ℝ ∞ (fun x ↦ symbolMatrix D e s t ((extChartAt I q).symm x))
      (extChartAt I q).target := by
  refine contDiffOn_clm_apply.2 fun v ↦ contDiffOn_euclidean.2 fun b ↦ ?_
  simp only [symbolMatrix_apply]
  exact ContDiffOn.sum fun a _ ↦ (contDiffOn_comp_extChartAt_symm
    (contMDiff_symbolCoeff e (s a) (t b))).mul contDiffOn_const

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContMDiffRiemannianBundle I ∞ F' W]

omit [Fintype α] [Fintype β] in
/-- Unique continuation on a connected open subset `U` of a chart, mapped to an open set `A` over
which the bundles have orthonormal frames. -/
private theorem IsDiracType.apply_eq_zero_of_mapsTo [Finite ι] [Finite α] [Finite β]
    (hD : IsDiracType D)
    {σ : Cₛ^∞⟮I; F, V⟯} {q : M} {A : Set M} (hA : IsOpen A)
    {e : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {s : α → Cₛ^∞⟮I; F, V⟯}
    {t : β → Cₛ^∞⟮I; F', W⟯}
    (he : ∀ y ∈ A, Orthonormal ℝ (e · y) ∧ ⊤ ≤ Submodule.span ℝ (range (e · y)))
    (hs : ∀ y ∈ A, Orthonormal ℝ (s · y) ∧ ⊤ ≤ Submodule.span ℝ (range (s · y)))
    (ht : ∀ y ∈ A, Orthonormal ℝ (t · y) ∧ ⊤ ≤ Submodule.span ℝ (range (t · y))) {L C : ℝ}
    (hC : ∀ y ∈ A, ∀ a, ‖(D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) (s a) y‖ ≤ C)
    (hL : ∀ y ∈ A, ‖(D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ y‖ ≤ L * ‖σ y‖)
    {U : Set E} (hU : IsOpen U) (hUc : IsPreconnected U) (hUt : U ⊆ (extChartAt I q).target)
    (hUA : MapsTo (extChartAt I q).symm U A) {z : E} (hz : z ∈ U)
    (hσz : ∀ᶠ y in 𝓝 ((extChartAt I q).symm z), σ y = 0) {x : E} (hx : x ∈ U) :
    σ ((extChartAt I q).symm x) = 0 := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let u (a : α) : C^∞⟮I, M; ℝ⟯ := ContMDiffSection.innerSection (s a) σ
  have hu (a : α) (y : M) : u a y = ⟪σ y, s a y⟫ := ContMDiffSection.innerSection_apply _ _ _
  have hexp (y : M) (hy : y ∈ A) : σ y = ∑ a, u a y • s a y := by
    have h := (OrthonormalBasis.mk (hs y hy).1 (hs y hy).2).sum_repr' (σ y)
    simpa [hu, real_inner_comm] using h.symm
  have hn (y : E) (hy : y ∈ U) : (extChartAt I q).target ∈ 𝓝 y :=
    mem_of_superset (hU.mem_nhds hy) hUt
  have hzero := (hD.isCliffordFrameOn he hs ht hUt
    hUA).eqOn_zero_of_isPreconnected_of_eventuallyEq_zero hU hUc
    (fun i ↦ ((contDiffOn_symbolMatrix_comp_extChartAt_symm q (e i) s t).mono hUt).of_le (by simp))
    (fun i ↦ ((contDiffOn_chartField q (e i)).mono hUt).of_le (by simp))
    (u := fun x ↦ WithLp.toLp 2 fun a ↦ u a ((extChartAt I q).symm x))
    (contDiffOn_euclidean.2 fun a ↦ ((contDiffOn_comp_extChartAt_symm
      (u a).contMDiff).mono hUt).of_le (by simp))
    (fun y hy ↦ ⟨L + Fintype.card α * C, ?_⟩) hz ?_ hx
  · rw [hexp _ (hUA hx)]
    exact Finset.sum_eq_zero fun a _ ↦ by
      rw [show u a ((extChartAt I q).symm x) = 0 from congrArg (fun v ↦ v.ofLp a) hzero, zero_smul]
  · filter_upwards [hU.mem_nhds hy] with w hw
    have hwA := hUA hw
    rw [frameDiffOperator_def]
    simp only [fderiv_toLp_comp_extChartAt_symm u _ (hn w hw)]
    exact norm_sum_symbolMatrix_le _
      (congrFun (OrthonormalBasis.coe_mk (he _ hwA).1 (he _ hwA).2))
      _ (congrFun (OrthonormalBasis.coe_mk (hs _ hwA).1 (hs _ hwA).2))
      _ (congrFun (OrthonormalBasis.coe_mk (ht _ hwA).1 (ht _ hwA).2)) (fun a ↦ hu a _)
      ((hA.eventually_mem hwA).mono hexp) (hC _ hwA) (hL _ hwA)
  · filter_upwards [((contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.continuousAt
      (hn z hz)).eventually hσz] with w hw
    exact PiLp.ext fun a ↦ by simp only [hu, hw, inner_zero_left, Pi.zero_apply, PiLp.zero_apply]

variable [FiniteDimensional ℝ F'] [ContMDiffVectorBundle ∞ F' W I]

/-- **The local step**: the points near which a section satisfying `‖D σ‖ ≤ L ‖σ‖` vanishes form a
relatively closed set. -/
private theorem IsDiracType.eventually_eq_zero_of_mem_closure (hD : IsDiracType D)
    {σ : Cₛ^∞⟮I; F, V⟯} {q : M}
    (hL : ∃ L : ℝ, ∀ᶠ y in 𝓝 q, ‖(D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ y‖ ≤ L * ‖σ y‖)
    (hq : q ∈ closure {x | ∀ᶠ y in 𝓝 x, σ y = 0}) : ∀ᶠ y in 𝓝 q, σ y = 0 := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F')
    (V := W)
  obtain ⟨L, hL⟩ := hL
  obtain ⟨N₁, hN₁, -, e, he⟩ := exists_nhds_orthonormal_sections (I := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x) q
  obtain ⟨N₂, hN₂, -, s, hs⟩ := exists_nhds_orthonormal_sections (I := I) (n := ∞) (F := F)
    (V := V) q
  obtain ⟨N₃, hN₃, -, t, ht⟩ := exists_nhds_orthonormal_sections (I := I) (n := ∞) (F := F')
    (V := W) q
  -- The sections `D sₐ` are bounded near `q`.
  have hC : ∀ᶠ y in 𝓝 q, ∀ a, ‖(D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) (s a) y‖ ≤
      ∑ a, ‖(D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) (s a) q‖ + 1 := by
    refine eventually_all.2 fun a ↦ ?_
    have hc : Continuous fun y ↦ ‖(D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) (s a) y‖ := by
      simpa only [norm_eq_sqrt_real_inner] using (ContMDiffSection.continuous_inner _ _).sqrt
    refine (hc.continuousAt.eventually_lt continuousAt_const ?_).mono fun y hy ↦ hy.le
    exact lt_add_of_le_of_pos (Finset.single_le_sum (f := fun a ↦
      ‖(D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) (s a) q‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ a)) one_pos
  obtain ⟨A, hA, hAo, hqA⟩ := mem_nhds_iff.1
    (inter_mem (inter_mem hN₁ hN₂) (inter_mem hN₃ (hC.and hL)))
  -- A ball in the chart at `q` whose points lie in `A`.
  have hqt : (extChartAt I q).target ∈ 𝓝 (extChartAt I q q) :=
    mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 BoundarylessManifold.isInteriorPoint)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hqt
    ((continuousAt_extChartAt_symm q).preimage_mem_nhds (hAo.mem_nhds (by simpa using hqA))))
  have hN := inter_mem (extChartAt_source_mem_nhds (I := I) q)
    ((continuousAt_extChartAt (I := I) q).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  obtain ⟨z, hzN, hz⟩ := mem_closure_iff_nhds.1 hq _ hN
  filter_upwards [hN] with y hy
  rw [← (extChartAt I q).left_inv hy.1]
  exact hD.apply_eq_zero_of_mapsTo hAo (fun y hy ↦ he y (hA hy).1.1) (fun y hy ↦ hs y (hA hy).1.2)
    (fun y hy ↦ ht y (hA hy).2.1) (fun y hy ↦ (hA hy).2.2.1) (fun y hy ↦ (hA hy).2.2.2)
    Metric.isOpen_ball (convex_ball _ _).isPreconnected (fun _ h ↦ (hball h).1)
    (fun _ h ↦ (hball h).2) hzN.2 (by rw [(extChartAt I q).left_inv hzN.1]; exact hz) hy.2

/-- **Weak unique continuation for operators of Dirac type.** Let `D` be of Dirac type and let `σ`
be a smooth section with `‖D σ‖ ≤ L ‖σ‖` near each point of a preconnected set `U`, for a bound `L`
which may depend on the point. If `σ` vanishes near one point of `U`, then it vanishes near every
point of `U`. -/
theorem IsDiracType.eventually_eq_zero_of_isPreconnected (hD : IsDiracType D)
    {σ : Cₛ^∞⟮I; F, V⟯} {U : Set M} (hU : IsPreconnected U)
    (hL : ∀ x ∈ U, ∃ L : ℝ, ∀ᶠ y in 𝓝 x,
      ‖(D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ y‖ ≤ L * ‖σ y‖)
    {z : M} (hz : z ∈ U) (hσ : ∀ᶠ y in 𝓝 z, σ y = 0) {x : M} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, σ y = 0 :=
  hU.subset_of_closure_inter_subset (isOpen_setOfPred_eventually_nhds (p := fun y ↦ σ y = 0))
    ⟨z, hz, hσ⟩ (fun q hq ↦ hD.eventually_eq_zero_of_mem_closure (hL q hq.2) hq.1) hx

/-- **Weak unique continuation on a connected manifold**: a smooth section with `‖D σ‖ ≤ L ‖σ‖`
locally, for `D` of Dirac type, which vanishes near one point is zero. -/
theorem IsDiracType.eq_zero_of_eventually_eq_zero [PreconnectedSpace M] (hD : IsDiracType D)
    {σ : Cₛ^∞⟮I; F, V⟯}
    (hL : ∀ x, ∃ L : ℝ, ∀ᶠ y in 𝓝 x,
      ‖(D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ y‖ ≤ L * ‖σ y‖)
    {z : M} (hσ : ∀ᶠ y in 𝓝 z, σ y = 0) : σ = 0 :=
  ContMDiffSection.ext fun x ↦ (hD.eventually_eq_zero_of_isPreconnected isPreconnected_univ
    (fun x _ ↦ hL x) (mem_univ z) hσ (mem_univ x)).self_of_nhds

/-- On a connected manifold, a nonzero smooth section with `‖D σ‖ ≤ L ‖σ‖` locally, for `D` of Dirac
type, is nonzero on a dense set. -/
theorem IsDiracType.dense_setOf_ne_zero [PreconnectedSpace M] (hD : IsDiracType D)
    {σ : Cₛ^∞⟮I; F, V⟯}
    (hL : ∀ x, ∃ L : ℝ, ∀ᶠ y in 𝓝 x,
      ‖(D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ y‖ ≤ L * ‖σ y‖)
    (hσ : σ ≠ 0) : Dense {x | σ x ≠ 0} := by
  refine fun x ↦ mem_closure_iff_frequently.2 fun h ↦ hσ ?_
  exact hD.eq_zero_of_eventually_eq_zero hL (h.mono fun y hy ↦ not_not.1 hy)

/-- **Weak unique continuation with a locally essentially bounded potential.** Let `D` be of Dirac
type on a connected manifold, let `B x : V x → W x` be a family of linear maps, with no regularity
in `x`, which is essentially bounded near every point for a measure `μ` positive on open sets, and
let `σ` be a smooth section with `D σ + B σ = 0` almost everywhere. If `σ` vanishes near one point,
then it is zero. -/
theorem IsDiracType.eq_zero_of_ae_apply_add_eq_zero [PreconnectedSpace M] [MeasurableSpace M]
    {μ : Measure M} [μ.IsOpenPosMeasure] (hD : IsDiracType D)
    {B : ∀ x, V x →L[ℝ] W x} (hB : ∀ x, ∃ L : ℝ, ∃ t ∈ 𝓝 x, ∀ᵐ y ∂μ.restrict t, ‖B y‖ ≤ L)
    {σ : Cₛ^∞⟮I; F, V⟯}
    (h : ∀ᵐ x ∂μ, (D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ x + B x (σ x) = 0)
    {z : M} (hσ : ∀ᶠ y in 𝓝 z, σ y = 0) : σ = 0 := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F')
    (V := W)
  refine hD.eq_zero_of_eventually_eq_zero (fun x ↦ ?_) hσ
  obtain ⟨L, t, ht, hL⟩ := hB x
  refine ⟨L, ?_⟩
  -- The bound `‖D σ‖ ≤ L ‖σ‖` holds almost everywhere near `x`, and both sides are continuous.
  have hDσ : Continuous fun y ↦ ‖(D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ y‖ := by
    simpa only [norm_eq_sqrt_real_inner] using (ContMDiffSection.continuous_inner _ _).sqrt
  have hσc : Continuous fun y ↦ L * ‖σ y‖ := by
    simpa only [norm_eq_sqrt_real_inner] using
      (ContMDiffSection.continuous_inner σ σ).sqrt.const_mul L
  have hae : (fun y ↦ min (L * ‖σ y‖) ‖(D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ y‖)
      =ᵐ[μ.restrict (interior t)]
        fun y ↦ ‖(D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) σ y‖ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset interior_subset hL,
      ae_restrict_of_ae h] with y hy hy'
    rw [min_eq_right_iff, eq_neg_of_add_eq_zero_left hy', norm_neg]
    exact (B y).le_of_opNorm_le hy _
  filter_upwards [interior_mem_nhds.2 ht] with y hy
  exact min_eq_right_iff.1 (Measure.eqOn_open_of_ae_eq hae isOpen_interior
    (hσc.min hDσ).continuousOn hDσ.continuousOn hy)

end Local

end TauCeti
