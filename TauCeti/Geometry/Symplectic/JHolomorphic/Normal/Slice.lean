/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Operator
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Slice
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod.Chart

/-!
# The normal operator of a horizontal slice of a block almost complex structure

Let `B` and `M` be boundaryless manifolds with finite-dimensional models `E` and `F`, `j` a smooth
almost complex structure on `B`, and `K` a smooth family of almost complex structures `K (b, x)` on
the tangent spaces `T_x M`. The block structure on `B × M`
(`TauCeti.SmoothAlmostComplexStructure.prodFamily`) acts by `(a, y) ↦ (j a, K y)`. This is the form
of the almost complex structures of a symplectic suspension read in its covering `(ℝ × ℝ) × M`
(`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`), and of product structures such as
those on `T² × S²`.

For `c ∈ M`, the horizontal slice `b ↦ (b, c)` (`TauCeti.SmoothEmbedding.prodMkLeft`) is a smooth
embedding (`TauCeti.isSmoothEmbedding_prodMkLeft`), and this file shows it is pseudoholomorphic from
`j` to the block structure (`TauCeti.SmoothEmbedding.isPseudoholomorphicAt_prodMkLeft`). Its
differential sends `w` to the horizontal vector `(w, 0)`
(`TauCeti.SmoothEmbedding.mfderiv_prodMkLeft_apply`), so a normal class at `b` is determined by the
vertical component of any of its representatives
(`TauCeti.SmoothEmbedding.normalClass_prodMkLeft_eq_iff`): the normal bundle of the slice is the
trivial bundle with fibre `T_c M`, and a normal section `ν` is `ν y = [(0, v y)]` for a vertical
function `v : B → F`. These general facts about slices are in
`TauCeti.Geometry.Manifold.SmoothEmbedding.Slice`.

This file computes the normal Cauchy–Riemann operator `D_N` of the slice
(`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`) on such a section. With `dv` the derivative
of `v` at `b` (`mvfderiv`),

`D_N ν b w = ½ [(0, dv w + K (dv (j w)))]`

(`TauCeti.SmoothEmbedding.fiberEquiv_normalCauchyRiemannOperator_prodMkLeft_apply`): the
Cauchy–Riemann operator of `v` for the complex structures `K (b, c)` of the fixed vector space
`T_c M`, which may vary with `b`. So `D_N ν` vanishes at `b` exactly when `dv ∘ j = K ∘ dv` there
(`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator_prodMkLeft_eq_zero_iff`). For `B = ℝ × ℝ` with
the structure sending `∂_s` to `∂_t` and `w = ∂_s`, the formula reads `½ (∂_s v + K ∂_t v)`. When
moreover `K ((s, t), c)` depends only on `t`, this is half the vertical operator
`TauCeti.orbitTorusVerticalOperator` of an orbit torus in the suspension cover, through which the
kernel and determinant computations for orbit tori are stated. That identity, and the kernels of
the twisted normal operators of orbit tori it gives, are in
`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Slice`.

**The computation.** `D_N ν` is `½ J_N` applied to the normal class of the Cauchy–Riemann
linearization of the slice read in charts, in the direction of the chart lift of `ν`
(`TauCeti.SmoothEmbedding.fiberEquiv_normalCauchyRiemannOperator_apply`). In the product charts at
`b` and `(b, c)`:

* the slice reads `e ↦ (e, φ c)`, so its differential is `w ↦ (w, 0)`;
* the vertical part of the chart lift of `ν` is `v` read in the chart at `b`, because the tangent
  trivialization of `M` at `c` is the identity at `c`;
* the block structure read in the product chart sends horizontal vectors to horizontal vectors, so
  the term of the linearization that differentiates the structure is horizontal and has no normal
  class.

What remains is the vertical part `dv (j w) - K (dv w)` of the linearization
(`TauCeti.SmoothEmbedding.normalClass_normalChartLinearization_prodMkLeft`), which `½ J_N` turns
into `½ (dv w + K (dv (j w)))` since `K² = -1`. No integrability of `j` or of `K` is used.

## Main results

* `TauCeti.SmoothEmbedding.isPseudoholomorphicAt_prodMkLeft`: slices are pseudoholomorphic for a
  block structure.
* `TauCeti.SmoothEmbedding.normalClass_normalChartLinearization_prodMkLeft`: the chart
  linearization of a slice has the normal class of `(0, dv (j w)) - (0, K (dv w))`.
* `TauCeti.SmoothEmbedding.fiberEquiv_normalCauchyRiemannOperator_prodMkLeft_apply`: the normal
  operator of a slice is `½ (dv + K ∘ dv ∘ j)` on the vertical part.
* `TauCeti.SmoothEmbedding.normalCauchyRiemannOperator_prodMkLeft_eq_zero_iff`: its kernel at a
  point consists of the vertical parts with `dv ∘ j = K ∘ dv` there.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158, Section 3.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (the normal bundle and the normal operator of an embedded curve).
-/

public section

noncomputable section

open Bundle Set Module Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace SmoothEmbedding

variable {E F H H' B M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F H'} [I.Boundaryless] [I'.Boundaryless]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  (hn : (∞ : ℕ∞ω) ≠ 0)

variable (j : SmoothAlmostComplexStructure I B)
  (K : ∀ p : B × M, AlmostComplexStructure (TangentSpace I' p.2))
  (hK : ContMDiff (I.prod I') (I'.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun p ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun x : M ↦ TangentSpace I' x →L[ℝ] TangentSpace I' x)
      p.2 (K p).toLinearMap.toContinuousLinearMap))

/-- **Horizontal slices are pseudoholomorphic** for a block structure: the slice through `c` is
pseudoholomorphic from `j` to the block structure with horizontal block `j`. -/
theorem isPseudoholomorphicAt_prodMkLeft (c : M) (b : B) :
    IsPseudoholomorphicAt j (SmoothAlmostComplexStructure.prodFamily j K hK)
      (prodMkLeft I I' c) b := by
  refine isPseudoholomorphicAt_of_hasMFDerivAt
    ((prodMkLeft I I' c).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt fun w ↦ ?_
  rw [mfderiv_prodMkLeft_apply, mfderiv_prodMkLeft_apply]
  have h := SmoothAlmostComplexStructure.prodFamily_apply j K hK (b, c)
    ((Manifold.tangentSpaceProdEquiv (b, c)).symm (w, 0))
  rw [ContinuousLinearEquiv.apply_symm_apply, map_zero, Manifold.tangentSpaceProdEquiv_symm_apply,
    Manifold.tangentSpaceProdEquiv_symm_apply] at h
  rw [prodMkLeft_apply]
  exact h.symm

/-! ### The chart linearization -/

section Chart

variable [RiemannianBundle (fun y : B × M ↦ TangentSpace (I.prod I') y)]

/-- Near the chart centre, the vertical component of the chart lift of a normal section of the
slice through `c` is any vertical function `v` whose classes `[(0, v y)]` are the section. -/
private theorem eventually_snd_normalChartLift_prodMkLeft {c : M}
    {ν : Π b, (prodMkLeft I I' c).isImmersion.NormalSpace b hn} {b : B} {v : B → F}
    (hv : ∀ᶠ y in 𝓝 b,
      (prodMkLeft I I' c).isImmersion.normalClass y hn ((0, v y) : E × F) = ν y) :
    ∀ᶠ e in 𝓝 (extChartAt I b b),
      ((prodMkLeft I I' c).normalChartLift hn ν b e : E × F).2 = v ((extChartAt I b).symm e) := by
  have hv' : ∀ᶠ e in 𝓝 (extChartAt I b b), (prodMkLeft I I' c).isImmersion.normalClass
      ((extChartAt I b).symm e) hn ((0, v ((extChartAt I b).symm e)) : E × F) =
        ν ((extChartAt I b).symm e) := by
    have h := (continuousAt_extChartAt_symm (I := I) b).tendsto
    rw [extChartAt_to_inv] at h
    exact h.eventually hv
  filter_upwards [extChartAt_target_mem_nhds (I := I) b, hv'] with e he hve
  set y := (extChartAt I b).symm e
  have hy : y ∈ (chartAt H b).source := by
    rw [← extChartAt_source I]
    exact (extChartAt I b).map_target he
  have hq : (y, c) ∈ (chartAt (ModelProd H H') (b, c)).source := by
    simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod] using
      ⟨hy, mem_chart_source H' c⟩
  have hb : (y, c) ∈ (trivializationAt (E × F) (TangentSpace (I.prod I')) (b, c)).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  set r := (prodMkLeft I I' c).normalRepresentative y hn (ν y)
  have hr : (r : E × F).2 = v y :=
    (normalClass_prodMkLeft_eq_iff hn c y r ((0, v y) : E × F)).1
      (by rw [normalClass_normalRepresentative, hve])
  have key (w : TangentSpace (I.prod I') (y, c)) :
      ((trivializationAt (E × F) (TangentSpace (I.prod I')) (b, c)) ⟨(y, c), w⟩).2.2 =
        (w : E × F).2 := by
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
        (trivializationAt (E × F) (TangentSpace (I.prod I')) (b, c)) hb,
      Manifold.continuousLinearMapAt_trivializationAt_prod hq,
      TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H' c),
      mfderiv_extChartAt_self, Manifold.tangentSpaceProdEquiv_apply]
    -- The goal is `(_, id w.2).2 = w.2`, which holds by `Prod.snd` reduction and
    -- `ContinuousLinearMap.id_apply`; that lemma does not rewrite here because the identity map is
    -- on `TangentSpace I' c`, which is `F` only by definition.
    rfl
  rw [normalChartLift_apply, prodMkLeft_apply, prodMkLeft_apply]
  exact (key r).trans hr

/-- **The chart linearization of a horizontal slice.** Let `ν` be a normal section of the slice
`b ↦ (b, c)` of `B × M` that is differentiable at `b`, and `v : B → F` a vertical function with
`ν y = [(0, v y)]` near `b`. Then the chart linearization of the slice for a block structure with
horizontal block `j` and vertical family `K` has, at `b`, the normal class of
`(0, dv (j w)) - (0, K (dv w))`. -/
theorem normalClass_normalChartLinearization_prodMkLeft
    [IsContMDiffRiemannianBundle (I.prod I') 1 (E × F) (fun y : B × M ↦ TangentSpace (I.prod I') y)]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hdim : finrank ℝ P = finrank ℝ (E × F) - finrank ℝ E)
    {c : M} {ν : Π b, (prodMkLeft I I' (B := B) c).isImmersion.NormalSpace b hn} {b : B}
    (hν : letI := (prodMkLeft I I' (B := B) c).normalSpaceFiberBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, P)) (fun y ↦ TotalSpace.mk' P y (ν y)) b)
    {v : B → F}
    (hv : ∀ᶠ y in 𝓝 b,
      (prodMkLeft I I' (B := B) c).isImmersion.normalClass y hn ((0, v y) : E × F) = ν y)
    (w : TangentSpace I b) :
    (prodMkLeft I I' (B := B) c).isImmersion.normalClass b hn
        ((prodMkLeft I I' (B := B) c).normalChartLinearization hn j
          (SmoothAlmostComplexStructure.prodFamily j K hK) ν b w) =
      (prodMkLeft I I' (B := B) c).isImmersion.normalClass b hn
        (((0, mvfderiv I v b (j b w)) : E × F) - ((0, K (b, c) (mvfderiv I v b w)) : E × F)) := by
  -- `TangentSpace I b` is the model space `E` by definition; restate `w` as a vector of `E`, the
  -- type in which the chart computations below are phrased.
  obtain ⟨w, rfl⟩ : ∃ w' : E, w' = w := ⟨w, rfl⟩
  set φ := extChartAt I b
  set ℓ := (prodMkLeft I I' c).normalChartLift hn ν b
  set u := writtenInExtChartAt I (I.prod I') b (prodMkLeft I I' c)
  have hℓ : DifferentiableAt ℝ ℓ (φ b) := differentiableAt_normalChartLift (by simp) hdim hν
  -- The vertical part of the chart lift is `v` read in the chart.
  have hℓv : (fun e ↦ (ℓ e).2) =ᶠ[𝓝 (φ b)] v ∘ φ.symm :=
    eventually_snd_normalChartLift_prodMkLeft hn hv
  have hdv (a : E) : (fderiv ℝ ℓ (φ b) a).2 = mvfderiv I v b a := by
    rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm, ← hℓv.fderiv_eq, fderiv.snd hℓ]
    -- `fderiv.snd` produces `snd ∘SL fderiv ℝ ℓ _`, with the composition instances of `∘SL`, so
    -- `ContinuousLinearMap.comp_apply` does not rewrite it; applied to `a`, it is the second
    -- component of `fderiv ℝ ℓ _ a` by definition.
    rfl
  have hu : u =ᶠ[𝓝 (φ b)] fun e ↦ (e, extChartAt I' c c) :=
    writtenInExtChartAt_prodMkLeft_eventuallyEq c b
  have hdu (a : E) : fderiv ℝ u (φ b) a = (a, 0) := by
    rw [hu.fderiv_eq, (hasFDerivAt_prodMk_left (𝕜 := ℝ) _ _).fderiv]
    exact ContinuousLinearMap.inl_apply a
  -- At the chart centre the block structure read in the chart is `J (b, c)`.
  have huc : u (φ b) = extChartAt (I.prod I') (b, c) (b, c) := by
    rw [hu.eq_of_nhds, extChartAt_prod, PartialEquiv.prod_coe]
  have hJc (a : E × F) :
      ((SmoothAlmostComplexStructure.prodFamily j K hK).inChart (b, c) (u (φ b)) a).2 =
        K (b, c) a.2 := by
    rw [huc]
    -- The chart point is that of `(b, c)`, but `a` lives in the model space `E × F` rather than
    -- the tangent space, so `rw` does not match the coercion.
    erw [SmoothAlmostComplexStructure.inChart_extChartAt_self]
    exact SmoothAlmostComplexStructure.snd_prodFamily_apply j K hK (b, c) a
  have hJd (ξ : E × F) : (fderiv ℝ ((SmoothAlmostComplexStructure.prodFamily j K hK).inChart
      (b, c)) (u (φ b)) ξ ((w, 0) : E × F)).2 = 0 := by
    rw [huc]
    exact SmoothAlmostComplexStructure.snd_fderiv_inChart_prodFamily_apply_mk_zero j K hK (b, c) ξ w
  refine (normalClass_prodMkLeft_eq_iff hn c b _ _).2 ?_
  have hcr := cauchyRiemannLinearization_apply (j.inChart b (φ b))
    ((SmoothAlmostComplexStructure.prodFamily j K hK).inChart (b, c)) u ℓ (φ b) w
  have hj : j.inChart b (φ b) w = j b w := by
    rw [SmoothAlmostComplexStructure.inChart_extChartAt_self]
    -- `j b w` is notation, through the `CoeFun` instance, for `j.toEndomorphism b w`.
    rfl
  rw [normalChartLinearization_def, prodMkLeft_apply]
  refine (congrArg Prod.snd hcr).trans ?_
  -- `simp` uses `hdv` only for the derivative in direction `w`, inside `K (b, c)`. The remaining
  -- derivative is in direction `j b w`, a vector of `TangentSpace I b` rather than `E`, where
  -- neither `simp` nor `rw` matches `hdv`, so it is replaced by applying `hdv` explicitly.
  simp only [Prod.snd_sub, hdu, hJd, hJc, hdv, sub_zero, hj]
  exact congrArg₂ HSub.hSub (hdv (j b w)) rfl

end Chart

/-! ### The normal operator -/

section Operator

/-- The tangent spaces of a horizontal slice are invariant under a block structure. -/
theorem mapsTo_tangentRange_prodMkLeft (c : M) (b : B) :
    MapsTo (SmoothAlmostComplexStructure.prodFamily j K hK (prodMkLeft I I' c b))
      ((prodMkLeft I I' c).isImmersion.tangentRange b hn)
      ((prodMkLeft I I' c).isImmersion.tangentRange b hn) :=
  mapsTo_tangentRange_of_isPseudoholomorphicAt hn (isPseudoholomorphicAt_prodMkLeft j K hK c b)

variable [RiemannianBundle (fun y : B × M ↦ TangentSpace (I.prod I') y)]
  [IsContMDiffRiemannianBundle (I.prod I') 1 (E × F) (fun y : B × M ↦ TangentSpace (I.prod I') y)]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)] (hdim : finrank ℝ P = finrank ℝ (E × F) - finrank ℝ E)

/-- The complex structure of the normal bundle of the slice through `c`. -/
local notation "JN" c => SmoothEmbedding.normalComplexStructure (prodMkLeft I I' (B := B) c) hn
  (SmoothAlmostComplexStructure.prodFamily j K hK) hdim (mapsTo_tangentRange_prodMkLeft hn j K hK c)

/-- **The normal operator of a horizontal slice.** For a block structure on `B × M` with
horizontal block `j` and vertical family `K`, the normal Cauchy–Riemann operator of the slice
`b ↦ (b, c)` is `½ (dv + K ∘ dv ∘ j)` on the vertical part `v` of a normal section:
if `ν y = [(0, v y)]` near `b`, then `D_N ν b w = ½ [(0, dv w + K (dv (j w)))]`. -/
theorem fiberEquiv_normalCauchyRiemannOperator_prodMkLeft_apply {c : M}
    {ν : letI := (prodMkLeft I I' (B := B) c).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft I I' (B := B) c).normalSpaceVectorBundle hn hdim
      Π b, (JN c).Fiber b} {b : B}
    (hν : letI := (prodMkLeft I I' (B := B) c).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft I I' (B := B) c).normalSpaceVectorBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, P))
        (fun y ↦ TotalSpace.mk' P y ((JN c).fiberEquiv y (ν y))) b)
    {v : B → F}
    (hv : letI := (prodMkLeft I I' (B := B) c).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft I I' (B := B) c).normalSpaceVectorBundle hn hdim
      ∀ᶠ y in 𝓝 b, (prodMkLeft I I' c).isImmersion.normalClass y hn ((0, v y) : E × F) =
        (JN c).fiberEquiv y (ν y))
    (w : TangentSpace I b) :
    letI := (prodMkLeft I I' (B := B) c).normalSpaceFiberBundle hn hdim
    letI := (prodMkLeft I I' (B := B) c).normalSpaceVectorBundle hn hdim
    (JN c).fiberEquiv b ((prodMkLeft I I' c).normalCauchyRiemannOperator P hn j
        (SmoothAlmostComplexStructure.prodFamily j K hK) hdim
        (mapsTo_tangentRange_prodMkLeft hn j K hK c) ν b w) =
      (2⁻¹ : ℝ) • (prodMkLeft I I' c).isImmersion.normalClass b hn
        (((0, mvfderiv I v b w) : E × F) + ((0, K (b, c) (mvfderiv I v b (j b w))) : E × F)) := by
  let := (prodMkLeft I I' (B := B) c).normalSpaceFiberBundle hn hdim
  let := (prodMkLeft I I' (B := B) c).normalSpaceVectorBundle hn hdim
  rw [fiberEquiv_normalCauchyRiemannOperator_apply]
  refine congrArg _ ?_
  refine (congrArg _ (normalClass_normalChartLinearization_prodMkLeft hn j K hK hdim hν hv w)).trans
    ?_
  refine (normalComplexStructureAt_normalClass _ _).trans ?_
  refine (normalClass_prodMkLeft_eq_iff hn c b _ _).2 ?_
  rw [prodMkLeft_apply]
  refine (SmoothAlmostComplexStructure.snd_prodFamily_apply j K hK (b, c) _).trans ?_
  simp only [Prod.snd_sub, Prod.snd_add]
  -- The arithmetic here is in `F`, while `K (b, c)` is a structure on `TangentSpace I' c`, whose
  -- additive structure is that of `F` only by definition, so the lemmas about `K (b, c)` do not
  -- match syntactically. Restate the goal through the linear map `Kl` of `F`.
  set Kl : F →ₗ[ℝ] F := (K (b, c)).toLinearMap
  have hK₂ (x : F) : Kl (Kl x) = -x := (K (b, c)).apply_apply x
  change Kl (mvfderiv I v b (j b w) - Kl (mvfderiv I v b w)) =
    mvfderiv I v b w + Kl (mvfderiv I v b (j b w))
  rw [map_sub, hK₂, sub_neg_eq_add, add_comm]

/-- **The kernel of the normal operator of a horizontal slice.** In the setting of
`TauCeti.SmoothEmbedding.fiberEquiv_normalCauchyRiemannOperator_prodMkLeft_apply`, the normal
operator vanishes at `b` exactly when the vertical part `v` is `K`-holomorphic at `b`:
`dv (j w) = K (dv w)` for every tangent vector `w`. -/
theorem normalCauchyRiemannOperator_prodMkLeft_eq_zero_iff {c : M}
    {ν : letI := (prodMkLeft I I' (B := B) c).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft I I' (B := B) c).normalSpaceVectorBundle hn hdim
      Π b, (JN c).Fiber b} {b : B}
    (hν : letI := (prodMkLeft I I' (B := B) c).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft I I' (B := B) c).normalSpaceVectorBundle hn hdim
      MDifferentiableAt I (I.prod 𝓘(ℝ, P))
        (fun y ↦ TotalSpace.mk' P y ((JN c).fiberEquiv y (ν y))) b)
    {v : B → F}
    (hv : letI := (prodMkLeft I I' (B := B) c).normalSpaceFiberBundle hn hdim
      letI := (prodMkLeft I I' (B := B) c).normalSpaceVectorBundle hn hdim
      ∀ᶠ y in 𝓝 b, (prodMkLeft I I' c).isImmersion.normalClass y hn ((0, v y) : E × F) =
        (JN c).fiberEquiv y (ν y)) :
    letI := (prodMkLeft I I' (B := B) c).normalSpaceFiberBundle hn hdim
    letI := (prodMkLeft I I' (B := B) c).normalSpaceVectorBundle hn hdim
    (prodMkLeft I I' c).normalCauchyRiemannOperator P hn j
        (SmoothAlmostComplexStructure.prodFamily j K hK) hdim
        (mapsTo_tangentRange_prodMkLeft hn j K hK c) ν b = 0 ↔
      ∀ w : TangentSpace I b, mvfderiv I v b (j b w) = K (b, c) (mvfderiv I v b w) := by
  let := (prodMkLeft I I' (B := B) c).normalSpaceFiberBundle hn hdim
  let := (prodMkLeft I I' (B := B) c).normalSpaceVectorBundle hn hdim
  -- The operator vanishes at `w` exactly when `dv w + K (dv (j w)) = 0`.
  have key (w : TangentSpace I b) :
      (prodMkLeft I I' c).normalCauchyRiemannOperator P hn j
          (SmoothAlmostComplexStructure.prodFamily j K hK) hdim
          (mapsTo_tangentRange_prodMkLeft hn j K hK c) ν b w = 0 ↔
        (((0, mvfderiv I v b w) : E × F) +
          ((0, K (b, c) (mvfderiv I v b (j b w))) : E × F)).2 = 0 := by
    rw [← ((JN c).fiberEquiv b).map_eq_zero_iff,
      fiberEquiv_normalCauchyRiemannOperator_prodMkLeft_apply hn j K hK hdim hν hv w,
      smul_eq_zero_iff_right (by norm_num)]
    exact (Manifold.IsImmersion.normalClass_eq_zero_iff _ _ _ _).trans
      (mem_tangentRange_prodMkLeft_iff hn c b _)
  rw [ContinuousLinearMap.ext_iff]
  refine forall_congr' fun w ↦ (key w).trans ?_
  -- As in `fiberEquiv_normalCauchyRiemannOperator_prodMkLeft_apply`, the arithmetic is in `F`
  -- while `K (b, c)` acts on `TangentSpace I' c`, which is `F` only by definition, so the lemmas
  -- about `K (b, c)` do not match syntactically. Restate the goal through the linear map `Kl` of
  -- `F`; `Prod.snd` of the pair sum reduces by definition.
  set Kl : F →ₗ[ℝ] F := (K (b, c)).toLinearMap
  have hK₂ (x : F) : Kl (Kl x) = -x := (K (b, c)).apply_apply x
  change mvfderiv I v b w + Kl (mvfderiv I v b (j b w)) = 0 ↔
    mvfderiv I v b (j b w) = Kl (mvfderiv I v b w)
  constructor
  · intro h
    have h' := congrArg Kl h
    rw [map_add, hK₂, map_zero, ← sub_eq_add_neg] at h'
    exact (sub_eq_zero.1 h').symm
  · intro h
    rw [h, hK₂, add_neg_cancel]

end Operator

end SmoothEmbedding

end TauCeti
