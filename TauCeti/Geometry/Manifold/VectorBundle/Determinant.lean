/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Topology.VectorBundle.Determinant.Dual
public import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Analysis.Normed.Operator.ComplexLinearPart

/-!
# Determinant lines of `C^n` vector bundles

Let `E → B` be a vector bundle over a manifold, with finite-dimensional model fibre `F` of
dimension `r`. Its determinant line `det E = ⋀ʳ E` is `TauCeti.DetBundle 𝕜 F E`, whose coordinate
changes are the determinants of those of `E` (`TauCeti.DetBundle.coordChangeL_trivialization`).
Since the determinant is a polynomial in the matrix entries, the determinant line of a `C^n`
vector bundle is a `C^n` line bundle (`TauCeti.DetBundle.contMDiffVectorBundle`). Over `ℂ` with
`n = ∞`, the determinant line of a holomorphic vector bundle is a holomorphic line bundle.

Over a real manifold, a complex vector bundle may only be `C^n` as a real bundle, as are the
bundles on which real Cauchy–Riemann operators act. Its complex determinant line is then a
real-`C^n` line bundle (`TauCeti.DetBundle.contMDiffVectorBundle_restrictScalars`): its real
coordinate changes are multiplication by the complex determinants of the complex coordinate
changes of `E`, which are the complex-linear parts of the real ones.

The determinant line of the dual bundle `V^* = (x ↦ V x →L[𝕜] 𝕜)` of a vector bundle `V` with
model fibre `F` of dimension `r` is identified fibrewise with the top-degree forms on `V` by
`TauCeti.DetBundle.dualAlternatingEquiv`, which in the trivializations of the two bundles induced
by one trivialization of `V` is multiplication by a fixed top-degree form on the model fibre
(`TauCeti.DetBundle.trivializationAt_dualAlternatingEquiv`). Hence it is a `C^n` diffeomorphism
of total spaces over the identity of the base for every `n`, with no smoothness assumption on `V`
(`TauCeti.DetBundle.dualAlternatingDiffeomorph`). For the tangent bundle of a manifold it
identifies the determinant line of the cotangent bundle with the canonical bundle.

For a bundle `E` with model fibre `Fin n → 𝕜`, the determinant line `FiniteRankBundleCore.det` of
its coordinate core `FiniteRankBundleCore.ofBundle 𝕜 n E` is identified with `det E` by a
homeomorphism (`TauCeti.DetBundle.ofBundleDetHomeomorph`) which in the preferred trivializations
is the fixed coordinate of the rank-one model fibre. Hence it is a `C^n` diffeomorphism of total
spaces for every `n` (`TauCeti.DetBundle.ofBundleDetDiffeomorph`): the two constructions of the
determinant line of a `C^n` (for `𝕜 = ℂ` and `n = ∞`, holomorphic) vector bundle agree as `C^n`
line bundles.

## Main declarations

* `TauCeti.DetBundle.contMDiffVectorBundle`: the determinant line of a `C^n` vector bundle is
  `C^n`.
* `TauCeti.DetBundle.contMDiffVectorBundle_restrictScalars`: the complex determinant line of a
  real-`C^n` complex bundle over a real manifold is a real-`C^n` line bundle.
* `TauCeti.DetBundle.dualAlternatingDiffeomorph`: the determinant line of `V^*` is the bundle of
  top-degree forms on `V`.
* `TauCeti.DetBundle.ofBundleDetDiffeomorph`: the determinant line of the coordinate core of `E`
  is `det E`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §3.
* Daniel Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, Section 2.2.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.DetBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-! ### The `C^n` structure -/

section ContMDiff

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HB B] {n : ℕ∞ω}
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContMDiffVectorBundle n F E IB]

/-- The coordinate changes of the determinant line, the determinants of those of `E`, are `C^n`
when those of `E` are. -/
instance vectorPrebundle.isContMDiff : (vectorPrebundle 𝕜 F E).IsContMDiff IB n where
  exists_contMDiffCoordChange := by
    intro _ he₁ _ he₂
    obtain ⟨e, _, rfl⟩ := mem_pretrivializationAtlas_vectorPrebundle.mp he₁
    obtain ⟨e', _, rfl⟩ := mem_pretrivializationAtlas_vectorPrebundle.mp he₂
    simp only [pretrivialization_baseSet]
    refine ⟨fun x ↦ (e.coordChangeL 𝕜 e' x : F →L[𝕜] F).det • ContinuousLinearMap.id 𝕜 𝕜,
      ((ContDiff.contMDiff (ContinuousLinearMap.contDiff_det (E := F) (r := n))).comp_contMDiffOn
        (contMDiffOn_coordChangeL e e')).smul contMDiffOn_const, fun x ⟨hx, hx'⟩ c ↦ ?_⟩
    rw [pretrivialization_symm_apply e hx, pretrivialization_apply_mk e' hx',
      chartCoord_chartCoord_symm, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]

/-- **The determinant line of a `C^n` vector bundle is a `C^n` line bundle.** Over `ℂ` with
`n = ∞`, the determinant line of a holomorphic vector bundle is a holomorphic line bundle. -/
instance contMDiffVectorBundle : ContMDiffVectorBundle n 𝕜 (DetBundle 𝕜 F E) IB :=
  (vectorPrebundle 𝕜 F E).contMDiffVectorBundle IB

end ContMDiff

/-! ### The determinant line of the dual bundle -/

section Dual

variable {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle 𝕜 F V]

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HB B] {n : ℕ∞ω}

/-- The identification of the determinant line of `V^*` with the top-degree forms on `V` is `C^n`
on total spaces for every `n`: in the induced trivializations it is a constant linear map. -/
theorem contMDiff_dualAlternatingEquiv :
    ContMDiff (IB.prod 𝓘(𝕜, 𝕜)) (IB.prod 𝓘(𝕜, F [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜)) n
      (fun p : TotalSpace 𝕜 (DetBundle 𝕜 (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜)) ↦
        TotalSpace.mk' (F [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜)
          (E := fun x ↦ V x [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜) p.proj
          (dualAlternatingEquiv 𝕜 F V p.proj p.snd)) :=
  contMDiff_bundleMap_of_constant_coordinates (fun x ξ ↦ dualAlternatingEquiv 𝕜 F V x ξ)
    (ContinuousLinearMap.toSpanSingleton 𝕜 (exteriorPower.continuousPairingDualEquiv 𝕜 F
      (finCongr ContinuousLinearMap.dual_finrank_eq) ((modelCoord (F →L[𝕜] 𝕜)).symm 1)))
    fun a x hx ξ ↦ by
      rw [ContinuousLinearMap.toSpanSingleton_apply]
      exact trivializationAt_dualAlternatingEquiv a (by simpa using hx.2) ξ

variable (𝕜 F V IB n) in
/-- **The determinant line of the dual bundle is the bundle of top-degree forms.** For a vector
bundle `V` of rank `r` over a manifold, the fibrewise identifications
`TauCeti.DetBundle.dualAlternatingEquiv` of `⋀ʳ (V_x^*)` with the continuous alternating `r`-forms
on `V_x` form a `C^n` diffeomorphism of total spaces over the identity of the base, for every `n`.
For the tangent bundle of a complex manifold and `n = ∞` this identifies the determinant line of
the holomorphic cotangent bundle with the holomorphic canonical bundle. -/
def dualAlternatingDiffeomorph :
    TotalSpace 𝕜 (DetBundle 𝕜 (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜)) ≃ₘ^n⟮IB.prod 𝓘(𝕜, 𝕜),
      IB.prod 𝓘(𝕜, F [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜)⟯
      TotalSpace (F [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜)
        (fun x ↦ V x [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜) :=
  bundleDiffeomorph (dualAlternatingEquiv 𝕜 F V) contMDiff_dualAlternatingEquiv

/-- `TauCeti.DetBundle.dualAlternatingDiffeomorph` applies `TauCeti.DetBundle.dualAlternatingEquiv`
in each fibre. -/
@[simp]
theorem dualAlternatingDiffeomorph_apply
    (p : TotalSpace 𝕜 (DetBundle 𝕜 (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜))) :
    dualAlternatingDiffeomorph 𝕜 F V IB n p = ⟨p.proj, dualAlternatingEquiv 𝕜 F V p.proj p.snd⟩ :=
  bundleDiffeomorph_apply _ _ p

/-- The inverse of `TauCeti.DetBundle.dualAlternatingDiffeomorph` applies the inverse of
`TauCeti.DetBundle.dualAlternatingEquiv` in each fibre. -/
@[simp]
theorem dualAlternatingDiffeomorph_symm_apply
    (p : TotalSpace (F [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜)
      (fun x ↦ V x [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜)) :
    (dualAlternatingDiffeomorph 𝕜 F V IB n).symm p =
      ⟨p.proj, (dualAlternatingEquiv 𝕜 F V p.proj).symm p.snd⟩ :=
  bundleDiffeomorph_symm_apply _ _ p

end Dual

/-! ### Comparison with the determinant of finite-rank cores -/

section FiniteRank

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HB B] {m : ℕ∞ω} {n : ℕ}
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace (Fin n → 𝕜) E)]
  [FiberBundle (Fin n → 𝕜) E] [VectorBundle 𝕜 (Fin n → 𝕜) E]

/-- The comparison of the determinant line of the coordinate core of `E` with the determinant line
of `E` is `C^m` on total spaces for every `m`: in the preferred trivializations it is the constant
linear map `FiniteRankBundleCore.detCoord`. -/
theorem contMDiff_ofBundleDetHomeomorph :
    ContMDiff (IB.prod 𝓘(𝕜, Fin (FiniteRankBundleCore.ofBundle 𝕜 n E).det.rank → 𝕜))
      (IB.prod 𝓘(𝕜, 𝕜)) m (ofBundleDetHomeomorph (𝕜 := 𝕜) (n := n) E) := by
  rw [show ⇑(ofBundleDetHomeomorph (𝕜 := 𝕜) (n := n) E) = _ from
    funext ofBundleDetHomeomorph_apply]
  refine contMDiff_bundleMap_of_constant_coordinates
    (fun x ↦ ofBundleDetFiberEquiv (𝕜 := 𝕜) (n := n) E x)
    ((FiniteRankBundleCore.ofBundle 𝕜 n E).detCoord : _ →L[𝕜] 𝕜) fun a x hx v ↦ ?_
  rw [FiniteRankBundleCore.trivializationAt_core]
  exact trivializationAt_ofBundleDetFiberEquiv (E := E)
    (by simpa only [trivializationAt_eq, trivialization_baseSet] using hx.2) v

/-- The inverse of the comparison of the determinant line of the coordinate core of `E` with the
determinant line of `E` is `C^m` on total spaces for every `m`: in the preferred trivializations it
is the constant linear map inverse to `FiniteRankBundleCore.detCoord`. -/
theorem contMDiff_ofBundleDetHomeomorph_symm :
    ContMDiff (IB.prod 𝓘(𝕜, 𝕜))
      (IB.prod 𝓘(𝕜, Fin (FiniteRankBundleCore.ofBundle 𝕜 n E).det.rank → 𝕜)) m
      (ofBundleDetHomeomorph (𝕜 := 𝕜) (n := n) E).symm := by
  set A := FiniteRankBundleCore.ofBundle 𝕜 n E
  rw [show ⇑(ofBundleDetHomeomorph (𝕜 := 𝕜) (n := n) E).symm = _ from
    funext ofBundleDetHomeomorph_symm_apply]
  refine contMDiff_bundleMap_of_constant_coordinates
    (fun x ↦ (ofBundleDetFiberEquiv (𝕜 := 𝕜) (n := n) E x).symm) (A.detCoord.symm : 𝕜 →L[𝕜] _)
    fun a x hx w ↦ ?_
  have h := trivializationAt_ofBundleDetFiberEquiv (E := E)
    (by simpa only [trivializationAt_eq, trivialization_baseSet] using hx.1)
    ((ofBundleDetFiberEquiv (𝕜 := 𝕜) (n := n) E x).symm w)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [FiniteRankBundleCore.trivializationAt_core, h, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

variable (IB m E) in
/-- **The two determinant lines of a bundle agree as `C^m` line bundles.** For a vector bundle `E`
with model fibre `Fin n → 𝕜`, the homeomorphism `TauCeti.DetBundle.ofBundleDetHomeomorph` between
the determinant line `FiniteRankBundleCore.det` of the coordinate core
`FiniteRankBundleCore.ofBundle 𝕜 n E` and the determinant line `TauCeti.DetBundle` of `E` is a
`C^m` diffeomorphism of total spaces over the identity of the base, for every `m` and with no
smoothness assumption on `E`. When `E` is a `C^m` vector bundle both sides are `C^m` line bundles
(`TauCeti.DetBundle.contMDiffVectorBundle`, and `TauCeti.FiniteRankBundleCore.isContMDiff_ofBundle`
with `TauCeti.FiniteRankBundleCore.isContMDiff_det`); over `ℂ` with `m = ∞` this identifies the
two holomorphic determinant lines of a holomorphic vector bundle by a biholomorphism. -/
def ofBundleDetDiffeomorph :
    (FiniteRankBundleCore.ofBundle 𝕜 n E).det.core.TotalSpace ≃ₘ^m⟮
      IB.prod 𝓘(𝕜, Fin (FiniteRankBundleCore.ofBundle 𝕜 n E).det.rank → 𝕜), IB.prod 𝓘(𝕜, 𝕜)⟯
      TotalSpace 𝕜 (DetBundle 𝕜 (Fin n → 𝕜) E) where
  toEquiv := (ofBundleDetHomeomorph (𝕜 := 𝕜) (n := n) E).toEquiv
  contMDiff_toFun := contMDiff_ofBundleDetHomeomorph
  contMDiff_invFun := contMDiff_ofBundleDetHomeomorph_symm

/-- The underlying homeomorphism of `TauCeti.DetBundle.ofBundleDetDiffeomorph` is
`TauCeti.DetBundle.ofBundleDetHomeomorph`. -/
@[simp]
theorem toHomeomorph_ofBundleDetDiffeomorph :
    (ofBundleDetDiffeomorph IB m E).toHomeomorph = ofBundleDetHomeomorph (𝕜 := 𝕜) (n := n) E :=
  (rfl)

@[simp]
theorem ofBundleDetDiffeomorph_apply
    (p : (FiniteRankBundleCore.ofBundle 𝕜 n E).det.core.TotalSpace) :
    ofBundleDetDiffeomorph IB m E p =
      ⟨p.proj, ofBundleDetFiberEquiv (𝕜 := 𝕜) (n := n) E p.proj p.snd⟩ :=
  ofBundleDetHomeomorph_apply p

@[simp]
theorem ofBundleDetDiffeomorph_symm_apply (p : TotalSpace 𝕜 (DetBundle 𝕜 (Fin n → 𝕜) E)) :
    (ofBundleDetDiffeomorph IB m E).symm p =
      ⟨p.proj, (ofBundleDetFiberEquiv (𝕜 := 𝕜) (n := n) E p.proj).symm p.snd⟩ :=
  ofBundleDetHomeomorph_symm_apply p

end FiniteRank

/-! ### The real `C^n` structure of a complex determinant line -/

section RealBase

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℝ F E] [VectorBundle ℂ F E]
  [ContMDiffVectorBundle n F E IB]

/-- **The determinant line of a real-`C^n` complex bundle is a real-`C^n` line bundle.** Let `E`
be a complex vector bundle over a real manifold whose underlying real bundle is `C^n`. Then the
real bundle underlying its complex determinant line `det E = ⋀ʳ_ℂ E`, obtained by restricting
scalars, is `C^n`: its coordinate changes are multiplication by the complex determinants of the
complex coordinate changes of `E`, and these are the complex-linear parts of the real ones. -/
theorem contMDiffVectorBundle_restrictScalars :
    let : VectorBundle ℝ ℂ (DetBundle ℂ F E) := VectorBundle.restrictScalars ℝ ℂ ℂ _
    ContMDiffVectorBundle n ℂ (DetBundle ℂ F E) IB := by
  let : VectorBundle ℝ ℂ (DetBundle ℂ F E) := VectorBundle.restrictScalars ℝ ℂ ℂ _
  refine ⟨fun t t' ht ht' ↦ ?_⟩
  obtain ⟨e, he, rfl⟩ := exists_eq_trivialization_of_memTrivializationAtlas ht
  obtain ⟨e', he', rfl⟩ := exists_eq_trivialization_of_memTrivializationAtlas ht'
  -- The complex coordinate changes of `E` are the complex-linear parts of its real ones.
  have hdet : ContMDiffOn IB 𝓘(ℝ, ℂ) n
      (fun x ↦ (e.coordChangeL ℂ e' x : F →L[ℂ] F).det) (e.baseSet ∩ e'.baseSet) := by
    refine ((ContinuousLinearMap.contDiff_det (𝕜 := ℂ) (E := F)).restrict_scalars ℝ
      |>.contMDiff.comp_contMDiffOn (ContinuousLinearMap.complexLinearPartL.contMDiff
        |>.comp_contMDiffOn (contMDiffOn_coordChangeL (IB := IB) e e'))).congr fun x _ ↦ ?_
    simp only [Function.comp_apply, ContinuousLinearMap.complexLinearPartL_apply,
      ← Trivialization.restrictScalars_coordChangeL ℝ ℂ e e',
      ContinuousLinearMap.complexLinearPart_restrictScalars]
  rw [trivialization_baseSet, trivialization_baseSet]
  refine ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ).contMDiff.comp_contMDiffOn
    hdet).congr fun x hx ↦ ContinuousLinearMap.ext fun c ↦ ?_
  -- The real coordinate change of `det E` is its complex one, with scalars restricted.
  refine (congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L c) (Trivialization.restrictScalars_coordChangeL ℝ ℂ
    (trivialization e) (trivialization e')).symm).trans ?_
  rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    coordChangeL_trivialization e e' hx]
  simp [smul_eq_mul]

end RealBase

end TauCeti.DetBundle
