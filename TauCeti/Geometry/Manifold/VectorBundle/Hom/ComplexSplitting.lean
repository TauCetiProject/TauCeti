/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Topology.VectorBundle.RestrictScalars

/-!
# Smooth complex linear inverses of complex vector bundle maps

Let `V` and `W` be complex vector bundles of finite rank over a real manifold, smooth as real
vector bundles, and let `Φ` be a smooth bundle map `V → W` that is complex linear in every fibre.
If `Φ` is fibrewise surjective, it has a smooth complex linear right inverse
(`ContMDiff.exists_contMDiff_clm_bundle_complexRightInverse`), and if it is fibrewise injective, it
has a smooth complex linear left inverse
(`ContMDiff.exists_contMDiff_clm_bundle_complexLeftInverse`). So a short exact sequence of smooth
complex vector bundles splits smoothly
(`ContMDiff.exists_contMDiff_clm_bundle_complexSplitting`).

A smooth real linear inverse `r` exists by `ContMDiff.exists_contMDiff_clm_bundle_rightInverse` and
`ContMDiff.exists_contMDiff_clm_bundle_leftInverse`. Its complex linear part
`w ↦ ½ (r w - i • r (i • w))` is smooth, and it is still an inverse because `Φ` commutes with
multiplication by `i`.
-/

public noncomputable section

open Bundle Module
open scoped Manifold ContDiff

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold I ∞ B]
  [T2Space B] [SigmaCompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  [FiniteDimensional ℝ G]
  {W : B → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [VectorBundle ℂ G W]

section Fibre

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [Module ℂ X] [IsScalarTower ℝ ℂ X]
  [TopologicalSpace X] [ContinuousConstSMul ℂ X]
  [AddCommGroup Y] [Module ℝ Y] [Module ℂ Y] [IsScalarTower ℝ ℂ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousConstSMul ℂ Y] [ContinuousConstSMul ℝ Y]

/-- The complex linear part `x ↦ ½ (r x - i • r (i • x))` of a real linear map `r`. -/
private def complexPart (r : X →L[ℝ] Y) : X →L[ℂ] Y where
  toFun x := (2⁻¹ : ℝ) • (r x - Complex.I • r (Complex.I • x))
  map_add' x y := by simp only [smul_add, map_add]; module
  map_smul' z x := by
    have hz (x : X) : z • x = z.re • x + z.im • Complex.I • x := by
      rw [← algebraMap_smul ℂ z.re, ← algebraMap_smul ℂ z.im, smul_smul, ← add_smul]
      simp
    have hz' (y : Y) : z • y = z.re • y + z.im • Complex.I • y := by
      rw [← algebraMap_smul ℂ z.re, ← algebraMap_smul ℂ z.im, smul_smul, ← add_smul]
      simp
    have hI : Complex.I • z • x = z.re • Complex.I • x - z.im • x := by
      rw [smul_comm, hz, smul_smul Complex.I, Complex.I_mul_I, neg_one_smul]
      module
    rw [hI, hz, RingHom.id_apply, hz']
    simp only [map_add, map_sub, map_smul, smul_sub, smul_comm Complex.I (_ : ℝ),
      smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul]
    module
  cont := by fun_prop

private theorem complexPart_apply (r : X →L[ℝ] Y) (x : X) :
    complexPart r x = (2⁻¹ : ℝ) • (r x - Complex.I • r (Complex.I • x)) :=
  rfl

end Fibre

omit [FiniteDimensional ℝ EB] [IsManifold I ∞ B] [T2Space B] [SigmaCompactSpace B]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- The complex linear parts of a smooth family of real linear maps form a smooth family. -/
private theorem contMDiff_complexPart [∀ x, ContinuousConstSMul ℂ (V x)]
    [∀ x, ContinuousConstSMul ℂ (W x)] {n : ℕ∞} {r : ∀ x, V x →L[ℝ] W x}
    (hr : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (r x))) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x
        ((complexPart (r x)).restrictScalars ℝ)) := by
  -- Multiplication by `i` on `V` and on `W` are smooth families of endomorphisms.
  have hV := contMDiffOn_univ.1 (TauCeti.Manifold.contMDiffOn_hom_const_smul (I := I) (n := n)
    Complex.I (TauCeti.contMDiff_id_endomorphism (𝕜 := ℝ) (F₁ := F) (V := V) (I := I)).contMDiffOn)
  have hW := contMDiffOn_univ.1 (TauCeti.Manifold.contMDiffOn_hom_const_smul (I := I) (n := n)
    Complex.I (hr.clm_bundle_comp hV).contMDiffOn)
  refine ((hr.sub_section hW).const_smul_section (a := (2⁻¹ : ℝ))).congr fun x ↦ ?_
  refine congrArg (TotalSpace.mk x) (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [complexPart_apply]

/-- **Smooth complex linear right inverses.** A smooth bundle map between complex vector bundles
of finite rank over a real manifold that is complex linear and surjective in every fibre has a
smooth right inverse that is complex linear in every fibre. -/
theorem ContMDiff.exists_contMDiff_clm_bundle_complexRightInverse {n : ℕ∞}
    [ContMDiffVectorBundle n F V I] [ContMDiffVectorBundle n G W I] {p : ∀ x, V x →L[ℂ] W x}
    (hp : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x
        ((p x).restrictScalars ℝ)))
    (h : ∀ x, Function.Surjective (p x)) :
    ∃ s : ∀ x, W x →L[ℂ] V x,
      ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F)) n
        (fun x ↦ TotalSpace.mk' (G →L[ℝ] F) (E := fun x ↦ W x →L[ℝ] V x) x
          ((s x).restrictScalars ℝ)) ∧
      ∀ x v, p x (s x v) = v := by
  have (x : B) : ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V x
  have (x : B) : ContinuousSMul ℂ (W x) := VectorBundle.continuousSMul ℂ G W x
  have (x : B) : FiniteDimensional ℝ (V x) :=
    (VectorBundle.continuousLinearEquivAt ℝ F V x).symm.toLinearEquiv.finiteDimensional
  have (x : B) : FiniteDimensional ℝ (W x) :=
    (VectorBundle.continuousLinearEquivAt ℝ G W x).symm.toLinearEquiv.finiteDimensional
  have (x : B) : T2Space (W x) :=
    (VectorBundle.continuousLinearEquivAt ℝ G W x).toHomeomorph.isEmbedding.t2Space
  have hR (x : B) : ((p x).restrictScalars ℝ).HasRightInverse := by
    obtain ⟨s, hs⟩ := ((p x).restrictScalars ℝ).toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 (h x))
    exact ⟨s.toContinuousLinearMap, fun v ↦ LinearMap.congr_fun hs v⟩
  obtain ⟨s, hs, hps⟩ := hp.exists_contMDiff_clm_bundle_rightInverse hR
  refine ⟨fun x ↦ complexPart (s x), contMDiff_complexPart hs, fun x v ↦ ?_⟩
  have h' (v : W x) : p x (s x v) = v := DFunLike.congr_fun (hps x) v
  rw [complexPart_apply, ← ContinuousLinearMap.coe_restrictScalars' (R := ℝ), map_smul, map_sub,
    ContinuousLinearMap.coe_restrictScalars', map_smul, h', h', smul_smul, Complex.I_mul_I]
  module

/-- **Smooth complex linear left inverses.** A smooth bundle map between complex vector bundles
of finite rank over a real manifold that is complex linear and injective in every fibre has a
smooth left inverse that is complex linear in every fibre. -/
theorem ContMDiff.exists_contMDiff_clm_bundle_complexLeftInverse {n : ℕ∞}
    [ContMDiffVectorBundle n F V I] [ContMDiffVectorBundle n G W I] {i : ∀ x, V x →L[ℂ] W x}
    (hi : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x
        ((i x).restrictScalars ℝ)))
    (h : ∀ x, Function.Injective (i x)) :
    ∃ r : ∀ x, W x →L[ℂ] V x,
      ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F)) n
        (fun x ↦ TotalSpace.mk' (G →L[ℝ] F) (E := fun x ↦ W x →L[ℝ] V x) x
          ((r x).restrictScalars ℝ)) ∧
      ∀ x v, r x (i x v) = v := by
  have (x : B) : ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V x
  have (x : B) : ContinuousSMul ℂ (W x) := VectorBundle.continuousSMul ℂ G W x
  have (x : B) : FiniteDimensional ℝ (W x) :=
    (VectorBundle.continuousLinearEquivAt ℝ G W x).symm.toLinearEquiv.finiteDimensional
  have (x : B) : T2Space (W x) :=
    (VectorBundle.continuousLinearEquivAt ℝ G W x).toHomeomorph.isEmbedding.t2Space
  have hL (x : B) : ((i x).restrictScalars ℝ).HasLeftInverse := by
    obtain ⟨r, hr⟩ := ((i x).restrictScalars ℝ).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (h x))
    exact ⟨r.toContinuousLinearMap, fun v ↦ LinearMap.congr_fun hr v⟩
  obtain ⟨r, hr, hri⟩ := hi.exists_contMDiff_clm_bundle_leftInverse hL
  refine ⟨fun x ↦ complexPart (r x), contMDiff_complexPart hr, fun x v ↦ ?_⟩
  have h' (v : V x) : r x (i x v) = v := DFunLike.congr_fun (hri x) v
  rw [complexPart_apply, ← map_smul (i x), h', h', smul_smul, Complex.I_mul_I]
  module

/-- **Smooth complex linear splittings of short exact sequences.** A short exact sequence
`0 → V → W → X → 0` of smooth complex vector bundles of finite rank over a real manifold, with
smooth fibrewise complex linear maps `i` and `p`, splits smoothly: there are smooth fibrewise
complex linear maps `r : W → V` and `s : X → W` with `r i = 1`, `p s = 1` and `i r + s p = 1`. -/
theorem ContMDiff.exists_contMDiff_clm_bundle_complexSplitting {n : ℕ∞}
    [ContMDiffVectorBundle n F V I] [ContMDiffVectorBundle n G W I]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H] [IsScalarTower ℝ ℂ H]
    [FiniteDimensional ℝ H]
    {X : B → Type*} [TopologicalSpace (TotalSpace H X)] [∀ x, AddCommGroup (X x)]
    [∀ x, Module ℝ (X x)] [∀ x, Module ℂ (X x)] [∀ x, IsScalarTower ℝ ℂ (X x)]
    [∀ x, TopologicalSpace (X x)] [∀ x, IsTopologicalAddGroup (X x)]
    [∀ x, ContinuousSMul ℝ (X x)] [FiberBundle H X] [VectorBundle ℝ H X] [VectorBundle ℂ H X]
    [ContMDiffVectorBundle n H X I]
    {i : ∀ x, V x →L[ℂ] W x} {p : ∀ x, W x →L[ℂ] X x}
    (hi : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x
        ((i x).restrictScalars ℝ)))
    (hp : ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] H)) n
      (fun x ↦ TotalSpace.mk' (G →L[ℝ] H) (E := fun x ↦ W x →L[ℝ] X x) x
        ((p x).restrictScalars ℝ)))
    (hinj : ∀ x, Function.Injective (i x)) (hexact : ∀ x, Function.Exact (i x) (p x))
    (hsurj : ∀ x, Function.Surjective (p x)) :
    ∃ (r : ∀ x, W x →L[ℂ] V x) (s : ∀ x, X x →L[ℂ] W x),
      ContMDiff I (I.prod 𝓘(ℝ, G →L[ℝ] F)) n
        (fun x ↦ TotalSpace.mk' (G →L[ℝ] F) (E := fun x ↦ W x →L[ℝ] V x) x
          ((r x).restrictScalars ℝ)) ∧
      ContMDiff I (I.prod 𝓘(ℝ, H →L[ℝ] G)) n
        (fun x ↦ TotalSpace.mk' (H →L[ℝ] G) (E := fun x ↦ X x →L[ℝ] W x) x
          ((s x).restrictScalars ℝ)) ∧
      (∀ x v, r x (i x v) = v) ∧ (∀ x v, p x (s x v) = v) ∧
      ∀ x w, i x (r x w) + s x (p x w) = w := by
  obtain ⟨s, hs, hps⟩ := hp.exists_contMDiff_clm_bundle_complexRightInverse hsurj
  obtain ⟨r, hr, hri⟩ := hi.exists_contMDiff_clm_bundle_complexLeftInverse hinj
  -- Correct `r` by the projection `1 - s p` onto the kernel of `p`.
  refine ⟨fun x ↦ (r x).comp (ContinuousLinearMap.id ℂ (W x) - (s x).comp (p x)), s, ?_, hs,
    fun x v ↦ ?_, hps, fun x w ↦ ?_⟩
  · refine (hr.sub_section (hr.clm_bundle_comp (hs.clm_bundle_comp hp))).congr fun x ↦ ?_
    refine congrArg (TotalSpace.mk x) (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
  · simp [(hexact x).apply_apply_eq_zero, hri]
  · obtain ⟨v, hv⟩ := (hexact x (w - s x (p x w))).1 (by rw [map_sub, hps, sub_self])
    change i x (r x (w - s x (p x w))) + s x (p x w) = w
    rw [← hv, hri, hv, sub_add_cancel]
