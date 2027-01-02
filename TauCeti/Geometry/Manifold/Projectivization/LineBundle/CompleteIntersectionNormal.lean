/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Differential
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Equiv
public import TauCeti.LinearAlgebra.Projectivization.EnriquesCover

import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# Normal bundles of projective complete intersections

For a smooth projective complete intersection, the projective differential identifies the
intrinsic normal bundle with the restriction of the ordered sum of twisting bundles determined
by the degrees of the equations.  This file promotes the pointwise identification to an analytic
bundle diffeomorphism and specializes it to the three quadrics defining the Enriques K3 cover.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, 2012 edition, Chapter II, §3,
  Example 3.5; Chapter V, §15.A, Theorem 15.5; Chapter VII, §12, formula (12.1).
* I. Dolgachev, *A brief introduction to Enriques surfaces*, arXiv:1412.7744v2, §4.
-/

public noncomputable section

open Bundle Set MvPolynomial Filter
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization

namespace TauCeti

open Projectivization

variable {n : ℕ} {κ : Type*} [Fintype κ] {d : κ → ℕ}
  {p : κ → MvPolynomial (Fin (n + 1)) ℂ}
  (hp : ∀ l, (p l).IsHomogeneous (d l)) {s V : Set (ℙ ℂ (Fin (n + 1) → ℂ))}
  (hV : IsOpen V) (hs : s = complexProjectiveZeroLocus p ∩ V)
  (hrank : ∀ L ∈ s, Function.Surjective (jacobiMatrixAt p L.rep).mulVec)

/-- On the pulled-back ambient tangent bundle of a smooth projective complete intersection,
applying the projective differential is analytic.  In a ratio chart this is the ordinary
differential of the dehomogenized equations, and the twisting-bundle transition is exactly the
coordinate-change factor for that differential. -/
theorem contMDiff_projectiveDifferential_totalSpace :
    letI := complexProjectiveZeroLocusChartedSpace hp hV hs hrank
    let f := complexProjectiveZeroLocusEmbedding hp hV hs hrank ω
    let inclusionC : C(s, ℙ ℂ (Fin (n + 1) → ℂ)) :=
      ⟨f, f.contMDiff.continuous⟩
    ContMDiff
      (𝓘(ℂ, Fin (n - Fintype.card κ) → ℂ).prod 𝓘(ℂ, Fin n → ℂ))
      (𝓘(ℂ, Fin (n - Fintype.card κ) → ℂ).prod 𝓘(ℂ, κ → ℂ)) ω
      (fun q : TotalSpace (Fin n → ℂ)
          (inclusionC *ᵖ
              (TangentSpace 𝓘(ℂ, Fin n → ℂ))) ↦
        TotalSpace.mk' (κ → ℂ)
          (E := inclusionC *ᵖ
            (twistSumCore (𝕜 := ℂ) (n := n) fun l ↦ (d l : ℤ)).Fiber)
          q.proj (projectiveDifferential d p (inclusionC q.proj) q.snd)) := by
  let := complexProjectiveZeroLocusChartedSpace hp hV hs hrank
  let f := complexProjectiveZeroLocusEmbedding hp hV hs hrank ω
  let inclusionC : C(s, ℙ ℂ (Fin (n + 1) → ℂ)) := ⟨f, f.contMDiff.continuous⟩
  apply (Bundle.Pullback.contMDiff_iff
    inclusionC f.contMDiff).2
  refine ⟨Bundle.contMDiff_proj _, ?_⟩
  intro q₀
  simp only [Pullback.lift_mk]
  set x₀ : ℙ ℂ (Fin (n + 1) → ℂ) := inclusionC q₀.proj
  set j := (twistSumCore (𝕜 := ℂ) (n := n) fun l ↦ (d l : ℤ)).indexAt x₀
  have hx₀ : x₀ ∈ affineOpen j := mem_affineOpen_twistSumCore_indexAt _ x₀
  have hlift := (Bundle.Pullback.contMDiff_lift
    (E := TangentSpace 𝓘(ℂ, Fin n → ℂ))
    inclusionC f.contMDiff) q₀
  have hbase : ContMDiffAt
      (𝓘(ℂ, Fin (n - Fintype.card κ) → ℂ).prod 𝓘(ℂ, Fin n → ℂ))
      𝓘(ℂ, Fin n → ℂ) ω
      (fun q : TotalSpace (Fin n → ℂ)
          (inclusionC *ᵖ (TangentSpace 𝓘(ℂ, Fin n → ℂ))) ↦
        inclusionC q.proj) q₀ :=
    (Bundle.contMDiffAt_totalSpace_iff.1 hlift).1
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨hbase, ?_⟩
  have hchart := (contMDiffOn_eval_dehomogenize_affineChart p j ω).contMDiffAt
    ((isOpen_affineOpen j).mem_nhds hx₀)
  have htan := hchart.mfderiv_apply_sectionAlong
    (b := fun q : TotalSpace (Fin n → ℂ)
      (inclusionC *ᵖ
        (TangentSpace 𝓘(ℂ, Fin n → ℂ))) ↦
        inclusionC q.proj) hlift (by simp)
  have hsnd : ContMDiffAt
      (𝓘(ℂ, Fin (n - Fintype.card κ) → ℂ).prod 𝓘(ℂ, Fin n → ℂ)) 𝓘(ℂ, κ → ℂ) ω
      (fun q : TotalSpace (Fin n → ℂ)
          (inclusionC *ᵖ
            (TangentSpace 𝓘(ℂ, Fin n → ℂ))) ↦
        mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, κ → ℂ)
          (fun w ↦ fun l ↦ eval (affineChart j w) (TauCeti.dehomogenize j (p l)))
          (inclusionC q.proj) q.snd) q₀ := by
    simpa [TangentBundle.trivializationAt_apply] using
      (Bundle.contMDiffAt_totalSpace_iff.1 htan).2
  apply hsnd.congr_of_eventuallyEq
  filter_upwards [hbase.continuousAt.preimage_mem_nhds
    ((isOpen_affineOpen j).mem_nhds hx₀)] with q hq
  ext l
  let v : TangentSpace 𝓘(ℂ, Fin n → ℂ) (inclusionC q.proj) := q.snd
  let w : κ → ℂ := projectiveDifferential d p (inclusionC q.proj) v
  let a : κ → ℂ := mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, κ → ℂ)
    (fun y ↦ fun l ↦ eval (affineChart j y) (TauCeti.dehomogenize j (p l)))
    (inclusionC q.proj) v
  change (trivializationAt (κ → ℂ)
      (twistSumCore (𝕜 := ℂ) (n := n) fun l ↦ (d l : ℤ)).Fiber (inclusionC q₀.proj)
      ⟨inclusionC q.proj, w⟩).2 l = a l
  rw [twistSumCore_trivializationAt_apply_snd]
  have hmem₀ : (q.proj : ℙ ℂ (Fin (n + 1) → ℂ)) ∈ complexProjectiveZeroLocus p := by
    have hmem := congrArg
      (fun t : Set (ℙ ℂ (Fin (n + 1) → ℂ)) ↦ (q.proj : ℙ ℂ (Fin (n + 1) → ℂ)) ∈ t) hs
    exact (hmem.mp q.proj.property).1
  have hmem : inclusionC q.proj ∈ complexProjectiveZeroLocus p := by
    have hcoe : inclusionC q.proj = (q.proj : ℙ ℂ (Fin (n + 1) → ℂ)) := by
      change (complexProjectiveZeroLocusEmbedding hp hV hs hrank ω) q.proj =
        (q.proj : ℙ ℂ (Fin (n + 1) → ℂ))
      exact congrFun (coe_complexProjectiveZeroLocusEmbedding hp hV hs hrank (r := ω)) q.proj
    rw [hcoe]
    exact hmem₀
  exact twistTransition_mul_projectiveDifferential_apply hp hq
    (homogeneousSumSection_eq_zero_iff_mem_complexProjectiveZeroLocus hp |>.2
      hmem) v l

include hp hs hrank in
/-- At a smooth point of a projective complete intersection, the equation space has the
codimension of the zero locus. -/
theorem finrank_equationSpace_eq_projectiveZeroLocus_codim (z : s) :
    Module.finrank ℂ (κ → ℂ) = Module.finrank ℂ (Fin n → ℂ) -
      Module.finrank ℂ (Fin (n - Fintype.card κ) → ℂ) := by
  have hcard := card_le_of_surjective_jacobiMatrixAt hp
    (hs.subset z.property).1 (hrank z z.property)
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

/-- **The analytic normal bundle of a smooth projective complete intersection.**  The pointwise
normal-space equivalences induced by the projective differential glue to an analytic bundle
diffeomorphism over the identity, from the intrinsic normal bundle to the restriction of the
ordered sum `⨁ₗ 𝒪(d l)`.  On a normal class its fibre map is exactly the projective differential. -/
noncomputable def complexProjectiveZeroLocusNormalBundleDiffeomorph (z₀ : s) :
    letI := complexProjectiveZeroLocusChartedSpace hp hV hs hrank
    letI := isManifold_complexProjectiveZeroLocus hp hV hs hrank ω
    let f := complexProjectiveZeroLocusEmbedding hp hV hs hrank ω
    let hdim := finrank_equationSpace_eq_projectiveZeroLocus_codim hp hs hrank z₀
    letI := f.normalSpaceFiberBundle (P := κ → ℂ) WithTop.top_ne_zero hdim
    let inclusionC : C(s, ℙ ℂ (Fin (n + 1) → ℂ)) :=
      ⟨f, f.contMDiff.continuous⟩
    TotalSpace (κ → ℂ) (fun z ↦ f.isImmersion.NormalSpace z WithTop.top_ne_zero)
      ≃ₘ^ω⟮𝓘(ℂ, Fin (n - Fintype.card κ) → ℂ).prod 𝓘(ℂ, κ → ℂ),
        𝓘(ℂ, Fin (n - Fintype.card κ) → ℂ).prod 𝓘(ℂ, κ → ℂ)⟯
      TotalSpace (κ → ℂ)
        (inclusionC *ᵖ (twistSumCore (𝕜 := ℂ) (n := n) fun l ↦ (d l : ℤ)).Fiber) := by
  let := complexProjectiveZeroLocusChartedSpace hp hV hs hrank
  letI := isManifold_complexProjectiveZeroLocus hp hV hs hrank ω
  let f := complexProjectiveZeroLocusEmbedding hp hV hs hrank ω
  have hdim := finrank_equationSpace_eq_projectiveZeroLocus_codim hp hs hrank z₀
  letI := f.normalSpaceFiberBundle (P := κ → ℂ) WithTop.top_ne_zero hdim
  letI := f.normalSpaceVectorBundle (P := κ → ℂ) WithTop.top_ne_zero hdim
  let inclusionC : C(s, ℙ ℂ (Fin (n + 1) → ℂ)) :=
    ⟨f, f.contMDiff.continuous⟩
  let e : ∀ z, f.isImmersion.NormalSpace z WithTop.top_ne_zero ≃L[ℂ]
      (inclusionC *ᵖ (twistSumCore (𝕜 := ℂ) (n := n) fun l ↦ (d l : ℤ)).Fiber) z := fun z ↦ by
    change (complexProjectiveZeroLocusEmbedding hp hV hs hrank ω).isImmersion.NormalSpace z
      WithTop.top_ne_zero ≃L[ℂ]
        (twistSumCore (𝕜 := ℂ) (n := n) fun l ↦ (d l : ℤ)).Fiber z
    exact complexProjectiveZeroLocusNormalSpaceTwistSumEquiv hp hV hs hrank
      WithTop.top_ne_zero z
  apply TauCeti.bundleDiffeomorph e
  rw [f.contMDiff_normalBundle_iff WithTop.top_ne_zero (by simp) hdim]
  have hpd := contMDiff_projectiveDifferential_totalSpace hp hV hs hrank
  refine hpd.congr fun q ↦ ?_
  rw [Function.comp_apply, SmoothEmbedding.normalQuotientMap_apply]
  change (⟨q.proj, e q.proj
      (f.isImmersion.normalClass q.proj WithTop.top_ne_zero q.snd)⟩ :
        TotalSpace (κ → ℂ)
          (inclusionC *ᵖ (twistSumCore (𝕜 := ℂ) (n := n) fun l ↦ (d l : ℤ)).Fiber)) =
    ⟨q.proj, projectiveDifferential d p (inclusionC q.proj) q.snd⟩
  apply TotalSpace.ext
  · rfl
  · apply heq_of_eq
    have hcoe : inclusionC q.proj = (q.proj : ℙ ℂ (Fin (n + 1) → ℂ)) := by
      change (complexProjectiveZeroLocusEmbedding hp hV hs hrank ω) q.proj =
        (q.proj : ℙ ℂ (Fin (n + 1) → ℂ))
      exact congrFun (coe_complexProjectiveZeroLocusEmbedding hp hV hs hrank (r := ω)) q.proj
    rw [hcoe]
    change complexProjectiveZeroLocusNormalSpaceTwistSumEquiv hp hV hs hrank
        WithTop.top_ne_zero q.proj
          ((complexProjectiveZeroLocusEmbedding hp hV hs hrank ω).isImmersion.normalClass
            q.proj WithTop.top_ne_zero q.snd) =
      projectiveDifferential d p (q.proj : ℙ ℂ (Fin (n + 1) → ℂ)) q.snd
    exact complexProjectiveZeroLocusNormalSpaceTwistSumEquiv_normalClass hp hV hs hrank
      WithTop.top_ne_zero q.proj q.snd

/-- The forward total-space map is the landed pointwise normal-space equivalence. -/
@[simp]
theorem complexProjectiveZeroLocusNormalBundleDiffeomorph_apply (z₀ : s) :
    letI := complexProjectiveZeroLocusChartedSpace hp hV hs hrank
    letI := isManifold_complexProjectiveZeroLocus hp hV hs hrank ω
    let f := complexProjectiveZeroLocusEmbedding hp hV hs hrank ω
    let hdim := finrank_equationSpace_eq_projectiveZeroLocus_codim hp hs hrank z₀
    letI := f.normalSpaceFiberBundle (P := κ → ℂ) WithTop.top_ne_zero hdim
    let inclusionC : C(s, ℙ ℂ (Fin (n + 1) → ℂ)) :=
      ⟨f, f.contMDiff.continuous⟩
    ∀ q : TotalSpace (κ → ℂ) (fun z ↦ f.isImmersion.NormalSpace z WithTop.top_ne_zero),
      complexProjectiveZeroLocusNormalBundleDiffeomorph hp hV hs hrank z₀ q =
        TotalSpace.mk' (κ → ℂ)
          (E := inclusionC *ᵖ
            (twistSumCore (𝕜 := ℂ) (n := n) fun l ↦ (d l : ℤ)).Fiber)
          q.proj (complexProjectiveZeroLocusNormalSpaceTwistSumEquiv hp hV hs hrank
            WithTop.top_ne_zero q.proj q.snd) := by
  dsimp only
  intro q
  simp only [complexProjectiveZeroLocusNormalBundleDiffeomorph,
    TauCeti.bundleDiffeomorph_apply]
  apply TotalSpace.ext
  · rfl
  · rfl

/-- The inverse total-space map is the inverse landed pointwise normal-space equivalence. -/
@[simp]
theorem complexProjectiveZeroLocusNormalBundleDiffeomorph_symm_apply (z₀ : s) :
    letI := complexProjectiveZeroLocusChartedSpace hp hV hs hrank
    letI := isManifold_complexProjectiveZeroLocus hp hV hs hrank ω
    let f := complexProjectiveZeroLocusEmbedding hp hV hs hrank ω
    let hdim := finrank_equationSpace_eq_projectiveZeroLocus_codim hp hs hrank z₀
    letI := f.normalSpaceFiberBundle (P := κ → ℂ) WithTop.top_ne_zero hdim
    let inclusionC : C(s, ℙ ℂ (Fin (n + 1) → ℂ)) :=
      ⟨f, f.contMDiff.continuous⟩
    ∀ q : TotalSpace (κ → ℂ)
        (inclusionC *ᵖ (twistSumCore (𝕜 := ℂ) (n := n) fun l ↦ (d l : ℤ)).Fiber),
      (complexProjectiveZeroLocusNormalBundleDiffeomorph hp hV hs hrank z₀).symm q =
        TotalSpace.mk' (κ → ℂ)
          (E := fun z ↦ f.isImmersion.NormalSpace z WithTop.top_ne_zero)
          q.proj ((complexProjectiveZeroLocusNormalSpaceTwistSumEquiv hp hV hs hrank
            WithTop.top_ne_zero q.proj).symm q.snd) := by
  dsimp only
  intro q
  simp only [complexProjectiveZeroLocusNormalBundleDiffeomorph,
    TauCeti.bundleDiffeomorph_symm_apply]
  apply TotalSpace.ext
  · rfl
  · rfl

/-- Tangent directions of the complete intersection, mapped into the ambient projective tangent
space, are killed by the projective differential. -/
theorem projectiveDifferential_mfderiv_subtypeVal_eq_zero (z : s) :
    letI := complexProjectiveZeroLocusChartedSpace hp hV hs hrank
    ∀ v : TangentSpace 𝓘(ℂ, Fin (n - Fintype.card κ) → ℂ) z,
      projectiveDifferential d p z
        (mfderiv 𝓘(ℂ, Fin (n - Fintype.card κ) → ℂ) 𝓘(ℂ, Fin n → ℂ)
          Subtype.val z v) = 0 := by
  intro v
  apply (exact_mfderiv_subtypeVal_projectiveDifferential hp hV hs hrank z _).2
  exact ⟨v, rfl⟩

/-! ### The Enriques three-quadric complete intersection -/

/-- The common degree of the three ordered Enriques quadrics. -/
def enriquesNormalDegrees : Fin 3 → ℕ := fun _ ↦ 2

theorem isHomogeneous_enriquesQuadric_normalDegrees (l : Fin 3) :
    (enriquesQuadric l).IsHomogeneous (enriquesNormalDegrees l) := by
  simpa [enriquesNormalDegrees] using isHomogeneous_enriquesQuadric l

/-- The marked common zero `(i, √3, i√3, 1, 0, 0)` used to check both ratio charts. -/
noncomputable def enriquesNormalMarkedVector : Fin 6 → ℂ :=
  ![Complex.I, (Real.sqrt 3 : ℂ), Complex.I * (Real.sqrt 3 : ℂ), 1, 0, 0]

/-- The marked vector is nonzero. -/
theorem enriquesNormalMarkedVector_ne_zero : enriquesNormalMarkedVector ≠ 0 := by
  intro h
  have h3 := congrFun h (3 : Fin 6)
  norm_num [enriquesNormalMarkedVector] at h3

/-- The three Enriques quadrics vanish at the marked vector. -/
theorem eval_enriquesQuadric_enriquesNormalMarkedVector (j : Fin 3) :
    eval enriquesNormalMarkedVector (enriquesQuadric j) = 0 := by
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrtC : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast hsqrt
  fin_cases j <;>
    norm_num [eval_enriquesQuadric, enriquesNormalMarkedVector, Fin.sum_univ_succ,
      Complex.I_sq, hsqrt]
  all_goals rw [mul_pow, Complex.I_sq, hsqrtC]; norm_num

/-- The marked point of the Enriques complete intersection. -/
noncomputable def enriquesNormalMarkedPoint : ℙ ℂ (Fin 6 → ℂ) :=
  Projectivization.mk ℂ enriquesNormalMarkedVector enriquesNormalMarkedVector_ne_zero

/-- The ambient projective tangent direction induced by the first coordinate vector at the
marked Enriques point. -/
noncomputable def enriquesNormalMarkedDirection :
    TangentSpace 𝓘(ℂ, Fin 5 → ℂ) enriquesNormalMarkedPoint :=
  Projectivization.mfderivMk enriquesNormalMarkedVector (Pi.single 0 1)

/-- The marked point belongs to the native Enriques zero set. -/
theorem enriquesNormalMarkedPoint_mem : enriquesNormalMarkedPoint ∈ enriquesZeroSet := by
  rw [enriquesNormalMarkedPoint, mk_mem_enriquesZeroSet_iff]
  exact eval_enriquesQuadric_enriquesNormalMarkedVector

/-- In the ratio chart with denominator the fourth homogeneous coordinate, the three rows of
the projective differential at the marked point all have value `2i`. -/
theorem enriquesNormalMarked_chart_three (l : Fin 3) :
    twistTransition 2
        ((twistSumCore (𝕜 := ℂ) (n := 5) fun l ↦ (enriquesNormalDegrees l : ℤ)).indexAt
          (Projectivization.mk ℂ enriquesNormalMarkedVector enriquesNormalMarkedVector_ne_zero))
        (3 : Fin 6)
          (Projectivization.mk ℂ enriquesNormalMarkedVector enriquesNormalMarkedVector_ne_zero) *
      projectiveDifferential enriquesNormalDegrees enriquesQuadric
          (Projectivization.mk ℂ enriquesNormalMarkedVector enriquesNormalMarkedVector_ne_zero)
        (Projectivization.mfderivMk enriquesNormalMarkedVector (Pi.single 0 1)) l =
          2 * Complex.I := by
  simpa [enriquesNormalDegrees,
    TauCeti.jacobiMatrixAt_apply, Matrix.mulVec, dotProduct, eval_pderiv_enriquesQuadric,
    enriquesNormalMarkedVector, Pi.single_apply] using
    (twistTransition_mul_projectiveDifferential_mfderivMk
      (d := enriquesNormalDegrees) (p := enriquesQuadric)
      isHomogeneous_enriquesQuadric_normalDegrees
      enriquesNormalMarkedVector_ne_zero
      eval_enriquesQuadric_enriquesNormalMarkedVector (3 : Fin 6) (Pi.single 0 1) l)

/-- In the ratio chart with denominator the first homogeneous coordinate, the same three rows
have value `-2i`. -/
theorem enriquesNormalMarked_chart_zero (l : Fin 3) :
    twistTransition 2
        ((twistSumCore (𝕜 := ℂ) (n := 5) fun l ↦ (enriquesNormalDegrees l : ℤ)).indexAt
          (Projectivization.mk ℂ enriquesNormalMarkedVector enriquesNormalMarkedVector_ne_zero))
        (0 : Fin 6)
          (Projectivization.mk ℂ enriquesNormalMarkedVector enriquesNormalMarkedVector_ne_zero) *
      projectiveDifferential enriquesNormalDegrees enriquesQuadric
          (Projectivization.mk ℂ enriquesNormalMarkedVector enriquesNormalMarkedVector_ne_zero)
        (Projectivization.mfderivMk enriquesNormalMarkedVector (Pi.single 0 1)) l =
          -(2 * Complex.I) := by
  simpa [enriquesNormalDegrees,
    TauCeti.jacobiMatrixAt_apply, Matrix.mulVec, dotProduct, eval_pderiv_enriquesQuadric,
    enriquesNormalMarkedVector, Pi.single_apply, Complex.I_sq, div_neg] using
    (twistTransition_mul_projectiveDifferential_mfderivMk
      (d := enriquesNormalDegrees) (p := enriquesQuadric)
      isHomogeneous_enriquesQuadric_normalDegrees
      enriquesNormalMarkedVector_ne_zero
      eval_enriquesQuadric_enriquesNormalMarkedVector (0 : Fin 6) (Pi.single 0 1) l)

/-- The overlap between the two marked frames is the degree-two transition factor `-1`. -/
theorem enriquesNormalMarked_weight_two_transition :
    twistTransition 2 (3 : Fin 6) (0 : Fin 6) enriquesNormalMarkedPoint = -1 := by
  rw [enriquesNormalMarkedPoint, twistTransition_mk]
  norm_num [enriquesNormalMarkedVector, Complex.I_sq]

/-- The native Enriques zero set, written in the relatively open form consumed by the
projective complete-intersection atlas. -/
theorem enriquesZeroSet_eq_zeroLocus_inter_univ :
    enriquesZeroSet = complexProjectiveZeroLocus enriquesQuadric ∩ Set.univ := by
  simp only [enriquesZeroSet_eq, inter_univ]

/-- The cone Jacobian has full rank at every point of the native Enriques zero set. -/
theorem enriquesZeroSet_jacobiMatrix_surjective (L : ℙ ℂ (Fin 6 → ℂ))
    (hL : L ∈ enriquesZeroSet) : Function.Surjective
      (jacobiMatrixAt enriquesQuadric L.rep).mulVec :=
  mulVec_surjective_jacobiMatrixAt_rep_of_mem_enriquesZeroSet hL

/-- **The analytic normal bundle of the Enriques three-quadric intersection.**  This is the
intrinsic normal bundle of the native `enriquesZeroSet`, analytically and fibrewise complex
linearly identified with the ordered restriction `𝒪(2) ⊕ 𝒪(2) ⊕ 𝒪(2)`. -/
noncomputable def enriquesNormalBundleDiffeomorph :=
  complexProjectiveZeroLocusNormalBundleDiffeomorph
    (d := enriquesNormalDegrees)
      isHomogeneous_enriquesQuadric_normalDegrees isOpen_univ
      enriquesZeroSet_eq_zeroLocus_inter_univ enriquesZeroSet_jacobiMatrix_surjective
      ⟨enriquesNormalMarkedPoint, enriquesNormalMarkedPoint_mem⟩

end TauCeti
