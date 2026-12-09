/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.LinearAlgebra.Prod
public import TauCeti.LinearAlgebra.TotallyReal.Basic
public import TauCeti.LinearAlgebra.Complex.RealForm
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.LinearAlgebra.TotallyReal.Finrank
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Totally real subspaces of complex modules

This file gives elementary examples of totally real real subspaces of complex modules, among them
the real line `ℝ ⊆ ℂ` and coordinatewise real spans in `ι → ℂ` (two of which are complementary
exactly when they are pointwise independent), and develops the complex-linear algebra of maximal
totally real subspaces. A real basis of such a subspace is a complex basis of the ambient space.
Complex-linear automorphisms act transitively on these subspaces, and an endomorphism preserving one
has real determinant. An injective real-linear map onto a maximal totally real subspace exhibits the
ambient module as its complexification, and that subspace is exactly the fixed locus of a unique
conjugate-linear involution.

## Main declarations

* `TauCeti.isCompl_range_pi_smulRight_iff`: two coordinatewise real spans `τ ↦ (τ i • v i)ᵢ` and
  `τ ↦ (τ i • w i)ᵢ` in `ι → ℂ` are complementary exactly when each pair `v i`, `w i` is
  real-linearly independent.
* `TauCeti.isMaximalTotallyReal_span_one`: the real line `ℝ ⊆ ℂ` is maximal totally real.
* `Complex.mem_span_one_iff`, `Complex.mem_map_lsmul_I_span_one_iff`,
  `Complex.projection_span_one_apply`, `Complex.infDist_span_one`: the real line is `im = 0`, its
  image under `i` is `re = 0`, the projection onto it along the imaginary axis is the real part,
  and the distance to it is `|im|`.
* `TauCeti.IsTotallyReal.linearIndependent_complex`: real-linearly independent vectors of a
  totally real subspace are complex-linearly independent.
* `TauCeti.IsTotallyReal.rank_span_complex`, `TauCeti.IsTotallyReal.finrank_span_complex`: the
  complex span of a totally real subspace has complex dimension its real dimension.
* `TauCeti.IsMaximalTotallyReal.complexBasis`: a real basis of a maximal totally real subspace,
  as a complex basis of the ambient space.
* `TauCeti.IsMaximalTotallyReal.mem_iff_forall_conj_complexBasis_repr`: the subspace consists of
  the vectors whose coordinates in `complexBasis b` are real.
* `TauCeti.IsMaximalTotallyReal.det_eq_det_restrict`: a complex-linear map preserving a maximal
  totally real subspace has the same (real) determinant as its restriction.
* `TauCeti.IsMaximalTotallyReal.exists_linearEquiv_map_eq`: complex-linear automorphisms act
  transitively on maximal totally real subspaces.
* `TauCeti.IsMaximalTotallyReal.isMaximalTotallyReal_prod`: a direct sum of maximal totally real
  subspaces is maximal totally real in the product of the ambient complex modules.
* `TauCeti.IsMaximalTotallyReal.isMaximalTotallyReal_pi`: the same for the product of a family of
  maximal totally real subspaces.
* `LinearMap.isBaseChange_complex_of_isMaximalTotallyReal`: an injective real-linear map onto a
  maximal totally real subspace is a complexification.
* `LinearMap.conjugationOfMaximalTotallyReal`: the conjugate-linear involution whose fixed locus
  is exactly that subspace, with `LinearMap.conjugationOfMaximalTotallyReal_apply_self`,
  `LinearMap.conjugationOfMaximalTotallyReal_eq_self_iff`,
  `LinearMap.conjugationOfMaximalTotallyReal_unique`,
  `LinearMap.conjugationOfMaximalTotallyReal_congr_range` and
  `LinearMap.conjugationOfMaximalTotallyReal_natural`.
* `TauCeti.IsMaximalTotallyReal.conjugationEquiv`: the canonical conjugation of a maximal totally
  real subspace, as a conjugate-linear equivalence.
* `TauCeti.IsMaximalTotallyReal.projection_sum_smul`: the projection onto a maximal totally real
  subspace along its `i`-image takes real parts of complex coordinates in a real frame.
-/

public section

namespace TauCeti

open Module

variable {ι : Type*}

/-- **The real span of vectors, one in each coordinate, is totally real.** The image of the
real-linear map `τ ↦ (τ i • v i)ᵢ` from `ι → ℝ` to `ι → ℂ` meets its image under multiplication by
`i` only in `0`. -/
theorem isTotallyReal_range_pi_smulRight {v : ι → ℂ} :
    IsTotallyReal ((LinearMap.lsmul ℂ (ι → ℂ) Complex.I).restrictScalars ℝ)
      (LinearMap.range (LinearMap.pi fun i => (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).smulRight
        (v i))) := by
  rw [isTotallyReal_iff, Submodule.disjoint_def]
  rintro _ ⟨τ, rfl⟩ ⟨_, ⟨σ, rfl⟩, hσ⟩
  funext i
  have h := congrFun hσ i
  simp only [LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, LinearMap.pi_apply,
    LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.smul_apply, Complex.real_smul,
    smul_eq_mul] at h ⊢
  by_cases hi : v i = 0
  · simp [hi]
  · have h' : (σ i : ℂ) * Complex.I = τ i := mul_right_cancel₀ hi (by rw [← h]; ring)
    have hτ : τ i = 0 := by simpa using (congrArg Complex.re h').symm
    simp [hτ]

/-- **Two coordinatewise real spans are complementary exactly when they are pointwise
independent.** The images of the real-linear maps `τ ↦ (τ i • v i)ᵢ` and `τ ↦ (τ i • w i)ᵢ` from
`ι → ℝ` to `ι → ℂ` are complementary exactly when `v i` and `w i` are linearly independent over
`ℝ` for every `i`: coordinatewise, two real lines span the complex line exactly when they are
independent. -/
theorem isCompl_range_pi_smulRight_iff {v w : ι → ℂ} :
    IsCompl
        (LinearMap.range (LinearMap.pi fun i => (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).smulRight
          (v i)))
        (LinearMap.range (LinearMap.pi fun i => (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).smulRight
          (w i))) ↔
      ∀ i, LinearIndependent ℝ ![v i, w i] := by
  classical
  refine ⟨fun h i => ?_, fun h => ⟨?_, ?_⟩⟩
  · -- every complex number is the `i`-th coordinate of a sum of vectors of the two ranges
    refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun c _ => ?_)
      (by simp [Complex.finrank_real_complex])
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩ :=
      Submodule.mem_sup.1 ((codisjoint_iff.1 h.codisjoint).symm ▸ Submodule.mem_top :
        Pi.single i c ∈ _ ⊔ _)
    have hi := congrFun hab i
    simp only [Pi.add_apply, LinearMap.pi_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Pi.single_eq_same] at hi
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
    exact ⟨a i, b i, hi⟩
  · -- a common vector has coordinates `a i • v i = b i • w i`, which vanish by independence
    rw [Submodule.disjoint_def]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    funext i
    have hi := congrFun hb i
    simp only [LinearMap.pi_apply, LinearMap.smulRight_apply, LinearMap.proj_apply] at hi ⊢
    obtain ⟨ha, -⟩ := LinearIndependent.pair_iff.1 (h i) (a i) (-b i)
      (by rw [neg_smul, hi, add_neg_cancel])
    simp [ha]
  · -- independence makes each pair span `ℂ`, so every vector splits coordinatewise
    refine codisjoint_iff.2 (eq_top_iff.2 fun z _ => ?_)
    have hspan (i : ι) : ∃ a b : ℝ, a • v i + b • w i = z i := by
      have htop := (h i).span_eq_top_of_card_eq_finrank' (by simp [Complex.finrank_real_complex])
      rw [Matrix.range_cons_cons_empty] at htop
      exact Submodule.mem_span_pair.1 (htop ▸ Submodule.mem_top)
    choose a b hab using hspan
    exact Submodule.mem_sup.2 ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, funext fun i => by
      simpa only [Pi.add_apply, LinearMap.pi_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply] using hab i⟩

/-- The real line `ℝ ⊆ ℂ`, the real span of `1`, is a maximal totally real subspace of `ℂ`: every
complex number is uniquely `a + i b` with `a, b` real. -/
theorem isMaximalTotallyReal_span_one :
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ ℂ Complex.I).restrictScalars ℝ)
      (Submodule.span ℝ {(1 : ℂ)}) :=
  isMaximalTotallyReal_span_singleton (by ext; simp [← mul_assoc]) Complex.finrank_real_complex
    one_ne_zero

/-- A complex number lies on the real line `ℝ ∙ 1` exactly when its imaginary part vanishes. -/
@[simp]
theorem _root_.Complex.mem_span_one_iff {z : ℂ} : z ∈ Submodule.span ℝ {(1 : ℂ)} ↔ z.im = 0 := by
  rw [Submodule.mem_span_singleton]
  refine ⟨?_, fun h ↦ ⟨z.re, Complex.ext (by simp) (by simp [h])⟩⟩
  rintro ⟨a, rfl⟩
  simp

/-- The image of the real line `ℝ ∙ 1` under multiplication by `i` is the imaginary axis. -/
theorem _root_.Complex.mem_map_lsmul_I_span_one_iff {z : ℂ} :
    z ∈ (Submodule.span ℝ {(1 : ℂ)}).map ((LinearMap.lsmul ℂ ℂ Complex.I).restrictScalars ℝ) ↔
      z.re = 0 := by
  rw [Submodule.mem_map]
  refine ⟨?_, fun h ↦ ⟨z.im, Complex.mem_span_one_iff.2 (by simp),
    Complex.ext (by simp [h]) (by simp)⟩⟩
  rintro ⟨a, ha, rfl⟩
  simp [Complex.mem_span_one_iff.1 ha]

/-- The projection onto the real line `ℝ ∙ 1` along the imaginary axis is the real part. -/
theorem _root_.Complex.projection_span_one_apply (z : ℂ) :
    (Submodule.span ℝ {(1 : ℂ)}).projection _ TauCeti.isMaximalTotallyReal_span_one.isCompl z =
      z.re := by
  have hre : (z.re : ℂ) ∈ Submodule.span ℝ {(1 : ℂ)} := Complex.mem_span_one_iff.2 (by simp)
  have him : (z.im : ℂ) * Complex.I ∈
      (Submodule.span ℝ {(1 : ℂ)}).map ((LinearMap.lsmul ℂ ℂ Complex.I).restrictScalars ℝ) :=
    Complex.mem_map_lsmul_I_span_one_iff.2 (by simp)
  conv_lhs => rw [← Complex.re_add_im z]
  rw [map_add, Submodule.projection_apply_of_mem_left _ hre,
    (Submodule.projection_apply_eq_zero_iff _).2 him, add_zero]

/-- The distance from `z` to the real line `ℝ ∙ 1` is `|im z|`. -/
theorem _root_.Complex.infDist_span_one (z : ℂ) :
    Metric.infDist z (Submodule.span ℝ {(1 : ℂ)} : Set ℂ) = |z.im| := by
  have hre : (z.re : ℂ) ∈ (Submodule.span ℝ {(1 : ℂ)} : Set ℂ) :=
    Complex.mem_span_one_iff.2 (by simp)
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hre).trans_eq ?_)
    ((Metric.le_infDist ⟨_, hre⟩).2 fun y hy ↦ ?_)
  · have : z - z.re = z.im * Complex.I := Complex.ext (by simp) (by simp)
    rw [dist_eq_norm, this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  · have him : (z - y).im = z.im := by simp [Complex.mem_span_one_iff.1 hy]
    rw [dist_eq_norm, ← him]
    exact Complex.abs_im_le_norm _

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
  {L : Submodule ℝ E}

/-- Vectors of a totally real subspace of a complex module that are linearly independent over `ℝ`
are linearly independent over `ℂ`. -/
theorem IsTotallyReal.linearIndependent_complex
    (hL : IsTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L) {ι : Type*}
    {v : ι → E} (hv : LinearIndependent ℝ v) (hvL : ∀ i, v i ∈ L) : LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff'] at hv ⊢
  intro s g hsum i hi
  -- Split `∑ gⱼ vⱼ` into `a + i b` with `a, b ∈ L`; total reality forces `a = b = 0`.
  set a : E := ∑ j ∈ s, (g j).re • v j
  set b : E := ∑ j ∈ s, (g j).im • v j
  have hsplit : ∑ j ∈ s, g j • v j = a + Complex.I • b := by
    simp only [a, b, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul,
      ← add_smul, mul_comm]
    simp
  have hb : b ∈ L := L.sum_mem fun j _ => L.smul_mem _ (hvL j)
  have hab : a = -(Complex.I • b) := eq_neg_of_add_eq_zero_left (hsplit ▸ hsum)
  have ha0 : a = 0 := by
    refine Submodule.disjoint_def.1 hL.disjoint a (L.sum_mem fun j _ => L.smul_mem _ (hvL j)) ?_
    rw [hab]
    exact Submodule.neg_mem _ ⟨b, hb, rfl⟩
  have hb0 : b = 0 := by
    rw [ha0, zero_eq_neg, smul_eq_zero] at hab
    exact hab.resolve_left Complex.I_ne_zero
  exact Complex.ext (hv s _ ha0 i hi) (hv s _ hb0 i hi)

/-- The complex span of a totally real subspace `L` of a complex module has complex rank the real
rank of `L`: a real basis of `L` is a complex basis of its span. -/
theorem IsTotallyReal.rank_span_complex
    (hL : IsTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L) :
    Module.rank ℂ (Submodule.span ℂ (L : Set E)) = Module.rank ℝ L := by
  let b := Basis.ofVectorSpace ℝ L
  have hind : LinearIndependent ℂ ((↑) ∘ b : _ → E) :=
    hL.linearIndependent_complex (b.linearIndependent.map' L.subtype L.ker_subtype)
      fun i ↦ (b i).property
  have hspan : Submodule.span ℂ (L : Set E) = Submodule.span ℂ (Set.range ((↑) ∘ b : _ → E)) := by
    rw [← Submodule.span_span_of_tower ℝ ℂ (Set.range _), Set.range_comp, ← L.coe_subtype,
      Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  rw [hspan, rank_span hind, ← b.mk_eq_rank'',
    Cardinal.mk_range_eq _ (Subtype.val_injective.comp b.injective)]

/-- The complex span of a totally real subspace `L` of a complex module has complex dimension the
real dimension of `L`. -/
theorem IsTotallyReal.finrank_span_complex
    (hL : IsTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L) :
    finrank ℂ (Submodule.span ℂ (L : Set E)) = finrank ℝ L := by
  simp only [finrank, hL.rank_span_complex]

/-- An injective real-linear map onto a maximal totally real subspace exhibits the ambient
complex module as its complexification. Both real scalar structures are the given compatible
ones; finite-dimensionality and a choice of basis are unnecessary. -/
theorem _root_.LinearMap.isBaseChange_complex_of_isMaximalTotallyReal
    {W : Type*} [AddCommGroup W] [Module ℝ W] (f : W →ₗ[ℝ] E)
    (hf : Function.Injective f)
    (hmax : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) f.range) :
    IsBaseChange ℂ f := by
  rw [IsBaseChange.iff_liftBaseChange_bijective]
  constructor
  · rw [f.liftBaseChange_complex_injective_iff]
    intro x y hxy
    have hxJ : f x ∈ f.range.map ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) := by
      refine ⟨f (-y), ⟨-y, rfl⟩, ?_⟩
      simp only [map_neg, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply]
      exact (eq_neg_of_add_eq_zero_left hxy).symm
    have hx : f x = 0 := Submodule.disjoint_def.mp hmax.disjoint (f x) ⟨x, rfl⟩ hxJ
    have hy : f y = 0 := (smul_eq_zero.mp (by simpa only [hx, zero_add] using hxy)).resolve_left
      Complex.I_ne_zero
    exact ⟨hf (by simpa using hx), hf (by simpa using hy)⟩
  · intro v
    have hv : v ∈ f.range ⊔ f.range.map ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) := by
      rw [hmax.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨a, ⟨x, rfl⟩, b, ⟨u, ⟨y, rfl⟩, rfl⟩, hxy⟩ := Submodule.mem_sup.mp hv
    exact LinearMap.mem_range.mp (f.mem_range_liftBaseChange_complex_iff.mpr ⟨x, y, hxy⟩)

/-- The canonical conjugation whose real form is the image of the given maximal totally real
inclusion. It transports the existing tensor conjugation through the canonical base-change map. -/
noncomputable def _root_.LinearMap.conjugationOfMaximalTotallyReal
    {W : Type*} [AddCommGroup W] [Module ℝ W] (f : W →ₗ[ℝ] E)
    (hf : Function.Injective f)
    (hmax : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) f.range) :
    E →ₛₗ[starRingEnd ℂ] E :=
  (f.isBaseChange_complex_of_isMaximalTotallyReal hf hmax).equiv.conjugationOfComplexification

/-- The defining transport formula through the canonical complexification map. -/
theorem _root_.LinearMap.conjugationOfMaximalTotallyReal_apply
    {W : Type*} [AddCommGroup W] [Module ℝ W] (f : W →ₗ[ℝ] E)
    (hf : Function.Injective f)
    (hmax : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) f.range)
    (v : E) :
    f.conjugationOfMaximalTotallyReal hf hmax v =
      (f.isBaseChange_complex_of_isMaximalTotallyReal hf hmax).equiv
        (tmulConj W ((f.isBaseChange_complex_of_isMaximalTotallyReal hf hmax).equiv.symm v)) := by
  rw [LinearMap.conjugationOfMaximalTotallyReal, LinearEquiv.conjugationOfComplexification_apply]

/-- Applying the conjugation of a maximal real form twice gives back the input. -/
@[simp]
theorem _root_.LinearMap.conjugationOfMaximalTotallyReal_conjugationOfMaximalTotallyReal
    {W : Type*} [AddCommGroup W] [Module ℝ W] (f : W →ₗ[ℝ] E)
    (hf : Function.Injective f)
    (hmax : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) f.range)
    (v : E) :
    f.conjugationOfMaximalTotallyReal hf hmax
      (f.conjugationOfMaximalTotallyReal hf hmax v) = v := by
  rw [LinearMap.conjugationOfMaximalTotallyReal,
    LinearEquiv.conjugationOfComplexification_conjugationOfComplexification]

/-- Conjugation of a maximal real form is involutive. -/
theorem _root_.LinearMap.conjugationOfMaximalTotallyReal_involutive
    {W : Type*} [AddCommGroup W] [Module ℝ W] (f : W →ₗ[ℝ] E)
    (hf : Function.Injective f)
    (hmax : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) f.range) :
    Function.Involutive (f.conjugationOfMaximalTotallyReal hf hmax) :=
  f.conjugationOfMaximalTotallyReal_conjugationOfMaximalTotallyReal hf hmax

/-- The fixed vectors are exactly the image of the given real inclusion. -/
@[simp]
theorem _root_.LinearMap.conjugationOfMaximalTotallyReal_eq_self_iff
    {W : Type*} [AddCommGroup W] [Module ℝ W] (f : W →ₗ[ℝ] E)
    (hf : Function.Injective f)
    (hmax : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) f.range)
    (v : E) : f.conjugationOfMaximalTotallyReal hf hmax v = v ↔ v ∈ f.range := by
  rw [LinearMap.conjugationOfMaximalTotallyReal,
    LinearEquiv.conjugationOfComplexification_eq_self_iff]
  simp only [IsBaseChange.equiv_tmul, one_smul, LinearMap.mem_range]

/-- The conjugation fixes every vector of the given real inclusion. -/
@[simp]
theorem _root_.LinearMap.conjugationOfMaximalTotallyReal_apply_self
    {W : Type*} [AddCommGroup W] [Module ℝ W] (f : W →ₗ[ℝ] E)
    (hf : Function.Injective f)
    (hmax : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) f.range)
    (w : W) : f.conjugationOfMaximalTotallyReal hf hmax (f w) = f w :=
  (f.conjugationOfMaximalTotallyReal_eq_self_iff hf hmax (f w)).mpr ⟨w, rfl⟩

/-- Any conjugate-linear map fixing the given real inclusion is this conjugation. In particular
the construction is independent of frames or auxiliary complexification presentations. -/
theorem _root_.LinearMap.conjugationOfMaximalTotallyReal_unique
    {W : Type*} [AddCommGroup W] [Module ℝ W] (f : W →ₗ[ℝ] E)
    (hf : Function.Injective f)
    (hmax : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) f.range)
    (K : E →ₛₗ[starRingEnd ℂ] E) (hfix : ∀ w, K (f w) = f w) :
    K = f.conjugationOfMaximalTotallyReal hf hmax := by
  unfold LinearMap.conjugationOfMaximalTotallyReal
  apply LinearEquiv.conjugationOfComplexification_unique
  intro w
  simpa only [IsBaseChange.equiv_tmul, one_smul] using hfix w

/-- The conjugation depends only on the real range, even when two inclusions have different
source carriers. This is the independence of the presentation of the maximal real form. -/
theorem _root_.LinearMap.conjugationOfMaximalTotallyReal_congr_range
    {W W' : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']
    (f : W →ₗ[ℝ] E) (hf : Function.Injective f)
    (hmax : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) f.range)
    (g : W' →ₗ[ℝ] E) (hg : Function.Injective g)
    (hmax' : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) g.range)
    (hrange : f.range = g.range) :
    f.conjugationOfMaximalTotallyReal hf hmax = g.conjugationOfMaximalTotallyReal hg hmax' := by
  apply g.conjugationOfMaximalTotallyReal_unique hg hmax'
  intro w
  apply (f.conjugationOfMaximalTotallyReal_eq_self_iff hf hmax (g w)).mpr
  rw [hrange]
  exact ⟨w, rfl⟩

/-- A complex-linear map carrying one maximal real form into another intertwines their canonical
conjugations. The map `A` need not be invertible, and no map between the real carriers `W` and
`W'` is required. -/
theorem _root_.LinearMap.conjugationOfMaximalTotallyReal_natural
    {W W' E' : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']
    [AddCommGroup E'] [Module ℝ E'] [Module ℂ E'] [IsScalarTower ℝ ℂ E']
    (f : W →ₗ[ℝ] E) (hf : Function.Injective f)
    (hmax : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) f.range)
    (g : W' →ₗ[ℝ] E') (hg : Function.Injective g)
    (hmax' : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E' Complex.I).restrictScalars ℝ) g.range)
    (A : E →ₗ[ℂ] E') (hA : Set.MapsTo A (f.range : Set E) (g.range : Set E')) (v : E) :
    g.conjugationOfMaximalTotallyReal hg hmax' (A v) =
      A (f.conjugationOfMaximalTotallyReal hf hmax v) := by
  have h := (Function.Involutive.comp_eq_comp_iff_mapsTo_realPoints
    (f.conjugationOfMaximalTotallyReal_involutive hf hmax) A).mpr fun u hu ↦
      mem_realPoints.mpr ((g.conjugationOfMaximalTotallyReal_eq_self_iff hg hmax' _).mpr
        (hA ((f.conjugationOfMaximalTotallyReal_eq_self_iff hf hmax u).mp (mem_realPoints.mp hu))))
  simpa only [LinearMap.comp_apply] using LinearMap.congr_fun h v

namespace IsMaximalTotallyReal

variable (hL : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L)
include hL

/-- Conjugation fixing a maximal totally real subspace, as a conjugate-linear equivalence.
Its underlying map is the canonical conjugation of the subspace inclusion. -/
noncomputable def conjugationEquiv : E ≃ₗ⋆[ℂ] E :=
  LinearEquiv.ofInvolutive
    (L.subtype.conjugationOfMaximalTotallyReal L.subtype_injective hL.range_subtype)
    (L.subtype.conjugationOfMaximalTotallyReal_involutive L.subtype_injective hL.range_subtype)

@[simp]
theorem toLinearMap_conjugationEquiv :
    (hL.conjugationEquiv : E →ₗ⋆[ℂ] E) =
      L.subtype.conjugationOfMaximalTotallyReal L.subtype_injective hL.range_subtype :=
  (rfl)

@[simp]
theorem conjugationEquiv_apply (v : E) :
    hL.conjugationEquiv v =
      L.subtype.conjugationOfMaximalTotallyReal L.subtype_injective hL.range_subtype v :=
  (rfl)

@[simp]
theorem conjugationEquiv_symm : hL.conjugationEquiv.symm = hL.conjugationEquiv :=
  LinearEquiv.ext fun _ ↦ rfl

/-- The canonical conjugation fixes the vectors of the real subspace. -/
@[simp↓]
theorem conjugationEquiv_apply_of_mem {v : E} (hv : v ∈ L) : hL.conjugationEquiv v = v :=
  (L.subtype.conjugationOfMaximalTotallyReal_eq_self_iff L.subtype_injective hL.range_subtype v).2
    (by simpa using hv)

omit hL in
/-- The subspace conjugation is the canonical map obtained from any injective real presentation
of that subspace. -/
theorem toLinearMap_conjugationEquiv_range {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : W →ₗ[ℝ] E) (hf : Function.Injective f)
    (h : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) f.range) :
    (h.conjugationEquiv : E →ₗ⋆[ℂ] E) = f.conjugationOfMaximalTotallyReal hf h := by
  rw [toLinearMap_conjugationEquiv]
  exact f.range.subtype.conjugationOfMaximalTotallyReal_congr_range f.range.subtype_injective
    h.range_subtype f hf h (Submodule.range_subtype _)

/-- Vectors spanning a maximal totally real subspace over `ℝ` span the ambient complex module over
`ℂ`. -/
theorem span_complex_eq_top {ι : Type*} {v : ι → E} (hv : Submodule.span ℝ (Set.range v) = L) :
    Submodule.span ℂ (Set.range v) = ⊤ := by
  have hle : L ≤ (Submodule.span ℂ (Set.range v)).restrictScalars ℝ :=
    hv ▸ Submodule.span_le_restrictScalars ℝ ℂ _
  have hJle : L.map ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) ≤
      (Submodule.span ℂ (Set.range v)).restrictScalars ℝ := by
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem _ Complex.I (hle hx)
  rw [← Submodule.restrictScalars_eq_top_iff ℝ, eq_top_iff, ← hL.sup_eq_top]
  exact sup_le hle hJle

/-- A real basis of a maximal totally real subspace `L` of a complex module `E` is a complex basis
of `E`: `L` is a real form of `E`. -/
noncomputable def complexBasis {ι : Type*} (b : Basis ι ℝ L) : Basis ι ℂ E :=
  Basis.mk (v := L.subtype ∘ b)
    (hL.isTotallyReal.linearIndependent_complex
      (b.linearIndependent.map' L.subtype L.ker_subtype) fun i => (b i).property)
    (hL.span_complex_eq_top (by
      rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top])).ge

@[simp]
theorem complexBasis_apply {ι : Type*} (b : Basis ι ℝ L) (i : ι) :
    hL.complexBasis b i = b i :=
  Basis.mk_apply _ _ _

/-- The complex coordinates of a vector of `L` in `complexBasis b` are its real coordinates in
`b`. -/
@[simp]
theorem complexBasis_repr_coe {ι : Type*} (b : Basis ι ℝ L) (x : L) (i : ι) :
    (hL.complexBasis b).repr x i = b.repr x i := by
  have h : ((hL.complexBasis b).repr.toLinearMap.restrictScalars ℝ).comp L.subtype =
      (Finsupp.mapRange.linearMap Complex.ofRealAm.toLinearMap).comp b.repr.toLinearMap :=
    b.ext fun j => by
      have hj := (hL.complexBasis b).repr_self j
      rw [complexBasis_apply] at hj
      simp [hj]
  simpa using DFunLike.congr_fun (LinearMap.congr_fun h x) i

/-- A vector lies in `L` exactly when its complex coordinates in `complexBasis b` are real. -/
theorem mem_iff_forall_conj_complexBasis_repr {ι : Type*} (b : Basis ι ℝ L) {x : E} :
    x ∈ L ↔ ∀ i, starRingEnd ℂ ((hL.complexBasis b).repr x i) = (hL.complexBasis b).repr x i := by
  refine ⟨fun hx i => ?_, fun h => ?_⟩
  · lift x to L using hx
    simp
  · rw [← (hL.complexBasis b).linearCombination_repr x, Finsupp.linearCombination_apply]
    refine Submodule.finsuppSum_mem _ _ _ _ fun i _ => ?_
    simpa [← algebraMap_smul ℂ, Complex.conj_eq_iff_re.mp (h i)] using
      L.smul_mem ((hL.complexBasis b).repr x i).re (b i).property

/-- A complex-linear isomorphism maps maximal totally real subspaces to maximal totally real
subspaces. -/
theorem map_linearEquiv {F : Type*} [AddCommGroup F] [Module ℝ F] [Module ℂ F]
    [IsScalarTower ℝ ℂ F] (A : E ≃ₗ[ℂ] F) :
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ F Complex.I).restrictScalars ℝ)
      (L.map ((A : E →ₗ[ℂ] F).restrictScalars ℝ)) :=
  ((A.restrictScalars ℝ).isMaximalTotallyReal_map_iff
    (LinearMap.ext fun x => (A.map_smul Complex.I x).symm)).2 hL

omit hL in
/-- If a complex-linear automorphism carries `L` onto a maximal totally real subspace `L'`, then
`L` is maximal totally real. -/
theorem of_map_linearEquiv {L' : Submodule ℝ E}
    (hL' : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L')
    (A : E ≃ₗ[ℂ] E) (h : L' = L.map ((A : E →ₗ[ℂ] E).restrictScalars ℝ)) :
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L := by
  have h' : L'.map ((A.symm : E →ₗ[ℂ] E).restrictScalars ℝ) = L :=
    (Submodule.map_symm_eq_iff (A.restrictScalars ℝ)).2 h.symm
  simpa only [h'] using hL'.map_linearEquiv A.symm

/-- A maximal totally real subspace has real dimension equal to the complex dimension of the
ambient module. -/
theorem finrank_eq_finrank_complex : finrank ℝ L = finrank ℂ E := by
  rw [finrank_eq_nat_card_basis (Module.Free.chooseBasis ℝ L),
    finrank_eq_nat_card_basis (hL.complexBasis (Module.Free.chooseBasis ℝ L))]

/-- A complex-linear endomorphism `f` preserving a maximal totally real subspace `L` is the
complexification of its restriction to `L`, so its determinant is the (real) determinant of that
restriction. -/
theorem det_eq_det_restrict (f : E →ₗ[ℂ] E) (hf : ∀ x ∈ L, f x ∈ L) :
    LinearMap.det f = ((LinearMap.det ((f.restrictScalars ℝ).restrict hf) : ℝ) : ℂ) := by
  classical
  let b := Module.Free.chooseBasis ℝ L
  by_cases hfin : Finite (Module.Free.ChooseBasisIndex ℝ L)
  · have := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℝ L)
    rw [← LinearMap.det_toMatrix (hL.complexBasis b), ← LinearMap.det_toMatrix b]
    refine ((Complex.ofRealHom.map_det _).trans (congrArg Matrix.det ?_)).symm
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply, complexBasis_apply]
    exact (hL.complexBasis_repr_coe b ((f.restrictScalars ℝ).restrict hf (b j)) i).symm
  · have h1 : ¬ Module.Finite ℝ L := fun h => hfin (Module.Finite.finite_basis b)
    have h2 : ¬ Module.Finite ℂ E := fun h => hfin (Module.Finite.finite_basis (hL.complexBasis b))
    rw [LinearMap.det_eq_one_of_not_module_finite h2,
      LinearMap.det_eq_one_of_not_module_finite h1, Complex.ofReal_one]

/-- The complex-linear automorphisms of a complex module act transitively on its maximal totally
real subspaces; no finite-dimensionality is needed. -/
theorem exists_linearEquiv_map_eq {L' : Submodule ℝ E}
    (hL' : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L') :
    ∃ A : E ≃ₗ[ℂ] E, L.map ((A : E →ₗ[ℂ] E).restrictScalars ℝ) = L' := by
  -- real bases of the two subspaces are complex bases of `E`, so they are indexed by equivalent
  -- types, and the automorphism matching them carries one subspace onto the other
  let b := Basis.ofVectorSpace ℝ L
  let b' := Basis.ofVectorSpace ℝ L'
  let e := (hL.complexBasis b).indexEquiv (hL'.complexBasis b')
  obtain ⟨A, hA⟩ : ∃ A : E ≃ₗ[ℂ] E, ∀ i, A (b i) = b' (e i) :=
    ⟨(hL.complexBasis b).equiv (hL'.complexBasis b') e, fun i => by
      simpa using (hL.complexBasis b).equiv_apply i (hL'.complexBasis b') e⟩
  have hspan : Submodule.span ℝ (Set.range (L.subtype ∘ b)) = L := by
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  have hspan' : Submodule.span ℝ (Set.range (L'.subtype ∘ b')) = L' := by
    rw [Set.range_comp, Submodule.span_image, b'.span_eq, Submodule.map_subtype_top]
  refine ⟨A, ?_⟩
  rw [← hspan, Submodule.map_span, ← Set.range_comp, ← hspan', ← EquivLike.range_comp _ e]
  congr 2
  funext i
  exact hA i

end IsMaximalTotallyReal

namespace IsMaximalTotallyReal

variable {E' : Type*} [AddCommGroup E'] [Module ℝ E'] [Module ℂ E'] [IsScalarTower ℝ ℂ E']
  {M : Submodule ℝ E'}

/-- **A direct sum of maximal totally real subspaces is maximal totally real.** The coordinate
submodule `L.prod M` of a product of complex modules is maximal totally real for multiplication by
`i` whenever the two summands are. -/
theorem isMaximalTotallyReal_prod
    (hL : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L)
    (hM : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E' Complex.I).restrictScalars ℝ) M) :
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ (E × E') Complex.I).restrictScalars ℝ) (L.prod M) := by
  rw [LinearMap.lsmul_restrictScalars_prodMap Complex.I]
  exact hL.prod hM

/-- **A product of maximal totally real subspaces is maximal totally real.** The product
`Submodule.pi Set.univ L` of a family of maximal totally real subspaces `L i` of complex modules
`E i` is maximal totally real for multiplication by `i` on `∀ i, E i`. -/
theorem isMaximalTotallyReal_pi {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℝ (E i)] [∀ i, Module ℂ (E i)] [∀ i, IsScalarTower ℝ ℂ (E i)]
    {L : (i : ι) → Submodule ℝ (E i)}
    (hL : ∀ i, IsMaximalTotallyReal ((LinearMap.lsmul ℂ (E i) Complex.I).restrictScalars ℝ) (L i)) :
    IsMaximalTotallyReal ((LinearMap.lsmul ℂ (∀ i, E i) Complex.I).restrictScalars ℝ)
      (Submodule.pi Set.univ L) := by
  rw [LinearMap.lsmul_restrictScalars_piMap Complex.I]
  exact IsMaximalTotallyReal.pi hL

end IsMaximalTotallyReal

variable (E) in
/-- Multiplication by `i` on a complex module squares to `-1`. -/
theorem lsmul_I_comp_lsmul_I :
    (LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ ∘ₗ
        (LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ = -LinearMap.id := by
  ext v
  simp [smul_smul]

/-- The projection onto a maximal totally real subspace along its `i`-image takes the real part
of complex coordinates in a real frame of the subspace. -/
theorem IsMaximalTotallyReal.projection_sum_smul {ι : Type*} [Fintype ι]
    (hL : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L)
    {v : ι → E} (hv : ∀ i, v i ∈ L) (c : ι → ℂ) :
    L.projection _ hL.isCompl (∑ i, c i • v i) = ∑ i, (c i).re • v i := by
  have hsplit : ∑ i, c i • v i = ∑ i, (c i).re • v i +
      (LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ (∑ i, (c i).im • v i) := by
    simp only [map_sum, map_smul, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hr (r : ℝ) (y : E) : (r : ℂ) • y = r • y := by
      rw [← smul_one_smul ℂ r y, Complex.real_smul, mul_one]
    conv_lhs => rw [← Complex.re_add_im (c i)]
    rw [add_smul, mul_smul, hr, hr]
  rw [hsplit, map_add,
    hL.projection_map_of_mem (L.sum_mem fun i _ ↦ L.smul_mem _ (hv i)), add_zero,
    Submodule.projection_apply_of_mem_left hL.isCompl (L.sum_mem fun i _ ↦ L.smul_mem _ (hv i))]

end TauCeti
