/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Connected
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Constancy
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Weingarten
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Flat surfaces in punctured Euclidean three-space

A connected flat surface with a global unit normal lies in an affine plane. If its image is
closed in punctured Euclidean space, it fills the plane away from the puncture. This applies
in particular to immersions proper in the punctured space.

## References

* O. Chodosh, *Introduction to Minimal Surfaces*, §32.
-/

public section

open Bundle CovariantDerivative Function Manifold Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "J" => 𝓘(ℝ, ℝ³)
local notation "∇₀" => leviCivitaConnection J ℝ³

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ ℝ² H} [IsManifold I 2 M] {f ν : M → ℝ³}

private theorem mfderiv_unitNormal_eq_zero_of_secondFundamentalFormAt_eq_zero
    (hf : ContMDiff I J 2 f)
    (hinj : ∀ x, Injective (mfderiv I J f x))
    (hν : MDifferentiable I J ν) (hu : ∀ x, ‖ν x‖ = 1)
    (hn : ∀ x, (ν x : TangentSpace J (f x)) ∈ orthogonalNormalSpace I J f x)
    (hflat : ∀ x (v w : TangentSpace I x),
      immersionSecondFundamentalFormAt (I := I) ∇₀ f x v w = 0) (x : M) :
    mfderiv I J ν x = 0 := by
  let N (y : M) : TangentSpace J (f y) := ν y
  have hN : MDifferentiableAt I J (sectionCoord ℝ (F := ℝ³) f N (f x)) x := by
    rw [sectionCoord_model_space]
    exact hν x
  have hfd := hf.mdifferentiable (by norm_num) x
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := J) (M := ℝ³)
  ext1 v
  rw [zero_apply]
  let D : TangentSpace J (f x) := ∇₀.alongMap I f N x v
  have hD : D = mfderiv I J ν x v :=
    alongMap_leviCivitaConnection_model_space hfd (hν x) v
  have hDnormal : D ∈ orthogonalNormalSpace I J f x :=
    mem_orthogonalNormalSpace_iff.2 fun w ↦ by
      have hw := inner_alongMap_mfderiv_of_eventually_mem hcov (hf x) hN
        (Filter.Eventually.of_forall hn) v w
      rw [hflat, inner_zero_left, neg_zero] at hw
      simpa only [real_inner_comm, D] using hw
  have hnormals : orthogonalNormalSpace I J f x = ℝ ∙ N x :=
    eq_span_singleton_of_mem_of_finrank_eq_one
      (finrank_orthogonalNormalSpace_eq_one (hinj x) (by simp)) (hn x)
      (by change ν x ≠ 0; exact norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))
  have hlen : (fun y ↦ ⟪N y, N y⟫_ℝ) = fun _ ↦ 1 := by
    funext y
    rw [inner_tangentSpace_vectorSpace, real_inner_self_eq_norm_sq]
    change ‖ν y‖ ^ 2 = 1
    rw [hu, one_pow]
  have horth := hcov.mvfderiv_inner_alongMap hfd hN hN v
  rw [hlen, mvfderiv_const, zero_apply] at horth
  change 0 = ⟪D, N x⟫_ℝ + ⟪N x, D⟫_ℝ at horth
  rw [real_inner_comm D (N x)] at horth
  have hDorth : ⟪D, N x⟫_ℝ = 0 := by linarith
  rw [hnormals] at hDnormal
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hDnormal
  rw [← hc, real_inner_smul_left, congrFun hlen x, mul_one] at hDorth
  rw [← hD, ← hc, hDorth, zero_smul]
  rfl

private theorem sub_mem_orthogonal_of_mfderiv_normal_eq_zero [PreconnectedSpace M]
    (hf : MDifferentiable I J f) (hν : MDifferentiable I J ν)
    (hn : ∀ x, (ν x : TangentSpace J (f x)) ∈ orthogonalNormalSpace I J f x)
    (hflat : ∀ x, mfderiv I J ν x = 0) (p x : M) : f x - f p ∈ (ℝ ∙ ν p)ᗮ := by
  let L : ℝ³ →L[ℝ] ℝ := innerSL ℝ (ν p)
  have hg : MDifferentiable I 𝓘(ℝ) (L ∘ f) :=
    ((L.contMDiff (n := 2)).mdifferentiable (by norm_num)).comp hf
  have hzero (y : M) : mfderiv I 𝓘(ℝ) (L ∘ f) y = 0 := by
    apply mvfderiv_eq_zero_iff.mp
    ext1 v
    rw [L.mvfderiv_comp_apply (hf y), zero_apply]
    change ⟪ν p, mvfderiv I f y v⟫_ℝ = 0
    rw [hν.apply_eq_of_mfderiv_eq_zero hflat p y, real_inner_comm]
    have h := mem_orthogonalNormalSpace_iff.mp (hn y) v
    exact h
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, sub_eq_zero]
  exact hg.apply_eq_of_mfderiv_eq_zero hzero x p

private theorem isPreconnected_affine_plane_puncture (n : ℝ³) (hn : n ≠ 0) (b : ℝ³) :
    IsPreconnected {u : (ℝ ∙ n)ᗮ | b + (u : ℝ³) ≠ 0} := by
  by_cases h : ∃ u : (ℝ ∙ n)ᗮ, b + (u : ℝ³) = 0
  · obtain ⟨u, hu⟩ := h
    have hset : {v : (ℝ ∙ n)ᗮ | b + (v : ℝ³) ≠ 0} = {u}ᶜ := by
      ext v
      change (b + (v : ℝ³) ≠ 0) ↔ v ≠ u
      rw [← hu]
      exact (add_right_injective b).ne_iff.trans Subtype.val_injective.ne_iff
    have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨by simp⟩
    have hdim : finrank ℝ (ℝ ∙ n)ᗮ = 2 := Submodule.finrank_orthogonal_span_singleton hn
    have hrank : 1 < Module.rank ℝ (ℝ ∙ n)ᗮ := by
      rw [← Module.finrank_eq_rank, hdim]
      norm_num
    rw [hset]
    exact (isConnected_compl_singleton_of_one_lt_rank hrank u).isPreconnected
  · have hset : {v : (ℝ ∙ n)ᗮ | b + (v : ℝ³) ≠ 0} = univ := by
      ext v
      exact iff_true_intro fun hv ↦ h ⟨v, hv⟩
    rw [hset]
    exact isPreconnected_univ

private theorem isOpen_range_plane_coordinates [I.Boundaryless]
    {K : Submodule ℝ ℝ³} {g : M → K} {b : ℝ³}
    (hg : ContMDiff I 𝓘(ℝ, K) 2 g) (hcoe : ∀ x, (g x : ℝ³) = f x - b)
    (hinjF : ∀ x, Injective (mfderiv I J f x))
    (hdim : finrank ℝ ℝ² = finrank ℝ K) : IsOpen (range g) := by
  have hinj (x : M) : Injective (mfderiv I 𝓘(ℝ, K) g x) := by
    have hcomp : K.subtypeL ∘ g = fun x ↦ f x - b := funext hcoe
    intro v w hvw
    apply hinjF x
    apply (NormedSpace.fromTangentSpace (f x)).injective
    have h (u : TangentSpace I x) :
        K.subtypeL (mvfderiv I g x u) = mvfderiv I f x u := by
      rw [← K.subtypeL.mvfderiv_comp_apply ((hg x).mdifferentiableAt (by simp)), hcomp,
        mvfderiv_sub_const]
    exact (h v).symm.trans
      ((congrArg (fun z ↦ K.subtypeL (NormedSpace.fromTangentSpace (g x) z)) hvw).trans (h w))
  have hlocal : IsLocalDiffeomorph I 𝓘(ℝ, K) 2 g := fun x ↦
    isLocalDiffeomorphAt_of_injective_mfderiv hg.contMDiffOn isOpen_univ (mem_univ x)
      BoundarylessManifold.isInteriorPoint (by norm_num) (hinj x) hdim
  exact hlocal.isLocalHomeomorph.isOpenMap.isOpen_range

omit [TopologicalSpace M] in
private theorem preimage_range_in_plane_coordinates {K : Submodule ℝ ℝ³}
    {g : M → K} (p : M) (hcoe : ∀ x, (g x : ℝ³) = f x - f p)
    (hpuncture : ∀ x, f x ∈ ({0}ᶜ : Set ℝ³)) :
    (fun v : {v : K | f p + (v : ℝ³) ≠ 0} ↦
      (⟨f p + (v.val : ℝ³), v.property⟩ : ({0}ᶜ : Set ℝ³))) ⁻¹'
        range (codRestrict f _ hpuncture) = Subtype.val ⁻¹' range g := by
  ext v
  change (∃ x : M, codRestrict f _ hpuncture x = ⟨f p + (v.val : ℝ³), v.property⟩) ↔
    ∃ x : M, g x = v.val
  constructor
  · rintro ⟨x, hx⟩
    have hh := congrArg Subtype.val hx
    change f x = f p + (v.val : ℝ³) at hh
    refine ⟨x, Subtype.ext ?_⟩
    rw [hcoe, hh, add_sub_cancel_left]
  · rintro ⟨x, hx⟩
    refine ⟨x, Subtype.ext ?_⟩
    change f x = f p + (v.val : ℝ³)
    rw [← hx, hcoe, add_sub_cancel]

private theorem range_eq_punctured_affinePlane_of_sub_mem [I.Boundaryless]
    (hf : ContMDiff I J 2 f) (hinjF : ∀ x, Injective (mfderiv I J f x))
    {n : ℝ³} (hn : n ≠ 0) (p : M) (hK : ∀ x, f x - f p ∈ (ℝ ∙ n)ᗮ)
    (hpuncture : ∀ x, f x ∈ ({0}ᶜ : Set ℝ³))
    (hclosed : IsClosed (range (Set.codRestrict f _ hpuncture))) :
    range f = {y : ℝ³ | y ≠ 0 ∧ y - f p ∈ (ℝ ∙ n)ᗮ} := by
  let K : Submodule ℝ ℝ³ := (ℝ ∙ n)ᗮ
  have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨by simp⟩
  let g : M → K := fun x ↦ K.orthogonalProjectionOnto (f x - f p)
  have hcoe (x : M) : (g x : ℝ³) = f x - f p := by
    exact congrArg Subtype.val
      (K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨f x - f p, hK x⟩)
  have hg : ContMDiff I 𝓘(ℝ, K) 2 g :=
    K.orthogonalProjectionOnto.contMDiff.comp (hf.sub contMDiff_const)
  have hdim : finrank ℝ ℝ² = finrank ℝ K := by
    rw [finrank_euclideanSpace_fin]
    exact (Submodule.finrank_orthogonal_span_singleton hn : finrank ℝ K = 2).symm
  have hopen := isOpen_range_plane_coordinates hg hcoe hinjF hdim
  let U : Set K := {v | f p + (v : ℝ³) ≠ 0}
  let toAmbient : U → ({0}ᶜ : Set ℝ³) := fun v ↦ ⟨f p + (v.val : ℝ³), v.property⟩
  have hcont : Continuous toAmbient := by
    exact (continuous_const.add (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  let f₀ := Set.codRestrict f ({0}ᶜ : Set ℝ³) hpuncture
  have heq : toAmbient ⁻¹' range f₀ = Subtype.val ⁻¹' range g :=
    preimage_range_in_plane_coordinates p hcoe hpuncture
  have : PreconnectedSpace U :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_affine_plane_puncture n hn (f p))
  have hclopen : IsClopen (Subtype.val ⁻¹' range g : Set U) :=
    ⟨heq ▸ hclosed.preimage hcont, hopen.preimage continuous_subtypeVal⟩
  have hnonempty : (Subtype.val ⁻¹' range g : Set U).Nonempty := by
    have hp : g p ∈ U := by
      change f p + (g p : ℝ³) ≠ 0
      rw [hcoe, add_sub_cancel]
      exact hpuncture p
    exact ⟨⟨g p, hp⟩, mem_range_self p⟩
  have hall := (isClopen_iff.mp hclopen).resolve_left hnonempty.ne_empty
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨hpuncture x, hK x⟩
  · rintro ⟨hy, hyK⟩
    let v : K := ⟨y - f p, hyK⟩
    have hv : v ∈ U := by
      change f p + (y - f p) ≠ 0
      rwa [add_sub_cancel]
    obtain ⟨x, hx⟩ : (⟨v, hv⟩ : U) ∈ (Subtype.val ⁻¹' range g : Set U) :=
      hall ▸ mem_univ _
    refine ⟨x, ?_⟩
    have hh := congrArg Subtype.val hx
    rw [hcoe] at hh
    exact sub_left_inj.mp hh

/-- A connected boundaryless flat surface with a global unit normal and closed image in punctured
Euclidean three-space fills its affine tangent plane away from the puncture. -/
theorem range_eq_punctured_affinePlane_of_secondFundamentalFormAt_eq_zero
    [I.Boundaryless] [PreconnectedSpace M]
    (hf : ContMDiff I J 2 f) (hinj : ∀ x, Injective (mfderiv I J f x))
    (hν : MDifferentiable I J ν) (hu : ∀ x, ‖ν x‖ = 1)
    (hn : ∀ x, (ν x : TangentSpace J (f x)) ∈ orthogonalNormalSpace I J f x)
    (hflat : ∀ x (v w : TangentSpace I x),
      immersionSecondFundamentalFormAt (I := I) ∇₀ f x v w = 0) (p : M)
    (hpuncture : ∀ x, f x ∈ ({0}ᶜ : Set ℝ³))
    (hclosed : IsClosed (range (Set.codRestrict f _ hpuncture))) :
    range f = {y : ℝ³ | y ≠ 0 ∧ y - f p ∈ (ℝ ∙ ν p)ᗮ} := by
  have hn₀ : ν p ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hzero := mfderiv_unitNormal_eq_zero_of_secondFundamentalFormAt_eq_zero hf hinj hν hu hn hflat
  exact range_eq_punctured_affinePlane_of_sub_mem hf hinj hn₀ p
    (sub_mem_orthogonal_of_mfderiv_normal_eq_zero (hf.mdifferentiable (by norm_num)) hν hn hzero p)
    hpuncture hclosed

end TauCeti
