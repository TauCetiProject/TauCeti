/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Closure
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Topology.LimUnder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Affine changes of variables for bounded Hölder functions

Precomposition by an affine map sending the source open set into the target open set is a
bounded linear map on bounded `C^{k,α}` functions. If the linear part is invertible and the
inverse affine map also sends the target domain into the source domain, this is a continuous
linear equivalence, and the extensions to the closures agree under the same change of variables.
For a map that need not be invertible, they agree on the closure of the source domain if the
codomain is complete, the target domain is convex and the functions are `C^{k+1,α}`.
-/

public noncomputable section

open Filter Function Set TopologicalSpace
open scoped NNReal Topology

namespace TauCeti.CkHolderSpaceOn

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {α : ℝ≥0} {Ω : Opens E} {Ω' : Opens E'} (e : E' →L[ℝ] E) (c : E)

private def pullbackJet (j : ℕ) : (E [×j]→L[ℝ] F) →L[ℝ] (E' [×j]→L[ℝ] F) :=
  ContinuousMultilinearMap.compContinuousLinearMapL (F := F) (fun _ : Fin j ↦ (e : E' →L[ℝ] E))

variable (hmap : MapsTo (fun x ↦ c + e x) Ω' Ω)

include hmap in
private theorem iteratedFDeriv_affine (f : CkHolderSpaceOn k α Ω F) {j : ℕ}
    (hj : j ≤ k) (x : Ω') :
    _root_.iteratedFDeriv ℝ j (fun z ↦ f.extend (c + e z)) x =
      pullbackJet e j (_root_.iteratedFDeriv ℝ j f.extend (c + e x)) := by
  let g : E' →ᴬ[ℝ] E := ContinuousAffineMap.const ℝ E' c + e.toContinuousAffineMap
  have hf : ContDiffAt ℝ k f.extend (g x) :=
    f.contDiffOn_extend.contDiffAt (Ω.isOpen.mem_nhds (hmap x.property))
  simpa [g, Function.comp_def, pullbackJet, ContinuousAffineMap.add_contLinear,
    ContinuousAffineMap.const_contLinear, ContinuousLinearMap.toContinuousAffineMap_contLinear,
    ContinuousMultilinearMap.compContinuousLinearMapL_apply] using
    g.iteratedFDeriv_comp_right hf (by exact_mod_cast hj)

include hmap in
private theorem holderOnWith_affine (f : CkHolderSpaceOn k α Ω F) :
    HolderOnWith (‖pullbackJet (F := F) e k‖₊ *
      nnHolderNorm α (f.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F) *
      ‖e‖₊ ^ (α : ℝ)) α (_root_.iteratedFDeriv ℝ k fun z ↦ f.extend (c + e z)) Ω' := by
  have hl := (isometry_add_left c).lipschitzWith.comp e.lipschitzWith
  have H := (pullbackJet (F := F) e k).lipschitzWith.comp_holderOnWith
    (f.holderOnWith_iteratedFDeriv_extend.comp_lipschitzOnWith hl.lipschitzOnWith hmap)
  simpa only [one_mul, mul_assoc] using
    H.congr (fun x hx ↦ (iteratedFDeriv_affine e c hmap f le_rfl ⟨x, hx⟩).symm)

private def affineComp (f : CkHolderSpaceOn k α Ω F) : CkHolderSpaceOn k α Ω' F := by
  have hcontDiff : ContDiff ℝ k (fun x ↦ c + e x) := by fun_prop
  refine ofContDiffOn (fun x ↦ f.extend (c + e x))
    (f.contDiffOn_extend.comp hcontDiff.contDiffOn hmap)
    (fun j hj ↦ ?_) ?_
  · refine ⟨‖pullbackJet (F := F) e j‖ * ‖f‖, fun x ↦ ?_⟩
    rw [iteratedFDeriv_affine e c hmap f hj x]
    exact ((pullbackJet e j).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (f.norm_iteratedFDeriv_extend_le hj ⟨_, hmap x.property⟩) (norm_nonneg _))
  · exact (holderOnWith_affine e c hmap f).holderWith.memHolder

private theorem affineComp_apply (f : CkHolderSpaceOn k α Ω F) (x : Ω') :
    affineComp e c hmap f x = f ⟨c + e x, hmap x.property⟩ :=
  (ofContDiffOn_apply (Ω := Ω') (fun x ↦ f.extend (c + e x)) _ _ _ x).trans
    (f.extend_apply_of_mem (hmap x.property))

private theorem extend_apply_affine (f : CkHolderSpaceOn k α Ω F) (x : Ω') :
    f.extend (c + e x) = affineComp e c hmap f x :=
  (f.extend_apply_of_mem (hmap x.property)).trans (affineComp_apply e c hmap f x).symm

private def affineCompLinear : CkHolderSpaceOn k α Ω F →ₗ[ℝ] CkHolderSpaceOn k α Ω' F where
  toFun := affineComp e c hmap
  map_add' f g := ext fun x ↦ by simp [affineComp_apply, coe_add]
  map_smul' t f := ext fun x ↦ by simp [affineComp_apply, coe_smul]

private theorem iteratedFDeriv_affineComp (f : CkHolderSpaceOn k α Ω F)
    (i : Fin (k + 1)) (x : Ω') :
    (affineComp e c hmap f).iteratedFDeriv i x =
      pullbackJet e i (f.iteratedFDeriv i ⟨c + e x, hmap x.property⟩) := by
  rw [← (affineComp e c hmap f).iteratedFDeriv_eq
    (g := fun z ↦ f.extend (c + e z))
    (extend_apply_affine e c hmap f),
    iteratedFDeriv_affine e c hmap f (Nat.lt_succ_iff.1 i.isLt) x,
    f.iteratedFDeriv_extend i ⟨c + e x, hmap x.property⟩]

private theorem norm_affineComp_le (f : CkHolderSpaceOn k α Ω F) :
    ‖affineComp e c hmap f‖ ≤
      ((∑ i : Fin (k + 1), ‖e‖ ^ (i : ℕ)) + ‖e‖ ^ k * ‖e‖ ^ (α : ℝ)) * ‖f‖ := by
  have hjet (j : ℕ) : ‖pullbackJet (F := F) e j‖ ≤ ‖e‖ ^ j := by
    simpa [pullbackJet] using
      ContinuousMultilinearMap.norm_compContinuousLinearMapL_le F (fun _ : Fin j ↦ e)
  have hfield (i : Fin (k + 1)) (x : Ω') :
      ‖(affineComp e c hmap f).iteratedFDeriv i x‖ ≤ ‖e‖ ^ (i : ℕ) * ‖f‖ := by
    rw [iteratedFDeriv_affineComp]
    refine ((pullbackJet (F := F) e i).le_opNorm _).trans ?_
    apply mul_le_mul (hjet i) _ (norm_nonneg _) (by positivity)
    exact (BoundedContinuousFunction.norm_coe_le_norm (f.iteratedFDeriv i)
      ⟨c + e x, hmap x.property⟩).trans (f.norm_iteratedFDeriv_le i)
  have htop : HolderWith (‖pullbackJet (F := F) e k‖₊ * ‖f‖₊ * ‖e‖₊ ^ (α : ℝ)) α
      ((affineComp e c hmap f).iteratedFDeriv (Fin.last k) : Ω' → E' [×k]→L[ℝ] F) := by
    have hn : nnHolderNorm α (f.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F) ≤
        ‖f‖₊ := by exact_mod_cast f.nnHolderNorm_iteratedFDeriv_le
    have H := (holderOnWith_affine e c hmap f).mono_const
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn zero_le) zero_le)
    intro x y
    rw [← (affineComp e c hmap f).iteratedFDeriv_eq
      (g := fun z ↦ f.extend (c + e z)) (extend_apply_affine e c hmap f),
      ← (affineComp e c hmap f).iteratedFDeriv_eq
      (g := fun z ↦ f.extend (c + e z)) (extend_apply_affine e c hmap f)]
    exact H x x.property y y.property
  calc ‖affineComp e c hmap f‖
    _ ≤ ∑ i : Fin (k + 1), ‖e‖ ^ (i : ℕ) * ‖f‖ +
        ‖pullbackJet (F := F) e k‖ * ‖f‖ * ‖e‖ ^ (α : ℝ) := by
      simpa only [NNReal.coe_mul, coe_nnNorm, NNReal.coe_rpow] using
        norm_le_sum_add_of_norm_iteratedFDeriv_le_of_holderWith
          (fun _ ↦ by positivity) hfield htop
    _ ≤ ∑ i : Fin (k + 1), ‖e‖ ^ (i : ℕ) * ‖f‖ + ‖e‖ ^ k * ‖f‖ * ‖e‖ ^ (α : ℝ) := by
      gcongr
      exact hjet k
    _ = ((∑ i : Fin (k + 1), ‖e‖ ^ (i : ℕ)) + ‖e‖ ^ k * ‖e‖ ^ (α : ℝ)) * ‖f‖ := by
      rw [← Finset.sum_mul]
      ring

/-- Bounded linear pullback of a Hölder function by an affine map sending the source open set
into the target open set. -/
def compAffineL : CkHolderSpaceOn k α Ω F →L[ℝ] CkHolderSpaceOn k α Ω' F :=
  (affineCompLinear e c hmap).mkContinuous _ (norm_affineComp_le e c hmap)

private theorem compAffineL_apply_eq_affineComp (f : CkHolderSpaceOn k α Ω F) :
    compAffineL e c hmap f = affineComp e c hmap f :=
  LinearMap.mkContinuous_apply _ _ _ f

/-- Affine pullback evaluates at the image point in the target domain. -/
@[simp]
theorem compAffineL_apply (f : CkHolderSpaceOn k α Ω F) (x : Ω') :
    compAffineL e c hmap f x = f ⟨c + e x, hmap x.property⟩ := by
  rw [compAffineL_apply_eq_affineComp, affineComp_apply]

/-- The function underlying affine pullback is precomposition with the induced domain map. -/
@[simp]
theorem coe_compAffineL (f : CkHolderSpaceOn k α Ω F) :
    ⇑(compAffineL e c hmap f) = fun x : Ω' ↦ f ⟨c + e x, hmap x.property⟩ :=
  funext (compAffineL_apply e c hmap f)

/-- Each derivative field is pulled back in every argument by the linear part. -/
@[simp]
theorem iteratedFDeriv_compAffineL (f : CkHolderSpaceOn k α Ω F)
    (i : Fin (k + 1)) (x : Ω') :
    (compAffineL e c hmap f).iteratedFDeriv i x =
      (f.iteratedFDeriv i ⟨c + e x, hmap x.property⟩).compContinuousLinearMap (fun _ ↦ e) := by
  rw [compAffineL_apply_eq_affineComp, iteratedFDeriv_affineComp]
  simp only [pullbackJet, ContinuousMultilinearMap.compContinuousLinearMapL_apply]

/-- An explicit operator-norm bound, independent of the translation and the domains. -/
theorem norm_compAffineL_le :
    ‖compAffineL (k := k) (α := α) (F := F) e c hmap‖ ≤
      (∑ i : Fin (k + 1), ‖e‖ ^ (i : ℕ)) + ‖e‖ ^ k * ‖e‖ ^ (α : ℝ) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Pullback by the identity affine map fixes every bounded Hölder function. -/
@[simp]
theorem compAffineL_id
    (hmap : MapsTo (fun x : E ↦ (0 : E) + ContinuousLinearMap.id ℝ E x) Ω Ω)
    (f : CkHolderSpaceOn k α Ω F) : compAffineL (.id ℝ E) 0 hmap f = f := by
  apply ext
  intro x
  rw [compAffineL_apply]
  simp

/-- Successive affine pullbacks are pullback by the composite affine map. -/
@[simp]
theorem compAffineL_compAffineL {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {Ω'' : Opens E''} (e' : E'' →L[ℝ] E') (c' : E')
    (hmap' : MapsTo (fun x ↦ c' + e' x) Ω'' Ω') (f : CkHolderSpaceOn k α Ω F) :
    compAffineL e' c' hmap' (compAffineL e c hmap f) =
      compAffineL (e.comp e') (c + e c')
        ((hmap.comp hmap').congr (by intro x _; simp [add_assoc])) f := by
  ext x
  simp only [compAffineL_apply]
  simp only [ContinuousLinearMap.comp_apply, map_add, add_assoc]

/-- An invertible affine change of open domains induces a continuous linear equivalence of
bounded Hölder spaces. -/
def compAffineCLE (e : E' ≃L[ℝ] E) (c : E)
    (hmap : MapsTo (fun x ↦ c + e x) Ω' Ω)
    (hinv : MapsTo (fun y ↦ -e.symm c + e.symm y) Ω Ω') :
    CkHolderSpaceOn k α Ω F ≃L[ℝ] CkHolderSpaceOn k α Ω' F := by
  have hmapL : MapsTo (fun x ↦ c + (e : E' →L[ℝ] E) x) Ω' Ω := by
    simpa only [ContinuousLinearEquiv.coe_coe] using hmap
  have hinvL : MapsTo (fun y ↦ -e.symm c + (e.symm : E →L[ℝ] E') y) Ω Ω' := by
    simpa only [ContinuousLinearEquiv.coe_coe] using hinv
  refine ContinuousLinearEquiv.ofContinuousLinearMap (compAffineL (e : E' →L[ℝ] E) c hmapL)
    (compAffineL (e.symm : E →L[ℝ] E') (-e.symm c) hinvL) ?_ ?_ <;>
    apply ContinuousLinearMap.ext <;> intro f <;> apply ext <;> intro x <;>
    simp only [ContinuousLinearMap.comp_apply, compAffineL_apply]
  all_goals simp

/-- The continuous linear map underlying the affine equivalence is the forward pullback. -/
@[simp]
theorem toContinuousLinearMap_compAffineCLE (e : E' ≃L[ℝ] E) (c : E)
    (hmap : MapsTo (fun x ↦ c + e x) Ω' Ω)
    (hinv : MapsTo (fun y ↦ -e.symm c + e.symm y) Ω Ω') :
    (compAffineCLE (k := k) (α := α) (F := F) e c hmap hinv).toContinuousLinearMap =
      compAffineL (e : E' →L[ℝ] E) c
        (by simpa only [ContinuousLinearEquiv.coe_coe] using hmap) := by
  rw [compAffineCLE, ContinuousLinearEquiv.toContinuousLinearMap_ofContinuousLinearMap]

/-- The continuous linear map underlying the inverse equivalence is the inverse pullback. -/
@[simp]
theorem toContinuousLinearMap_compAffineCLE_symm (e : E' ≃L[ℝ] E) (c : E)
    (hmap : MapsTo (fun x ↦ c + e x) Ω' Ω)
    (hinv : MapsTo (fun y ↦ -e.symm c + e.symm y) Ω Ω') :
    (compAffineCLE (k := k) (α := α) (F := F) e c hmap hinv).symm.toContinuousLinearMap =
      compAffineL (e.symm : E →L[ℝ] E') (-e.symm c)
        (by simpa only [ContinuousLinearEquiv.coe_coe] using hinv) := by
  rw [compAffineCLE, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.toContinuousLinearMap_ofContinuousLinearMap]

/-- The affine equivalence acts by precomposition with the forward affine map. -/
@[simp]
theorem compAffineCLE_apply (e : E' ≃L[ℝ] E) (c : E)
    (hmap : MapsTo (fun x ↦ c + e x) Ω' Ω)
    (hinv : MapsTo (fun y ↦ -e.symm c + e.symm y) Ω Ω')
    (f : CkHolderSpaceOn k α Ω F) (x : Ω') :
    compAffineCLE e c hmap hinv f x = f ⟨c + e x, hmap x.property⟩ := by
  rw [← ContinuousLinearEquiv.coe_coe (compAffineCLE e c hmap hinv),
    toContinuousLinearMap_compAffineCLE, compAffineL_apply]
  simp only [ContinuousLinearEquiv.coe_coe]

/-- The inverse pullback acts by precomposition with the inverse affine map. -/
@[simp]
theorem compAffineCLE_symm_apply (e : E' ≃L[ℝ] E) (c : E)
    (hmap : MapsTo (fun x ↦ c + e x) Ω' Ω)
    (hinv : MapsTo (fun y ↦ -e.symm c + e.symm y) Ω Ω')
    (f : CkHolderSpaceOn k α Ω' F) (x : Ω) :
    (compAffineCLE e c hmap hinv).symm f x = f ⟨-e.symm c + e.symm x, hinv x.property⟩ := by
  rw [← ContinuousLinearEquiv.coe_coe (compAffineCLE e c hmap hinv).symm,
    toContinuousLinearMap_compAffineCLE_symm, compAffineL_apply]
  simp only [ContinuousLinearEquiv.coe_coe]

/-- The extensions to the closures transform by the same change of variables. This holds at every
point and needs neither convexity nor completeness, because the affine equivalence carries the
neighbourhoods of `x` within `Ω'` onto those of `c + e x` within `Ω`. -/
@[simp]
theorem closureExtend_compAffineCLE (e : E' ≃L[ℝ] E) (c : E)
    (hmap : MapsTo (fun x ↦ c + e x) Ω' Ω)
    (hinv : MapsTo (fun y ↦ -e.symm c + e.symm y) Ω Ω')
    (f : CkHolderSpaceOn k α Ω F) (x : E') :
    (compAffineCLE e c hmap hinv f).closureExtend x = f.closureExtend (c + e x) := by
  have himage : (fun y ↦ c + e y) '' (Ω' : Set E') = Ω :=
    hmap.image_subset.antisymm fun y hy ↦ ⟨_, hinv hy, by simp⟩
  have hemb : Topology.IsEmbedding fun y ↦ c + e y :=
    (Homeomorph.addLeft c).isEmbedding.comp e.toHomeomorph.isEmbedding
  simp only [closureExtend_def, extendFrom]
  rw [← himage, ← hemb.map_nhdsWithin_eq, ← limUnder_comp]
  refine limUnder_congr ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [(compAffineCLE e c hmap hinv f).extend_apply_of_mem hy, compAffineCLE_apply,
    Function.comp_apply, f.extend_apply_of_mem (hmap hy)]

variable [CompleteSpace F]

/-- The extension to the closure of an affine pullback is the pullback of the boundary values. -/
theorem closureExtend_compAffineL (hΩ : Convex ℝ (Ω : Set E))
    (f : CkHolderSpaceOn (k + 1) α Ω F) {x : E'} (hx : x ∈ closure (Ω' : Set E')) :
    (compAffineL e c hmap f).closureExtend x = f.closureExtend (c + e x) := by
  have hcont : Continuous fun y ↦ c + e y := continuous_const.add e.continuous
  refine closureExtend_eq_of_continuousWithinAt _ (g := fun y ↦ f.closureExtend (c + e y))
    (fun y ↦ ?_) hx ?_
  · rw [compAffineL_apply, ← closureExtend_apply f ⟨_, hmap y.property⟩]
  · exact ((f.continuousOn_closureExtend hΩ).comp hcont.continuousOn (hmap.closure hcont)
      x hx).mono subset_closure

end TauCeti.CkHolderSpaceOn
