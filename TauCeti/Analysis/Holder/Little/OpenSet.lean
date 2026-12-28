/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Little.Basic
public import TauCeti.Analysis.Holder.OpenSet.Comp.Left
public import TauCeti.Analysis.Holder.OpenSet.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Holder.Jet.Bounds

/-!
# Little Hölder spaces on an open set

For an open set `Ω` of a real normed space, the little Hölder space `h^{k,α}(Ω)` is the subspace
`TauCeti.CkHolderSpaceOn.littleHolder` of the Hölder space `C^{k,α}(Ω, F)` of
`TauCeti.CkHolderSpaceOn` whose `k`-th derivative field has `α`-Hölder difference quotients
tending to zero at small scales (`TauCeti.MemLittleHolder`). It is the preimage of the little
Hölder space `TauCeti.HolderSpace.littleHolder` of derivative fields on `Ω` under the `k`-th
derivative map, so it is closed, and a Banach space when `F` is complete. This is the open-set
version of `TauCeti.CkHolderSpace.littleHolder`.

An element whose `k`-th derivative field is Hölder of an exponent larger than `α` lies in
`h^{k,α}(Ω)` (`TauCeti.CkHolderSpaceOn.mem_littleHolder_of_memHolder`). On a convex open set and
for `α < 1`, so does an element agreeing with a function that is `C^{k+1}` on `Ω` with bounded
`(k+1)`-th derivative, since its `k`-th derivative is Lipschitz
(`TauCeti.CkHolderSpaceOn.mem_littleHolder_of_contDiffOn_succ`); in particular multiplication by a
coefficient with bounded derivatives through order `k + 1` maps `C^{k+1,α}(Ω)` into `h^{k,α}(Ω)`
(`TauCeti.CkHolderSpaceOn.mem_littleHolder_of_apply_eq_clm_apply`).

The little Hölder spaces are compatible with the operations on `C^{k,α}(Ω)`: restriction to a
smaller open set preserves them (`TauCeti.CkHolderSpaceOn.restrictL_mem_littleHolder`), as does
postcomposition with a continuous linear map of the values
(`ContinuousLinearMap.compLeftL_mem_littleHolder`), and the derivative `Df` of
`f ∈ C^{k+1,α}(Ω)` lies in `h^{k,α}(Ω)` exactly when `f` lies in `h^{k+1,α}(Ω)`
(`TauCeti.CkHolderSpaceOn.fderivL_mem_littleHolder_iff`), because the top derivative field of `Df`
is that of `f` with its last variable separated.

## Main declarations

* `TauCeti.CkHolderSpaceOn.littleHolder k α Ω F`: the little Hölder space `h^{k,α}(Ω)`.
* `TauCeti.CkHolderSpaceOn.mem_littleHolder_zero_iff`: `h^{0,α}(Ω)` consists of the little
  `α`-Hölder elements of `C^{0,α}(Ω)`.
* `TauCeti.CkHolderSpaceOn.isClosed_littleHolder`: it is closed in the `C^{k,α}(Ω)` norm.
* `TauCeti.CkHolderSpaceOn.mem_littleHolder_of_memHolder`: a `k`-th derivative field that is
  Hölder of a larger exponent is little `α`-Hölder.
* `TauCeti.CkHolderSpaceOn.mem_littleHolder_of_contDiffOn_succ`: on a convex open set, a map that
  is `C^{k+1}` with bounded `(k+1)`-th derivative is little `α`-Hölder for `α < 1`.
* `TauCeti.CkHolderSpaceOn.mem_littleHolder_of_apply_eq_clm_apply`: on a convex open set, a
  coefficient with bounded derivatives through order `k + 1` applied to an element of
  `C^{k+1,α}(Ω)` gives an element of `h^{k,α}(Ω)`.
* `TauCeti.CkHolderSpaceOn.restrictL_mem_littleHolder`: restriction maps `h^{k,α}(Ω)` into
  `h^{k,α}(Ω')` for `Ω' ⊆ Ω`.
* `ContinuousLinearMap.compLeftL_mem_littleHolder`: postcomposition with a continuous linear
  map preserves `h^{k,α}(Ω)`.
* `TauCeti.CkHolderSpaceOn.fderivL_mem_littleHolder_iff`: `Df ∈ h^{k,α}(Ω)` if and only if
  `f ∈ h^{k+1,α}(Ω)`.
* `TauCeti.CkHolderSpace.restrictOnL_mem_littleHolder`: restriction maps `h^{k,α}(E)` into
  `h^{k,α}(Ω)`.

## References

* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser
  (1995), Chapter 0.
-/

public section

noncomputable section

open TopologicalSpace
open scoped NNReal

namespace TauCeti

namespace CkHolderSpaceOn

variable (k : ℕ) (α : ℝ≥0) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (Ω : Opens E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **little Hölder space** `h^{k,α}(Ω)`: the elements of `C^{k,α}(Ω, F)` whose `k`-th
derivative field has `α`-Hölder difference quotients tending to zero at small scales. It is the
preimage of the little Hölder space `HolderSpace.littleHolder` of derivative fields on `Ω` under
the `k`-th derivative map `CkHolderSpaceOn.iteratedFDerivHolderL`. -/
def littleHolder : Submodule ℝ (CkHolderSpaceOn k α Ω F) :=
  (HolderSpace.littleHolder α Ω (E [×k]→L[ℝ] F)).comap
    (iteratedFDerivHolderL : CkHolderSpaceOn k α Ω F →L[ℝ] _).toLinearMap

variable {k α Ω F}

/-- An element of `C^{k,α}(Ω)` lies in `h^{k,α}(Ω)` exactly when its `k`-th derivative field is
little `α`-Hölder on `Ω`. -/
@[simp]
theorem mem_littleHolder_iff {f : CkHolderSpaceOn k α Ω F} :
    f ∈ littleHolder k α Ω F ↔
      MemLittleHolder α (f.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F) := by
  rw [littleHolder, Submodule.mem_comap, ContinuousLinearMap.coe_coe, iteratedFDerivHolderL_apply,
    HolderSpace.mem_littleHolder_iff, coe_iteratedFDerivHolder]

/-- An element of `C^{0,α}(Ω)` lies in `h^{0,α}(Ω)` exactly when it is little `α`-Hölder on `Ω`. -/
theorem mem_littleHolder_zero_iff {f : CkHolderSpaceOn 0 α Ω F} :
    f ∈ littleHolder 0 α Ω F ↔ MemLittleHolder α (f : Ω → F) := by
  have h (x y : Ω) : dist (f.iteratedFDeriv (Fin.last 0) x) (f.iteratedFDeriv (Fin.last 0) y) =
      dist (f x) (f y) := by
    rw [← f.iteratedFDeriv_extend, ← f.iteratedFDeriv_extend, ← f.extend_apply, ← f.extend_apply]
    simp only [Fin.val_last, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      LinearIsometryEquiv.dist_map]
  simp only [mem_littleHolder_iff, memLittleHolder_iff, h]

/-- **The little Hölder space `h^{k,α}(Ω)` is closed** in the `C^{k,α}(Ω)` norm. -/
theorem isClosed_littleHolder :
    IsClosed (littleHolder k α Ω F : Set (CkHolderSpaceOn k α Ω F)) := by
  rw [littleHolder, Submodule.comap_coe, ContinuousLinearMap.coe_coe]
  exact HolderSpace.isClosed_littleHolder.preimage iteratedFDerivHolderL.continuous

/-- The little Hölder space `h^{k,α}(Ω)` of a complete space is a Banach space. -/
instance instCompleteSpaceLittleHolder [CompleteSpace F] : CompleteSpace (littleHolder k α Ω F) :=
  isClosed_littleHolder.completeSpace_coe

/-- An element of `C^{k,α}(Ω)` whose `k`-th derivative field is Hölder of an exponent `β > α` on
`Ω` lies in `h^{k,α}(Ω)`. -/
theorem mem_littleHolder_of_memHolder {β : ℝ≥0} (hαβ : α < β) {f : CkHolderSpaceOn k α Ω F}
    (hf : MemHolder β (f.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F)) :
    f ∈ littleHolder k α Ω F :=
  mem_littleHolder_iff.2 (hf.holderWith.memLittleHolder hαβ)

/-- On a convex open set and for `α < 1`, an element of `C^{k,α}(Ω)` agreeing on `Ω` with a
function that is `C^{k+1}` on `Ω` with bounded `(k+1)`-th derivative lies in `h^{k,α}(Ω)`, since
its `k`-th derivative is Lipschitz on `Ω`. This is the open-set version of
`TauCeti.CkHolderSpace.mem_littleHolder_of_contDiff_succ`. -/
theorem mem_littleHolder_of_contDiffOn_succ (hconv : Convex ℝ (Ω : Set E)) (hα : α < 1)
    {f : CkHolderSpaceOn k α Ω F} {g : E → F} (hg : ∀ x : Ω, g x = f x)
    (hgd : ContDiffOn ℝ (k + 1) g Ω) {C : ℝ}
    (hC : ∀ x ∈ Ω, ‖_root_.iteratedFDeriv ℝ (k + 1) g x‖ ≤ C) :
    f ∈ littleHolder k α Ω F := by
  have he : (f.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F) =
      (Ω : Set E).domRestrict (_root_.iteratedFDeriv ℝ k g) :=
    funext fun x ↦ (f.iteratedFDeriv_eq hg (Fin.last k) x).symm
  have hL := ContDiffOn.lipschitzOnWith_iteratedFDeriv (k := k + 1) (by exact_mod_cast hgd)
    Ω.isOpen hconv (lt_add_one k) fun x hx ↦ (hC x hx).trans (Real.le_coe_toNNReal C)
  rw [mem_littleHolder_iff, he]
  exact hL.to_restrict.memLittleHolder hα

/-- **Coefficients with bounded derivatives map `C^{k+1,α}` into `h^{k,α}`.** On a convex open set
and for `α < 1`, let `Z` be a field of continuous linear maps that is `C^{k+1}` on `Ω` with
derivatives of order at most `k + 1` bounded on `Ω`. For `f ∈ C^{k+1,α}(Ω, F)`, an element of
`C^{k,α}(Ω, G)` with values `Z x (f x)` lies in `h^{k,α}(Ω, G)`. -/
theorem mem_littleHolder_of_apply_eq_clm_apply (hconv : Convex ℝ (Ω : Set E)) (hα : α < 1)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {Z : E → F →L[ℝ] G}
    (hZ : ContDiffOn ℝ (k + 1) Z Ω) {B : ℝ}
    (hB : ∀ j ≤ k + 1, ∀ x ∈ Ω, ‖_root_.iteratedFDeriv ℝ j Z x‖ ≤ B)
    (f : CkHolderSpaceOn (k + 1) α Ω F) {P : CkHolderSpaceOn k α Ω G}
    (hP : ∀ x : Ω, P x = Z x (f x)) : P ∈ littleHolder k α Ω G := by
  refine mem_littleHolder_of_contDiffOn_succ hconv hα (g := fun x ↦ Z x (f.extend x))
    (fun x ↦ by rw [hP, f.extend_apply]) (hZ.clm_apply (by exact_mod_cast f.contDiffOn_extend))
    (C := ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℝ) * B * ‖f‖) fun x hx ↦ ?_
  rw [← iteratedFDerivWithin_of_isOpen _ Ω.isOpen hx]
  refine (norm_iteratedFDerivWithin_clm_apply hZ (by exact_mod_cast f.contDiffOn_extend)
    Ω.isOpen.uniqueDiffOn hx le_rfl).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj : j ≤ k + 1 := Finset.mem_range_succ_iff.1 hj
  rw [iteratedFDerivWithin_of_isOpen _ Ω.isOpen hx, iteratedFDerivWithin_of_isOpen _ Ω.isOpen hx]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) x hx)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hB j hj x hx) (Nat.cast_nonneg _))
    (f.norm_iteratedFDeriv_extend_le (Nat.sub_le _ _) ⟨x, hx⟩) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hB0)

/-- **Restriction preserves little Hölder continuity** on open sets: the restriction to an open
set `Ω' ⊆ Ω` of an element of `h^{k,α}(Ω)` lies in `h^{k,α}(Ω')`. -/
theorem restrictL_mem_littleHolder {Ω' : Opens E} (h : Ω' ≤ Ω) {f : CkHolderSpaceOn k α Ω F}
    (hf : f ∈ littleHolder k α Ω F) : restrictL h f ∈ littleHolder k α Ω' F := by
  rw [mem_littleHolder_iff] at hf ⊢
  have he : ((restrictL h f).iteratedFDeriv (Fin.last k) : Ω' → E [×k]→L[ℝ] F) =
      (f.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F) ∘
        fun x : Ω' ↦ (⟨x, h x.property⟩ : Ω) :=
    funext fun x ↦ iteratedFDeriv_restrictL h f (Fin.last k) x
  rw [he]
  exact hf.comp_lipschitzWith ((LipschitzWith.subtypeVal _).subtype_mk _)

/-- **Postcomposition preserves little Hölder continuity**: for a continuous linear map `g` of the
values, `g ∘ f` lies in `h^{k,α}(Ω, G)` whenever `f` lies in `h^{k,α}(Ω, F)`. -/
theorem _root_.ContinuousLinearMap.compLeftL_mem_littleHolder {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (g : F →L[ℝ] G) {f : CkHolderSpaceOn k α Ω F}
    (hf : f ∈ littleHolder k α Ω F) :
    compLeftL g f ∈ littleHolder k α Ω G := by
  rw [mem_littleHolder_iff] at hf ⊢
  have he : ((compLeftL g f).iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] G) =
      ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E) F G g ∘
        (f.iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F) :=
    funext fun x ↦ iteratedFDeriv_compLeftL g f (Fin.last k) x
  rw [he]
  exact (ContinuousLinearMap.lipschitzWith _).comp_memLittleHolder hf

/-- **The derivative detects little Hölder continuity.** For `f ∈ C^{k+1,α}(Ω)`, the derivative
`Df ∈ C^{k,α}(Ω)` lies in `h^{k,α}(Ω)` if and only if `f` lies in `h^{k+1,α}(Ω)`: the top
derivative field of `Df` is that of `f` with its last variable separated, through a linear
isometry. -/
theorem fderivL_mem_littleHolder_iff {f : CkHolderSpaceOn (k + 1) α Ω F} :
    fderivL k α Ω F f ∈ littleHolder k α Ω (E →L[ℝ] F) ↔ f ∈ littleHolder (k + 1) α Ω F := by
  set e := continuousMultilinearCurryRightEquiv' ℝ k E F
  -- `(Fin.last k).succ` is `Fin.last (k + 1)` by definition.
  have he : ((fderivL k α Ω F f).iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] (E →L[ℝ] F)) =
      e ∘ (f.iteratedFDeriv (Fin.last (k + 1)) : Ω → E [×k + 1]→L[ℝ] F) :=
    funext fun x ↦ iteratedFDeriv_fderivL f (Fin.last k) x
  rw [mem_littleHolder_iff, mem_littleHolder_iff, he]
  refine ⟨fun hf ↦ ?_, e.lipschitzWith.comp_memLittleHolder⟩
  simpa [← Function.comp_assoc] using e.symm.lipschitzWith.comp_memLittleHolder hf

end CkHolderSpaceOn

namespace CkHolderSpace

variable {k : ℕ} {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω : Opens E)

/-- **Restriction preserves little Hölder continuity**: the restriction to `Ω` of an element of
`h^{k,α}(E)` lies in `h^{k,α}(Ω)`. -/
theorem restrictOnL_mem_littleHolder {f : CkHolderSpace k α E F}
    (hf : f ∈ littleHolder k α E F) :
    restrictOnL Ω f ∈ CkHolderSpaceOn.littleHolder k α Ω F := by
  rw [mem_littleHolder_iff] at hf
  rw [CkHolderSpaceOn.mem_littleHolder_iff]
  have h : ((restrictOnL Ω f).iteratedFDeriv (Fin.last k) : Ω → E [×k]→L[ℝ] F) =
      _root_.iteratedFDeriv ℝ k f ∘ Subtype.val :=
    funext fun x ↦ iteratedFDeriv_restrictOnL Ω f (Fin.last k) x
  rw [h]
  exact hf.comp_lipschitzWith (LipschitzWith.subtypeVal _)

end CkHolderSpace

end TauCeti
