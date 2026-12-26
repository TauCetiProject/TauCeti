/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Basic
public import TauCeti.Algebra.Module.Submodule.Modification
public import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.RingTheory.LocalRing.CovBy
import TauCeti.Algebra.Module.Submodule.Pointwise

/-!
# Elementary modifications at a simple zero or pole

Let `g` be a generic isomorphism of vector bundles. Compare the source lattice `L` at a point
with the inverse image `T` of the target lattice. For a rational difference connection one
takes `g` to be its connection isomorphism.

* At a simple zero (`L ⋖ T`), reduce the map of lattices modulo a nonzero nonunit `t`.
  Its kernel is simple and the upper modification along this kernel is `T`.
  Any lift of a nonzero element of the kernel gives `T` by adjoining the lift divided by `t`.
* At a simple pole (`T ⋖ L`), first multiply the map by `t`. Its reduction has simple image
  and the lower modification along its kernel is `T`.

Both tests use the stalk subring of the function field. They do not require a DVR.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016** (2016).
-/

public section

open CategoryTheory AlgebraicGeometry Submodule LinearMap
open scoped Pointwise

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} [IsIntegral X] {E F : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E ≅ (genericFiber X).obj F) (x : X)
    (t : X.stalkSubring x)

private theorem modifiedLattice_comap :
    (F.localLattice x).comap (g.hom.hom.hom.restrictScalars (X.stalkSubring x)) =
      modifiedLattice g x := by
  ext v
  rw [mem_modifiedLattice_iff, mem_comap, restrictScalars_apply]

private theorem ker_lsmul_eq_bot (ht : t ≠ 0) :
    (LinearMap.lsmul (X.stalkSubring x) ((genericFiber X).obj E).obj t).ker = ⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  intro a b hab
  exact smul_right_injective ((genericFiber X).obj E).obj
    (show (t : X.functionField) ≠ 0 from fun e ↦ ht (Subtype.ext e)) hab

private theorem maximal_smul_mem {L T : Submodule (X.stalkSubring x)
    ((genericFiber X).obj E).obj} (hm : ¬IsUnit t) (h : L ⋖ T) {v} (hv : v ∈ T) :
    t • v ∈ L := by
  let : IsLocalRing (X.stalkSubring x) :=
    IsLocalRing.of_surjective' (X.stalkSubringEquiv x).toRingHom (X.stalkSubringEquiv x).surjective
  exact maximalIdeal_smul_le_of_covBy h
    (Submodule.smul_mem_smul (show t ∈ IsLocalRing.maximalIdeal (X.stalkSubring x) from hm) hv)

/-- At a simple zero, the map on local lattices modulo a nonzero nonunit has a simple
kernel. The upper modification along this kernel is the full inverse image lattice. -/
theorem upperModification_ker_of_covBy (ht : t ≠ 0) (hm : ¬IsUnit t)
    (h : E.localLattice x ⋖ modifiedLattice g x) :
    let f := g.hom.hom.hom.restrictScalars (X.stalkSubring x)
    let d := QuotSMulTop.map t (f.restrict (p := E.localLattice x) (q := F.localLattice x)
      (fun v hv ↦ show f v ∈ F.localLattice x from (mem_modifiedLattice_iff g x v).mp (h.le hv)))
    (E.localLattice x).upperModification t d.ker = modifiedLattice g x ∧
      IsSimpleModule (X.stalkSubring x) d.ker := by
  intro f d
  have he : (E.localLattice x).upperModification t d.ker = modifiedLattice g x := by
    unfold d f
    rw [upperModification_ker, modifiedLattice_comap]
    · rw [ker_lsmul_eq_bot x t ht]; exact bot_le
    · rw [modifiedLattice_comap]
      rintro _ ⟨v, hv, rfl⟩
      exact maximal_smul_mem x t hm h hv
  refine ⟨he, ?_⟩
  have hc : E.localLattice x ⋖ (E.localLattice x).upperModification t d.ker := he.symm ▸ h
  have hr : Function.Surjective (LinearMap.lsmul (X.stalkSubring x)
      ((genericFiber X).obj E).obj t) := by
    intro v
    exact ⟨(t : X.functionField)⁻¹ • v, smul_inv_smul₀
      (show (t : X.functionField) ≠ 0 from fun e ↦ ht (Subtype.ext e)) v⟩
  exact ((E.localLattice x).upperModificationQuotientEquiv t d.ker
    (by rw [ker_lsmul_eq_bot x t ht]; exact bot_le)
    (by rw [range_eq_top.mpr hr]; exact le_top)).isSimpleModule_iff.mp
      ((covBy_iff_quot_is_simple hc.le).mp hc)

/-- At a simple zero, any lift of a nonzero vector in the reduction kernel gives the
same enlarged lattice after division by the parameter. -/
theorem modifiedLattice_eq_sup_span_of_covBy (ht : t ≠ 0) (hm : ¬IsUnit t)
    (h : E.localLattice x ⋖ modifiedLattice g x) (v : E.localLattice x)
    (hv : (Submodule.Quotient.mk v : QuotSMulTop t (E.localLattice x)) ≠ 0) :
    let f := g.hom.hom.hom.restrictScalars (X.stalkSubring x)
    let d := QuotSMulTop.map t (f.restrict (p := E.localLattice x) (q := F.localLattice x)
      (fun v hv ↦ show f v ∈ F.localLattice x from (mem_modifiedLattice_iff g x v).mp (h.le hv)))
    Submodule.Quotient.mk v ∈ d.ker →
      modifiedLattice g x = E.localLattice x ⊔
        (X.stalkSubring x) ∙ ((t : X.functionField)⁻¹ • v.val) := by
  intro f d hk
  obtain ⟨he, hs⟩ := upperModification_ker_of_covBy g x t ht hm h
  have ha : IsAtom d.ker := isSimpleModule_iff_isAtom.mp hs
  have hd := (ha.le_iff.mp (span_le.mpr (Set.singleton_subset_iff.mpr hk))).resolve_left
    (mt span_singleton_eq_bot.mp hv)
  let w := (t : X.functionField)⁻¹ • v.val
  have hw : t • w = v.val := smul_inv_smul₀
    (show (t : X.functionField) ≠ 0 from fun e ↦ ht (Subtype.ext e)) v.val
  have hL : t • w ∈ E.localLattice x := hw.symm ▸ v.property
  have heq : (⟨t • w, hL⟩ : E.localLattice x) = v := Subtype.ext hw
  change (E.localLattice x).upperModification t d.ker = _ at he
  rw [← he, ← hd]
  conv_lhs => rw [← heq]
  exact (E.localLattice x).upperModification_span_singleton t
    (by rw [ker_lsmul_eq_bot x t ht]; exact bot_le) w hL

/-- The principal part at a simple pole, given by reducing the scaled map modulo a
nonzero nonunit, has simple image. Lowering along its kernel gives the inverse image lattice. -/
theorem lowerModification_ker_of_covBy (ht : t ≠ 0) (hm : ¬IsUnit t)
    (h : modifiedLattice g x ⋖ E.localLattice x) :
    let f := g.hom.hom.hom.restrictScalars (X.stalkSubring x)
    ∃ hf : ∀ v ∈ E.localLattice x, (t • f) v ∈ F.localLattice x,
      let d := QuotSMulTop.map t ((t • f).restrict hf)
      (E.localLattice x).lowerModification t d.ker = modifiedLattice g x ∧
        IsSimpleModule (X.stalkSubring x) d.range := by
  intro f
  have hf : ∀ v ∈ E.localLattice x, (t • f) v ∈ F.localLattice x := by
    intro v hv
    rw [LinearMap.smul_apply, ← map_smul]
    exact (mem_modifiedLattice_iff g x _).mp
      (maximal_smul_mem x t hm h hv)
  refine ⟨hf, ?_⟩
  intro d
  have he : (E.localLattice x).lowerModification t d.ker = modifiedLattice g x := by
    have hc : (t • F.localLattice x).comap (t • f) = modifiedLattice g x := by
      have e : t • f = (LinearMap.lsmul (X.stalkSubring x) _ t).comp f := by
        ext; simp
      rw [e, comap_comp, ← map_lsmul_eq_smul, comap_map_eq_self, modifiedLattice_comap]
      rw [ker_lsmul_eq_bot x t ht]
      exact bot_le
    unfold d
    rw [lowerModification_ker, hc, inf_eq_right.mpr h.le]
  refine ⟨he, ?_⟩
  have hc : (E.localLattice x).lowerModification t d.ker ⋖ E.localLattice x := he.symm ▸ h
  exact (((E.localLattice x).lowerModificationQuotientEquiv t d.ker).trans
    d.quotKerEquivRange).isSimpleModule_iff.mp ((covBy_iff_quot_is_simple hc.le).mp hc)

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
