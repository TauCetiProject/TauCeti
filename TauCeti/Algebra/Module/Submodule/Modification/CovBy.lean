/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Modification
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import TauCeti.RingTheory.LocalRing.CovBy
import TauCeti.LinearAlgebra.Submodule.CovBy
import TauCeti.Algebra.Module.Submodule.Pointwise

/-!
# Modifications along a simple quotient

For a linear map `f`, compare a submodule `L` with the inverse image of `N`.
If the inverse image covers `L`, a nonzero class in the kernel of reduction gives a
generator of the larger submodule whenever it admits a divided lift. If `L` covers the
inverse image, reducing the scaled map recovers the smaller submodule.
-/

public section

open scoped Pointwise
open IsLocalRing

namespace Submodule

variable {R M P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] (L : Submodule R M) (t : R) (N : Submodule R P)
    (f : M →ₗ[R] P)

/-- A divided lift of any nonzero residue in the kernel generates the inverse image
over the original submodule. No divisibility of the ambient module is needed. -/
theorem comap_eq_sup_span_of_covBy (h : L ⋖ N.comap f)
    (hN : (LinearMap.lsmul R P t).ker ≤ N) (w : M) (hw : t • w ∈ L)
    (hv : (Quotient.mk (⟨t • w, hw⟩ : L) : QuotSMulTop t L) ≠ 0)
    (hk : Quotient.mk (⟨t • w, hw⟩ : L) ∈
      (QuotSMulTop.map t (f.restrict (p := L) (q := N) (fun _ hx ↦ mem_comap.mp (h.le hx)))).ker) :
    N.comap f = L ⊔ R ∙ w := by
  have hn : w ∉ L := by
    intro hw'
    apply hv
    rw [Quotient.mk_eq_zero, mem_smul_pointwise_iff_exists]
    exact ⟨⟨w, hw'⟩, mem_top, Subtype.ext (Submodule.coe_smul _ _)⟩
  have hm := (L.mem_lowerModification_iff t _).mpr ⟨hw, hk⟩
  rw [lowerModification_ker, mem_inf, mem_comap, map_smul] at hm
  have hw' : w ∈ N.comap f := by
    rw [mem_comap, ← comap_map_eq_self hN, mem_comap, LinearMap.lsmul_apply,
      map_lsmul_eq_smul]
    exact hm.2
  simpa only [inf_eq_right.mpr h.le] using (h.inf_sup_span_singleton le_rfl hw' hn).symm

variable [IsLocalRing R]

/-- When the inverse image covers the source, raising along the reduced kernel recovers it. -/
theorem upperModification_ker_of_covBy (ht : t ∈ maximalIdeal R)
    (h : L ⋖ N.comap f) (hN : (LinearMap.lsmul R P t).ker ≤ N) :
    L.upperModification t
      (QuotSMulTop.map t (f.restrict (p := L) (q := N) (fun _ hx ↦ mem_comap.mp (h.le hx)))).ker =
        N.comap f := by
  apply upperModification_ker _ _ _ _ _ hN
  intro w hw
  obtain ⟨v, hv, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hw
  exact maximalIdeal_smul_le_of_covBy h (smul_mem_smul ht hv)

/-- The reduction kernel is simple if the lower modification admits division by the
parameter and the source submodule contains the parameter torsion. -/
theorem isSimpleModule_ker_of_covBy (ht : t ∈ maximalIdeal R)
    (h : L ⋖ N.comap f) (hN : (LinearMap.lsmul R P t).ker ≤ N)
    (hL : (LinearMap.lsmul R M t).ker ≤ L) :
    let d := QuotSMulTop.map t (f.restrict (p := L) (q := N) (fun _ hx ↦ mem_comap.mp (h.le hx)))
    L.lowerModification t d.ker ≤ LinearMap.range (LinearMap.lsmul R M t) →
      IsSimpleModule R d.ker := by
  intro d hr
  have hc : L ⋖ L.upperModification t d.ker := by
    unfold d
    rwa [upperModification_ker_of_covBy L t N f ht h hN]
  exact (L.upperModificationQuotientEquiv t d.ker hL hr).isSimpleModule_iff.mp
    ((covBy_iff_quot_is_simple hc.le).mp hc)

/-- If the inverse image is covered by the source submodule, the scaled map reduces
to a map with simple image whose kernel cuts out the inverse image. -/
theorem lowerModification_ker_of_covBy (ht : t ∈ maximalIdeal R)
    (h : N.comap f ⋖ L) (hN : (LinearMap.lsmul R P t).ker ≤ N) :
    ∃ hf : ∀ v ∈ L, (t • f) v ∈ N,
      let d := QuotSMulTop.map t ((t • f).restrict hf)
      L.lowerModification t d.ker = N.comap f ∧ IsSimpleModule R d.range := by
  have hf : ∀ v ∈ L, (t • f) v ∈ N := by
    intro v hv
    rw [LinearMap.smul_apply, ← map_smul]
    exact mem_comap.mp (maximalIdeal_smul_le_of_covBy h (smul_mem_smul ht hv))
  refine ⟨hf, ?_⟩
  intro d
  have he : L.lowerModification t d.ker = N.comap f := by
    have e : t • f = (LinearMap.lsmul R P t).comp f := by ext; simp
    unfold d
    rw [lowerModification_ker, e, comap_comp, ← map_lsmul_eq_smul, comap_map_eq_self hN,
      inf_eq_right.mpr h.le]
  have hc : L.lowerModification t d.ker ⋖ L := he.symm ▸ h
  exact ⟨he, ((L.lowerModificationQuotientEquiv t d.ker).trans
    d.quotKerEquivRange).isSimpleModule_iff.mp ((covBy_iff_quot_is_simple hc.le).mp hc)⟩

end Submodule
