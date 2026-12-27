/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Smith
public import TauCeti.Algebra.Module.Submodule.Modification.CovBy
import TauCeti.Algebra.Module.Lattice.ElementaryDivisors.Covering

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
At a DVR stalk the two covering relations are equivalent to having a single nonzero Smith
exponent, respectively `1` or `-1`. For any uniformizer the exceptional diagonal entry may be
placed at an arbitrary prescribed index.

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

private theorem smul_coe_inv_smul (ht : t ≠ 0) (v : ((genericFiber X).obj E).obj) :
    t • ((t : X.functionField)⁻¹ • v) = v := by
  rw [Subring.smul_def, smul_inv_smul₀ (mt ZeroMemClass.coe_eq_zero.mp ht)]

/-- At a simple zero, the map on local lattices modulo a nonzero nonunit has a simple
kernel. The upper modification along this kernel is the full inverse image lattice. -/
theorem upperModification_ker_of_covBy (ht : t ≠ 0) (hm : ¬IsUnit t)
    (h : E.localLattice x ⋖ modifiedLattice g x) :
    let f := g.hom.hom.hom.restrictScalars (X.stalkSubring x)
    let d := QuotSMulTop.map t (f.restrict (p := E.localLattice x) (q := F.localLattice x)
      (fun _ hv ↦ Submodule.mem_comap.mp ((modifiedLattice_eq_comap g x).le (h.le hv))))
    (E.localLattice x).upperModification t d.ker = modifiedLattice g x ∧
      IsSimpleModule (X.stalkSubring x) d.ker := by
  intro f d
  have : IsLocalRing (X.stalkSubring x) := (X.stalkSubringEquiv x).isLocalRing
  have hm' := (IsLocalRing.mem_maximalIdeal t).mpr (mem_nonunits_iff.mpr hm)
  have hc : E.localLattice x ⋖ (F.localLattice x).comap f := by
    rwa [modifiedLattice_eq_comap] at h
  have hN : (LinearMap.lsmul _ _ t).ker ≤ F.localLattice x := by
    rw [LinearMap.ker_lsmul ht]
    exact bot_le
  refine ⟨(Submodule.upperModification_ker_of_covBy _ t _ f hm' hc hN).trans
    (modifiedLattice_eq_comap g x).symm, ?_⟩
  apply Submodule.isSimpleModule_ker_of_covBy _ t _ f hm' hc hN
  · rw [LinearMap.ker_lsmul ht]
    exact bot_le
  intro v _
  exact ⟨_, (LinearMap.lsmul_apply _ _).trans (smul_coe_inv_smul x t ht v)⟩

/-- At a simple zero, any lift of a nonzero vector in the reduction kernel gives the
same enlarged lattice after division by the parameter. -/
theorem modifiedLattice_eq_sup_span_of_covBy
    (h : E.localLattice x ⋖ modifiedLattice g x) (v : E.localLattice x)
    (hv : (Submodule.Quotient.mk v : QuotSMulTop t (E.localLattice x)) ≠ 0) :
    let f := g.hom.hom.hom.restrictScalars (X.stalkSubring x)
    let d := QuotSMulTop.map t (f.restrict (p := E.localLattice x) (q := F.localLattice x)
      (fun _ hv ↦ Submodule.mem_comap.mp ((modifiedLattice_eq_comap g x).le (h.le hv))))
    Submodule.Quotient.mk v ∈ d.ker →
      modifiedLattice g x = E.localLattice x ⊔
        (X.stalkSubring x) ∙ ((t : X.functionField)⁻¹ • v.val) := by
  intro f d hk
  have ht : t ≠ 0 := by
    intro ht
    have hm := ((E.localLattice x).mem_lowerModification_iff t d.ker).mpr ⟨v.property, hk⟩
    unfold d at hm
    rw [lowerModification_ker, mem_inf, mem_comap, ht, mem_smul_pointwise_iff_exists] at hm
    obtain ⟨y, _, hy⟩ := hm.2
    unfold f at hy
    rw [zero_smul, LinearMap.restrictScalars_apply] at hy
    have hz : v = 0 := by
      apply Subtype.ext
      have hi : Function.Injective g.hom.hom :=
        Function.LeftInverse.injective (Iso.hom_inv_id_apply g)
      apply hi
      rw [coe_zero, map_zero]
      exact hy.symm
    exact hv (by rw [hz, Quotient.mk_zero])
  have hc : E.localLattice x ⋖ (F.localLattice x).comap f := by
    rwa [modifiedLattice_eq_comap] at h
  let w := (t : X.functionField)⁻¹ • v.val
  have hw : t • w = v.val := smul_coe_inv_smul x t ht v.val
  have hL : t • w ∈ E.localLattice x := hw.symm ▸ v.property
  have heq : (⟨t • w, hL⟩ : E.localLattice x) = v := Subtype.ext hw
  refine (modifiedLattice_eq_comap g x).trans
    (comap_eq_sup_span_of_covBy _ t _ f hc ?_ w hL ?_ ?_)
  · rw [LinearMap.ker_lsmul ht]
    exact bot_le
  · rwa [heq]
  · rw [heq]
    exact hk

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
  have : IsLocalRing (X.stalkSubring x) := (X.stalkSubringEquiv x).isLocalRing
  have hm' := (IsLocalRing.mem_maximalIdeal t).mpr (mem_nonunits_iff.mpr hm)
  rw [modifiedLattice_eq_comap] at h ⊢
  exact Submodule.lowerModification_ker_of_covBy _ t _ f hm' h
    (by rw [LinearMap.ker_lsmul ht]; exact bot_le)

open _root_.Module

variable [IsDiscreteValuationRing (X.presheaf.stalk x)] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = finrank X.functionField ((genericFiber X).obj E).obj) (i : ι)

include hι in
/-- A simple zero has Smith exponent `1` in one slot and zero elsewhere. -/
theorem smithExponents_eq_single_one_iff_covBy :
    smithExponents g x = Finset.univ.val.map (Pi.single i (1 : ℤ)) ↔
      E.localLattice x ⋖ modifiedLattice g x := by
  rw [smithExponents_def]
  exact Submodule.latticeElementaryDivisors_eq_single_one_iff_covBy hι i

include hι in
/-- A simple pole has Smith exponent `-1` in one slot and zero elsewhere. -/
theorem smithExponents_eq_single_neg_one_iff_covBy :
    smithExponents g x = Finset.univ.val.map (Pi.single i (-1 : ℤ)) ↔
      modifiedLattice g x ⋖ E.localLattice x := by
  rw [smithExponents_def]
  exact Submodule.latticeElementaryDivisors_eq_single_neg_one_iff_covBy hι i

include hι in
/-- Local diagonal form at a simple zero, with `t` at the chosen index. -/
theorem localLattice_covBy_modifiedLattice_iff_exists_basis (ht : Irreducible t) :
    E.localLattice x ⋖ modifiedLattice g x ↔
      ∃ (b : Basis ι (X.stalkSubring x) (E.localLattice x))
        (c : Basis ι (X.stalkSubring x) (F.localLattice x)),
        ∀ j, g.hom.hom (b j) = (if j = i then (algebraMap _ X.functionField t) else 1) •
          (c j : ((genericFiber X).obj F).obj) := by
  rw [← smithExponents_eq_single_one_iff_covBy g x hι i,
    smithExponents_eq_iff_exists_basis g x ht]
  simp [Pi.single_apply, apply_ite]

include hι in
/-- Local diagonal form at a simple pole, with `t⁻¹` at the chosen index. -/
theorem modifiedLattice_covBy_localLattice_iff_exists_basis (ht : Irreducible t) :
    modifiedLattice g x ⋖ E.localLattice x ↔
      ∃ (b : Basis ι (X.stalkSubring x) (E.localLattice x))
        (c : Basis ι (X.stalkSubring x) (F.localLattice x)),
        ∀ j, g.hom.hom (b j) = (if j = i then (algebraMap _ X.functionField t)⁻¹ else 1) •
          (c j : ((genericFiber X).obj F).obj) := by
  rw [← smithExponents_eq_single_neg_one_iff_covBy g x hι i,
    smithExponents_eq_iff_exists_basis g x ht]
  simp [Pi.single_apply, apply_ite]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
