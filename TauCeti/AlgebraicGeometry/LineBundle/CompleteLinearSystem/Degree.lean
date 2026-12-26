/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.Degree.Cartier
public import TauCeti.AlgebraicGeometry.LineBundle.CompleteLinearSystem.ProjectiveSections
import TauCeti.AlgebraicGeometry.Cohomology.Trivial

/-!
# Field-valued complete linear systems on curves

Let `X` be an integral scheme of dimension at most one, quasi-compact and locally of finite
type over a field. Assume that all global functions are constants and that `H¹(X, 𝒪_X)`
is finite-dimensional. The projective sections of a line bundle of Euler degree `d` classify
the effective Cartier divisors of length `d` in its class, including on singular curves.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped LinearAlgebra.Projectivization

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsIntegral X]
  [QuasiCompact (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [RelativeDimensionLE 1 (X ↘ Spec (.of k))]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
  (L : InvertibleSheaf X)

/-- Projective sections of a line bundle of degree d classify the effective Cartier
divisors of length d with the prescribed ideal class. -/
noncomputable def projectiveSectionsEquivEffectiveCartierOfDegree {d : ℕ}
    (hk : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X))
    (hdegree : L.eulerDegree k = d) :
    ℙ k Γ(L.obj, ⊤) ≃
      {I : X.IdealSheafData // (∃ hI : I.IsEffectiveCartier,
        LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹) ∧
          I.IsFiniteLocallyFreeOfDegree (X ↘ Spec (.of k)) d} :=
  (L.projectiveSectionsEquivEffectiveCartier k hk).trans (Equiv.subtypeEquivRight fun I ↦
    ⟨fun ⟨hI, hclass⟩ ↦ by
      have : IsFinite (I.subschemeι ≫ X ↘ Spec (.of k)) :=
        hI.isFinite_subschemeι_comp_of_relativeDimensionLE_one (X ↘ Spec (.of k))
      have := Module.finite_of_finrank_eq_succ
        (finrank_cohomology_zero_trivial_eq_one_of_surjective k hk)
      refine ⟨⟨hI, hclass⟩, hI.isFiniteLocallyFreeOfDegree_of_eulerDegree k ?_⟩
      rwa [hclass, inv_inv, LineBundleClass.eulerDegree_mk], And.left⟩)

/-- The fixed-degree equivalence sends a projective section to the zero ideal of its
representative. -/
@[simp]
theorem projectiveSectionsEquivEffectiveCartierOfDegree_apply {d : ℕ}
    (hk : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X))
    (hdegree : L.eulerDegree k = d)
    (p : ℙ k Γ(L.obj, ⊤)) :
    (L.projectiveSectionsEquivEffectiveCartierOfDegree k hk hdegree p).val =
      L.zeroIdealSheaf p.rep := by
  simpa only [projectiveSectionsEquivEffectiveCartierOfDegree, Equiv.trans_apply,
    Equiv.subtypeEquivRight_apply] using L.projectiveSectionsEquivEffectiveCartier_apply k hk p

/-- The inverse fixed-degree equivalence recovers a section cutting out the given divisor. -/
@[simp]
theorem zeroIdealSheaf_rep_projectiveSectionsEquivEffectiveCartierOfDegree_symm_apply {d : ℕ}
    (hk : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X))
    (hdegree : L.eulerDegree k = d)
    (I : {I : X.IdealSheafData // (∃ hI : I.IsEffectiveCartier,
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹) ∧
        I.IsFiniteLocallyFreeOfDegree (X ↘ Spec (.of k)) d}) :
    L.zeroIdealSheaf ((L.projectiveSectionsEquivEffectiveCartierOfDegree k hk hdegree).symm I).rep =
      I.val := by
  simpa only [Equiv.apply_symm_apply] using
    (L.projectiveSectionsEquivEffectiveCartierOfDegree_apply k hk hdegree
      ((L.projectiveSectionsEquivEffectiveCartierOfDegree k hk hdegree).symm I)).symm

/-- The inverse fixed-degree equivalence returns the line of a nonzero section exactly when
the section cuts out the given divisor. -/
theorem projectiveSectionsEquivEffectiveCartierOfDegree_symm_apply_eq_mk_iff {d : ℕ}
    (hk : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X))
    (hdegree : L.eulerDegree k = d)
    (I : {I : X.IdealSheafData // (∃ hI : I.IsEffectiveCartier,
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹) ∧
        I.IsFiniteLocallyFreeOfDegree (X ↘ Spec (.of k)) d})
    (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) :
    (L.projectiveSectionsEquivEffectiveCartierOfDegree k hk hdegree).symm I =
      Projectivization.mk k s hs ↔ L.zeroIdealSheaf s = I.val := by
  rw [Equiv.symm_apply_eq, ← Subtype.val_inj,
    L.projectiveSectionsEquivEffectiveCartierOfDegree_apply k hk, zeroIdealSheaf_rep_mk, eq_comm]

/-- A divisor given as a nonzero section's zero ideal recovers that section's line in the
fixed-degree equivalence. -/
@[simp]
theorem projectiveSectionsEquivEffectiveCartierOfDegree_symm_apply_zeroIdealSheaf {d : ℕ}
    (hk : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X))
    (hdegree : L.eulerDegree k = d)
    (s : Γ(L.obj, ⊤)) (hs : s ≠ 0)
    (hI : (∃ hI : (L.zeroIdealSheaf s).IsEffectiveCartier,
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹) ∧
        (L.zeroIdealSheaf s).IsFiniteLocallyFreeOfDegree (X ↘ Spec (.of k)) d) :
    (L.projectiveSectionsEquivEffectiveCartierOfDegree k hk hdegree).symm
      ⟨L.zeroIdealSheaf s, hI⟩ = Projectivization.mk k s hs :=
  (L.projectiveSectionsEquivEffectiveCartierOfDegree_symm_apply_eq_mk_iff
    k hk hdegree _ s hs).mpr rfl

end TauCeti.AlgebraicGeometry.InvertibleSheaf
