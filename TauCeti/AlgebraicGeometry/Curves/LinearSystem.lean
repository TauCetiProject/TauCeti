/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Hilbert.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveSections
import TauCeti.AlgebraicGeometry.Cohomology.ConstantField

/-!
# Field-valued complete linear systems on curves

On a curve over a field an effective divisor in the class of a line bundle has length equal to
its degree. A complete linear system thus classifies the finite locally free effective divisors
in a prescribed class. The degree calculation applies to possibly singular curves.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped LinearAlgebra.Projectivization

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [GeometricallyIntegral (X ↘ Spec (.of k))]
  [UniversallyClosed (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [RelativeDimensionLE 1 (X ↘ Spec (.of k))]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
  (L : InvertibleSheaf X)

/-- Projective sections of a line bundle of degree d classify the effective Cartier
divisors of length d with the prescribed ideal class. -/
noncomputable def projectiveSectionsEquivEffectiveCartierOfDegree {d : ℕ}
    (hdegree : L.eulerDegree k = d) :
    ℙ k Γ(L.obj, ⊤) ≃
      {I : X.IdealSheafData // (∃ hI : I.IsEffectiveCartier,
        LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹) ∧
          I.IsFiniteLocallyFreeOfDegree (X ↘ Spec (.of k)) d} := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  refine (L.projectiveSectionsEquivEffectiveCartier k).trans (Equiv.subtypeEquivRight ?_)
  intro I
  refine ⟨?_, And.left⟩
  rintro ⟨hI, hclass⟩
  refine ⟨⟨hI, hclass⟩, ?_⟩
  have : IsFinite (I.subschemeι ≫ X ↘ Spec (.of k)) :=
    hI.isFinite_subschemeι_comp_of_relativeDimensionLE_one (X ↘ Spec (.of k))
  have := Scheme.Modules.finiteDimensional_cohomology_zero_trivial_of_universallyClosed k X
  refine Scheme.IdealSheafData.isFiniteLocallyFreeOfDegree_iff.mpr
    ⟨inferInstance, ((I.isRelativeEffectiveCartier_iff_isEffectiveCartier _).mpr hI).flat, ?_⟩
  funext s
  have hrank := hI.eulerDegree_inv_mk_toInvertibleSheaf k I s
  rw [hclass, inv_inv, LineBundleClass.eulerDegree_mk, hdegree] at hrank
  exact_mod_cast hrank.symm

/-- The fixed-degree equivalence sends the class of a nonzero section to its zero ideal. -/
@[simp]
theorem projectiveSectionsEquivEffectiveCartierOfDegree_mk {d : ℕ}
    (hdegree : L.eulerDegree k = d) (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) :
    (L.projectiveSectionsEquivEffectiveCartierOfDegree k hdegree (Projectivization.mk k s hs)).val =
      L.zeroIdealSheaf s := by
  simpa only [projectiveSectionsEquivEffectiveCartierOfDegree, Equiv.trans_apply,
    Equiv.subtypeEquivRight_apply] using L.projectiveSectionsEquivEffectiveCartier_mk k s hs

end TauCeti.AlgebraicGeometry.InvertibleSheaf
