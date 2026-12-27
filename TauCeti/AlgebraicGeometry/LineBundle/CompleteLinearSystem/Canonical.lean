/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Differentials
public import TauCeti.AlgebraicGeometry.LineBundle.CompleteLinearSystem.Degree

/-!
# The canonical linear system

The projective sections of the canonical bundle of a smooth proper geometrically
connected curve of positive genus classify the effective Cartier divisors in the canonical
class of degree `2g - 2`.
-/

public section

open AlgebraicGeometry
open scoped LinearAlgebra.Projectivization

namespace TauCeti.AlgebraicGeometry

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]

private theorem eulerDegree_relativeDifferentials_eq_nat (hgenus : 0 < X.genus k) :
    (InvertibleSheaf.relativeDifferentials k X).eulerDegree k = (2 * X.genus k - 2 : ℕ) := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have hle : 2 ≤ 2 * X.genus k := by omega
  simp only [eulerDegree_relativeDifferentials_of_smooth, Nat.cast_sub hle, Nat.cast_mul,
    Nat.cast_ofNat]

/-- The projective sections of the sheaf of differentials on a smooth proper geometrically
connected curve of positive genus classify the effective divisors in the canonical class of
degree `2g - 2`. -/
noncomputable def canonicalLinearSystemEquivEffectiveCartier (hgenus : 0 < X.genus k) :
    ℙ k Γ((InvertibleSheaf.relativeDifferentials k X).obj, ⊤) ≃
      {I : X.IdealSheafData // (∃ hI : I.IsEffectiveCartier,
        LineBundleClass.mk hI.toInvertibleSheaf =
          (LineBundleClass.mk (InvertibleSheaf.relativeDifferentials k X))⁻¹) ∧
          I.IsFiniteLocallyFreeOfDegree (X ↘ Spec (.of k)) (2 * X.genus k - 2)} :=
  let _ := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  let _ : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  (InvertibleSheaf.relativeDifferentials k X).projectiveSectionsEquivEffectiveCartierOfDegree k
    (X.baseRingToGlobalSections_bijective_of_geometricallyIntegral k).surjective
    (eulerDegree_relativeDifferentials_eq_nat k hgenus)

/-- The canonical divisor associated to a projective differential is the zero ideal of its
representative. -/
@[simp]
theorem canonicalLinearSystemEquivEffectiveCartier_apply (hgenus : 0 < X.genus k)
    (p : ℙ k Γ((InvertibleSheaf.relativeDifferentials k X).obj, ⊤)) :
    (canonicalLinearSystemEquivEffectiveCartier k hgenus p).val =
      (InvertibleSheaf.relativeDifferentials k X).zeroIdealSheaf p.rep := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  unfold canonicalLinearSystemEquivEffectiveCartier
  apply InvertibleSheaf.projectiveSectionsEquivEffectiveCartierOfDegree_apply

/-- The inverse canonical equivalence recovers a projective differential cutting out the given
divisor. -/
@[simp]
theorem zeroIdealSheaf_rep_canonicalLinearSystemEquivEffectiveCartier_symm_apply
    (hgenus : 0 < X.genus k)
    (I : {I : X.IdealSheafData // (∃ hI : I.IsEffectiveCartier,
      LineBundleClass.mk hI.toInvertibleSheaf =
        (LineBundleClass.mk (InvertibleSheaf.relativeDifferentials k X))⁻¹) ∧
        I.IsFiniteLocallyFreeOfDegree (X ↘ Spec (.of k)) (2 * X.genus k - 2)}) :
    (InvertibleSheaf.relativeDifferentials k X).zeroIdealSheaf
      ((canonicalLinearSystemEquivEffectiveCartier k hgenus).symm I).rep = I.val := by
  simpa only [Equiv.apply_symm_apply] using
    (canonicalLinearSystemEquivEffectiveCartier_apply k hgenus
      ((canonicalLinearSystemEquivEffectiveCartier k hgenus).symm I)).symm

/-- The inverse canonical equivalence returns the line of a nonzero differential exactly when
the differential cuts out the given divisor. -/
theorem canonicalLinearSystemEquivEffectiveCartier_symm_apply_eq_mk_iff
    (hgenus : 0 < X.genus k)
    (I : {I : X.IdealSheafData // (∃ hI : I.IsEffectiveCartier,
      LineBundleClass.mk hI.toInvertibleSheaf =
        (LineBundleClass.mk (InvertibleSheaf.relativeDifferentials k X))⁻¹) ∧
        I.IsFiniteLocallyFreeOfDegree (X ↘ Spec (.of k)) (2 * X.genus k - 2)})
    (s : Γ((InvertibleSheaf.relativeDifferentials k X).obj, ⊤)) (hs : s ≠ 0) :
    (canonicalLinearSystemEquivEffectiveCartier k hgenus).symm I = Projectivization.mk k s hs ↔
      (InvertibleSheaf.relativeDifferentials k X).zeroIdealSheaf s = I.val := by
  rw [Equiv.symm_apply_eq, ← Subtype.val_inj,
    canonicalLinearSystemEquivEffectiveCartier_apply k,
    InvertibleSheaf.zeroIdealSheaf_rep_mk, eq_comm]

/-- On the zero ideal of a nonzero differential the inverse canonical equivalence recovers
the differential's line. -/
@[simp]
theorem canonicalLinearSystemEquivEffectiveCartier_symm_apply_zeroIdealSheaf
    (hgenus : 0 < X.genus k) (s : Γ((InvertibleSheaf.relativeDifferentials k X).obj, ⊤))
    (hs : s ≠ 0)
    (hI : (∃ hI : ((InvertibleSheaf.relativeDifferentials k X).zeroIdealSheaf s).IsEffectiveCartier,
      LineBundleClass.mk hI.toInvertibleSheaf =
        (LineBundleClass.mk (InvertibleSheaf.relativeDifferentials k X))⁻¹) ∧
        ((InvertibleSheaf.relativeDifferentials k X).zeroIdealSheaf s).IsFiniteLocallyFreeOfDegree
          (X ↘ Spec (.of k)) (2 * X.genus k - 2)) :
    (canonicalLinearSystemEquivEffectiveCartier k hgenus).symm
      ⟨(InvertibleSheaf.relativeDifferentials k X).zeroIdealSheaf s, hI⟩ =
        Projectivization.mk k s hs :=
  (canonicalLinearSystemEquivEffectiveCartier_symm_apply_eq_mk_iff k hgenus _ s hs).mpr rfl

end TauCeti.AlgebraicGeometry
