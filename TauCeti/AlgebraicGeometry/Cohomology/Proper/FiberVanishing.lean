/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Canonical
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.Cohomology.FiberVanishing
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Closed-fibre vanishing for coherent sheaves on a proper scheme

For a coherent sheaf flat over a Noetherian affine base, vanishing of first cohomology
on every closed fibre gives a finite projective module of global sections compatible with
arbitrary affine base change. The flatness condition is on the stalks of the sheaf over
the base ring. The scheme itself need not be flat over the base.

This specializes the fibre-vanishing theorems using finiteness of proper cohomology.
The argument is factored out of `Curves.Cohomology.HighDegree.Family`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Let `M` be a finitely presented sheaf with stalks flat over the Noetherian ring `R`,
on a proper scheme over `Spec R`. If `H¹` vanishes on all closed fibres, then `H¹` vanishes
on the total space, and `H⁰` is finite projective and commutes with every affine base change. -/
theorem subsingleton_cohomology_one_and_finite_and_projective_cohomology_zero_of_isProper
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (M : X.Modules) [M.IsFinitePresentation] (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (h : ∀ (I : Ideal R) [I.IsMaximal], Subsingleton (Cohomology ((Scheme.Modules.pullback
      (pullback.fst (X ↘ Spec (.of R)) (Spec.algebraMap R I.ResidueField))).obj M) 1)) :
    Subsingleton (Cohomology M 1) ∧ Module.Finite R (Cohomology M 0) ∧
      Module.Projective R (Cohomology M 0) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (Y : Scheme.{u}) [Y.Over (Spec (.of A))]
        {j : Y ⟶ X}
        (H : IsPullback j (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A)),
        Function.Bijective (cohomologyBaseChange H.toCommSq M 0) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of R))
  have hfin (n : ℕ) := finite_cohomology_of_isProper R M n
  exact ⟨subsingleton_cohomology_of_forall_subsingleton_cohomology_fiber M hM hfin h,
    hfin 0, projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber M hM hfin h,
    fun _ _ _ _ _ _ H ↦
      bijective_cohomologyBaseChange_of_forall_subsingleton_cohomology_succ_fiber M hM hfin h H⟩

end AlgebraicGeometry.Scheme.Modules
