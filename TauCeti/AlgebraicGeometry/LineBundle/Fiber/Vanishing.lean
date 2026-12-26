/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Canonical
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Cohomology.FiberVanishing
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Cohomology of a line bundle with vanishing first cohomology on closed fibres

For a proper flat family over a Noetherian ring, vanishing of first cohomology on the
closed fibres gives vanishing and finite projective zeroth cohomology on the total space.
These conclusions persist under arbitrary affine base change, with the canonical
comparison in degree zero.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
  TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- If the first cohomology of a line bundle on a proper flat family over a Noetherian
affine base vanishes on each closed fibre, it vanishes on the family and after arbitrary
affine base change. Zeroth cohomology is finite projective and commutes with base change. -/
theorem cohomology_of_vanishing_closedFibers [IsNoetherianRing R]
    [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))] (L : InvertibleSheaf X)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      Subsingleton (Cohomology (L.residueFiber p).obj 1)) :
    Subsingleton (Cohomology L.obj 1) ∧ Module.Finite R (Cohomology L.obj 0) ∧
      Module.Projective R (Cohomology L.obj 0) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (Y : Scheme.{u}) [Y.Over (Spec (.of A))]
        {j : Y ⟶ X}
        (hY : IsPullback j (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A)),
        Function.Bijective (cohomologyBaseChange hY.toCommSq L.obj 0) ∧
          Subsingleton (Cohomology ((Scheme.Modules.pullback j).obj L.obj) 1) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of R))
  have hFlat (x : X) := L.obj.flat_stalk_over_base R x
  have hFin (n : ℕ) := finite_cohomology_of_isProper R L.obj n
  have hFiber (I : Ideal R) [I.IsMaximal] : Subsingleton (Cohomology ((Scheme.Modules.pullback
      (pullback.fst (X ↘ Spec (.of R)) (Spec.algebraMap R I.ResidueField))).obj L.obj) 1) := by
    let p : PrimeSpectrum R := ⟨I, Ideal.IsMaximal.isPrime inferInstance⟩
    simpa only [InvertibleSheaf.residueFiber_obj] using hL p inferInstance
  exact ⟨subsingleton_cohomology_of_forall_subsingleton_cohomology_fiber L.obj hFlat hFin hFiber,
    hFin 0, projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber
      L.obj hFlat hFin hFiber, fun A _ _ Y _ j hY ↦
      ⟨bijective_cohomologyBaseChange_zero_of_forall_subsingleton_cohomology_one_fiber
        L.obj hFlat hFin hFiber hY,
        subsingleton_cohomology_pullback_of_forall_subsingleton_cohomology_fiber
          L.obj hFlat hFin hFiber A hY⟩⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
