/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.DeterminantDivisor
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness

/-!
# Degree and regularity of rational difference connections

On a regular proper integral curve, the determinant divisor of a rational difference
connection has degree zero. Thus if the connection carries each local lattice into the
target lattice, it extends uniquely to a bundle isomorphism. The inverse needs no
separate regularity hypothesis.
-/

public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

/-- If principal divisors have degree zero, the determinant divisor of a rational
isomorphism to a pullback by a base-preserving automorphism has degree zero.
Compare with the isomorphism induced by a rational trivialization of the bundle. -/
theorem determinantDivisor_degree_zero {X : Scheme.{u}} [IsIntegral X]
    [IsNoetherian X] {Z : Scheme.{u}}
    (f : X ⟶ Z) (e : X ≅ X) (hef : e.hom ≫ f = f)
    (hw : (WeilDivisor.OrderSystem.ofScheme X).IsWeightedDegreeZero
      fun p ↦ (f.residueDegree p : ℤ))
    {E : FiniteLocallyFreeSheaf X}
    (a : (genericFiber X).obj E ≅ (genericFiber X).obj ((pullback e.hom).obj E)) :
    SchemeWeilDivisor.relativeDegree f (determinantDivisor a) = 0 := by
  let I := Module.Free.ChooseBasisIndex X.functionField ((genericFiber X).obj E).obj
  let b := Module.Free.chooseBasis X.functionField ((genericFiber X).obj E).obj
  let g : (genericFiber X).obj (free X I) ≅ (genericFiber X).obj E :=
    (finiteProjectiveModules _).isoMk (genericFiberFreeIsoOfBasis (X := X) b)
  let a' := g.symm ≪≫ (genericFiber X).mapIso (pullbackFreeIso e.hom I).symm ≪≫
    pullbackGenericIso e.hom g
  have heq : SchemeWeilDivisor.relativeDegree f (determinantDivisor a) =
      SchemeWeilDivisor.relativeDegree f (determinantDivisor a') := by
    simpa only [SchemeWeilDivisor.relativeDegree_apply, WeilDivisor.weightedDegree_apply] using
      (WeilDivisor.OrderSystem.ofScheme X).weightedDegree_eq_of_linearlyEquivalent _ hw
        (linearlyEquivalent_determinantDivisor a a')
  have hp := SchemeWeilDivisor.relativeDegree_pullback_iso e f (determinantDivisor g)
  rw [hef] at hp
  rw [heq]
  simp only [a', determinantDivisor_trans, determinantDivisor_symm, determinantDivisor_mapIso,
    determinantDivisor_pullbackGenericIso e, zero_add, map_add, map_neg, hp, neg_add_cancel]

variable {X : Scheme.{u}} (k : Type u) [Field k] [X.Over (Spec (.of k))] [X.IsCurveOver k]
    [∀ p : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (p : X))]
    {e : X ≅ X} (hef : e.hom ≫ (X ↘ Spec (.of k)) = X ↘ Spec (.of k))
    (A : RationalDifferenceConnection e)

include hef

/-- The determinant divisor of a rational difference connection over the base field
has degree zero, with each point weighted by its residue degree. -/
theorem relativeDegree_determinantDivisor_connectionIso [IsNoetherian X] :
    SchemeWeilDivisor.relativeDegree (X ↘ Spec (.of k)) (determinantDivisor A.connectionIso) = 0 :=
  determinantDivisor_degree_zero _ e hef (SchemeWeilDivisor.isWeightedDegreeZero_residueDegree k
    (Scheme.IsCurveOver.coheight_le_one (k := k))) A.connectionIso

/-- A rational difference connection without poles on a regular proper curve extends
uniquely to an isomorphism from the bundle to its pullback. -/
theorem existsUnique_mapIso_eq_of_mapsTo_localLattice
    (hg : ∀ p : CodimensionOnePoint X, Set.MapsTo A.connectionIso.hom.hom
      (A.bundle.localLattice p) (((pullback e.hom).obj A.bundle).localLattice p)) :
    ∃! φ : A.bundle ≅ (pullback e.hom).obj A.bundle,
      (genericFiber X).mapIso φ = A.connectionIso := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have hX : ∀ y : X, Order.coheight y ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := k)
  have hw (p : CodimensionOnePoint X) : 0 < ((X ↘ Spec (.of k)).residueDegree p : ℤ) := by
    have hc := TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hX p.property
    exact_mod_cast Nat.pos_of_ne_zero ((X ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed hc)
  apply (existsUnique_genericFiber_mapIso_eq_iff_weightedDegree_eq_zero A.connectionIso hg hX
    (w := fun p ↦ ((X ↘ Spec (.of k)).residueDegree p : ℤ)) (fun p _ ↦ hw p)).mpr
  simpa only [SchemeWeilDivisor.relativeDegree_apply, WeilDivisor.weightedDegree_apply] using
    relativeDegree_determinantDivisor_connectionIso k hef A

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
