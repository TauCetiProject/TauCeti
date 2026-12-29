/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Modification
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.DeterminantDivisor
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Degree.Basic
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal.Degree

/-!
# Degree and regularity of rational difference connections

A modification by a rational gauge with divisor `D` changes the determinant divisor
by `σ*D - D`. On a proper integral curve with shift over the base field,
the determinant divisor of a rational difference connection has relative degree zero.
Thus if the connection carries each local lattice into the
target lattice, it extends uniquely to a bundle isomorphism. The inverse needs no
separate regularity hypothesis.
-/

public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

/-- The change of determinant divisor under a rational gauge is the difference
between the pullback of its divisor and the divisor itself. At a point `p` this
adds the order of the gauge at `σ(p)` and subtracts its order at `p`. -/
theorem determinantDivisor_modify {X : Scheme.{u}} [IsIntegral X] [NoetherianSpace X]
    [∀ p : CodimensionOnePoint X, IsNoetherianRing (X.presheaf.stalk (p : X))]
    {σ : X ≅ X} (A : RationalDifferenceConnection σ) {F : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj A.bundle ≅ (genericFiber X).obj F) :
    determinantDivisor (A.modify g).connectionIso = determinantDivisor A.connectionIso +
      WeilDivisor.pullback (CodimensionOnePoint.isoCongr σ).injective (determinantDivisor g) -
        determinantDivisor g := by
  -- The modified bundle reduces to F in the endpoints of the composite.
  erw [modify_connectionIso, determinantDivisor_trans, determinantDivisor_trans,
    determinantDivisor_symm, determinantDivisor_pullbackGenericIso σ, sub_eq_add_neg]
  exact add_comm _ _

/-- If principal divisors have relative degree zero, the determinant divisor of a rational
isomorphism to a pullback by a base-preserving automorphism has relative degree zero.
Compare with the isomorphism induced by a rational trivialization of the bundle. -/
theorem relativeDegree_determinantDivisor_eq_zero {X : Scheme.{u}} [IsIntegral X]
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
  let T : RationalDifferenceConnection e :=
    mk (free X I) ((genericFiber X).mapIso (pullbackFreeIso e.hom I).symm)
  let a' : (genericFiber X).obj E ≅ (genericFiber X).obj ((pullback e.hom).obj E) :=
    (T.modify g).connectionIso
  have heq : SchemeWeilDivisor.relativeDegree f (determinantDivisor a) =
      SchemeWeilDivisor.relativeDegree f (determinantDivisor a') := by
    simpa only [SchemeWeilDivisor.relativeDegree_apply, WeilDivisor.weightedDegree_apply] using
      (WeilDivisor.OrderSystem.ofScheme X).weightedDegree_eq_of_linearlyEquivalent _ hw
        (linearlyEquivalent_determinantDivisor a a')
  have hp := SchemeWeilDivisor.relativeDegree_pullback_iso e f (determinantDivisor g)
  rw [hef] at hp
  -- The bundle of the modified trivial connection reduces to E.
  erw [heq, determinantDivisor_modify T g]
  unfold T
  erw [mk_connectionIso, determinantDivisor_mapIso, zero_add, map_sub, hp, sub_self]

variable {X : Scheme.{u}} (k : Type u) [Field k] [X.Over (Spec (.of k))] [X.IsCurveOver k]
    {e : X ≅ X} (hef : e.hom ≫ (X ↘ Spec (.of k)) = X ↘ Spec (.of k))
    (A : RationalDifferenceConnection e)

include hef

/-- On a proper integral curve with shift over the base field, the determinant
divisor of a rational difference connection has relative degree zero. Each point is
weighted by its residue degree. -/
theorem relativeDegree_determinantDivisor_connectionIso :
    letI : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
    SchemeWeilDivisor.relativeDegree (X ↘ Spec (.of k))
      (determinantDivisor A.connectionIso) = 0 := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  refine relativeDegree_determinantDivisor_eq_zero _ e hef ?_ A.connectionIso
  intro r
  rw [WeilDivisor.weightedDegree_apply, ← SchemeWeilDivisor.relativeDegree_apply,
    ← SchemeWeilDivisor.degree_toAlgebraicCycle]
  rw [← ofMul_toMul r, AlgebraicCycle.toAlgebraicCycle_principalDivisor,
    AlgebraicCycle.degree_div k]

/-- A rational difference connection without poles on a proper curve whose
shift is defined over the base field extends uniquely to an isomorphism with its pullback. -/
theorem existsUnique_mapIso_eq_of_mapsTo_localLattice
    (hg : ∀ p : CodimensionOnePoint X, Set.MapsTo A.connectionIso.hom.hom
      (A.bundle.localLattice p) (((pullback e.hom).obj A.bundle).localLattice p)) :
    ∃! φ : A.bundle ≅ (pullback e.hom).obj A.bundle,
      (genericFiber X).mapIso φ = A.connectionIso := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have hX : ∀ y : X, Order.coheight y ≤ 1 := Scheme.IsCurveOver.coheight_le_one (k := k)
  have hw (p : CodimensionOnePoint X) : 0 < ((X ↘ Spec (.of k)).residueDegree p : ℤ) := by
    have hc := TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hX p.property
    exact_mod_cast Nat.pos_of_ne_zero ((X ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed hc)
  apply (existsUnique_genericFiber_mapIso_eq_iff_weightedDegree_eq_zero A.connectionIso hg hX
    (w := fun p ↦ ((X ↘ Spec (.of k)).residueDegree p : ℤ)) (fun p _ ↦ hw p)).mpr
  simpa only [SchemeWeilDivisor.relativeDegree_apply, WeilDivisor.weightedDegree_apply] using
    relativeDegree_determinantDivisor_connectionIso k hef A

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
