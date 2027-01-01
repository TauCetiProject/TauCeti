/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.TraceForm
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Solvable.LieKolchin
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# Trace forms of connected solvable groups

Let `B` be a reduced connected solvable affine group of finite type over an algebraically closed
field of any characteristic, and let `V` be a finite-dimensional representation of `B`. By the
Lie--Kolchin theorem `Lie B` acts on `V` by upper triangular matrices. A unipotent closed subgroup
`U` of `B` has no nontrivial characters, so `Lie U` acts by strictly upper triangular matrices.
Hence `Lie B` and `Lie U` are orthogonal for the trace form of `V`.

For a closed subgroup `B` of a larger group `G` this applies to the adjoint representation of `G`.
It shows that `Lie U` is orthogonal to `Lie B` for the Killing form of `Lie G`. This is one half of
Cartan's criterion, but for Lie algebras of groups it also holds in positive characteristic.

## Main results

* `TauCeti.Comodule.trace_differential_mul_differential_eq_zero`: `Lie B` and `Lie U` are
  orthogonal for the trace form of a representation of `B`.
* `TauCeti.HopfIdeal.killingForm_eq_zero_of_mem_lieSubalgebra`: for `U ⊆ B ⊆ G` as above, `Lie U`
  and `Lie B` are orthogonal for the Killing form of `Lie G`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §10.5.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972), §4.3.
-/

public section

open Module

namespace TauCeti

universe u v

/-- **The Lie algebras of a connected solvable group and of a unipotent subgroup are orthogonal**
for the trace form of every representation. More generally this holds for the
image of `Lie U` under any homomorphism `f` from a unipotent group `U` to a connected solvable
group. -/
theorem Comodule.trace_differential_mul_differential_eq_zero {k : Type u} [Field k]
    [IsAlgClosed k] {H : Type v} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [IsReduced H] {M : Type*} [AddCommGroup M] [Module k M] [Comodule k H M]
    (hconn : geometricallyConnectedCommHopfAlgProperty k (_root_.CommHopfAlgCat.of k H))
    (hsolv : geometricallySolvablePointsCommHopfAlgProperty k (_root_.CommHopfAlgCat.of k H))
    {K : Type*} [CommRing K] [HopfAlgebra k K]
    (hK : unipotentCommHopfAlgProperty k (_root_.CommHopfAlgCat.of k K)) (f : H →ₐc[k] K)
    (x : Derivation k H (Bialgebra.CounitAlgebra k H k))
    (y : Derivation k K (Bialgebra.CounitAlgebra k K k)) :
    LinearMap.trace k M (differential (R := k) (H := H) (M := M) x *
      differential (R := k) (H := H) (M := M) (derivationComp f y)) = 0 := by
  -- The trace is zero by convention if `M` is not finite-dimensional.
  by_cases hM : Module.Finite k M
  swap
  · rw [TauCeti.LinearMap.trace_eq_zero_of_not_finite hM, LinearMap.zero_apply]
  obtain ⟨n, b, hb, hχ⟩ :=
    exists_basis_coefficientMatrix_isUpperTriangular_of_geometricallySolvable (M := M) hconn hsolv
  -- The diagonal coefficients are characters, so they are trivial on the unipotent subgroup.
  have hdiag (i : Fin n) : Bialgebra.CounitAlgebra.algEquivSelf k H k
      (derivationComp f y (coefficientMatrix (C := H) b i i)) = 0 := by
    have h1 : f (coefficientMatrix (C := H) b i i) = 1 :=
      hK.eq_one_of_isGroupLikeElem ((hχ i).map f)
    rw [algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom, h1, y.map_one_eq_zero, map_zero]
  have hentry (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) (i j : Fin n) :
      LinearMap.toMatrix b b (differential (R := k) (H := H) (M := M) d) i j =
        Bialgebra.CounitAlgebra.algEquivSelf k H k (d (coefficientMatrix (C := H) b i j)) := by
    rw [LinearMap.toMatrix_apply, coefficientMatrix_apply, Derivation.apply_matrixCoefficient,
      Basis.coord_apply]
  have htri (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
      (LinearMap.toMatrix b b (differential (R := k) (H := H) (M := M) d)).IsUpperTriangular :=
    fun i j h ↦ by rw [hentry, hb h, map_zero, map_zero]
  rw [LinearMap.trace_eq_matrix_trace k b, LinearMap.toMatrix_mul, Matrix.trace,
    (htri x).diag_mul (htri _)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Pi.mul_apply, Matrix.diag_apply, Matrix.diag_apply, hentry (derivationComp f y), hdiag,
    mul_zero]

/-- **Connected solvable subgroups and their unipotent subgroups are orthogonal for the Killing
form.** Let `B` and `U` be closed subgroups of `G` with `U ⊆ B`, where `B` is reduced, connected and
solvable and `U` is unipotent. Then `Lie B` and `Lie U` are orthogonal for the Killing form of
`Lie G`. In the order on Hopf ideals the inclusion `U ⊆ B` is `J ≤ I`, where `J` cuts out `B` and
`I` cuts out `U`. -/
theorem HopfIdeal.killingForm_eq_zero_of_mem_lieSubalgebra {k H : Type u} [Field k]
    [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    {J I : HopfIdeal k H} [IsReduced (H ⧸ J.toIdeal)]
    (hconn : geometricallyConnectedCommHopfAlgProperty k
      (_root_.CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    (hsolv : geometricallySolvablePointsCommHopfAlgProperty k
      (_root_.CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
    (hI : unipotentCommHopfAlgProperty k (_root_.CommHopfAlgCat.of k (H ⧸ I.toIdeal)))
    (hJI : J ≤ I) {x y : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : Derivation.cotangentLinearEquiv (B := k) x ∈ J.lieSubalgebra (B := k))
    (hy : Derivation.cotangentLinearEquiv (B := k) y ∈ I.lieSubalgebra (B := k)) :
    killingForm k (Dual k (Bialgebra.CotangentSpace k H)) x y = 0 := by
  let _ := Derivation.adjointComodule (R := k) (H := H)
  let _ : Comodule k (H ⧸ J.toIdeal) (Dual k (Bialgebra.CotangentSpace k H)) :=
    Comodule.Corestrict (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal).toCoalgHom
  obtain ⟨x', hx'⟩ := (LieHom.mem_range _ _).mp (J.lieSubalgebra_eq_range (B := k) ▸ hx)
  obtain ⟨y', hy'⟩ := (LieHom.mem_range _ _).mp (I.lieSubalgebra_eq_range (B := k) ▸ hy)
  let f : H ⧸ J.toIdeal →ₐc[k] H ⧸ I.toIdeal := Bialgebra.Quotient.liftBialgHom J.toIdeal
    (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal)
    fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hJI ha)
  have hf : f.comp (Bialgebra.Quotient.mkBialgHom (R := k) J.toIdeal) =
      Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal :=
    Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom ..
  have hy'' : J.quotientLieHom (B := k) (derivationComp f y') =
      Derivation.cotangentLinearEquiv (B := k) y := by
    rw [← hy', quotientLieHom_apply, quotientLieHom_apply, ← hf, derivationComp_comp,
      LinearMap.comp_apply]
  have had {z : Dual k (Bialgebra.CotangentSpace k H)}
      {d : Derivation k (H ⧸ J.toIdeal) (Bialgebra.CounitAlgebra k (H ⧸ J.toIdeal) k)}
      (hd : J.quotientLieHom (B := k) d = Derivation.cotangentLinearEquiv (B := k) z) :
      Comodule.differential (R := k) (H := H ⧸ J.toIdeal) d = LieAlgebra.ad k _ z := by
    refine LinearMap.ext fun w ↦ ?_
    rw [differential_corestrict_adjointComodule, hd, ← Derivation.cotangentDualLieEquiv_apply,
      LieEquiv.symm_apply_apply, LieAlgebra.ad_apply]
  rw [killingForm_apply_apply, ← had hx', ← had hy'', ← Module.End.mul_eq_comp]
  exact Comodule.trace_differential_mul_differential_eq_zero hconn hsolv hI f x' y'

end TauCeti
