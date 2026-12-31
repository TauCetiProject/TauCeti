/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.Bialgebra.GeometricallyReductive
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.LinearlyReductive.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.PointSeparation
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Representation.Coinvariants
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.NaturalAction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GeometricReductivity
import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear

/-!
# The general linear group is geometrically reductive

Let `k` be an infinite field of any characteristic. This file proves that `GL_n` over `k` is
geometrically reductive: for each finite-dimensional comodule `V` over its coordinate ring and each
nonzero invariant functional `φ` on `V`, some homogeneous invariant of `Sym V` of positive degree
does not vanish at `φ`.

In characteristic zero `GL_n` is linearly reductive. In positive characteristic it is not for `2 ≤
n`, and the invariant comes from `TauCeti.GeneralLinearGroup.exists_mem_fixedPoints_sub_pow_mem`, a
form of the determinant argument of Formanek and Procesi. That theorem lifts a power of an element
`a` of `Sym V` that is invariant modulo an ideal. Here `a = v` with `φ v = 1`, and the ideal is the
kernel of the graded map `Sym V → Sym k` that `φ` induces. The ideal is homogeneous, so one can pass
to the homogeneous component of the invariant.

For the actions of `GL_n` on affine schemes, the consequences are in
`TauCeti.Algebra.Bialgebra.ComoduleAlgebra.GeometricallyReductive.Basic`, and finite generation of
the invariants is `TauCeti.Bialgebra.IsGeometricallyReductive.finiteType_coinvariants`.

## Main results

* `TauCeti.GeneralLinear.isGeometricallyReductive_coordinateHopfAlgebra`: `GL_n` is geometrically
  reductive.
* `TauCeti.GeneralLinear.isGeometricallyReductive_tensorProduct_coordinateHopfAlgebra`: the same for
  the base change of `GL_n` from a commutative ring to an infinite field.

## References

* E. Formanek, C. Procesi, *Mumford's conjecture for the general linear group*, Adv. Math. 19
  (1976).
* W. J. Haboush, *Reductive groups are geometrically reductive*, Annals of Mathematics 102 (1975).
-/

public section

open WithConv Matrix TauCeti.ComoduleAlgebra

namespace TauCeti.GeneralLinear

universe u

variable {k : Type u} [Field k] {n : ℕ}

attribute [local instance] ComoduleAlgebra.symmetricAlgebra

/-- The group `GL_n` is geometrically reductive over an infinite field of characteristic `p > 0`. -/
private theorem isGeometricallyReductive_coordinateHopfAlgebra_of_charP [Infinite k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    Bialgebra.IsGeometricallyReductive k (coordinateHopfAlgebra k n) := by
  refine .of_forall_exists_lift_ne_zero fun V _ _ _ _ φ h0 hφ ↦ ?_
  obtain ⟨v, hv⟩ := LinearMap.surjective h0 1
  -- `GL_n(k)` acts on `Sym V` by algebra automorphisms.
  let ρ : GL (Fin n) k →* (SymmetricAlgebra k V →ₐ[k] SymmetricAlgebra k V) :=
    (rationalPointAct k (coordinateHopfAlgebra k n) _).comp (pointsMulEquiv n).symm.toMonoidHom
  let : MulSemiringAction (GL (Fin n) k) (SymmetricAlgebra k V) :=
    .compHom _ ((AlgEquiv.algHomUnitsEquiv k _).toMonoidHom.comp ρ.toHomUnits)
  have hsmul (g : GL (Fin n) k) (a : SymmetricAlgebra k V) :
      g • a = rationalPointAct k (coordinateHopfAlgebra k n) _ (generalLinearToPoint n g) a := by
    -- The action is the restriction along `ρ` of the action of the automorphisms.
    refine (AlgEquiv.algHomUnitsEquiv_comp_toHomUnits_apply ρ g a).trans ?_
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, pointsMulEquiv_symm_apply]
  have : SMulCommClass (GL (Fin n) k) k (SymmetricAlgebra k V) :=
    ⟨fun g c a ↦ by simp only [hsmul, map_smul]⟩
  -- The functional `φ` is a comodule morphism to the trivial comodule `k`. So the graded algebra
  -- map `θ : Sym V → Sym k` that it induces is equivariant, and `θ v` is invariant.
  let : Comodule k (coordinateHopfAlgebra k n) k := Comodule.trivial
  let f : Comodule.Hom k (coordinateHopfAlgebra k n) V k :=
    { toLinearMap := φ
      map_coact := LinearMap.ext fun v ↦ by simpa [LinearMap.rTensor_def] using hφ v }
  let θ : SymmetricAlgebra k V →ₐ[k] SymmetricAlgebra k k := SymmetricAlgebra.map k φ
  have hfix : θ (SymmetricAlgebra.ι k V v) ∈
      coinvariants k (coordinateHopfAlgebra k n) (SymmetricAlgebra k k) := by
    rw [SymmetricAlgebra.map_apply_ι]
    exact ι_mem_coinvariants_symmetricAlgebra
      (Comodule.mem_fixedSubcomodule.2 (Comodule.trivial_coact_apply _))
  have hJ (g : GL (Fin n) k) :
      g • SymmetricAlgebra.ι k V v - SymmetricAlgebra.ι k V v ∈ RingHom.ker θ.toRingHom := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, hsmul,
      θ.map_rationalPointAct f.coact_map_symmetricAlgebra,
      rationalPointAct_apply_of_mem_coinvariants hfix, sub_self]
  obtain ⟨N, hN, F, hF, hFv⟩ := GeneralLinearGroup.exists_mem_fixedPoints_sub_pow_mem p
    (by simpa only [hsmul, rationalPointAct_apply] using exists_eval_eq_det_pow_mul_lift _) hJ
  rw [RingHom.sub_mem_ker_iff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow,
    SymmetricAlgebra.map_apply_ι, hv] at hFv
  have hFco : F ∈ coinvariants k (coordinateHopfAlgebra k n) (SymmetricAlgebra k V) :=
    mem_coinvariants_iff_forall_matrixAction.2 fun g ↦ by
      rw [← GeneralLinearGroup.rationalPointAct_generalLinearToPoint_apply, ← hsmul]
      exact FixedPoints.mem_subalgebra.1 hF g
  -- The component of `F` in degree `N` is invariant and has the same image `ι 1 ^ N` under `θ`.
  refine ⟨N, hN, _, decompose_mem_coinvariants_symmetricAlgebra hFco N, SetLike.coe_mem _, ?_⟩
  have hN' : SymmetricAlgebra.ι k k 1 ^ N ∈ SymmetricAlgebra.homogeneousSubmodule k k N :=
    Submodule.pow_mem_pow _ (LinearMap.mem_range_self _ _) N
  have h := congrArg (SymmetricAlgebra.lift LinearMap.id) (SymmetricAlgebra.map_decompose φ F N)
  rw [SymmetricAlgebra.lift_map_apply, LinearMap.id_comp, hFv,
    DirectSum.decompose_of_mem_same _ hN'] at h
  simp [h]

/-- **`GL_n` is geometrically reductive** over an infinite field of any characteristic. In
characteristic zero it is linearly reductive. In positive characteristic this is the case of `GL_n`
in Haboush's theorem. -/
theorem isGeometricallyReductive_coordinateHopfAlgebra [Infinite k] :
    Bialgebra.IsGeometricallyReductive k (coordinateHopfAlgebra k n) := by
  obtain ⟨p, hp⟩ := CharP.exists k
  obtain hp' | rfl := CharP.char_is_prime_or_zero k p
  · have : Fact p.Prime := ⟨hp'⟩
    exact isGeometricallyReductive_coordinateHopfAlgebra_of_charP p
  · have := CharP.charP_to_charZero k
    exact ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k n)).isGeometricallyReductive

open scoped TensorProduct in
/-- **The base change of `GL_n` to an infinite field is geometrically reductive.** Here `GL_n` is
defined over any commutative ring `R`, for example a finite field or the integers. -/
theorem isGeometricallyReductive_tensorProduct_coordinateHopfAlgebra {R : Type u} [CommRing R]
    (K : Type u) [Field K] [Algebra R K] [Infinite K] :
    Bialgebra.IsGeometricallyReductive K (K ⊗[R] coordinateHopfAlgebra R n) :=
  let e := coordinateHopfAlgebraBaseChangeIso R K n
  BialgHom.isGeometricallyReductive_of_injective e.hom.hom
    (CategoryTheory.ConcreteCategory.bijective_of_isIso e.hom).injective
    isGeometricallyReductive_coordinateHopfAlgebra

end TauCeti.GeneralLinear
