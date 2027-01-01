/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Orbit
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.SymmetricAlgebra
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import Mathlib.RingTheory.FiniteStability
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.Evaluation
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# The orbit map of a linear form

Let `G = Spec H` be an affine monoid over a commutative semiring `R`, and let `M` be an
`H`-comodule. A linear form `ψ : M → R` is a rational point of the scheme `Spec (Sym M)`, on which
`G` acts. Its orbit map `Sym M → H` is the algebra homomorphism that sends `m : M` to the matrix
coefficient of `ψ` and `m`. The orbit map of the origin is constant, because the action is linear.

Now let `K` be a commutative `R`-algebra. A linear form `ψ` on `K ⊗ M` is a point of `Spec (Sym M)`
with values in `K`, and its orbit map has values in `K ⊗ H`. The value of this orbit map at a point
`g` of `G` with values in `K` is evaluation at `ψ ∘ g`. If `K` is an algebraically closed field and
`H` is of finite type over `R`, then these values determine the orbit map up to nilpotent
elements.

## Main results

* `TauCeti.ComoduleAlgebra.orbitAlgHom_lift_ι`: the orbit map of a linear form on the generators of
  `Sym M`.
* `TauCeti.ComoduleAlgebra.orbitAlgHom_algebraMapInv`: the origin is a fixed point.
* `TauCeti.ComoduleAlgebra.liftEquiv_comp_orbitAlgHom_lift`: the value of the orbit map of `ψ` at a
  point `g` of `G` with values in `K` is evaluation at `ψ ∘ g`.
* `TauCeti.ComoduleAlgebra.symmetricAlgebraHilbertIdeal_coinvariants_le_ker_lift_of_ker_le`: if the
  kernel of the orbit map of `ψ` vanishes at `0`, then `ψ` lies on the zero fibre of the invariant
  quotient.
* `TauCeti.ComoduleAlgebra.isNilpotent_orbitAlgHom_lift_iff`: over an algebraically closed field, a
  polynomial vanishes at every point of the orbit of `ψ` if and only if its image under the orbit
  map is nilpotent.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, I.2.
-/

public section

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

attribute [local instance] symmetricAlgebra

section Linear

variable {R H M : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H] [AddCommMonoid M]
  [Module R M] [Comodule R H M]

/-- The orbit map of a linear form `ψ` sends `m : M` to the matrix coefficient of `ψ` and `m`. -/
@[simp]
theorem orbitAlgHom_lift_ι (ψ : Module.Dual R M) (m : M) :
    orbitAlgHom H (SymmetricAlgebra.lift ψ) (SymmetricAlgebra.ι R M m) =
      Comodule.matrixCoefficient (R := R) (C := H) ψ m := by
  rw [orbitAlgHom_apply, symmetricAlgebra_toComodule]
  let := Comodule.symmetricAlgebra R H M
  rw [← Comodule.Hom.symmetricAlgebraι_apply (H := H), Comodule.matrixCoefficient_map,
    Comodule.Hom.symmetricAlgebraι_toLinearMap, AlgHom.toLinearMap_eq_coe,
    SymmetricAlgebra.lift_comp_ι]

/-- **The origin is a fixed point** of a linear action: its orbit map is evaluation at the origin,
followed by the inclusion of the constants. -/
@[simp]
theorem orbitAlgHom_algebraMapInv :
    orbitAlgHom H (SymmetricAlgebra.algebraMapInv : SymmetricAlgebra R M →ₐ[R] R) =
      (Algebra.ofId R H).comp SymmetricAlgebra.algebraMapInv := by
  have h₀ : (SymmetricAlgebra.algebraMapInv : SymmetricAlgebra R M →ₐ[R] R) =
      SymmetricAlgebra.lift 0 :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun m ↦ by simp [SymmetricAlgebra.algebraMapInv_ι])
  rw [h₀]
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun m ↦ ?_)
  simp [Comodule.matrixCoefficient_def]

/-- **The orbit map at points with values in `K`**. Let `ψ` be a linear form on `K ⊗ M`, and let `g`
be a point of `G = Spec H` with values in `K`. The value at `g` of the orbit map of `ψ` is
evaluation at `ψ ∘ g`. -/
theorem liftEquiv_comp_orbitAlgHom_lift {K : Type*} [CommSemiring K] [Algebra R K] (g : H →ₐ[R] K)
    (ψ : Module.Dual K (K ⊗[R] M)) :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) K
    (AlgHom.liftEquiv R K H K g).comp (orbitAlgHom (K ⊗[R] H) (SymmetricAlgebra.lift ψ)) =
      SymmetricAlgebra.lift (ψ ∘ₗ Comodule.endOfPoint M g) := by
  let := Comodule.baseChange (R := R) (H := H) (M := M) K
  -- For values in `K` itself, the scalar extension of `ψ` is `ψ`.
  have hψ (z : K ⊗[K] (K ⊗[R] M)) :
      Module.Dual.baseChange K ψ z = ψ (TensorProduct.lid K (K ⊗[R] M) z) := by
    induction z with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul s x => simp [mul_comm]
  have key (x : K ⊗[R] M) : AlgHom.liftEquiv R K H K g
      (Comodule.matrixCoefficient (R := K) (C := K ⊗[R] H) ψ x) =
        ψ (Comodule.endOfPoint M g x) := by
    have h := Comodule.cancelBaseChange_endOfPoint_liftEquiv (K := K) g (1 ⊗ₜ[K] x)
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_self_eq_lid, TensorProduct.lid_tmul,
      one_smul] at h
    rw [← Comodule.baseChange_endOfPoint_one_tmul, hψ, h]
  exact SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ by simpa using key x)

end Linear

section Ring

variable {R H M : Type*} [CommRing R] [CommRing H] [Bialgebra R H] [AddCommGroup M] [Module R M]
  [Comodule R H M]

/-- If every function in the kernel of the orbit map of a linear form `ψ` vanishes at `0`, then `ψ`
lies on the zero fibre. Over a field the hypothesis says that `0` lies in the closure of the orbit
of `ψ`. If `R` is not reduced, it is stronger. -/
theorem symmetricAlgebraHilbertIdeal_coinvariants_le_ker_lift_of_ker_le {ψ : Module.Dual R M}
    (h : RingHom.ker (orbitAlgHom H (SymmetricAlgebra.lift ψ) : SymmetricAlgebra R M →+* H) ≤
      RingHom.ker ((SymmetricAlgebra.algebraMapInv : SymmetricAlgebra R M →ₐ[R] R) :
        SymmetricAlgebra R M →+* R)) :
    (coinvariants R H (SymmetricAlgebra R M)).symmetricAlgebraHilbertIdeal ≤
      RingHom.ker (SymmetricAlgebra.lift ψ : SymmetricAlgebra R M →+* R) :=
  Subalgebra.symmetricAlgebraHilbertIdeal_le_ker_iff.2 fun _ hp ↦
    (apply_eq_of_ker_orbitAlgHom_le h hp).trans (Algebra.algebraMap_self_apply _).symm

end Ring

section AlgClosed

variable {R K H M : Type*} [CommRing R] [Field K] [Algebra R K] [IsAlgClosed K] [CommRing H]
  [Bialgebra R H] [Algebra.FiniteType R H] [AddCommGroup M] [Module R M] [Comodule R H M]

/-- **Polynomials that vanish on an orbit.** Let `K` be an algebraically closed field, and let
`G = Spec H` be of finite type. A polynomial vanishes at `ψ ∘ g` for every `g` in `G(K)` if and only
if its image under the orbit map of `ψ` is nilpotent. -/
theorem isNilpotent_orbitAlgHom_lift_iff {ψ : Module.Dual K (K ⊗[R] M)}
    {p : SymmetricAlgebra K (K ⊗[R] M)} :
    letI := Comodule.baseChange (R := R) (H := H) (M := M) K
    IsNilpotent (orbitAlgHom (K ⊗[R] H) (SymmetricAlgebra.lift ψ) p) ↔
      ∀ g : H →ₐ[R] K, SymmetricAlgebra.lift (ψ ∘ₗ Comodule.endOfPoint M g) p = 0 := by
  let := Comodule.baseChange (R := R) (H := H) (M := M) K
  rw [← forall_algHom_apply_eq_zero_iff_isNilpotent (k := K) (K := K),
    ← (AlgHom.liftEquiv R K H K).forall_congr_right]
  exact forall_congr' fun g ↦ by rw [← liftEquiv_comp_orbitAlgHom_lift, AlgHom.comp_apply]

end AlgClosed

end TauCeti.ComoduleAlgebra
