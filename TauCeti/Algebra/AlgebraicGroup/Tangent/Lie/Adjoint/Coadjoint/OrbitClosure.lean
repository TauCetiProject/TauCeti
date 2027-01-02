/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Coadjoint.Points
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.GeometricallyReductive.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Orbit
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.GeometricallyReductive.OrbitClosure

/-!
# The geometric points of the coadjoint nilpotent cone

Let `G = Spec H` be an affine group over a commutative ring `R` whose augmentation cotangent space
is finite projective, with Lie algebra `𝔤`. The coadjoint nilpotent cone
`TauCeti.coadjointNilpotentConeIdeal` is the scheme-theoretic zero fibre of the quotient map
`𝔤* → 𝔤* // G`. Let `K` be a field that is flat over `R`, for example an extension of a field `R`,
such that `G_K` is geometrically reductive. A covector `ψ` with values in `K` lies on the cone if
and only if the closure of its coadjoint orbit contains `0`. This file proves two forms of this
statement. The first uses the kernel of the orbit map, whose zero locus is the orbit closure by
`TauCeti.ComoduleAlgebra.orbitClosure_eq_zeroLocus_ker_orbitAlgHom`. The second is for an
algebraically closed field `K`, and uses the orbit of `ψ` under the group `G(K)`.

## Main results

* `TauCeti.mem_coadjointNilpotentConePoints_iff_ker_orbitAlgHom_le` and
  `TauCeti.mem_coadjointNilpotentConePoints_iff_forall_algHom`: a covector lies on the cone if and
  only if the closure of its orbit contains `0`.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 1, §2 and Appendix 1.C.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, Section VIII.2.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v

attribute [local instance] Derivation.adjointComodule ComoduleAlgebra.symmetricAlgebra

section Field

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {K : Type*} [Field K] [Algebra R K] [Module.Flat R K]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

/-- **The coadjoint nilpotent cone and orbit closures.** Let `G_K` be geometrically reductive. A
covector `ψ` with values in the field `K` lies on the coadjoint nilpotent cone if and only if the
closure of its orbit contains `0`: every polynomial function in the kernel of the orbit map of `ψ`
vanishes at `0`. -/
theorem mem_coadjointNilpotentConePoints_iff_ker_orbitAlgHom_le
    (hH : Bialgebra.IsGeometricallyReductive K (K ⊗[R] H)) {ψ : Module.Dual K (K ⊗[R] 𝔤)} :
    letI := Comodule.baseChange (R := R) (H := H) (M := 𝔤) K
    ψ ∈ coadjointNilpotentConePoints R H K ↔
      RingHom.ker (ComoduleAlgebra.orbitAlgHom (K ⊗[R] H) (SymmetricAlgebra.lift ψ) :
          SymmetricAlgebra K (K ⊗[R] 𝔤) →+* K ⊗[R] H) ≤
        RingHom.ker ((SymmetricAlgebra.algebraMapInv : SymmetricAlgebra K (K ⊗[R] 𝔤) →ₐ[K] K) :
          SymmetricAlgebra K (K ⊗[R] 𝔤) →+* K) := by
  rw [mem_coadjointNilpotentConePoints_iff_le_ker, coadjointNilpotentConeIdeal_def,
    coadjointInvariantPolynomials_def,
    hH.symmetricAlgebraHilbertIdeal_le_ker_lift_iff_ker_orbitAlgHom_le]

end Field

section GeometricPoints

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Algebra.FiniteType R H] [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {K : Type*} [Field K] [Algebra R K] [Module.Flat R K] [IsAlgClosed K]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

/-- **The geometric points of the coadjoint nilpotent cone.** Let `K` be an algebraically closed
field that is flat over `R`, and let `G = Spec H` be of finite type with `G_K` geometrically
reductive. A covector `ψ` with values in `K` lies on the coadjoint nilpotent cone if and only if `0`
lies in the Zariski closure of its orbit under `G(K)`: every polynomial function that vanishes at
`ψ ∘ Ad(g)` for all `g` in `G(K)` vanishes at `0`. -/
theorem mem_coadjointNilpotentConePoints_iff_forall_algHom
    (hH : Bialgebra.IsGeometricallyReductive K (K ⊗[R] H)) {ψ : Module.Dual K (K ⊗[R] 𝔤)} :
    ψ ∈ coadjointNilpotentConePoints R H K ↔
      ∀ p : SymmetricAlgebra K (K ⊗[R] 𝔤),
        (∀ g : H →ₐ[R] K, SymmetricAlgebra.lift (ψ ∘ₗ Comodule.endOfPoint 𝔤 g) p = 0) →
          SymmetricAlgebra.algebraMapInv p = 0 := by
  rw [mem_coadjointNilpotentConePoints_iff_le_ker, coadjointNilpotentConeIdeal_def,
    coadjointInvariantPolynomials_def,
    hH.symmetricAlgebraHilbertIdeal_le_ker_lift_iff_forall_algHom]

end GeometricPoints

end TauCeti
