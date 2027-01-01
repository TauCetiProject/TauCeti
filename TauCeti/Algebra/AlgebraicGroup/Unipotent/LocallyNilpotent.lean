/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Convolution
import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Comodule
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.BaseChange
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

/-!
# Locally nilpotent actions of a unipotent group

Let `G` be a unipotent affine group over a field `k`, with coordinate Hopf algebra `H`
(`TauCeti.unipotentCommHopfAlgProperty`: every nonzero representation has a nonzero fixed vector).
A linear functional `f` on `H` acts on every representation `M` of `G` by contracting the
coaction (`TauCeti.Comodule.convolutionAction`). If `f` vanishes at `1`, this action is locally
nilpotent: every vector of `M` lies in a finite-dimensional subrepresentation, which has a basis
with upper-unitriangular coefficient matrix, and there `f` acts by a strictly upper-triangular
matrix.

Two kinds of functionals vanish at `1`.

* A tangent vector `d` at the identity. Its action on the regular representation is its
  left-invariant vector field, which is therefore a locally nilpotent derivation of `H`.
* The difference `g - ε` of a rational point `g` and the identity point. So right translation by
  `g` is a locally unipotent automorphism of `H`.

The same holds for points and tangent vectors with values in any commutative `k`-algebra `A`,
that is, for the base change `G_A` with coordinate ring `A ⊗[k] H` over `A`, although `A` need not
be a field. An `A`-linear functional on `A ⊗[k] H` vanishing at `1` acts locally nilpotently on
`A ⊗[k] M` for every representation `M` of `G`: a basis of a finite-dimensional subrepresentation
with upper-unitriangular coefficient matrix stays such a basis after extension of scalars. Hence
every left-invariant vector field of `G_A` is locally nilpotent, and every `A`-point of `G` is
locally unipotent. The statement over `k` is the case `A = k`, read through `k ⊗[k] M ≃ M`.
Likewise, for a homomorphism from `G` to an affine monoid `G'`, for instance the inclusion of a
closed unipotent subgroup, the left-invariant vector field on `G'_A` of the image of an `A`-valued
tangent vector of `G` is locally nilpotent, since `G` acts on the coordinate ring of `G'` by
translation. If `G'` has finite-dimensional Lie algebra, that image is therefore `ad`-nilpotent.

These statements hold in every characteristic, and `G` need not be reduced, connected or of
finite type. In characteristic zero they supply the local-nilpotence hypothesis of the polynomial
exponential `TauCeti.Bialgebra.expPoint` of a tangent vector and the local-unipotence hypothesis
of the logarithm `TauCeti.HopfAlgebra.logPoint` of a point.

## Main declarations

* `TauCeti.unipotentCommHopfAlgProperty.exists_pow_convolutionAction_apply_eq_zero`: a functional
  vanishing at `1` acts locally nilpotently on every representation of a unipotent group.
* `TauCeti.unipotentCommHopfAlgProperty.exists_iterate_leftInvariantDerivation_eq_zero`: the
  left-invariant vector fields of a unipotent group are locally nilpotent.
* `TauCeti.unipotentCommHopfAlgProperty.exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero`:
  the rational points of a unipotent group are locally unipotent.
* `TauCeti.unipotentCommHopfAlgProperty.exists_pow_convolutionAction_baseChange_apply_eq_zero`,
  `exists_iterate_leftInvariantDerivation_baseChange_eq_zero` and
  `exists_pow_rightTranslationAlgHom_baseChange_sub_one_apply_eq_zero` in the same namespace: the
  three statements for the base change of a unipotent group to a commutative algebra.
* `exists_iterate_leftInvariantDerivation_baseChange_derivationComp_eq_zero` in the same namespace:
  the vector fields of a unipotent group are locally nilpotent on every affine monoid to which it
  maps.
* `isNilpotent_ad_derivationComp` in the same namespace: the tangent vectors of a unipotent group
  are `ad`-nilpotent in every affine monoid with finite-dimensional Lie algebra to which it maps.
* `isNilpotent_differential_derivationComp` in the same namespace: the tangent vectors of a
  unipotent group act nilpotently on every finite-dimensional representation of an affine monoid to
  which it maps. `isNilpotent_differential_of_mem_lieSubalgebra` is the case of a closed subgroup.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 14.3 and §14.d.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §§15 and 17.
-/

public section

open WithConv TensorProduct

namespace TauCeti

open Comodule

universe u v w x

namespace unipotentCommHopfAlgProperty

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H]
  (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))
include hH

section Representation

variable {M : Type w} [AddCommGroup M] [Module k M] [Comodule k H M]

/-- **Functionals vanishing at `1` act locally nilpotently after extension of scalars.** Let `M`
be a representation of a unipotent group over a field `k` and `A` a commutative `k`-algebra.
Every vector of `A ⊗[k] M` is killed by a power of the action of an `A`-linear functional `f` on
`A ⊗[k] H` with `f 1 = 0`. -/
theorem exists_pow_convolutionAction_baseChange_apply_eq_zero (A : Type x) [CommRing A]
    [Algebra k A] {f : WithConv (A ⊗[k] H →ₗ[A] A)} (hf : f.ofConv 1 = 0) (x : A ⊗[k] M) :
    letI := Comodule.baseChange (R := k) (H := H) (M := M) A
    ∃ n : ℕ, (convolutionAction (R := A) (C := A ⊗[k] H) (M := A ⊗[k] M) f ^ n) x = 0 := by
  let := Comodule.baseChange (R := k) (H := H) (M := M) A
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨max m n, by
      rw [map_add, Module.End.pow_map_zero_of_le (le_max_left m n) hm,
        Module.End.pow_map_zero_of_le (le_max_right m n) hn, add_zero]⟩
  | tmul a m =>
    -- The vector `m` lies in a finite-dimensional subcomodule `N` with an upper-unitriangular
    -- basis, which stays upper unitriangular over `A`; so the action on `A ⊗[k] N` is nilpotent.
    obtain ⟨N, hN, hm⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := H) (M := M) m
    have : FiniteDimensional k N := hN
    obtain ⟨r, b, hb⟩ := exists_basis_coefficientMatrix_isUpperUnitriangular hH (M := N)
    let := Comodule.baseChange (R := k) (H := H) (M := N) A
    have hbA : (coefficientMatrix (C := A ⊗[k] H) (b.baseChange A)).IsUpperUnitriangular := by
      rw [coefficientMatrix_baseChange]
      exact hb.map (Algebra.TensorProduct.includeRight : H →ₐ[k] A ⊗[k] H)
    obtain ⟨n, hn⟩ := (b.baseChange A).isNilpotent_convolutionAction_of_isUpperUnitriangular hbA hf
    -- The scalar extension of the inclusion of `N` intertwines the actions of `f ^ n`.
    refine ⟨n, ?_⟩
    have h := ((Hom.baseChange A N.subtype).map_convolutionAction (f ^ n)
      (a ⊗ₜ[k] ⟨m, hm⟩)).symm
    rw [map_pow, map_pow, hn] at h
    simpa using h

/-- **Functionals vanishing at `1` act locally nilpotently on the representations of a unipotent
group.** Every vector of a representation of a unipotent group is killed by a power of the action
of a linear functional `f` on the coordinate ring with `f 1 = 0`. -/
theorem exists_pow_convolutionAction_apply_eq_zero {f : WithConv (H →ₗ[k] k)}
    (hf : f.ofConv 1 = 0) (m : M) :
    ∃ n : ℕ, (convolutionAction (R := k) (C := H) (M := M) f ^ n) m = 0 := by
  -- This is the statement after extension of scalars for `A = k`, read through `k ⊗[k] M ≃ M`.
  let := Comodule.baseChange (R := k) (H := H) (M := M) k
  obtain ⟨n, hn⟩ := exists_pow_convolutionAction_baseChange_apply_eq_zero hH k
    (f := baseChangeDual k f)
    (by rw [Algebra.TensorProduct.one_def, baseChangeDual_tmul, hf, zero_smul]) (1 ⊗ₜ[k] m)
  rw [convolutionAction_baseChangeDual, ← LinearMap.baseChange_pow,
    LinearMap.baseChange_tmul] at hn
  exact ⟨n, by simpa using congrArg (TensorProduct.lid k M) hn⟩

end Representation

/-- **The left-invariant vector fields of a unipotent group are locally nilpotent.** For every
tangent vector `d` at the identity of a unipotent group, every function on the group is killed by
a power of the left-invariant derivation of `d`. The characteristic is arbitrary, and the group
need not be reduced or of finite type. -/
theorem exists_iterate_leftInvariantDerivation_eq_zero
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) (h : H) :
    ∃ n, (Bialgebra.leftInvariantDerivation d)^[n] h = 0 :=
  Bialgebra.exists_iterate_leftInvariantDerivation_eq_zero_of_convolutionAction
    (fun _ hf ↦ exists_pow_convolutionAction_apply_eq_zero hH hf) d h

/-- **The rational points of a unipotent group are locally unipotent.** Right translation by a
rational point `g` of a unipotent group is a locally unipotent automorphism of the coordinate
ring: every function is killed by a power of `ρ_g - 1`. The characteristic is arbitrary, and the
group need not be reduced or of finite type. -/
theorem exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero (g : WithConv (H →ₐ[k] k))
    (x : H) :
    ∃ n : ℕ, (((HopfAlgebra.rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0 :=
  HopfAlgebra.exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_of_convolutionAction
    (fun _ hf ↦ exists_pow_convolutionAction_apply_eq_zero hH hf) g x

section BaseChange

variable (A : Type x) [CommRing A] [Algebra k A]

/-- Over a commutative algebra `A` over the base field of a unipotent group with coordinate ring
`H`, the `A`-linear functionals on `A ⊗[k] H` vanishing at `1` act locally nilpotently on the
regular representation of `A ⊗[k] H`. -/
private theorem exists_pow_convolutionAction_baseChange_self_apply_eq_zero
    {f : WithConv (A ⊗[k] H →ₗ[A] A)} (hf : f.ofConv 1 = 0) (x : A ⊗[k] H) :
    ∃ n : ℕ, (convolutionAction (R := A) (C := A ⊗[k] H) (M := A ⊗[k] H) f ^ n) x = 0 := by
  have h := exists_pow_convolutionAction_baseChange_apply_eq_zero hH (M := H) A hf x
  rwa [Comodule.baseChange_self] at h

/-- **The left-invariant vector fields of a base change of a unipotent group are locally
nilpotent.** Let `G` be a unipotent group over a field `k`, with coordinate ring `H`, and `A` a
commutative `k`-algebra. For every tangent vector `d` at the identity of the base change `G_A`,
every element of `A ⊗[k] H` is killed by a power of the left-invariant derivation of `d`. -/
theorem exists_iterate_leftInvariantDerivation_baseChange_eq_zero
    (d : Derivation A (A ⊗[k] H) (Bialgebra.CounitAlgebra A (A ⊗[k] H) A)) (x : A ⊗[k] H) :
    ∃ n, (Bialgebra.leftInvariantDerivation d)^[n] x = 0 :=
  Bialgebra.exists_iterate_leftInvariantDerivation_eq_zero_of_convolutionAction
    (fun _ hf ↦ exists_pow_convolutionAction_baseChange_self_apply_eq_zero hH A hf) d x

/-- **The points of a unipotent group in any commutative algebra are locally unipotent.** Let `G`
be a unipotent group over a field `k`, with coordinate ring `H`, and `A` a commutative
`k`-algebra. Right translation by an `A`-point `g` of the base change `G_A` is a locally
unipotent automorphism of `A ⊗[k] H`: every element is killed by a power of `ρ_g - 1`. -/
theorem exists_pow_rightTranslationAlgHom_baseChange_sub_one_apply_eq_zero
    (g : WithConv (A ⊗[k] H →ₐ[A] A)) (x : A ⊗[k] H) :
    ∃ n : ℕ,
      (((HopfAlgebra.rightTranslationAlgHom (k := A) (H := A ⊗[k] H) g).toLinearMap - 1) ^ n)
        x = 0 :=
  HopfAlgebra.exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero_of_convolutionAction
    (fun _ hf ↦ exists_pow_convolutionAction_baseChange_self_apply_eq_zero hH A hf) g x

variable {A}

/-- **The vector fields of a unipotent subgroup are locally nilpotent on the whole group.** Let
`f : K → H` be the comorphism of a homomorphism from a unipotent group `Spec H` to an affine monoid
`Spec K`, for instance the inclusion of a closed unipotent subgroup. For every `A`-valued tangent
vector `d` of the unipotent group, every element of `A ⊗[k] K` is killed by a power of the
left-invariant derivation of the image of `d`. -/
theorem exists_iterate_leftInvariantDerivation_baseChange_derivationComp_eq_zero
    {K : Type w} [CommRing K] [Bialgebra k K] (f : K →ₐc[k] H)
    (d : Derivation k H (Bialgebra.CounitAlgebra k H A)) (x : A ⊗[k] K) :
    ∃ n, (Bialgebra.leftInvariantDerivation
      (tangentBaseChangeLieEquiv (derivationComp f d)))^[n] x = 0 := by
  rw [f.tangentBaseChangeLieEquiv_derivationComp]
  exact BialgHom.exists_iterate_leftInvariantDerivation_derivationComp_eq_zero _ _
    (exists_iterate_leftInvariantDerivation_baseChange_eq_zero hH A _) x

/-- **The tangent vectors of a unipotent subgroup are `ad`-nilpotent.** Let `f : K → H` be the
comorphism of a homomorphism from a unipotent group `Spec H` to an affine monoid `Spec K` with
finite-dimensional Lie algebra. The image in `Lie(Spec K)(A)` of every `A`-valued tangent vector of
the unipotent group is `ad`-nilpotent. -/
theorem isNilpotent_ad_derivationComp {K : Type w} [CommRing K] [Bialgebra k K]
    [Module.Finite k (Bialgebra.CotangentSpace k K)] (f : K →ₐc[k] H)
    (d : Derivation k H (Bialgebra.CounitAlgebra k H A)) :
    IsNilpotent (LieAlgebra.ad k _ (derivationComp f d)) :=
  Derivation.isNilpotent_ad_of_forall_exists_iterate_leftInvariantDerivation_baseChange_eq_zero
    (exists_iterate_leftInvariantDerivation_baseChange_derivationComp_eq_zero hH f d)

end BaseChange

end unipotentCommHopfAlgProperty

/-- **The tangent vectors of a unipotent group act nilpotently** on every finite-dimensional
representation of an affine monoid to which it maps. Here `f : K → H` is the comorphism of a
homomorphism from the unipotent group `Spec H` to the affine monoid `Spec K`. The field is
arbitrary, and neither needs to be of finite type. -/
theorem unipotentCommHopfAlgProperty.isNilpotent_differential_derivationComp {k : Type u}
    {H : Type v} {K : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing K] [Bialgebra k K]
    (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H)) (f : K →ₐc[k] H)
    (V : Type*) [AddCommGroup V] [Module k V] [Module.Finite k V] [Comodule k K V]
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    IsNilpotent (Comodule.differential (R := k) (H := K) (M := V) (derivationComp f d)) := by
  let _ : Comodule k H V := Comodule.Corestrict f.toCoalgHom
  rw [← LinearMap.ext (Comodule.differential_corestrict V f d)]
  exact isNilpotent_differential_of_finite_of_forall_exists_iterate_leftInvariantDerivation_eq_zero
    (hH.exists_iterate_leftInvariantDerivation_eq_zero d)

/-- **The Lie algebra of a unipotent closed subgroup acts nilpotently** on every finite-dimensional
representation of the ambient group. The field is arbitrary, and neither group needs to be of finite
type. -/
theorem unipotentCommHopfAlgProperty.isNilpotent_differential_of_mem_lieSubalgebra {k : Type u}
    {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H] {I : HopfIdeal k H}
    (hI : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ I.toIdeal)))
    (V : Type*) [AddCommGroup V] [Module k V] [Module.Finite k V] [Comodule k H V]
    {d : Derivation k H (Bialgebra.CounitAlgebra k H k)} (hd : d ∈ I.lieSubalgebra (B := k)) :
    IsNilpotent (Comodule.differential (R := k) (H := H) (M := V) d) := by
  rw [HopfIdeal.lieSubalgebra_eq_range, LieHom.mem_range] at hd
  obtain ⟨d, rfl⟩ := hd
  rw [HopfIdeal.quotientLieHom_apply]
  exact hI.isNilpotent_differential_derivationComp _ V d

end TauCeti
