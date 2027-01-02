/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Tangent.Vector
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Tangent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Connected
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.Tangent.Rigidity
import TauCeti.Algebra.Group.UniqueProds.TorsionFree

/-!
# Tangent vectors of a torus determine homomorphisms, conjugations and cocharacters

Let `π : H → R[X]` be the homomorphism of coordinate rings of a homomorphism `D(X) → G`, where `G`
is an affine group and `D(X)` is the diagonalizable group with character group `X`. An additive map
`c : X → R` gives a tangent vector `BialgHom.tangentVector π c` of `G`, which differentiates the
character `x` of `D(X)` to `c x`.

A rational point `g` of `G` that acts on `D(X)` through an endomorphism `w` of `X` acts on these
tangent vectors by `c ↦ c ∘ w`. Over a field of characteristic zero a homomorphism from a connected
group is determined by its differential, so for a torus `D(X)` the converse holds: whether `g`
normalizes the torus, and how it acts on the characters, can be read off from the adjoint action of
`g` on the tangent vectors. For the same reason, a cocharacter of `G` whose tangent vector is
tangent to a closed subgroup `D(X)` takes values in `D(X)`.

## Main results

* `BialgHom.tangentVector_left_inj`: a homomorphism from a torus is determined by its tangent vectors.
* `BialgHom.conjugatesBy_iff_forall_basePointsRepresentation_tangentVector`: a point acts on a torus
  through `w` exactly when it acts on the tangent vectors by `c ↦ c ∘ w`.
* `BialgHom.exists_cocharacter_eq_of_cotangentLinearEquiv_tangentVector_eq`: a cocharacter of `G`
  whose tangent vector is tangent to `D(X)` is a cocharacter of `D(X)`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., §7.1 (subgroups and their Lie algebras in
  characteristic zero) and §8.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 12.
-/

public section

open CategoryTheory Module TauCeti TauCeti.DiagonalizableGroup

universe u

namespace BialgHom

attribute [local instance] Derivation.adjointComodule

variable {k H X : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [Module.Finite ℤ X] [Module.IsTorsionFree ℤ X]
  {π : H →ₐc[k] MonoidAlgebra k (Multiplicative X)}

/-- **A homomorphism from a torus is determined by its tangent vectors** in characteristic zero: two
homomorphisms `D(X) → G` with the same differentials agree, if `X` is finitely generated and torsion
free. -/
@[simp]
theorem tangentVector_left_inj {π' : H →ₐc[k] MonoidAlgebra k (Multiplicative X)} :
    tangentVector π = tangentVector π' ↔ π = π' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have : Group.FG (Multiplicative X) :=
    AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp inferInstance)
  have : Algebra.FiniteType k (CommHopfAlgCat.of k (MonoidAlgebra k (Multiplicative X))) :=
    inferInstanceAs (Algebra.FiniteType k (MonoidAlgebra k (Multiplicative X)))
  refine congrArg CommHopfAlgCat.Hom.hom
    (_root_.CommHopfAlgCat.Hom.eq_of_derivationCompLieHom_eq_of_geometricallyConnected
      (DiagonalizableGroup.geometricallyConnected_coordinateRing k
        (FGCommGrpCat.of (Multiplicative X)))
      (CommHopfAlgCat.ofHom π) (CommHopfAlgCat.ofHom π') (LieHom.ext fun d ↦ ?_))
  obtain ⟨c, rfl⟩ := (tangentLinearEquiv k X k).symm.surjective d
  simpa using congrArg (Derivation.cotangentLinearEquiv (B := k)) (LinearMap.congr_fun h c)

/-- **The action of a rational point on a torus is determined by its adjoint action on the tangent
vectors**, in characteristic zero: `g` acts on the characters of `D(X)` through `w` if and only if
`Ad(g)` sends the tangent vector that differentiates `x` to `c x` to the one that differentiates `x`
to `c (w x)`. -/
theorem conjugatesBy_iff_forall_basePointsRepresentation_tangentVector
    [Module.Finite k (Bialgebra.CotangentSpace k H)] {g : WithConv (H →ₐ[k] k)} {w : X →+ X} :
    π.ConjugatesBy g w.toMultiplicative ↔ ∀ c : X →ₗ[ℤ] k,
      Comodule.basePointsRepresentation (H := H) (Dual k (Bialgebra.CotangentSpace k H)) g
        (tangentVector π c) = tangentVector π (c ∘ₗ w.toIntLinearMap) := by
  refine ⟨fun h c ↦ h.basePointsRepresentation_tangentVector c, fun h ↦ ?_⟩
  rw [conjugatesBy_iff_comp_pointConjugationBialgEquiv, ← tangentVector_left_inj]
  refine LinearMap.ext fun c ↦ ?_
  rw [← basePointsRepresentation_tangentVector, h, tangentVector_mapDomainBialgHom_comp]

omit [Module.Finite ℤ X] [Module.IsTorsionFree ℤ X] in
/-- **A cocharacter of `G` whose tangent vector is tangent to a closed subgroup `D(X)` is a
cocharacter of `D(X)`**, in characteristic zero. In particular, if the tangent vector differentiates
each character `x` to `c x`, then the numbers `c x` are integers. -/
theorem exists_cocharacter_eq_of_cotangentLinearEquiv_tangentVector_eq
    (hπ : Function.Surjective π) {l : H →ₐc[k] LaurentPolynomial k} {c : X →ₗ[ℤ] k}
    (h : Derivation.cotangentLinearEquiv (B := k) (tangentVector π c) =
      derivationComp (B := k) l (MultiplicativeGroup.tangentLinearEquiv.symm 1)) :
    ∃ β : X →ₗ[ℤ] ℤ, π.cocharacter β.toAddMonoidHom.toMultiplicative = l ∧
      c = Algebra.linearMap ℤ k ∘ₗ β := by
  -- The differential of `l` takes values in the Lie algebra of `D(X)`, so `l` factors through it.
  obtain ⟨g, hg⟩ := (HopfIdeal.exists_mkQuotient_comp_eq_iff_range_derivationCompLieHom_le
    (MultiplicativeGroup.geometricallyConnectedCommHopfAlgProperty_laurentPolynomial k)
    (HopfIdeal.kerOfSurjective π hπ) (CommHopfAlgCat.ofHom l)).mpr <| by
      intro z hz
      obtain ⟨d, rfl⟩ := (LieHom.mem_range _ _).mp hz
      have hd : d = MultiplicativeGroup.tangentLinearEquiv d •
          (MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1 := by
        rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
      rw [derivationCompLieHom_apply, CommHopfAlgCat.hom_ofHom, hd, map_smul, ← h,
        cotangentLinearEquiv_tangentVector]
      exact Submodule.smul_mem _ _ <| HopfIdeal.derivationComp_mem_lieSubalgebra_of_forall_eq_zero
        (fun _ ↦ (HopfIdeal.mem_kerOfSurjective π hπ).mp) _
  obtain ⟨β, hβ⟩ := (exists_cocharacter_eq_iff hπ (l := l)).mpr fun x hx ↦ by
    have hx' := (CommHopfAlgCat.mkQuotient_eq_zero_iff (CommHopfAlgCat.of k H)
      (HopfIdeal.kerOfSurjective π hπ) x).mpr ((HopfIdeal.mem_kerOfSurjective π hπ).mpr hx)
    have hgx := DFunLike.congr_fun (congrArg CommHopfAlgCat.Hom.hom hg) x
    rw [CommHopfAlgCat.hom_comp, comp_apply, hx', map_zero] at hgx
    exact hgx.symm
  refine ⟨(AddMonoidHom.toMultiplicative.symm β).toIntLinearMap, hβ, LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := hπ (MonoidAlgebra.single (.ofAdd x) 1)
  have h' := congrArg (fun d ↦ Bialgebra.CounitAlgebra.algEquivSelf k H k (d y)) h
  rw [← hβ] at h'
  simp only [cotangentLinearEquiv_tangentVector, algEquivSelf_derivationComp_apply, coe_toAlgHom,
    hy, algEquivSelf_tangentLinearEquiv_symm_single,
    algEquivSelf_derivationComp_cocharacter _ _ _ hy] at h'
  simpa [pairing_def] using h'

end BialgHom
