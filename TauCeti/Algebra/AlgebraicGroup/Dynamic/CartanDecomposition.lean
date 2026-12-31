/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import TauCeti.Algebra.Bialgebra.Hom.CodRestrictOfInjective

/-!
# Cartan decompositions over valuation rings

Let `D(X) → G` be a homomorphism from a diagonalizable group to an affine monoid scheme over a
commutative ring `k`. The main case is that `G` is an affine group over a field, for example `GLₙ`
with its diagonal torus
(`TauCeti.GeneralLinear.hasCartanDecomposition_diagonalTorusCoordinateMap`). Let `V` be a valuation
ring of a field `K`, and an algebra over `k`. The Cartan decomposition says that
`G(K) = G(V) D(X)(K) G(V)`. This file defines the property that this holds for all such `K` and
`V`.

The Hilbert–Mumford criterion is for an action of a group `G` of finite type on an affine scheme of
finite type over an algebraically closed field. This property is the only other condition on `G`:
the criterion does not ask that `G` is reductive. There a point of `G(K)` describes a specialization
in an orbit, and the decomposition replaces this point by a point of the torus. The proof uses that
`X` is finitely generated, and one can always arrange this
(`BialgHom.HasCartanDecomposition.exists_subgroup_fg`). The valuation rings are arbitrary, so the
property covers also the valuations of rank more than one.

## Main definitions

* `BialgHom.HasCartanDecomposition`: the Cartan decomposition over all valuation rings that are
  algebras over the base.

## Main results

* `BialgHom.hasCartanDecomposition_id`: a diagonalizable group has a Cartan decomposition.
* `BialgHom.HasCartanDecomposition.comp`: the image of a Cartan decomposition under a homomorphism
  that is surjective on points with values in fields. The case of an isomorphism is
  `BialgHom.HasCartanDecomposition.comp_bialgEquiv`.
* `BialgHom.HasCartanDecomposition.exists_subgroup_fg`: if `G` is of finite type, then the character
  group in a Cartan decomposition can be replaced by a finitely generated subgroup.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 2, §1.
* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local*, Publ. Math. IHÉS 41 (1972), §4.4, for
  real-valued valuations.
-/

public section

open WithConv

universe u v w

namespace BialgHom

variable {k : Type u} {H : Type v} {X : Type w} [CommSemiring k] [CommSemiring H]
  [Bialgebra k H] [CommGroup X]

/-- Let `π` present a homomorphism `D(X) → G = Spec H` from a diagonalizable group. The pair has a
**Cartan decomposition** if `G(K) = G(V) D(X)(K) G(V)` for each valuation subring `V` of a field `K`
such that `V` is an algebra over the base. The fields `K` are in the universe of `H`, which contains
the residue fields of `G`. -/
def HasCartanDecomposition (π : H →ₐc[k] MonoidAlgebra k X) : Prop :=
  ∀ (K : Type v) [Field K] [Algebra k K] (V : ValuationSubring K) [Algebra k V]
    [IsScalarTower k V K] (g : WithConv (H →ₐ[k] K)),
    ∃ (a b : WithConv (H →ₐ[k] V)) (d : WithConv (MonoidAlgebra k X →ₐ[k] K)),
      g = AlgHom.mapValue (IsScalarTower.toAlgHom k V K) a * mapDomain π d *
        AlgHom.mapValue (IsScalarTower.toAlgHom k V K) b

variable {π : H →ₐc[k] MonoidAlgebra k X}

theorem hasCartanDecomposition_iff :
    π.HasCartanDecomposition ↔
      ∀ (K : Type v) [Field K] [Algebra k K] (V : ValuationSubring K) [Algebra k V]
        [IsScalarTower k V K] (g : WithConv (H →ₐ[k] K)),
        ∃ (a b : WithConv (H →ₐ[k] V)) (d : WithConv (MonoidAlgebra k X →ₐ[k] K)),
          g = AlgHom.mapValue (IsScalarTower.toAlgHom k V K) a * mapDomain π d *
            AlgHom.mapValue (IsScalarTower.toAlgHom k V K) b :=
  Iff.rfl

/-- If the points of `D(X)` with values in fields give all points of `G`, then `D(X) → G` has a
Cartan decomposition. -/
theorem hasCartanDecomposition_of_surjective (h : ∀ (K : Type v) [Field K] [Algebra k K],
    Function.Surjective (mapDomain π : WithConv (MonoidAlgebra k X →ₐ[k] K) → _)) :
    π.HasCartanDecomposition :=
  fun K _ _ _ _ _ g ↦ by
    obtain ⟨d, rfl⟩ := h K g
    exact ⟨1, 1, d, by rw [map_one, one_mul, mul_one]⟩

/-- Let `D(X) → G` have a Cartan decomposition, and let `f` present a homomorphism `G → G'` that is
surjective on points with values in fields, for example an isomorphism. Then the composition
`D(X) → G'` has a Cartan decomposition. -/
theorem HasCartanDecomposition.comp (hπ : π.HasCartanDecomposition) {H' : Type v}
    [CommSemiring H'] [Bialgebra k H'] (f : H' →ₐc[k] H)
    (hf : ∀ (K : Type v) [Field K] [Algebra k K],
      Function.Surjective (mapDomain f : WithConv (H →ₐ[k] K) → _)) :
    (π.comp f).HasCartanDecomposition :=
  fun K _ _ V _ _ g ↦ by
    obtain ⟨g, rfl⟩ := hf K g
    obtain ⟨a, b, d, rfl⟩ := hπ K V g
    exact ⟨mapDomain f a, mapDomain f b, d, by
      simp only [map_mul, mapDomain_comp, MonoidHom.comp_apply, mapDomain_mapValue_apply]⟩

/-- If `D(X) → G` has a Cartan decomposition, then so has its composition with an isomorphism from
`G` to `G'`. -/
theorem HasCartanDecomposition.comp_bialgEquiv (hπ : π.HasCartanDecomposition) {H' : Type v}
    [CommSemiring H'] [Bialgebra k H'] (e : H' ≃ₐc[k] H) :
    (π.comp e.toBialgHom).HasCartanDecomposition :=
  hπ.comp _ fun _ _ _ g ↦ ⟨e.mapDomainMulEquiv.symm g, by
    rw [← BialgEquiv.mapDomainMulEquiv_apply, MulEquiv.apply_symm_apply]⟩

/-- **The character group can be finitely generated.** Let `G` be of finite type and let `D(X) → G`
have a Cartan decomposition. Then `D(X) → G` factors through the quotient `D(Y)` of `D(X)` for a
finitely generated subgroup `Y` of `X`, and `D(Y) → G` has a Cartan decomposition. -/
theorem HasCartanDecomposition.exists_subgroup_fg [Algebra.FiniteType k H]
    (hπ : π.HasCartanDecomposition) :
    ∃ (Y : Subgroup X) (π' : H →ₐc[k] MonoidAlgebra k Y), Group.FG Y ∧
      (MonoidAlgebra.mapDomainBialgHom k Y.subtype).comp π' = π ∧ π'.HasCartanDecomposition := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
  -- The subgroup is generated by the exponents in the values of `π` at the generators of `H`.
  let E : Finset X := s.biUnion fun h ↦ (π h).coeff.support
  let Y := Subgroup.closure (E : Set X)
  let i := MonoidAlgebra.mapDomainBialgHom k Y.subtype
  have hi : Function.Injective i := MonoidAlgebra.mapDomain_injective Y.subtype_injective
  have hE {h : H} (hh : h ∈ s) {x : X} (hx : x ∈ (π h).coeff.support) : x ∈ Y :=
    Subgroup.subset_closure (Finset.mem_biUnion.mpr ⟨h, hh, hx⟩)
  have hgen : (s : Set H) ⊆ (i : MonoidAlgebra k Y →ₐ[k] MonoidAlgebra k X).range.comap
      (π : H →ₐ[k] MonoidAlgebra k X) := fun h hh ↦
    -- By definition, the values of `i` are those of `MonoidAlgebra.mapDomain`.
    ⟨MonoidAlgebra.comapDomain Y.subtype Y.subtype_injective (π h),
      MonoidAlgebra.mapDomain_comapDomain (fun x hx ↦ ⟨⟨x, hE hh hx⟩, rfl⟩) _⟩
  have hrange (h : H) : π h ∈ (i : MonoidAlgebra k Y →ₐ[k] MonoidAlgebra k X).range :=
    Algebra.adjoin_le hgen (by rw [hs]; trivial)
  refine ⟨Y, π.codRestrictOfInjective i hi hrange, Subgroup.isMulFG_iff.mpr ⟨E, rfl⟩,
    codRestrictOfInjective_comp _ _ _ _, fun K _ _ V _ _ g ↦ ?_⟩
  obtain ⟨a, b, d, rfl⟩ := hπ K V g
  refine ⟨a, b, mapDomain i d, ?_⟩
  rw [← MonoidHom.comp_apply, ← mapDomain_comp, codRestrictOfInjective_comp]

/-- A diagonalizable group has a Cartan decomposition for itself. -/
theorem hasCartanDecomposition_id {k : Type u} [CommSemiring k] :
    (BialgHom.id k (MonoidAlgebra k X)).HasCartanDecomposition :=
  hasCartanDecomposition_of_surjective fun K _ _ g ↦ ⟨g, by simp⟩

end BialgHom
