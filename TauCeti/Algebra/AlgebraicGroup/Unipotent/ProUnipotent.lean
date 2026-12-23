/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Injective
public import TauCeti.Algebra.HopfAlgebra.Subalgebra
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Morphism
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Descent

/-!
# Pro-unipotent groups are unipotent

Let `G` be an affine group over a field `k`, with coordinate Hopf algebra `H`. Call `G`
*pro-unipotent* when `H` is the directed union of Hopf subalgebras `Aᵢ` such that each quotient
`Spec Aᵢ` is unipotent. This file shows that a pro-unipotent group is unipotent in the comodule
sense of `TauCeti.unipotentCommHopfAlgProperty`: every nonzero representation has a nonzero fixed
vector. The converse is immediate, since quotients of unipotent groups are unipotent
(`TauCeti.unipotentCommHopfAlgProperty.of_injective`), so the two notions agree for affine groups
of arbitrary type.

The argument is local. A finite-dimensional representation `M` of `G` only involves the finitely
many entries of its coefficient matrix in a basis. If these lie in the image of an injective
morphism `A → H` of Hopf algebras, the coaction of `M` descends to an `A`-coaction
(`Module.Basis.existsUnique_comoduleFactor_iff`), and a vector fixed by the quotient `Spec A` is
fixed by `G`. So `H` is unipotent as soon as every finite subset of `H` lies in the image of a
unipotent Hopf algebra (`TauCeti.unipotentCommHopfAlgProperty_of_forall_finset`). Since every
finite subset lies in a finitely generated Hopf subalgebra
(`CommHopfAlgCat.exists_finiteType_injective_range_contains`), an affine group is unipotent
exactly when all of its algebraic quotients are
(`TauCeti.unipotentCommHopfAlgProperty_iff_forall_finiteType`).

Together with the vanishing criterion for unipotent groups, this detects the trivial group among
pro-unipotent groups by its additive characters: if `G` is pro-unipotent and `H¹(G, k) = 0`,
then `H = k` (`TauCeti.algebraMap_bijective_of_directed_of_isZero_cohomology_one`). Unipotence
cannot be dropped: the multiplicative group has `H¹(𝔾_m, k) = 0`, as `k[t, t⁻¹]` has no nonzero
primitive element, but its coordinate ring is not `k`.

## Main results

* `TauCeti.unipotentCommHopfAlgProperty_of_forall_finset`: a commutative Hopf algebra each of whose
  finite subsets lies in the image of an injective unital coalgebra morphism from a unipotent Hopf
  algebra is unipotent.
* `TauCeti.unipotentCommHopfAlgProperty_of_directed`: a directed union of unipotent Hopf
  subalgebras is unipotent.
* `TauCeti.unipotentCommHopfAlgProperty_iff_forall_finiteType`: an affine group is unipotent
  exactly when its algebraic quotients are unipotent.
* `TauCeti.algebraMap_bijective_of_directed_of_isZero_cohomology_one`: a pro-unipotent group with
  `H¹(G, k) = 0` is trivial.

## References

* J. S. Milne, *Algebraic Groups* (2017), 6.45, p. 135, and Corollary 14.7, p. 282.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

namespace TauCeti

open Comodule

universe u v w

variable {k : Type u} [Field k]

section General

variable {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- **Unipotence is a local property.** If every finite subset of a commutative Hopf algebra `H`
over a field lies in the image of an injective coalgebra morphism `f : A → H` with `f 1 = 1` from a
unipotent commutative Hopf algebra `A`, for instance an injective morphism of Hopf algebras, then
`H` is unipotent. A finite-dimensional `H`-comodule descends to such an `A` containing the entries
of its coefficient matrix, and a vector fixed by `A` is fixed by `H`. -/
theorem unipotentCommHopfAlgProperty_of_forall_finset
    (h : ∀ s : Finset H, ∃ (A : _root_.CommHopfAlgCat.{w} k) (f : A →ₗc[k] H),
      Function.Injective f ∧ f 1 = 1 ∧ unipotentCommHopfAlgProperty k A ∧
        (s : Set H) ⊆ Set.range f) :
    unipotentCommHopfAlgProperty k (_root_.CommHopfAlgCat.of k H) := by
  classical
  refine (unipotentCommHopfAlgProperty_iff k _).mpr fun M _ _ _ _ _ ↦ ?_
  let b := Module.finBasis k M
  obtain ⟨A, f, hf, hf1, hA, hs⟩ :=
    h (Finset.univ.image fun ij : Fin _ × Fin _ ↦ coefficientMatrix (C := H) b ij.1 ij.2)
  -- The entries of the coefficient matrix lie in the image of `A`, so the coaction descends.
  obtain ⟨σ, hσ, -⟩ := (b.existsUnique_comoduleFactor_iff f hf).mpr fun i j ↦
    hs (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))
  let := σ
  obtain ⟨v, hv, hvc⟩ :=
    hasNonzeroFixedVector_iff.mp ((unipotentCommHopfAlgProperty_iff k A).mp hA M)
  refine hasNonzeroFixedVector_iff.mpr ⟨v, hv, ?_⟩
  rw [← LinearMap.congr_fun hσ v, LinearMap.comp_apply, hvc, LinearMap.lTensor_tmul]
  simp [hf1]

/-- **A directed union of unipotent Hopf subalgebras is unipotent.** If a commutative Hopf algebra
`H` over a field is the directed union of Hopf subalgebras `Aᵢ`, each unipotent, then `H` is
unipotent: a pro-unipotent affine group is unipotent. -/
theorem unipotentCommHopfAlgProperty_of_directed {ι : Type*} [Nonempty ι]
    {A : ι → Subalgebra k H} (hA : ∀ i, (A i).IsHopfSubalgebra) (hdir : Directed (· ≤ ·) A)
    (htop : ⨆ i, A i = ⊤)
    (hU : ∀ i, unipotentCommHopfAlgProperty k
      (CommHopfAlgCat.ofHopfSubalgebra (H := _root_.CommHopfAlgCat.of k H) (hA i))) :
    unipotentCommHopfAlgProperty k (_root_.CommHopfAlgCat.of k H) := by
  refine unipotentCommHopfAlgProperty_of_forall_finset fun s ↦ ?_
  have hcover : (s : Set H) ⊆ ⋃ i, (A i : Set H) := by
    rw [← Subalgebra.coe_iSup_of_directed hdir, htop, Algebra.coe_top]
    exact Set.subset_univ _
  obtain ⟨i, hi⟩ := Directed.exists_mem_subset_of_finset_subset_biUnion
    (f := fun i ↦ (A i : Set H)) hdir hcover
  let := (hA i).hopfAlgebra
  exact ⟨_, (hA i).valBialgHom.toCoalgHom, Subtype.val_injective, map_one (hA i).valBialgHom,
    hU i, fun x hx ↦ ⟨⟨x, hi hx⟩, (hA i).valBialgHom_apply _⟩⟩

end General

/-- **An affine group is unipotent exactly when its algebraic quotients are.** A commutative Hopf
algebra `H` over a field is unipotent if and only if every finite-type commutative Hopf algebra
`L` with an injective morphism `L → H` is unipotent. -/
theorem unipotentCommHopfAlgProperty_iff_forall_finiteType
    (H : _root_.CommHopfAlgCat.{u} k) :
    unipotentCommHopfAlgProperty k H ↔
      ∀ (L : _root_.CommHopfAlgCat.{u} k) [Algebra.FiniteType k L] (i : L ⟶ H),
        Function.Injective i.hom → unipotentCommHopfAlgProperty k L := by
  refine ⟨fun hH L _ i hi ↦ unipotentCommHopfAlgProperty.of_injective hH i.hom hi, fun h ↦ ?_⟩
  refine unipotentCommHopfAlgProperty_of_forall_finset fun s ↦ ?_
  obtain ⟨L, _, i, hi, hs⟩ :=
    CommHopfAlgCat.exists_finiteType_injective_range_contains H s s.finite_toSet
  exact ⟨L, i.hom.toCoalgHom, hi, map_one i.hom, h L i hi, hs⟩

attribute [local instance] Comodule.trivial in
/-- **A pro-unipotent group without additive characters is trivial.** If a commutative Hopf
algebra `H` over a field is the directed union of unipotent Hopf subalgebras and the first
cohomology `H¹(G, k)` of its trivial representation vanishes, then `H = k`: the structure map
`k → H` is bijective. -/
theorem algebraMap_bijective_of_directed_of_isZero_cohomology_one {H : Type u} [CommRing H]
    [HopfAlgebra k H] {ι : Type*} [Nonempty ι] {A : ι → Subalgebra k H}
    (hA : ∀ i, (A i).IsHopfSubalgebra) (hdir : Directed (· ≤ ·) A) (htop : ⨆ i, A i = ⊤)
    (hU : ∀ i, unipotentCommHopfAlgProperty k
      (CommHopfAlgCat.ofHopfSubalgebra (H := _root_.CommHopfAlgCat.of k H) (hA i)))
    (h : IsZero (Comodule.Cohomology.cohomology.{u, u, u} k H (ComoduleCat.trivial k H) 1)) :
    Function.Bijective (algebraMap k H) :=
  (unipotentCommHopfAlgProperty_of_directed hA hdir htop
    hU).algebraMap_bijective_of_isZero_cohomology_one h

end TauCeti
