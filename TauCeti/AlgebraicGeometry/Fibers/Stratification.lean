/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.FiniteStability
import TauCeti.AlgebraicGeometry.Fibers.TotalDimension
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.Topology.Sober

/-!
# Dimension bounds for algebras from a family of parametrizations

Let `A` be an algebra of finite type over a field, and let `A → B i` be a family of homomorphisms to
such algebras. Suppose that each minimal prime ideal of `A` has, for some `i`, a fiber in `B i` of
dimension at least `d i`, and that the dimension of `B i` is at most `n + d i`. Then the dimension
of `A` is at most `n`. This is the affine form of
`TauCeti.AlgebraicGeometry.topologicalKrullDim_le_of_forall_exists_le_fiber`. The minimal prime
ideals are the generic points of the irreducible components, so the morphisms `Spec (B i) ⟶ Spec A`
together need to cover only a dense subset.

The fiber can also be taken over the algebraic closure of the residue field, because the dimension
of an algebra of finite type over a field does not change under a field extension. This is the form
for a fiber that is known over geometric points, for example as a torsor under a group.

Fargues and Scholze use this argument for the scheme of the pairs `(σ, τ)` in an algebraic group `H`
with `σ τ σ⁻¹ = τ ^ q`, where `τ` is in one of finitely many conjugacy classes. Let `x` be a
representative of a class, with a centralizer of dimension `d`. The pairs `(σ, τ)` with `τ`
conjugate to `x` are the image of a scheme of dimension at most `dim H + d`, and each nonempty
geometric fiber is a torsor under the centralizer of `x`. So the scheme of pairs has dimension at
most `dim H`.

## Main declarations

* `TauCeti.ringKrullDim_le_of_forall_exists_le_fiber`: the bound with the fibers over the residue
  fields of the minimal prime ideals.
* `TauCeti.ringKrullDim_le_of_forall_exists_le_tensorProduct`: the bound with the fibers over the
  algebraic closures of these residue fields.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VIII.1.4.
-/

public section

open AlgebraicGeometry CategoryTheory Order TensorProduct

universe u v

namespace TauCeti

variable (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  {ι : Type v} (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)]
  [∀ i, Algebra.FiniteType k (B i)] [∀ i, Algebra A (B i)] [∀ i, IsScalarTower k A (B i)]
  {n : WithBot ℕ∞} (d : ι → ℕ)

include k

/-- **Dimension bound from a family of algebras.** Let `A` and `B i` be algebras of finite type over
a field, with homomorphisms `A → B i`. If each minimal prime ideal of `A` has a fiber of dimension
at least `d i` in some `B i`, and `B i` has dimension at most `n + d i`, then `A` has dimension at
most `n`. -/
theorem ringKrullDim_le_of_forall_exists_le_fiber
    (hf : ∀ (p : Ideal A) [p.IsPrime], p ∈ minimalPrimes A →
      ∃ i, (d i : WithBot ℕ∞) ≤ ringKrullDim (p.Fiber (B i)))
    (hB : ∀ i, ringKrullDim (B i) ≤ n + d i) : ringKrullDim A ≤ n := by
  let f (i : ι) : Spec (.of (B i)) ⟶ Spec (.of A) := Spec.algebraMap A (B i)
  have (i : ι) : (f i).IsOver (Spec (.of k)) := ⟨Spec.algebraMap_comp_algebraMap k A (B i)⟩
  have h := TauCeti.AlgebraicGeometry.topologicalKrullDim_le_of_forall_exists_le_fiber k f (n := n)
    d (fun p hp ↦ ?_) fun i ↦ ?_
  · rwa [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  · let p : PrimeSpectrum A := p
    have hp : p.asIdeal ∈ minimalPrimes A := PrimeSpectrum.isMin_iff.mp fun q hq ↦
      (PrimeSpectrum.le_iff_specializes p q).mpr <|
        (TauCeti.mem_genericPoints_iff.mp hp q
          ((PrimeSpectrum.le_iff_specializes q p).mp hq)).symm ▸ specializes_rfl
    obtain ⟨i, hi⟩ := hf p.asIdeal hp
    refine ⟨i, hi.trans_eq ?_⟩
    rw [((f i).fiberHomeo p).isHomeomorph.topologicalKrullDim_eq]
    exact (TauCeti.AlgebraicGeometry.topologicalKrullDim_preimage_SpecMap_eq_ringKrullDim_fiber
      A (B i) p).symm
  · exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (B i)).trans_le (hB i)

/-- **Dimension bound from geometric points.** Let `A` and `B i` be algebras of finite type over a
field, with homomorphisms `A → B i`. Let `E` be the algebraic closure of
the residue field of a prime ideal of `A`. If for each minimal prime ideal some `E ⊗[A] B i` has
dimension at least `d i`, and `B i` has dimension at most `n + d i`, then `A` has dimension at most
`n`. -/
theorem ringKrullDim_le_of_forall_exists_le_tensorProduct
    (hf : ∀ (p : Ideal A) [p.IsPrime], p ∈ minimalPrimes A →
      ∃ i, (d i : WithBot ℕ∞) ≤ ringKrullDim (AlgebraicClosure p.ResidueField ⊗[A] B i))
    (hB : ∀ i, ringKrullDim (B i) ≤ n + d i) : ringKrullDim A ≤ n := by
  refine ringKrullDim_le_of_forall_exists_le_fiber k B d (fun p _ hp ↦ ?_) hB
  let E := AlgebraicClosure p.ResidueField
  obtain ⟨i, hi⟩ := hf p hp
  refine ⟨i, hi.trans_eq ?_⟩
  have : Algebra.FiniteType A (B i) := .of_restrictScalars_finiteType k A (B i)
  have : Algebra.FiniteType p.ResidueField (p.Fiber (B i)) := .baseChange p.ResidueField
  rw [← ringKrullDim_tensorProduct_field_of_finiteType (k := p.ResidueField) E (p.Fiber (B i))]
  exact ringKrullDim_eq_of_ringEquiv
    (Algebra.TensorProduct.cancelBaseChange A p.ResidueField E E (B i)).symm.toRingEquiv

end TauCeti
