/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Fibers.TotalDimension
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import TauCeti.RingTheory.KrullDimension.FiniteType
import Mathlib.RingTheory.FiniteStability

/-!
# Dimension bounds from a family of parametrizations

Let `Y` be a scheme locally of finite type over a field, and let `f i : X i ⟶ Y` be a family of
morphisms from such schemes. Suppose that each point of `Y` has, for some `i`, a fiber of `f i` of
dimension at least `d i`, and that the dimension of `X i` is at most `n + d i`. Then the dimension
of `Y` is at most `n`. The images of the `f i` need not be open or closed, and no morphism needs to
be flat.

The usual application is a scheme of tuples in an algebraic group `H`, stratified by the conjugacy
class of one entry. Let `x i` be a representative of the class, with centralizer of dimension `d i`.
The stratum is the image of a scheme of dimension at most `dim H + d i`, and each nonempty fiber is
a torsor under the centralizer, of dimension `d i`. So each stratum has dimension at most `dim H`.
This is the argument of Fargues and Scholze for the fibers of the scheme of Langlands parameters.

For algebras the hypothesis is stated for geometric points: it is sufficient to find the fiber over
each point with values in an algebraically closed field.

## Main declarations

* `AlgebraicGeometry.Scheme.topologicalKrullDim_le_of_forall_exists_le_fiber`: the bound for
  schemes.
* `TauCeti.ringKrullDim_le_of_forall_exists_le_fiber`: the bound for algebras of finite type.
* `TauCeti.ringKrullDim_le_of_forall_exists_le_tensorProduct`: the bound with geometric points.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VIII.1.4.
-/

public section

open AlgebraicGeometry CategoryTheory Order TensorProduct

universe u v

namespace AlgebraicGeometry.Scheme

/-- **Dimension bound from a family of parametrizations.** Let `f i : X i ⟶ Y` be morphisms of
schemes locally of finite type over a field. If each point of `Y` has a fiber of dimension at least
`d i` under some `f i`, and `X i` has dimension at most `n + d i`, then `Y` has dimension at most
`n`. -/
theorem topologicalKrullDim_le_of_forall_exists_le_fiber (k : Type u) [Field k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))] {ι : Type v}
    {X : ι → Scheme.{u}} [∀ i, (X i).Over (Spec (.of k))]
    [∀ i, LocallyOfFiniteType (X i ↘ Spec (.of k))] (f : ∀ i, X i ⟶ Y)
    [∀ i, (f i).IsOver (Spec (.of k))] {n : WithBot ℕ∞} (d : ι → ℕ)
    (hf : ∀ y, ∃ i, (d i : WithBot ℕ∞) ≤ topologicalKrullDim ((f i).fiber y))
    (hX : ∀ i, topologicalKrullDim (X i) ≤ n + d i) : topologicalKrullDim Y ≤ n := by
  rw [TauCeti.topologicalKrullDim_eq_iSup_height]
  refine iSup_le fun y ↦ ?_
  obtain ⟨i, hi⟩ := hf y
  have h : (height y : WithBot ℕ∞) + d i ≤ n + d i := by
    refine le_trans ?_ (hX i)
    rw [(f i).topologicalKrullDim_eq_iSup_height_add_fiber k]
    exact (add_le_add_right hi _).trans
      (le_iSup (fun y : Y ↦ (height y : WithBot ℕ∞) + topologicalKrullDim ((f i).fiber y)) y)
  induction n with
  | bot => simp at h
  | coe n =>
    have h' : ((height y + d i : ℕ∞) : WithBot ℕ∞) ≤ ((n + d i : ℕ∞) : WithBot ℕ∞) := h
    exact WithBot.coe_le_coe.mpr
      ((ENat.add_le_add_iff_right (ENat.natCast_ne_top (d i))).mp (WithBot.coe_le_coe.mp h'))

end AlgebraicGeometry.Scheme

namespace TauCeti

variable (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  {ι : Type v} (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)]
  [∀ i, Algebra.FiniteType k (B i)] [∀ i, Algebra A (B i)] [∀ i, IsScalarTower k A (B i)]
  {n : WithBot ℕ∞} (d : ι → ℕ)

include k

/-- **Dimension bound from a family of algebras.** Let `A` and `B i` be algebras of finite type over
a field, with homomorphisms `A → B i`. If each prime ideal of `A` has a fiber of dimension at least
`d i` in some `B i`, and `B i` has dimension at most `n + d i`, then `A` has dimension at most
`n`. -/
theorem ringKrullDim_le_of_forall_exists_le_fiber
    (hf : ∀ (p : Ideal A) [p.IsPrime], ∃ i, (d i : WithBot ℕ∞) ≤ ringKrullDim (p.Fiber (B i)))
    (hB : ∀ i, ringKrullDim (B i) ≤ n + d i) : ringKrullDim A ≤ n := by
  have hft (R : Type u) [CommRing R] [Algebra k R] [Algebra.FiniteType k R] :
      LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  let : (Spec (.of A)).Over (Spec (.of k)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap k A))⟩
  have : LocallyOfFiniteType (Spec (.of A) ↘ Spec (.of k)) := hft A
  let (i : ι) : (Spec (.of (B i))).Over (Spec (.of k)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap k (B i)))⟩
  have (i : ι) : LocallyOfFiniteType (Spec (.of (B i)) ↘ Spec (.of k)) := hft (B i)
  let f (i : ι) : Spec (.of (B i)) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (B i)))
  have (i : ι) : (f i).IsOver (Spec (.of k)) := by
    have e : CommRingCat.ofHom (algebraMap k A) ≫ CommRingCat.ofHom (algebraMap A (B i)) =
        CommRingCat.ofHom (algebraMap k (B i)) := by
      rw [← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    exact ⟨(Spec.map_comp _ _).symm.trans (congrArg Spec.map e)⟩
  have h := AlgebraicGeometry.Scheme.topologicalKrullDim_le_of_forall_exists_le_fiber k f (n := n) d
    (fun p ↦ ?_) fun i ↦ ?_
  · rwa [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  · let p : PrimeSpectrum A := p
    obtain ⟨i, hi⟩ := hf p.asIdeal
    refine ⟨i, hi.trans_eq ?_⟩
    rw [((f i).fiberHomeo p).isHomeomorph.topologicalKrullDim_eq]
    exact (TauCeti.AlgebraicGeometry.topologicalKrullDim_preimage_SpecMap_eq_ringKrullDim_fiber
      A (B i) p).symm
  · exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (B i)).trans_le (hB i)

/-- **Dimension bound from geometric points.** Let `A` and `B i` be algebras of finite type over a
field `k`, with homomorphisms `A → B i`. If for each point of `A` with values in an algebraically
closed field `E` some `E ⊗[A] B i` has dimension at least `d i`, and `B i` has dimension at most
`n + d i`, then `A` has dimension at most `n`. -/
theorem ringKrullDim_le_of_forall_exists_le_tensorProduct
    (hf : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra k E] [Algebra A E]
      [IsScalarTower k A E], ∃ i, (d i : WithBot ℕ∞) ≤ ringKrullDim (E ⊗[A] B i))
    (hB : ∀ i, ringKrullDim (B i) ≤ n + d i) : ringKrullDim A ≤ n := by
  refine ringKrullDim_le_of_forall_exists_le_fiber k B d (fun p _ ↦ ?_) hB
  let E := AlgebraicClosure p.ResidueField
  obtain ⟨i, hi⟩ := hf E
  refine ⟨i, hi.trans_eq ?_⟩
  have : Algebra.FiniteType A (B i) := .of_restrictScalars_finiteType k A (B i)
  have : Algebra.FiniteType p.ResidueField (p.Fiber (B i)) := .baseChange p.ResidueField
  rw [← ringKrullDim_tensorProduct_field_of_finiteType (k := p.ResidueField) E (p.Fiber (B i))]
  exact ringKrullDim_eq_of_ringEquiv
    (Algebra.TensorProduct.cancelBaseChange A p.ResidueField E E (B i)).symm.toRingEquiv

end TauCeti
