/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Representation.WeightCocharacter.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.HyperbolicShift.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Dual
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.Equivariance
import TauCeti.Algebra.Lie.Sl2.ExtraneousPoints

/-!
# Weight excesses

Let `G = Spec H` be an affine group over a field `k`, and let `h` and `z` be elements of its Lie
algebra, such as twice the central point of a nilpotent orbit, which is the neutral element of an
`sl₂` triple, and twice another candidate for the real part of a Satake parameter. On a
finite-dimensional representation `M`, the multiplicity of an integer `i` for `z` is the dimension
of the eigenspace of `z` at `i`. The element `z` **has a weight excess** over `h`
(`Derivation.HasWeightExcess`) if on some `M` the greatest integer at which the multiplicities for
`z` and `h` differ is more frequent for `z`.

Property A of Ciubotaru and Harris says that the opposite inequality holds for the weights at two
places of a sheaf with a weight filtration. An element with a weight excess is therefore excluded as
a real part; such points are called *extraneous*. This file gives the sources of excesses:

* a comparison of the eigenspaces of `ad z` and `ad h` on the Lie algebra, as in
  `TauCeti.finrank_eigenspace_ad_F4_B3` and the other comparisons for the exceptional groups;
* a hyperbolic shift `z = h + y` of a triple on a representation, as for the symplectic and
  orthogonal groups;
* for `h = 0`, any nonzero weight element of a mixed point.

A weight excess depends only on the orbits of `h` and `z` under the adjoint action.

## Main definitions

* `Derivation.HasWeightExcess h z`: the element `z` has a weight excess over `h`.

## Main results

* `Derivation.hasWeightExcess_adjointRepresentation_right_iff`,
  `Derivation.hasWeightExcess_adjointRepresentation_left_iff`: invariance under the adjoint action.
* `Derivation.hasWeightExcess_of_forall_finrank_eigenspace_ad_eq`: excesses in the adjoint
  representation.
* `Derivation.hasWeightExcess_add_of_isHyperbolicShift`: excesses of hyperbolic shifts.
* `TauCeti.HopfAlgebra.IsMixedPoint.hasWeightExcess_zero_weightElement`: a nonzero weight element
  has a weight excess over zero.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §8.2 and §10.2, proof of Theorem 10.3.
-/

public section

open Module TauCeti WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Derivation

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {h y z : Derivation k H (Bialgebra.CounitAlgebra k H k)}

/-- An element `z` of the Lie algebra of an affine group **has a weight excess** over an element `h`
if there are a finite-dimensional representation `M` and an integer `i₀` such that the eigenspaces
of `z` and of `h` on `M` have the same dimension at every integer above `i₀`, while at `i₀` the
eigenspace of `z` is larger than that of `h`. -/
def HasWeightExcess (h z : Derivation k H (Bialgebra.CounitAlgebra k H k)) : Prop :=
  ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module k M) (_ : Comodule k H M)
    (_ : FiniteDimensional k M) (i₀ : ℤ),
    (∀ i, i₀ < i →
      finrank k ((Comodule.differential (R := k) (H := H) (M := M) z).eigenspace (i : k)) =
        finrank k ((Comodule.differential (R := k) (H := H) (M := M) h).eigenspace (i : k))) ∧
    finrank k ((Comodule.differential (R := k) (H := H) (M := M) h).eigenspace (i₀ : k)) <
      finrank k ((Comodule.differential (R := k) (H := H) (M := M) z).eigenspace (i₀ : k))

/-- The defining property of a weight excess of `z` over `h`. -/
theorem hasWeightExcess_iff : HasWeightExcess h z ↔
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module k M) (_ : Comodule k H M)
      (_ : FiniteDimensional k M) (i₀ : ℤ),
      (∀ i, i₀ < i →
        finrank k ((Comodule.differential (R := k) (H := H) (M := M) z).eigenspace (i : k)) =
          finrank k ((Comodule.differential (R := k) (H := H) (M := M) h).eigenspace (i : k))) ∧
      finrank k ((Comodule.differential (R := k) (H := H) (M := M) h).eigenspace (i₀ : k)) <
        finrank k ((Comodule.differential (R := k) (H := H) (M := M) z).eigenspace (i₀ : k)) :=
  (Iff.rfl)

/-- A comparison of the eigenspaces of `z` and `h` on one representation gives a weight excess. -/
theorem HasWeightExcess.of_comodule (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M]
    [FiniteDimensional k M] {i₀ : ℤ}
    (heq : ∀ i, i₀ < i →
      finrank k ((Comodule.differential (R := k) (H := H) (M := M) z).eigenspace (i : k)) =
        finrank k ((Comodule.differential (R := k) (H := H) (M := M) h).eigenspace (i : k)))
    (hlt : finrank k ((Comodule.differential (R := k) (H := H) (M := M) h).eigenspace (i₀ : k)) <
      finrank k ((Comodule.differential (R := k) (H := H) (M := M) z).eigenspace (i₀ : k))) :
    HasWeightExcess h z :=
  ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, i₀, heq, hlt⟩

/-- There is no weight excess of `z` over `h` exactly when, on every finite-dimensional
representation on which the eigenspaces of `z` and `h` have the same dimension at all integers above
`i₀`, the eigenspace of `z` at `i₀` is not larger than that of `h`. -/
theorem not_hasWeightExcess_iff : ¬ HasWeightExcess h z ↔
    ∀ (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] (i₀ : ℤ),
      (∀ i, i₀ < i →
        finrank k ((Comodule.differential (R := k) (H := H) (M := M) z).eigenspace (i : k)) =
          finrank k ((Comodule.differential (R := k) (H := H) (M := M) h).eigenspace (i : k))) →
      finrank k ((Comodule.differential (R := k) (H := H) (M := M) z).eigenspace (i₀ : k)) ≤
        finrank k ((Comodule.differential (R := k) (H := H) (M := M) h).eigenspace (i₀ : k)) :=
  ⟨fun hz M _ _ _ _ _ heq ↦ not_lt.1 fun hlt ↦ hz (.of_comodule M heq hlt),
    fun hz ⟨M, _, _, _, _, i₀, heq, hlt⟩ ↦ hlt.not_ge (hz M i₀ heq)⟩

/-- No element has a weight excess over itself. -/
theorem not_hasWeightExcess_self : ¬ HasWeightExcess h h :=
  not_hasWeightExcess_iff.2 fun _ _ _ _ _ _ _ ↦ le_rfl

/-- A weight excess of `z` over `h` depends only on `z` up to the adjoint action. -/
theorem hasWeightExcess_adjointRepresentation_right_iff (x : WithConv (H →ₐ[k] k)) :
    HasWeightExcess h (adjointRepresentation k H k x z) ↔ HasWeightExcess h z := by
  simp only [HasWeightExcess, Comodule.finrank_eigenspace_differential_adjointRepresentation]

/-- A weight excess of `z` over `h` depends only on `h` up to the adjoint action. -/
theorem hasWeightExcess_adjointRepresentation_left_iff (x : WithConv (H →ₐ[k] k)) :
    HasWeightExcess (adjointRepresentation k H k x h) z ↔ HasWeightExcess h z := by
  simp only [HasWeightExcess, Comodule.finrank_eigenspace_differential_adjointRepresentation]

/-- **A weight excess in the adjoint representation.** Let the Lie algebra be finite-dimensional. If
the eigenspaces of `ad z` and `ad h` have the same dimension at all integers above `i₀`, and at `i₀`
that of `ad z` is larger, then `z` has a weight excess over `h`. -/
theorem hasWeightExcess_of_forall_finrank_eigenspace_ad_eq
    [Module.Finite k (Bialgebra.CotangentSpace k H)] {i₀ : ℤ}
    (heq : ∀ i, i₀ < i → finrank k ((LieAlgebra.ad k _ z).eigenspace (i : k)) =
      finrank k ((LieAlgebra.ad k _ h).eigenspace (i : k)))
    (hlt : finrank k ((LieAlgebra.ad k _ h).eigenspace (i₀ : k)) <
      finrank k ((LieAlgebra.ad k _ z).eigenspace (i₀ : k))) : HasWeightExcess h z := by
  let _ := adjointComodule (R := k) (H := H)
  let e := cotangentDualLieEquiv (R := k) (H := H)
  let _ : Comodule k H (Derivation k H (Bialgebra.CounitAlgebra k H k)) :=
    Comodule.Transport (C := H) e.toLinearEquiv
  have := Module.Finite.equiv e.toLinearEquiv
  refine .of_comodule (Derivation k H (Bialgebra.CounitAlgebra k H k)) (i₀ := i₀) ?_ ?_ <;>
    rwa [differential_transport_adjointComodule_eq_ad]

/-- The comparison `TauCeti.finrank_eigenspace_ad_F4_B3` for the orbit B₃ in type F₄, read as a
weight excess: the element `z` of a Cartan subalgebra on which the simple roots take the values
`2, 0, 1, 1` has a weight excess over the neutral element `h` of a triple in this orbit. -/
example [CharZero k] [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [FiniteDimensional k (Derivation k H (Bialgebra.CounitAlgebra k H k))]
    [LieAlgebra ℚ (Derivation k H (Bialgebra.CounitAlgebra k H k))]
    [LieAlgebra.IsKilling k (Derivation k H (Bialgebra.CounitAlgebra k H k))]
    {T : LieSubalgebra k (Derivation k H (Bialgebra.CounitAlgebra k H k))} [T.IsCartanSubalgebra]
    [LieModule.IsTriangularizable k T (Derivation k H (Bialgebra.CounitAlgebra k H k))]
    {b : (LieAlgebra.IsKilling.rootSystem T).Base} (σ : b.support ≃ Fin 4)
    (hσ : ∀ i j, b.cartanMatrix i j = DynkinType.F4.cartanMatrix (σ i) (σ j))
    {x : Fin 4 → Derivation k H (Bialgebra.CounitAlgebra k H k)} {e f} {z : T}
    (hx : ∀ i ∈ ({0, 1, 2} : Finset (Fin 4)),
      x i ∈ LieAlgebra.rootSpace T ((σ.symm i : T.root) : LieModule.Weight k T
        (Derivation k H (Bialgebra.CounitAlgebra k H k))))
    (hx0 : ∀ i ∈ ({0, 1, 2} : Finset (Fin 4)), x i ≠ 0) (t : IsSl2Triple h e f)
    (he : e ∈ MulAction.orbit
      (intLieAlgebra k (Derivation k H (Bialgebra.CounitAlgebra k H k))) (x 0 + x 1 + x 2))
    (hz : ∀ i : b.support, ((i : T.root) : LieModule.Weight k T
      (Derivation k H (Bialgebra.CounitAlgebra k H k))) z = (![2, 0, 1, 1] (σ i) : ℤ)) :
    HasWeightExcess h z := by
  obtain ⟨heq, hr, hs⟩ := finrank_eigenspace_ad_F4_B3 σ hσ hx hx0 t he hz
  exact hasWeightExcess_of_forall_finrank_eigenspace_ad_eq (i₀ := 8) heq
    (by rw [Int.cast_ofNat, hr, hs]; exact one_lt_two)

/-- **A hyperbolic shift has a weight excess.** Let `h` act on a representation `M` as the neutral
element of an `sl₂` triple `(h, e, f)` of endomorphisms, and let `y` act as a hyperbolic shift of
this triple for a nonempty set `J`. Then `h + y` has a weight excess over `h`: if `n₀` is the
greatest element of `J`, the weight `n₀ + 1` is more frequent for `h + y`. -/
theorem hasWeightExcess_add_of_isHyperbolicShift [CharZero k] {M : Type u} [AddCommGroup M]
    [Module k M] [Comodule k H M] [FiniteDimensional k M] {e f : End k M} {J : Finset ℕ}
    (t : IsSl2TripleOrZero (Comodule.differential (R := k) (H := H) (M := M) h) e f)
    (s : IsHyperbolicShift k M (Comodule.differential (R := k) (H := H) (M := M) h) e f
      (Comodule.differential (R := k) (H := H) (M := M) y) J) (hJ : J.Nonempty) :
    HasWeightExcess h (h + y) := by
  have hn₀ := J.isGreatest_max' hJ
  -- The endomorphisms of `M` act on `M` by evaluation.
  have hlt {i : ℤ} := s.finrank_eigenspace_add_eq_of_lt t hn₀.2 (i := i)
  have heq := s.finrank_eigenspace_add_eq_add_one t hn₀
  rw [← map_add, LieModule.toEnd_module_end] at hlt heq
  exact .of_comodule M (fun i ↦ hlt) ((Nat.lt_succ_self _).trans_eq heq.symm)

end Derivation

namespace TauCeti.HopfAlgebra.IsMixedPoint

universe u

variable {k H : Type u} [Field k] [IsAlgClosed k] [Algebra ℚ k] [CommRing H]
  [_root_.HopfAlgebra k H] {q : ℝ} {γ : WithConv (H →ₐ[k] k)}

/-- If the weight element of `γ` has no weight excess over zero, then `γ` has no positive weight on
any representation. -/
private theorem nonpos_of_mem_weightMultiset (hγ : IsMixedPoint q γ)
    (h₀ : ¬ Derivation.HasWeightExcess 0 hγ.weightElement) (M : Type u) [AddCommGroup M]
    [Module k M] [Comodule k H M] [FiniteDimensional k M] {i : ℤ}
    (hi : i ∈ weightMultiset q (Comodule.basePointsRepresentation (R := k) (H := H) M γ)) :
    i ≤ 0 := by
  have : CharZero k := algebraRat.charZero k
  set s := weightMultiset q (Comodule.basePointsRepresentation (R := k) (H := H) M γ) with hs
  -- The zero endomorphism has no nonzero eigenvalues.
  have hbot {j : ℤ} (hj : 0 < j) : finrank k ((Comodule.differential (R := k) (H := H) (M := M)
      (0 : Derivation k H (Bialgebra.CounitAlgebra k H k))).eigenspace (j : k)) = 0 := by
    rw [map_zero, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro v hv
    simpa [hj.ne', eq_comm] using Module.End.mem_eigenspace_iff.1 hv
  by_contra! hi₀
  have hne : s.toFinset.Nonempty := ⟨i, Multiset.mem_toFinset.2 hi⟩
  -- The greatest weight would be more frequent for `γ` than for zero.
  have hmax : 0 < s.toFinset.max' hne :=
    hi₀.trans_le (s.toFinset.le_max' i (Multiset.mem_toFinset.2 hi))
  have key := Derivation.not_hasWeightExcess_iff.1 h₀ M (s.toFinset.max' hne) fun j hj ↦ by
    rw [hbot (hmax.trans hj), ← hγ.count_weightMultiset_eq_finrank_eigenspace,
      Multiset.count_eq_zero, ← hs, ← Multiset.mem_toFinset]
    exact fun h ↦ hj.not_ge (s.toFinset.le_max' j h)
  rw [hbot hmax, ← hγ.count_weightMultiset_eq_finrank_eigenspace, Nat.le_zero,
    Multiset.count_eq_zero, ← hs, ← Multiset.mem_toFinset] at key
  exact key (s.toFinset.max'_mem hne)

attribute [local instance] Comodule.dual in
/-- **A nonzero weight element has a weight excess over zero**: if not all weights of a mixed point
`γ` are zero, then some weight on some representation is positive. -/
theorem hasWeightExcess_zero_weightElement (hγ : IsMixedPoint q γ) (h₀ : hγ.weightElement ≠ 0) :
    Derivation.HasWeightExcess 0 hγ.weightElement := by
  by_contra h
  refine h₀ ((Derivation.eq_zero_iff_forall_differential_eq_zero _).2 fun M _ _ _ _ ↦ ?_)
  -- The weights on `M` and on its dual are at most zero, so all weights on `M` are zero.
  have hdual : weightMultiset q (Comodule.basePointsRepresentation (R := k) (H := H)
      (Module.Dual k M) γ) = (weightMultiset q (Comodule.basePointsRepresentation (R := k) (H := H)
        M γ)).map Neg.neg := by
    simp only [Comodule.basePointsRepresentation_eq_conj_endOfPoint, weightMultiset_conj,
      Comodule.weightMultiset_endOfPoint_dual]
  have hzero : IsPure q 0 (Comodule.basePointsRepresentation (R := k) (H := H) M γ) := by
    refine isPure_iff_isMixed_and_weightMultiset_eq.2 ⟨hγ.isMixed_basePointsRepresentation M,
      Multiset.eq_replicate.2 ⟨card_weightMultiset, fun i hi ↦ ?_⟩⟩
    have := hγ.nonpos_of_mem_weightMultiset h (Module.Dual k M) (i := -i)
      (hdual ▸ Multiset.mem_map_of_mem _ hi)
    exact (hγ.nonpos_of_mem_weightMultiset h M hi).antisymm (by omega)
  have htop := hγ.eigenspace_differential_weightElement M 0
  rwa [weightPart_eq_top_iff.2 hzero, Int.cast_zero, Module.End.eigenspace_zero,
    LinearMap.ker_eq_top] at htop

end TauCeti.HopfAlgebra.IsMixedPoint
