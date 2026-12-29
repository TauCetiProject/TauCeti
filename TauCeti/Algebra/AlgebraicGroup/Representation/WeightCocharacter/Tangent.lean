/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Centralizer
public import TauCeti.Algebra.AlgebraicGroup.Representation.WeightCocharacter.Global
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Differential

/-!
# The weight element of a mixed point

Let `G = Spec H` be an affine group over an algebraically closed field `k` of characteristic zero,
and let `γ ∈ G(k)` be mixed relative to `q` (`TauCeti.HopfAlgebra.IsMixedPoint`), for example the
image of a Frobenius element. The **weight element** of `γ` is the element of the Lie algebra of `G`
that acts on the part of weight `n` of every representation as the scalar `n`. It is the
differential of the weight cocharacter of `γ`
(`TauCeti.HopfAlgebra.IsMixedPoint.weightCocharacter`) at the unit tangent vector of `𝔾ₘ`. If the
semisimple part of `γ` has a real part `ν` along a torus, then the weight element is `2 ν`, seen in
the Lie algebra.

The weight element is the form of the real part that can be compared with the neutral element of an
`sl₂` triple in the Lie algebra. In characteristic zero it determines the weight cocharacter.

## Main definitions

* `TauCeti.HopfAlgebra.IsMixedPoint.weightElement`: the weight element of a mixed point.

## Main results

* `TauCeti.HopfAlgebra.IsMixedPoint.eigenspace_differential_weightElement` and
  `TauCeti.HopfAlgebra.IsMixedPoint.count_weightMultiset_eq_finrank_eigenspace`: its eigenspaces are
  the weight parts of `γ`, so their dimensions are the multiplicities of the weights.
* `TauCeti.HopfAlgebra.IsMixedPoint.weightElement_mul_mul_inv`,
  `TauCeti.HopfAlgebra.IsMixedPoint.weightElement_semisimplePart` and
  `TauCeti.HopfAlgebra.IsMixedPoint.exists_adjointRepresentation_weightElement_eq_of_isConj_semisimplePart`:
  it is equivariant for conjugation and depends only on the semisimple part of `γ`.
* `TauCeti.HopfAlgebra.IsMixedPoint.exists_adjointRepresentation_weightElement_eq_of_isGradedPure`:
  the weight elements at two places are conjugate.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.4 and §10.1.
-/

public section

open BialgHom Module TauCeti.Cocharacter WithConv

namespace TauCeti.HopfAlgebra

universe u

variable {k H V : Type u} [Field k] [IsAlgClosed k] [Algebra ℚ k] [CommRing H]
  [_root_.HopfAlgebra k H] [AddCommGroup V] [Module k V] [Comodule k H V] {q q' : ℝ}
  {γ γ' : WithConv (H →ₐ[k] k)}

namespace IsMixedPoint

/-- The **weight element** of a mixed point `γ`: the image of the unit tangent vector of `𝔾ₘ` under
the differential of the weight cocharacter. It acts on the part of weight `n` for `γ` of every
representation as the scalar `n`
(`TauCeti.HopfAlgebra.IsMixedPoint.eigenspace_differential_weightElement`). -/
noncomputable def weightElement (hγ : IsMixedPoint q γ) :
    Derivation k H (Bialgebra.CounitAlgebra k H k) :=
  derivationComp (B := k) hγ.weightCocharacter
    ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)

/-- The weight element is the differential of the weight cocharacter at the unit tangent vector. -/
theorem weightElement_def (hγ : IsMixedPoint q γ) :
    hγ.weightElement = derivationComp (B := k) hγ.weightCocharacter
      ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1) := (rfl)

/-- Mixed points have the same weight element exactly when they have the same weight
cocharacter. -/
theorem weightElement_eq_iff (hγ : IsMixedPoint q γ) (hγ' : IsMixedPoint q' γ') :
    hγ.weightElement = hγ'.weightElement ↔ hγ.weightCocharacter = hγ'.weightCocharacter := by
  have : CharZero k := algebraRat.charZero k
  exact ⟨eq_of_derivationComp_eq, fun h ↦ by rw [weightElement_def, h, ← weightElement_def]⟩

/-- The eigenspace of the weight element of `γ` at an integer `n` is the part of weight `n`. -/
theorem eigenspace_differential_weightElement (hγ : IsMixedPoint q γ) (M : Type u)
    [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] (n : ℤ) :
    (Comodule.differential (R := k) (H := H) (M := M) hγ.weightElement).eigenspace (n : k) =
      weightPart q n (Comodule.basePointsRepresentation (R := k) (H := H) M γ) := by
  have : CharZero k := algebraRat.charZero k
  rw [weightElement_def, ← hγ.weightCocharacter.cocharacterWeightSpace_eq_eigenspace,
    hγ.cocharacterWeightSpace_weightCocharacter]

/-- The multiplicity of the weight `n` of `γ` on a representation is the dimension of the
eigenspace of the weight element at `n`. -/
theorem count_weightMultiset_eq_finrank_eigenspace (hγ : IsMixedPoint q γ) (M : Type u)
    [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] (n : ℤ) :
    (weightMultiset q (Comodule.basePointsRepresentation (R := k) (H := H) M γ)).count n =
      finrank k ((Comodule.differential (R := k) (H := H) (M := M)
        hγ.weightElement).eigenspace (n : k)) := by
  rw [count_weightMultiset (hγ.isMixed_basePointsRepresentation M),
    eigenspace_differential_weightElement]

/-- If a point `x` conjugates the weight cocharacter of `γ` to that of `γ'`, then `Ad(x)` sends the
weight element of `γ` to that of `γ'`. -/
theorem adjointRepresentation_weightElement_eq (hγ : IsMixedPoint q γ) (hγ' : IsMixedPoint q' γ')
    {x : WithConv (H →ₐ[k] k)}
    (hx : hγ.weightCocharacter.conjCocharacter x = hγ'.weightCocharacter) :
    Derivation.adjointRepresentation k H k x hγ.weightElement = hγ'.weightElement := by
  rw [Derivation.adjointRepresentation_apply, weightElement_def, weightElement_def,
    ← derivationComp_conjCocharacter, hx]

/-- The weight element of `x γ x⁻¹` is the image under `Ad(x)` of the weight element of `γ`. -/
@[simp]
theorem weightElement_mul_mul_inv (hγ : IsMixedPoint q γ) (x : WithConv (H →ₐ[k] k)) :
    (isMixedPoint_conj_iff (x := x).mpr hγ).weightElement =
      Derivation.adjointRepresentation k H k x hγ.weightElement :=
  (adjointRepresentation_weightElement_eq hγ _ (hγ.weightCocharacter_mul_mul_inv x).symm).symm

/-- The weight element of a point is that of its semisimple part. -/
@[simp]
theorem weightElement_semisimplePart (hγ : IsMixedPoint q γ) :
    (isMixedPoint_semisimplePart_iff.mpr hγ).weightElement = hγ.weightElement :=
  (weightElement_eq_iff _ hγ).2 hγ.weightCocharacter_semisimplePart

/-- **The weight element depends on the semisimple part up to conjugacy.** If the semisimple parts
of two mixed points are conjugate, then so are their weight elements. -/
theorem exists_adjointRepresentation_weightElement_eq_of_isConj_semisimplePart
    (hγ : IsMixedPoint q γ) (hγ' : IsMixedPoint q γ')
    (h : IsConj (Point.semisimplePart k H k γ) (Point.semisimplePart k H k γ')) :
    ∃ x, Derivation.adjointRepresentation k H k x hγ.weightElement = hγ'.weightElement := by
  obtain ⟨x, hx⟩ := isConj_iff.1 h
  refine ⟨x, ?_⟩
  rw [← hγ.weightElement_semisimplePart, ← weightElement_mul_mul_inv,
    ← hγ'.weightElement_semisimplePart]
  exact (weightElement_eq_iff _ _).2 (by simp only [hx])

/-- **The weight elements at two places are conjugate.** If `γ` and `γ'` are pure of the same
weight on the graded pieces of one finite increasing filtration of a faithful representation,
relative to `q` and `q'` respectively, then `Ad(x)` sends the weight element of `γ` to that of `γ'`
for some rational point `x`. -/
theorem exists_adjointRepresentation_weightElement_eq_of_isGradedPure [FiniteDimensional k V]
    {w a₀ b₀ : ℤ} {F : ℤ → Submodule k V} (hγ : IsMixedPoint q γ) (hγ' : IsMixedPoint q' γ')
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) (hF : Monotone F) (ha₀ : F a₀ = ⊥)
    (hb₀ : F b₀ = ⊤)
    (h : IsGradedPure q w F (Comodule.basePointsRepresentation (R := k) (H := H) V γ))
    (h' : IsGradedPure q' w F (Comodule.basePointsRepresentation (R := k) (H := H) V γ')) :
    ∃ x, Derivation.adjointRepresentation k H k x hγ.weightElement = hγ'.weightElement :=
  (exists_conjCocharacter_weightCocharacter_eq_of_isGradedPure hV hF ha₀ hb₀ h h' hγ hγ').imp
    fun _ ↦ hγ.adjointRepresentation_weightElement_eq hγ'

end IsMixedPoint

end TauCeti.HopfAlgebra
