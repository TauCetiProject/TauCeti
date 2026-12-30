/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
public import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace

/-!
# Coroots in the Lie algebra of a reductive group

Let `T` be a split maximal torus of a reductive group `G` over a field of characteristic zero, and
let `α` be a root with coroot `β`, regarded as an additive function on the characters of `T`. The
root spaces of `α` and `-α` contain an `sl₂`-triple `(h, x, y)`
(`TauCeti.SplitMaximalTorus.exists_isSl2Triple_of_mem_adjointWeightSpace`). This file identifies
`h`: it is the vector of `Lie T` which differentiates each character `χ` to `β χ`, that is, the
differential of the coroot.

The reflection `χ ↦ χ - β χ • α` is assumed to be induced by a rational point `g` of the normalizer
of `T`. The root spaces are lines, so the computation for a closed diagonalizable subgroup of an
affine group applies (`TauCeti.DiagonalizableGroup.eq_of_isSl2Triple_tangentVector`).

## Main results

* `TauCeti.SplitMaximalTorus.eq_tangentVector_of_isSl2Triple`: the semisimple element of an
  `sl₂`-triple in opposite root spaces is the coroot.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 20 and 21.
-/

public section

open Module

universe u

namespace TauCeti.SplitMaximalTorus

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {r : ℕ}

/-- **The coroot in the Lie algebra of a reductive group.** Let `x` and `y` be vectors of the root
spaces of `α` and `-α` that belong to an `sl₂`-triple `(h, x, y)`, and suppose that a rational point
of the normalizer of `T` acts on the characters as the reflection `χ ↦ χ - β χ • α`. Then `h` is the
vector of `Lie T` that differentiates each character `χ` to `β χ`. -/
theorem eq_tangentVector_of_isSl2Triple
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : ULift.{u} (Fin r) →₀ ℤ}
    {β : (ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] ℤ} (hβ : β α = 2)
    {g : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective}
    (hg : ∀ χ : ULift.{u} (Fin r) →₀ ℤ, BialgHom.normalizerCharacterHom T.coordinateMap.hom
      T.surjective g (.ofAdd χ) = Multiplicative.ofAdd (χ - β χ • α))
    {h x y : Dual k (Bialgebra.CotangentSpace k H)} (t : IsSl2Triple h x y)
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd α))
    (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (-α))) :
    h = DiagonalizableGroup.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom
      (Algebra.linearMap ℤ k ∘ₗ β) := by
  have hα : α ≠ 0 := by rintro rfl; simp at hβ
  have hline {γ : ULift.{u} (Fin r) →₀ ℤ} (hγ : γ ≠ 0) {z}
      (hz : z ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd γ)) (hz₀ : z ≠ 0) :
      Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd γ) = k ∙ z :=
    le_antisymm (fun _ hv ↦ Submodule.mem_span_singleton.mpr
      (T.exists_smul_eq_of_mem_adjointWeightSpace hH hγ hz hz₀ hv))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
  obtain ⟨c, rfl⟩ := (T.mem_adjointWeightSpace_one_iff_mem_range_tangentVector hH).mp
    (t.lie_e_f ▸ Derivation.lie_mem_adjointWeightSpace_ofAdd (add_neg_cancel α) hx hy)
  rw [DiagonalizableGroup.eq_of_isSl2Triple_tangentVector
    (X := ULift.{u} (Fin r) →₀ ℤ) T.surjective hβ hg t
    (hline hα hx t.e_ne_zero) (hline (neg_ne_zero.mpr hα) hy t.f_ne_zero)]

end TauCeti.SplitMaximalTorus
