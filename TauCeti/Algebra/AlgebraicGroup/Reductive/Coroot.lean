/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
public import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# Coroots in the Lie algebra of a reductive group

Let `T` be a split maximal torus of a reductive group `G` over a field of characteristic zero, and
let `α` be a root with coroot `β`, regarded as an additive function on the characters of `T`. The
root spaces of `α` and `-α` contain an `sl₂`-triple `(h, x, y)`
(`TauCeti.SplitMaximalTorus.exists_isSl2Triple_of_mem_adjointWeightSpace`). This file identifies
`h`: it is the vector of `Lie T` which differentiates each character `χ` to `β χ`, that is, the
differential of the coroot.

The reflection `χ ↦ χ - β χ • α` is assumed to be induced by a rational point `g` of the normalizer
of `T`. The adjoint action of `g` exchanges the two root spaces, which are lines, so it multiplies
`h = ⁅x, y⁆` by a scalar. On the other hand it acts on `Lie T` through the reflection. Comparing the
two at `α` gives the scalar `-1`, and then the comparison at `χ` gives the derivative of `χ`.

## Main results

* `TauCeti.DiagonalizableGroup.eq_of_isSl2Triple_tangentVector`: the computation for a closed
  diagonalizable subgroup of an affine group.
* `TauCeti.SplitMaximalTorus.mem_adjointWeightSpace_one_iff_mem_range_tangentVector`: the weight
  space of the trivial character is `Lie T`.
* `TauCeti.SplitMaximalTorus.eq_tangentVector_of_isSl2Triple`: the semisimple element of an
  `sl₂`-triple in opposite root spaces is the coroot.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 20 and 21.
-/

public section

open Module

universe u

namespace TauCeti.DiagonalizableGroup

attribute [local instance] Derivation.adjointComodule in
/-- Let `D(X)` be a closed subgroup of `G` and let `g` be a rational point of its normalizer that
acts on the characters as the reflection `x ↦ x - β x • α`. Suppose that `tangentVector π c`, `x`
and `y` form an `sl₂`-triple, in which `x` and `y` span the weight spaces of `α` and `-α`. Then
`c = β`. -/
theorem eq_of_isSl2Triple_tangentVector {k H : Type u} {X : Type*} [Field k] [NeZero (2 : k)]
    [CommRing H] [HopfAlgebra k H] [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [AddCommGroup X] {π : H →ₐc[k] MonoidAlgebra k (Multiplicative X)}
    (hπ : Function.Surjective π) {α : X} {β : X →ₗ[ℤ] ℤ} (hβ : β α = 2)
    {g : BialgHom.normalizerPoints π hπ}
    (hg : ∀ χ : X, BialgHom.normalizerCharacterHom π hπ g (.ofAdd χ) = .ofAdd (χ - β χ • α))
    {c : X →ₗ[ℤ] k} {x y : Dual k (Bialgebra.CotangentSpace k H)}
    (t : IsSl2Triple (tangentVector π c) x y)
    (hx : Derivation.adjointWeightSpace π (.ofAdd α) = k ∙ x)
    (hy : Derivation.adjointWeightSpace π (.ofAdd (-α)) = k ∙ y) :
    c = Algebra.linearMap ℤ k ∘ₗ β := by
  have hcα : c α = 2 := t.eq_two_of_lie_h_e_eq_smul
    (lie_tangentVector π c (hx ▸ Submodule.mem_span_singleton_self x))
  have hwα : BialgHom.normalizerCharacterHom π hπ g⁻¹ (.ofAdd α) = .ofAdd (-α) := by
    rw [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, hg, map_neg, hβ]
    exact congrArg Multiplicative.ofAdd (by module)
  have hwα' : BialgHom.normalizerCharacterHom π hπ g⁻¹ (.ofAdd (-α)) = .ofAdd α := by
    rw [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, hg, hβ]
    exact congrArg Multiplicative.ofAdd (by module)
  let A := Comodule.basePointsRepresentation (H := H) (Dual k (Bialgebra.CotangentSpace k H))
    ((g⁻¹ : BialgHom.normalizerPoints π hπ) : WithConv (H →ₐ[k] k))
  have hA {χ : Multiplicative X} {z} (hz : z ∈ Derivation.adjointWeightSpace π χ) :
      A z ∈ Derivation.adjointWeightSpace π (BialgHom.normalizerCharacterHom π hπ g⁻¹ χ) := by
    rw [← BialgHom.coe_normalizerAdjointWeightSpaceEquiv_apply π hπ g⁻¹ χ ⟨z, hz⟩]
    exact Subtype.property _
  -- The adjoint action `A` of `g⁻¹` exchanges the lines of `x` and `y`, so it multiplies their
  -- bracket `tangentVector π c` by a scalar.
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    (hy ▸ hwα ▸ hA (hx ▸ Submodule.mem_span_singleton_self x))
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp
    (hx ▸ hwα' ▸ hA (hy ▸ Submodule.mem_span_singleton_self y))
  have hAc : A (tangentVector π c) = (-(a * b)) • tangentVector π c := by
    rw [← t.lie_e_f, Derivation.basePointsRepresentation_adjointComodule_bracket, ← ha, ← hb,
      smul_lie, lie_smul, ← lie_skew, smul_neg, smul_neg, neg_smul, mul_smul]
  have hc (χ : X) : c χ - β χ * 2 = -(a * b) * c χ := by
    rw [← map_smul] at hAc
    have h := LinearMap.congr_fun (tangentVector_injective π hπ
      ((basePointsRepresentation_inv_tangentVector π hπ g c).symm.trans hAc)) χ
    have hχ : AddMonoidHom.toMultiplicative.symm
        (BialgHom.normalizerCharacterHom π hπ g).toMonoidHom χ = χ - β χ • α :=
      congrArg Multiplicative.toAdd (hg χ)
    rw [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, hχ, map_sub, map_zsmul, hcα,
      zsmul_eq_mul] at h
    exact h
  have hab : a * b = 1 := by
    have := hc α
    rw [hβ, hcα] at this
    push_cast at this
    refine mul_right_cancel₀ (two_ne_zero (α := k)) ?_
    linear_combination this
  refine LinearMap.ext fun χ ↦ ?_
  have := hc χ
  rw [hab] at this
  rw [LinearMap.comp_apply, Algebra.linearMap_apply, algebraMap_int_eq, eq_intCast]
  refine mul_right_cancel₀ (two_ne_zero (α := k)) ?_
  linear_combination this

end TauCeti.DiagonalizableGroup

namespace TauCeti.SplitMaximalTorus

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {r : ℕ}

/-- **The weight space of the trivial character is the Lie algebra of the torus**: it consists of
the tangent vectors of the torus given by the additive maps on its characters. -/
theorem mem_adjointWeightSpace_one_iff_mem_range_tangentVector
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {x : Dual k (Bialgebra.CotangentSpace k H)} :
    x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1 ↔
      x ∈ LinearMap.range (DiagonalizableGroup.tangentVector
        (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom) := by
  rw [T.mem_adjointWeightSpace_one_iff hH, DiagonalizableGroup.mem_range_tangentVector_iff,
    lieSubalgebra_definingIdeal, LieHom.mem_range]
  simp only [derivationCompLieHom_apply]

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
