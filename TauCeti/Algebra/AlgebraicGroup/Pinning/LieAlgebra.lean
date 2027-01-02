/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic
public import TauCeti.Algebra.Lie.KacMoody.Pinning
import TauCeti.Algebra.AlgebraicGroup.Pinning.PositiveRoot
import TauCeti.Algebra.AlgebraicGroup.Pinning.SimpleRoot
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.Lie.Sl2.Spectrum
import TauCeti.LinearAlgebra.LinearIndependent.Evaluation

/-!
# The Lie algebra of a pinned group is pinned

Let `G` be a split reductive group over a field `k` of characteristic zero with a pinning. The Lie
algebra of `G` is pinned in the sense of Lie algebras (`TauCeti.KacMoody.IsPinning`) by `Lie T`, the
simple root vectors `x_α` and the opposite vectors `y_α`. The group need not be semisimple, and no
root datum has to be given.

The Cartan space is the space of additive maps from the characters of `T` to `k`, on which a simple
root is the evaluation at that character. The simple coroots are the semisimple elements of the
`sl₂`-triples of the `x_α`.

If a based root datum is realized on `T`, then `Lie G` is pinned along the realization of that root
datum; see `TauCeti.SplitMaximalTorus.RootModel.exists_isPinning`.

## Main results

* `TauCeti.Pinning.exists_isPinning`: the Lie algebra of a pinned reductive group is pinned.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 21 and 23.
* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §1.1–1.3.
-/

public section

open Module

namespace TauCeti.Pinning

universe u

variable {k : Type u} [Field k] [CharZero k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}

/-- **The Lie algebra of a pinned reductive group in characteristic zero is pinned.** The Cartan
space is the space of additive maps from the characters of the torus to `k`, which maps onto
`Lie T`. The raising generators are the simple root vectors, and the diagonal entries of the matrix
are `2`. -/
theorem exists_isPinning (p : Pinning k H r) :
    ∃ (A : Matrix {α // p.torus.IsSimpleRoot p.borel α} {α // p.torus.IsSimpleRoot p.borel α} ℤ)
      (R : CartanRealization (A.map (Int.cast : ℤ → k)) ((ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] k))
      (F : {α // p.torus.IsSimpleRoot p.borel α} → Dual k (Bialgebra.CotangentSpace k H)),
      (∀ α, A α α = 2) ∧ KacMoody.IsPinning R
        (BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) p.torus.coordinateMap.hom)
        p.rootVector F := by
  have hH := p.reductive.reductiveCommHopfAlgProperty
  let φ := BialgHom.tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) p.torus.coordinateMap.hom
  have hφ (c) {χ : ULift.{u} (Fin r) →₀ ℤ} {z} (hz : z ∈ Derivation.adjointWeightSpace
      p.torus.coordinateMap.hom (Multiplicative.ofAdd χ)) : ⁅φ c, z⁆ = c χ • z :=
    BialgHom.lie_tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) _ c hz
  choose h hh F hF t using fun α : {α // p.torus.IsSimpleRoot p.borel α} ↦
    p.torus.exists_isSl2Triple_of_mem_adjointWeightSpace hH α.property.isPositiveRoot.ne_zero
      (p.rootVector_mem α) (p.rootVector_ne_zero α)
  choose c hc using fun α ↦
    (p.torus.mem_adjointWeightSpace_one_iff_mem_range_tangentVector hH).mp (hh α)
  obtain rfl : (fun α ↦ φ (c α)) = h := funext hc
  choose A hA using fun α β ↦ exists_int_of_lie_h_eq_smul (t α) (hφ (c α) (p.rootVector_mem β))
    (p.rootVector_ne_zero β)
  let R : CartanRealization (Matrix.map A (Int.cast : ℤ → k))
      ((ULift.{u} (Fin r) →₀ ℤ) →ₗ[ℤ] k) :=
    { coroot := c
      root := fun α ↦ LinearMap.applyₗ' k α.val
      coroot_linearIndependent := .of_comp φ <|
        SplitMaximalTorus.linearIndependent_of_isSl2Triple hH p.isBorel p.borel_le_torus t
          p.rootVector_mem hF
      root_linearIndependent := (p.torus.linearIndepOn_isSimpleRoot p.reductive p.isBorel
        p.borel_le_torus).linearIndependent.applyₗ'
      root_coroot := hA }
  have hdiag (α) : A α α = 2 := Int.cast_injective (α := k) <| by
    rw [← hA, Int.cast_ofNat]
    exact (t α).eq_two_of_lie_h_e_eq_smul (hφ _ (p.rootVector_mem α))
  refine ⟨A, R, F, hdiag, .of_isNoetherian hdiag
    (BialgHom.lie_tangentVector_tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) _)
    (fun v α ↦ hφ v (p.rootVector_mem α)) (fun v α ↦ ?_) (fun α ↦ (t α).lie_e_f)
    fun α β hαβ ↦ ?_, BialgHom.tangentVector_injective _ p.torus.surjective,
    p.torus.lieSpan_eq_top_of_isSimpleRoot hH p.isBorel p.borel_le_torus (fun x hx ↦ ?_)
      fun α hα ↦ ⟨⟨_, .inl (.inr ⟨⟨α, hα⟩, rfl⟩), p.rootVector_mem ⟨α, hα⟩,
        p.rootVector_ne_zero ⟨α, hα⟩⟩, _, .inr ⟨⟨α, hα⟩, rfl⟩, hF ⟨α, hα⟩,
          (t ⟨α, hα⟩).f_ne_zero⟩⟩
  · exact (hφ v (hF α)).trans (by simp [R])
  · exact (Submodule.mem_bot k).mp <| (α.property.adjointWeightSpace_sub_eq_bot hH p.isBorel
      p.borel_le_torus β.property (Subtype.coe_injective.ne hαβ)).le <|
        Derivation.lie_mem_adjointWeightSpace_ofAdd (A := ULift.{u} (Fin r) →₀ ℤ)
          (sub_eq_add_neg α.val β.val).symm (p.rootVector_mem α) (hF β)
  · exact .inl (.inl ((p.torus.mem_adjointWeightSpace_one_iff_mem_range_tangentVector hH).mp hx))

end TauCeti.Pinning
