/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.JordanDecomposition
import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Tangent
import TauCeti.Algebra.Coalgebra.Comodule.Transport
import TauCeti.LinearAlgebra.End.Nilpotent.Basic
import TauCeti.LinearAlgebra.JordanChevalley.LocallyFinite

/-!
# Jordan decomposition of tangent vectors

Let `G = Spec H` be an affine group over a perfect field `k`. Every tangent vector `d` of `G` at the
identity is a sum `d = n + s` of commuting tangent vectors such that, on every finite-dimensional
representation of `G`, the vector `n` acts by a nilpotent endomorphism and `s` by a semisimple one.
So the additive Jordan–Chevalley decompositions of the actions of `d` come from `Lie G`. The group
need be neither smooth nor of finite type, and `k` can have any characteristic. If the differential
of a representation of `G` is injective, for instance if the representation is faithful, then the
action on it determines `n` and `s`.

The proof is Tannakian. The tangent vectors are the tensor derivations of the forgetful functor on
finite-dimensional representations (`TauCeti.Tannaka.tensorDerivationsLieEquivDerivation`). The
nilpotent parts of the components of a tensor derivation form again a tensor derivation, and so do
the semisimple parts, because the additive Jordan–Chevalley decomposition is functorial and
compatible with tensor products
(`TauCeti.Tannaka.exists_isNilpotent_isSemisimple_tensorDerivations`).

The analogous decomposition of points is in
`TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic`.

## Main results

* `Derivation.exists_isNilpotent_isSemisimple_differential`: existence of the Jordan decomposition
  of a tangent vector.
* `Derivation.locallyNilpotent_isSemisimple_differential_unique`: its uniqueness, if there is a
  representation with injective differential.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §4.4.
-/

public section

universe u w

namespace Derivation

open TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Existence of the Jordan decomposition, for representations in the universe of `k`. -/
private theorem exists_isNilpotent_isSemisimple_differential_aux {k H : Type u} [Field k]
    [PerfectField k] [CommRing H] [HopfAlgebra k H]
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    ∃ n s : Derivation k H (Bialgebra.CounitAlgebra k H k), d = n + s ∧ ⁅n, s⁆ = 0 ∧
      ∀ (M : Type u) [AddCommGroup M] [Module k M] [Module.Finite k M] [Comodule k H M],
        IsNilpotent (Comodule.differential (R := k) (H := H) (M := M) n) ∧
        (Comodule.differential (R := k) (H := H) (M := M) s).IsSemisimple := by
  let e := Tannaka.tensorDerivationsLieEquivDerivation k H k
  obtain ⟨N, S, h, hNS⟩ := Tannaka.exists_isNilpotent_isSemisimple_tensorDerivations (e.symm d)
  refine ⟨e N, e S, ?_, ?_, fun M _ _ _ _ ↦ ?_⟩
  · rw [← map_add, ← h, LieEquiv.apply_symm_apply]
  · have hlie : ⁅N, S⁆ = 0 := Subtype.ext <| funext fun M ↦ by
      rw [Tannaka.tensorDerivations_bracket_apply]
      exact sub_eq_zero_of_eq (hNS M).2.2.eq
    rw [← LieEquiv.map_lie, hlie, map_zero]
  · obtain ⟨hN, hS, -⟩ := hNS (.of (R := k) (C := H) M)
    have hc (D : Tannaka.tensorDerivations k H k) :
        (TensorProduct.lid k M).toLinearMap ∘ₗ D.val (.of (R := k) (C := H) M) =
          Comodule.differential (R := k) (H := H) (M := M) (e D) ∘ₗ
            (TensorProduct.lid k M).toLinearMap := by
      have h := Tannaka.lid_comp_tensorDerivationsLinearEquivDerivation_symm (e D) M
      rwa [← Tannaka.tensorDerivationsLieEquivDerivation_symm_apply, LieEquiv.symm_apply_apply] at h
    refine ⟨Module.End.isNilpotent_of_comp_eq_comp (TensorProduct.lid k M).symm.injective ?_ hN,
      ((TensorProduct.lid k M).isSemisimple_iff _ _ (hc S)).mp hS⟩
    rw [LinearEquiv.toLinearMap_symm_comp_eq, ← LinearMap.comp_assoc, hc N, LinearMap.comp_assoc,
      LinearEquiv.comp_symm, LinearMap.comp_id]

/-- **Existence of the Jordan decomposition of a tangent vector.** Over a perfect field, a tangent
vector at the identity of an affine group is a sum `n + s` of commuting tangent vectors such that
`n` acts nilpotently, and `s` semisimply, on every finite-dimensional representation. -/
theorem exists_isNilpotent_isSemisimple_differential {k H : Type u} [Field k]
    [PerfectField k] [CommRing H] [HopfAlgebra k H]
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    ∃ n s : Derivation k H (Bialgebra.CounitAlgebra k H k), d = n + s ∧ ⁅n, s⁆ = 0 ∧
      ∀ (M : Type w) [AddCommGroup M] [Module k M] [Module.Finite k M] [Comodule k H M],
        IsNilpotent (Comodule.differential (R := k) (H := H) (M := M) n) ∧
        (Comodule.differential (R := k) (H := H) (M := M) s).IsSemisimple := by
  obtain ⟨n, s, h, hns, hM⟩ := d.exists_isNilpotent_isSemisimple_differential_aux
  refine ⟨n, s, h, hns, fun M _ _ _ _ ↦ ?_⟩
  have : Small.{u} M := Module.Finite.small k M
  let e := (Shrink.linearEquiv.{u} k M).symm
  have : Module.Finite k (Shrink.{u} M) := .equiv e
  have he (x : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
      e.toLinearMap ∘ₗ Comodule.differential (R := k) (H := H) (M := M) x =
        Comodule.differential (R := k) (H := H) (M := Shrink.{u} M) x ∘ₗ e.toLinearMap :=
    LinearMap.ext fun m ↦ by simp [e]
  exact ⟨Module.End.isNilpotent_of_comp_eq_comp e.injective (he n) (hM _).1,
    (e.isSemisimple_iff _ _ (he s)).mpr (hM _).2⟩

/-- **Uniqueness of the Jordan decomposition of a tangent vector.** Let `V` be a
representation of an affine group over a perfect field whose differential is injective, for instance
a faithful one (`Comodule.IsFaithful.differential_injective`). A tangent vector at the identity is
in at most one way a sum `n + s` of commuting tangent vectors such that `n` acts locally
nilpotently, and `s` semisimply, on `V`. -/
theorem locallyNilpotent_isSemisimple_differential_unique {k H V : Type*} [Field k] [PerfectField k]
    [CommRing H] [HopfAlgebra k H] [AddCommGroup V] [Module k V] [Comodule k H V]
    (hV : Function.Injective (Comodule.differential (R := k) (H := H) (M := V)))
    {n s n' s' : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hns : ⁅n, s⁆ = 0) (hns' : ⁅n', s'⁆ = 0)
    (hn : ∀ v, ∃ i : ℕ, (Comodule.differential (R := k) (H := H) (M := V) n ^ i) v = 0)
    (hs : (Comodule.differential (R := k) (H := H) (M := V) s).IsSemisimple)
    (hn' : ∀ v, ∃ i : ℕ, (Comodule.differential (R := k) (H := H) (M := V) n' ^ i) v = 0)
    (hs' : (Comodule.differential (R := k) (H := H) (M := V) s').IsSemisimple)
    (heq : n + s = n' + s') : n = n' ∧ s = s' := by
  have hc {x y : Derivation k H (Bialgebra.CounitAlgebra k H k)} (hxy : ⁅x, y⁆ = 0) :
      Commute (Comodule.differential (R := k) (H := H) (M := V) x)
        (Comodule.differential (R := k) (H := H) (M := V) y) := by
    rw [commute_iff_lie_eq, ← LieHom.map_lie, hxy, map_zero]
  obtain ⟨h, h'⟩ := Module.End.locallyNilpotent_isSemisimple_unique hn hs hn' hs' (hc hns)
    (hc hns') (by rw [← map_add, heq, map_add])
  exact ⟨hV h, hV h'⟩

end Derivation
