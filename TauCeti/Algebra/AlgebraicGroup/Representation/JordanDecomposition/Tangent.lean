/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.JordanChevalley
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Tangent
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.Algebra.Coalgebra.Comodule.Transport
import TauCeti.LinearAlgebra.End.LocallyNilpotent
import TauCeti.LinearAlgebra.End.Nilpotent.Basic
import TauCeti.LinearAlgebra.JordanChevalley.Additive

/-!
# Jordan decomposition of tangent vectors

Let `G = Spec H` be an affine group over a perfect field `k`. Every tangent vector `d` of `G` at the
identity is a sum `d = n + s` of commuting tangent vectors such that, on every finite-dimensional
representation of `G`, the vector `n` acts by a nilpotent endomorphism and `s` by a semisimple one.
So the additive Jordan–Chevalley decompositions of the actions of `d` come from `Lie G`. The group
need be neither smooth nor of finite type, and `k` can have any characteristic. If `G` has a
faithful finite-dimensional representation, then the action on it determines `n` and `s`.

The proof is Tannakian. The tangent vectors are the tensor derivations of the forgetful functor on
finite-dimensional representations (`TauCeti.Tannaka.tensorDerivationsLieEquivDerivation`). The
nilpotent parts of the components of a tensor derivation form again a tensor derivation, and so do
the semisimple parts, because the additive Jordan–Chevalley decomposition is functorial and
compatible with tensor products.

The analogous decomposition of points is in
`TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic`.

## Main results

* `TauCeti.Tannaka.exists_isNilpotent_isSemisimple`: a tensor derivation over a perfect field is the
  sum of a componentwise nilpotent and a componentwise semisimple one that commute.
* `Derivation.exists_isNilpotent_isSemisimple_differential`: existence of the Jordan decomposition
  of a tangent vector.
* `Derivation.isNilpotent_isSemisimple_differential_unique`: its uniqueness, if there is a faithful
  finite-dimensional representation.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §4.4.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct

universe u v w

namespace TauCeti.Tannaka

variable {k : Type u} [CommRing k] {H : Type v} [Ring H] [Bialgebra k H]
  {K : Type u} [Field K] [PerfectField K] [Algebra k K]

/-- **The Jordan decomposition of a tensor derivation.** Over a perfect field, the nilpotent parts
of the components of a tensor derivation form a tensor derivation, and so do the semisimple
parts. -/
theorem exists_isNilpotent_isSemisimple (D : tensorDerivations k H K) :
    ∃ N S : tensorDerivations k H K, D = N + S ∧ ∀ M,
      IsNilpotent (N.val M) ∧ (S.val M).IsSemisimple ∧ Commute (N.val M) (S.val M) := by
  let _ (M : FGComoduleCat.{u, v, u} k H) : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  choose n hn s hs hnn hss h using fun M : FGComoduleCat.{u, v, u} k H ↦
    (D.val M).exists_isNilpotent_isSemisimple
  have hc M : Commute (n M) (s M) :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute (hs M)
      (Algebra.commute_of_mem_adjoin_self (hn M)).symm
  have hnn' M := (hnn M).exists_pow_apply_eq_zero
  obtain ⟨hnat, htens, hunit⟩ := (mem_tensorDerivations_iff ..).mp D.property
  have hnat' {M N : FGComoduleCat.{u, v, u} k H} (g : M ⟶ N) :=
    Module.End.comp_eq_comp_of_locallyNilpotent_of_isSemisimple (hnn' M) (hss M) (hc M)
      (hnn' N) (hss N) (hc N) (f := g.hom.toLinearMap.baseChange K) (by rw [← h, ← h]; exact hnat g)
  have htens' (M N : FGComoduleCat.{u, v, u} k H) :=
    Module.End.comp_rTensor_add_lTensor_eq_comp_of_locallyNilpotent_of_isSemisimple
      (hnn' M) (hss M) (hc M) (hnn' N) (hss N) (hc N)
      (hnn' (M ⊗ N : FGComoduleCat k H)) (hss _) (hc _)
      (f := (AlgebraTensorModule.distribBaseChange k K M N).symm.toLinearMap)
      (by rw [← h, ← h, ← h]; exact htens M N)
  have hu := Module.End.isNilpotent_isSemisimple_unique (hnn (𝟙_ _)) (hss (𝟙_ _)) .zero
    Module.End.isSemisimple_zero (hc _) (.zero_left _)
    ((h _).symm.trans (hunit.trans (add_zero _).symm))
  exact ⟨⟨n, (mem_tensorDerivations_iff ..).mpr
      ⟨fun g ↦ (hnat' g).1, fun M N ↦ (htens' M N).1, hu.1⟩⟩,
    ⟨s, (mem_tensorDerivations_iff ..).mpr
      ⟨fun g ↦ (hnat' g).2, fun M N ↦ (htens' M N).2, hu.2⟩⟩,
    Subtype.ext (funext h), fun M ↦ ⟨hnn M, hss M, hc M⟩⟩

end TauCeti.Tannaka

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
  obtain ⟨N, S, h, hNS⟩ := Tannaka.exists_isNilpotent_isSemisimple (e.symm d)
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

/-- **Uniqueness of the Jordan decomposition of a tangent vector.** Let `V` be a faithful
finite-dimensional representation of an affine group over a perfect field. A tangent vector at the
identity is in at most one way a sum `n + s` of commuting tangent vectors such that `n` acts
nilpotently, and `s` semisimply, on `V`. -/
theorem isNilpotent_isSemisimple_differential_unique {k H V : Type u} [Field k] [PerfectField k]
    [CommRing H] [HopfAlgebra k H] [AddCommGroup V] [Module k V] [Comodule k H V]
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    {n s n' s' : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hns : ⁅n, s⁆ = 0) (hns' : ⁅n', s'⁆ = 0)
    (hn : IsNilpotent (Comodule.differential (R := k) (H := H) (M := V) n))
    (hs : (Comodule.differential (R := k) (H := H) (M := V) s).IsSemisimple)
    (hn' : IsNilpotent (Comodule.differential (R := k) (H := H) (M := V) n'))
    (hs' : (Comodule.differential (R := k) (H := H) (M := V) s').IsSemisimple)
    (heq : n + s = n' + s') : n = n' ∧ s = s' := by
  have := hV.finite
  have hc {x y : Derivation k H (Bialgebra.CounitAlgebra k H k)} (hxy : ⁅x, y⁆ = 0) :
      Commute (Comodule.differential (R := k) (H := H) (M := V) x)
        (Comodule.differential (R := k) (H := H) (M := V) y) := by
    rw [commute_iff_lie_eq, ← LieHom.map_lie, hxy, map_zero]
  obtain ⟨h, h'⟩ := Module.End.isNilpotent_isSemisimple_unique hn hs hn' hs' (hc hns) (hc hns')
    (by rw [← map_add, heq, map_add])
  exact ⟨hV.differential_injective h, hV.differential_injective h'⟩

end Derivation
