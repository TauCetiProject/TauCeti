/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.SemilinearAut
public import TauCeti.Algebra.HopfAlgebra.Form
public import TauCeti.FieldTheory.Galois.Algebra.Descent
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Galois descent of Hopf algebras

Let `L / k` be a Galois extension, possibly of infinite degree, and let `H` be a Hopf algebra over
`L` with a continuous semilinear action of `Gal(L/k)` by semilinear automorphisms of the bialgebra.
Then the invariants `H₀` are a Hopf algebra over `k`, and multiplication is an equivariant
isomorphism of bialgebras `L ⊗[k] H₀ ≃ₐc[L] H`. For commutative `H` this says that a descent datum
on an affine group over `L` is effective: such a group with a semilinear action of `Gal(L/k)` comes
from a group over `k`. The inner forms of a group over `k` are obtained in this way, from its
standard action twisted by a cocycle.

`TauCeti.ContinuousSemilinearAction.baseChangeEquiv` gives the descended algebra. Here the
invariants are shown to be stable under the Hopf operations of `H`. No finiteness and no
commutativity is assumed. The compatibility with the antipode is automatic.

## Main definitions

* `TauCeti.ContinuousSemilinearAction.IsBialgebraAction`: each element of the Galois group acts by a
  semilinear automorphism of the bialgebra.
* `TauCeti.ContinuousSemilinearAction.IsBialgebraAction.hopfAlgebra`: the Hopf algebra structure on
  the invariants.
* `TauCeti.ContinuousSemilinearAction.IsBialgebraAction.baseChangeBialgEquiv`: the isomorphism of
  bialgebras `L ⊗[k] H₀ ≃ₐc[L] H`.

## Main results

* `TauCeti.ContinuousSemilinearAction.isBialgebraAction_iff`: the criterion for a bialgebra action.
* `TauCeti.ContinuousSemilinearAction.isBialgebraAction_standard`: for an integral extension
  `L / k`, the standard action on `L ⊗[k] B` is a bialgebra action for a bialgebra `B` over `k`.
* `TauCeti.ContinuousSemilinearAction.IsBialgebraAction.isStableUnderHopfOps`: the invariants are
  stable under the Hopf operations. In the same namespace, `tensorSquareMap_comul`,
  `algebraMap_counit` and `coe_antipode` identify the descended operations with those of `H`.
* `TauCeti.galois_descent_hopfAlgebra`: a commutative Hopf algebra with such an action is
  equivariantly the scalar extension of a commutative Hopf algebra over `k`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Appendix A.64.
-/

public section

open Coalgebra
open scoped TensorProduct

universe u v w

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

namespace TauCeti

namespace ContinuousSemilinearAction

variable {k : Type u} {L : Type v} {H : Type w} [Field k] [Field L] [Algebra k L]

/-- A continuous semilinear action on a bialgebra `H` over `L` is a **bialgebra action** when each
element of `Gal(L/k)` acts by a semilinear automorphism of the bialgebra, so that the action is
compatible with the counit and the comultiplication. -/
def IsBialgebraAction [Semiring H] [Bialgebra L H] (act : ContinuousSemilinearAction k L H) :
    Prop :=
  ∀ σ : L ≃ₐ[k] L, ∃ φ : SemilinearAut H σ.toRingEquiv, ∀ x, φ x = act.ρ σ x

/-- A bialgebra action is precisely an action represented by semilinear bialgebra automorphisms. -/
theorem isBialgebraAction_iff [Semiring H] [Bialgebra L H]
    {act : ContinuousSemilinearAction k L H} :
    act.IsBialgebraAction ↔
      ∀ σ : L ≃ₐ[k] L, ∃ φ : SemilinearAut H σ.toRingEquiv, ∀ x, φ x = act.ρ σ x :=
  Iff.rfl

/-- For an integral extension `L / k`, the standard action on the scalar extension of a bialgebra
over `k` is a bialgebra action. -/
theorem isBialgebraAction_standard [Algebra.IsIntegral k L] (B : Type*) [Semiring B]
    [Bialgebra k B] : (standard k L B).IsBialgebraAction := fun σ ↦
  ⟨SemilinearAut.standard B σ, fun x ↦ by
    rw [SemilinearAut.standard_apply, standard_ρ_apply]⟩

variable [IsGalois k L] [Ring H]

/-- The invariants of a continuous semilinear action are tensor separated: their tensor cube over
`k` injects into that of the algebra over `L`. -/
instance isTensorSeparated_invariants [Algebra L H] [Algebra k H] [IsScalarTower k L H]
    (act : ContinuousSemilinearAction k L H) :
    Subalgebra.IsTensorSeparated L act.invariants k :=
  .of_isBaseChange act.isBaseChange_invariants_val

namespace IsBialgebraAction

variable [HopfAlgebra L H] [Algebra k H] [IsScalarTower k L H]
  {act : ContinuousSemilinearAction k L H}

/-- An element of `H ⊗[L] H` which is fixed by `φ ⊗ φ` for the semilinear automorphisms `φ` of the
action comes from the tensor square of the invariants. -/
private theorem mem_range_tensorSquareMap
    (φ : ∀ σ : L ≃ₐ[k] L, SemilinearAut H σ.toRingEquiv) (hφ : ∀ σ x, φ σ x = act.ρ σ x)
    {y : H ⊗[L] H} (hy : ∀ σ, TensorProduct.map (φ σ).toLinearEquiv.toLinearMap
      (φ σ).toLinearEquiv.toLinearMap y = y) :
    y ∈ (Subalgebra.tensorSquareMap L act.invariants).range := by
  have hbc := act.isBaseChange_invariants_val.tensorSquareMap
  -- The tensor square of the action fixes the tensor square of the invariants.
  have hfix (σ : L ≃ₐ[k] L) (t : act.invariants ⊗[k] act.invariants) :
      TensorProduct.map (φ σ).toLinearEquiv.toLinearMap (φ σ).toLinearEquiv.toLinearMap
        (Subalgebra.tensorSquareMap L act.invariants t) =
          Subalgebra.tensorSquareMap L act.invariants t := by
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y =>
      rw [Subalgebra.tensorSquareMap_tmul, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
        SemilinearAut.coe_toLinearEquiv, hφ, hφ, act.ρ_coe_invariants, act.ρ_coe_invariants]
  -- So `L ⊗ (H₀ ⊗ H₀) ≃ H ⊗ H` carries the standard action to the tensor square of the action.
  have heq (σ : L ≃ₐ[k] L) (z : L ⊗[k] (act.invariants ⊗[k] act.invariants)) :
      TensorProduct.map (φ σ).toLinearEquiv.toLinearMap (φ σ).toLinearEquiv.toLinearMap
        (hbc.equiv z) = hbc.equiv (σ • z) := by
    -- ScalarAut uses the explicit ring homomorphism, whereas SemilinearAut uses the
    -- definitionally equal coercion (RingEquiv.toRingHom_eq_coe).
    let f : H →ₛₗ[σ.toRingEquiv.toRingHom] H := (φ σ).toLinearEquiv.toLinearMap
    refine (ScalarAut.map_smul_eq_of_forall_one_tmul σ hbc.equiv.toLinearMap
      (TensorProduct.map f f) (fun t ↦ ?_) z).symm
    rw [LinearEquiv.coe_toLinearMap, IsBaseChange.equiv_tmul, one_smul, AlgHom.toLinearMap_apply]
    exact hfix σ t
  obtain ⟨z, rfl⟩ := hbc.equiv.surjective y
  obtain ⟨t, rfl⟩ := (mem_invariants_standard z).1 <| (mem_invariants _).2 fun σ ↦ by
    rw [standard_ρ_apply]
    exact hbc.equiv.injective ((heq σ z).symm.trans (hy σ))
  exact (AlgHom.mem_range _).2 ⟨t, by
    rw [IsBaseChange.equiv_tmul, one_smul, AlgHom.toLinearMap_apply]⟩

/-- **The invariants are stable under the Hopf operations.** For a continuous semilinear action of
`Gal(L/k)` on a Hopf algebra by semilinear automorphisms of the bialgebra, the comultiplication, the
counit and the antipode restrict to the invariants. -/
theorem isStableUnderHopfOps (h : act.IsBialgebraAction) :
    act.invariants.IsStableUnderHopfOps L := by
  choose φ hφ using isBialgebraAction_iff.mp h
  have hfix {x : H} (hx : x ∈ act.invariants) (σ : L ≃ₐ[k] L) : φ σ x = x :=
    (hφ σ x).trans (act.mem_invariants.1 hx σ)
  refine ⟨fun x hx ↦ mem_range_tensorSquareMap φ hφ fun σ ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← SemilinearAut.comul_apply, hfix hx]
  · refine Algebra.mem_bot.2 ((InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ ↦ ?_)
    rw [← AlgEquiv.coe_toRingEquiv, ← SemilinearAut.counit_apply, hfix hx]
  · refine act.mem_invariants.2 fun σ ↦ ?_
    rw [← hφ, ← SemilinearAut.antipode_apply, hfix hx]

/-- **Galois descent of a Hopf algebra.** The Hopf algebra structure over `k` on the invariants of a
continuous semilinear action of `Gal(L/k)` by semilinear automorphisms of the bialgebra. This is not
an instance because it depends on the proof `h`. -/
-- Without exposure, the public comultiplication and counit lemmas cannot synthesize
-- `CoalgebraStruct k act.invariants`, nor can `baseChangeBialgEquiv` synthesize its
-- scalar extension.
@[expose, instance_reducible]
noncomputable def hopfAlgebra (h : act.IsBialgebraAction) : HopfAlgebra k act.invariants :=
  h.isStableUnderHopfOps.hopfAlgebra

-- These three lemmas give names for rewriting. The simp rules in `Form` already simplify
-- each left side, including the antipode via `antipode_hopfAlgebra` and `coe_antipode`.
/-- The tensor square map carries the descended comultiplication to that of `H`. -/
theorem tensorSquareMap_comul (h : act.IsBialgebraAction) (x : act.invariants) :
    letI : HopfAlgebra k act.invariants := h.hopfAlgebra
    Subalgebra.tensorSquareMap L act.invariants (Coalgebra.comul (R := k) x) =
      Coalgebra.comul (R := L) (x : H) :=
  h.isStableUnderHopfOps.tensorSquareMap_comul x

/-- The inclusion of `k` into `L` carries the descended counit to that of `H`. -/
theorem algebraMap_counit (h : act.IsBialgebraAction) (x : act.invariants) :
    letI : HopfAlgebra k act.invariants := h.hopfAlgebra
    algebraMap k L (Coalgebra.counit (R := k) x) = Coalgebra.counit (R := L) (x : H) :=
  h.isStableUnderHopfOps.algebraMap_counit x

/-- The antipode on the invariants agrees with the antipode of `H`. -/
theorem coe_antipode (h : act.IsBialgebraAction) (x : act.invariants) :
    letI : HopfAlgebra k act.invariants := h.hopfAlgebra
    ((HopfAlgebra.antipode k x : act.invariants) : H) = HopfAlgebra.antipode L (x : H) :=
  h.isStableUnderHopfOps.coe_antipode_hopfAlgebra x

/-- **Galois descent of a Hopf algebra.** The isomorphism `L ⊗[k] H₀ ≃ H`, `c ⊗ b ↦ c • b`, from the
scalar extension of the invariants is an isomorphism of bialgebras. -/
noncomputable def baseChangeBialgEquiv (h : act.IsBialgebraAction) :
    letI : HopfAlgebra k act.invariants := h.hopfAlgebra
    L ⊗[k] act.invariants ≃ₐc[L] H :=
  h.isStableUnderHopfOps.baseChangeBialgEquivOfIsBaseChange act.isBaseChange_invariants_val

/-- The descent isomorphism of Hopf algebras sends `c ⊗ b` to `c • b`. -/
@[simp]
theorem baseChangeBialgEquiv_tmul (h : act.IsBialgebraAction) (c : L) (b : act.invariants) :
    h.baseChangeBialgEquiv (c ⊗ₜ b) = c • (b : H) :=
  h.isStableUnderHopfOps.baseChangeBialgEquivOfIsBaseChange_tmul _ c b

/-- The descent isomorphism of Hopf algebras is that of the underlying algebras. -/
theorem baseChangeBialgEquiv_apply (h : act.IsBialgebraAction) (x : L ⊗[k] act.invariants) :
    h.baseChangeBialgEquiv x = act.baseChangeEquiv x := by
  let : HopfAlgebra k act.invariants := h.hopfAlgebra
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul c b => rw [baseChangeBialgEquiv_tmul, baseChangeEquiv_tmul]

/-- The descent isomorphism carries the standard action on `L ⊗[k] H₀` to the given action. -/
theorem ρ_baseChangeBialgEquiv (h : act.IsBialgebraAction) (σ : L ≃ₐ[k] L)
    (x : L ⊗[k] act.invariants) :
    act.ρ σ (h.baseChangeBialgEquiv x) = h.baseChangeBialgEquiv (σ • x) := by
  rw [baseChangeBialgEquiv_apply, baseChangeBialgEquiv_apply, ρ_baseChangeEquiv]

end IsBialgebraAction

end ContinuousSemilinearAction

/-- **Effectivity of Galois descent for affine groups, on coordinate algebras.** A commutative Hopf
algebra over `L` with a continuous semilinear action of `Gal(L/k)` by semilinear automorphisms of
the bialgebra is equivariantly the scalar extension of a commutative Hopf algebra over `k`. -/
theorem galois_descent_hopfAlgebra (k : Type u) (L : Type v) (H : Type w) [Field k] [Field L]
    [Algebra k L] [IsGalois k L] [CommRing H] [HopfAlgebra L H]
    (act : ContinuousSemilinearAction k L H) (h : act.IsBialgebraAction) :
    ∃ (B : Type w) (_ : CommRing B) (_ : HopfAlgebra k B) (e : L ⊗[k] B ≃ₐc[L] H),
      ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] B), act.ρ σ (e x) = e (σ • x) := by
  let : Algebra k H := Algebra.restrictScalars k L H
  have : IsScalarTower k L H := IsScalarTower.restrictScalars k L H
  exact ⟨act.invariants, inferInstance, h.hopfAlgebra, h.baseChangeBialgEquiv,
    h.ρ_baseChangeBialgEquiv⟩

end TauCeti
