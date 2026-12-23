/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Tuple

/-!
# Component idempotents in the invariant functions on tuples

Let `H` be an affine group over `O` with the coordinate algebra `C`, let `N → H` be a homomorphism
of affine groups with the map `r : C → O[N]` on coordinate algebras, and let `π : H → Q` be a
homomorphism to a finite constant group that is trivial on `N`. For a finite index type `ι` and
`q ∈ Q^ι`, the indicator function `e_q` of the preimage of `q` under `H^ι → Q^ι` is invariant under
simultaneous conjugation by `N`. These functions are complete orthogonal idempotents in the algebra
`O[H^ι]^N`.

The main example is `Q = H / H⁰` and `N = H⁰`. Then `e_q` is the indicator function of a component
of `H^ι`. When `Q` is not commutative, `e_q` is in general not invariant under conjugation by `H`.

## Main declarations

* `TauCeti.HopfAlgebra.componentIdempotent`: the idempotent `e_q`.
* `TauCeti.HopfAlgebra.completeOrthogonalIdempotents_componentIdempotent`: the elements `e_q` are
  complete orthogonal idempotents.
* `TauCeti.HopfAlgebra.componentIdempotent_eq_prod`: `e_q` is the product of the idempotents of the
  entries of `q`.
-/

public section

noncomputable section

open Function PiTensorProduct TensorProduct WithConv

namespace TauCeti.HopfAlgebra

universe u v w

variable {O : Type u} {C : Type v} {N : Type w} [CommRing O] [CommSemiring C] [HopfAlgebra O C]
  [CommSemiring N] [Bialgebra O N] {Q : Type*} [Group Q] [Finite Q]
  {r : C →ₐc[O] N} {p : ConstantGroup.coordinateRing O Q →ₐc[O] C}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Type*} [CommSemiring S] [Algebra O S]

/-- The component idempotent `e_q` of a tuple `q` in the finite group `Q`: the indicator function
of the preimage of `q` under `H^ι → Q^ι`. Here `p` is the map of the projection `H → Q` on
coordinate algebras. By the hypothesis `hp` the projection is trivial on `N`, so `e_q` is invariant
under conjugation by `N`. -/
def componentIdempotent (hp : ∀ x, r (p x) = algebraMap O N (Coalgebra.counit x)) (q : ι → Q) :
    tupleInvariantsAlong r ι :=
  ⟨tprod O fun i ↦ p (ConstantGroup.delta O Q (q i)),
    mem_tupleInvariantsAlong_iff.mpr fun S _ _ g x ↦ by
      have h (i : ι) : BialgHom.mapDomain p
          (BialgHom.mapDomain r g * x i * (BialgHom.mapDomain r g)⁻¹) =
            BialgHom.mapDomain p (x i) := by
        have hinv : BialgHom.mapDomain p (BialgHom.mapDomain r g)⁻¹ = 1 := by
          simpa only [map_mul, BialgHom.mapDomain_mapDomain_eq_one hp, one_mul, map_one] using
            congrArg (BialgHom.mapDomain p) (mul_inv_cancel (BialgHom.mapDomain r g))
        rw [map_mul, map_mul, BialgHom.mapDomain_mapDomain_eq_one hp, hinv, one_mul, mul_one]
      rw [tupleEval_tprod, tupleEval_tprod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simpa using congrArg (fun y ↦ y.ofConv (ConstantGroup.delta O Q (q i))) (h i)⟩

variable (hp : ∀ x, r (p x) = algebraMap O N (Coalgebra.counit x))

theorem coe_componentIdempotent (q : ι → Q) :
    (componentIdempotent hp q : ⨂[O] _ : ι, C) =
      tprod O fun i ↦ p (ConstantGroup.delta O Q (q i)) :=
  (rfl)

/-- The value of a component idempotent at a tuple of points. -/
@[simp]
theorem tupleEval_componentIdempotent (q : ι → Q) (x : ι → WithConv (C →ₐ[O] S)) :
    tupleEval x (componentIdempotent hp q : ⨂[O] _ : ι, C) =
      ∏ i, (x i).ofConv (p (ConstantGroup.delta O Q (q i))) := by
  rw [coe_componentIdempotent, tupleEval_tprod]

/-- The inclusion of algebras of invariant functions preserves the component idempotents. -/
@[simp]
theorem inclusion_componentIdempotent {N' : Type*} [CommSemiring N'] [Bialgebra O N']
    {r' : C →ₐc[O] N'} {hp' : ∀ x, r' (p x) = algebraMap O N' (Coalgebra.counit x)}
    (h : tupleInvariantsAlong r ι ≤ tupleInvariantsAlong r' ι) (q : ι → Q) :
    Subalgebra.inclusion h (componentIdempotent hp q) = componentIdempotent hp' q :=
  (rfl)

/-- The functions `e_q` for all tuples `q` are complete orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_componentIdempotent [Fintype Q] :
    CompleteOrthogonalIdempotents
      (componentIdempotent hp : (ι → Q) → tupleInvariantsAlong r ι) := by
  have hδ := ConstantGroup.completeOrthogonalIdempotents_map_delta O Q
    (p : ConstantGroup.coordinateRing O Q →+* C)
  refine ⟨⟨fun q ↦ Subtype.ext ?_, fun q q' hq ↦ Subtype.ext ?_⟩, Subtype.ext ?_⟩
  · rw [Subalgebra.coe_mul, coe_componentIdempotent, tprod_mul_tprod]
    exact congrArg (tprod O) (funext fun i ↦ hδ.idem (q i))
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hq
    simp only [Subalgebra.coe_mul, coe_componentIdempotent, tprod_mul_tprod,
      Subalgebra.coe_zero]
    exact (tprod O).map_coord_zero i (hδ.ortho hi)
  · simp only [← Subalgebra.val_apply, map_sum, map_one]
    simp only [Subalgebra.val_apply, coe_componentIdempotent]
    rw [← MultilinearMap.map_sum (tprod O) fun (_ : ι) j ↦ p (ConstantGroup.delta O Q j)]
    exact congrArg (tprod O) (funext fun _ ↦ hδ.complete)

/-- A component idempotent is the product of the idempotents of its entries. -/
theorem componentIdempotent_eq_prod (q : ι → Q) :
    componentIdempotent hp q =
      ∏ i, reindexInvariants (fun _ : Fin 1 ↦ i) (componentIdempotent hp fun _ ↦ q i) :=
  Subtype.ext <| by
    simp only [SubmonoidClass.coe_finsetProd, coe_reindexInvariants, coe_componentIdempotent,
      fiberwiseMul_tprod, Fin.prod_univ_one]
    exact tprod_eq_prod_singleAlgHom _

end TauCeti.HopfAlgebra
