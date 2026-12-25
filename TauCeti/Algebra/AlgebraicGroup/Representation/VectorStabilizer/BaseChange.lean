/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer

/-!
# Stabilizers of vectors under corestriction and base change

Let `v` be a vector of a representation `M` of an affine group `G = Spec H` over a field `k`. The
points of `G` in the stabilizer of `v` are the points fixing `1 ⊗ v`
(`TauCeti.Comodule.stabilizerHopfIdeal_le_ker_iff`). This file transports that criterion along the
two standard operations on representations, as
`TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer.BaseChange` does for the stabilizer of a
subspace.

* **Restriction along a homomorphism.** For a homomorphism `G₂ → G₁` with coordinate morphism
  `φ : H₁ → H₂`, a point of `G₂` fixes `v` exactly when its image in `G₁` does.
* **Extension of scalars.** For an extension `K / k`, a point of `G_K` fixes `1 ⊗ v` in `K ⊗[k] M`
  exactly when the corresponding point of `G` fixes `v`.

Evaluating at the universal point gives the statements about whole stabilizers.

## Main declarations

* `TauCeti.Comodule.stabilizerHopfIdeal_corestrict_le_ker_iff`,
  `TauCeti.Comodule.stabilizerHopfIdeal_corestrict_eq_bot_iff`: the stabilizer of a vector under
  restriction along a homomorphism.
* `TauCeti.Comodule.stabilizerHopfIdeal_baseChange_le_ker_iff`,
  `TauCeti.Comodule.stabilizerHopfIdeal_baseChange_eq_bot_iff`: the stabilizer of a vector under
  extension of scalars.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 4 and 10.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

section Corestrict

variable {k H₁ H₂ M : Type*} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [AddCommGroup M] [Module k M] [Comodule k H₁ M]

/-- **The stabilizer of a vector under restriction along a homomorphism.** Let `φ : H₁ → H₂` be
the coordinate morphism of a homomorphism `G₂ → G₁`, and regard the representation `M` of `G₁` as
a representation of `G₂` by corestriction. A point `g` of `G₂` fixes `v` exactly when its image
`g ∘ φ` in `G₁` does. -/
theorem stabilizerHopfIdeal_corestrict_le_ker_iff (v : M) (φ : H₁ →ₐc[k] H₂)
    {A : Type*} [CommRing A] [Algebra k A] (g : H₂ →ₐ[k] A) :
    (letI : Comodule k H₂ M := Corestrict φ.toCoalgHom;
      (stabilizerHopfIdeal k H₂ v).toIdeal ≤ RingHom.ker (g : H₂ →+* A)) ↔
      (stabilizerHopfIdeal k H₁ v).toIdeal ≤
        RingHom.ker (g.comp (φ : H₁ →ₐ[k] H₂) : H₁ →+* A) := by
  let _ : Comodule k H₂ M := Corestrict φ.toCoalgHom
  have h₂ := stabilizerHopfIdeal_le_ker_iff (H := H₂) v (WithConv.toConv g)
  have h₁ := stabilizerHopfIdeal_le_ker_iff (H := H₁) v (WithConv.toConv (g.comp φ))
  rw [WithConv.ofConv_toConv] at h₁ h₂
  rw [h₂, h₁, endOfPoint_corestrict]

/-- **Fixed vectors of a restriction.** The vector `v` is fixed by `G₂`, acting on `M` through
`φ`, exactly when the image of `G₂` fixes `v`: `φ` kills the defining Hopf ideal of the stabilizer
of `v` in `G₁`. -/
theorem stabilizerHopfIdeal_corestrict_eq_bot_iff (v : M) (φ : H₁ →ₐc[k] H₂) :
    (letI : Comodule k H₂ M := Corestrict φ.toCoalgHom;
      stabilizerHopfIdeal k H₂ v = ⊥) ↔
      (stabilizerHopfIdeal k H₁ v).toIdeal ≤
        RingHom.ker ((φ : H₁ →ₐ[k] H₂) : H₁ →+* H₂) := by
  let _ : Comodule k H₂ M := Corestrict φ.toCoalgHom
  have h := stabilizerHopfIdeal_corestrict_le_ker_iff v φ (AlgHom.id k H₂)
  rw [AlgHom.id_comp] at h
  rw [← h, HopfIdeal.toIdeal_le_ker_iff_of_injective (f := AlgHom.id k H₂)
    (AlgHom.coe_id k H₂ ▸ Function.injective_id)]

end Corestrict

section BaseChange

variable {k K H M : Type*} [Field k] [Field K] [Algebra k K] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup M] [Module k M] [Comodule k H M]

/-- **The stabilizer of a vector under extension of scalars.** For an extension `K / k`, a point
`f` of `G_K = Spec (K ⊗[k] H)` fixes `1 ⊗ v` in `K ⊗[k] M` exactly when the corresponding point
`h ↦ f (1 ⊗ h)` of `G` fixes `v`. -/
theorem stabilizerHopfIdeal_baseChange_le_ker_iff (v : M) {A : Type*} [CommRing A]
    [Algebra k A] [Algebra K A] [IsScalarTower k K A] (f : K ⊗[k] H →ₐ[K] A) :
    (letI := Comodule.baseChange (R := k) (H := H) (M := M) K;
      (stabilizerHopfIdeal K (K ⊗[k] H) ((1 : K) ⊗ₜ[k] v)).toIdeal ≤
        RingHom.ker (f : K ⊗[k] H →+* A)) ↔
      (stabilizerHopfIdeal k H v).toIdeal ≤
        RingHom.ker ((f.restrictScalars k).comp Algebra.TensorProduct.includeRight : H →+* A) := by
  let _ := Comodule.baseChange (R := k) (H := H) (M := M) K
  let f' : H →ₐ[k] A := (AlgHom.liftEquiv k K H A).symm f
  have hf : AlgHom.liftEquiv k K H A f' = f := (AlgHom.liftEquiv k K H A).apply_symm_apply f
  have hf' : (f.restrictScalars k).comp Algebra.TensorProduct.includeRight = f' := by
    ext x
    simp [f']
  have h₂ := stabilizerHopfIdeal_le_ker_iff (H := K ⊗[k] H) ((1 : K) ⊗ₜ[k] v)
    (WithConv.toConv f)
  have h₁ := stabilizerHopfIdeal_le_ker_iff (H := H) v (WithConv.toConv f')
  rw [WithConv.ofConv_toConv] at h₁ h₂
  have h := cancelBaseChange_endOfPoint_liftEquiv (K := K) (R := A) f'
    ((1 : A) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] v))
  rw [hf, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul] at h
  rw [hf', h₂, h₁, ← h,
    ← (TensorProduct.AlgebraTensorModule.cancelBaseChange k K A A M).injective.eq_iff,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]

/-- **Fixed vectors under extension of scalars.** For an extension `K / k`, the vector `1 ⊗ v` of
`K ⊗[k] M` is fixed by `G_K` exactly when `v` is fixed by `G`. -/
theorem stabilizerHopfIdeal_baseChange_eq_bot_iff (v : M) :
    (letI := Comodule.baseChange (R := k) (H := H) (M := M) K;
      stabilizerHopfIdeal K (K ⊗[k] H) ((1 : K) ⊗ₜ[k] v) = ⊥) ↔
      stabilizerHopfIdeal k H v = ⊥ := by
  let _ := Comodule.baseChange (R := k) (H := H) (M := M) K
  have h := stabilizerHopfIdeal_baseChange_le_ker_iff (K := K) v (AlgHom.id K (K ⊗[k] H))
  have hinj : Function.Injective
      (((AlgHom.id K (K ⊗[k] H)).restrictScalars k).comp Algebra.TensorProduct.includeRight) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
  rwa [HopfIdeal.toIdeal_le_ker_iff_of_injective (f := AlgHom.id K (K ⊗[k] H))
      (AlgHom.coe_id K (K ⊗[k] H) ▸ Function.injective_id),
    HopfIdeal.toIdeal_le_ker_iff_of_injective hinj] at h

end BaseChange

end TauCeti.Comodule
