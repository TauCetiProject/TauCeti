/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ContravariantDual
public import TauCeti.Algebra.Coalgebra.Comodule.LinearHom.Basic

/-!
# Invariant tensors and morphisms out of a dual comodule

Let `H` be a commutative Hopf algebra over `R`, let `M` be a finite projective `H`-comodule and
`N` an arbitrary one. A tensor `w = ∑ mᵢ ⊗ nᵢ` in `M ⊗ N` contracts functionals on `M` to vectors
of `N`, by `φ ↦ ∑ φ(mᵢ) nᵢ`. If `w` is invariant under the diagonal coaction, this contraction is
a morphism of comodules from the dual `Mᵛ` to `N`. For a representation of an affine group this is
the familiar statement that an invariant vector of `M ⊗ N` is an equivariant map `Mᵛ → N`.

The construction composes three known facts: evaluation `M → Mᵛᵛ` is a morphism of comodules,
because the antipode of a commutative Hopf algebra is an involution
(`TauCeti.Comodule.dualEval`); the comodule of linear maps `Mᵛ → N` is the tensor
product `Mᵛᵛ ⊗ N` (`TauCeti.Comodule.linearHom`); and its fixed vectors are the morphisms of
comodules (`TauCeti.Comodule.mem_fixedSubcomodule_linearHom_iff`).

The file also describes the invariant vectors of a dual comodule, and shows that the dual of a
comodule with trivial coaction has trivial coaction.

## Main declarations

* `TauCeti.Comodule.mem_fixedSubcomodule_dual_iff`: the invariant functionals, in terms of matrix
  coefficients.
* `TauCeti.Comodule.fixedSubcomodule_dual_eq_top`: the dual of a trivial coaction is trivial.
  `TauCeti.Comodule.fixedSubcomodule_corestrict_dual_eq_top` is the version for the restriction
  along a morphism of bialgebras.
* `TauCeti.Comodule.Hom.ofFixedTensor`: the morphism `Mᵛ → N` contracting against an invariant
  tensor of `M ⊗ N`.
* `TauCeti.Comodule.Hom.ofFixedTensor_apply`: it sends `φ` to the contraction of `φ` with the
  first factor of the tensor.
-/

public section

open scoped TensorProduct

universe u v w x

namespace TauCeti.Comodule

section Dual

variable {R : Type u} {H : Type v} {M : Type w}
variable [CommSemiring R] [Semiring H] [HopfAlgebra R H]
variable [AddCommMonoid M] [Module R M] [Comodule R H M]
variable [Module.Finite R M] [Module.Projective R M]

attribute [local instance] dual

/-- **Invariant functionals.** A functional `φ` is an invariant vector of the dual comodule exactly
when the antipode sends each matrix coefficient `c(φ, m)` to the scalar `φ m`. -/
theorem mem_fixedSubcomodule_dual_iff {φ : Module.Dual R M} :
    φ ∈ fixedSubcomodule R H (Module.Dual R M) ↔
      ∀ m, HopfAlgebra.antipode R (matrixCoefficient (C := H) φ m) = φ m • (1 : H) := by
  rw [mem_fixedSubcomodule, dual_coact, ← (dualTensorHom_bijective (R := R)).1.eq_iff,
    LinearMap.ext_iff]
  simp only [dualTensorHom_dualCoact_apply, dualTensorHom_apply]

/-- The dual of a comodule with trivial coaction has trivial coaction. -/
theorem fixedSubcomodule_dual_eq_top (h : fixedSubcomodule R H M = ⊤) :
    fixedSubcomodule R H (Module.Dual R M) = ⊤ := by
  refine Subcomodule.ext fun φ ↦ iff_of_true (mem_fixedSubcomodule_dual_iff.mpr fun m ↦ ?_)
    (Subcomodule.mem_top φ)
  rw [matrixCoefficient_def, fixedSubcomodule_eq_top_iff.mp h m]
  simp

/-- If a comodule has trivial coaction after corestriction along a morphism of bialgebras, then so
does its dual. -/
theorem fixedSubcomodule_corestrict_dual_eq_top {K : Type*} [Semiring K] [HopfAlgebra R K]
    (f : H →ₐc[R] K)
    (h : letI := Corestrict (M := M) f.toCoalgHom; fixedSubcomodule R K M = ⊤) :
    letI := Corestrict (M := Module.Dual R M) f.toCoalgHom
    fixedSubcomodule R K (Module.Dual R M) = ⊤ := by
  rw [corestrict_dual]
  let _ := Corestrict (M := M) f.toCoalgHom
  exact fixedSubcomodule_dual_eq_top h

end Dual

end TauCeti.Comodule

namespace TauCeti.Comodule.Hom

variable {R : Type u} {H : Type v} {M : Type w} {N : Type x}
variable [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
variable [AddCommMonoid M] [Module R M] [Comodule R H M]
variable [Module.Finite R M] [Module.Projective R M]
variable [AddCommMonoid N] [Module R N] [Comodule R H N]

attribute [local instance] dual tensor linearHom

/-- **An invariant tensor of `M ⊗ N` is a morphism from the dual of `M` to `N`.** For a finite
projective comodule `M` over a commutative Hopf algebra and a tensor `w = ∑ mᵢ ⊗ nᵢ` fixed by the
diagonal coaction on `M ⊗ N`, the contraction `φ ↦ ∑ φ(mᵢ) nᵢ` is a morphism of comodules from
the dual comodule of `M` to `N`. -/
noncomputable def ofFixedTensor (w : M ⊗[R] N) (hw : w ∈ fixedSubcomodule R H (M ⊗[R] N)) :
    Hom R H (Module.Dual R M) N where
  toLinearMap := dualTensorHom R (Module.Dual R M) N
    (TensorProduct.map (Module.Dual.eval R M) LinearMap.id w)
  map_coact := by
    -- Evaluation is a morphism from `M` to its double dual, so the image of `w` in the tensor
    -- product of the double dual of `M` and `N` is invariant,
    have h := (tensorMap (dualEval R H M) (Hom.id R H N)).mem_fixedSubcomodule hw
    rw [Comodule.mem_fixedSubcomodule, tensorMap_apply, dualEval_toLinearMap] at h
    -- and the corresponding linear map is a fixed vector of the comodule of linear maps.
    refine (mem_fixedSubcomodule_linearHom_iff _).mp ?_
    have hsymm (t : Module.Dual R (Module.Dual R M) ⊗[R] N) :
        (dualTensorHomEquiv R (Module.Dual R M) N).symm
          (dualTensorHom R (Module.Dual R M) N t) = t := by
      rw [← toLinearMap_dualTensorHomEquiv]
      exact (dualTensorHomEquiv R (Module.Dual R M) N).symm_apply_apply t
    rw [Comodule.mem_fixedSubcomodule, linearHom_coact, hsymm]
    exact (congrArg (TensorProduct.map (dualTensorHom R (Module.Dual R M) N) LinearMap.id) h).trans
      (TensorProduct.map_tmul _ _ _ _)

/-- The morphism attached to an invariant tensor contracts a functional with the first factor of
the tensor: it sends `φ` to `∑ φ(mᵢ) nᵢ` for the tensor `∑ mᵢ ⊗ nᵢ`. -/
@[simp]
theorem ofFixedTensor_apply (w : M ⊗[R] N) (hw : w ∈ fixedSubcomodule R H (M ⊗[R] N))
    (φ : Module.Dual R M) :
    ofFixedTensor w hw φ = TensorProduct.lid R N (φ.rTensor N w) := by
  have h : ∀ t : M ⊗[R] N, dualTensorHom R (Module.Dual R M) N
      (TensorProduct.map (Module.Dual.eval R M) LinearMap.id t) φ =
        TensorProduct.lid R N (φ.rTensor N t) := fun t ↦ by
    induction t with
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul m n => simp
  exact h w

end TauCeti.Comodule.Hom
