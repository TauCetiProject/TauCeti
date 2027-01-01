/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
public import TauCeti.Algebra.Bialgebra.Tensor.Product
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.MonoidAlgebra.TensorProduct

/-!
# The monoid algebra of a product is the tensor product of monoid algebras

For two monoids `G` and `H`, the canonical map `single (g, h) 1 ↦ single g 1 ⊗ₜ
single h 1` is an isomorphism of `R`-bialgebras `R[G × H] ≃ₐc[R] R[G] ⊗[R] R[H]`.

The underlying linear equivalence is Mathlib's `MonoidAlgebra.tensorEquiv` (inverted); this file
shows that it is multiplicative and compatible with the counits and comultiplications.

This is generic monoid-algebra API used by the diagonalizable-group product calculation.

## Main definitions

* `TauCeti.MonoidAlgebra.prodTensorBialgEquiv`: the bialgebra isomorphism
  `R[G × H] ≃ₐc[R] R[G] ⊗[R] R[H]`.

## Main results

* `MonoidAlgebra.mapDomainBialgHom_fst_comp_prodTensorBialgEquiv_symm` and
  `MonoidAlgebra.mapDomainBialgHom_snd_comp_prodTensorBialgEquiv_symm`: under this isomorphism, the
  morphisms induced by the projections of `G × H` are the counit projections of the tensor product.
* `MonoidAlgebra.mapDomainBialgHom_coprod_prodTensorBialgEquiv_symm_tmul`: under this
  isomorphism, the morphism induced by `φ.coprod ψ : G × H → P` is the product of the morphisms
  induced by `φ` and `ψ`.
* `TauCeti.MonoidAlgebra.mapDomainBialgHom_coprod_surjective`: if `D(X)` is a closed diagonalizable
  subgroup of a product `G × G'` whose projections to the factors factor through `D(M)` and `D(N)`,
  then `D(X) → D(M × N)` is a closed immersion.

## References

The linear equivalence `MonoidAlgebra.tensorEquiv` is from Mathlib's
`Mathlib.RingTheory.TensorProduct.MonoidAlgebra`; the tensor-product bialgebra structure is from
`Mathlib.RingTheory.Bialgebra.TensorProduct`, and the monoid-algebra bialgebra structure from
`Mathlib.RingTheory.Bialgebra.MonoidAlgebra`.
-/

public section

open TensorProduct MonoidAlgebra

namespace TauCeti

universe u v w

namespace MonoidAlgebra

variable (R : Type u) [CommSemiring R]
variable {G : Type v} {H : Type w} [Monoid G] [Monoid H]

/-- **The monoid algebra of a product is the tensor product of monoid algebras**, as a bialgebra
isomorphism. Its underlying linear equivalence is `(MonoidAlgebra.tensorEquiv R).symm`. -/
noncomputable def prodTensorBialgEquiv :
    MonoidAlgebra R (G × H) ≃ₐc[R] MonoidAlgebra R G ⊗[R] MonoidAlgebra R H :=
  .ofAlgEquiv
    (.ofLinearEquiv (tensorEquiv R).symm
      ((LinearMap.map_mul_iff _).2 <| by ext; simp [tensorEquiv_symm_single_eq_single_one_tmul]))
    (by ext; simp [tensorEquiv_symm_single_eq_single_one_tmul])
    (by ext; simp [tensorEquiv_symm_single_eq_single_one_tmul])

/-- As a function, the inverse of `prodTensorBialgEquiv` is `MonoidAlgebra.tensorEquiv`. This is not
a `simp` lemma, because `prodTensorBialgEquiv_symm_single_tmul_single` is one. -/
theorem prodTensorBialgEquiv_symm_apply (x : MonoidAlgebra R G ⊗[R] MonoidAlgebra R H) :
    (prodTensorBialgEquiv R).symm x = tensorEquiv R x :=
  -- By definition, `prodTensorBialgEquiv` is the inverse of `tensorEquiv`.
  (rfl)

/-- The forward product bialgebra equivalence sends `single (g, h) r` to
`single g 1 ⊗ₜ single h r`. -/
@[simp]
theorem prodTensorBialgEquiv_single (p : G × H) (r : R) :
    prodTensorBialgEquiv R (single p r) = single p.1 1 ⊗ₜ[R] single p.2 r :=
  tensorEquiv_symm_single_eq_single_one_tmul p r

/-- The inverse product bialgebra equivalence sends `single g r ⊗ₜ single h s` to
`single (g, h) (r * s)`. -/
@[simp]
theorem prodTensorBialgEquiv_symm_single_tmul_single (g : G) (h : H) (r s : R) :
    (prodTensorBialgEquiv R).symm (single g r ⊗ₜ[R] single h s) = single (g, h) (r * s) :=
  tensorEquiv_single_tmul_single g r h s

/-- Under `R[G × H] ≃ R[G] ⊗ R[H]`, the morphism induced by the projection `G × H → G` is the counit
projection `R[G] ⊗ R[H] → R[G]`. -/
@[simp]
theorem _root_.MonoidAlgebra.mapDomainBialgHom_fst_comp_prodTensorBialgEquiv_symm :
    (mapDomainBialgHom R (MonoidHom.fst G H)).comp
        (prodTensorBialgEquiv (G := G) (H := H) R).symm.toBialgHom =
      Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := MonoidAlgebra R G)
        (H₂ := MonoidAlgebra R H) := by
  apply BialgHom.coe_toAlgHom_injective
  ext <;> simp [one_def]

/-- Under `R[G × H] ≃ R[G] ⊗ R[H]`, the morphism induced by the projection `G × H → H` is the counit
projection `R[G] ⊗ R[H] → R[H]`. -/
@[simp]
theorem _root_.MonoidAlgebra.mapDomainBialgHom_snd_comp_prodTensorBialgEquiv_symm :
    (mapDomainBialgHom R (MonoidHom.snd G H)).comp
        (prodTensorBialgEquiv (G := G) (H := H) R).symm.toBialgHom =
      Bialgebra.TensorProduct.projectRight (R := R) (H₁ := MonoidAlgebra R G)
        (H₂ := MonoidAlgebra R H) := by
  apply BialgHom.coe_toAlgHom_injective
  ext <;> simp [one_def]

/-- Under `R[G × H] ≃ R[G] ⊗ R[H]`, the morphism `R[G × H] → R[P]` induced by `φ : G → P` and
`ψ : H → P` is the product of the morphisms induced by `φ` and `ψ`. -/
theorem _root_.MonoidAlgebra.mapDomainBialgHom_coprod_prodTensorBialgEquiv_symm_tmul
    {P : Type*} [CommMonoid P] (φ : G →* P) (ψ : H →* P)
    (u : MonoidAlgebra R G) (v : MonoidAlgebra R H) :
    mapDomainBialgHom R (φ.coprod ψ) ((prodTensorBialgEquiv R).symm (u ⊗ₜ v)) =
      mapDomainBialgHom R φ u * mapDomainBialgHom R ψ v := by
  rw [prodTensorBialgEquiv_symm_apply, tensorEquiv_tmul, map_mul]
  simp only [mapDomainRingHom_apply, ← coe_mapDomainBialgHom, mapDomainBialgHom_mapDomainBialgHom,
    MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr]

/-- **Closed diagonalizable subgroups of a product.** Let `D(X)` be a closed diagonalizable subgroup
of `G × G'`, and suppose that its projections to `G` and `G'` factor through the morphisms
`D(X) → D(M)` and `D(X) → D(N)` induced by `φ : M → X` and `ψ : N → X`. Then `D(X) → D(M × N)` is a
closed immersion. If `R` is nontrivial, it follows that `φ.coprod ψ : M × N → X` is surjective
(`TauCeti.MonoidAlgebra.surjective_of_mapDomainBialgHom_surjective`). -/
theorem mapDomainBialgHom_coprod_surjective {R A B M N X : Type*} [CommSemiring R] [Semiring A]
    [Bialgebra R A] [Semiring B] [Bialgebra R B] [Monoid M] [Monoid N] [CommMonoid X]
    {f : A ⊗[R] B →ₐc[R] MonoidAlgebra R X} (hf : Function.Surjective f) {φ : M →* X} {ψ : N →* X}
    {g : A →ₐc[R] MonoidAlgebra R M} {g' : B →ₐc[R] MonoidAlgebra R N}
    (hg : (mapDomainBialgHom R φ).comp g = f.comp Bialgebra.TensorProduct.includeLeft)
    (hg' : (mapDomainBialgHom R ψ).comp g' = f.comp Bialgebra.TensorProduct.includeRight) :
    Function.Surjective (mapDomainBialgHom R (φ.coprod ψ)) := fun p ↦ by
  obtain ⟨t, rfl⟩ := hf p
  refine ⟨(prodTensorBialgEquiv R).symm (_root_.Bialgebra.TensorProduct.map g g' t), ?_⟩
  induction t with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    have ha := DFunLike.congr_fun hg a
    have hb := DFunLike.congr_fun hg' b
    have hab : f (a ⊗ₜ[R] b) = f (Bialgebra.TensorProduct.includeLeft (R := R) (H₂ := B) a) *
        f (Bialgebra.TensorProduct.includeRight (R := R) (H₁ := A) b) := by
      rw [← map_mul f]
      simp
    rw [BialgHom.comp_apply, BialgHom.comp_apply] at ha hb
    rw [hab, ← ha, ← hb, _root_.Bialgebra.TensorProduct.map_tmul,
      mapDomainBialgHom_coprod_prodTensorBialgEquiv_symm_tmul]

end MonoidAlgebra

end TauCeti
