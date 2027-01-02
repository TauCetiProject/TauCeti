/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.HopfAlgebra.Adjoin
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# The coordinate ring of an integral model in the generic fibre

Let `A` be a bialgebra over a commutative semiring `O`, let `K` be a commutative `O`-algebra, and
let `e : K ⊗[O] A ≃ H` be an isomorphism of bialgebras over `K`. So `𝒢 = Spec A` is a model over `O`
of `G = Spec H`. This file describes the bialgebra structure of `H` on the image `e (1 ⊗ a)` of the
coordinate ring `A` of the model. In particular, a multiplicative matrix over `A` which defines a
closed embedding of `𝒢` in a general linear group gives such a matrix for `G`.

When `O → K` is injective and `A` is flat over `O`, the map `a ↦ e (1 ⊗ a)` embeds `A` in `H`. A
homomorphism of generic fibres then extends to the models in at most one way, and it does extend as
soon as it is integral on generators.

## Main results

* `TauCeti.IntegralModel.counit_apply_one_tmul`, `TauCeti.IntegralModel.comul_apply_one_tmul`: the
  counit and the comultiplication of `H` on the image of `A`.
* `BialgEquiv.apply_map_id_eq_of_forall_one_tmul`: the base change of a homomorphism of
  models is the homomorphism it induces on the generic fibres.
* `TauCeti.IntegralModel.adjoin_range_apply_one_tmul_union_antipode_eq_top`: if a family and its
  antipodes generate `A`, then the image of the family and its antipodes generate `H`.
* `TauCeti.IntegralModel.apply_one_tmul_injective`: a flat coordinate ring embeds in `H`.
* `TauCeti.IntegralModel.existsUnique_bialgHom_of_adjoin_eq_top`: a homomorphism of generic fibres
  extends, uniquely, to a flat model as soon as it is integral on generators.
* `TauCeti.IntegralModel.injective_of_injective_genericFiber`: a map from a flat coordinate ring is
  injective when the map it induces on the generic fibres is.
-/

public section

open scoped TensorProduct

namespace TauCeti.IntegralModel

variable {O K A H : Type*} [CommSemiring O] [CommSemiring K] [Algebra O K] [Semiring A]
  [Semiring H]

section Bialgebra

variable [_root_.Bialgebra O A] [_root_.Bialgebra K H] (e : K ⊗[O] A ≃ₐc[K] H)

/-- The counit of the generic fibre takes the image of `a` in the coordinate ring of the model to
the image of the counit of `a`. -/
theorem counit_apply_one_tmul (a : A) :
    Coalgebra.counit (R := K) (e (1 ⊗ₜ[O] a)) = algebraMap O K (Coalgebra.counit a) := by
  rw [CoalgHomClass.counit_comp_apply, TensorProduct.counit_tmul]
  simp [Algebra.smul_def]

/-- The comultiplication of the generic fibre on the image of the coordinate ring of the model: if
`Δ a = ∑ₖ xₖ ⊗ yₖ`, then the same formula holds for the images in the generic fibre. -/
theorem comul_apply_one_tmul {κ : Type*} {s : Finset κ} {a : A} {x y : κ → A}
    (h : Coalgebra.comul (R := O) a = ∑ k ∈ s, x k ⊗ₜ[O] y k) :
    Coalgebra.comul (R := K) (e (1 ⊗ₜ[O] a)) =
      ∑ k ∈ s, e (1 ⊗ₜ[O] x k) ⊗ₜ[K] e (1 ⊗ₜ[O] y k) := by
  rw [← CoalgHomClass.map_comp_comul_apply, TensorProduct.comul_tmul, h]
  simp [TensorProduct.tmul_sum]

/-- Let `𝒢 = Spec A` and `𝒢' = Spec A'` be models over `O` of `G = Spec H` and `G' = Spec H'`. If
the coordinate map `F` of a homomorphism `𝒢 → 𝒢'` induces `φ` on the images of `A'` and `A`, then
its base change to `K` is `φ`, under the identifications of the generic fibres. -/
theorem _root_.BialgEquiv.apply_map_id_eq_of_forall_one_tmul {A' H' : Type*} [Semiring A']
    [_root_.Bialgebra O A'] [Semiring H'] [_root_.Bialgebra K H'] (e' : K ⊗[O] A' ≃ₐc[K] H')
    {φ : H' →ₐc[K] H} {F : A' →ₐc[O] A} (hF : ∀ a, e (1 ⊗ₜ[O] F a) = φ (e' (1 ⊗ₜ[O] a)))
    (y : K ⊗[O] A') :
    e (_root_.Bialgebra.TensorProduct.map (.id K K) F y) = φ (e' y) := by
  have h : e.toBialgHom.comp (_root_.Bialgebra.TensorProduct.map (.id K K) F) =
      φ.comp e'.toBialgHom :=
    BialgHom.coe_linearMap_injective <| LinearMap.ext_one_tmul fun a ↦ by simpa using hF a
  simpa using congr($h y)

end Bialgebra

section Flat

variable [FaithfulSMul O K] [_root_.Bialgebra O A] [_root_.Bialgebra K H] (e : K ⊗[O] A ≃ₐc[K] H)
  {A' H' : Type*} [Semiring A'] [_root_.Bialgebra O A'] [Semiring H'] [_root_.Bialgebra K H']
  (e' : K ⊗[O] A' ≃ₐc[K] H')

/-- When `O → K` is injective, a flat coordinate ring `A` embeds in the coordinate ring `H` of the
generic fibre. -/
theorem apply_one_tmul_injective [Module.Flat O A] :
    Function.Injective fun a : A ↦ e (1 ⊗ₜ[O] a) :=
  (EquivLike.injective e).comp <|
    Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective O K)

/-- Let `𝒢 = Spec A` and `𝒢' = Spec A'` be models over `O` of `G = Spec H` and `G' = Spec H'`, with
`A` flat and `O → K` injective. A homomorphism `G → G'` with coordinate map `φ` extends to a
homomorphism `𝒢 → 𝒢'`, uniquely, as soon as `φ` carries generators of `A'` into `A`. -/
theorem existsUnique_bialgHom_of_adjoin_eq_top [Module.Flat O A] (φ : H' →ₐc[K] H) {s : Set A'}
    (hs : Algebra.adjoin O s = ⊤)
    (h : ∀ a ∈ s, ∃ b, e (1 ⊗ₜ[O] b) = φ (e' (1 ⊗ₜ[O] a))) :
    ∃! F : A' →ₐc[O] A, ∀ a, e (1 ⊗ₜ[O] F a) = φ (e' (1 ⊗ₜ[O] a)) := by
  let ψ : K ⊗[O] A' →ₐc[K] K ⊗[O] A := (e.symm.toBialgHom.comp φ).comp e'.toBialgHom
  have hψ (a : A') (b : A) :
      ψ (1 ⊗ₜ a) = 1 ⊗ₜ b ↔ e (1 ⊗ₜ[O] b) = φ (e' (1 ⊗ₜ[O] a)) := by
    rw [← (EquivLike.injective e).eq_iff, eq_comm]
    simp [ψ]
  simpa only [hψ] using BialgHom.existsUnique_one_tmul_eq_of_adjoin_eq_top
    (FaithfulSMul.algebraMap_injective O K) hs ψ (by simpa only [hψ] using h)

/-- When `O → K` is injective and `A'` is flat, a map `F : A' → A` of coordinate rings of models is
injective when the map `φ` it induces on the generic fibres is. -/
theorem injective_of_injective_genericFiber [Module.Flat O A'] {φ : H' → H}
    (hφ : Function.Injective φ) {F : A' → A}
    (hF : ∀ a, e (1 ⊗ₜ[O] F a) = φ (e' (1 ⊗ₜ[O] a))) : Function.Injective F := fun a b hab ↦
  apply_one_tmul_injective e' <| hφ <| by simp only [← hF, hab]

end Flat

/-- If a family in the coordinate ring of the model and the antipodes of its members generate the
coordinate ring, then the image of the family and its antipodes generate the generic fibre. -/
theorem adjoin_range_apply_one_tmul_union_antipode_eq_top [_root_.HopfAlgebra O A]
    [_root_.HopfAlgebra K H] (e : K ⊗[O] A ≃ₐc[K] H) {ι : Type*} {y : ι → A}
    (hy : Algebra.adjoin O
      (Set.range y ∪ Set.range fun i ↦ HopfAlgebra.antipode O (y i)) = ⊤) :
    Algebra.adjoin K (Set.range (fun i ↦ e (1 ⊗ₜ[O] y i)) ∪
      Set.range fun i ↦ HopfAlgebra.antipode K (e (1 ⊗ₜ[O] y i))) = ⊤ := by
  refine BialgHomClass.adjoin_range_union_antipode_eq_top (φ := e) (y := fun i ↦ 1 ⊗ₜ[O] y i)
    e.surjective ?_
  have h := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := K) _ hy
  rw [Set.image_union, ← Set.range_comp, ← Set.range_comp] at h
  -- The antipode of the scalar extension `K ⊗[O] A` is `1 ⊗ S`.
  simpa [Function.comp_def] using h

end TauCeti.IntegralModel
