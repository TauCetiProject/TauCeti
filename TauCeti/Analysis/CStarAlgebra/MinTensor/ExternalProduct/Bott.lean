/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.Bott.DoubleSuspension
public import TauCeti.Analysis.CStarAlgebra.MinTensor.ExternalProduct.KOne
import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Stability
import TauCeti.Analysis.Matrix.ProjectionKZero.Basic
import TauCeti.GroupTheory.Automorphism.InfiniteCyclic

/-!
# External products and the Bott map

Let `b : K₀(A) → K₁(SA)` be the positive Bott map of a C⋆-algebra `A`
(`TauCeti.UnitizationKZero.bott`), and `[1] ∈ K₀(ℂ)` the class of the unit. This file shows that `b`
is the external product with the Bott class `b[1] ∈ K₁(Sℂ)`, and deduces that `b` commutes with the
external products of `TauCeti.Analysis.CStarAlgebra.MinTensor.ExternalProduct.KOne`. Suspension
coordinates are moved between tensor factors by the isomorphisms `Sℂ ⊗min A ≃ SA`,
`SA ⊗min B ≃ S(A ⊗min B)` and `A ⊗min SB ≃ S(A ⊗min B)` of
`TauCeti.Analysis.CStarAlgebra.Cone.MinTensor`.

The product `K₁ × K₁ → K₀` was defined by `b(x × y) = θ(x) × y`, where `θ : K₁(D) ≃ K₀(SD)` is the
index map of the cone extension. The sign this choice gives is recorded by
`b[1] × b[1] = θ(b[1])` in `K₀(S(Sℂ))`. The two sides are related by a cyclic permutation of three
suspension coordinates. It has order three, so it acts trivially on `K₁(S(S(Sℂ))) ≃ ℤ`; no homotopy
is needed.

## Main statements

* `TauCeti.UnitizationKZero.bott_eq_externalProductKZero`: `b(x) = b[1] × x`.
* `TauCeti.UnitizationKZero.map_externalProductKZero_bott`,
  `TauCeti.UnitizationKZero.map_externalProductKOne_bott`: `b(x) × y = b(x × y) = x × b(y)`.
* `TauCeti.UnitizationKZero.doubleSuspensionEquiv_externalProduct_left`,
  `TauCeti.UnitizationKZero.doubleSuspensionEquiv_externalProduct_right`:
  `Φ(x × y) = Φ(x) × y = x × Φ(y)` on `K₀ × K₀`, for the periodicity isomorphism
  `Φ : K₀(D) ≃ K₀(S²D)`.
* `TauCeti.UnitizationKOne.doubleSuspensionEquiv_externalProduct`: `Φ(x × y) = θ(x) × θ(y)` on
  `K₁ × K₁`.
* `TauCeti.UnitizationKOne.map_externalProduct_bott_bott`: `b[1] × b[1] = θ(b[1])`.
* `TauCeti.UnitizationKOne.map_assoc_externalProduct`,
  `TauCeti.UnitizationKOne.map_assoc_externalProduct_externalProductKZero`,
  `TauCeti.UnitizationKZero.map_assoc_externalProduct_externalProductKOne`: associativity of the
  external products with two factors of degree one.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  Definition 9.1.1 and Section 23.1.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

open CStarTensorProduct CStarSuspension

open UnitizationKOne (toAdditive_map_id toAdditive_map_map)

open UnitizationKZero (bott bott_bijective bott_map)

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

namespace UnitizationKZero

universe u

/-- The map `x ↦ b[1] × x`, as a homomorphism `K₀(D) → K₁(SD)`. It is the Bott map
(`TauCeti.UnitizationKZero.bott_eq_externalProductKZero`). -/
private def bottAux (D : Type u) [NonUnitalCStarAlgebra D] :
    UnitizationKZero ℂ D →+ Additive (UnitizationKOne ℂ (CStarSuspension D)) :=
  (UnitizationKOne.map (minTensorEquiv D).toNonUnitalStarAlgHom).toAdditive.comp
    (UnitizationKOne.externalProductKZero (CStarSuspension ℂ) D (bott (projectionClass ℂ (.one ℂ))))

private theorem bottAux_apply (x : UnitizationKZero ℂ A) :
    bottAux A x = (UnitizationKOne.map (minTensorEquiv A).toNonUnitalStarAlgHom).toAdditive
      (UnitizationKOne.externalProductKZero (CStarSuspension ℂ) A
        (bott (projectionClass ℂ (.one ℂ))) x) := rfl

private theorem bottAux_map (φ : A →⋆ₙₐ[ℂ] B) (x : UnitizationKZero ℂ A) :
    bottAux B (map φ x) =
      (UnitizationKOne.map (CStarSuspension.map φ)).toAdditive (bottAux A x) := by
  have h := UnitizationKOne.map_externalProductKZero (.id ℂ (CStarSuspension ℂ)) φ
    (bott (projectionClass ℂ (.one ℂ))) x
  rw [toAdditive_map_id] at h
  rw [bottAux_apply, bottAux_apply, ← h, toAdditive_map_map, toAdditive_map_map,
    minTensorEquiv_comp_map_right]

private theorem bottAux_projectionClass {p : A} (hp : IsStarProjection p) :
    bottAux A (projectionClass ℂ hp) = bott (projectionClass ℂ hp) := by
  rw [← map_smulProjection_one ℂ hp, ← projectionClass_one, bottAux_map, bott_map, bottAux_apply,
    UnitizationKOne.externalProductKZero_projectionClass,
    toAdditive_map_map _ (MinTensorProduct.tmulProjection _)]
  have h : (minTensorEquiv ℂ).toNonUnitalStarAlgHom.comp
      (MinTensorProduct.tmulProjection (.one ℂ)) = .id ℂ (CStarSuspension ℂ) := by
    ext f t
    simp
  rw [h, toAdditive_map_id]

/-- **The Bott map is multiplication by the Bott class**: `b(x) = b[1] × x` for `x ∈ K₀(A)`, where
`[1] ∈ K₀(ℂ)` is the class of the unit and `Sℂ ⊗min A` is identified with `SA`. -/
theorem bott_eq_externalProductKZero (x : UnitizationKZero ℂ A) :
    bott x = (UnitizationKOne.map (minTensorEquiv A).toNonUnitalStarAlgHom).toAdditive
      (UnitizationKOne.externalProductKZero (CStarSuspension ℂ) A
        (bott (projectionClass ℂ (.one ℂ))) x) := by
  obtain ⟨D, _, φ, p, q, hp, hq, hφ, hx⟩ := exists_map_eq_projectionClass_sub x
  obtain ⟨y, hy⟩ := (bott_bijective A).2 (bottAux A x)
  rw [← bottAux_apply, ← hy]
  refine congrArg _ (hφ ((bott_bijective D).1 ?_))
  rw [bott_map φ y, hy, ← bottAux_map, hx, map_sub, map_sub, bottAux_projectionClass,
    bottAux_projectionClass]

/-- **The Bott map is compatible with the external product on the left**: `b(x) × y = b(x × y)` for
`x ∈ K₀(A)` and `y ∈ K₀(B)`, with `SA ⊗min B` identified with `S(A ⊗min B)`. -/
theorem map_externalProductKZero_bott (x : UnitizationKZero ℂ A) (y : UnitizationKZero ℂ B) :
    (UnitizationKOne.map (minTensorLeftEquiv A B).toNonUnitalStarAlgHom).toAdditive
        (UnitizationKOne.externalProductKZero _ B (bott x) y) = bott (externalProduct A B x y) := by
  have h := UnitizationKOne.map_externalProductKZero (minTensorEquiv A).toNonUnitalStarAlgHom
    (.id ℂ B) (UnitizationKOne.externalProductKZero (CStarSuspension ℂ) A
        (bott (projectionClass ℂ (.one ℂ))) x) y
  rw [map_id, AddMonoidHom.id_apply] at h
  rw [bott_eq_externalProductKZero x, bott_eq_externalProductKZero (externalProduct A B x y), ← h,
    ← UnitizationKOne.map_assoc_externalProductKZero, toAdditive_map_map, toAdditive_map_map,
    minTensorLeftEquiv_comp_map_minTensorEquiv]

/-- **The Bott map is compatible with the external product on the right**: `x × b(y) = b(x × y)` for
`x ∈ K₀(A)` and `y ∈ K₀(B)`, with `A ⊗min SB` identified with `S(A ⊗min B)`. -/
theorem map_externalProductKOne_bott (x : UnitizationKZero ℂ A) (y : UnitizationKZero ℂ B) :
    (UnitizationKOne.map (minTensorRightEquiv A B).toNonUnitalStarAlgHom).toAdditive
        (externalProductKOne A _ x (bott y)) = bott (externalProduct A B x y) := by
  rw [← map_comm_externalProduct y x, bott_map, ← map_externalProductKZero_bott,
    ← map_comm_externalProductKOne, toAdditive_map_map, toAdditive_map_map]
  congr 3
  exact starAlgHom_ext fun a f ↦ by ext t; simp

/-- **Periodicity is compatible with the external product on the left**: `Φ(x × y) = Φ(x) × y` for
`x ∈ K₀(A)` and `y ∈ K₀(B)`, where `Φ : K₀(D) ≃ K₀(S²D)` and both suspension coordinates are moved
out of the left factor. -/
theorem doubleSuspensionEquiv_externalProduct_left (x : UnitizationKZero ℂ A)
    (y : UnitizationKZero ℂ B) :
    doubleSuspensionEquiv _ (externalProduct A B x y) =
      map ((CStarSuspension.map (minTensorLeftEquiv A B).toNonUnitalStarAlgHom).comp
          (minTensorLeftEquiv (CStarSuspension A) B).toNonUnitalStarAlgHom)
        (externalProduct _ B (doubleSuspensionEquiv A x) y) := by
  simp only [doubleSuspensionEquiv_apply]
  rw [← map_externalProductKZero_bott, UnitizationKOne.suspensionEquiv_map,
    UnitizationKOne.suspensionEquiv_externalProductKZero, map_map]

/-- **Periodicity is compatible with the external product on the right**: `Φ(x × y) = x × Φ(y)` for
`x ∈ K₀(A)` and `y ∈ K₀(B)`, where `Φ : K₀(D) ≃ K₀(S²D)` and both suspension coordinates are moved
out of the right factor. -/
theorem doubleSuspensionEquiv_externalProduct_right (x : UnitizationKZero ℂ A)
    (y : UnitizationKZero ℂ B) :
    doubleSuspensionEquiv _ (externalProduct A B x y) =
      map ((CStarSuspension.map (minTensorRightEquiv A B).toNonUnitalStarAlgHom).comp
          (minTensorRightEquiv A (CStarSuspension B)).toNonUnitalStarAlgHom)
        (externalProduct A _ x (doubleSuspensionEquiv B y)) := by
  simp only [doubleSuspensionEquiv_apply]
  rw [← map_externalProductKOne_bott, UnitizationKOne.suspensionEquiv_map,
    suspensionEquiv_externalProductKOne, map_map]

end UnitizationKZero

namespace UnitizationKOne

/-- **The product `K₁ × K₁ → K₀` in terms of suspensions**: `Φ(x × y) = θ(x) × θ(y)` for
`x ∈ K₁(A)` and `y ∈ K₁(B)`, where `θ : K₁(D) ≃ K₀(SD)` and `Φ : K₀(D) ≃ K₀(S²D)`. The suspension
coordinate of `SA` becomes the inner coordinate of `S²(A ⊗min B)`, and that of `SB` the outer
one. -/
theorem doubleSuspensionEquiv_externalProduct (x : Additive (UnitizationKOne ℂ A))
    (y : Additive (UnitizationKOne ℂ B)) :
    UnitizationKZero.doubleSuspensionEquiv _ (externalProduct A B x y) =
      UnitizationKZero.map
        ((CStarSuspension.map (minTensorLeftEquiv A B).toNonUnitalStarAlgHom).comp
          (minTensorRightEquiv (CStarSuspension A) B).toNonUnitalStarAlgHom)
        (UnitizationKZero.externalProduct _ _ (suspensionEquiv A x) (suspensionEquiv B y)) := by
  rw [UnitizationKZero.doubleSuspensionEquiv_apply, bott_externalProduct, suspensionEquiv_map,
    UnitizationKZero.suspensionEquiv_externalProductKOne, UnitizationKZero.map_map]

/-- `K₁(Sℂ ⊗min Sℂ ⊗min Sℂ)` is infinite cyclic, by Bott periodicity. -/
private def suspensionThreefoldEquiv :
    Additive (UnitizationKOne ℂ (MinTensorProduct
      (MinTensorProduct (CStarSuspension ℂ) (CStarSuspension ℂ)) (CStarSuspension ℂ))) ≃+ ℤ :=
  (mapEquiv ((MinTensorProduct.assoc _ _ _).trans
      (minTensorEquiv
        (MinTensorProduct (CStarSuspension ℂ) (CStarSuspension ℂ))))).toAdditive.trans <|
    (UnitizationKZero.bottEquiv _).symm.trans <|
    (UnitizationKZero.mapEquiv (minTensorEquiv (CStarSuspension ℂ))).trans <|
    (UnitizationKZero.doubleSuspensionEquiv ℂ).symm.trans <|
    (UnitizationKZero.unitalEquiv ℂ ℂ).trans (ProjectionKZero.rankAddEquiv ℂ)

/-- On `K₁` of `Sℂ ⊗min Sℂ ⊗min Sℂ`, the associator `(f ⊗ g) ⊗ h ↦ f ⊗ (g ⊗ h)` and the flip
`(f ⊗ g) ⊗ h ↦ h ⊗ (f ⊗ g)` induce the same map. They differ by a cyclic permutation of the three
factors, which has order three and so acts trivially on an infinite cyclic group. -/
private theorem toAdditive_map_assoc_eq (x : Additive (UnitizationKOne ℂ (MinTensorProduct
    (MinTensorProduct (CStarSuspension ℂ) (CStarSuspension ℂ)) (CStarSuspension ℂ)))) :
    (map (MinTensorProduct.assoc (CStarSuspension ℂ) (CStarSuspension ℂ)
      (CStarSuspension ℂ)).toNonUnitalStarAlgHom).toAdditive x =
      (map (commHom minCStarTensorNorm_comm)).toAdditive x := by
  -- the cyclic permutation `(f ⊗ g) ⊗ h ↦ (g ⊗ h) ⊗ f`
  let c := (MinTensorProduct.assoc (CStarSuspension ℂ) (CStarSuspension ℂ)
    (CStarSuspension ℂ)).trans (comm minCStarTensorNorm_comm)
  have hc : (c.toNonUnitalStarAlgHom.comp c.toNonUnitalStarAlgHom).comp c.toNonUnitalStarAlgHom =
      .id ℂ _ :=
    starAlgHom_ext_threefold minCStarTensorNorm_tmul_le fun f g h ↦ by simp [c]
  have hx : (map c.toNonUnitalStarAlgHom).toAdditive x = x := by
    have h3 := toAdditive_map_id x
    rw [← hc, ← toAdditive_map_map, ← toAdditive_map_map] at h3
    -- `c` induces the identity or the inversion, and an inversion of order three is the identity
    rcases MulAut.eq_one_or_apply_eq_inv_of_mulEquiv_int
      suspensionThreefoldEquiv.toMultiplicativeRight (mapEquiv c) with h | h
    · simpa using congrArg Additive.ofMul (DFunLike.congr_fun h x.toMul)
    · have hneg y : (map c.toNonUnitalStarAlgHom).toAdditive y = -y := by
        simpa using congrArg Additive.ofMul (h y.toMul)
      rw [hneg, hneg, hneg, neg_neg] at h3
      rw [hneg, h3]
  conv_rhs => rw [← hx, toAdditive_map_map]
  congr 3
  exact starAlgHom_ext_threefold minCStarTensorNorm_tmul_le fun f g h ↦ by simp [c]

/-- **Normalization of the product `K₁ × K₁ → K₀`**: with `u = b[1] ∈ K₁(Sℂ)` the positive
generator, `u × u = θ(u)`, where `Sℂ ⊗min Sℂ` is identified with `S(Sℂ)` with the first factor as
the outer coordinate. There is no sign. -/
theorem map_externalProduct_bott_bott :
    UnitizationKZero.map (minTensorEquiv (CStarSuspension ℂ)).toNonUnitalStarAlgHom
        (externalProduct _ _ (bott (UnitizationKZero.projectionClass ℂ (.one ℂ)))
          (bott (UnitizationKZero.projectionClass ℂ (.one ℂ)))) =
      suspensionEquiv _ (bott (UnitizationKZero.projectionClass ℂ (.one ℂ))) := by
  set u := bott (UnitizationKZero.projectionClass ℂ (.one ℂ))
  obtain ⟨v, hv⟩ := (UnitizationKZero.mapEquiv (minTensorEquiv (CStarSuspension ℂ))).surjective
    (suspensionEquiv _ u)
  rw [UnitizationKZero.mapEquiv_apply] at hv
  rw [← hv]
  congr 1
  apply (bott_bijective _).1
  have h := UnitizationKZero.map_externalProductKOne
    (minTensorEquiv (CStarSuspension ℂ)).toNonUnitalStarAlgHom (.id ℂ (CStarSuspension ℂ)) v u
  rw [toAdditive_map_id] at h
  -- both sides are images of `v × u`, one under the associator and one under the flip
  rw [bott_externalProduct, ← hv, ← h, toAdditive_map_map,
    minTensorLeftEquiv_comp_map_minTensorEquiv, ← toAdditive_map_map, toAdditive_map_assoc_eq,
    UnitizationKZero.map_comm_externalProductKOne,
    UnitizationKZero.bott_eq_externalProductKZero v]

/-- **Associativity** of the external products `K₁ × K₁ × K₀ → K₀`. -/
theorem map_assoc_externalProduct (x : Additive (UnitizationKOne ℂ A))
    (y : Additive (UnitizationKOne ℂ B)) (z : UnitizationKZero ℂ C) :
    UnitizationKZero.map (MinTensorProduct.assoc A B C).toNonUnitalStarAlgHom
        (UnitizationKZero.externalProduct _ C (externalProduct A B x y) z) =
      externalProduct A _ x (externalProductKZero B C y z) := by
  have hn := map_externalProductKZero (minTensorLeftEquiv A B).toNonUnitalStarAlgHom (.id ℂ C)
    (UnitizationKZero.externalProductKOne _ B (suspensionEquiv A x) y) z
  rw [UnitizationKZero.map_id, AddMonoidHom.id_apply] at hn
  apply (bott_bijective _).1
  rw [bott_map, bott_externalProduct, ← UnitizationKZero.map_externalProductKZero_bott,
    bott_externalProduct, ← hn,
    ← UnitizationKZero.map_assoc_externalProductKZero_externalProductKOne,
    toAdditive_map_map (minTensorLeftEquiv A _).toNonUnitalStarAlgHom, ← minTensorLeftEquiv_assoc,
    toAdditive_map_map, toAdditive_map_map, NonUnitalStarAlgHom.comp_assoc]

/-- **Associativity** of the external products `K₁ × K₀ × K₁ → K₀`. -/
theorem map_assoc_externalProduct_externalProductKZero (x : Additive (UnitizationKOne ℂ A))
    (y : UnitizationKZero ℂ B) (z : Additive (UnitizationKOne ℂ C)) :
    UnitizationKZero.map (MinTensorProduct.assoc A B C).toNonUnitalStarAlgHom
        (externalProduct _ C (externalProductKZero A B x y) z) =
      externalProduct A _ x (UnitizationKZero.externalProductKOne B C y z) := by
  have hn := UnitizationKZero.map_externalProductKOne
    (minTensorLeftEquiv A B).toNonUnitalStarAlgHom (.id ℂ C)
    (UnitizationKZero.externalProduct _ B (suspensionEquiv A x) y) z
  rw [toAdditive_map_id] at hn
  apply (bott_bijective _).1
  rw [bott_map, bott_externalProduct, bott_externalProduct, suspensionEquiv_externalProductKZero,
    ← hn, ← UnitizationKZero.map_assoc_externalProductKOne,
    toAdditive_map_map (minTensorLeftEquiv A _).toNonUnitalStarAlgHom, ← minTensorLeftEquiv_assoc,
    toAdditive_map_map, toAdditive_map_map, NonUnitalStarAlgHom.comp_assoc]

end UnitizationKOne

namespace UnitizationKZero

/-- **Associativity** of the external products `K₀ × K₁ × K₁ → K₀`. -/
theorem map_assoc_externalProduct_externalProductKOne (x : UnitizationKZero ℂ A)
    (y : Additive (UnitizationKOne ℂ B)) (z : Additive (UnitizationKOne ℂ C)) :
    map (MinTensorProduct.assoc A B C).toNonUnitalStarAlgHom
        (UnitizationKOne.externalProduct _ C (externalProductKOne A B x y) z) =
      externalProduct A _ x (UnitizationKOne.externalProduct B C y z) := by
  have hn := map_externalProductKOne
    (minTensorRightEquiv A B).toNonUnitalStarAlgHom (.id ℂ C)
    (externalProduct A _ x (UnitizationKOne.suspensionEquiv B y)) z
  rw [toAdditive_map_id] at hn
  have hn' := map_externalProductKOne (.id ℂ A) (minTensorLeftEquiv B C).toNonUnitalStarAlgHom
    x (externalProductKOne _ C (UnitizationKOne.suspensionEquiv B y) z)
  rw [map_id, AddMonoidHom.id_apply] at hn'
  apply (bott_bijective _).1
  rw [bott_map, UnitizationKOne.bott_externalProduct, ← map_externalProductKOne_bott,
    UnitizationKOne.bott_externalProduct, suspensionEquiv_externalProductKOne,
    ← hn, ← hn', ← map_assoc_externalProductKOne,
    toAdditive_map_map, toAdditive_map_map, toAdditive_map_map,
    toAdditive_map_map, NonUnitalStarAlgHom.comp_assoc,
    minTensorLeftEquiv_minTensorRightEquiv_assoc]

end UnitizationKZero

end TauCeti
