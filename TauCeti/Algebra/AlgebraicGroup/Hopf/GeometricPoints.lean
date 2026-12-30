/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RingTheory.GeometricPoints

/-!
# Homomorphisms of affine monoids from their effect on geometric points

Let `O` and `H` be bialgebras over a commutative ring `R`, where `O` is a domain. A homomorphism
`Spec O → Spec H` of affine monoids gives a homomorphism from the `k`-valued points of `O` to those
of `H` for every algebraically closed field `k`. Conversely, let `φ` be a family of homomorphisms on
points over algebraically closed fields. Suppose that `φ` is *locally liftable*: for every point `p`
of `Spec O` over a local ring `A` there is a point `q` of `Spec H` over `A` such that `φ` sends each
specialization of `p` to the same specialization of `q`. Then `φ` comes from a unique morphism of
schemes (`TauCeti.existsUnique_algHom_of_forall_isAlgClosed`). If `O ⊗ O` is reduced, then this
morphism is a homomorphism: the two maps `H → O ⊗ O` to be compared agree at every geometric point
of `O ⊗ O`.

This is how a homomorphism of split groups over `ℤ` is obtained from homomorphisms of abstract
groups over fields, when the points over local rings have generators whose images are known.

## Main results

* `TauCeti.existsUnique_bialgHom_of_forall_isAlgClosed`: a locally liftable family of homomorphisms
  is induced by a unique homomorphism.
-/

public section

open WithConv TensorProduct

universe u v w

namespace TauCeti

/-- **A locally liftable family of homomorphisms on geometric points is a homomorphism.** Let `O` be
a domain and a bialgebra over `R` with `O ⊗ O` reduced. For every algebraically closed field `k` let
`φ k` be a homomorphism from the monoid of `k`-valued points of `O` to that of `H`. Suppose that for
every point `p` of `O` over a local ring `A` there is a point `q` of `H` over `A` such that `φ`
sends every specialization of `p` to the specialization of `q`. Then `φ` is induced by a unique
bialgebra homomorphism `H → O`. -/
theorem existsUnique_bialgHom_of_forall_isAlgClosed {R : Type v} {O : Type u} {H : Type w}
    [CommRing R] [CommRing O] [IsDomain O] [Bialgebra R O] [IsReduced (O ⊗[R] O)] [Semiring H]
    [Bialgebra R H]
    (φ : ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k],
      WithConv (O →ₐ[R] k) →* WithConv (H →ₐ[R] k))
    (hφ : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [Algebra R A] (p : WithConv (O →ₐ[R] A)),
      ∃ q : WithConv (H →ₐ[R] A), ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k]
        (g : A →ₐ[R] k), φ k (AlgHom.mapValue g p) = AlgHom.mapValue g q) :
    ∃! f : H →ₐc[R] O, ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k]
      (p : WithConv (O →ₐ[R] k)), φ k p = f.mapDomain p := by
  obtain ⟨f, hf, hf'⟩ := existsUnique_algHom_of_forall_isAlgClosed (R := R) (O := O) (H := H)
    (fun k _ _ _ p ↦ (φ k (toConv p)).ofConv) fun A _ _ _ p ↦ by
      obtain ⟨q, hq⟩ := hφ A (toConv p)
      refine ⟨q.ofConv, fun k _ _ _ g ↦ ?_⟩
      simpa only [AlgHom.mapValue_apply] using congrArg ofConv (hq k g)
  let L := AlgebraicClosure (FractionRing O)
  have hinj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R O, IsScalarTower.algebraMap_eq O (FractionRing O)]
    exact ((algebraMap (FractionRing O) L).injective.comp (IsFractionRing.injective O _)).comp
      (Bialgebra.algebraMap_injective O)
  have h1 : (Bialgebra.counitAlgHom R O).comp f = Bialgebra.counitAlgHom R H := by
    refine AlgHom.ext fun x ↦ hinj ?_
    have h := hf L (ofConv 1)
    rw [toConv_ofConv, map_one, AlgHom.convOne_def, AlgHom.convOne_def, ofConv_toConv,
      ofConv_toConv] at h
    exact (DFunLike.congr_fun h x).symm
  have h2 : (Algebra.TensorProduct.map f f).comp (Bialgebra.comulAlgHom R H) =
      (Bialgebra.comulAlgHom R O).comp f := by
    -- The target is reduced, so it is enough to compare the two sides at every geometric point `g`.
    refine AlgHom.ext_of_forall_isAlgClosed fun k _ _ _ g ↦ ?_
    let p : WithConv (O →ₐ[R] k) := toConv (g.comp Algebra.TensorProduct.includeLeft)
    let q : WithConv (O →ₐ[R] k) := toConv (g.comp Algebra.TensorProduct.includeRight)
    have hpq : (Algebra.TensorProduct.lmul' R).comp
        (Algebra.TensorProduct.map p.ofConv q.ofConv) = g :=
      Algebra.TensorProduct.ext' fun a b ↦ by simp [p, q, ← map_mul]
    have hpq' : (Algebra.TensorProduct.lmul' R).comp
        (Algebra.TensorProduct.map (p.ofConv.comp f) (q.ofConv.comp f)) =
          g.comp (Algebra.TensorProduct.map f f) :=
      Algebra.TensorProduct.ext' fun a b ↦ by simp [p, q, ← map_mul]
    have h := congrArg ofConv (map_mul (φ _) p q)
    rw [← toConv_ofConv (p * q), hf, AlgHom.convMul_def, AlgHom.convMul_def, ← toConv_ofConv p,
      hf, ← toConv_ofConv q, hf] at h
    simpa only [← AlgHom.comp_assoc, hpq, hpq'] using h.symm
  refine ⟨.ofAlgHom f h1 h2, fun k _ _ _ p ↦ ofConv_injective <| AlgHom.ext fun x ↦ ?_,
    fun g hg ↦ BialgHom.ext fun x ↦
      DFunLike.congr_fun (hf' g fun k _ _ _ p ↦ by rw [hg k, BialgHom.mapDomain_apply]) x⟩
  rw [BialgHom.mapDomain_apply_apply, BialgHom.ofAlgHom_apply]
  exact DFunLike.congr_fun (hf k p.ofConv) x

end TauCeti
