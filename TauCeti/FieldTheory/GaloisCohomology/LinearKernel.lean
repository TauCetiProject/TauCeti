/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Semilinear.Conj
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Fiber
public import TauCeti.Topology.Algebra.Group.Semidirect.Product

import TauCeti.FieldTheory.GaloisCohomology.AdditiveHilbert90
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.LinearTwist

/-!
# Nonabelian `H¹` of a split extension with a linear kernel

Let a finite group `G` act faithfully on a field `L`, and semilinearly on an `L`-vector space `V`
of any dimension. Let `1 → V → A → A'' → 1` be a short exact sequence of topological `G`-groups
such that `A` acts on `V` by `L`-linear conjugations. For each cocycle `c` of `A`, the twisted
kernel `₍c₎V` is again a semilinear representation of `G`, with `g` acting by
`v ↦ c g * g • v * (c g)⁻¹`. The additive Hilbert 90 therefore gives `H¹(G, ₍c₎V) = 1` for every
`c`. If the sequence has a `G`-equivariant continuous section, then `H¹(G, A) → H¹(G, A'')` is a
bijection.

The main case is a semidirect product `V ⋊ M`, where a `G`-group `M` acts on `V` through a
`G`-equivariant homomorphism `φ : M → GL(V)`. Then `H¹(G, V ⋊ M) ≃ H¹(G, M)`. An example is a
`G`-stable subgroup `M` of `GL(V)`. A second example is a subgroup of a parabolic subgroup with two
blocks that contains the unipotent radical `V = Hom(V₂, V₁)`: here `M` is a `G`-stable subgroup of
the Levi subgroup `GL(V₁) × GL(V₂)`. The set `H¹(G, M)` need not be trivial.

## Main definitions

* `MulDistribMulActionHom.toMulAut`: the action of `M` on the multiplicative copy of `V` through a
  `G`-equivariant `φ : M → GL(V)`. The group `G` acts on `V ⋊ M` through both factors.
* `TauCeti.NonabelianH1.semidirectProductEquiv`: the bijection `H¹(G, V ⋊ M) ≃ H¹(G, M)`.

## Main results

* `TauCeti.NonabelianH1.IsGroupExtension.subsingleton_nonabelianH1_twistKer`: `H¹(G, ₍c₎V)` is
  trivial for each cocycle `c` of `A`.
* `TauCeti.NonabelianH1.isGroupExtension_semidirectProduct`: the sequence `V → V ⋊ M → M`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.5 and III.2.1.
-/

public section

open Multiplicative (ofAdd toAdd)
open SemidirectProduct (continuous_iff continuous_inl continuous_inr continuous_left
  continuous_right continuous_rightHom inl inr isEmbedding_inl range_inl_eq_ker_rightHom rightHom
  rightHom_surjective)
open scoped LinearEquiv SemidirectProduct

variable {G L V : Type*} [Group G] [Field L] [MulSemiringAction G L]
  [AddCommGroup V] [Module L V] [DistribMulAction G V] [SMulDistribClass G L V]

namespace TauCeti.NonabelianH1.IsGroupExtension

variable {A A'' : Type*} [TopologicalSpace G] [TopologicalSpace V]
  [Group A] [TopologicalSpace A] [MulDistribMulAction G A]
  [Group A''] [TopologicalSpace A''] [MulDistribMulAction G A'']
  {i : Multiplicative V →ₜ* A} {p : A →ₜ* A''}

/-- **The additive Hilbert 90 for a twisted linear kernel.** Let a finite group `G` act faithfully
on the field `L`, and let `1 → V → A → A'' → 1` be an extension of `G`-groups whose kernel is an
`L`-vector space with a semilinear action of `G`. If each `a : A` acts on `V` by conjugation
through a linear automorphism `φ a`, then `H¹(G, ₍c₎V)` is trivial for each cocycle `c` of `A`. -/
theorem subsingleton_nonabelianH1_twistKer [Finite G] [FaithfulSMul G L]
    (hE : IsGroupExtension G i p) (φ : A →* (V ≃ₗ[L] V))
    (hφ : ∀ a v, a * i (ofAdd v) * a⁻¹ = i (ofAdd (φ a v))) (c : Cocycle G A) :
    Subsingleton (NonabelianH1 G (Twist.ker c p hE.compatible_right)) := by
  have hi := hE.isEmbedding.injective
  -- The homomorphism `φ` is equivariant, so it carries `c` to a cocycle `f` of `GL(V)`.
  have hsmul (g : G) (a : A) : φ (g • a) = g • φ a := LinearEquiv.ext fun v ↦ by
    refine ofAdd.injective (hi ?_)
    rw [← hφ, LinearEquiv.conj_smul_apply, Multiplicative.ofAdd_smul,
      hE.map_smul_left, ← hφ, smul_mul', smul_mul', smul_inv', ← hE.map_smul_left,
      ← Multiplicative.ofAdd_smul, smul_inv_smul]
  let : TopologicalSpace (V ≃ₗ[L] V) := ⊤
  let f : Cocycle G (V ≃ₗ[L] V) :=
    ⟨fun g ↦ φ (c g), continuous_top, fun g h ↦ by rw [c.apply_mul, map_mul, hsmul]⟩
  have hf (g : G) : f g = φ (c g) := congrFun (Cocycle.coe_mk _ _ _) g
  let e := hE.twistKerEquiv c
  -- The twisted kernel is the space `V` with the action twisted by `f`.
  have he (g : G) (x : Twist.ker c p hE.compatible_right) :
      (e.symm (g • x)).toAdd = f g (g • (e.symm x).toAdd) := by
    refine ofAdd.injective (hi ?_)
    rw [hf, ← hφ, ofAdd_toAdd, Multiplicative.ofAdd_smul, ofAdd_toAdd, hE.map_smul_left]
    exact hE.apply_twistKerEquiv_symm_smul c g x
  suffices h : ∀ d : Cocycle G (Twist.ker c p hE.compatible_right), NonabelianH1.mk d = 1 from
    ⟨fun x y ↦ x.induction_on fun d ↦ y.induction_on fun d' ↦ by rw [h, h]⟩
  intro d
  obtain ⟨x, hx⟩ : ∃ x : f.Twist, ∀ g, g • x - x = f.toTwist (e.symm (d g)).toAdd :=
    isCoboundary₁_of_isCocycle₁_of_faithfulSMul L fun g h ↦ by
      rw [d.apply_mul, map_mul, toAdd_mul, he, map_add, Cocycle.smul_toTwist, add_comm]
  refine mk_eq_one_iff.2 ⟨e (ofAdd x.vec), fun g ↦ e.symm.injective (toAdd.injective ?_)⟩
  rw [map_mul, map_inv, toAdd_mul, toAdd_inv, he, e.symm_apply_apply, toAdd_ofAdd]
  apply f.toTwist.injective
  rw [← hx g, map_add, map_neg, ← Cocycle.smul_toTwist, Cocycle.toTwist_vec, neg_add_eq_sub]

end TauCeti.NonabelianH1.IsGroupExtension

variable {M : Type*} [Group M] [MulDistribMulAction G M]

namespace MulDistribMulActionHom

/-- The action of `M` on the multiplicative copy of `V` through a `G`-equivariant homomorphism
`φ : M → GL(V)`. -/
def toMulAut (φ : M →*[G] (V ≃ₗ[L] V)) : M →* MulAut (Multiplicative V) :=
  (MulDistribMulAction.toMulAut (V ≃ₗ[L] V) (Multiplicative V)).comp φ.toMonoidHom

/-- The element `x` of `M` sends `v` to `φ x v`. -/
@[simp]
theorem toMulAut_apply (φ : M →*[G] (V ≃ₗ[L] V)) (x : M) (v : Multiplicative V) :
    φ.toMulAut x v = ofAdd (φ x v.toAdd) :=
  (rfl)

/-- The group `G` acts on `V ⋊ M` through its actions on `V` and on `M`. -/
instance (φ : M →*[G] (V ≃ₗ[L] V)) :
    MulDistribMulAction G (Multiplicative V ⋊[φ.toMulAut] M) where
  smul g x := ⟨g • x.left, g • x.right⟩
  one_smul x := SemidirectProduct.ext (one_smul G x.left) (one_smul G x.right)
  mul_smul g h x := SemidirectProduct.ext (mul_smul g h x.left) (mul_smul g h x.right)
  smul_one g := SemidirectProduct.ext (smul_one g) (smul_one g)
  smul_mul g x y := by
    refine SemidirectProduct.ext ((smul_mul' g x.left _).trans (congrArg (g • x.left * ·) ?_))
      (smul_mul' g x.right y.right)
    refine toAdd.injective ?_
    have h : φ (g • x.right) (g • y.left.toAdd) = g • φ x.right y.left.toAdd := by
      rw [map_smulₛₗ φ g x.right, MonoidHom.id_apply, LinearEquiv.conj_smul_apply, inv_smul_smul]
    exact h.symm

variable (φ : M →*[G] (V ≃ₗ[L] V))

/-- The coordinate in `V` of `g • x`. -/
@[simp]
theorem smul_left (g : G) (x : Multiplicative V ⋊[φ.toMulAut] M) : (g • x).left = g • x.left :=
  (rfl)

/-- The coordinate in `M` of `g • x`. -/
@[simp]
theorem smul_right (g : G) (x : Multiplicative V ⋊[φ.toMulAut] M) : (g • x).right = g • x.right :=
  (rfl)

/-- The action of `G` on `V ⋊ M` is continuous when its actions on `V` and on `M` are. -/
instance [TopologicalSpace G] [TopologicalSpace V] [TopologicalSpace M] [ContinuousSMul G V]
    [ContinuousSMul G M] : ContinuousSMul G (Multiplicative V ⋊[φ.toMulAut] M) where
  continuous_smul := continuous_iff.2
    ⟨continuous_ofAdd.comp <| continuous_fst.smul <| continuous_toAdd.comp <|
      continuous_left.comp continuous_snd,
    continuous_fst.smul (continuous_right.comp continuous_snd)⟩

end MulDistribMulActionHom

namespace TauCeti.NonabelianH1

variable [TopologicalSpace V] [TopologicalSpace M]
  (φ : M →*[G] (V ≃ₗ[L] V))

/-- The sequence `1 → V → V ⋊ M → M → 1` is a short exact sequence of topological `G`-groups. -/
theorem isGroupExtension_semidirectProduct :
    IsGroupExtension G (⟨inl, continuous_inl⟩ : Multiplicative V →ₜ* _ ⋊[φ.toMulAut] M)
      ⟨rightHom, continuous_rightHom⟩ where
  map_smul_left g v := SemidirectProduct.ext rfl (smul_one g).symm
  map_smul_right _ _ := rfl
  isEmbedding := isEmbedding_inl
  surjective := rightHom_surjective
  mulExact x := by
    have h := SetLike.ext_iff.1 (range_inl_eq_ker_rightHom (φ := φ.toMulAut)) x
    exact h.symm

variable [TopologicalSpace G]

/-- **`H¹` of a semidirect product with a vector space.** Let a finite group `G` act faithfully on
the field `L` and semilinearly on an `L`-vector space `V`. Let a topological `G`-group `M` act on
`V` through a `G`-equivariant homomorphism `φ : M → GL(V)`. If `V ⋊ M` is a topological group with
a continuous action of `G`, then the projection `V ⋊ M → M` and the inclusion `M → V ⋊ M` induce
inverse bijections between `H¹(G, V ⋊ M)` and `H¹(G, M)`. -/
def semidirectProductEquiv [Finite G] [FaithfulSMul G L]
    [IsTopologicalGroup (Multiplicative V ⋊[φ.toMulAut] M)]
    [ContinuousSMul G (Multiplicative V ⋊[φ.toMulAut] M)] :
    NonabelianH1 G (Multiplicative V ⋊[φ.toMulAut] M) ≃ NonabelianH1 G M :=
  (isGroupExtension_semidirectProduct φ).equivOfRightInverse
    (s := ⟨inr, continuous_inr⟩) (fun g _ ↦ SemidirectProduct.ext (smul_one g).symm rfl)
    (fun _ ↦ rfl) fun c ↦
      (isGroupExtension_semidirectProduct φ).subsingleton_nonabelianH1_twistKer
        (φ.toMonoidHom.comp rightHom) (fun a v ↦ by
          rw [mul_inv_eq_iff_eq_mul]
          exact SemidirectProduct.ext (by simp [mul_comm]) (by simp)) _

section Apply

variable [Finite G] [FaithfulSMul G L] [IsTopologicalGroup (Multiplicative V ⋊[φ.toMulAut] M)]
  [ContinuousSMul G (Multiplicative V ⋊[φ.toMulAut] M)]

/-- The bijection `TauCeti.NonabelianH1.semidirectProductEquiv` is the map of the projection. -/
@[simp]
theorem semidirectProductEquiv_apply (x : NonabelianH1 G (Multiplicative V ⋊[φ.toMulAut] M)) :
    semidirectProductEquiv φ x = map (ContinuousMonoidHom.id G) ⟨rightHom, continuous_rightHom⟩
      (isGroupExtension_semidirectProduct φ).compatible_right x :=
  IsGroupExtension.equivOfRightInverse_apply ..

/-- The inverse of `TauCeti.NonabelianH1.semidirectProductEquiv` is the map of the inclusion of
`M`. -/
@[simp]
theorem semidirectProductEquiv_symm_apply (y : NonabelianH1 G M) :
    (semidirectProductEquiv φ).symm y = map (ContinuousMonoidHom.id G) ⟨inr, continuous_inr⟩
      (fun g _ ↦ SemidirectProduct.ext (smul_one g).symm rfl) y :=
  IsGroupExtension.equivOfRightInverse_symm_apply ..

end Apply

end TauCeti.NonabelianH1
