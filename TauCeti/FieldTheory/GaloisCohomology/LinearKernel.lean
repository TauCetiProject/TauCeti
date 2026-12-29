/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.SemidirectProduct
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Fiber
import TauCeti.GroupTheory.SemidirectProduct

import TauCeti.FieldTheory.GaloisCohomology.AdditiveHilbert90
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.LinearTwist

/-!
# Nonabelian `H¹` of a split extension with a linear kernel

Let a finite group `G` act faithfully on a field `L`, and semilinearly on an `L`-vector space `V`
of any dimension. Let `1 → V → A → A'' → 1` be an equivariant short exact sequence with
continuous maps and an embedded kernel. Let `A` act on `V` by `L`-linear conjugations. For each
cocycle `c` of `A`, the twisted kernel `₍c₎V` is again a semilinear representation of `G`,
with `g` acting by
`v ↦ c g * g • v * (c g)⁻¹`. The additive Hilbert 90 therefore gives `H¹(G, ₍c₎V) = 1` for every
`c`. For the semidirect product below the inclusion of `M` gives a continuous equivariant section.

The main case is a semidirect product `V ⋊ M`, where a `G`-group `M` acts on `V` through a
`G`-equivariant homomorphism `φ : M → GL(V)`. If `V ⋊ M` is a topological group with
continuous `G`-action, then `H¹(G, V ⋊ M) ≃ H¹(G, M)`. An example is a
`G`-stable subgroup `M` of `GL(V)`. A second example is a subgroup of a parabolic subgroup with two
blocks that contains the unipotent radical `V = Hom(V₂, V₁)`: here `M` is a `G`-stable subgroup of
the Levi subgroup `GL(V₁) × GL(V₂)`. The set `H¹(G, M)` need not be trivial.

## Main definitions

* `MulDistribMulActionHom.toMulAut`: the action of `M` on the multiplicative copy of `V` through a
  `G`-equivariant `φ : M → GL(V)`. The group `G` acts on `V ⋊ M` through both factors.
* `MulDistribMulActionHom.nonabelianH1SemidirectProductEquiv`: the bijection
  `H¹(G, V ⋊ M) ≃ H¹(G, M)`.

## Main results

* `TauCeti.NonabelianH1.IsGroupExtension.subsingleton_nonabelianH1_twistKer`: `H¹(G, ₍c₎V)` is
  trivial for each cocycle `c` of `A`.
* `MulDistribMulActionHom.isGroupExtension_semidirectProduct`: the sequence `V → V ⋊ M → M`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.5 and III.2.1.
-/

public section

open Multiplicative (ofAdd toAdd)
open SemidirectProduct (continuous_inr continuous_rightHom inr rightHom)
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
  have hi_smul (g : G) (v : V) : i (ofAdd (g • v)) = g • i (ofAdd v) := by
    rw [Multiplicative.ofAdd_smul, hE.map_smul_left]
  have hsmul (g : G) (a : A) : φ (g • a) = g • φ a := LinearEquiv.ext fun v ↦ by
    refine ofAdd.injective (hi ?_)
    rw [← hφ, LinearEquiv.conj_smul_apply, hi_smul, ← hφ]
    simp only [smul_mul', smul_inv', hi_smul, smul_inv_smul]
  let : TopologicalSpace (V ≃ₗ[L] V) := ⊤
  let φc : A →ₜ* (V ≃ₗ[L] V) := ⟨φ, continuous_top⟩
  have hφc (a : A) : φc a = φ a := rfl
  have hsmulc (g : G) (a : A) : φc ((ContinuousMonoidHom.id G) g • a) = g • φc a := by
    simp only [ContinuousMonoidHom.id_toFun, hφc, hsmul]
  let f := c.map (ContinuousMonoidHom.id G) φc hsmulc
  have hf (g : G) : f g = φ (c g) :=
    (Cocycle.map_apply (ContinuousMonoidHom.id G) φc hsmulc c g).trans (hφc (c g))
  let e := hE.twistKerEquiv c
  -- The twisted kernel is the space `V` with the action twisted by `f`.
  have he (g : G) (x : Twist.ker c p hE.compatible_right) :
      (e.symm (g • x)).toAdd = f g (g • (e.symm x).toAdd) := by
    refine ofAdd.injective (hi ?_)
    rw [hf, ← hφ]
    rw [hi_smul, ofAdd_toAdd]
    exact hE.apply_twistKerEquiv_symm_smul c g x
  suffices h : ∀ d : Cocycle G (Twist.ker c p hE.compatible_right), NonabelianH1.mk d = 1 from
    ⟨fun x y ↦ x.induction_on fun d ↦ y.induction_on fun d' ↦ by rw [h, h]⟩
  intro d
  obtain ⟨x, hx⟩ : ∃ x : f.Twist, ∀ g, g • x - x = f.toTwist (e.symm (d g)).toAdd :=
    isCoboundary₁_of_isCocycle₁_of_faithfulSMul L fun g h ↦ by
      rw [d.apply_mul]
      simp only [map_mul, toAdd_mul, he, map_add, Cocycle.smul_toTwist, add_comm]
  refine mk_eq_one_iff.2 ⟨e (ofAdd x.vec), fun g ↦ e.symm.injective (toAdd.injective ?_)⟩
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]
  simp only [he, e.symm_apply_apply, toAdd_ofAdd]
  apply f.toTwist.injective
  rw [← hx g]
  simp only [map_add, map_neg, ← Cocycle.smul_toTwist]
  rw [Cocycle.toTwist_vec, neg_add_eq_sub]

end TauCeti.NonabelianH1.IsGroupExtension

variable {M : Type*} [Group M] [MulDistribMulAction G M]

namespace MulDistribMulActionHom

open TauCeti (NonabelianH1)
open TauCeti.NonabelianH1

variable [TopologicalSpace V] [TopologicalSpace M] (φ : M →*[G] (V ≃ₗ[L] V))

variable [TopologicalSpace G]

/-- **`H¹` of a semidirect product with a vector space.** Let a finite group `G` act faithfully on
the field `L` and semilinearly on an `L`-vector space `V`. Let a `G`-group `M` act on
`V` through a `G`-equivariant homomorphism `φ : M → GL(V)`. If `V ⋊ M` is a topological group with
a continuous action of `G`, then the projection `V ⋊ M → M` and the inclusion `M → V ⋊ M` induce
inverse bijections between `H¹(G, V ⋊ M)` and `H¹(G, M)`. -/
def nonabelianH1SemidirectProductEquiv [Finite G] [FaithfulSMul G L]
    [IsTopologicalGroup (Multiplicative V ⋊[φ.toMulAut] M)]
    [ContinuousSMul G (Multiplicative V ⋊[φ.toMulAut] M)] :
    NonabelianH1 G (Multiplicative V ⋊[φ.toMulAut] M) ≃ NonabelianH1 G M :=
  (isGroupExtension_semidirectProduct φ).equivOfRightInverse
    (s := ⟨inr, continuous_inr⟩) (fun g m ↦ SemidirectProduct.ext
      ((smul_left φ g (inr m)).trans (smul_one g)).symm (smul_right φ g (inr m)).symm)
    (fun m ↦ SemidirectProduct.rightHom_inr m) fun _ ↦
      (isGroupExtension_semidirectProduct φ).subsingleton_nonabelianH1_twistKer
        (φ.toMonoidHom.comp rightHom)
        (fun a v ↦ (SemidirectProduct.mul_inl_mul_inv_of_comm a (ofAdd v)).trans
          (congrArg SemidirectProduct.inl (toMulAut_apply φ a.right (ofAdd v)))) _

section Apply

variable [Finite G] [FaithfulSMul G L] [IsTopologicalGroup (Multiplicative V ⋊[φ.toMulAut] M)]
  [ContinuousSMul G (Multiplicative V ⋊[φ.toMulAut] M)]

/-- The bijection `MulDistribMulActionHom.nonabelianH1SemidirectProductEquiv` is the map
of the projection. -/
@[simp]
theorem nonabelianH1SemidirectProductEquiv_apply
    (x : NonabelianH1 G (Multiplicative V ⋊[φ.toMulAut] M)) :
    nonabelianH1SemidirectProductEquiv φ x =
      map (ContinuousMonoidHom.id G) ⟨rightHom, continuous_rightHom⟩
        (isGroupExtension_semidirectProduct φ).compatible_right x :=
  IsGroupExtension.equivOfRightInverse_apply ..

/-- The inverse of `MulDistribMulActionHom.nonabelianH1SemidirectProductEquiv` is the map of
the inclusion of `M`. -/
@[simp]
theorem nonabelianH1SemidirectProductEquiv_symm_apply (y : NonabelianH1 G M) :
    (nonabelianH1SemidirectProductEquiv φ).symm y =
      map (ContinuousMonoidHom.id G) ⟨inr, continuous_inr⟩
      (fun g m ↦ SemidirectProduct.ext
      ((smul_left φ g (inr m)).trans (smul_one g)).symm (smul_right φ g (inr m)).symm) y :=
  IsGroupExtension.equivOfRightInverse_symm_apply ..

end Apply

end MulDistribMulActionHom
