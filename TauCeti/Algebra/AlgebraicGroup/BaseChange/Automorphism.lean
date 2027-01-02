/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
public import TauCeti.Algebra.TensorProduct.ScalarConj.Topology

/-!
# The topology on the automorphism group of a scalar extension of an affine group

Let `K` be a commutative `k`-algebra and let `H` be the coordinate Hopf algebra of an affine group
`G` over `k`. The automorphism group of the Hopf algebra `K ⊗[k] H` gets the topology of pointwise
convergence, for the discrete topology on `K ⊗[k] H`. It is the topology induced from the
automorphism group of the algebra `K ⊗[k] H`. It makes the automorphism group a topological group,
which is discrete if `G` is of finite type. For an integral field extension `L / k`, the group
`Gal(L/k)` acts continuously by conjugation. So these automorphism groups are coefficients for the
continuous nonabelian cohomology of the Galois group.

## Main definitions

* `TauCeti.CommHopfAlgCat.autTopology`: the topology of pointwise convergence, a scoped instance.
* `TauCeti.CommHopfAlgCat.autToAlgEquivHom`: the continuous homomorphism to the automorphisms of the
  algebra.

## Main results

* `TauCeti.CommHopfAlgCat.continuous_aut_iff_isLocallyConstant`: a map to the automorphism group is
  continuous if and only if its evaluations are locally constant.
* `TauCeti.CommHopfAlgCat.isTopologicalGroup_aut`, `TauCeti.CommHopfAlgCat.discreteTopology_aut` and
  `TauCeti.CommHopfAlgCat.continuousSMul_aut`: the automorphism group is a topological group, it is
  discrete for a group of finite type, and the Galois action on it is continuous.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, III.1.
-/

public section

open CategoryTheory
open scoped TensorProduct AlgEquiv

namespace TauCeti.CommHopfAlgCat

open _root_.CommHopfAlgCat (autToAlgEquiv autToAlgEquiv_apply)

universe u v w

variable {k : Type u} {K : Type w} [CommRing k] [CommRing K] [Algebra k K]
  {H : _root_.CommHopfAlgCat.{v} k}

/-- The topology of pointwise convergence on the automorphism group of the scalar extension of an
affine group, for the discrete topology on its coordinate algebra. -/
noncomputable scoped instance autTopology : TopologicalSpace (Aut (baseChange (K := K) H)) :=
  .induced (autToAlgEquiv (baseChange (K := K) H))
    (inferInstanceAs (TopologicalSpace (K ⊗[k] H ≃ₐ[K] K ⊗[k] H)))

variable (K H) in
/-- The continuous homomorphism from the automorphisms of the Hopf algebra `K ⊗[k] H` to the
automorphisms of the algebra. -/
noncomputable def autToAlgEquivHom :
    Aut (baseChange (K := K) H) →ₜ* (K ⊗[k] H ≃ₐ[K] K ⊗[k] H) where
  toMonoidHom := autToAlgEquiv (baseChange (K := K) H)
  continuous_toFun := continuous_induced_dom

/-- `autToAlgEquivHom` is the homomorphism `CommHopfAlgCat.autToAlgEquiv`. -/
theorem autToAlgEquivHom_eq (a : Aut (baseChange (K := K) H)) :
    autToAlgEquivHom K H a = autToAlgEquiv (baseChange (K := K) H) a :=
  (rfl)

/-- `autToAlgEquivHom K H a` acts on elements by the coordinate map of `a`. -/
@[simp]
theorem autToAlgEquivHom_apply (a : Aut (baseChange (K := K) H)) (x : K ⊗[k] H) :
    autToAlgEquivHom K H a x = a.asIso.hom.hom x :=
  autToAlgEquiv_apply _ a x

/-- The automorphism group of the Hopf algebra has the topology induced from the automorphism group
of the algebra. -/
theorem isEmbedding_autToAlgEquivHom : Topology.IsEmbedding (autToAlgEquivHom K H) :=
  ⟨⟨rfl⟩, fun a b h ↦ Aut.ext_asIso_hom <| _root_.CommHopfAlgCat.hom_ext <| BialgHom.ext fun x ↦ by
    rw [← autToAlgEquivHom_apply, h, autToAlgEquivHom_apply]⟩

/-- The map to the automorphisms of the algebra is equivariant for the scalar automorphisms. -/
theorem _root_.AlgEquiv.autToAlgEquivHom_smul (σ : K ≃ₐ[k] K) (a : Aut (baseChange (K := K) H)) :
    autToAlgEquivHom K H (σ • a) = σ • autToAlgEquivHom K H a := by
  rw [autToAlgEquivHom_eq, autToAlgEquivHom_eq, AlgEquiv.autToAlgEquiv_smul]

/-- A map to the automorphism group of a scalar extension is continuous if and only if its
evaluation at each element is locally constant. -/
theorem continuous_aut_iff_isLocallyConstant {X : Type*} [TopologicalSpace X]
    {c : X → Aut (baseChange (K := K) H)} :
    Continuous c ↔ ∀ x, IsLocallyConstant fun t ↦ (c t).asIso.hom.hom x :=
  isEmbedding_autToAlgEquivHom.continuous_iff.trans <|
    AlgEquiv.continuous_scalarExtension_iff_isLocallyConstant.trans <| by
      simp only [Function.comp_apply, autToAlgEquivHom_apply]

/-- The automorphism group of a scalar extension is a topological group. -/
scoped instance isTopologicalGroup_aut : IsTopologicalGroup (Aut (baseChange (K := K) H)) :=
  isEmbedding_autToAlgEquivHom.isInducing.isTopologicalGroup _

/-- The automorphism group of the scalar extension of an affine group of finite type is
discrete. -/
scoped instance discreteTopology_aut [Algebra.FiniteType k H] :
    DiscreteTopology (Aut (baseChange (K := K) H)) :=
  isEmbedding_autToAlgEquivHom.discreteTopology

/-- For an integral field extension `L / k`, the action of `Gal(L/k)` by conjugation on the
automorphism group of the scalar extension of an affine group is continuous. -/
scoped instance continuousSMul_aut {k : Type u} {L : Type w} [Field k] [Field L] [Algebra k L]
    [Algebra.IsIntegral k L] {H : _root_.CommHopfAlgCat.{v} k} :
    ContinuousSMul Gal(L/k) (Aut (baseChange (K := L) H)) :=
  isEmbedding_autToAlgEquivHom.isInducing.continuousSMul continuous_id
    (AlgEquiv.autToAlgEquivHom_smul _ _)

end TauCeti.CommHopfAlgCat
