/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InnerTwist.Basic
public import TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Cohomology

/-!
# The inner twist of a pure or rigid inner twist

Let `G` be an affine group of finite type over a field `k` and let `L/k` be an integral extension.
An isomorphism `ψ : G_L ≅ G'_L` whose automorphisms `ψ⁻¹ ∘ σ(ψ)` are conjugations by points of `G`
over `L` gives an inner twist `(G', ψ)`. In particular a rigid inner twist `(G', ψ, z)` has an
underlying inner twist, and its cocycle is the image of `z` in the adjoint group. For pure inner
twists this realizes the map `H¹(Gal(L/k), G(L)) → H¹(Gal(L/k), G_ad(L))`.

If `L` is algebraically closed, every inner twist arises from such an isomorphism `ψ`. Over a
separable closure of an imperfect field this can fail.

## Main definitions

* `TauCeti.InnerTwist.ofIsInnerTwist`: the inner twist of an isomorphism over `L` that satisfies
  `TauCeti.GaloisPoints.IsInnerTwist`.
* `TauCeti.RigidInnerTwist.toInnerTwist`: the inner twist underlying a rigid inner twist.

## Main results

* `TauCeti.InnerTwist.isInnerTwist_iso`: the converse over an algebraically closed extension.
* `TauCeti.RigidInnerTwist.toInnerTwist_cocycle_apply`: the cocycle is the image of `z`.
* `TauCeti.PureInnerTwist.cohomologyClass_toInnerTwist`: the class is the image of the class of `z`.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §5.1.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

open TauCeti.CommHopfAlgCat GaloisPoints

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {L : Type u} [Field L] [Algebra k L] [Algebra.IsIntegral k L]

namespace InnerTwist

/-- An isomorphism `ψ : G_L ≅ G'_L` whose automorphisms `ψ⁻¹ ∘ σ(ψ)` are conjugations by points of
`G` over `L` gives an inner twist of `G`. -/
-- Exposed because the type of the component `iso` depends on the component `form`.
@[expose, simps]
noncomputable def ofIsInnerTwist {H' : _root_.CommHopfAlgCat.{u} k}
    (e : baseChange (K := L) H' ≅ baseChange (K := L) H) (he : IsInnerTwist e) :
    InnerTwist H L where
  form := H'
  iso := e
  formCocycle_mem σ :=
    range_innerAut_subset_range_adjointAut L H (isInnerTwist_iff_formCocycle_mem.1 he σ)

/-- Over an algebraically closed extension, the automorphisms `ψ⁻¹ ∘ σ(ψ)` of an inner twist
`(G', ψ)` are conjugations by points of `G`. -/
theorem isInnerTwist_iso [IsAlgClosed L] (P : InnerTwist H L) : IsInnerTwist P.iso :=
  isInnerTwist_iff_formCocycle_mem.2 fun σ ↦
    (range_adjointAut_eq L H).subset (P.formCocycle_mem σ)

end InnerTwist

namespace RigidInnerTwist

variable {W : Type*} [Group W] [TopologicalSpace W] [MulDistribMulAction W (GaloisPoints k H L)]
  {π : W →* (L ≃ₐ[k] L)} {Z : Subgroup (GaloisPoints k H L)} (P : RigidInnerTwist H π Z)
  (hπ : Function.Surjective π)

/-- The inner twist `(G', ψ)` underlying a rigid inner twist `(G', ψ, z)`. -/
-- Exposed because the type of the component `iso` depends on the component `form`.
@[expose, simps!]
noncomputable def toInnerTwist : InnerTwist H L :=
  .ofIsInnerTwist P.iso (P.isInnerTwist hπ)

/-- The cocycle of the inner twist underlying `(G', ψ, z)` has at `π(w)` the image of `z(w)` in the
adjoint group as its value. -/
@[simp]
theorem toInnerTwist_cocycle_apply (w : W) :
    (P.toInnerTwist hπ).cocycle (π w) =
      GaloisPoints.map L (FiniteTypeCommHopfAlgCat.of k H).centerQuotientι.hom (P.cocycle w) := by
  refine (InnerTwist.cocycle_apply_eq_iff _).2 <| inv_injective <| Aut.ext_asIso_hom ?_
  rw [adjointAut_map_centerQuotientι, ← map_inv (baseChange (K := L) H).innerAut,
    _root_.CommHopfAlgCat.innerAut_asIso, inv_inv,
    ← conjIso_def, Aut.inv_asIso, Iso.symm_hom]
  exact (Iso.formCocycle_asIso_inv P.iso (π w)).trans <|
    inv_comp_scalarConj_eq_conjIso_iff.2 (P.scalarConj_iso w)

end RigidInnerTwist

/-- **The class of the inner twist underlying a pure inner twist** `(G', ψ, z)` is the image of the
class of `z` under `H¹(Gal(L/k), G(L)) → H¹(Gal(L/k), G_ad(L))`. -/
theorem PureInnerTwist.cohomologyClass_toInnerTwist (P : PureInnerTwist H L) :
    (P.toInnerTwist Function.surjective_id).cohomologyClass =
      NonabelianH1.map (.id _)
        (GaloisPoints.map L (FiniteTypeCommHopfAlgCat.of k H).centerQuotientι.hom)
        (GaloisPoints.map_smul _) P.cohomologyClass := by
  rw [InnerTwist.cohomologyClass_def, PureInnerTwist.cohomologyClass_def]
  refine Eq.trans (congrArg _ <| NonabelianH1.Cocycle.ext fun σ ↦ ?_)
    (NonabelianH1.map_mk ..).symm
  exact (P.toInnerTwist_cocycle_apply Function.surjective_id σ).trans
    (NonabelianH1.Cocycle.map_apply (.id _) (GaloisPoints.map L _) _ P.cocycle σ).symm

end TauCeti
