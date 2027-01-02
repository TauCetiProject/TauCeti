/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.InnerTwist
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.ScalarConjugation

/-!
# Closed subgroups under an inner twist

Let `G` and `G'` be affine groups over a commutative ring `k`, let `L` be a commutative `k`-algebra
and let `ψ : G_L ≃ G'_L` be an inner twist. For a closed subgroup `P` of `G'_L` and an automorphism
`σ` of `L` over `k`, the subgroups `σ(ψ⁻¹(P))` and `ψ⁻¹(σ(P))` of `G_L` are conjugate under `G(L)`.
Hence `P ↦ ψ⁻¹(P)` respects the action of the automorphisms of `L` on conjugacy classes of closed
subgroups, and the class of `P` is Galois-stable exactly when the class of `ψ⁻¹(P)` is. In
particular, the class of `ψ⁻¹(P)` is Galois-stable if `P` is defined over `k`, although `ψ⁻¹(P)`
need not be.

In coordinates `ψ` is an isomorphism `e` from the coordinate algebra of `G'_L` to that of `G_L`, and
`ψ⁻¹(P)` is cut out by the inverse image of the Hopf ideal of `P` under `e.inv`.

## Main results

* `TauCeti.GaloisPoints.mapScalarsHopfIdeal_comapOfSurjective_inv`: if `σ(ψ) = ψ ∘ Ad(g)`, then
  `σ(ψ⁻¹(P)) = g⁻¹ ψ⁻¹(σ(P)) g`.
* `TauCeti.GaloisPoints.IsInnerTwist.hasGaloisStableConjugacyClass_comapOfSurjective_inv_iff`: an
  inner twist preserves and reflects Galois stability of conjugacy classes of closed subgroups.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §5.1.
-/

public section

open CategoryTheory

namespace TauCeti.GaloisPoints

universe u

open TauCeti.CommHopfAlgCat

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L] {H H' : _root_.CommHopfAlgCat.{u} k}
  {e : baseChange (K := L) H' ≅ baseChange (K := L) H}

/-- If an isomorphism `ψ : G_L ≃ G'_L` satisfies `σ(ψ) = ψ ∘ Ad(g)`, then
`σ(ψ⁻¹(P)) = g⁻¹ ψ⁻¹(σ(P)) g` for every closed subgroup `P` of `G'_L`. -/
theorem mapScalarsHopfIdeal_comapOfSurjective_inv {σ : L ≃ₐ[k] L} {g : GaloisPoints k H L}
    (h : e.hom.hom.scalarConj σ = (e.hom ≫ (conjIso g).hom).hom)
    (P : HopfIdeal L (baseChange (K := L) H')) :
    mapScalarsHopfIdeal (σ : L →ₐ[k] L)
        (P.comapOfSurjective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv).2) =
      ((mapScalarsHopfIdeal (σ : L →ₐ[k] L) P).comapOfSurjective e.inv.hom
        (ConcreteCategory.bijective_of_isIso e.inv).2).conjugate (baseChangeEquiv k L H g⁻¹) := by
  -- In coordinates, `σ(ψ⁻¹) = Ad(g⁻¹) ∘ ψ⁻¹`.
  have hinv : e.inv.hom.scalarConj σ = e.inv.hom.comp
      (HopfAlgebra.pointConjugationBialgEquiv (baseChangeEquiv k L H g⁻¹)).toBialgHom := by
    have h₁ := (conjIso g).symm.hom ≫= conjIso_hom_comp_scalarConj_inv h
    rw [Iso.symm_hom, Iso.inv_hom_id_assoc, ← Iso.symm_hom (conjIso g), ← conjIso_inv,
      conjIso_def] at h₁
    have h₂ := congrArg _root_.CommHopfAlgCat.Hom.hom h₁
    rwa [_root_.CommHopfAlgCat.hom_ofHom, _root_.CommHopfAlgCat.hom_comp,
      _root_.CommHopfAlgCat.innerConjugationIso_hom_hom] at h₂
  rw [HopfIdeal.mapScalarsHopfIdeal_algEquiv_comapOfSurjective]
  ext x
  rw [HopfIdeal.mem_comapOfSurjective, HopfIdeal.conjugate_eq_comapOfSurjective,
    HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_comapOfSurjective, hinv, BialgHom.comp_apply]

/-- **An inner twist `ψ : G_L ≃ G'_L` preserves and reflects Galois stability of conjugacy
classes**: the class of a closed subgroup `P` of `G'_L` is stable under the automorphisms of `L`
over `k` exactly when the class of the closed subgroup `ψ⁻¹(P)` of `G_L` is. -/
theorem IsInnerTwist.hasGaloisStableConjugacyClass_comapOfSurjective_inv_iff (he : IsInnerTwist e)
    (P : HopfIdeal L (baseChange (K := L) H')) :
    (P.comapOfSurjective e.inv.hom
        (ConcreteCategory.bijective_of_isIso e.inv).2).HasGaloisStableConjugacyClass ↔
      P.HasGaloisStableConjugacyClass := by
  rw [HopfIdeal.hasGaloisStableConjugacyClass_iff, HopfIdeal.hasGaloisStableConjugacyClass_iff]
  refine forall_congr' fun σ ↦ ?_
  obtain ⟨g, hg⟩ := isInnerTwist_iff.mp he σ
  exact P.exists_conjugate_comapOfSurjective_inv_eq_iff_of_conjugate_eq e
    (mapScalarsHopfIdeal_comapOfSurjective_inv hg P).symm

end TauCeti.GaloisPoints
