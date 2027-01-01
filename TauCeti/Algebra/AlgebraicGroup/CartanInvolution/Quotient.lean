/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CartanInvolution
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
import TauCeti.Topology.Algebra.PointTopology.Functoriality

/-!
# Cartan involutions of stable closed subgroups

Let `θ` be an automorphism of a real affine group scheme `H`, and let `G ⊆ H` be a closed subgroup,
cut out by a Hopf ideal `I` of the coordinate Hopf algebra, which `θ` maps onto itself. Then `θ`
restricts to an automorphism `θ_G` of `G`, given on coordinates by the automorphism of `H ⧸ I`
induced by `θ` (`TauCeti.CommHopfAlgCat.quotientIsoOfComapEq`).

A complex point of `G` is twisted-real for `θ_G` exactly when, viewed as a complex point of `H`, it
is twisted-real for `θ`. So the twisted real points of `θ_G` are those twisted real points of `θ`
that vanish on `I`: a closed subset of the twisted real points of `θ`. Hence if `θ` is a Cartan
involution of `H`, then `θ_G` is a Cartan involution of `G`.

## Main results

* `TauCeti.mem_twistedRealPoints_quotientIsoOfComapEq_iff`: a complex point of `G` is twisted-real
  for `θ_G` exactly when its composite with the quotient map is twisted-real for `θ`.
* `TauCeti.IsCartanInvolution.of_surjective`: a Cartan involution restricts to a Cartan involution
  along every closed immersion which intertwines it with an automorphism of the source.
* `TauCeti.IsCartanInvolution.quotient`: a Cartan involution of `H` restricts to a Cartan
  involution of every closed subgroup that it maps onto itself.

## References

* J. S. Milne, *Introduction to Shimura varieties*, notes, version of 16 September 2017, §1,
  definition (9) and Example 1.17(b), p. 15.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v

variable {H : _root_.CommHopfAlgCat.{v} ℝ} {θ : H ≅ H} {I : HopfIdeal ℝ H}

/-- **Twisted real points of a stable closed subgroup.** A complex point `p` of the closed subgroup
cut out by a `θ`-stable Hopf ideal `I` is twisted-real for the restriction of `θ` exactly when,
viewed as the complex point `p ∘ (H → H ⧸ I)` of `H`, it is twisted-real for `θ`. -/
theorem mem_twistedRealPoints_quotientIsoOfComapEq_iff
    (hI : I.comapOfSurjective θ.hom.hom (ConcreteCategory.bijective_of_isIso θ.hom).2 = I)
    (p : H ⧸ I.toIdeal →ₐ[ℝ] ℂ) :
    p ∈ twistedRealPoints (CommHopfAlgCat.quotientIsoOfComapEq θ I hI) ↔
      p.comp (Ideal.Quotient.mkₐ ℝ I.toIdeal) ∈ twistedRealPoints θ := by
  refine mem_twistedRealPoints_iff_comp_of_surjective
    (Ideal.Quotient.mkₐ_surjective ℝ _) fun x ↦ ?_
  simpa only [Ideal.Quotient.mkₐ_eq_mk] using
    CommHopfAlgCat.quotientIsoOfComapEq_hom_mk θ I hI x

open scoped PointTopology in
/-- **Cartan involutions restrict along closed immersions.** Let the surjection `f : K → H`
represent a closed immersion `Spec H → Spec K` which intertwines an automorphism `ψ` of the source
with a Cartan involution `θ` of the target. Then `ψ` is a Cartan involution: its twisted real points
are those of `θ` lying in `Spec H`, a closed subset of a compact set. -/
theorem IsCartanInvolution.of_surjective {K : _root_.CommHopfAlgCat.{u} ℝ} {θ : K ≅ K} {ψ : H ≅ H}
    (hθ : IsCartanInvolution θ) {f : K →ₐc[ℝ] H} (hf : Function.Surjective f)
    (hcomm : ∀ x, ψ.hom.hom (f x) = f (θ.hom.hom x)) : IsCartanInvolution ψ := by
  refine isCartanInvolution_iff_isCompact.mpr ⟨?_, ?_⟩
  · ext x
    obtain ⟨x, rfl⟩ := hf x
    have hθx : θ.hom.hom (θ.hom.hom x) = x := ConcreteCategory.congr_hom hθ.hom_comp_self x
    change ψ.hom.hom (ψ.hom.hom (f x)) = f x
    rw [hcomm, hcomm, hθx]
  · have h : twistedRealPoints ψ = (fun p ↦ p.comp (f : K →ₐ[ℝ] H)) ⁻¹' twistedRealPoints θ :=
      Set.ext fun _ ↦ mem_twistedRealPoints_iff_comp_of_surjective (f := (f : K →ₐ[ℝ] H)) hf hcomm
    rw [h]
    exact (PointTopology.isClosedEmbedding_comap_of_surjective _ hf).isCompact_preimage
      (isCartanInvolution_iff_isCompact.mp hθ).2

/-- **A Cartan involution restricts to a Cartan involution of every stable closed subgroup.** If
`θ` is a Cartan involution of `H` and the closed subgroup `G` cut out by the Hopf ideal `I` is
mapped onto itself by `θ`, then the automorphism of `G` induced by `θ` is a Cartan involution: its
twisted real points are the twisted real points of `θ` lying in `G`, a closed subset of a compact
set. -/
theorem IsCartanInvolution.quotient (hθ : IsCartanInvolution θ)
    (hI : I.comapOfSurjective θ.hom.hom (ConcreteCategory.bijective_of_isIso θ.hom).2 = I) :
    IsCartanInvolution (CommHopfAlgCat.quotientIsoOfComapEq θ I hI) :=
  hθ.of_surjective (f := Bialgebra.Quotient.mkBialgHom I.toIdeal) Ideal.Quotient.mk_surjective
    (CommHopfAlgCat.quotientIsoOfComapEq_hom_mk θ I hI)

end TauCeti
