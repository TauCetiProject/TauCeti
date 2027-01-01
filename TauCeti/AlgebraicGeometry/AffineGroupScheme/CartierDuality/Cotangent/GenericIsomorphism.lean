/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Cotangent.Degree
import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.Discriminant
import TauCeti.Algebra.Order.Monoid.Unbundled.WithTop

/-!
# Fargues's degree increases along generic isomorphisms

Let `f : G → G'` be a homomorphism of finite locally free commutative group schemes over the
spectrum of a local Bézout ring `R`, such as the ring of integers `O_K` of a valued field `K`, whose
comorphism `f^* : A' → A` on coordinate rings is injective, with `A` and `A'` of the same rank
`n = |G|`. Over a domain this says that `f` is an isomorphism over the fraction field: a *generic
isomorphism*, such as `ℤ/p → μ_p`, `1 ↦ ζ_p`, over `ℤ_p[ζ_p]`. Fargues proves

`n • deg G' = n • deg G + 2 • χ(A, f^* A')`,

where `χ(A, f^* A') = deg (A ⧸ f^* A')` is the index of the lattice `f^* A'` in `A`, the valuation
of the zeroth Fitting ideal of the cokernel of `f^*`. The proof compares discriminants: the
discriminant of a finite flat group scheme of order `n` has valuation `n` times its degree
(`AddValuation.apply_discr_eq_card_nsmul_fittingDegree_cotangentSpace`), and the discriminants of
the lattices `A'` and `A` differ by the square of the determinant of `f^*`.

For a valuation with values in `WithTop Γ` for an ordered group `Γ`, as for `O_C` with `v(p) = 1`
and `Γ = ℝ`, it follows that the degree does not decrease along a generic isomorphism, and that it
is unchanged only along an isomorphism. This equality case is how Bijakowski, Pilloni and Stroh
show that a Hecke correspondence which does not move the degree of the canonical subgroup splits
the `p`-torsion.

## Main results

* `AddValuation.finrank_nsmul_groupSchemeDegree_eq_add`:
  `n • deg G' = n • deg G + 2 • deg (A ⧸ f^* A')`.
* `AddValuation.groupSchemeDegree_le_of_injective`: `deg G ≤ deg G'`.
* `AddValuation.groupSchemeDegree_eq_iff_isIso`: when `deg G` is finite and `v` vanishes only at
  units, `deg G = deg G'` exactly when `f` is an isomorphism.

## References

* L. Fargues, *La filtration de Harder–Narasimhan des schémas en groupes finis et plats*,
  J. reine angew. Math. 645 (2010), 1–39, §2, Proposition 2, and §3, Corollaire 3.
* S. Bijakowski, V. Pilloni and B. Stroh, *Classicité de formes modulaires surconvergentes*,
  Ann. of Math. 183 (2016), §3.1.
-/

public section

open CategoryTheory Opposite Module TauCeti TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat

namespace AddValuation

universe u

variable {R : Type u} [CommRing R] [IsBezout R] [IsLocalRing R]

section LinearOrderedAddCommMonoidWithTop

variable {Γ : Type*} [LinearOrderedAddCommMonoidWithTop Γ] (v : AddValuation R Γ)

/-- **Fargues's degree along a generic isomorphism.** Over a local Bézout ring, such as a valuation
ring, for `v` nonnegative on `R`, let `f : G → G'` be a homomorphism of finite locally free
commutative group schemes whose comorphism `f^* : A' → A` is injective, with `A` and `A'` of the
same rank `n`. Then `n • deg G' = n • deg G + 2 • χ`, where `χ = deg (A ⧸ f^* A')` is the index of
the lattice `f^* A'` in `A`. -/
theorem finrank_nsmul_groupSchemeDegree_eq_add (hv : ∀ x, 0 ≤ v x)
    {G G' : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (f : G ⟶ G')
    (hf : Function.Injective
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.map f.op).hom.hom)
    (hrank : finrank R (coordinateHopfAlgebra R G') = finrank R (coordinateHopfAlgebra R G)) :
    finrank R (coordinateHopfAlgebra R G) • v.groupSchemeDegree G' =
      finrank R (coordinateHopfAlgebra R G) • v.groupSchemeDegree G +
        2 • v.fittingDegree (coordinateHopfAlgebra R G ⧸ LinearMap.range
          ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
            R).rightOp.inverse.map f.op).hom.hom.toAlgHom.toLinearMap) := by
  have : Module.Free R (coordinateHopfAlgebra R G) := Module.free_of_flat_of_isLocalRing
  have : Module.Free R (coordinateHopfAlgebra R G') := Module.free_of_flat_of_isLocalRing
  rw [groupSchemeDegree_eq_fittingDegree_cotangentSpace,
    groupSchemeDegree_eq_fittingDegree_cotangentSpace]
  exact v.finrank_nsmul_fittingDegree_cotangentSpace_eq_add hv
    ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).rightOp.inverse.map f.op).hom.hom.toAlgHom hf hrank

end LinearOrderedAddCommMonoidWithTop

section WithTop

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : AddValuation R (WithTop Γ))

variable {G G' : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (f : G ⟶ G')

omit [IsBezout R] in
/-- The rank of the coordinate ring of a finite locally free group scheme over a local ring is
positive. -/
private theorem finrank_coordinateHopfAlgebra_ne_zero :
    finrank R (coordinateHopfAlgebra R G) ≠ 0 := by
  have : Module.Free R (coordinateHopfAlgebra R G) := Module.free_of_flat_of_isLocalRing
  have : Nontrivial (coordinateHopfAlgebra R G) := _root_.Bialgebra.nontrivial R
  exact ((Module.finrank_pos_iff_of_free R _).2 inferInstance).ne'

/-- **The degree increases along generic isomorphisms.** Over a local Bézout ring, for `v` with
values in `WithTop Γ` and nonnegative on `R`, a homomorphism `f : G → G'` of finite locally free
commutative group schemes whose comorphism is injective, between coordinate rings of the same rank,
satisfies `deg G ≤ deg G'`. -/
theorem groupSchemeDegree_le_of_injective (hv : ∀ x, 0 ≤ v x)
    (hf : Function.Injective
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.map f.op).hom.hom)
    (hrank : finrank R (coordinateHopfAlgebra R G') = finrank R (coordinateHopfAlgebra R G)) :
    v.groupSchemeDegree G ≤ v.groupSchemeDegree G' := by
  rw [← WithTop.nsmul_le_nsmul_iff_of_ne_zero (finrank_coordinateHopfAlgebra_ne_zero (G := G)),
    AddValuation.finrank_nsmul_groupSchemeDegree_eq_add v hv f hf hrank]
  exact le_add_of_nonneg_right (nsmul_nonneg (AddValuation.fittingDegree_nonneg v hv) 2)

/-- **The degree is unchanged only along isomorphisms.** Over a local Bézout ring, for `v` with
values in `WithTop Γ`, nonnegative on `R` and vanishing only at units, let `f : G → G'` be a
homomorphism of finite locally free commutative group schemes whose comorphism is injective,
between coordinate rings of the same rank. If `deg G` is finite, then `deg G = deg G'` exactly when
`f` is an isomorphism. -/
theorem groupSchemeDegree_eq_iff_isIso (hv : ∀ x, 0 ≤ v x) (hunit : ∀ x, v x = 0 → IsUnit x)
    (hG : v.groupSchemeDegree G ≠ ⊤)
    (hf : Function.Injective
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse.map f.op).hom.hom)
    (hrank : finrank R (coordinateHopfAlgebra R G') = finrank R (coordinateHopfAlgebra R G)) :
    v.groupSchemeDegree G = v.groupSchemeDegree G' ↔ IsIso f := by
  have hn := finrank_coordinateHopfAlgebra_ne_zero (G := G)
  have h := AddValuation.finrank_nsmul_groupSchemeDegree_eq_add v hv f hf hrank
  set χ := v.fittingDegree (coordinateHopfAlgebra R G ⧸ LinearMap.range
    ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).rightOp.inverse.map f.op).hom.hom.toAlgHom.toLinearMap) with hχ
  -- Both sides say that the cokernel of the comorphism has degree `χ = 0`.
  have hiso : IsIso f ↔ χ = 0 := by
    rw [FiniteLocallyFreeCommAffineGroupSchemeCat.isIso_iff_bijective, Function.Bijective,
      and_iff_right hf, hχ, AddValuation.fittingDegree_eq_zero_iff v hv hunit,
      Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top, AlgHom.coe_toLinearMap,
      BialgHom.coe_toAlgHom]
  rw [hiso]
  constructor
  · intro hGG'
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 hG
    rw [← hGG', ← hx, ← WithTop.coe_nsmul] at h
    have h2 := WithTop.add_left_cancel WithTop.coe_ne_top (h.symm.trans (add_zero _).symm)
    rw [two_nsmul] at h2
    have h0 : 0 ≤ χ := AddValuation.fittingDegree_nonneg v hv
    exact ((add_eq_zero_iff_of_nonneg_left h0 h0).1 h2).1
  · intro h0
    rw [h0, smul_zero, add_zero] at h
    exact le_antisymm ((WithTop.nsmul_le_nsmul_iff_of_ne_zero hn).1 h.ge)
      ((WithTop.nsmul_le_nsmul_iff_of_ne_zero hn).1 h.le)

end WithTop

end AddValuation
