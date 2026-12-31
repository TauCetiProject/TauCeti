/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Basic
public import TauCeti.RingTheory.Ideal.ScalarTorsion

/-!
# The torsion-free quotient of an invariant word algebra

The invariant word algebra of a group `Γ` over `Q` is an algebra over a commutative ring `k`. This
file defines its quotient by the elements that a non-zero-divisor of `k` kills, and the homomorphism
of these quotients that a homomorphism of groups over `Q` induces. The quotient is torsion-free over
`k`, by the instance `TauCeti.isTorsionFree_quotient_scalarTorsionIdeal`.

## Main definitions

* `TauCeti.InvariantWordAlgebra.TorsionFreeQuotient`: the quotient by the torsion.
* `TauCeti.InvariantWordAlgebra.TorsionFreeQuotient.map`: the functoriality in the group.

## Main results

* `TauCeti.InvariantWordAlgebra.TorsionFreeQuotient.map_id` and
  `TauCeti.InvariantWordAlgebra.TorsionFreeQuotient.map_comp`: compatibility with the identity and
  with composition.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, the discussion after Proposition VIII.3.7.
-/

public section

noncomputable section

open CategoryTheory

universe u v w w' w'' a b

namespace TauCeti.InvariantWordAlgebra

variable {k : Type u} [CommRing k] {Q : Type v} [Group Q] {Γ : Type w} [Group Γ] {Γ' : Type w'}
  [Group Γ'] {Γ'' : Type w''} [Group Γ''] (N : CommAlgCat.{a} k ⥤ GrpCat.{b})
  (φ : ∀ R, Q →* MulAut (N.obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (a : R ⟶ T) (q : Q) (n : N.obj R),
    N.map a (φ R q n) = φ T q (N.map a n))

/-- The quotient of the invariant word algebra by the elements that a non-zero-divisor of the base
ring kills. -/
abbrev TorsionFreeQuotient (q : Γ →* Q) : Type _ :=
  InvariantWordAlgebra N φ hφ q ⧸ scalarTorsionIdeal k (InvariantWordAlgebra N φ hφ q)

namespace TorsionFreeQuotient

variable {q : Γ →* Q} {q' : Γ' →* Q} {q'' : Γ'' →* Q}

/-- The homomorphism of torsion-free quotients that a homomorphism of groups over `Q` induces. -/
def map (g : Γ →* Γ') (hg : q'.comp g = q) :
    TorsionFreeQuotient N φ hφ q →ₐ[k] TorsionFreeQuotient N φ hφ q' :=
  Ideal.quotientMapₐ _ (InvariantWordAlgebra.map N φ hφ g hg) (AlgHom.scalarTorsionIdeal_le_comap _)

@[simp]
theorem map_mk (g : Γ →* Γ') (hg : q'.comp g = q) (z : InvariantWordAlgebra N φ hφ q) :
    map N φ hφ g hg (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (InvariantWordAlgebra.map N φ hφ g hg z) := by
  simp only [map, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk]

@[simp]
theorem map_id : map N φ hφ (.id Γ) (MonoidHom.comp_id q) = .id k _ :=
  Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun z ↦ by simp

/-- The map that a composite of homomorphisms over `Q` induces is the composite of the maps. -/
theorem map_comp (g : Γ →* Γ') (hg : q'.comp g = q) (g' : Γ' →* Γ'') (hg' : q''.comp g' = q') :
    map N φ hφ (g'.comp g) (by rw [← MonoidHom.comp_assoc, hg', hg]) =
      (map N φ hφ g' hg').comp (map N φ hφ g hg) :=
  Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun z ↦ by simp

end TorsionFreeQuotient

end TauCeti.InvariantWordAlgebra
