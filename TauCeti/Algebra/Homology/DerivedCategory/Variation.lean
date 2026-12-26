/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.MappingCone
public import TauCeti.Algebra.Homology.HomotopyCategory.Variation

/-!
# Comparing variation with the quotient construction

In SGA 7 II, Exposé XIII, 1.4.3, one replaces specialization by a degreewise split
injection and factors the difference from the identity through its cokernel.
`inv_Q_map_comp_Q_map_variation` transports variation across intertwining squares of
quasi-isomorphisms, giving independence of the representative.
`Q_map_variation_eq_of_exact` identifies the transported map for any exact sequence
ending in an epimorphism, including a monomorphic replacement.
The comparison uses Mathlib's `mappingCone.descShortComplex` from the cone to the quotient.
-/

public section

open CategoryTheory Category Preadditive DerivedCategory

namespace CochainComplex.mappingCone

variable {C : Type*} [Category* C] [Abelian C]
  [HasDerivedCategory C] {K L K' L' : CochainComplex C ℤ}
  {φ : K ⟶ L} {ψ : K' ⟶ L'} {σ : L ⟶ L} (hσ : φ ≫ σ = φ)

/-- Transport of derived variation across a square of quasi-isomorphisms
intertwining the operators. In particular this applies successively along a zigzag. -/
lemma inv_Q_map_comp_Q_map_variation {σ' : L' ⟶ L'} (hσ' : ψ ≫ σ' = ψ)
    {a : K ⟶ K'} {b : L ⟶ L'} [QuasiIso a] [QuasiIso b]
    (w : φ ≫ b = a ≫ ψ) (e : σ ≫ b = b ≫ σ') :
    inv (Q.map (map φ ψ a b w)) ≫ Q.map (variation hσ) ≫ Q.map b =
      Q.map (variation hσ') := by
  rw [IsIso.inv_comp_eq, ← Functor.map_comp, ← Functor.map_comp,
    variation_naturality hσ hσ' w e]

/-- Derived variation is the inverse localized cone comparison followed by the
cone-to-quotient map, the factor of `τ - 𝟙 _` through `S.X₃`, and the comparison `b`. -/
lemma Q_map_variation_eq_of_exact {S : ShortComplex (CochainComplex C ℤ)}
    (hS : S.Exact) [Epi S.g] {τ : S.X₂ ⟶ S.X₂} (hτ : S.f ≫ τ = S.f)
    {a : S.X₁ ⟶ K} {b : S.X₂ ⟶ L} [QuasiIso a] [QuasiIso b]
    (w : S.f ≫ b = a ≫ φ) (e : τ ≫ b = b ≫ σ) :
    Q.map (variation hσ) =
      inv (Q.map (map S.f φ a b w)) ≫ Q.map (descShortComplex S) ≫
        Q.map (hS.desc (τ - 𝟙 _) (by simp [comp_sub, hτ])) ≫ Q.map b := by
  rw [← Functor.map_comp_assoc, descShortComplex_comp_desc_eq_variation hS hτ,
    inv_Q_map_comp_Q_map_variation hτ hσ w e]

end CochainComplex.mappingCone
