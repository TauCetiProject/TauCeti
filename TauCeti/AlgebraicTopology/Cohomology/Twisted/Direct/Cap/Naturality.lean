/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Cap.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Functoriality

/-!
# Naturality of relative cap products with local coefficients

For a pair `(X, A)`, capping a relative homology class with an absolute cohomology class
gives a relative class (`TopPair.absoluteCap`), while capping with a relative cohomology
class gives an absolute class (`TopPair.directCap`). Both operations commute with simultaneous
changes of the two local systems and satisfy the projection formula for maps of pairs.

In particular, taking the relative class to be the fundamental class of a manifold with
boundary gives the two naturality squares for Poincaré–Lefschetz duality. The coefficient
map on the output is the tensor product of the map on cochain values and the map on
orientation coefficients. For a map of pairs the projection formula includes the canonical
comparison between tensoring pullbacks and pulling back a tensor product.

The chain identities descend from
`TauCeti.LocalCoefficientSystem.twistedChainComplexCoefficientMap_f_capChain`
and `TauCeti.LocalCoefficientSystem.twistedChainComplexMap_f_capChain` on the ambient spaces.
-/

public section

open CategoryTheory MonoidalCategory TauCeti TauCeti.LocalCoefficientSystem

universe v w

namespace TopPair

variable {R : Type (max v w)} [CommRing R]

section Coefficients

variable (P : TopPair.{v}) {L L' K K' : LocalCoefficientSystem.{max v w, v, max v w} R P.fst}
  (η : L ⟶ L') (θ : K ⟶ K')

/-- Changing coefficients in an absolute cohomology class and a relative homology class
changes their cap product by the tensor product of the coefficient maps. -/
lemma absoluteCap_coefficient_naturality (p q n : ℕ) (h : p + q = n) (α : L.cohomology p) :
    P.twistedHomologyCoefficientMap θ n ≫ P.absoluteCap L' K' p q n h
        (cohomologyCoefficientMap η p α) =
      P.absoluteCap L K p q n h α ≫ P.twistedHomologyCoefficientMap (η ⊗ₘ θ) q := by
  rw [cohomologyCoefficientMap_eq, absoluteCap_eq_absoluteCapProduct_cap,
    absoluteCap_eq_absoluteCapProduct_cap]
  refine (P.absoluteCapProduct L K).cap_naturality (P.absoluteCapProduct L' K')
    (cochainComplexCoefficientMap η) (P.twistedChainComplexCoefficientMap θ)
    (P.twistedChainComplexCoefficientMap (η ⊗ₘ θ)) ?_ p q n h α
  intro i j m e c
  rw [← cancel_epi ((P.twistedChainComplexπ K).f m)]
  simp only [twistedChainComplexπ_f_comp_twistedChainComplexCoefficientMap_f_assoc,
    twistedChainComplexπ_f_absoluteCapChain, twistedChainComplexπ_f_absoluteCapChain_assoc,
    twistedChainComplexπ_f_comp_twistedChainComplexCoefficientMap_f]
  simp only [← Category.assoc, twistedChainComplexCoefficientMap_f_capChain]

/-- Changing coefficients in a relative cohomology class and a relative homology class
changes their absolute cap product by the tensor product of the coefficient maps. -/
lemma directCap_coefficient_naturality (p q n : ℕ) (h : p + q = n)
    (β : P.directCohomology L p) :
    P.twistedHomologyCoefficientMap θ n ≫ P.directCap L' K' p q n h
        (P.directCohomologyCoefficientMap η p β) =
      P.directCap L K p q n h β ≫
        LocalCoefficientSystem.twistedHomologyCoefficientMap (η ⊗ₘ θ) q := by
  rw [directCap_eq_directCapProduct_cap, directCap_eq_directCapProduct_cap]
  refine (P.directCapProduct L K).cap_naturality (P.directCapProduct L' K')
    (P.directCochainComplexCoefficientMap η) (P.twistedChainComplexCoefficientMap θ)
    (LocalCoefficientSystem.twistedChainComplexCoefficientMap (η ⊗ₘ θ)) ?_ p q n h β
  intro i j m e c
  have hc := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (P.directCochainComplexCoefficientMap_comp_directCochainComplexι η) i) c
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hc
  rw [← cancel_epi ((P.twistedChainComplexπ K).f m)]
  simp [hc, twistedChainComplexCoefficientMap_f_capChain]

end Coefficients

section Projection

variable {P Q : TopPair.{v}} (f : P ⟶ Q)
  (L K : LocalCoefficientSystem.{max v w, v, max v w} R Q.fst)

/-- Projection formula for capping a relative class with an absolute cohomology class.
The result is pushed forward on relative homology. -/
@[reassoc]
lemma twistedHomologyMap_comp_absoluteCap (p q n : ℕ) (h : p + q = n) (α : L.cohomology p) :
    twistedHomologyMap f K n ≫ Q.absoluteCap L K p q n h α =
      P.absoluteCap ((pullback (Hom.fst f).hom).obj L) ((pullback (Hom.fst f).hom).obj K)
          p q n h (cohomologyPullback (Hom.fst f) L p α) ≫
        P.twistedHomologyCoefficientMap (pullbackTensorIso (Hom.fst f).hom L K).inv q ≫
          twistedHomologyMap f (L ⊗ K) q := by
  rw [absoluteCap_eq_absoluteCapProduct_cap, absoluteCap_eq_absoluteCapProduct_cap,
    cohomologyPullback_eq, ← HomologicalComplex.homologyMap_comp]
  symm
  refine (Q.absoluteCapProduct L K).cap_homologyMap_comp_homologyMap
    (P.absoluteCapProduct _ _) (cochainComplexPullback (Hom.fst f) L)
    (twistedChainComplexMap f K) _ ?_ p q n h α
  intro i j m e c
  rw [← cancel_epi ((P.twistedChainComplexπ _).f m), HomologicalComplex.comp_f]
  simp only [twistedChainComplexπ_f_comp_twistedChainComplexMap_f_assoc,
    twistedChainComplexπ_f_absoluteCapChain, twistedChainComplexπ_f_absoluteCapChain_assoc,
    twistedChainComplexπ_f_comp_twistedChainComplexCoefficientMap_f_assoc,
    twistedChainComplexπ_f_comp_twistedChainComplexMap_f]
  simp only [← Category.assoc, twistedChainComplexMap_f_capChain]

/-- Projection formula for capping a relative class with a relative cohomology class.
The result is pushed forward on absolute homology. -/
@[reassoc]
lemma twistedHomologyMap_comp_directCap (p q n : ℕ) (h : p + q = n)
    (β : Q.directCohomology L p) :
    twistedHomologyMap f K n ≫ Q.directCap L K p q n h β =
      P.directCap ((pullback (Hom.fst f).hom).obj L) ((pullback (Hom.fst f).hom).obj K)
          p q n h (directCohomologyMap f L p β) ≫
        LocalCoefficientSystem.twistedHomologyCoefficientMap
          (pullbackTensorIso (Hom.fst f).hom L K).inv q ≫
          LocalCoefficientSystem.twistedHomologyMap (Hom.fst f) (L ⊗ K) q := by
  rw [directCap_eq_directCapProduct_cap, directCap_eq_directCapProduct_cap,
    ← HomologicalComplex.homologyMap_comp]
  symm
  refine (Q.directCapProduct L K).cap_homologyMap_comp_homologyMap
    (P.directCapProduct _ _) (directCochainComplexMap f L)
    (twistedChainComplexMap f K) _ ?_ p q n h β
  intro i j m e c
  have hc := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (directCochainComplexMap_comp_directCochainComplexι f L) i) c
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hc
  rw [← cancel_epi ((P.twistedChainComplexπ _).f m)]
  simp [hc, twistedChainComplexMap_f_capChain]

end Projection

end TopPair
