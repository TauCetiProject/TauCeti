module

public import TauCeti.AlgebraicTopology.Cohomology.BaseChange.Cup
import TauCeti.AlgebraicTopology.Cohomology.CochainValues

/-!
# Functoriality of change of coefficients

The semilinear maps on singular cohomology induced by ring homomorphisms preserve identity and
composition. Together with the cup-product comparison this lets one compare successive changes
of coefficients, including the rational, real and complex coefficients of Hodge theory.

The coefficient comparison is motivated by the filtration construction in
[HodgeConjecture PR #184](https://github.com/Paul-Lez/HodgeConjecture/pull/184). Credit goes to
the HodgeConjecture contributors.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Simplicial AlgebraicTopology HomologicalComplex

universe w

namespace TopCat

variable (X : TopCat.{w}) {R S K : Type w} [CommRing R] [CommRing S] [CommRing K]

/-- Changing coefficients by the identity ring homomorphism fixes every singular cohomology class. -/
@[simp]
theorem singularCohomologyRingCoefficientMap_id (n : ℕ)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n) :
    X.singularCohomologyRingCoefficientMap (RingHom.id R) n a = a := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ _ a
  obtain ⟨b, hb, hb'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap (RingHom.id R) n a
  have h : b = a := by
    apply singularCocycle_ext
    intro σ
    exact hb σ
  rw [h] at hb'
  exact hb'.symm

/-- Successive changes of coefficients agree with change along the composite ring homomorphism. -/
theorem singularCohomologyRingCoefficientMap_comp (f : R →+* S) (g : S →+* K) (n : ℕ)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} R)) R (𝟙_ (ModuleCat.{w} R)) n) :
    X.singularCohomologyRingCoefficientMap (g.comp f) n a =
      X.singularCohomologyRingCoefficientMap g n
        (X.singularCohomologyRingCoefficientMap f n a) := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ _ a
  obtain ⟨b, hb, hb'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap f n a
  obtain ⟨c, hc, hc'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap g n b
  obtain ⟨d, hd, hd'⟩ := X.exists_cocycle_singularCohomologyRingCoefficientMap (g.comp f) n a
  have h : d = c := by
    apply singularCocycle_ext
    intro σ
    rw [hd, hc, hb]
    rfl
  rw [← hb', ← hc', ← hd', h]

/-- The identity change of coefficients acts as the identity on the graded cohomology ring. -/
@[simp]
theorem singularCohomologyRingCoefficientHom_id :
    X.singularCohomologyRingCoefficientHom (RingHom.id R) = RingHom.id _ := by
  apply RingHom.ext
  intro x
  apply DirectSum.ext
  intro n
  simp only [singularCohomologyRingCoefficientHom_apply, singularCohomologyRingCoefficientMap_id,
    RingHom.id_apply]

/-- Composition of changes of coefficients on the graded cohomology ring. -/
theorem singularCohomologyRingCoefficientHom_comp (f : R →+* S) (g : S →+* K) :
    X.singularCohomologyRingCoefficientHom (g.comp f) =
      (X.singularCohomologyRingCoefficientHom g).comp (X.singularCohomologyRingCoefficientHom f) := by
  apply RingHom.ext
  intro x
  apply DirectSum.ext
  intro n
  simp only [singularCohomologyRingCoefficientHom_apply, singularCohomologyRingCoefficientMap_comp,
    RingHom.comp_apply]

end TopCat
