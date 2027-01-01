/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GoodReduction.Kummer

/-!
# Examples: the local Kummer condition at good reduction

* For multiplication by `n` on an abelian variety over a nonarchimedean local field `L` with good
  reduction, with `n` nonzero in the residue field, an unramified class in `H¹(G_L, A(Lˢ)[n])` is
  the Kummer class of a point of `A` over `L`.
* If moreover every point of `A` over `L` is divisible by `n`, then there are no nonzero unramified
  classes.
-/

public section

open CategoryTheory AlgebraicGeometry ValuativeRel
open scoped CategoryTheory.MonObj
open TauCeti TauCeti.ContCohomology
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety

universe u

namespace TauCeti.Examples.GoodReductionKummer

variable {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] (A : AbelianVariety L) (n : ℤ)

/-- Unramified classes in the cohomology of the `n`-torsion are Kummer classes. -/
example [Etale (Hom.toSchemeHom (mulBy A n))] (h : (A.baseChange L).HasGoodModel 𝒪[L])
    (hn : (n : 𝓀[L]) ≠ 0) {x : H1 (AbsoluteGaloisGroup L) (KerCoeff L (mulBy A n))}
    (hx : x ∈ unramifiedH1 L (KerCoeff L (mulBy A n))) :
    ∃ P : A.Points L, kummerMap L (mulBy A n) P = x := by
  rwa [← range_kummerMap_eq_unramifiedH1 h hn (Category.comp_id _)] at hx

/-- If every point over `L` is divisible by `n`, no nonzero class is unramified. -/
example [Etale (Hom.toSchemeHom (mulBy A n))] (h : (A.baseChange L).HasGoodModel 𝒪[L])
    (hn : (n : 𝓀[L]) ≠ 0) (hdiv : ∀ P : A.Points L, ∃ Q : A.Points L, n • Q = P) :
    unramifiedH1 L (KerCoeff L (mulBy A n)) = ⊥ := by
  rw [← range_kummerMap_eq_unramifiedH1 h hn (Category.comp_id _), eq_bot_iff]
  rintro _ ⟨P, rfl⟩
  obtain ⟨Q, hQ⟩ := hdiv P
  exact kummerMap_eq_zero_iff.2 ⟨Q, by rw [Points.mapHom_mulBy, hQ]⟩

end TauCeti.Examples.GoodReductionKummer
