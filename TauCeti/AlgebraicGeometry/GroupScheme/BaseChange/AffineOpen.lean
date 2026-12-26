/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Coordinate
public import TauCeti.AlgebraicGeometry.Modules.Algebra.Pushforward.Sections
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.Scheme.HomExt

/-!
# Coordinate Hopf algebras of a group scheme over the affine opens of its base

Let `π : G ⟶ X` be a group scheme over an arbitrary scheme `X` whose structure morphism is affine.
For an affine open `U` of `X`, the base change `G_U = G ×_X Spec Γ(X, U)` along
`Spec Γ(X, U) ⟶ X` is an affine group scheme over `Spec Γ(X, U)`, so its ring of global functions
`Γ(G_U, ⊤)` is a commutative Hopf algebra over `Γ(X, U)` (Mathlib's Hopf structure on the global
sections of an affine group scheme). This file proves that these Hopf algebras are compatible with
restriction, through their identification with the sections of the function algebra `π_* 𝒪_G`,
which is the input needed to cut out Hopf-ideal loci in Grassmannians of `π_* 𝒪_G` over a general
base.

* As a `Γ(X, U)`-module, `Γ(G_U, ⊤)` is the module of sections of `π_* 𝒪_G` over `U`
  (`AlgebraicGeometry.Scheme.Hom.pushforwardSectionsLinearEquiv`, from
  `TauCeti.AlgebraicGeometry.Modules.Algebra.Pushforward.Sections`): the projection
  `G_U ⟶ G` is an open immersion onto `π⁻¹ U`, and `Γ(π_* 𝒪_G, U) = Γ(G, π⁻¹ U)`.
* For affine opens `V ≤ U`, the base change of `G_U` along `Spec Γ(X, V) ⟶ Spec Γ(X, U)` is
  `G_V`, as group schemes over `Spec Γ(X, V)`. Since base change of a Hopf spectrum is the
  Hopf spectrum of the scalar extension
  (`TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso`) and `Spec` is fully faithful on Hopf
  algebras, this gives an isomorphism of bialgebras
  `Γ(X, V) ⊗[Γ(X, U)] Γ(G_U, ⊤) ≃ Γ(G_V, ⊤)`
  (`CategoryTheory.Over.affineOpenRestrictBialgEquiv`). It sends `1 ⊗ x` to the pullback of `x`
  along the canonical map `G_V ⟶ G_U`
  (`CategoryTheory.Over.affineOpenRestrictBialgEquiv_one_tmul`), so it extends the restriction
  of sections of `π_* 𝒪_G`
  (`CategoryTheory.Over.affineOpenRestrictBialgEquiv_one_tmul_pushforwardSectionsLinearEquiv`).
* More generally, `CategoryTheory.Over.pullbackBialgEquiv_one_tmul_pushforwardSectionsLinearEquiv`
  identifies the coordinate comparison along any `Spec S ⟶ U` with pullback of sections.

The comparisons only need the displayed base changes of `G` to be affine.
No finiteness, flatness or commutativity of `G` is assumed.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.1, for group schemes affine
  over a base and their Hopf algebras.
* J. S. Milne, *Algebraic Groups* (2017), Section 1.f, for base change of Hopf algebras.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open scoped TensorProduct

universe u

namespace CategoryTheory.Over

variable {X : Scheme.{u}} (G : Over X) [GrpObj G] {U : X.Opens} (hU : IsAffineOpen U)

section Restriction

variable {V : X.Opens} (hV : IsAffineOpen V) (h : V ≤ U)
  [IsAffine (Limits.pullback G.hom hU.fromSpec)]
  [IsAffine (Limits.pullback G.hom hV.fromSpec)]

/-- Restriction of coordinate Hopf algebras over affine opens is scalar extension. -/
noncomputable def affineOpenRestrictBialgEquiv :
    letI := Scheme.restrictionAlgebra h
    Γ(X, V) ⊗[Γ(X, U)] Γ(Limits.pullback G.hom hU.fromSpec, ⊤) ≃ₐc[Γ(X, V)]
      Γ(Limits.pullback G.hom hV.fromSpec, ⊤) :=
  pullbackBialgEquiv G (X.presheaf.map (homOfLE h).op) hU.fromSpec hV.fromSpec
    (hU.map_fromSpec hV (homOfLE h).op)

/-- Restriction of coordinate Hopf algebras sends `1 ⊗ x` to restriction of functions. -/
@[simp]
theorem affineOpenRestrictBialgEquiv_one_tmul
    (x : Γ(Limits.pullback G.hom hU.fromSpec, ⊤)) :
    letI := Scheme.restrictionAlgebra h
    affineOpenRestrictBialgEquiv G hU hV h (1 ⊗ₜ x) =
      (G.hom.pullbackFromSpecMap hU hV h).appTop x := by
  rw [affineOpenRestrictBialgEquiv, Scheme.Hom.pullbackFromSpecMap_def]
  exact pullbackBialgEquiv_one_tmul G (X.presheaf.map (homOfLE h).op) hU.fromSpec hV.fromSpec
    (hU.map_fromSpec hV (homOfLE h).op) x

/-- **`affineOpenRestrictBialgEquiv` extends restriction of sections.** Through the
identifications of the sections of `π_* 𝒪_G` over `U` and `V` with the coordinate Hopf algebras
of the base changes of `G`, the bialgebra isomorphism
`Γ(X, V) ⊗[Γ(X, U)] Γ(G ×_X Spec Γ(X, U), ⊤) ≃ Γ(G ×_X Spec Γ(X, V), ⊤)` sends `1 ⊗ s` to the
restriction of `s`. -/
theorem affineOpenRestrictBialgEquiv_one_tmul_pushforwardSectionsLinearEquiv
    (s : Γ(G.hom.pushforwardStructureAlgebra.X, U)) :
    letI := Scheme.restrictionAlgebra h
    affineOpenRestrictBialgEquiv G hU hV h (1 ⊗ₜ G.hom.pushforwardSectionsLinearEquiv hU s) =
      G.hom.pushforwardSectionsLinearEquiv hV
        (G.hom.pushforwardStructureAlgebra.X.presheaf.map (homOfLE h).op s) := by
  rw [affineOpenRestrictBialgEquiv_one_tmul]
  exact G.hom.pullbackFromSpecMap_appTop_pushforwardSectionsLinearEquiv hU hV h s

end Restriction

/-- The coordinate base-change equivalence extends pullback of sections of the function algebra.
Here `Spec S ⟶ X` factors through the affine open `U`, so the first projection
`G ×_X Spec S ⟶ G` lands in `π⁻¹ U` and the section `s` over `U` pulls back to a global function.
The map to `U` need not be an open immersion or flat. -/
theorem pullbackBialgEquiv_one_tmul_pushforwardSectionsLinearEquiv
    {S : CommRingCat.{u}} (f : Γ(X, U) ⟶ S) (b : Spec S ⟶ X)
    (w : Spec.map f ≫ hU.fromSpec = b)
    [IsAffine (Limits.pullback G.hom hU.fromSpec)] [IsAffine (Limits.pullback G.hom b)]
    (s : Γ(G.hom.pushforwardStructureAlgebra.X, U)) :
    letI := f.hom.toAlgebra
    pullbackBialgEquiv G f hU.fromSpec b w (1 ⊗ₜ G.hom.pushforwardSectionsLinearEquiv hU s) =
      (Limits.pullback.fst G.hom b).appLE (G.hom ⁻¹ᵁ U) ⊤ (by
        rw [← Scheme.Hom.comp_preimage, Limits.pullback.condition, ← w,
          Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self,
          Scheme.Hom.preimage_top, Scheme.Hom.preimage_top]) s := by
  rw [pullbackBialgEquiv_one_tmul, Scheme.Hom.pushforwardSectionsLinearEquiv_apply]
  exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app _ (U := ⊤)).symm _).trans
    (Scheme.Hom.appLE_appLE_of_comp_eq
      (Limits.pullback.mapSnd_fst G.hom hU.fromSpec b (Spec.map f) w) _ _ _ s)

end CategoryTheory.Over
