/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.GroupScheme
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Pushforward.BaseChange

import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Coordinate
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Scheme.HomExt

/-!
# Base change of the Hopf-ideal locus of a group scheme

Let `π : G ⟶ X` be a group scheme over a scheme `X` whose structure morphism is affine, `k` a
natural number and `f : Y ⟶ X` a morphism of schemes, and write `G' = G ×_X Y` for the base change
of `G`, a group scheme over `Y` with structure morphism `π'`, again affine. This file proves that
the closed subscheme `L` of Hopf ideals of the relative Grassmannian `G(k, π_* 𝒪_G)`
(`CategoryTheory.Over.grassmannianHopfIdealLocus`) commutes with arbitrary base change: the locus
`L'` of `G'` is the fibre product `Y ×_X L`
(`CategoryTheory.Over.isPullback_pullbackGrassmannianHom_grassmannianHopfIdealLocus`). No
finiteness, flatness or Noetherian hypothesis is used.

Direct image along the affine morphism `π` commutes with base change, so the underlying sheaf of
modules of the function algebra of `G'` is `π'_* 𝒪_{G'} ≅ f^* π_* 𝒪_G`
(`CategoryTheory.IsPullback.pullbackPushforwardUnitIso`; compatibility with multiplication is not
asserted). The
Grassmannian `G(k, f^* π_* 𝒪_G)` is the base change of `G(k, π_* 𝒪_G)` along `f`
(`AlgebraicGeometry.Scheme.Hom.isPullback_pullbackGrassmannianHom`), so the composite
`CategoryTheory.Over.pullbackGrassmannianHom G f k : G(k, π'_* 𝒪_{G'}) ⟶ G(k, π_* 𝒪_G)` exhibits
`G(k, π'_* 𝒪_{G'})` as the base change of `G(k, π_* 𝒪_G)`
(`CategoryTheory.Over.isPullback_pullbackGrassmannianHom`, a case of
`AlgebraicGeometry.Scheme.Modules.Hom.isPullback_grassmannianPullbackHom`). These hold for any
affine `G` and are in `TauCeti.AlgebraicGeometry.Grassmannian.Relative.Pushforward.BaseChange`.

The Hopf-ideal loci are compared through the general base change theorem for the relative
Hopf-ideal locus,
`AlgebraicGeometry.Scheme.Hom.comap_pullbackGrassmannianHom_grassmannianHopfIdealLocus`,
applied to the Hopf algebra structure on the sections of `f^* π_* 𝒪_G` transported from `G'`, and
then transported back to `π'_* 𝒪_{G'}`
(`AlgebraicGeometry.Scheme.Modules.comap_grassmannianComap_grassmannianHopfIdealLocus`). Its
hypothesis is a family of bialgebra isomorphisms extending the pullback of sections: for affine
opens `U` of `X` and `V ≤ f⁻¹ U` of `Y`, the coordinate Hopf algebra of `G' ×_Y Spec Γ(Y, V)` is the
scalar extension of that of `G ×_X Spec Γ(X, U)`. This is the composite of the coordinate
comparison along `Spec Γ(Y, V) ⟶ Spec Γ(X, U)` (`CategoryTheory.Over.pullbackBialgEquiv`) with the
coordinate comparison for an iterated base change (`CategoryTheory.Over.pullbackCompBialgEquiv`).

The compatibility of the universal family over `L` with base change is
`CategoryTheory.Over.isPullback_pullbackGrassmannianHopfIdealLocusFamilyMap`; that of the
universal subgroup over `L` (`CategoryTheory.Over.grassmannianUniversalSubgroup`), with its group
structure, is `CategoryTheory.Over.grassmannianUniversalSubgroup_pullback_eq_mapIso_baseChange`.

## Main definitions

* `CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusHom G f k`: the comparison `L' ⟶ L` of
  the Hopf-ideal loci.

## Main results

* `CategoryTheory.Over.comap_pullbackGrassmannianHom_grassmannianHopfIdealLocus`: the inverse image
  of the Hopf-ideal locus of `G` is the Hopf-ideal locus of `G ×_X Y`.
* `CategoryTheory.Over.isPullback_pullbackGrassmannianHom_grassmannianHopfIdealLocus`: **base
  change of the Hopf-ideal locus**; the locus of `G ×_X Y` is the fibre product of the locus of
  `G` with `Y` over `X`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §6.5, for the parameter scheme
  of finite locally free subgroup schemes.
* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7 and
  (9.9.4.1), for closed conditions on the Grassmannian and its base change.
-/

public section

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry Scheme.IdealSheafData
open scoped CategoryTheory.Obj

namespace CategoryTheory.Over

variable {X Y : Scheme.{u}} (G : Over X) [IsAffineHom G.hom] (f : Y ⟶ X) (k : ℕ)

section HopfData

variable [GrpObj G] {U : X.affineOpens} {V : Y.affineOpens} (h : V.val ≤ f ⁻¹ᵁ U.val)

/-- The coordinate Hopf algebra of `G ×_X Y` over an affine open `V` of `Y` is the base change of
that of `G` over an affine open `U` of `X` with `V ≤ f⁻¹ U`. -/
private noncomputable def pullbackAffineOpenBialgEquiv :
    letI := (f.appLE U.val V.val h).hom.toAlgebra
    Γ(Y, V.val) ⊗[Γ(X, U.val)] Γ(Limits.pullback G.hom U.property.fromSpec, ⊤) ≃ₐc[Γ(Y, V.val)]
      Γ(Limits.pullback ((Over.pullback f).obj G).hom V.property.fromSpec, ⊤) :=
  letI := (f.appLE U.val V.val h).hom.toAlgebra
  (pullbackBialgEquiv G (f.appLE U.val V.val h) U.property.fromSpec (V.property.fromSpec ≫ f)
    (IsAffineOpen.SpecMap_appLE_fromSpec f U.property V.property h)).trans
    (pullbackCompBialgEquiv G f V.property.fromSpec)

/-- The comparison of coordinate Hopf algebras extends the pullback of sections
`Γ(π_* 𝒪_G, U) → Γ(f^* π_* 𝒪_G, V)`, read through the identifications with the coordinate Hopf
algebras. -/
private theorem pullbackAffineOpenBialgEquiv_one_tmul
    (s : Γ(G.hom.pushforwardStructureAlgebra.X, U.val)) :
    letI := (f.appLE U.val V.val h).hom.toAlgebra
    pullbackAffineOpenBialgEquiv G f h (1 ⊗ₜ G.hom.pushforwardSectionsLinearEquiv U.property s) =
      ((Scheme.Modules.sectionsLinearEquiv (pullbackFunctionAlgebraIso G f) V.val).trans
        (((Over.pullback f).obj G).hom.pushforwardSectionsLinearEquiv V.property))
        (f.pullbackSectionsLE G.hom.pushforwardStructureAlgebra.X U.val V.val h s) := by
  let := (f.appLE U.val V.val h).hom.toAlgebra
  have h₁ := pullbackBialgEquiv_one_tmul_pushforwardSectionsLinearEquiv G U.property
    (f.appLE U.val V.val h) (V.property.fromSpec ≫ f)
    (IsAffineOpen.SpecMap_appLE_fromSpec f U.property V.property h) s
  refine (congrArg (pullbackCompBialgEquiv G f V.property.fromSpec) h₁).trans ?_
  refine (pullbackCompBialgEquiv_apply G f V.property.fromSpec _).trans ?_
  -- both sides pull `s` back along `(G ×_X Y) ×_Y Spec Γ(Y, V) ⟶ G ×_X Y ⟶ G`
  refine (Scheme.Hom.appTop_appLE_of_comp_eq (pullbackLeftPullbackSndIso_hom_fst G.hom f _) _
    (top_le_preimage_pullbackFst_comp_pullbackFst G f V.property h) s).trans ?_
  -- unfold the right-hand side by explicit transitivity steps: `rw` with these lemmas fails, as
  -- the target is not type-correct at implicit transparency (`V.property : V ∈ Y.affineOpens` is
  -- used as a proof of `IsAffineOpen V`)
  refine (pullbackFst_comp_pullbackFst_appLE G f V.property h s).trans ?_
  exact (congrArg (((Over.pullback f).obj G).hom.pushforwardSectionsLinearEquiv V.property)
    (Scheme.Modules.sectionsLinearEquiv_apply _ _ _).symm).trans (LinearEquiv.trans_apply _).symm

end HopfData

variable [GrpObj G]

/-- **The inverse image of the Hopf-ideal locus along base change.** For a group scheme `G` affine
over `X` and a morphism `f : Y ⟶ X`, the inverse image along
`CategoryTheory.Over.pullbackGrassmannianHom` of the closed subscheme of Hopf ideals of
`G(k, π_* 𝒪_G)` is the closed subscheme of Hopf ideals of the relative Grassmannian of the base
change `G ×_X Y`. -/
theorem comap_pullbackGrassmannianHom_grassmannianHopfIdealLocus :
    (G.grassmannianHopfIdealLocus k).comap (G.pullbackGrassmannianHom f k) =
      ((Over.pullback f).obj G).grassmannianHopfIdealLocus k := by
  let G' := (Over.pullback f).obj G
  let E' := (Scheme.Modules.pullback f).obj G.hom.pushforwardStructureAlgebra.X
  -- the Hopf algebra structure on the sections of `f^* π_* 𝒪_G` transported from `G ×_X Y`
  let e' (V : Y.affineOpens) : Γ(E', V.val) ≃ₗ[Γ(Y, V.val)]
      Γ(Limits.pullback G'.hom V.property.fromSpec, ⊤) :=
    (Scheme.Modules.sectionsLinearEquiv (pullbackFunctionAlgebraIso G f) V.val).trans
      (G'.hom.pushforwardSectionsLinearEquiv V.property)
  have key := f.comap_pullbackGrassmannianHom_grassmannianHopfIdealLocus
    G.hom.pushforwardStructureAlgebra.X k
    (fun U ↦ Γ(Limits.pullback G.hom U.property.fromSpec, ⊤))
    (fun U ↦ G.hom.pushforwardSectionsLinearEquiv U.property)
    (fun h ↦ affineOpenRestrictBialgEquiv G _ _ h)
    (fun h s ↦
      affineOpenRestrictBialgEquiv_one_tmul_pushforwardSectionsLinearEquiv G _ _ h s)
    (fun V ↦ Γ(Limits.pullback G'.hom V.property.fromSpec, ⊤)) e'
    (fun h ↦ affineOpenRestrictBialgEquiv G' _ _ h)
    (fun h s ↦ Scheme.Modules.bialgEquiv_one_tmul_sectionsLinearEquiv_trans
      (fun V ↦ Γ(Limits.pullback G'.hom V.property.fromSpec, ⊤))
      (fun V ↦ G'.hom.pushforwardSectionsLinearEquiv V.property)
      (fun h ↦ affineOpenRestrictBialgEquiv G' _ _ h)
      (fun h s ↦ affineOpenRestrictBialgEquiv_one_tmul_pushforwardSectionsLinearEquiv G' _ _ h s)
      (pullbackFunctionAlgebraIso G f) h s)
    (fun h ↦ pullbackAffineOpenBialgEquiv G f h)
    (fun h s ↦ pullbackAffineOpenBialgEquiv_one_tmul G f h s)
  rw [pullbackGrassmannianHom_def, Scheme.Modules.Hom.grassmannianPullbackHom_def, comap_comp,
    grassmannianHopfIdealLocus_def, key,
    grassmannianHopfIdealLocus_def]
  exact Scheme.Modules.comap_grassmannianComap_grassmannianHopfIdealLocus k _ _ _ _ _

/-- The comparison `L' ⟶ L` of the Hopf-ideal loci of `G ×_X Y` and of `G`, the restriction of
`CategoryTheory.Over.pullbackGrassmannianHom`. It exhibits `L'` as the base change of `L` along
`f` (`CategoryTheory.Over.isPullback_pullbackGrassmannianHom_grassmannianHopfIdealLocus`). -/
noncomputable def pullbackGrassmannianHopfIdealLocusHom :
    (((Over.pullback f).obj G).grassmannianHopfIdealLocus k).subscheme ⟶
      (G.grassmannianHopfIdealLocus k).subscheme :=
  subschemeMap (((Over.pullback f).obj G).grassmannianHopfIdealLocus k)
    (G.grassmannianHopfIdealLocus k) (G.pullbackGrassmannianHom f k)
    (le_map_iff_comap_le.2 (G.comap_pullbackGrassmannianHom_grassmannianHopfIdealLocus f k).le)

/-- `CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusHom` is the restriction of
`CategoryTheory.Over.pullbackGrassmannianHom`. -/
@[reassoc (attr := simp)]
theorem pullbackGrassmannianHopfIdealLocusHom_subschemeι :
    G.pullbackGrassmannianHopfIdealLocusHom f k ≫ (G.grassmannianHopfIdealLocus k).subschemeι =
      (((Over.pullback f).obj G).grassmannianHopfIdealLocus k).subschemeι ≫
        G.pullbackGrassmannianHom f k :=
  subschemeMap_subschemeι _ _ _ _

/-- **Base change of the Hopf-ideal locus of a group scheme.** For a group scheme `G` affine over
`X` and a morphism `f : Y ⟶ X`, the closed subscheme of Hopf ideals of the relative Grassmannian of
`G ×_X Y`, as a scheme over `Y`, is the base change along `f` of the closed subscheme of Hopf ideals
of `G(k, π_* 𝒪_G)`, as a scheme over `X`, through
`CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusHom`. -/
theorem isPullback_pullbackGrassmannianHom_grassmannianHopfIdealLocus :
    IsPullback (G.pullbackGrassmannianHopfIdealLocusHom f k)
      ((((Over.pullback f).obj G).grassmannianHopfIdealLocus k).subschemeι ≫
        Scheme.Modules.grassmannianToBase _ k)
      ((G.grassmannianHopfIdealLocus k).subschemeι ≫ Scheme.Modules.grassmannianToBase _ k) f :=
  isPullback_subschemeMap_of_eq
    (G.comap_pullbackGrassmannianHom_grassmannianHopfIdealLocus f k).symm
    (G.isPullback_pullbackGrassmannianHom f k).flip

end CategoryTheory.Over
