/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Basic
public import TauCeti.AlgebraicTopology.LocalCoefficient.Dual

/-!
# Cochains with values in the dual system are linear forms on twisted chains

Let `L` be a local system of modules over a commutative ring `R` on a space `X`, and `L^∨` its dual
system (`TauCeti.LocalCoefficientSystem.dual`), with fibre `Hom_R(L(x), R)` at `x`. A singular
`n`-cochain with values in `L^∨` (`TauCeti.LocalCoefficientSystem.cochainComplex`) assigns to every
singular `n`-simplex `σ` a linear form on the fibre of `L` at the initial vertex of `σ`. The twisted
`n`-chains of `L` are the direct sum of these fibres, so such a family is the same as one linear
form on the twisted chains (`TauCeti.LocalCoefficientSystem.cochainComplexDualXEquiv`). This
identification is compatible with the differentials: the zeroth face of a cochain with values in
`L^∨` transports its value back along the first edge, which for a linear form is precomposition
with transport forward in `L` (`TauCeti.LocalCoefficientSystem.dual_map_hom_apply`), exactly the
transport that the twisted boundary applies to the coefficient of the zeroth face. So the cochains
with values in `L^∨` are the complex `Hom_R(C_*(X; L), R)` of
`TauCeti.LocalCoefficientSystem.twistedCochainComplex`
(`TauCeti.LocalCoefficientSystem.cochainComplexDualIso`), and

`Hⁿ(X; L^∨) ≅ Hⁿ(Hom_R(C_*(X; L), R))`

(`TauCeti.LocalCoefficientSystem.cohomologyDualIso`). No finiteness or reflexivity of the fibres
of `L` is needed. Recovering `L` itself from `L^∨` by a double dual is a separate matter, which
requires the fibres to be reflexive.

## Main definitions

* `TauCeti.LocalCoefficientSystem.cochainComplexDualXEquiv`: the degreewise identification.
* `TauCeti.LocalCoefficientSystem.cochainComplexDualIso`: the isomorphism of cochain complexes
  `C^*(X; L^∨) ≅ Hom_R(C_*(X; L), R)`.
* `TauCeti.LocalCoefficientSystem.cohomologyDualIso`: the induced isomorphism on cohomology.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H.
-/

public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe u

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [CommRing R] {X : TopCat.{u}} (L : LocalCoefficientSystem.{u, u, u} R X)

/-- The degree-`n` comparison: a cochain with values in the dual system, a family of linear forms
on the fibres at the initial vertices of the singular `n`-simplices, is a linear form on the
twisted `n`-chains. -/
def cochainComplexDualXEquiv (n : ℕ) :
    L.dual.cochainComplex.X n ≃ₗ[R] (L.twistedCochainComplex R (ModuleCat.of R R)).X n where
  toFun c := twistedChainComplexDesc L fun σ ↦ ModuleCat.ofHom (cochainComplexEval L.dual n σ c)
  invFun g := (cochainComplexXIso L.dual n).inv fun σ ↦ (ιTwistedChainComplex L n σ ≫ g).hom
  map_add' c d := by
    -- The sum on the right lives in the `linearYonedaObj` carrier; read it as a sum of morphisms
    -- out of the twisted chains, where `twistedChainComplex_hom_ext` applies.
    change _ = (_ + _ : (twistedChainComplex L).X n ⟶ ModuleCat.of R R)
    refine twistedChainComplex_hom_ext L fun σ ↦ ?_
    simp only [Preadditive.comp_add, ιTwistedChainComplex_twistedChainComplexDesc, map_add]
    exact ModuleCat.ofHom_add _ _
  map_smul' r c := by
    -- As for `map_add'`, read the scalar multiple as one of morphisms out of the twisted chains.
    change _ = (r • _ : (twistedChainComplex L).X n ⟶ ModuleCat.of R R)
    refine twistedChainComplex_hom_ext L fun σ ↦ ?_
    simp only [Linear.comp_smul, ιTwistedChainComplex_twistedChainComplexDesc, map_smul]
    -- `ModuleCat.ofHom` is the inverse of the linear equivalence `ModuleCat.homLinearEquiv`.
    exact (ModuleCat.homLinearEquiv (S := R) (N := ModuleCat.of R R)).symm.map_smul r _
  left_inv c := cochainComplex_ext L.dual fun σ ↦
    (cochainComplexXIso_inv_eval L.dual n _ σ).trans
      (congrArg ModuleCat.Hom.hom (ιTwistedChainComplex_twistedChainComplexDesc L _ σ))
  right_inv g := twistedChainComplex_hom_ext L fun σ ↦ by
    rw [ιTwistedChainComplex_twistedChainComplexDesc]
    exact (congrArg ModuleCat.ofHom (cochainComplexXIso_inv_eval L.dual n _ σ)).trans
      (ModuleCat.ofHom_hom _)

/-- On the summand of a singular simplex `σ`, the linear form associated to a cochain with values
in the dual system is the value of the cochain at `σ`. -/
-- Not `@[simp]`: `ChainComplex.linearYonedaObj_X` first rewrites the type of the cochain module.
@[reassoc]
lemma ιTwistedChainComplex_cochainComplexDualXEquiv_apply (n : ℕ) (c : L.dual.cochainComplex.X n)
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    ιTwistedChainComplex L n σ ≫ cochainComplexDualXEquiv L n c =
      ModuleCat.ofHom (cochainComplexEval L.dual n σ c) :=
  ιTwistedChainComplex_twistedChainComplexDesc L _ σ

/-- The cochain with values in the dual system associated to a linear form on the twisted chains
takes at `σ` the value of the form on the summand of `σ`. -/
-- Not `@[simp]`: `ChainComplex.linearYonedaObj_X` first rewrites the type of the cochain module.
lemma cochainComplexEval_cochainComplexDualXEquiv_symm_apply (n : ℕ)
    (g : (L.twistedCochainComplex R (ModuleCat.of R R)).X n) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainComplexEval L.dual n σ ((cochainComplexDualXEquiv L n).symm g) =
      (ιTwistedChainComplex L n σ ≫ g).hom :=
  cochainComplexXIso_inv_eval L.dual n _ σ

/-- The degreewise identification commutes with the differentials: the linear form of the
coboundary of a cochain with values in `L^∨` is the linear form of the cochain precomposed with the
twisted boundary. -/
lemma cochainComplexDualXEquiv_d (n : ℕ) (c : L.dual.cochainComplex.X n) :
    cochainComplexDualXEquiv L (n + 1) (L.dual.cochainComplex.d n (n + 1) c) =
      (L.twistedCochainComplex R (ModuleCat.of R R)).d n (n + 1)
        (cochainComplexDualXEquiv L n c) := by
  rw [ChainComplex.linearYonedaObj_d_apply]
  refine twistedChainComplex_hom_ext L fun σ ↦ ?_
  rw [ιTwistedChainComplex_cochainComplexDualXEquiv_apply, ιTwistedChainComplex_d_assoc,
    Preadditive.sum_comp]
  refine ModuleCat.hom_ext ?_
  refine (ModuleCat.hom_ofHom _).trans ?_
  rw [ModuleCat.hom_sum, cochainComplex_d_eval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Preadditive.zsmul_comp, ModuleCat.hom_zsmul, Category.assoc,
    ιTwistedChainComplex_cochainComplexDualXEquiv_apply, ModuleCat.hom_comp]
  -- By `dual_map_hom_apply`, the inverse of the first edge acts on a linear form by precomposition
  -- with the action of the edge itself on `L`, the transport of the twisted boundary.
  exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) ((dual_map_hom_apply L _ _).trans (by
    rw [IsIso.inv_inv]
    exact congrArg (· ∘ₗ _) (ModuleCat.hom_ofHom _).symm))

/-- **Cochains with values in the dual system are linear forms on twisted chains.** The singular
cochains of `X` with values in the dual `L^∨` of a local system `L` form the complex
`Hom_R(C_*(X; L), R)` of linear forms on the singular chains twisted by `L`. -/
def cochainComplexDualIso :
    L.dual.cochainComplex ≅ L.twistedCochainComplex R (ModuleCat.of R R) :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (cochainComplexDualXEquiv L n).toModuleIso) <| by
    rintro n _ rfl
    exact ModuleCat.hom_ext (LinearMap.ext fun c ↦ (cochainComplexDualXEquiv_d L n c).symm)

/-- In each degree, the isomorphism `C^*(X; L^∨) ≅ Hom_R(C_*(X; L), R)` is the degreewise
identification. -/
-- Not `@[simp]`: `ChainComplex.linearYonedaObj_X` first rewrites the type of the cochain module.
lemma cochainComplexDualIso_hom_f_apply (n : ℕ) (c : L.dual.cochainComplex.X n) :
    (cochainComplexDualIso L).hom.f n c = cochainComplexDualXEquiv L n c :=
  (rfl)

/-- In each degree, the inverse of `C^*(X; L^∨) ≅ Hom_R(C_*(X; L), R)` is the inverse of the
degreewise identification. -/
-- Not `@[simp]`: `ChainComplex.linearYonedaObj_X` first rewrites the type of the cochain module.
lemma cochainComplexDualIso_inv_f_apply (n : ℕ)
    (g : (L.twistedCochainComplex R (ModuleCat.of R R)).X n) :
    (cochainComplexDualIso L).inv.f n g = (cochainComplexDualXEquiv L n).symm g :=
  (rfl)

/-- **Cohomology with values in the dual system** is the cohomology of the complex of linear forms
on the singular chains twisted by `L`: `Hⁿ(X; L^∨) ≅ Hⁿ(Hom_R(C_*(X; L), R))`. -/
def cohomologyDualIso (n : ℕ) :
    L.dual.cohomology n ≅ L.twistedCohomology R (ModuleCat.of R R) n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (cochainComplexDualIso L)

/-- The isomorphism on cohomology is induced by the isomorphism of cochain complexes. -/
lemma cohomologyDualIso_hom (n : ℕ) :
    (cohomologyDualIso L n).hom =
      HomologicalComplex.homologyMap (cochainComplexDualIso L).hom n :=
  (rfl)

end TauCeti.LocalCoefficientSystem
