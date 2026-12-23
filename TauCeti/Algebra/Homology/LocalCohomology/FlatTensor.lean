/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Category.ModuleCat.Ext.FlatTensor
import TauCeti.Algebra.Homology.LocalCohomology.Basic

/-!
# Local cohomology commutes with flat tensor products

Let `R` be a Noetherian ring, `J` an ideal of `R`, `M` an `R`-module and `N` a flat `R`-module.
Mathlib defines the local cohomology module `H^i_J(M) = (localCohomology J i).obj M` as the colimit
over `t` of the `R`-modules `Extⁱ(R ⧸ Jᵗ, M)`. Tensoring with `N` commutes with this colimit, and on
each term `N ⊗[R] Extⁱ(R ⧸ Jᵗ, M) ≅ Extⁱ(R ⧸ Jᵗ, N ⊗[R] M)` because `R ⧸ Jᵗ` is a finite module
(`ModuleCat.tensorExtEquiv`), compatibly with the transition maps. Hence
`N ⊗[R] H^i_J(M) ≅ H^i_J(N ⊗[R] M)` (`localCohomology.tensorIso`). On the term of index `t` it is
the comparison `x ⊗ e ↦ e` followed by `m ↦ x ⊗ m` (`localCohomology.whiskerLeft_ι_tensorIso_hom`).
It is natural in the flat module: for an `R`-linear map `g : N → N'` of flat modules, the maps
`N ⊗[R] H^i_J(M) → N' ⊗[R] H^i_J(M)` and `H^i_J(N ⊗[R] M) → H^i_J(N' ⊗[R] M)` induced by `g`
correspond (`localCohomology.tensorIso_hom_naturality`).

For a flat ring map `R → S`, applied to `N = S`, this computes `S ⊗[R] H^i_J(M)` as the local
cohomology over `R` of the `R`-module `S ⊗[R] M`. For instance, for a Noetherian local ring `A`
with maximal ideal `𝔪` and its `𝔪`-adic completion `Â`, the local cohomology over `A` of the
`A`-module `Â` is `Â ⊗[A] H^i_𝔪(A)`, so it is killed by every element of `A` that kills
`H^i_𝔪(A)`.

## References

* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8, Cambridge
  University Press (1986), Theorem 7.11, for the flat base change of `Ext`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

universe u

namespace localCohomology

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (N : Type u) [AddCommGroup N]
  [Module R N] [Module.Flat R N] (J : Ideal R) (i : ℕ) (M : ModuleCat.{u} R)

/-- The terms `N ⊗[R] Extⁱ(R ⧸ Jᵗ, M) ≅ Extⁱ(R ⧸ Jᵗ, N ⊗[R] M)` of the comparison, natural in
`t`. -/
private def tensorDiagramIso :
    (diagram (idealPowersDiagram J) i ⋙ (evaluation _ _).obj M) ⋙
        tensorLeft (ModuleCat.of R N) ≅
      diagram (idealPowersDiagram J) i ⋙ (evaluation _ _).obj (ModuleCat.of R (N ⊗[R] M)) :=
  NatIso.ofComponents
    (fun t ↦ (ModuleCat.tensorExtEquiv N (ModuleCat.of R (R ⧸ J ^ t.unop.unop)) M i).toModuleIso)
    fun _ ↦ by
      simp only [Functor.comp_map, evaluation_obj_map, Abelian.linearExtFunctor_map_app,
        curriedTensor_obj_map, LinearEquiv.toModuleIso_hom, ModuleCat.tensorExtEquiv_toLinearMap]
      -- The objects of the diagram are the groups `Extⁱ(R ⧸ Jᵗ, M)` only after unfolding
      -- `linearExtFunctor` and `evaluation`, so the goal is not type correct at the transparency
      -- of `rw` and `simp`, and `ModuleCat.hom_comp` and `ModuleCat.hom_whiskerLeft` do not
      -- rewrite it. Up to this unfolding, `N ◁ f` is `ofHom (f.hom.lTensor N)`
      -- (`ModuleCat.hom_whiskerLeft`), and the square is
      -- `ModuleCat.precompOfLinear_comp_tensorExt`.
      exact ModuleCat.hom_ext
        (ModuleCat.precompOfLinear_comp_tensorExt N (Abelian.Ext.mk₀ _) (zero_add i)).symm

/-- **Local cohomology commutes with flat tensor products.** For a flat module `N` over a
Noetherian ring `R`, `N ⊗[R] H^i_J(M) ≅ H^i_J(N ⊗[R] M)`. On each term `Extⁱ(R ⧸ Jᵗ, M)` of the
colimit defining `H^i_J(M)`, it sends `x ⊗ e` to `e` followed by `m ↦ x ⊗ m`
(`localCohomology.whiskerLeft_ι_tensorIso_hom`). -/
def tensorIso :
    ModuleCat.of R (N ⊗[R] (localCohomology J i).obj M) ≅
      (localCohomology J i).obj (ModuleCat.of R (N ⊗[R] M)) :=
  IsColimit.coconePointsIsoOfNatIso
    (isColimitOfPreserves (tensorLeft (ModuleCat.of R N))
      (isColimitOfPreserves ((evaluation _ _).obj M) (colimit.isColimit _)))
    (isColimitOfPreserves ((evaluation _ _).obj (ModuleCat.of R (N ⊗[R] M)))
      (colimit.isColimit _))
    (tensorDiagramIso N J i M)

/-- On the term `Extⁱ(R ⧸ Jᵗ, M)` of the colimit defining `H^i_J(M)`, the isomorphism
`N ⊗[R] H^i_J(M) ≅ H^i_J(N ⊗[R] M)` is the comparison map `ModuleCat.tensorExt`, sending `x ⊗ e`
to `e` followed by `m ↦ x ⊗ m`. -/
@[reassoc]
theorem whiskerLeft_ι_tensorIso_hom (t : ℕᵒᵖᵒᵖ) :
    ModuleCat.of R N ◁ (colimit.ι (diagram (idealPowersDiagram J) i) t).app M ≫
        (tensorIso N J i M).hom =
      ModuleCat.ofHom (ModuleCat.tensorExt N _ M i) ≫
        (colimit.ι (diagram (idealPowersDiagram J) i) t).app (ModuleCat.of R (N ⊗[R] M)) := by
  -- The legs of the cocones and the components of `tensorDiagramIso` have the stated sources and
  -- targets only after unfolding `mapCocone` and the diagram, so the goals are not type correct
  -- at the transparency of `rw` and `simp`. The leg of index `t` is handled by
  -- `IsColimit.comp_coconePointsIsoOfNatIso_hom`, and the component is identified with
  -- `ModuleCat.tensorExt` through `NatIso.ofComponents_hom_app`, `LinearEquiv.toModuleIso_hom` and
  -- `ModuleCat.tensorExtEquiv_toLinearMap`.
  rw [tensorIso]
  refine (IsColimit.comp_coconePointsIsoOfNatIso_hom _ _ (tensorDiagramIso N J i M) t).trans ?_
  exact congrArg (· ≫ _) <| (NatIso.ofComponents_hom_app _ _ t).trans <|
    (LinearEquiv.toModuleIso_hom _).trans <|
      congrArg ModuleCat.ofHom ModuleCat.tensorExtEquiv_toLinearMap

open scoped TensorProduct in
/-- `localCohomology.tensorIso` is natural in the flat module: for an `R`-linear map `g : N → N'`
of flat modules, `g ⊗ H^i_J(M)` corresponds to `H^i_J(g ⊗ M)`. -/
@[reassoc]
theorem tensorIso_hom_naturality {N' : Type u} [AddCommGroup N'] [Module R N'] [Module.Flat R N']
    (g : N →ₗ[R] N') :
    ModuleCat.ofHom (g.rTensor _) ≫ (tensorIso N' J i M).hom =
      (tensorIso N J i M).hom ≫ (localCohomology J i).map (ModuleCat.ofHom (g.rTensor M)) := by
  ext n h
  obtain ⟨t, e, rfl⟩ := exists_ι_app_eq J i M h
  -- On the term of index `t`, both sides send `n ⊗ e` to the class of `e` followed by
  -- `m ↦ g n ⊗ m`.
  let ι := colimit.ι (diagram (idealPowersDiagram J) i) t
  have h₁ : (tensorIso N J i M).hom (n ⊗ₜ ι.app M e) =
      ι.app (ModuleCat.of R (N ⊗[R] M)) (ModuleCat.tensorExt N _ M i (n ⊗ₜ e)) :=
    ConcreteCategory.congr_hom (whiskerLeft_ι_tensorIso_hom N J i M t) (n ⊗ₜ e)
  have h₂ : (tensorIso N' J i M).hom (g n ⊗ₜ ι.app M e) =
      ι.app (ModuleCat.of R (N' ⊗[R] M)) (ModuleCat.tensorExt N' _ M i (g n ⊗ₜ e)) :=
    ConcreteCategory.congr_hom (whiskerLeft_ι_tensorIso_hom N' J i M t) (g n ⊗ₜ e)
  have h₃ := ConcreteCategory.congr_hom (ι.naturality (ModuleCat.ofHom (g.rTensor M)))
    (ModuleCat.tensorExt N _ M i (n ⊗ₜ e))
  have key : (ModuleCat.tensorExt N _ M i (n ⊗ₜ e)).comp
      (Abelian.Ext.mk₀ (ModuleCat.ofHom (g.rTensor M))) (add_zero i) =
        ModuleCat.tensorExt N' _ M i (g n ⊗ₜ e) := by
    rw [ModuleCat.tensorExt_tmul, ModuleCat.tensorExt_tmul,
      Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀]
    -- both maps `M ⟶ N' ⊗[R] M` send `m` to `g n ⊗ m`
    rfl
  -- The terms are compared up to unfolding `localCohomology` to the colimit defining it, so the
  -- equalities are chained by `trans` rather than rewritten.
  exact h₂.trans ((congrArg (ι.app _) key.symm).trans (h₃.trans (congrArg _ h₁.symm)))

end localCohomology
