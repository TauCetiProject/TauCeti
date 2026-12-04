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

/-!
# Local cohomology commutes with flat tensor products

Let `R` be a Noetherian ring, `J` an ideal of `R`, `M` an `R`-module and `N` a flat `R`-module.
Mathlib defines the local cohomology module `H^i_J(M) = (localCohomology J i).obj M` as the colimit
over `t` of the `R`-modules `Extⁱ(R ⧸ Jᵗ, M)`. Tensoring with `N` commutes with this colimit, and on
each term `N ⊗[R] Extⁱ(R ⧸ Jᵗ, M) ≅ Extⁱ(R ⧸ Jᵗ, N ⊗[R] M)` because `R ⧸ Jᵗ` is a finite module
(`ModuleCat.tensorExtEquiv`), compatibly with the transition maps. Hence
`N ⊗[R] H^i_J(M) ≅ H^i_J(N ⊗[R] M)` (`localCohomology.tensorIso`). On the term of index `t` it is
the comparison `x ⊗ e ↦ e` followed by `m ↦ x ⊗ m` (`localCohomology.whiskerLeft_ι_tensorIso_hom`).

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

/-- `ModuleCat.tensorExtEquiv` as an isomorphism of modules, with `ModuleCat.tensorExt` as its
forward map. -/
private def tensorExtIso (X : ModuleCat.{u} R) [Module.Finite R X] :
    ModuleCat.of R (N ⊗[R] Abelian.Ext.{u} X M i) ≅
      ModuleCat.of R (Abelian.Ext.{u} X (ModuleCat.of R (N ⊗[R] M)) i) where
  hom := ModuleCat.ofHom (ModuleCat.tensorExt N X M i)
  inv := ModuleCat.ofHom (ModuleCat.tensorExtEquiv N X M i).symm.toLinearMap
  hom_inv_id := ModuleCat.hom_ext <| LinearMap.ext fun t ↦ by
    simp [← ModuleCat.tensorExtEquiv_apply]
  inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun t ↦ by
    simp [← ModuleCat.tensorExtEquiv_apply]

/-- The terms `N ⊗[R] Extⁱ(R ⧸ Jᵗ, M) ≅ Extⁱ(R ⧸ Jᵗ, N ⊗[R] M)` of the comparison, natural in
`t`. -/
private def tensorDiagramIso :
    (diagram (idealPowersDiagram J) i ⋙ (evaluation _ _).obj M) ⋙
        tensorLeft (ModuleCat.of R N) ≅
      diagram (idealPowersDiagram J) i ⋙ (evaluation _ _).obj (ModuleCat.of R (N ⊗[R] M)) :=
  NatIso.ofComponents (fun t ↦ tensorExtIso N i M (ModuleCat.of R (R ⧸ J ^ t.unop.unop)))
    fun _ ↦ ModuleCat.hom_ext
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
        (colimit.ι (diagram (idealPowersDiagram J) i) t).app (ModuleCat.of R (N ⊗[R] M)) :=
  by
  rw [tensorIso]
  exact IsColimit.comp_coconePointsIsoOfNatIso_hom _ _ (tensorDiagramIso N J i M) t

end localCohomology
