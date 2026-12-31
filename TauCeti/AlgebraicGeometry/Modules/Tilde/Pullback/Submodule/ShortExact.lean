/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pullback.Submodule.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Affine.Submodule.ShortExact

/-!
# Short exact sequences of quotients of `π^* M~` with prescribed kernels

Let `R` be a commutative ring, `π : Y ⟶ Spec R` a morphism of schemes and `M ⟶ M' ⟶ C` linear maps
of `R`-modules, the second one surjective. Let `Q` be the quotient of `π^* M~` whose kernel over
an affine open `U` is a given submodule `K U` of `Γ(Y, U) ⊗[R] M`
(`AlgebraicGeometry.Scheme.Hom.pullbackTildeSubmoduleData`), and let `Q'` be the quotient of
`π^* M'~` given by submodules `K' U`. If `K U` is the inverse image of `K' U`, and the kernel of
`Γ(Y, U) ⊗[R] M' → Γ(Y, U) ⊗[R] C` is the sum of `K' U` and the image of `Γ(Y, U) ⊗[R] M`, then the
maps induce a short exact sequence `0 ⟶ Q ⟶ Q' ⟶ π^* C~ ⟶ 0`
(`AlgebraicGeometry.Scheme.Hom.exists_shortExact_pullbackTildeQuotient`).

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Section 5.
-/

public section

universe u

open CategoryTheory TensorProduct

namespace AlgebraicGeometry.Scheme.Hom

variable {R : CommRingCat.{u}} {Y : Scheme.{u}} (π : Y ⟶ Spec R) {M M' C : ModuleCat.{u} R}
  (K : ∀ U : Y.affineOpens, letI := π.sectionsAlgebra U; Submodule Γ(Y, U) (Γ(Y, U) ⊗[R] M))
  (hK : ∀ ⦃U V : Y.affineOpens⦄ (h : V.val ≤ U.val),
    letI := π.sectionsAlgebra U
    letI := π.sectionsAlgebra V
    K V = Submodule.span Γ(Y, V) ((π.resₐ h).toLinearMap.rTensor M '' K U))
  (K' : ∀ U : Y.affineOpens, letI := π.sectionsAlgebra U; Submodule Γ(Y, U) (Γ(Y, U) ⊗[R] M'))
  (hK' : ∀ ⦃U V : Y.affineOpens⦄ (h : V.val ≤ U.val),
    letI := π.sectionsAlgebra U
    letI := π.sectionsAlgebra V
    K' V = Submodule.span Γ(Y, V) ((π.resₐ h).toLinearMap.rTensor M' '' K' U))
  (φ : M ⟶ M') (q : M' ⟶ C)

/-- If over an affine open `U` the submodule `K U` is the inverse image of `K' U`, then so are the
corresponding submodules of sections of `π^* M~` and `π^* M'~`. -/
private theorem submodule_eq_comap (U : Y.affineOpens)
    (hcomap : letI := π.sectionsAlgebra U; K U = (K' U).comap (φ.hom.baseChange Γ(Y, U))) :
    (π.pullbackTildeSubmoduleData M K hK).submodule U =
      ((π.pullbackTildeSubmoduleData M' K' hK').submodule U).comap
        (((Modules.pullback π).map (tilde.map φ)).appₗ U) := by
  let := π.sectionsAlgebra U
  have hU : IsAffineOpen U.val := U.property
  ext s
  obtain ⟨x, rfl⟩ := (π.pullbackTildeSectionsEquiv M hU).surjective s
  refine (π.pullbackTildeSectionsEquiv_mem_pullbackTildeSubmoduleData_iff M K hK U x).trans ?_
  rw [hcomap, Submodule.mem_comap, Submodule.mem_comap, Modules.Hom.appₗ_apply,
    π.pullbackTildeSectionsEquiv_naturality]
  exact (π.pullbackTildeSectionsEquiv_mem_pullbackTildeSubmoduleData_iff M' K' hK' U _).symm

/-- If over an affine open `U` the kernel of `q` is `K' U + φ M`, then the kernel of the pullback of
`q~` is the sum of the submodule given by `K'` and the range of the pullback of `φ~`. -/
private theorem ker_appₗ_eq_sup (U : Y.affineOpens)
    (hker : letI := π.sectionsAlgebra U; LinearMap.ker (q.hom.baseChange Γ(Y, U)) =
      K' U ⊔ LinearMap.range (φ.hom.baseChange Γ(Y, U))) :
    LinearMap.ker (((Modules.pullback π).map (tilde.map q)).appₗ U) =
      (π.pullbackTildeSubmoduleData M' K' hK').submodule U ⊔
        LinearMap.range (((Modules.pullback π).map (tilde.map φ)).appₗ U) := by
  let := π.sectionsAlgebra U
  have hU : IsAffineOpen U.val := U.property
  let e' := π.pullbackTildeSectionsEquiv M' hU
  have hrange : LinearMap.range (((Modules.pullback π).map (tilde.map φ)).appₗ U) =
      (LinearMap.range (φ.hom.baseChange Γ(Y, U))).map e'.toLinearMap := by
    rw [← LinearMap.range_comp, ← LinearEquiv.range_comp (π.pullbackTildeSectionsEquiv M hU)]
    exact congrArg LinearMap.range (LinearMap.ext fun x ↦
      (Modules.Hom.appₗ_apply _ _ _).trans (π.pullbackTildeSectionsEquiv_naturality φ hU x))
  rw [π.pullbackTildeSubmoduleData_submodule, hrange, ← Submodule.map_sup, ← hker]
  ext s
  obtain ⟨x, rfl⟩ := e'.surjective s
  rw [LinearMap.mem_ker, Modules.Hom.appₗ_apply, π.pullbackTildeSectionsEquiv_naturality,
    LinearEquiv.map_eq_zero_iff]
  exact (e'.injective.mem_set_image (s := LinearMap.ker (q.hom.baseChange Γ(Y, U)))).symm

/-- **A short exact sequence of quotients with prescribed kernels.** Let `Q` and `Q'` be the
quotients of `π^* M~` and `π^* M'~` with kernels `K U` and `K' U` over the affine opens `U`. Let
`φ : M ⟶ M'` be a linear map and `q : M' ⟶ C` a surjective one such that over every `U` the
submodule `K U` is the inverse image of `K' U` along `φ` and the kernel of `q` is `K' U + φ M`. Then
`φ` and `q` induce a short exact sequence `0 ⟶ Q ⟶ Q' ⟶ π^* C~ ⟶ 0`: its maps are the ones which
the pullbacks of `φ~` and `q~` define through the projections `π^* M~ ⟶ Q` and `π^* M'~ ⟶ Q'`. -/
theorem exists_shortExact_pullbackTildeQuotient [Epi q]
    (hcomap : ∀ U : Y.affineOpens, letI := π.sectionsAlgebra U
      K U = (K' U).comap (φ.hom.baseChange Γ(Y, U)))
    (hker : ∀ U : Y.affineOpens, letI := π.sectionsAlgebra U
      LinearMap.ker (q.hom.baseChange Γ(Y, U)) =
        K' U ⊔ LinearMap.range (φ.hom.baseChange Γ(Y, U))) :
    ∃ (a : (π.pullbackTildeSubmoduleData M K hK).quotient ⟶
        (π.pullbackTildeSubmoduleData M' K' hK').quotient)
      (b : (π.pullbackTildeSubmoduleData M' K' hK').quotient ⟶
        (Modules.pullback π).obj (tilde C))
      (h : a ≫ b = 0), (ShortComplex.mk a b h).ShortExact ∧
        (π.pullbackTildeSubmoduleData M K hK).π ≫ a =
          (Modules.pullback π).map (tilde.map φ) ≫ (π.pullbackTildeSubmoduleData M' K' hK').π ∧
        (π.pullbackTildeSubmoduleData M' K' hK').π ≫ b =
          (Modules.pullback π).map (tilde.map q) := by
  have : Epi (tilde.map q) := inferInstanceAs (Epi ((tilde.functor R).map q))
  obtain ⟨hz, hex⟩ := Modules.AffineSubmoduleData.shortExact_quotientMap
    ((Modules.pullback π).map (tilde.map q))
    (fun U ↦ π.submodule_eq_comap K hK K' hK' φ U (hcomap U))
    fun U ↦ π.ker_appₗ_eq_sup K' hK' φ q U (hker U)
  exact ⟨_, _, hz, hex, Modules.AffineSubmoduleData.π_quotientMap _,
    Modules.AffineSubmoduleData.π_desc _ _ _⟩

end AlgebraicGeometry.Scheme.Hom
