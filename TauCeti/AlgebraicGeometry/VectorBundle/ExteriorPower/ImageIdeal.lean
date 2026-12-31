/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.FittingIdeal

/-!
# Functionals on an exterior power whose image contains a Fitting ideal

Let `M` be a quasi-coherent module of finite type on a scheme `X`, and let `φ : ⋀ᵈ M ⟶ 𝒪_X` be a
morphism whose image contains the `d`-th Fitting ideal of `M`. Along any morphism `j : V ⟶ X` for
which `j^* M` is finite locally free of rank `d`, the morphism `φ` pulls back to an isomorphism
(`AlgebraicGeometry.Scheme.Modules.Hom.isIso_pullback_of_fittingIdeal_le_imageIdealSheaf`): the
Fitting ideal pulls back to the unit ideal, so the pullback of `φ` is an epimorphism of invertible
sheaves.
-/

public section

open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- Let `φ : ⋀ᵈ M ⟶ 𝒪_X` be a morphism whose image contains the `d`-th Fitting ideal of `M`, and
let `j : V ⟶ X` be a morphism along which `M` pulls back to a finite locally free sheaf of rank `d`.
Then the pullback of `φ` along `j` is an isomorphism. -/
theorem Hom.isIso_pullback_of_fittingIdeal_le_imageIdealSheaf {X V : Scheme.{u}} {M : X.Modules}
    [M.IsQuasicoherent] {d : ℕ} (φ : (exteriorPower d).obj M ⟶ 𝟙_ X.Modules)
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    (hφ : M.fittingIdeal hM d ≤ φ.imageIdealSheaf) (j : V ⟶ X)
    (hF : isFiniteLocallyFree V ((pullback j).obj M))
    (hr : ∀ v, FiniteLocallyFreeSheaf.rank ⟨_, hF⟩ v = d) :
    IsIso ((pullback j).map φ ≫ (pullbackObjUnitIso j).hom) := by
  have htop : φ.imageIdealSheaf.comap j = ⊤ := by
    rw [← top_le_iff, ← (comap_fittingIdeal_eq_top_iff M hM j hF).mpr fun v ↦ (hr v).le]
    exact IdealSheafData.comap_mono j hφ
  have : Epi ((pullback j).map φ ≫ (pullbackObjUnitIso j).hom) := by
    rwa [← Hom.imageIdealSheaf_eq_top_iff, Hom.imageIdealSheaf_pullback]
  have := isInvertible_pullback_exteriorPower_of_rank_eq M j hF hr
  exact Hom.isIso_of_epi_of_isInvertible _

end AlgebraicGeometry.Scheme.Modules
