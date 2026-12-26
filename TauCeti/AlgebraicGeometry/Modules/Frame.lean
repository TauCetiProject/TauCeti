/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Frames from bases of global sections

On an affine scheme `X`, a basis of the global sections of a quasi-coherent module `N` exhibits
`N` as the coproduct of copies of `𝒪_X`, along the morphisms `𝒪_X ⟶ N` of the basis elements
(`AlgebraicGeometry.Scheme.Modules.isColimitCofanOfBasis`). For a module `Q` on a scheme `X` over
`Spec R` whose direct image on `Spec R` is quasi-coherent, an `R`-basis of `Γ(X, Q)` is in this
sense a frame of the direct image
(`AlgebraicGeometry.Scheme.Modules.isColimitCofanPushforwardOfBasis`). The bases may be infinite.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {ι : Type*}

/-- On an affine scheme, a basis of the global sections of a quasi-coherent module `N` exhibits
`N` as the coproduct of copies of the structure sheaf. -/
def isColimitCofanOfBasis [IsAffine X] (N : X.Modules) [N.IsQuasicoherent]
    (b : Module.Basis ι Γ(X, ⊤) Γ(N, ⊤)) :
    IsColimit (Cofan.mk (f := fun _ ↦ 𝟙_ X.Modules) N fun i ↦ N.unitHomEquivTop.symm (b i)) :=
  -- Morphisms out of `N` are the linear maps out of its global sections.
  have key (K : X.Modules) (f : N ⟶ K) (i : ι) :
      K.unitHomEquivTop (N.unitHomEquivTop.symm (b i) ≫ f) =
        N.affineSectionsHomEquiv K f (b i) := by
    rw [unitHomEquivTop_comp, Equiv.apply_symm_apply, affineSectionsHomEquiv_apply]
    exact (sectionsFunctor_map_hom_apply ⊤ f (b i)).symm
  Cofan.IsColimit.mk _
    (fun s ↦ (N.affineSectionsHomEquiv s.pt).symm
      (b.constr ℕ fun i ↦ s.pt.unitHomEquivTop (s.inj i)))
    (fun s i ↦ s.pt.unitHomEquivTop.injective <| (key s.pt _ i).trans <| by
      rw [Equiv.apply_symm_apply, b.constr_basis])
    fun s m hm ↦ (Equiv.eq_symm_apply _).mpr <| b.ext fun i ↦ calc
      N.affineSectionsHomEquiv s.pt m (b i)
      _ = s.pt.unitHomEquivTop (N.unitHomEquivTop.symm (b i) ≫ m) := (key s.pt m i).symm
      _ = s.pt.unitHomEquivTop (s.inj i) := congrArg s.pt.unitHomEquivTop (hm i)
      _ = b.constr ℕ (fun i ↦ s.pt.unitHomEquivTop (s.inj i)) (b i) :=
        (b.constr_basis ℕ (fun i ↦ s.pt.unitHomEquivTop (s.inj i)) i).symm

/-- If the direct image on `Spec R` of a module `Q` on `X` is quasi-coherent, an `R`-basis of
`Γ(X, Q)` exhibits it as the coproduct of copies of the structure sheaf. This applies to every
quasi-coherent `Q` if `X` is quasi-compact and quasi-separated over `Spec R`. -/
def isColimitCofanPushforwardOfBasis {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
    (Q : X.Modules) [((pushforward (X ↘ Spec (.of R))).obj Q).IsQuasicoherent]
    (s : Module.Basis ι R Γ(Q, ⊤)) :
    IsColimit (Cofan.mk (f := fun _ ↦ 𝟙_ (Spec (.of R)).Modules)
      ((pushforward (X ↘ Spec (.of R))).obj Q)
      fun i ↦ ((pushforward (X ↘ Spec (.of R))).obj Q).unitHomEquivTop.symm (s i)) :=
  let N := (pushforward (X ↘ Spec (.of R))).obj Q
  let e := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  let j := pushforwardGlobalSectionsBaseLinearEquiv R (X ↘ Spec (.of R)) Q
  let b : Module.Basis ι Γ(Spec (.of R), ⊤) Γ(N, ⊤) :=
    (s.map j.symm).mapCoeffs e.symm fun c x ↦ by
      rw [base_smul_globalSections, baseRingToGlobalSections_Spec_apply,
        Algebra.algebraMap_self_apply]
      exact congrArg (fun a : Γ(Spec (.of R), ⊤) ↦ a • x) congr($(Scheme.ΓSpecIso_inv (.of R)) c)
  have hb (i : ι) : b i = s i := by
    rw [Module.Basis.mapCoeffs_apply, Module.Basis.map_apply]
    exact pushforwardGlobalSectionsBaseLinearEquiv_symm_apply R _ Q (s i)
  (isColimitCofanOfBasis N b).ofIsoColimit
    (eqToIso (congrArg (Cofan.mk N) (funext fun i ↦ congrArg _ (hb i))))

end AlgebraicGeometry.Scheme.Modules
