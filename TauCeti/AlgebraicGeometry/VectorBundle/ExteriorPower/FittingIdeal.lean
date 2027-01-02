/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.FiniteType
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Cokernel
import TauCeti.RingTheory.FittingIdeal.ExteriorPower
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Epimorphism

/-!
# The Fitting ideal of the determinant of a bundle map

For a map of finite locally free sheaves of equal constant rank, the cokernel of the
top exterior power map has the same zeroth Fitting ideal sheaf as the original
cokernel. The comparison uses the affine exterior power isomorphism and the Fitting ideal base
change formula. It applies over the spectrum of each local ring, where the bundles become free.
Consequently, a map of such sheaves is an isomorphism if and only if its top exterior power is
(`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isIso_exteriorPower_map_top_iff`).

## References

* The Stacks Project, Tags [0C3C](https://stacks.math.columbia.edu/tag/0C3C) and
  [0FJ9](https://stacks.math.columbia.edu/tag/0FJ9).
* Adapted from [QPainleve (Apache-2.0)][QPainleve].

[QPainleve]: https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/VectorBundle/FittingIdeal.lean
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

local notation "extPower(" X ", " n ")" =>
  (SheafOfModules.exteriorPower (Scheme.sheaf X) n : Scheme.Modules X ⥤ Scheme.Modules X)

local notation "fit₀(" M ")" =>
  Scheme.Modules.fittingIdeal M
    (fun U ↦ Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0

variable {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X} {n : ℕ}

local instance {M N : X.Modules} [M.IsFinitePresentation] [N.IsFinitePresentation]
    (f : M ⟶ N) :
    (cokernel (C := X.Modules) (extPower(X, n).map f)).IsQuasicoherent :=
  isQuasicoherent_cokernel (X := X) (extPower(X, n).map f)

local instance {M N : X.Modules} [N.IsFinitePresentation] (f : M ⟶ N) :
    (cokernel (C := X.Modules) (extPower(X, n).map f)).IsFiniteType :=
  isFiniteType_cokernel (X := X) (extPower(X, n).map f)

private theorem fittingIdeal_zero_cokernel_exteriorPower_top_of_isLocalRing
    {R : CommRingCat.{u}} [IsLocalRing R] {E F : FiniteLocallyFreeSheaf (Spec R)}
    (f : E.obj ⟶ F.obj) (hE : E.rank (IsLocalRing.closedPoint R) = n)
    (hF : F.rank (IsLocalRing.closedPoint R) = n) :
    fit₀(cokernel ((extPower((Spec R), n)).map f)) =
      fit₀(cokernel f) := by
  let Γ := moduleSpecΓFunctor (R := R)
  let ε := (tilde.adjunction (R := R)).counit
  let Λ : (Spec R).Modules ⥤ (Spec R).Modules := extPower((Spec R), n)
  let eE := @asIso _ _ _ _ E.obj.fromTildeΓ (isIso_fromTildeΓ_of_isQuasicoherent E.obj)
  let eF := @asIso _ _ _ _ F.obj.fromTildeΓ (isIso_fromTildeΓ_of_isQuasicoherent F.obj)
  let g := Γ.map f
  have hf : tilde.map g ≫ eF.hom = eE.hom ≫ f := by
    exact ε.naturality f
  let W := tildeExteriorPowerNatIso (R := R) n
  have hW : tilde.map ((ModuleCat.exteriorPower.functor R n).map g) ≫
      (W.app (Γ.obj F.obj)).hom =
      (W.app (Γ.obj E.obj)).hom ≫ Λ.map (tilde.map g) := W.hom.naturality g
  have := (E.finite_projective_moduleSpecΓ).1
  have := (F.finite_projective_moduleSpecΓ).1
  have : Module.Finite R ((ModuleCat.exteriorPower.functor R n).obj (Γ.obj F.obj)) := by
    -- The categorical exterior power is bundled from the finite exterior power module.
    exact (inferInstance : Module.Finite R (⋀[R]^n (Γ.obj F.obj)))
  have hcoker : fit₀(cokernel (tilde.map g)) = fit₀(cokernel f) :=
    fittingIdeal_cokernel_congr (f := tilde.map g) (g := f) eE eF hf 0
  -- Stack the exterior-power square `hW` on the image of the counit square `hf` under `Λ`.
  have hcokerΛ := fittingIdeal_cokernel_congr
    (f := tilde.map ((ModuleCat.exteriorPower.functor R n).map g)) (g := Λ.map f)
    (W.app (Γ.obj E.obj) ≪≫ Λ.mapIso eE) (W.app (Γ.obj F.obj) ≪≫ Λ.mapIso eF)
    (CommSq.vert_comp ⟨hW⟩ ((CommSq.mk hf).map Λ)).w 0
  rw [← hcoker, ← hcokerΛ, fittingIdeal_cokernel_tilde, fittingIdeal_cokernel_tilde]
  congr 2
  exact g.hom.fittingIdeal_coker_zero_exteriorPower_top
    ((E.finrank_moduleSpecΓ _).trans hE) ((F.finrank_moduleSpecΓ _).trans hF)

/-- The top exterior power of a morphism of finite locally free sheaves of the same
constant rank has the same zeroth cokernel Fitting ideal sheaf as the original morphism. -/
theorem fittingIdeal_zero_cokernel_exteriorPower_top (f : E.obj ⟶ F.obj)
    (hE : ∀ x, E.rank x = n) (hF : ∀ x, F.rank x = n) :
    fit₀(cokernel ((extPower(X, n)).map f)) =
      fit₀(cokernel f) := by
  suffices h : ∀ (R : Type u) [CommRing R] [IsLocalRing R] (p : Spec (.of R) ⟶ X),
      (fit₀(cokernel ((extPower(X, n)).map f))).comap p =
        (fit₀(cokernel f)).comap p from
    le_antisymm (Scheme.IdealSheafData.le_of_comap_Spec_isLocalRing fun R _ _ p ↦
      (h R p).le) (Scheme.IdealSheafData.le_of_comap_Spec_isLocalRing fun R _ _ p ↦
      (h R p).ge)
  intro R _ _ p
  let E' := (FiniteLocallyFreeSheaf.pullback p).obj E
  let F' := (FiniteLocallyFreeSheaf.pullback p).obj F
  let g : E'.obj ⟶ F'.obj :=
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p E) ≫ (pullback p).map f ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p F).symm
  have hg : (pullback p).map f ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p F).symm =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p E).symm ≫ g := by simp [g]
  let C := pullbackExteriorPowerComparison p n
  let Λ : (Spec (.of R)).Modules ⥤ (Spec (.of R)).Modules := extPower((Spec (.of R)), n)
  -- Instance search does not see the exterior powers on `X` as scheme modules under pullback.
  have := isQuasicoherent_pullback p (extPower(X, n).obj E.obj)
  have := isQuasicoherent_pullback p (extPower(X, n).obj F.obj)
  have := isFiniteType_pullback p (extPower(X, n).obj F.obj)
  have : (cokernel ((pullback p).map ((extPower(X, n)).map f))).IsQuasicoherent :=
    isQuasicoherent_cokernel _
  have : (cokernel ((pullback p).map ((extPower(X, n)).map f))).IsFiniteType :=
    isFiniteType_cokernel _
  have hC : (pullback p).map (extPower(X, n).map f) ≫ C.app F.obj =
      C.app E.obj ≫ Λ.map ((pullback p).map f) := C.naturality f
  -- Stack the pullback comparison square `hC` on the image of the transport square `hg` under `Λ`.
  have hcokerΛ := fittingIdeal_cokernel_congr (f := (pullback p).map ((extPower(X, n)).map f))
    (g := Λ.map g)
    (asIso (C.app E.obj) ≪≫ Λ.mapIso
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p E).symm))
    (asIso (C.app F.obj) ≪≫ Λ.mapIso
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p F).symm))
    (CommSq.vert_comp ⟨hC⟩ ((CommSq.mk hg).map Λ)).w 0
  have hcoker := fittingIdeal_cokernel_congr (f := (pullback p).map f) (g := g)
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p E).symm)
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p F).symm) (by simp [g]) 0
  -- The exterior power is computed by the generic sheaf functor on the same modules.
  erw [← fittingIdeal_cokernel_pullback p (extPower(X, n).map f) 0,
    ← fittingIdeal_cokernel_pullback p f 0]
  have hlocal := fittingIdeal_zero_cokernel_exteriorPower_top_of_isLocalRing g
    ((FiniteLocallyFreeSheaf.rank_pullback_apply p E _).trans (hE _))
    ((FiniteLocallyFreeSheaf.rank_pullback_apply p F _).trans (hF _))
  exact hcokerΛ.trans (hlocal.trans hcoker.symm)

/-- **A morphism of vector bundles with invertible determinant is invertible.** A morphism of finite
locally free sheaves of the same constant rank `n` is an isomorphism if and only if its `n`-th
exterior power is. -/
theorem _root_.TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isIso_exteriorPower_map_top_iff
    (f : E ⟶ F) (hE : ∀ x, E.rank x = n) (hF : ∀ x, F.rank x = n) :
    IsIso ((FiniteLocallyFreeSheaf.exteriorPower X n).map f) ↔ IsIso f := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  let Λ : X.Modules ⥤ X.Modules := extPower(X, n)
  -- On underlying modules `⋀ⁿ f` is `Λ.map f.hom`, up to transports in `X.Modules`.
  let u (G : FiniteLocallyFreeSheaf X) :
      ((FiniteLocallyFreeSheaf.exteriorPower X n).obj G).obj ≅ Λ.obj G.obj :=
    eqToIso (FiniteLocallyFreeSheaf.exteriorPower_obj_obj n G)
  have hu : (u E).hom ≫ Λ.map f.hom ≫ (u F).inv =
      ((FiniteLocallyFreeSheaf.exteriorPower X n).map f).hom :=
    (FiniteLocallyFreeSheaf.exteriorPower_map_hom n f).symm
  have : IsIso (Λ.map f.hom) := by
    rwa [← ObjectProperty.isIso_hom_iff, ← hu, isIso_comp_left_iff, isIso_comp_right_iff] at h
  have h : fit₀(cokernel (Λ.map f.hom)) = ⊤ :=
    (fittingIdeal_zero_eq_top_iff _ _).mpr (isZero_cokernel_of_epi _)
  rw [fittingIdeal_zero_cokernel_exteriorPower_top f.hom hE hF, fittingIdeal_zero_eq_top_iff] at h
  have : Epi f.hom := Preadditive.epi_of_isZero_cokernel f.hom h
  exact (ObjectProperty.isIso_hom_iff f).mp
    (Hom.isIso_of_epi_of_rank_le f.hom fun x ↦ ((hE x).trans (hF x).symm).le)

end

end AlgebraicGeometry.Scheme.Modules
