/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cover.Directed
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Comap
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.HopfIdeal
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-!
# Sections of the relative Grassmannian defined by quotients

A surjection `p : E ⟶ Q` from a quasi-coherent sheaf onto a finite locally free sheaf of
constant rank `k` defines a section of the relative Grassmannian `G(k, E)`. The construction
uses the closed immersion `G(k, Q) ⟶ G(k, E)` induced by `p` and the fact that
`G(k, Q) ⟶ X` is an isomorphism. On every affine open, the section classifies the kernel
of the map on sections of `p`.

The section factors through the relative Hopf-ideal locus precisely when its affine kernels,
transported to the coordinate Hopf algebras, satisfy the Hopf-ideal equations. In that case the
factorization exists uniquely. This gives classifying sections for Hopf-compatible quotients
over arbitrary base schemes.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianSection`: the classifying section.
* `AlgebraicGeometry.Scheme.Modules.Hom.fromSpec_grassmannianSection`: its affine formula.
* `AlgebraicGeometry.Scheme.Modules.Hom.grassmannianSection_eq_iff`: equality is equality of
  affine kernels.
* `AlgebraicGeometry.Scheme.Modules.Hom.existsUnique_grassmannianHopfSection`: unique
  factorization through the Hopf-ideal locus for Hopf-compatible quotients.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7.
* The Stacks Project, Tag 089R, for the quotient convention for Grassmannians.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} (Q : FiniteLocallyFreeSheaf X) {k : ℕ}

/-- The Grassmannian of full-rank quotients of a vector bundle is the base scheme. -/
theorem isIso_grassmannianToBase_of_rank_eq (hk : ∀ x, Q.rank x = k) :
    IsIso (Scheme.Modules.grassmannianToBase Q.obj k) :=
  Scheme.Modules.isIso_grassmannianToBase_of_rankAtStalk_eq
    (fun U ↦ ((Q.obj.isFiniteLocallyFree_iff_forall_isAffineOpen).1
      Q.property U U.property).2)
    ((Q.forall_rankAtStalk_sections_iff (P := (· = k))).2 hk)

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace AlgebraicGeometry.Scheme.Modules.Hom

open TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} {E : X.Modules} [E.IsQuasicoherent]
  {Q : FiniteLocallyFreeSheaf X} (p : E ⟶ Q.obj) [Epi p] {k : ℕ}
  (hk : ∀ x, Q.rank x = k)

/-- The section of the relative quotient Grassmannian defined by a finite locally free
quotient of constant rank `k`. -/
def grassmannianSection : X ⟶ grassmannian E k :=
  haveI := Q.isIso_grassmannianToBase_of_rank_eq hk
  inv (grassmannianToBase Q.obj k) ≫ p.grassmannianComap k

/-- The classifying morphism of a quotient is a section over the base. -/
@[reassoc (attr := simp)]
theorem grassmannianSection_toBase :
    p.grassmannianSection hk ≫ grassmannianToBase E k = 𝟙 X := by
  have := Q.isIso_grassmannianToBase_of_rank_eq hk
  simp [grassmannianSection]

/-- The section defined by a quotient is a closed immersion into the relative Grassmannian. -/
instance isClosedImmersion_grassmannianSection :
    IsClosedImmersion (p.grassmannianSection hk) := by
  have := Q.isIso_grassmannianToBase_of_rank_eq hk
  rw [grassmannianSection]
  infer_instance

/-- The quotient on sections over an affine open, as a point of the quotient Grassmannian. -/
def grassmannianQuotientPoint (U : X.affineOpens) : G(k, Γ(E, U); Γ(X, U)) :=
  haveI := ((Q.obj.isFiniteLocallyFree_iff_forall_isAffineOpen).1
    Q.property U U.property).1
  haveI := ((Q.obj.isFiniteLocallyFree_iff_forall_isAffineOpen).1
    Q.property U U.property).2
  ofSurjective (p.appₗ U) (p.appₗ_surjective_of_epi_of_isAffineOpen U U.property)
    (fun q ↦ (Q.rankAtStalk_sections U.property q).trans (hk _))

/-- The point associated with the quotient on an affine open has the expected kernel. -/
@[simp]
theorem toSubmodule_grassmannianQuotientPoint (U : X.affineOpens) :
    (p.grassmannianQuotientPoint hk U).toSubmodule = LinearMap.ker (p.appₗ U) := by
  simp [grassmannianQuotientPoint]

/-- On each affine open, the classifying section is the point defined by the quotient on
sections. The scalar extension to the coordinate ring itself supplies the tensor-product
convention used by the affine Grassmannian's functor of points. -/
@[reassoc (attr := simp)]
theorem fromSpec_grassmannianSection (U : X.affineOpens) :
    U.property.fromSpec ≫ p.grassmannianSection hk =
      toSchemeHom ((p.grassmannianQuotientPoint hk U).baseChange Γ(X, U)) ≫
        grassmannianι E k U := by
  have := Q.isIso_grassmannianToBase_of_rank_eq hk
  have := ((Q.obj.isFiniteLocallyFree_iff_forall_isAffineOpen).1
    Q.property U U.property).1
  have := ((Q.obj.isFiniteLocallyFree_iff_forall_isAffineOpen).1
    Q.property U U.property).2
  let N : G(k, Γ(Q.obj, U); Γ(X, U)) :=
    ofSurjective LinearMap.id Function.surjective_id
      (fun q ↦ (Q.rankAtStalk_sections U.property q).trans (hk _))
  have hs : toSchemeHom (N.baseChange Γ(X, U)) ≫ grassmannianι Q.obj k U =
      U.property.fromSpec ≫ inv (grassmannianToBase Q.obj k) := by
    apply (cancel_mono (grassmannianToBase Q.obj k)).1
    simp [grassmannianι_toBase]
  rw [grassmannianSection, ← Category.assoc, ← hs, Category.assoc,
    grassmannianι_grassmannianComap, ← Category.assoc, toSchemeHom_comp_grassmannianComap]
  apply congrArg (fun N ↦ toSchemeHom N ≫ grassmannianι E k U)
  ext : 1
  simp only [toSubmodule_comap, toSubmodule_baseChange, N, toSubmodule_ofSurjective,
    LinearMap.ker_id, Submodule.baseChange_bot, Submodule.comap_bot,
    toSubmodule_grassmannianQuotientPoint]
  exact (LinearMap.ker_baseChange_of_surjective Γ(X, U) (p.appₗ U)
    (p.appₗ_surjective_of_epi_of_isAffineOpen U U.property))

/-- Two finite locally free quotients define the same section exactly when their kernels
agree on affine opens. In particular, the classifying section depends only on the quotient
up to isomorphism compatible with its projection. -/
@[simp]
theorem grassmannianSection_eq_iff {Q' : FiniteLocallyFreeSheaf X} (p' : E ⟶ Q'.obj)
    [Epi p'] (hk' : ∀ x, Q'.rank x = k) :
    p.grassmannianSection hk = p'.grassmannianSection hk' ↔
      ∀ U : X.affineOpens, LinearMap.ker (p.appₗ U) = LinearMap.ker (p'.appₗ U) := by
  constructor
  · intro h U
    have hpt := congrArg (U.property.fromSpec ≫ ·) h
    rw [fromSpec_grassmannianSection, fromSpec_grassmannianSection] at hpt
    have he := toSchemeHom_injective ((cancel_mono (grassmannianι E k U)).1 hpt)
    have hlid := congrArg (TensorProduct.lid Γ(X, U) Γ(E, U)).grassmannianCongr he
    simpa only [grassmannianCongr_lid_baseChange, Module.Grassmannian.ext_iff,
      toSubmodule_grassmannianQuotientPoint] using hlid
  · intro h
    refine Scheme.hom_ext_of_fromSpec fun U ↦ ?_
    rw [fromSpec_grassmannianSection, fromSpec_grassmannianSection]
    have he : p.grassmannianQuotientPoint hk U = p'.grassmannianQuotientPoint hk' U := by
      ext : 1
      simpa only [toSubmodule_grassmannianQuotientPoint] using h U
    rw [he]

/-- Precomposing a quotient with a surjection corresponds to the closed immersion of
relative Grassmannians induced by that surjection. -/
@[reassoc (attr := simp)]
theorem grassmannianSection_comp {E' : X.Modules} [E'.IsQuasicoherent] (q : E' ⟶ E)
    [Epi q] :
    p.grassmannianSection hk ≫ q.grassmannianComap k = (q ≫ p).grassmannianSection hk := by
  simp [grassmannianSection]

/-- Changing the target of the quotient by a compatible isomorphism does not change its
classifying section. -/
@[simp]
theorem grassmannianSection_comp_iso {Q' : FiniteLocallyFreeSheaf X}
    (e : Q.obj ≅ Q'.obj) (hk' : ∀ x, Q'.rank x = k) :
    (p ≫ e.hom).grassmannianSection hk' = p.grassmannianSection hk := by
  apply (grassmannianSection_eq_iff _ _ _ _).2
  intro U
  rw [appₗ_comp]
  apply LinearMap.ker_comp_of_ker_eq_bot
  apply LinearMap.ker_eq_bot.2
  exact Function.LeftInverse.injective (g := e.inv.app U)
    (fun s ↦ by
      rw [appₗ_apply]
      exact e.modules_hom_inv_id_app_apply U s)

section HopfIdeal

variable (H : X.affineOpens → Type u) [∀ U, Ring (H U)]
  [∀ U, HopfAlgebra Γ(X, U.val) (H U)]
  (e : ∀ U : X.affineOpens, Γ(E, U.val) ≃ₗ[Γ(X, U.val)] H U)
  (φ : ∀ {U V : X.affineOpens} (h : V.val ≤ U.val),
    letI := restrictionAlgebra h
    Γ(X, V.val) ⊗[Γ(X, U.val)] H U ≃ₐc[Γ(X, V.val)] H V)
  (hφ : ∀ {U V : X.affineOpens} (h : V.val ≤ U.val) (s : Γ(E, U.val)),
    letI := restrictionAlgebra h
    φ h (1 ⊗ₜ e U s) = e V (E.presheaf.map (homOfLE h).op s))

/-- The section defined by a quotient factors through the relative Hopf-ideal locus exactly
when its kernels satisfy the Hopf-ideal equations on every affine open. The tensor product over
the coordinate ring itself implements the affine functor-of-points convention. -/
theorem grassmannianHopfIdealLocus_le_ker_grassmannianSection_iff :
    grassmannianHopfIdealLocus E k H e φ hφ ≤ (p.grassmannianSection hk).ker ↔
      ∀ U : X.affineOpens,
        (((e U).baseChange Γ(X, U) Γ(X, U) _ _).grassmannianCongr
          ((p.grassmannianQuotientPoint hk U).baseChange Γ(X, U))).hopfIdealLocus = ⊥ := by
  have hlocal (U : X.affineOpens) :
      grassmannianHopfIdealLocus E k H e φ hφ ≤
          (U.property.fromSpec ≫ p.grassmannianSection hk).ker ↔
        (((e U).baseChange Γ(X, U) Γ(X, U) _ _).grassmannianCongr
          ((p.grassmannianQuotientPoint hk U).baseChange Γ(X, U))).hopfIdealLocus = ⊥ := by
    rw [fromSpec_grassmannianSection,
      grassmannianHopfIdealLocus_le_ker_toSchemeHom_comp_iff, hopfIdealLocus_eq_bot_iff,
      LinearEquiv.toSubmodule_grassmannianCongr_apply]
  constructor
  · intro h U
    exact (hlocal U).1 (h.trans (Scheme.Hom.le_ker_comp _ _))
  · intro h
    apply ((p.grassmannianSection hk).le_ker_iff_of_openCover _ X.directedAffineCover).2
    intro i
    let U : X.affineOpens := i
    have hU : grassmannianHopfIdealLocus E k H e φ hφ ≤
        (U.val.ι ≫ p.grassmannianSection hk).ker := by
      rw [← U.property.isoSpec_hom_fromSpec, Category.assoc]
      exact ((hlocal U).2 (h U)).trans (Scheme.Hom.le_ker_comp _ _)
    -- The directed cover's component is the inclusion of the corresponding affine open.
    exact Scheme.directedAffineCover_f X i ▸ hU

/-- A finite locally free quotient satisfying the affine Hopf-ideal equations has a unique
classifying section into the relative Hopf-ideal locus, with its prescribed map to the
Grassmannian. -/
theorem existsUnique_grassmannianHopfSection
    (h : ∀ U : X.affineOpens,
      (((e U).baseChange Γ(X, U) Γ(X, U) _ _).grassmannianCongr
        ((p.grassmannianQuotientPoint hk U).baseChange Γ(X, U))).hopfIdealLocus = ⊥) :
    ∃! s : X ⟶ (grassmannianHopfIdealLocus E k H e φ hφ).subscheme,
      s ≫ (grassmannianHopfIdealLocus E k H e φ hφ).subschemeι = p.grassmannianSection hk := by
  have hker : (grassmannianHopfIdealLocus E k H e φ hφ).subschemeι.ker ≤
      (p.grassmannianSection hk).ker := by
    rw [IdealSheafData.ker_subschemeι]
    exact (grassmannianHopfIdealLocus_le_ker_grassmannianSection_iff p hk H e φ hφ).2 h
  exact ⟨IsClosedImmersion.lift _ _ hker, IsClosedImmersion.lift_fac _ _ hker,
    fun s hs ↦ (cancel_mono _).1 (hs.trans (IsClosedImmersion.lift_fac _ _ hker).symm)⟩

end HopfIdeal

end AlgebraicGeometry.Scheme.Modules.Hom
