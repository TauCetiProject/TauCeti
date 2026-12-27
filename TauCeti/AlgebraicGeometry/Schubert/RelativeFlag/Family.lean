/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.BaseChange

/-!
# Pulling back a flag bundle to a family of flags

Let `g : T ⟶ X` and let `F : T ⟶ E.flagBundle r` be a family over `g` for a quasi-coherent
sheaf `E` on `X`. Then `F` gives a section `g.flagBundleSection F w` of the flag bundle of
the pullback sheaf, where `w` witnesses that `F` lies over `g`. When `F` is a partial flag,
refining the section gives the same scheme over `T` as refining the original family
(`AlgebraicGeometry.Scheme.Hom.flagBundleSectionIso`). Its inverse takes a refinement on
the pullback to the corresponding refinement of the original family by the flag comparison
(`AlgebraicGeometry.Scheme.Hom.flagBundleSectionIso_inv_left_fst`). Projecting the section
and then comparing Grassmannians recovers each step of `F`, and forgetting steps before
or after passing to the section gives the same family over `T`. In either direction of the
isomorphism, the comparison also computes on every step and subflag of the refining flag.

## Source

Adapted from `Grassmannians.Refinement.familySection` and
`Grassmannians.Refinement.familySectionIso` in Richard Eager's unpublished Lean formalization
of Grassmannians. For the role of families in describing a fibre of a forgetful morphism,
compare Q. Jiang, *Derived Grassmannians and derived Schur functors*, arXiv:2212.10488v3,
Lemma 4.33 and Corollaries 4.34–4.35. Here the schemes are ordinary and the comparison
stops before identifying the fibre with a product of flag bundles.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

open Modules

noncomputable section

universe u

variable {X T : Scheme.{u}} (g : T ⟶ X) {E : X.Modules} [E.IsQuasicoherent]
  {n m : ℕ} {e : Fin m → Fin n} {r : Fin m → ℕ}
  (F : T ⟶ E.flagBundle r) (w : F ≫ E.flagBundleToBase r = g)

/-- The section of the flag bundle of the pullback sheaf associated to a family over `g`. -/
def flagBundleSection : T ⟶ ((Modules.pullback g).obj E).flagBundle r :=
  (g.isPullback_pullbackFlagBundleHom E r).lift (𝟙 _) F ((Category.id_comp g).trans w.symm)

@[reassoc (attr := simp)]
theorem flagBundleSection_toBase :
    g.flagBundleSection F w ≫ flagBundleToBase ((Modules.pullback g).obj E) r = 𝟙 T :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
theorem flagBundleSection_pullbackFlagBundleHom :
    g.flagBundleSection F w ≫ g.pullbackFlagBundleHom E r = F :=
  IsPullback.lift_snd _ _ _ _

/-- The projection of the section, followed by the comparison of Grassmannians, recovers
the corresponding step of the original family. -/
@[reassoc (attr := simp)]
theorem flagBundleSection_flagBundleπ_pullbackGrassmannianHom (i : Fin m) :
    g.flagBundleSection F w ≫ flagBundleπ ((Modules.pullback g).obj E) r i ≫
        g.pullbackGrassmannianHom E (r i) =
      F ≫ E.flagBundleπ r i := by
  rw [← pullbackFlagBundleHom_flagBundleπ, flagBundleSection_pullbackFlagBundleHom_assoc]

/-- Taking the section commutes with forgetting steps. -/
@[reassoc (attr := simp)]
theorem flagBundleSection_flagBundleForget {l : ℕ} {d : Fin l → Fin m} (hd : Monotone d) :
    g.flagBundleSection F w ≫ flagBundleForget ((Modules.pullback g).obj E) r hd =
      g.flagBundleSection (F ≫ E.flagBundleForget r hd)
        (by rw [Category.assoc, flagBundleForget_toBase, w]) := by
  apply (g.isPullback_pullbackFlagBundleHom E (r ∘ d)).hom_ext
  · simp
  · rw [Category.assoc, ← pullbackFlagBundleHom_flagBundleForget,
      flagBundleSection_pullbackFlagBundleHom_assoc, flagBundleSection_pullbackFlagBundleHom]

variable {q : Fin n → ℕ} (he : Monotone e) (G : T ⟶ E.flagBundle (q ∘ e))
  (hG : G ≫ E.flagBundleToBase (q ∘ e) = g)

-- Pasting the defining pullback of refinements of the section with the forgetful square
-- identifies the resulting rectangle as the pullback of the original forgetful map.
private theorem isPullback_flagBundleSection :
    IsPullback
      (pullback.fst (flagBundleForget ((Modules.pullback g).obj E) q he)
        (g.flagBundleSection G hG) ≫ g.pullbackFlagBundleHom E q)
      (pullback.snd (flagBundleForget ((Modules.pullback g).obj E) q he)
        (g.flagBundleSection G hG)) (E.flagBundleForget q he) G := by
  have H := (IsPullback.of_hasPullback (flagBundleForget ((Modules.pullback g).obj E) q he)
    (g.flagBundleSection G hG)).paste_horiz
      (g.isPullback_pullbackFlagBundleHom_flagBundleForget E q he)
  rwa [flagBundleSection_pullbackFlagBundleHom] at H

/-- The scheme of refinements of a family over `T` is isomorphic over `T` to the scheme of
refinements of its associated section. -/
def flagBundleSectionIso :
    (Over.pullback G).obj (Over.mk (E.flagBundleForget q he)) ≅
      (Over.pullback (g.flagBundleSection G hG)).obj
        (Over.mk (flagBundleForget ((Modules.pullback g).obj E) q he)) :=
  -- In `Over T`, both pullbacks have second projection as structure map.
  let H := g.isPullback_flagBundleSection he G hG
  (Over.isoMk H.isoPullback H.isoPullback_hom_snd).symm

/-- Under the inverse isomorphism, the refining flag maps via the base-change comparison. -/
@[reassoc (attr := simp)]
theorem flagBundleSectionIso_inv_left_fst :
    (g.flagBundleSectionIso he G hG).inv.left ≫ pullback.fst (E.flagBundleForget q he) G =
      pullback.fst (flagBundleForget ((Modules.pullback g).obj E) q he)
        (g.flagBundleSection G hG) ≫ g.pullbackFlagBundleHom E q := by
  simp only [flagBundleSectionIso, Iso.symm_inv, Over.isoMk_hom_left,
    IsPullback.isoPullback_hom_fst]

/-- The forward isomorphism recovers the refining flag after comparison with the original
bundle. -/
@[reassoc (attr := simp)]
theorem flagBundleSectionIso_hom_left_fst_pullbackFlagBundleHom :
    (g.flagBundleSectionIso he G hG).hom.left ≫
        pullback.fst (flagBundleForget ((Modules.pullback g).obj E) q he)
          (g.flagBundleSection G hG) ≫ g.pullbackFlagBundleHom E q =
      pullback.fst (E.flagBundleForget q he) G := by
  rw [← flagBundleSectionIso_inv_left_fst, Over.hom_left_inv_left_assoc]

/-- Projecting the refinement of the section to any step and comparing Grassmannians recovers
that step of the original refining flag. -/
@[reassoc (attr := simp)]
theorem flagBundleSectionIso_hom_left_fst_flagBundleπ_pullbackGrassmannianHom (i : Fin n) :
    (g.flagBundleSectionIso he G hG).hom.left ≫
      pullback.fst (flagBundleForget ((Modules.pullback g).obj E) q he)
        (g.flagBundleSection G hG) ≫ flagBundleπ ((Modules.pullback g).obj E) q i ≫
          g.pullbackGrassmannianHom E (q i) =
      pullback.fst (E.flagBundleForget q he) G ≫ E.flagBundleπ q i := by
  rw [← pullbackFlagBundleHom_flagBundleπ,
    flagBundleSectionIso_hom_left_fst_pullbackFlagBundleHom_assoc]

/-- Restricting the refinement of the section along any monotone index map and comparing flag
bundles recovers the same restriction of the original refining flag. -/
@[reassoc (attr := simp)]
theorem flagBundleSectionIso_hom_left_fst_flagBundleForget_pullbackFlagBundleHom
    {l : ℕ} {d : Fin l → Fin n} (hd : Monotone d) :
    (g.flagBundleSectionIso he G hG).hom.left ≫
      pullback.fst (flagBundleForget ((Modules.pullback g).obj E) q he)
        (g.flagBundleSection G hG) ≫ flagBundleForget ((Modules.pullback g).obj E) q hd ≫
          g.pullbackFlagBundleHom E (q ∘ d) =
      pullback.fst (E.flagBundleForget q he) G ≫ E.flagBundleForget q hd := by
  rw [← pullbackFlagBundleHom_flagBundleForget,
    flagBundleSectionIso_hom_left_fst_pullbackFlagBundleHom_assoc]

end

end AlgebraicGeometry.Scheme.Hom
