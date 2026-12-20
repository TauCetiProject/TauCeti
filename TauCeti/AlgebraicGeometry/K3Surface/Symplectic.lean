/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.K3Surface.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Stabilizer
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.BaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections

/-!
# Symplectic automorphisms of K3 surfaces

An automorphism `g` of a K3 surface `X` over a field `k` is **symplectic** when its pullback acts
as the identity on the global two-forms `H⁰(X, Ω²_{X/k})`. Since automorphisms compose as maps and
pullback reverses composition, the automorphism group acts on the left on global two-forms by
inverse pullback, and the symplectic automorphisms form its kernel, the subgroup
`symplecticAut k X`. Pullback and inverse pullback fix the same forms, so membership is the
condition `g^* σ = σ` for every global two-form `σ`.

The subgroup is defined for any scheme over a commutative ring. For a K3 surface the canonical
sheaf `Ω²_{X/k}` is trivial and `X` is proper and geometrically integral, so its global two-forms
form a one-dimensional `k`-vector space (`IsK3.finrank_globalSections_differentialForms_two`).
Consequently a single nonzero two-form `σ` (a volume form) detects symplecticity:
`g` is symplectic if and only if `g^* σ = σ` (`IsK3.mem_symplecticAut_iff_of_ne_zero`). This
condition does not depend on the choice of `σ`.

Symplecticity is invariant under extension of the base field, purely inseparable extensions
included: an automorphism `g` of a K3 surface over `k` is symplectic exactly when its base change
`g_K` to `X_K = X ×_{Spec k} Spec K` is (`IsK3.mapAut_pullback_mem_symplecticAut_iff`). More
generally, for a quasi-compact quasi-separated scheme `X` with quasi-coherent `Ω²_{X/R}` and an
automorphism `g'` of a base change `X'` along a faithfully flat ring map `R → S` lying over `g`,
`g'` is symplectic exactly when `g` is (`mem_symplecticAut_iff_of_isPullback`): base change
identifies the global two-forms on `X'` with the scalar extension of those on `X`, compatibly with
pullback.

For a line-bundle class `a` on `X`, the **symplectic polarized automorphisms**
`symplecticAutStabilizer R X a` are the symplectic automorphisms whose pullback fixes `a`: the
intersection of the stabilizer `(X ↘ Spec R).autStabilizer a` with `symplecticAut R X`. For an
ample class `[L]` on a K3 surface this is the group `SymplecticAut(X, [L])`, the subgroup of the
polarized automorphism group `Aut(X, [L])` preserving a volume form. Conjugation by an isomorphism
of schemes over `Spec R` carries symplectic automorphisms to symplectic automorphisms
(`map_symplecticAut_autMulEquivOfIso`), so an isomorphism of polarized schemes induces an
isomorphism of their symplectic polarized automorphism groups
(`symplecticAutStabilizerEquivOfIso`).

## Main declarations

* `TauCeti.AlgebraicGeometry.symplecticAut R X`: the subgroup of automorphisms of `X` over
  `Spec R` acting trivially on global two-forms;
* `TauCeti.AlgebraicGeometry.mem_symplecticAut_iff`: `g` is symplectic if and only if its
  pullback fixes every global two-form;
* `TauCeti.AlgebraicGeometry.IsK3.finrank_globalSections_differentialForms_two`: a K3 surface has
  a one-dimensional space of global two-forms;
* `TauCeti.AlgebraicGeometry.IsK3.mem_symplecticAut_iff_of_ne_zero`: on a K3 surface, `g` is
  symplectic if and only if it fixes one nonzero global two-form;
* `TauCeti.AlgebraicGeometry.mem_symplecticAut_iff_of_isPullback`: an automorphism lying over
  another along a faithfully flat base change is symplectic exactly when the other is;
* `TauCeti.AlgebraicGeometry.IsK3.mapAut_pullback_mem_symplecticAut_iff`: on a K3 surface,
  symplecticity is invariant under extension of the base field;
* `TauCeti.AlgebraicGeometry.map_symplecticAut_autMulEquivOfIso`: conjugation by an isomorphism
  over `Spec R` preserves symplecticity;
* `TauCeti.AlgebraicGeometry.symplecticAutStabilizer R X a`: the symplectic automorphisms whose
  pullback fixes the line-bundle class `a`, with `mem_symplecticAutStabilizer_iff` and, on a K3
  surface, `IsK3.mem_symplecticAutStabilizer_iff_of_ne_zero`;
* `TauCeti.AlgebraicGeometry.symplecticAutStabilizerEquivOfIso`: an isomorphism of polarized
  schemes over `Spec R` induces an isomorphism of symplectic polarized automorphism groups.

## References

* D. Huybrechts, *Lectures on K3 Surfaces*, Chapter 15, Definition 1.1 and Remark 1.3.
* S. Rizov, *Moduli stacks of polarized K3 surfaces in mixed characteristic*, §3.3, the
  definition following Remark 3.3.2.
-/

public section

open CategoryTheory AlgebraicGeometry Module

namespace TauCeti.AlgebraicGeometry

universe u

section Ring

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

/-- The **symplectic automorphisms** of a scheme `X` over `Spec R`: the automorphisms of `X` over
`Spec R` acting trivially on the global two-forms `Γ(X, Ω²_{X/R})`, the kernel of the inverse
pullback representation on global two-forms. On a K3 surface these are the automorphisms preserving
a volume form. -/
noncomputable def symplecticAut : Subgroup (Aut (Over.mk (X ↘ Spec (.of R)))) :=
  (differentialFormsRepresentation R X 2).ker

variable {R X}

/-- An automorphism is symplectic exactly when its pullback fixes every global two-form. -/
theorem mem_symplecticAut_iff {g : Aut (Over.mk (X ↘ Spec (.of R)))} :
    g ∈ symplecticAut R X ↔
      ∀ σ, differentialFormsPullback R (X := X) (Y := X) g.asIso.hom.left 2 σ = σ :=
  mem_ker_differentialFormsRepresentation_iff R X 2 g

/-- An automorphism is symplectic exactly when its inverse pullback, the action of the
representation on global two-forms, fixes every global two-form. -/
theorem mem_symplecticAut_iff_inv {g : Aut (Over.mk (X ↘ Spec (.of R)))} :
    g ∈ symplecticAut R X ↔
      ∀ σ, differentialFormsPullback R (X := X) (Y := X) g.asIso.inv.left 2 σ = σ := by
  simp only [symplecticAut, MonoidHom.mem_ker, LinearMap.ext_iff,
    differentialFormsRepresentation_apply, one_apply_eq_self]

/-- **Symplecticity is invariant under faithfully flat base change.** Let `X'` be the base change of
a quasi-compact quasi-separated scheme `X` over `Spec R` along a faithfully flat ring map `R → S`,
for instance a field extension, with projection `g : X' ⟶ X`, and suppose that `Ω²_{X/R}` is
quasi-coherent. An automorphism `a'` of `X'` over `Spec S` lying over an automorphism `a` of `X`
over `Spec R` is symplectic exactly when `a` is. -/
theorem mem_symplecticAut_iff_of_isPullback {S : Type u} [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [CompactSpace X] [QuasiSeparatedSpace X]
    [(differentialForms R (X ↘ Spec (.of R)) 2).IsQuasicoherent] {X' : Scheme.{u}}
    [X'.Over (Spec (.of S))] {g : X' ⟶ X}
    (H : IsPullback g (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {a : Aut (Over.mk (X ↘ Spec (.of R)))} {a' : Aut (Over.mk (X' ↘ Spec (.of S)))}
    (w : g ≫ a.asIso.hom.left = a'.asIso.hom.left ≫ g) :
    a' ∈ symplecticAut S X' ↔ a ∈ symplecticAut R X :=
  mem_ker_differentialFormsRepresentation_iff_of_isPullback H w

/-- Conjugation by an isomorphism `e : X ≅ X'` of schemes over `Spec R` carries the symplectic
automorphisms of `X` onto those of `X'`. -/
theorem map_symplecticAut_autMulEquivOfIso {X' : Scheme.{u}} [X'.Over (Spec (.of R))]
    (e : Over.mk (X ↘ Spec (.of R)) ≅ Over.mk (X' ↘ Spec (.of R))) :
    (symplecticAut R X).map (Aut.autMulEquivOfIso e).toMonoidHom = symplecticAut R X' :=
  map_ker_differentialFormsRepresentation_autMulEquivOfIso R 2 e

end Ring

section Polarized

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

/-- The **symplectic polarized automorphisms** of a scheme `X` over `Spec R` with a line-bundle
class `a`: the symplectic automorphisms of `X` over `Spec R` whose pullback fixes `a`, that is, the
intersection of the stabilizer `(X ↘ Spec R).autStabilizer a` with `symplecticAut R X`. Membership
records that `g^* a = a`, with no chosen isomorphism of line bundles. For an ample class `[L]` on a
K3 surface this is the group `SymplecticAut(X, [L])`. -/
noncomputable def symplecticAutStabilizer (a : LineBundleClass X) :
    Subgroup (Aut (Over.mk (X ↘ Spec (.of R)))) :=
  (X ↘ Spec (.of R)).autStabilizer a ⊓ symplecticAut R X

variable {R X}

/-- The symplectic polarized automorphisms are the intersection of the stabilizer of the class with
the symplectic automorphisms. -/
lemma symplecticAutStabilizer_def (a : LineBundleClass X) :
    symplecticAutStabilizer R X a = (X ↘ Spec (.of R)).autStabilizer a ⊓ symplecticAut R X :=
  (rfl)

/-- An automorphism is a symplectic polarized automorphism exactly when it stabilizes the class and
is symplectic. -/
@[simp]
lemma mem_symplecticAutStabilizer_iff {a : LineBundleClass X}
    {g : Aut (Over.mk (X ↘ Spec (.of R)))} :
    g ∈ symplecticAutStabilizer R X a ↔
      g ∈ (X ↘ Spec (.of R)).autStabilizer a ∧ g ∈ symplecticAut R X :=
  Subgroup.mem_inf

/-- A symplectic polarized automorphism stabilizes the class. -/
lemma symplecticAutStabilizer_le_autStabilizer (a : LineBundleClass X) :
    symplecticAutStabilizer R X a ≤ (X ↘ Spec (.of R)).autStabilizer a :=
  inf_le_left

/-- A symplectic polarized automorphism is symplectic. -/
lemma symplecticAutStabilizer_le_symplecticAut (a : LineBundleClass X) :
    symplecticAutStabilizer R X a ≤ symplecticAut R X :=
  inf_le_right

/-- Every symplectic automorphism fixes the trivial class. -/
@[simp]
lemma symplecticAutStabilizer_one : symplecticAutStabilizer R X 1 = symplecticAut R X := by
  rw [symplecticAutStabilizer_def, Scheme.Hom.autStabilizer_one, top_inf_eq]

/-- A line-bundle class and its inverse have the same symplectic polarized automorphisms. -/
@[simp]
lemma symplecticAutStabilizer_inv (a : LineBundleClass X) :
    symplecticAutStabilizer R X a⁻¹ = symplecticAutStabilizer R X a := by
  rw [symplecticAutStabilizer_def, symplecticAutStabilizer_def, Scheme.Hom.autStabilizer_inv]

/-- In a torsion-free Picard group, a line-bundle class and its nonzero integer powers have the
same symplectic polarized automorphisms. -/
lemma symplecticAutStabilizer_zpow [IsMulTorsionFree (LineBundleClass X)] (a : LineBundleClass X)
    {n : ℤ} (hn : n ≠ 0) :
    symplecticAutStabilizer R X (a ^ n) = symplecticAutStabilizer R X a := by
  rw [symplecticAutStabilizer_def, symplecticAutStabilizer_def,
    Scheme.Hom.autStabilizer_zpow _ a hn]

/-- In a torsion-free Picard group, a line-bundle class and its nonzero natural powers have the
same symplectic polarized automorphisms: an ample class and its positive multiples define the same
group. -/
lemma symplecticAutStabilizer_pow [IsMulTorsionFree (LineBundleClass X)] (a : LineBundleClass X)
    {n : ℕ} (hn : n ≠ 0) :
    symplecticAutStabilizer R X (a ^ n) = symplecticAutStabilizer R X a := by
  rw [symplecticAutStabilizer_def, symplecticAutStabilizer_def,
    Scheme.Hom.autStabilizer_pow _ a hn]

variable {X' : Scheme.{u}} [X'.Over (Spec (.of R))]

/-- Conjugation by an isomorphism `e : X ≅ X'` of schemes over `Spec R` carries the symplectic
polarized automorphisms of a class `a` on `X` onto those of every class `a'` on `X'` with
`e^* a' = a`. -/
lemma map_symplecticAutStabilizer_autMulEquivOfIso
    (e : Over.mk (X ↘ Spec (.of R)) ≅ Over.mk (X' ↘ Spec (.of R))) {a : LineBundleClass X}
    {a' : LineBundleClass X'} (ha : LineBundleClass.pullback e.hom.left a' = a) :
    (symplecticAutStabilizer R X a).map (Aut.autMulEquivOfIso e).toMonoidHom =
      symplecticAutStabilizer R X' a' := by
  rw [symplecticAutStabilizer_def, symplecticAutStabilizer_def,
    Subgroup.map_inf_eq _ _ _ (Aut.autMulEquivOfIso e).injective,
    Scheme.Hom.map_autStabilizer_autMulEquivOfIso _ e ha, map_symplecticAut_autMulEquivOfIso]

/-- An isomorphism `e` of schemes over `Spec R` with `e^* a' = a` induces, by conjugation, an
isomorphism between the symplectic polarized automorphism groups of `a` and of `a'`. -/
noncomputable def symplecticAutStabilizerEquivOfIso
    (e : Over.mk (X ↘ Spec (.of R)) ≅ Over.mk (X' ↘ Spec (.of R))) {a : LineBundleClass X}
    {a' : LineBundleClass X'} (ha : LineBundleClass.pullback e.hom.left a' = a) :
    symplecticAutStabilizer R X a ≃* symplecticAutStabilizer R X' a' :=
  ((Aut.autMulEquivOfIso e).subgroupMap _).trans
    (MulEquiv.subgroupCongr (map_symplecticAutStabilizer_autMulEquivOfIso e ha))

/-- The isomorphism `symplecticAutStabilizerEquivOfIso e ha` is conjugation by `e`. -/
@[simp]
lemma coe_symplecticAutStabilizerEquivOfIso_apply
    (e : Over.mk (X ↘ Spec (.of R)) ≅ Over.mk (X' ↘ Spec (.of R))) {a : LineBundleClass X}
    {a' : LineBundleClass X'} (ha : LineBundleClass.pullback e.hom.left a' = a)
    (g : symplecticAutStabilizer R X a) :
    (symplecticAutStabilizerEquivOfIso e ha g : Aut (Over.mk (X' ↘ Spec (.of R)))) =
      Aut.autMulEquivOfIso e g :=
  (rfl)

end Polarized

namespace IsK3

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- A K3 surface over `k` has a one-dimensional space of global two-forms: its canonical sheaf
`Ω²_{X/k}` is trivial, and a proper geometrically integral scheme has only constant global
functions. -/
theorem finrank_globalSections_differentialForms_two (hX : IsK3 k (X ↘ Spec (.of k))) :
    finrank k Γ(differentialForms k (X ↘ Spec (.of k)) 2, ⊤) = 1 := by
  have := hX.isIntegral
  have := hX.isProper
  have := hX.geometricallyIntegral
  obtain ⟨e⟩ := hX.nonempty_differentialFormsIso
  rw [← Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections,
    Scheme.Modules.finrank_cohomology_congr k e,
    ← Scheme.Modules.finrank_cohomology_congr k (SheafOfModules.freePUnitIsoUnit _),
    ← InvertibleSheaf.trivial_obj]
  exact finrank_cohomology_zero_trivial_eq_one_of_surjective k
    (X.baseRingToGlobalSections_bijective_of_geometricallyIntegral k).surjective

/-- On a K3 surface, an automorphism is symplectic if and only if its pullback fixes a single
nonzero global two-form: the global two-forms are one-dimensional and pullback is `k`-linear. -/
theorem mem_symplecticAut_iff_of_ne_zero (hX : IsK3 k (X ↘ Spec (.of k)))
    {g : Aut (Over.mk (X ↘ Spec (.of k)))} {σ : Γ(differentialForms k (X ↘ Spec (.of k)) 2, ⊤)}
    (hσ : σ ≠ 0) :
    g ∈ symplecticAut k X ↔
      differentialFormsPullback k (X := X) (Y := X) g.asIso.hom.left 2 σ = σ := by
  refine ⟨fun hg ↦ mem_symplecticAut_iff.1 hg σ, fun hgσ ↦ mem_symplecticAut_iff.2 fun τ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' σ hσ).1
    (hX.finrank_globalSections_differentialForms_two) τ
  rw [map_smul, hgσ]

open Limits in
/-- **Symplecticity is invariant under extension of the base field.** For a K3 surface `X` over
`k` and a field extension `K / k`, an automorphism `a` of `X` over `k` is symplectic exactly when
its base change `a_K`, the induced automorphism of `X_K = X ×_{Spec k} Spec K` over `K`, is
symplectic. The extension is arbitrary; it need not be algebraic or separable. -/
theorem mapAut_pullback_mem_symplecticAut_iff (hX : IsK3 k (X ↘ Spec (.of k))) (K : Type u)
    [Field K] [Algebra k K] (a : Aut (Over.mk (X ↘ Spec (.of k)))) :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).mapAut _ a ∈
        symplecticAut K
          (pullback (X ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ↔
      a ∈ symplecticAut k X := by
  have := hX.isProper
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of k))
  have := hX.smoothOfRelativeDimension
  have := isInvertible_differentialForms k (X := X) 2
  refine mem_symplecticAut_iff_of_isPullback (IsPullback.of_hasPullback _ _) ?_
  simp

/-- On a K3 surface, an automorphism is a symplectic polarized automorphism of a line-bundle class
`a` if and only if its pullback fixes `a` and a single nonzero global two-form. -/
theorem mem_symplecticAutStabilizer_iff_of_ne_zero (hX : IsK3 k (X ↘ Spec (.of k)))
    {a : LineBundleClass X} {g : Aut (Over.mk (X ↘ Spec (.of k)))}
    {σ : Γ(differentialForms k (X ↘ Spec (.of k)) 2, ⊤)} (hσ : σ ≠ 0) :
    g ∈ symplecticAutStabilizer k X a ↔
      LineBundleClass.pullback g.asIso.hom.left a = a ∧
        differentialFormsPullback k (X := X) (Y := X) g.asIso.hom.left 2 σ = σ := by
  rw [mem_symplecticAutStabilizer_iff, Scheme.Hom.mem_autStabilizer_iff,
    hX.mem_symplecticAut_iff_of_ne_zero hσ]

end IsK3

end TauCeti.AlgebraicGeometry
