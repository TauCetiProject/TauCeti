/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasiAffine
public import TauCeti.AlgebraicGeometry.LineBundle.Ample

/-!
# Descent along invariant sections of an ample line bundle

Let `p : S' ⟶ S` be a morphism of schemes and `D` a descent datum relative to `p` on a scheme
`X ⟶ S'`, with action `D.act : S' ×_S X ⟶ X`, `(s, x) ↦ s · x`, and second projection
`pr₂ : S' ×_S X ⟶ X`. A descent datum on an invertible sheaf `M` on `X`, compatible with `D`,
includes an isomorphism `φ : D.act^* M ≅ pr₂^* M`, identifying the fibre of `M` at `s · x` with
its fibre at `x`. A global section `s` of `M` is *invariant* under `φ` when `φ` carries
`D.act^* s` to `pr₂^* s`. The nonvanishing locus `X_s` of an invariant section is then stable
under `D` (`TauCeti.DescentDatum.isStable_nonvanishingLocus`): its preimages under `D.act` and
`pr₂` are the nonvanishing loci of `D.act^* s` and `pr₂^* s`, which `φ` identifies. Only the
isomorphism `φ` enters here, not its cocycle condition.

If `M` is a line bundle whose class is a positive power of an ample class on `X`, the
nonvanishing locus of each of its global sections is quasi-affine
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.isQuasiAffine_nonvanishingLocus`). Over affine
`S` and `S'` with `p` flat and surjective, schemes covered by stable quasi-affine opens descend
(`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_iSup_eq_top_of_isQuasiAffine`). Hence, if
the nonvanishing loci of invariant global sections of positive powers of an ample class cover
`X`, then `D` is effective (`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_isAmple`). This
is the local step of effective descent for schemes with a compatibly descended ample line bundle
(SGA 1, Exposé VIII, §7). There the invariant sections arise by descending the modules of global
sections of the powers of the line bundle, and the covering hypothesis is what that descent
supplies.

## Main results

* `TauCeti.DescentDatum.isStable_nonvanishingLocus`: the nonvanishing locus of an invariant global
  section of an invertible sheaf is stable under the descent datum.
* `TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_isAmple`: along a flat surjective
  morphism of affine schemes, a descent datum on a scheme covered by the nonvanishing loci of
  invariant global sections of positive powers of an ample class is effective.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §7.
* The Stacks Project, Chapter *Descent*, Section *Descent data for schemes over schemes*.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.DescentDatum

open TauCeti.AlgebraicGeometry

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'}

/-- **Invariant sections have stable nonvanishing loci.** Let `M` be an invertible sheaf on the
carrier of a descent datum `D`, with an isomorphism `φ : D.act^* M ≅ pr₂^* M` on `S' ×_S X`. If a
global section `s` of `M` is invariant, in that `φ` carries the pullback of `s` along the action
to its pullback along the second projection, then the nonvanishing locus `X_s` is stable
under `D`. -/
theorem isStable_nonvanishingLocus (D : DescentDatum p X) {M : X.left.Modules}
    [SheafOfModules.isInvertible X.left M]
    (φ : (Scheme.Modules.pullback D.act).obj M ≅
      (Scheme.Modules.pullback (pullback.snd p (X.hom ≫ p))).obj M) {s : Γ(M, ⊤)}
    (hs : φ.hom.app ⊤ (D.act.pullbackSections M ⊤ s) =
      (pullback.snd p (X.hom ≫ p)).pullbackSections M ⊤ s) :
    D.IsStable (M.nonvanishingLocus s) :=
  isStable_iff.mpr fun z ↦ by
    simpa only [Scheme.Hom.mem_preimage] using
      SetLike.ext_iff.mp (Scheme.Hom.preimage_nonvanishingLocus_eq_of_iso _ _ φ hs) z

/-- **Descent along invariant sections of an ample class.** Let `p : S' ⟶ S` be a flat surjective
morphism of affine schemes, `D` a descent datum relative to `p` on a scheme `X` over `S'`, and `a`
an ample class on `X`. Suppose that `X` is covered by the nonvanishing loci of global sections
`s i` of line bundles `L i` of classes `a ^ n i`, with `n i > 0`, each invariant under an
isomorphism `φ i : D.act^* (L i) ≅ pr₂^* (L i)`. Then `D` is effective: it is isomorphic to the
canonical descent datum on the base change of a scheme over `S`. -/
theorem exists_baseChange_hom_isIso_of_isAmple [IsAffine S] [IsAffine S'] [Flat p]
    [Surjective p] (D : DescentDatum p X) {a : LineBundleClass X.left} (ha : a.IsAmple)
    {ι : Type*} (n : ι → ℕ) (hn : ∀ i, 0 < n i) (L : ι → InvertibleSheaf X.left)
    (hL : ∀ i, LineBundleClass.mk (L i) = a ^ n i)
    (φ : ∀ i, (Scheme.Modules.pullback D.act).obj (L i).obj ≅
      (Scheme.Modules.pullback (pullback.snd p (X.hom ≫ p))).obj (L i).obj)
    (s : ∀ i, Γ((L i).obj, ⊤))
    (hs : ∀ i, (φ i).hom.app ⊤ (D.act.pullbackSections (L i).obj ⊤ (s i)) =
      (pullback.snd p (X.hom ≫ p)).pullbackSections (L i).obj ⊤ (s i))
    (hcov : ⨆ i, (L i).obj.nonvanishingLocus (s i) = ⊤) :
    ∃ (Y : Over S) (g : Hom (baseChange p Y) D), IsIso g.hom := by
  have := fun i ↦ ha.isQuasiAffine_nonvanishingLocus (hn i) (hL i) (s i)
  exact D.exists_baseChange_hom_isIso_of_iSup_eq_top_of_isQuasiAffine _ hcov
    fun i ↦ D.isStable_nonvanishingLocus (φ i) (hs i)

end TauCeti.DescentDatum
