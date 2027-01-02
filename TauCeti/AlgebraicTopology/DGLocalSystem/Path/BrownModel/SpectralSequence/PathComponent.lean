/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.PathComponent
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.FiberHomology
public import TauCeti.AlgebraicTopology.Singular.Fibration.PathComponent

/-!
# The second page of the Serre spectral sequence over a CW base that is not path connected

Let `p : E → B` be a Serre fibration over a CW complex that is all of `B`. The identification
`E²_{n,q} ≅ Hₙ(C; H_q(F)|_C)` of `TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology`
goes through Brown's model of a CW complex `C`, built at a point `b` from Moore paths joining `b` to
the centres of all cells of `C`: it applies only to a CW complex `C` within the path component of
`b`. This file removes that restriction, one path component at a time.

Choose a basepoint `β c` in each path component `c` of `B`, and let `S_c` be the subcomplex of the
path component of `β c` (`Topology.CWComplex.pathComponentInSubcomplex`). The Serre spectral
sequence of `p` over `B` is the coproduct of its Serre spectral sequences over the `S_c`
(`TauCeti.TopCat.isColimitCofanSerreSpectralSequencePathComponent`), and over each `S_c` Brown's
model applies, so

`E²_{n,q} ≅ ⨁_c Hₙ(S_c; H_q(F)|_{S_c})`

(`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology`), with coefficients in
the local system of fibre homology `b ↦ H_q(p⁻¹(b); R)` and its path transport. This
identification is natural in maps over `B`, summand by summand
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology_hom_naturality`), since
restriction to a subcomplex commutes with maps over `B`. A singular simplex
lies in a single path component, so the homology of `B` with local coefficients is the direct sum
of the homologies of its path components
(`TauCeti.TopCat.complexBasePairTwistedHomologyIsoSigma`), and therefore

`E²_{n,q} ≅ Hₙ(B; H_q(F))`

in every column `n` and every row `q`, for every Serre fibration over a CW base, path connected or
not (`TauCeti.TopCat.nonempty_serreSpectralSequenceSecondPageX_iso_twistedHomology`).

## Main definitions

* `TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology`: over a CW base,
  `E²_{n,q}` is the direct sum over the path components `S_c` of `Hₙ(S_c; H_q(F)|_{S_c})`.

## Main results

* `TauCeti.TopCat.ι_serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology_inv`: on the summand of
  a path component, the inverse is the identification over that path component followed by the
  morphism of Serre spectral sequences from the path component to the base.
* `TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology_hom_naturality`: the
  identification is natural in maps over `B`, acting on each summand by a change of coefficients.
* `TauCeti.TopCat.nonempty_serreSpectralSequenceSecondPageX_iso_twistedHomology`: over a CW base,
  path connected or not, `E²_{n,q} ≅ Hₙ(B; H_q(F))` in every column and every row.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher, *Spectral Sequences*, Chapter 1, Theorem 1.3 and its form with local coefficients.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex Function

universe u

namespace TauCeti

namespace TopCat

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [T2Space B]
  [CWComplex (univ : Set B)] (R : Type u) [CommRing R] (β : PathComponentBasepoints B)
  {p : C(E, B)}

/-- The second page of the Serre spectral sequence of `p` over a CW base is the coproduct of its
second pages over the path components. -/
private def isColimitCofanSecondPagePathComponent (hp : serreFibrations (_root_.TopCat.ofHom p))
    (pq : ℤ × ℤ) :
    IsColimit (Cofan.mk
      (((serreSpectralSequence (univ : Set B) (_root_.TopCat.ofHom p)
          (ModuleCat.of R R)).page 3).X pq)
      fun c ↦ ((serreSpectralSequenceSubcomplexMap (ModuleCat.of R R) (_root_.TopCat.ofHom p)
        (CWComplex.pathComponentInSubcomplex univ (β.point c))).hom 3 (by lia)).f pq) :=
  isColimitMapCoconeCofanMkEquiv (SpectralSequence.pageFunctor _ _ 2 3 (by lia) ⋙
      HomologicalComplex.eval _ _ pq) _ _
    (isColimitOfPreserves _ (isColimitCofanSerreSpectralSequencePathComponent
        (ModuleCat.of R R) β hp))

/-- **The second page of the Serre spectral sequence over a CW base, path component by path
component.** Let `p : E → B` be a Serre fibration over a CW complex that is all of `B`, and `β c`
a basepoint in each path component `c` of `B`. The object at `pq` of the second page (Mathlib's
page `3`) of the Serre spectral sequence of `p`, with `pq.2 = n - 1` and
`pq.1 + pq.2 = -(q + n)`, which is the classical `E²_{n,q}`, is the direct sum over the path
components of the homology `Hₙ(S_c; H_q(F)|_{S_c})` of the subcomplex `S_c` of the path component
of `β c`, with coefficients in the local system of fibre homology `b ↦ H_q(p⁻¹(b); R)` of `p`. -/
def serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology
    (hp : serreFibrations (_root_.TopCat.ofHom p)) (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1)
    (ha : pq.1 + pq.2 = -(q + n)) :
    ((serreSpectralSequence (univ : Set B) (_root_.TopCat.ofHom p)
        (ModuleCat.of R R)).page 3).X pq ≅
      ∐ fun c : ZerothHomotopy B ↦
        TopPair.twistedHomology
          (complexBasePair (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B))
          (serreFiberLocalSystemOn (B := _root_.TopCat.of B) _ R hp q) n :=
  (isColimitCofanSecondPagePathComponent R β hp pq).coconePointUniqueUpToIso
      (coproductIsCoproduct _) ≪≫
    Sigma.mapIso fun c ↦ serreSpectralSequenceSecondPageXIsoTwistedHomology R
      (fun n (j : cell (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B) n) ↦
        (nonempty_moorePathBetween_iff.2
        ((CWComplex.mem_pathComponentInSubcomplex_I_iff _).1 j.property).joined).some)
      (CWComplex.pathComponent_subset_pathComponentInSubcomplex _ (subset_univ _)) hp n q pq hb ha

/-- On the summand of a path component `c`, the inverse of
`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology` is the identification
`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology` over the subcomplex `S_c` of
`c`, followed by the morphism `TauCeti.TopCat.serreSpectralSequenceSubcomplexMap` from the Serre
spectral sequence over `S_c` to the one over `B`. -/
@[reassoc (attr := simp)]
theorem ι_serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology_inv
    (hp : serreFibrations (_root_.TopCat.ofHom p)) (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1)
    (ha : pq.1 + pq.2 = -(q + n)) (c : ZerothHomotopy B) :
    Sigma.ι _ c ≫
        (serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology R β hp n q pq hb ha).inv =
      (serreSpectralSequenceSecondPageXIsoTwistedHomology R
        (fun n (j : cell (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B) n) ↦
          (nonempty_moorePathBetween_iff.2
          ((CWComplex.mem_pathComponentInSubcomplex_I_iff _).1 j.property).joined).some)
        (CWComplex.pathComponent_subset_pathComponentInSubcomplex _ (subset_univ _)) hp n q pq hb
        ha).inv ≫
      ((serreSpectralSequenceSubcomplexMap (ModuleCat.of R R) (_root_.TopCat.ofHom p)
        (CWComplex.pathComponentInSubcomplex univ (β.point c))).hom 3 (by lia)).f pq := by
  simp only [serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology, Iso.trans_inv,
    Sigma.ι_mapIso_inv_assoc]
  exact congrArg (_ ≫ ·)
    (IsColimit.comp_coconePointUniqueUpToIso_inv _ (coproductIsCoproduct _) ⟨c⟩)

/-- **The second page of the Serre spectral sequence over a CW base, path component by path
component, is natural in maps over the base.** Let `h : E → E''` be a map over `B` between Serre
fibrations `p` and `p''`. The identifications `E²_{n,q} ≅ ⨁_c Hₙ(S_c; H_q(F)|_{S_c})` of
`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology` carry the morphism of
Serre spectral sequences induced by `h` to the sum over the path components `c` of the changes of
coefficients along the morphisms `TauCeti.TopCat.serreFiberLocalSystemOnMap` of the local systems
of fibre homology on the subcomplexes `S_c`, which act on the fibre over each point `b` of `S_c` by
the map `H_q(p⁻¹(b); R) ⟶ H_q(p''⁻¹(b); R)` induced by `h`. -/
@[reassoc]
theorem serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology_hom_naturality {E'' : Type u}
    [TopologicalSpace E''] {p'' : C(E'', B)} (hp : serreFibrations (_root_.TopCat.ofHom p))
    (hp'' : serreFibrations (_root_.TopCat.ofHom p'')) (h : C(E, E'')) (hh : p''.comp h = p)
    (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -(q + n)) :
    ((serreSpectralSequenceMapOver (univ : Set B) (ModuleCat.of R R) (p := _root_.TopCat.ofHom p)
        (p' := _root_.TopCat.ofHom p'') (f := _root_.TopCat.ofHom h)
        (_root_.TopCat.hom_ext hh)).hom 3).f pq ≫
        (serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology R β hp'' n q pq hb ha).hom =
      (serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology R β hp n q pq hb ha).hom ≫
        Limits.Sigma.map fun c : ZerothHomotopy B ↦
          TopPair.twistedHomologyCoefficientMap
            (complexBasePair (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B))
            (serreFiberLocalSystemOnMap (B := _root_.TopCat.of B)
              (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B) R hp hp''
              (_root_.TopCat.hom_ext hh) q) n := by
  rw [← cancel_epi
      (serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology R β hp n q pq hb ha).inv,
    Iso.inv_hom_id_assoc, ← cancel_mono
      (serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology R β hp'' n q pq hb ha).inv,
    Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine Sigma.hom_ext _ _ fun c ↦ ?_
  rw [ι_serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology_inv_assoc, Sigma.ι_map_assoc,
    ι_serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology_inv]
  -- Move `h` from `B` to the subcomplex of the path component `c`, where the identification of
  -- the second page through Brown's model is natural in `h`.
  have hSS := congrArg (fun φ ↦ (φ.hom 3).f pq)
    (serreSpectralSequenceSubcomplexMap_comp_serreSpectralSequenceMapOver
      (C := univ) (p := _root_.TopCat.ofHom p) (p' := _root_.TopCat.ofHom p'')
      (f := _root_.TopCat.ofHom h) (ModuleCat.of R R) (_root_.TopCat.hom_ext hh)
      (CWComplex.pathComponentInSubcomplex univ (β.point c)))
  simp only [SpectralSequence.comp_hom, HomologicalComplex.comp_f] at hSS
  rw [hSS, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact serreSpectralSequenceSecondPageXIsoTwistedHomology_hom_naturality R _ _ hp hp'' h hh n q pq
    hb ha

/-- **The second page of the Serre spectral sequence over a CW base that need not be path
connected.** For a Serre fibration `p : E → B` over a CW complex that is all of `B`, the object
`E²_{n,q}` of the second page of its Serre spectral sequence is isomorphic to the homology
`Hₙ(B; H_q(F))` of `B` with coefficients in the local system of fibre homology of `p`, in every
column `n` and every row `q`, whether or not `B` is path connected. -/
theorem nonempty_serreSpectralSequenceSecondPageX_iso_twistedHomology
    (hp : serreFibrations (_root_.TopCat.ofHom p)) (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1)
    (ha : pq.1 + pq.2 = -(q + n)) :
    Nonempty (((serreSpectralSequence (univ : Set B) (_root_.TopCat.ofHom p)
        (ModuleCat.of R R)).page 3).X pq ≅
      (complexBasePair (univ : Set B)).twistedHomology
        (serreFiberLocalSystemOn (B := _root_.TopCat.of B) univ R hp q) n) :=
  ⟨serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology R (PathComponentBasepoints.choose B) hp
      n q pq hb ha ≪≫
    (complexBasePairTwistedHomologyIsoSigma R (PathComponentBasepoints.choose B) _ n).symm⟩

end TopCat

end TauCeti
