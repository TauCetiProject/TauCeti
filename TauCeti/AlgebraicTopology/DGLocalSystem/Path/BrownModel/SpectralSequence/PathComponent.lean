/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.FiberHomology
public import TauCeti.AlgebraicTopology.Singular.Fibration.PathComponent
public import TauCeti.AlgebraicTopology.Singular.Twisted.Additivity.PathComponent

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
the local system of fibre homology `b ↦ H_q(p⁻¹(b); R)` and its path transport. A singular simplex
lies in a single path component, so the homology of `B` with local coefficients is the direct sum
of the homologies of its path components
(`TauCeti.TopCat.complexBasePairTwistedHomologyIsoSigma`), and therefore

`E²_{n,q} ≅ Hₙ(B; H_q(F))`

in every column `n` and every row `q`, for every Serre fibration over a CW base, path connected or
not (`TauCeti.TopCat.nonempty_serreSpectralSequenceSecondPageX_iso_twistedHomology`).

## Main definitions

* `TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology`: over a CW base,
  `E²_{n,q}` is the direct sum over the path components `S_c` of `Hₙ(S_c; H_q(F)|_{S_c})`.
* `TauCeti.TopCat.complexBasePairTwistedHomologyIsoSigma`: the homology of a CW complex with local
  coefficients is the direct sum of the homologies of its path components.

## Main results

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

namespace TauCeti

namespace TopCat

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [T2Space B]
  [CWComplex (univ : Set B)] (R : Type) [CommRing R] (β : PathComponentBasepoints B)
  {p : C(E, B)}

/-- The subcomplexes of the path components of the basepoints `β c` partition `B` into pieces
closed under joining by paths. -/
private lemma pathComponentInSubcomplex_partition :
    Pairwise (Disjoint on fun c : ZerothHomotopy B ↦
      (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B)) ∧
    (∀ x, ∃ c, x ∈ (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B)) ∧
    ∀ c x y, Joined x y → x ∈ (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B) →
      y ∈ (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B) := by
  simp only [CWComplex.coe_pathComponentInSubcomplex, pathComponentIn_univ, mem_pathComponent_iff]
  refine ⟨fun c c' hcc' ↦ Set.disjoint_left.2 fun x hx hx' ↦ hcc' ?_, fun x ↦
    ⟨ZerothHomotopy.mk x, β.joined_point_mk x⟩, fun c x y hxy hx ↦ hx.trans hxy⟩
  rw [← β.mk_point c, ← β.mk_point c', ZerothHomotopy.mk_eq_mk_iff]
  exact hx.trans (hx' : Joined (β.point c') x).symm

/-- **The homology of a CW complex with local coefficients is the direct sum over its path
components.** For a CW complex that is all of `B`, a basepoint `β c` in each path component `c`
and a local coefficient system `L` on `B`, the homology of `B` with coefficients in `L` is the
direct sum of the homologies of the subcomplexes of the path components with the restrictions of
`L`; all are read relative to their empty bases. -/
def complexBasePairTwistedHomologyIsoSigma
    (L : LocalCoefficientSystem.{0, 0, 0} R (_root_.TopCat.of B)) (n : ℕ) :
    (complexBasePair (univ : Set B)).twistedHomology
        ((LocalCoefficientSystem.pullback ⟨Subtype.val, continuous_subtypeVal⟩).obj L) n ≅
      ∐ fun c : ZerothHomotopy B ↦
        TopPair.twistedHomology
          (complexBasePair (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B))
          ((LocalCoefficientSystem.pullback ⟨Subtype.val, continuous_subtypeVal⟩).obj L) n :=
  (asIso ((complexBasePair (univ : Set B)).twistedHomologyπ _ n)).symm ≪≫
    @asIso _ _ _ _ (LocalCoefficientSystem.twistedHomologyMap
      (_root_.TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C((univ : Set B), B))) L n)
      ((Homeomorph.Set.univ B).isWeakHomotopyEquivalence.isIso_twistedHomologyMap L n) ≪≫
    (LocalCoefficientSystem.isColimitCofanTwistedHomologyOfJoined _
      (pathComponentInSubcomplex_partition β).1 (pathComponentInSubcomplex_partition β).2.1
      (pathComponentInSubcomplex_partition β).2.2 L n).coconePointUniqueUpToIso
      (coproductIsCoproduct _) ≪≫
    Sigma.mapIso fun c ↦ @asIso _ _ _ _
      (TopPair.twistedHomologyπ
        (complexBasePair (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B))
        ((LocalCoefficientSystem.pullback ⟨Subtype.val, continuous_subtypeVal⟩).obj L) n)
      (TopPair.isIso_twistedHomologyπ_of_isEmpty _ _ n)

/-- The second page of the Serre spectral sequence of `p` over a CW base is the coproduct of its
second pages over the path components. -/
private def isColimitCofanSecondPagePathComponent (hp : serreFibrations (_root_.TopCat.ofHom p))
    (pq : ℤ × ℤ) :
    IsColimit (Cofan.mk
      (((serreSpectralSequence (univ : Set B) (_root_.TopCat.ofHom p) R).page 3).X pq)
      fun c ↦ ((serreSpectralSequenceSubcomplexMap R (_root_.TopCat.ofHom p)
        (CWComplex.pathComponentInSubcomplex univ (β.point c))).hom 3 (by lia)).f pq) :=
  isColimitMapCoconeCofanMkEquiv (SpectralSequence.pageFunctor _ _ 2 3 (by lia) ⋙
      HomologicalComplex.eval _ _ pq) _ _
    (isColimitOfPreserves _ (isColimitCofanSerreSpectralSequencePathComponent R β hp))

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
    ((serreSpectralSequence (univ : Set B) (_root_.TopCat.ofHom p) R).page 3).X pq ≅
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

/-- **The second page of the Serre spectral sequence over a CW base that need not be path
connected.** For a Serre fibration `p : E → B` over a CW complex that is all of `B`, the object
`E²_{n,q}` of the second page of its Serre spectral sequence is isomorphic to the homology
`Hₙ(B; H_q(F))` of `B` with coefficients in the local system of fibre homology of `p`, in every
column `n` and every row `q`, whether or not `B` is path connected. -/
theorem nonempty_serreSpectralSequenceSecondPageX_iso_twistedHomology
    (hp : serreFibrations (_root_.TopCat.ofHom p)) (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1)
    (ha : pq.1 + pq.2 = -(q + n)) :
    Nonempty (((serreSpectralSequence (univ : Set B) (_root_.TopCat.ofHom p) R).page 3).X pq ≅
      (complexBasePair (univ : Set B)).twistedHomology
        (serreFiberLocalSystemOn (B := _root_.TopCat.of B) univ R hp q) n) :=
  ⟨serreSpectralSequenceSecondPageXIsoSigmaTwistedHomology R (PathComponentBasepoints.choose B) hp
      n q pq hb ha ≪≫
    (complexBasePairTwistedHomologyIsoSigma R (PathComponentBasepoints.choose B) _ n).symm⟩

end TopCat

end TauCeti
