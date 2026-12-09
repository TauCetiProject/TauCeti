/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.SemifreeModel
public import TauCeti.Topology.CWComplex.Classical.Subcomplex

/-!
# Brown's model of a CW complex extends the model of a subcomplex

Let `C` be a CW complex in `B` and `E` a subcomplex of `C`. The cells of `C` split into the cells
of `E` and the cells of `C` relative to `E`, the cells of `C` not in `E`
(`Topology.RelCWComplex.Subcomplex.relCWComplex`). Brown's semi-free model of the chains on the
based path space `P_b B` over the chains `C_*(Ω_b B; R)` on the Moore loops can be chosen
compatibly with this splitting (`TauCeti.exists_semifreeModel_subcomplex_and_relSemifreeModel`):

* the cells of `E` carry a semi-free model of the chains on the paths from `b` ending in `E`, built
  from the skeleta of `E`
  (`TauCeti.exists_semifreeModel_cubicalChainModuleSupportedIn_endpoint_preimage`);
  the paths need not stay in `E`, and `E` need not contain the path component of `b`;
* the cells of `C` not in `E` are attached to it, relative to `E`
  (`TauCeti.exists_relSemifreeModel_cubicalChainModuleSupportedIn_endpoint_preimage`), which gives
  a semi-free model of the chains on the paths ending in `C` whose rows and images on the cells of
  `E` are those of the model of `E`.

So the model of `C` restricts to the model of `E` on the free submodule spanned by the cells of `E`.
This is the compatibility of Brown's construction with an inclusion of subcomplexes, along which
the model of a CW complex is assembled from those of its finite subcomplexes; neither complex needs
to contain the path component of `b`. When `C` contains it, the model of `C` is a Brown model of
`C_*(P_b B; R)` (`TauCeti.exists_semifreeModel_subcomplex_and_brownModel`).

The link between the two steps is that the bottom stage of the skeletal filtration of `C` relative
to `E` consists of the chains on the paths ending in `E`
(`TauCeti.mem_pathFromChainSkeleton_of_neg`), which the skeletal filtration of `E` exhausts
(`TauCeti.mem_iSup_pathFromChainSkeleton_iff`).

## Main results

* `TauCeti.exists_semifreeModel_subcomplex_and_relSemifreeModel`: a semi-free model of the chains
  over `E` on the cells of `E`, extended by the cells of `C` not in `E` to a semi-free model of the
  chains over `C`.
* `TauCeti.exists_semifreeModel_subcomplex_and_brownModel`: the same, when `C` contains the path
  component of `b`, with a Brown model of `C_*(P_b B; R)` as the extension.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
-/

public section

noncomputable section

open Set Topology Topology.RelCWComplex Finsupp

namespace TauCeti

variable {B : Type} [TopologicalSpace B] [T2Space B] {b : B} {H : Type*} {R : Type} [CommRing R]
  {C : Set B} [CWComplex C] (E : Subcomplex C)

/-- **Brown's model of a subcomplex extends to the ambient CW complex.** Let `C` be a CW complex in
`B` and `E` a subcomplex. Choose Moore paths `τE n j` from `b` to the centres of the cells `j` of
`E` and `τ n j` to the centres of the cells `j` of `C` not in `E`. There are

* a semi-free model `(m₀, g₀)` of the chains on the paths from `b` ending in `E`, on the cells of
  `E`, the cell `⟨n, j⟩` of index `n`: the image of `⟨n, j⟩` is a chain over the `n`-skeleton of
  `E`, congruent to the chain of the cell `TauCeti.cellPathChain τE n j` modulo the chains over
  the `(n - 1)`-skeleton of `E`, the row of `⟨n, j⟩` only involves cells of dimension `< n`, and
  `g₀` is a quasi-isomorphism onto the chains on the paths ending in `E`: relative cycles `(u, w)`
  with `w` supported on those paths are relative boundaries `(D u', g₀(u') + d w')` with `w'`
  supported on them too;
* a semi-free model `(m, g)` of the chains on the paths from `b` ending in `C`, on the cells of `E`
  together with the cells of `C` not in `E`, which extends `(m₀, g₀)`: `g` commutes with the
  differentials and is a quasi-isomorphism onto the chains on the paths ending in `C`, and the rows
  and images of the cells of `E` are those of `m₀` and `g₀`. The image of a cell `⟨n, j⟩` not in
  `E` is congruent to `TauCeti.cellPathChain τ n j` modulo the chains over `E` and the
  `(n - 1)`-skeleton of `C`, and its row only involves the cells of `E` and the cells not in `E`
  of dimension `< n`.

Neither `E` nor `C` needs to contain the path component of `b`, so this applies to an inclusion of
finite subcomplexes. When `C` contains it, the extended model is a Brown model of `C_*(P_b B; R)`
(`TauCeti.exists_semifreeModel_subcomplex_and_brownModel`). -/
theorem exists_semifreeModel_subcomplex_and_relSemifreeModel
    (τE : ∀ (n : ℕ) (j : cell (E : Set B) n), MoorePathBetween B b (map n j 0))
    (τ : ∀ (n : ℕ) (j : @cell B _ C E E.relCWComplex n),
      MoorePathBetween B b (@map B _ C E E.relCWComplex n j 0)) :
    ∃ (m₀ : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
        (cubicalChainGrading (MooreLoopSpace B b) R)
        (cubicalChainDifferential (MooreLoopSpace B b) R) (Σ n, cell (E : Set B) n)
        fun x ↦ (x.1 : ℤ))
      (g₀ : (Σ n, cell (E : Set B) n) → cubicalChainModule (MoorePathFrom B b) H R),
      (∀ x, g₀ x ∈ pathFromChainSkeleton b (E : Set B) H R x.1) ∧
      (∀ x, g₀ x - cellPathChain H R τE x.1 x.2 ∈
        pathFromChainSkeleton b (E : Set B) H R ((x.1 : ℤ) - 1)) ∧
      (∀ x, m₀.m x ∈ supported (loopChainAlgebra B b R) (loopChainAlgebra B b R) {y | y.1 < x.1}) ∧
      (∀ (u : (Σ n, cell (E : Set B) n) →₀ loopChainAlgebra B b R)
          (w : cubicalChainModule (MoorePathFrom B b) H R),
        rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
          (d := cubicalChainDifferential (MooreLoopSpace B b) R) m₀.m u = 0 →
        linearCombination (loopChainAlgebra B b R) g₀ u =
          cubicalChainModuleDifferential (MoorePathFrom B b) H R w →
        w ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' E) →
        ∃ (u' : (Σ n, cell (E : Set B) n) →₀ loopChainAlgebra B b R)
          (w' : cubicalChainModule (MoorePathFrom B b) H R),
          w' ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' E) ∧
            rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
              (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
              (d := cubicalChainDifferential (MooreLoopSpace B b) R) m₀.m u' = u ∧
            linearCombination (loopChainAlgebra B b R) g₀ u' +
              cubicalChainModuleDifferential (MoorePathFrom B b) H R w' = w) ∧
      ∃ (m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
          (cubicalChainGrading (MooreLoopSpace B b) R)
          (cubicalChainDifferential (MooreLoopSpace B b) R)
          ((Σ n, cell (E : Set B) n) ⊕ Σ n, @cell B _ C E E.relCWComplex n)
          (Sum.elim (fun x ↦ (x.1 : ℤ)) fun x ↦ (x.1 : ℤ)))
        (g : ((Σ n, cell (E : Set B) n) ⊕ Σ n, @cell B _ C E E.relCWComplex n) →
          cubicalChainModule (MoorePathFrom B b) H R),
        WellFounded (fun y x ↦ y ∈ (m.m x).support) ∧
        (∀ x, g x ∈ cubicalChainModuleGrading (MoorePathFrom B b) H R
          (-Sum.elim (fun x ↦ (x.1 : ℤ)) (fun x ↦ (x.1 : ℤ)) x)) ∧
        (∀ x, linearCombination (loopChainAlgebra B b R) g (m.m x) =
          cubicalChainModuleDifferential (MoorePathFrom B b) H R (g x)) ∧
        (∀ p, m.m (.inl p) = mapDomain Sum.inl (m₀.m p)) ∧
        (∀ p, g (.inl p) = g₀ p) ∧
        (∀ x, g (.inr x) - @cellPathChain B _ b H R _ C E E.relCWComplex τ x.1 x.2 ∈
          @pathFromChainSkeleton B _ _ b C E E.relCWComplex H R _ ((x.1 : ℤ) - 1)) ∧
        (∀ x y, .inr y ∈ (m.m (.inr x)).support → y.1 < x.1) ∧
        ∀ (u : ((Σ n, cell (E : Set B) n) ⊕ Σ n, @cell B _ C E E.relCWComplex n) →₀
            loopChainAlgebra B b R) (w : cubicalChainModule (MoorePathFrom B b) H R),
          rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
            (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
            (d := cubicalChainDifferential (MooreLoopSpace B b) R) m.m u = 0 →
          linearCombination (loopChainAlgebra B b R) g u =
            cubicalChainModuleDifferential (MoorePathFrom B b) H R w →
          w ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' C) →
          ∃ (u' : ((Σ n, cell (E : Set B) n) ⊕ Σ n, @cell B _ C E E.relCWComplex n) →₀
              loopChainAlgebra B b R) (w' : cubicalChainModule (MoorePathFrom B b) H R),
            w' ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' C) ∧
              rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
                (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
                (d := cubicalChainDifferential (MooreLoopSpace B b) R) m.m u' = u ∧
              linearCombination (loopChainAlgebra B b R) g u' +
                cubicalChainModuleDifferential (MoorePathFrom B b) H R w' = w := by
  obtain ⟨m₀, g₀, hwf, hgdeg, hgm, hgF, hgc, hms, -, hK⟩ :=
    exists_semifreeModel_cubicalChainModuleSupportedIn_endpoint_preimage (H := H) (R := R) τE
  -- The chains over the skeleta of `E` are chains on the paths ending in `E`, the stage `-1` of
  -- the filtration of `C` relative to `E`.
  have hEC (x : cubicalChainModule (MoorePathFrom B b) H R) (q : ℤ)
      (hx : x ∈ pathFromChainSkeleton b (E : Set B) H R q) :
      x ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' E) :=
    mem_iSup_pathFromChainSkeleton_iff.1 (Submodule.mem_iSup_of_mem q hx)
  -- Attach the cells of `C` not in `E`, with the structure relative to `E` as the instance.
  let _ := E.relCWComplex
  obtain ⟨m, g, hmwf, hgdeg', hg', hMm, hMg, -, hMc, hMlt, -, hKC⟩ :=
    exists_relSemifreeModel_cubicalChainModuleSupportedIn_endpoint_preimage τ m₀ hwf
      (fun x ↦ (mem_pathFromChainSkeleton_of_neg (by norm_num)).2 (hEC _ _ (hgF x)))
      hgdeg hgm fun u w hu huw hw ↦ by
        obtain ⟨u', w', hw', hu', huw'⟩ :=
          hK u w hu huw ((mem_pathFromChainSkeleton_of_neg (by norm_num)).1 hw)
        exact ⟨u', w', (mem_pathFromChainSkeleton_of_neg (by norm_num)).2 hw', hu', huw'⟩
  exact ⟨m₀, g₀, hgF, hgc, hms, hK, m, g, hmwf, hgdeg', hg', hMm, hMg, hMc, hMlt, hKC⟩

/-- **Brown's model of a CW complex extends the model of a subcomplex.** Let `C` be a CW complex in
`B` containing the path component of `b`, and `E` a subcomplex. Choose Moore paths `τE n j` from
`b` to the centres of the cells `j` of `E` and `τ n j` to the centres of the cells `j` of `C` not
in `E`. There are

* a semi-free model `(m₀, g₀)` of the chains on the paths from `b` ending in `E`, on the cells of
  `E`, the cell `⟨n, j⟩` of index `n`: the image of `⟨n, j⟩` is a chain over the `n`-skeleton of
  `E`, congruent to the chain of the cell `TauCeti.cellPathChain τE n j` modulo the chains over
  the `(n - 1)`-skeleton of `E`, the row of `⟨n, j⟩` only involves cells of dimension `< n`, and
  `g₀` is a quasi-isomorphism onto the chains on the paths ending in `E`: relative cycles `(u, w)`
  with `w` supported on those paths are relative boundaries `(D u', g₀(u') + d w')` with `w'`
  supported on them too;
* a Brown model `M` of `C_*(P_b B; R)` on the cells of `E` together with the cells of `C` not in
  `E`, which extends `(m₀, g₀)`: the rows and images of the cells of `E` are those of `m₀` and
  `g₀`. The image of a cell `⟨n, j⟩` not in `E` is congruent to `TauCeti.cellPathChain τ n j`
  modulo the chains over `E` and the `(n - 1)`-skeleton of `C`, and its row only involves the
  cells of `E` and the cells not in `E` of dimension `< n`.

This is `TauCeti.exists_semifreeModel_subcomplex_and_relSemifreeModel`, whose extended model is a
quasi-isomorphism onto all of `C_*(P_b B; R)` since every path from `b` ends in `C`. -/
theorem exists_semifreeModel_subcomplex_and_brownModel (hC : pathComponent b ⊆ C)
    (τE : ∀ (n : ℕ) (j : cell (E : Set B) n), MoorePathBetween B b (map n j 0))
    (τ : ∀ (n : ℕ) (j : @cell B _ C E E.relCWComplex n),
      MoorePathBetween B b (@map B _ C E E.relCWComplex n j 0)) :
    ∃ (m₀ : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
        (cubicalChainGrading (MooreLoopSpace B b) R)
        (cubicalChainDifferential (MooreLoopSpace B b) R) (Σ n, cell (E : Set B) n)
        fun x ↦ (x.1 : ℤ))
      (g₀ : (Σ n, cell (E : Set B) n) → cubicalChainModule (MoorePathFrom B b) H R),
      (∀ x, g₀ x ∈ pathFromChainSkeleton b (E : Set B) H R x.1) ∧
      (∀ x, g₀ x - cellPathChain H R τE x.1 x.2 ∈
        pathFromChainSkeleton b (E : Set B) H R ((x.1 : ℤ) - 1)) ∧
      (∀ x, m₀.m x ∈ supported (loopChainAlgebra B b R) (loopChainAlgebra B b R) {y | y.1 < x.1}) ∧
      (∀ (u : (Σ n, cell (E : Set B) n) →₀ loopChainAlgebra B b R)
          (w : cubicalChainModule (MoorePathFrom B b) H R),
        rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
          (d := cubicalChainDifferential (MooreLoopSpace B b) R) m₀.m u = 0 →
        linearCombination (loopChainAlgebra B b R) g₀ u =
          cubicalChainModuleDifferential (MoorePathFrom B b) H R w →
        w ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' E) →
        ∃ (u' : (Σ n, cell (E : Set B) n) →₀ loopChainAlgebra B b R)
          (w' : cubicalChainModule (MoorePathFrom B b) H R),
          w' ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' E) ∧
            rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
              (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
              (d := cubicalChainDifferential (MooreLoopSpace B b) R) m₀.m u' = u ∧
            linearCombination (loopChainAlgebra B b R) g₀ u' +
              cubicalChainModuleDifferential (MoorePathFrom B b) H R w' = w) ∧
      ∃ M : BrownModel B b H R
          ((Σ n, cell (E : Set B) n) ⊕ Σ n, @cell B _ C E E.relCWComplex n)
          (Sum.elim (fun x ↦ (x.1 : ℤ)) fun x ↦ (x.1 : ℤ)),
        (∀ p, M.cocycle.m (.inl p) = mapDomain Sum.inl (m₀.m p)) ∧
        (∀ p, M.comparison (.inl p) = g₀ p) ∧
        (∀ x, M.comparison (.inr x) - @cellPathChain B _ b H R _ C E E.relCWComplex τ x.1 x.2 ∈
          @pathFromChainSkeleton B _ _ b C E E.relCWComplex H R _ ((x.1 : ℤ) - 1)) ∧
        ∀ x y, .inr y ∈ (M.cocycle.m (.inr x)).support → y.1 < x.1 := by
  obtain ⟨m₀, g₀, hgF, hgc, hms, hK, m, g, hwf, hgdeg, hg, hMm, hMg, hMc, hMlt, hKC⟩ :=
    exists_semifreeModel_subcomplex_and_relSemifreeModel (H := H) (R := R) E τE τ
  refine ⟨m₀, g₀, hgF, hgc, hms, hK, ⟨m, hwf, g, hgdeg, hg, fun u w hu huw ↦ ?_⟩, hMm, hMg, hMc,
    hMlt⟩
  -- Every path from `b` ends in `C`, so every chain is supported on the paths ending in `C`.
  obtain ⟨u', w', -, hu', huw'⟩ := hKC u w hu huw
    (mem_iSup_pathFromChainSkeleton_iff.1 (iSup_pathFromChainSkeleton_eq_top b H R hC ▸
      Submodule.mem_top))
  exact ⟨u', w', hu', huw'⟩

end TauCeti
