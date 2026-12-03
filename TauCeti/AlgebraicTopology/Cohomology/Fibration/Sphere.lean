/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.CellFiber
public import TauCeti.AlgebraicTopology.Singular.Fibration.Cohomology
public import TauCeti.AlgebraicTopology.Singular.Fibration.Sphere.Basic

/-!
# The cohomological Serre spectral sequence of a fibration over a sphere

Let `p : E ⟶ Sⁿ` be a map to the unit sphere of `EuclideanSpace ℝ ι`, `n ≥ 1`, and give `Sⁿ` its
CW structure with one `0`-cell, the pole `x₀`, and one `n`-cell with centre `x₁`
(`TauCeti.TopCat.sphereRelCWComplex`). The filtration of `E` by the preimages of the skeleta has
only the two stages `p⁻¹(x₀) ⊆ E`, so its cohomological Serre spectral sequence
`TauCeti.TopCat.sphereSerreCohomologySpectralSequence`, with coefficients in a module `M`, has two
columns. In the classical cohomological indexing `E_r^{s,t}`, with
`E₁^{s,t} = H^{s+t}(p⁻¹(Xˢ), p⁻¹(Xˢ⁻¹); M)` and `d_r : E_r^{s,t} ⟶ E_r^{s+r,t-r+1}`:

* the first page vanishes outside the columns `s = 0` and `s = n`
  (`TauCeti.TopCat.isZero_sphereSerreCohomologySpectralSequence_page_one_X`), and
  `E₁^{0,q} ≅ H^q(p⁻¹(x₀); M)`
  (`TauCeti.TopCat.sphereSerreCohomologySpectralSequenceFirstPageXIsoPole`) while, for a Serre
  fibration, `E₁^{n,q} ≅ H^q(p⁻¹(x₁); M)`
  (`TauCeti.TopCat.sphereSerreCohomologySpectralSequenceFirstPageXIsoTopCell`);
* a differential `d_r` moves `r` columns to the right, so before the page `n` the differentials
  join the two columns only to empty columns, and the two columns survive unchanged up to `E_n`
  (`TauCeti.TopCat.sphereSerreCohomologySpectralSequencePageXIsoFirstPageX`); in particular
  `E₂ = E₁` when `n ≥ 2`;
* the only differential that can be nonzero from then on is the transgression
  `d_n : E_n^{0,q} ⟶ E_n^{n,q-n+1}`, after which the spectral sequence stops: `E_{n+1} = E_∞` is
  made of graded pieces of `H*(E; M)`, and vanishes in total degree `m` when `Hᵐ(E; M) = 0`
  (`TauCeti.TopCat.isZero_sphereSerreCohomologySpectralSequence_page_X_of_isZero`);
* so `d_n` is injective when `H^q(E; M) = 0`
  (`TauCeti.TopCat.mono_sphereSerreCohomologySpectralSequence_page_d`) and surjective when
  `H^{q+1}(E; M) = 0` (`TauCeti.TopCat.epi_sphereSerreCohomologySpectralSequence_page_d`);
* the corner `E_{n+1}^{0,0}` of the last page is `H⁰(E; M)` for every Serre fibration
  (`TauCeti.TopCat.sphereSerreCohomologySpectralSequencePageXIsoCohomologyZero`), and the object
  `E_{n+1}^{n,t}` of the top column is `H^{n+t}(E; M)` for every map when the fibre over the pole
  has no cohomology in degree `n + t`
  (`TauCeti.TopCat.sphereSerreCohomologySpectralSequencePageXIsoCohomologyTop`), since then the
  graded pieces of the filtration of `H^{n+t}(E; M)` below the top column vanish.

These are the statements of the cohomological Wang sequence of a fibration over a sphere, read on
the spectral sequence. Only the identification of the column `n` and that of the corner
`E_{n+1}^{0,0}` use that `p` is a Serre fibration: the shape of the spectral sequence comes from
the filtration alone. The homological counterpart is `TauCeti.TopCat.sphereSerreSpectralSequence`.

## Indexing

The spectral sequence is indexed as `TauCeti.filteredSpaceCohomologySpectralSequence`: the first
page is the page numbered `1`, the classical position `(s, t)` is the position `(s, t)`, and the
differential of the page `r` goes from `(s, t)` to `(s + r, t - r + 1)`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2 (the cohomology spectral sequence).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 5.1.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex

namespace TauCeti

namespace TopCat

variable {ι : Type u} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1)

variable {E : _root_.TopCat.{u}} (p : E ⟶ _root_.TopCat.of (sphere (0 : EuclideanSpace ℝ ι) 1))
  (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

/-- **The cohomological Serre spectral sequence of a map to a sphere**, for the CW structure on
`Sⁿ` with one `0`-cell, the pole, and one `n`-cell (`TauCeti.TopCat.sphereRelCWComplex`). -/
abbrev sphereSerreCohomologySpectralSequence :=
  letI := sphereRelCWComplex h
  serreCohomologySpectralSequence (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) p R k M

/-- **The first page of the cohomological Serre spectral sequence of a map to `Sⁿ` has two
columns.** The object at `(s, t)` of the first page vanishes unless `s = 0` or `s = n`. -/
theorem isZero_sphereSerreCohomologySpectralSequence_page_one_X (s t : ℤ) (h₀ : s ≠ 0)
    (h₁ : s ≠ n) :
    IsZero (((sphereSerreCohomologySpectralSequence h p R k M).page 1).X (s, t)) := by
  let _ := sphereRelCWComplex h
  rcases lt_or_ge (s + t) 0 with hneg | hpos
  · exact isZero_filteredSpaceCohomologySpectralSequence_page_one_X _ _ _
      (monotone_preimageSkeleton (C := univ) p) s t hneg
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hpos
  refine IsZero.of_iso ?_ (filteredSpaceCohomologySpectralSequenceFirstPageXIso _ _ _
    (monotone_preimageSkeleton (C := univ) p) s t (s - 1) s rfl rfl m hm)
  -- The two stages `E_{s-1} ⊆ E_s` coincide: both are empty, the fibre over the pole, or `E`.
  have heq : preimageSkeleton (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) p s =
      preimageSkeleton (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) p (s - 1) := by
    rcases lt_or_ge s 0 with hs | hs
    · rw [preimageSkeleton_sphereRelCWComplex_of_neg h p hs,
        preimageSkeleton_sphereRelCWComplex_of_neg h p (by lia)]
    rcases lt_or_ge s n with hsn | hsn
    · rw [preimageSkeleton_sphereRelCWComplex_of_lt h p hs hsn,
        preimageSkeleton_sphereRelCWComplex_of_lt h p (by lia) (by lia)]
    · rw [preimageSkeleton_sphereRelCWComplex_of_le h p hsn,
        preimageSkeleton_sphereRelCWComplex_of_le h p (by lia)]
  exact TopPair.isZero_singularCohomology_of_surjective_map _ _ _ _
    (fun y ↦ by refine ⟨⟨y.val, ?_⟩, rfl⟩; exact heq ▸ y.property) _

/-- **The column `0` of the first page of the cohomological Serre spectral sequence of a map to
`Sⁿ`** is the cohomology of the fibre over the pole:
`E₁^{0,q} = H^q(p⁻¹(x₀), ∅; M) ≅ H^q(p⁻¹(x₀); M)`. -/
@[expose, simps! hom]
def sphereSerreCohomologySpectralSequenceFirstPageXIsoPole (hn : 1 ≤ n) (q : ℕ) (s t : ℤ)
    (hs : s = 0) (ht : t = q) :
    ((sphereSerreCohomologySpectralSequence h p R k M).page 1).X (s, t) ≅
      (_root_.TopCat.of (p ⁻¹' {spherePolePoint h} : Set E)).singularCohomology
        (ModuleCat.of R R) k M q :=
  letI := sphereRelCWComplex h
  haveI : IsEmpty (TopPair.ofInclusion (monotone_preimageSkeleton (C := univ) p
      (by lia : (-1 : ℤ) ≤ 0))).snd :=
    isEmpty_coe_sort.2 (preimageSkeleton_sphereRelCWComplex_of_neg h p (by lia))
  filteredSpaceCohomologySpectralSequenceFirstPageXIso (ModuleCat.of R R) k M
      (monotone_preimageSkeleton p) s t (-1) 0 (by lia) hs.symm q (by lia) ≪≫
    asIso ((TopPair.ofInclusion (monotone_preimageSkeleton (C := univ) p
      (by lia : (-1 : ℤ) ≤ 0))).singularCohomologyπ (ModuleCat.of R R) k M q) ≪≫
    (singularCohomologyFunctor (ModuleCat.of R R) k M q).mapIso
      (_root_.TopCat.isoOfHomeo (Homeomorph.setCongr
        (preimageSkeleton_sphereRelCWComplex_of_lt h p le_rfl (by lia)).symm)).op

variable {p} in
/-- **The column `n` of the first page of the cohomological Serre spectral sequence of a map to
`Sⁿ`** is the cohomology of the fibre over the centre `x₁` of the top cell:
`E₁^{n,q} = H^{q+n}(E, p⁻¹(x₀); M) ≅ H^q(p⁻¹(x₁); M)`. -/
@[expose, simps! hom]
def sphereSerreCohomologySpectralSequenceFirstPageXIsoTopCell (hp : serreFibrations p)
    (hn : 1 ≤ n) (q : ℕ) (s t : ℤ) (hs : s = n) (ht : t = q) :
    ((sphereSerreCohomologySpectralSequence h p R k M).page 1).X (s, t) ≅
      (_root_.TopCat.of (p ⁻¹' {sphereTopCellCenter h} : Set E)).singularCohomology
        (ModuleCat.of R R) k M q :=
  letI := sphereRelCWComplex h
  letI := uniqueCellSphereRelCWComplex h hn
  serreCohomologySpectralSequenceFirstPageXIsoPi univ hp R k M n q s t hs (by lia) ≪≫
    productUniqueIso _ ≪≫
    (singularCohomologyFunctor (ModuleCat.of R R) k M q).mapIso
      (_root_.TopCat.isoOfHomeo (Homeomorph.setCongr (by
        rw [map_sphereRelCWComplex_zero h (by lia)]))).op

/-- Before the page `n`, every position joined to a position `(s, t)` in the column `0` or `n` by
a differential of the cohomological Serre spectral sequence of a map to `Sⁿ` lies in an empty
column of the first page. -/
theorem isZero_sphereSerreCohomologySpectralSequence_page_one_X_of_rel (r : ℤ) (hrn : r ≤ n)
    (s t : ℤ) (hs : s = 0 ∨ s = n) (j : ℤ) (hj : 1 ≤ j) (hjr : j < r) (st' : ℤ × ℤ)
    (hst' : (ComplexShape.up' ((j, 1 - j) : ℤ × ℤ)).Rel (s, t) st' ∨
      (ComplexShape.up' ((j, 1 - j) : ℤ × ℤ)).Rel st' (s, t)) :
    IsZero (((sphereSerreCohomologySpectralSequence h p R k M).page 1).X st') := by
  -- A differential of the page `j` moves `j` columns.
  have hcol : st'.1 = s + j ∨ st'.1 = s - j := by
    rcases hst' with h' | h' <;> have := congrArg Prod.fst h' <;>
      simp only [Prod.fst_add] at this <;> lia
  exact isZero_sphereSerreCohomologySpectralSequence_page_one_X h p R k M st'.1 st'.2
    (by lia) (by lia)

/-- **The objects of the two columns survive to the page `n`.** For `1 ≤ r ≤ n`, the object at a
position `(s, t)` in the column `0` or `n` of the page `r` of the cohomological Serre spectral
sequence of a map to `Sⁿ` is the object of the first page: the differentials of the pages before
`n` join the two columns to the empty columns strictly between them or outside them. -/
def sphereSerreCohomologySpectralSequencePageXIsoFirstPageX (r : ℤ) (hr : 1 ≤ r) (hrn : r ≤ n)
    (s t : ℤ) (hs : s = 0 ∨ s = n) :
    ((sphereSerreCohomologySpectralSequence h p R k M).page r).X (s, t) ≅
      ((sphereSerreCohomologySpectralSequence h p R k M).page 1).X (s, t) :=
  (sphereSerreCohomologySpectralSequence h p R k M).pageXIsoOfLEOfIsZeroOfLT le_rfl r hr
    (isZero_sphereSerreCohomologySpectralSequence_page_one_X_of_rel h p R k M r hrn s t hs)

/-- `TauCeti.TopCat.sphereSerreCohomologySpectralSequencePageXIsoFirstPageX` is the survival
isomorphism `CategoryTheory.SpectralSequence.pageXIsoOfLEOfIsZeroOfLT` from the first page. -/
@[simp]
theorem sphereSerreCohomologySpectralSequencePageXIsoFirstPageX_hom (r : ℤ) (hr : 1 ≤ r)
    (hrn : r ≤ n) (s t : ℤ) (hs : s = 0 ∨ s = n) :
    (sphereSerreCohomologySpectralSequencePageXIsoFirstPageX h p R k M r hr hrn s t hs).hom =
      ((sphereSerreCohomologySpectralSequence h p R k M).pageXIsoOfLEOfIsZeroOfLT le_rfl r hr
        (isZero_sphereSerreCohomologySpectralSequence_page_one_X_of_rel h p R k M r hrn s t
          hs)).hom :=
  (rfl)

/-- **The page `n + 1` of the cohomological Serre spectral sequence of a map to `Sⁿ` vanishes
where the total space has no cohomology:** its object at `(s, t)` is zero when the cohomology
`Hᵐ(E; M)` of its total degree `m = s + t` is. The reason is that the filtration of `E` has the two
stages `p⁻¹(x₀) ⊆ E`, so from the page `n + 1` on the object at `(s, t)` is a graded piece of the
filtration of `H^{s+t}(E; M)`. -/
theorem isZero_sphereSerreCohomologySpectralSequence_page_X_of_isZero (s t : ℤ) {m : ℕ}
    (hm : s + t = m) (hE : IsZero (E.singularCohomology (ModuleCat.of R R) k M m)) :
    IsZero (((sphereSerreCohomologySpectralSequence h p R k M).page (n + 1)).X (s, t)) := by
  let _ := sphereRelCWComplex h
  let S := sphereSerreCohomologySpectralSequence h p R k M
  -- Outside the columns `0 ≤ s ≤ n` the object vanishes from the first page on.
  by_cases hs : 0 ≤ s ∧ s ≤ n
  swap
  · exact S.isZero_page_X_of_le le_rfl
      (isZero_sphereSerreCohomologySpectralSequence_page_one_X h p R k M s t (by lia) (by lia))
      (n + 1) (by lia)
  -- Inside them it is a graded piece of the finite filtration of `Hᵐ(E; M)`, which vanishes.
  have e := filteredSpaceCohomologySpectralSequencePageXIsoGradedOfFinite (ModuleCat.of R R) k M
    (monotone_preimageSkeleton (C := univ) p) (a := -1) (b := n)
    (preimageSkeleton_sphereRelCWComplex_of_neg h p (by lia))
    (preimageSkeleton_sphereRelCWComplex_of_le h p le_rfl) (n + 1) (by lia) s t (by lia)
    (by lia)
  refine IsZero.of_iso (IsZero.of_epi (cokernel.π _) (IsZero.of_mono
    ((filteredSpaceCohomologySpectralObject (ModuleCat.of R R) k M
      (monotone_preimageSkeleton (C := univ) p)).abutmentFiltrationι _ _) ?_)) e
  rw [hm]
  exact hE.of_iso (filteredSpaceCohomologyAbutmentIso _ _ _ _ m)

/-- On the page `n` of the cohomological Serre spectral sequence of a map to `Sⁿ`, the homology at
a position `j` in the column `0` or `n` vanishes when the cohomology `Hᵐ(E; M)` of its total
degree does, since it is the object at `j` of the page `n + 1`. -/
private lemma exact_sphereSerreCohomologySpectralSequence_page_sc' (hn : 1 ≤ n) (i j l : ℤ × ℤ)
    (hij : i + ((n : ℤ), 1 - (n : ℤ)) = j) (hjl : j + ((n : ℤ), 1 - (n : ℤ)) = l) {m : ℕ}
    (hm : j.1 + j.2 = m) (hE : IsZero (E.singularCohomology (ModuleCat.of R R) k M m)) :
    (((sphereSerreCohomologySpectralSequence h p R k M).page n (by lia)).sc' i j l).Exact := by
  let S := sphereSerreCohomologySpectralSequence h p R k M
  have hij' : (ComplexShape.up' (((n : ℤ), 1 - (n : ℤ)) : ℤ × ℤ)).Rel i j := hij
  have hjl' : (ComplexShape.up' (((n : ℤ), 1 - (n : ℤ)) : ℤ × ℤ)).Rel j l := hjl
  exact ((S.page n (by lia)).exactAt_iff' i j l (ComplexShape.prev_eq' _ hij')
    (ComplexShape.next_eq' _ hjl')).1
      (((S.page n (by lia)).exactAt_iff_isZero_homology j).2
      ((isZero_sphereSerreCohomologySpectralSequence_page_X_of_isZero h p R k M j.1 j.2 hm
        hE).of_iso (S.iso n (n + 1) j rfl (by lia))))

/-- **The transgression `d_n` of a fibration over `Sⁿ` is injective when the total space has no
cohomology in its degree.** The only differential of the cohomological Serre spectral sequence of a
map to `Sⁿ` that can be nonzero goes from the column `0` to the column `n` on the page `n`
(`d_n : E_n^{0,q} ⟶ E_n^{n,q-n+1}`). Its kernel is the object at its source on the page `n + 1`,
a graded piece of `H^q(E; M)`, so it is a monomorphism when `H^q(E; M) = 0`. -/
theorem mono_sphereSerreCohomologySpectralSequence_page_d (hn : 1 ≤ n) (r : ℤ) (hr : r = n)
    (st st' : ℤ × ℤ) (hs : st.1 = 0) (hst' : st + ((n : ℤ), 1 - (n : ℤ)) = st') {m : ℕ}
    (hm : st.1 + st.2 = m) (hE : IsZero (E.singularCohomology (ModuleCat.of R R) k M m)) :
    Mono (((sphereSerreCohomologySpectralSequence h p R k M).page r (by lia)).d st st') := by
  subst hr
  -- The incoming differential starts in the empty column `-n`.
  refine (exact_sphereSerreCohomologySpectralSequence_page_sc' h p R k M hn _ st st'
    (sub_add_cancel _ _) hst' hm hE).mono_g
      (((sphereSerreCohomologySpectralSequence h p R k M).isZero_page_X_of_le le_rfl
        (isZero_sphereSerreCohomologySpectralSequence_page_one_X h p R k M _ _ ?_ ?_) n
          (by lia)).eq_of_src _ _)
  · simp only; lia
  · simp only; lia

/-- **The transgression `d_n` of a fibration over `Sⁿ` is surjective when the total space has no
cohomology in the degree of its target.** The differential `d_n : E_n^{0,q} ⟶ E_n^{n,q-n+1}` of the
page `n` of the cohomological Serre spectral sequence of a map to `Sⁿ` has as cokernel the object
at its target on the page `n + 1`, a graded piece of `H^{q+1}(E; M)`, so it is an epimorphism when
`H^{q+1}(E; M) = 0`. -/
theorem epi_sphereSerreCohomologySpectralSequence_page_d (hn : 1 ≤ n) (r : ℤ) (hr : r = n)
    (st st' : ℤ × ℤ) (hs : st.1 = 0) (hst' : st + ((n : ℤ), 1 - (n : ℤ)) = st') {m : ℕ}
    (hm : st'.1 + st'.2 = m) (hE : IsZero (E.singularCohomology (ModuleCat.of R R) k M m)) :
    Epi (((sphereSerreCohomologySpectralSequence h p R k M).page r (by lia)).d st st') := by
  subst hr
  have hs' : st'.1 = n := by rw [← hst', Prod.fst_add]; lia
  -- The outgoing differential ends in the empty column `2n`.
  refine (exact_sphereSerreCohomologySpectralSequence_page_sc' h p R k M hn st st' _ hst' rfl hm
    hE).epi_f (((sphereSerreCohomologySpectralSequence h p R k M).isZero_page_X_of_le le_rfl
      (isZero_sphereSerreCohomologySpectralSequence_page_one_X h p R k M _ _ ?_ ?_) n
        (by lia)).eq_of_tgt _ _)
  · simp only; lia
  · simp only; lia

/-! ### The corners of the last page -/

/-- On the page `n + 1` of the cohomological Serre spectral sequence of a map to `Sⁿ`, the object at
`(s, t)` with `0 ≤ s ≤ n` and `s + t = m` is `Hᵐ(E; M)` when the piece `F^{s+1} Hᵐ(E; M)` of the
filtration of the abutment vanishes and the piece `F^s Hᵐ(E; M)` is everything: the graded piece
`F^s Hᵐ / F^{s+1} Hᵐ` is then all of `Hᵐ(E; M)`. The piece `F^s` sits at the index `-s`. -/
private def sphereSerreCohomologySpectralSequencePageXIsoCohomology (s t : ℤ) (hs₀ : 0 ≤ s)
    (hsn : s ≤ n) {m : ℕ} (hm : s + t = m)
    (hF : letI := sphereRelCWComplex h
      IsZero ((serreCohomologySpectralObject (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) p
        R k M).abutmentFiltration (-s - 1) m))
    (hι : letI := sphereRelCWComplex h
      IsIso ((serreCohomologySpectralObject (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) p
        R k M).abutmentFiltrationι (-s) m)) :
    ((sphereSerreCohomologySpectralSequence h p R k M).page (n + 1)).X (s, t) ≅
      E.singularCohomology (ModuleCat.of R R) k M m :=
  letI := sphereRelCWComplex h
  let X := serreCohomologySpectralObject (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) p R k M
  haveI := X.isIso_cokernel_π_abutmentFiltrationMap_of_isZero hF
  filteredSpaceCohomologySpectralSequencePageXIsoGradedOfFinite (ModuleCat.of R R) k M
      (monotone_preimageSkeleton (C := univ) p) (a := -1) (b := n)
      (preimageSkeleton_sphereRelCWComplex_of_neg h p (by lia))
      (preimageSkeleton_sphereRelCWComplex_of_le h p le_rfl) (n + 1) (by lia) s t (by lia)
      (by lia) ≪≫
    eqToIso (by rw [hm]) ≪≫ (asIso (cokernel.π (X.abutmentFiltrationMap (-s - 1) m))).symm ≪≫
    eqToIso (by congr 1; ring) ≪≫ asIso (X.abutmentFiltrationι (-s) m) ≪≫
    filteredSpaceCohomologyAbutmentIso (ModuleCat.of R R) k M
      (monotone_preimageSkeleton (C := univ) p) m

/-- In the cohomological Serre spectral sequence of a map to `Sⁿ`, the piece `F^0 Hᵐ(E; M)` of the
filtration of the abutment, at the index `0`, is all of `Hᵐ(E; M)`: it is the image of the
cohomology of `E` relative to the empty stage `p⁻¹(X⁻¹)`. -/
private lemma isIso_sphereSerreCohomologySpectralObject_abutmentFiltrationι_zero (m : ℤ) :
    letI := sphereRelCWComplex h
    IsIso ((serreCohomologySpectralObject (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) p
      R k M).abutmentFiltrationι 0 m) :=
  letI := sphereRelCWComplex h
  CochainComplex.isIso_filtrationAbutmentFiltrationι _ _ (b := 0) (by
    exact singularCochainFiltration_eq_top _ _ _
      (preimageSkeleton_sphereRelCWComplex_of_neg h p (by lia : -(0 : ℤ) - 1 < 0))) m

/-- In the cohomological Serre spectral sequence of a map to `Sⁿ`, the limit object `E∞` at the
index `-i - 1`, the graded piece `F^i Hᵐ / F^{i+1} Hᵐ`, vanishes when the object at `(i, m - i)`
of the page `n + 1` does, for `0 ≤ i ≤ n`. -/
private lemma isZero_sphereSerreCohomologySpectralObject_EInfty (i : ℤ) (hi₀ : 0 ≤ i)
    (hin : i ≤ n) (m : ℤ)
    (hZ : IsZero (((sphereSerreCohomologySpectralSequence h p R k M).page (n + 1)).X
      (i, m - i))) :
    letI := sphereRelCWComplex h
    IsZero ((serreCohomologySpectralObject (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) p
      R k M).EInfty (-i - 1) m) := by
  let _ := sphereRelCWComplex h
  have e := filteredSpaceCohomologySpectralSequencePageXIsoGradedOfFinite (ModuleCat.of R R) k M
    (monotone_preimageSkeleton (C := univ) p) (a := -1) (b := n)
    (preimageSkeleton_sphereRelCWComplex_of_neg h p (by lia))
    (preimageSkeleton_sphereRelCWComplex_of_le h p le_rfl) (n + 1) (by lia) i (m - i) (by lia)
    (by lia)
  rw [show i + (m - i) = m by ring] at e
  exact (hZ.of_iso e.symm).of_iso ((serreCohomologySpectralObject _ p R k M).EInftyIsoCokernel _ _)

/-- **The top column of the last page of the cohomological Serre spectral sequence of a map to
`Sⁿ`.** For `n ≥ 1`, on the page `n + 1`, the last one, the object at `(n, t)` is `Hᵐ(E; M)`, for
`m = n + t`, when the fibre over the pole has no cohomology in degree `m`. Indeed the piece
`F^{n+1} Hᵐ(E; M)` vanishes, and the graded pieces `F^i Hᵐ / F^{i+1} Hᵐ` below the top column vanish
too: for `0 < i < n` the column `i` is empty, and the column `0` of the first page is the
cohomology of the fibre over the pole. -/
def sphereSerreCohomologySpectralSequencePageXIsoCohomologyTop (hn : 1 ≤ n) {m : ℕ}
    (hF : IsZero ((_root_.TopCat.of (p ⁻¹' {spherePolePoint h} : Set E)).singularCohomology
      (ModuleCat.of R R) k M m))
    (s t : ℤ) (hs : s = n) (hm : s + t = m) :
    ((sphereSerreCohomologySpectralSequence h p R k M).page (n + 1)).X (s, t) ≅
      E.singularCohomology (ModuleCat.of R R) k M m :=
  letI := sphereRelCWComplex h
  sphereSerreCohomologySpectralSequencePageXIsoCohomology h p R k M s t (by lia) (by lia) hm
    (CochainComplex.isZero_filtrationAbutmentFiltration _ _ (by
      exact singularCochainFiltration_eq_bot _ _ _
        (preimageSkeleton_sphereRelCWComplex_of_le h p (by lia : (n : ℤ) ≤ -(-s - 1) - 1))) _)
    ((serreCohomologySpectralObject _ p R k M).isIso_abutmentFiltrationι_of_isZero_EInfty
      (b := 0) (by lia) (isIso_sphereSerreCohomologySpectralObject_abutmentFiltrationι_zero h p
        R k M m) fun j hj₁ hj₂ ↦ by
      obtain ⟨i, rfl⟩ : ∃ i : ℤ, j = -i - 1 := ⟨-j - 1, by ring⟩
      refine isZero_sphereSerreCohomologySpectralObject_EInfty h p R k M i (by lia) (by lia) m
        ((sphereSerreCohomologySpectralSequence h p R k M).isZero_page_X_of_le le_rfl ?_ (n + 1)
          (by lia))
      rcases eq_or_ne i 0 with rfl | hi
      · exact hF.of_iso (sphereSerreCohomologySpectralSequenceFirstPageXIsoPole h p R k M hn m
          0 (m - 0) rfl (by ring))
      · exact isZero_sphereSerreCohomologySpectralSequence_page_one_X h p R k M i _ hi (by lia))

variable {p} in
/-- In the cohomological Serre spectral sequence of a Serre fibration over `Sⁿ`, the piece
`F^1 H⁰(E; M)` of the filtration of the abutment, at the index `-1`, vanishes: the graded pieces
`F^i H⁰ / F^{i+1} H⁰` for `0 < i < n` lie in empty columns, the one for `i = n` lies in the row
`-n`, where the first page of the spectral sequence of a Serre fibration vanishes, and the piece
`F^{n+1} H⁰(E; M)` vanishes. -/
private lemma isZero_sphereSerreCohomologySpectralObject_abutmentFiltration_of_eq_zero
    (hp : serreFibrations p) (s : ℤ) (hs : s = 0) {m : ℕ} (hm : m = 0) :
    letI := sphereRelCWComplex h
    IsZero ((serreCohomologySpectralObject (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) p
      R k M).abutmentFiltration (-s - 1) m) := by
  subst hs hm
  rw [show -(0 : ℤ) - 1 = -1 by norm_num, Nat.cast_zero]
  let _ := sphereRelCWComplex h
  let X := serreCohomologySpectralObject (univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) p R k M
  have hab : -(n : ℤ) - 1 ≤ -1 := by lia
  have := X.isIso_abutmentFiltrationMapOfLE_of_isZero_EInfty (n := 0) hab fun j hj₁ hj₂ ↦ by
    obtain ⟨i, rfl⟩ : ∃ i : ℤ, j = -i - 1 := ⟨-j - 1, by ring⟩
    refine isZero_sphereSerreCohomologySpectralObject_EInfty h p R k M i (by lia) (by lia) 0
      ((sphereSerreCohomologySpectralSequence h p R k M).isZero_page_X_of_le le_rfl ?_ (n + 1)
        (by lia))
    rcases eq_or_ne i n with rfl | hi
    · exact isZero_serreCohomologySpectralSequence_page_one_X hp R k M univ _ _ (by lia)
    · exact isZero_sphereSerreCohomologySpectralSequence_page_one_X h p R k M i _ (by lia) hi
  exact (CochainComplex.isZero_filtrationAbutmentFiltration _ _ (by
    exact singularCochainFiltration_eq_bot _ _ _
      (preimageSkeleton_sphereRelCWComplex_of_le h p (by lia : (n : ℤ) ≤ -(-n - 1) - 1))) _).of_iso
    (asIso (X.abutmentFiltrationMapOfLE _ _ 0 hab)).symm

variable {p} in
/-- **The corner `E_{n+1}^{0,0}` of the cohomological Serre spectral sequence of a Serre fibration
over `Sⁿ`** is `H⁰(E; M)`: on the page `n + 1`, the last one, the piece
`F^1 H⁰(E; M)` of the filtration of the abutment vanishes, so the graded piece `F^0 H⁰ / F^1 H⁰` at
`(0, 0)` is everything. -/
def sphereSerreCohomologySpectralSequencePageXIsoCohomologyZero (hp : serreFibrations p)
    (s t : ℤ) (hs : s = 0) (ht : t = 0) :
    ((sphereSerreCohomologySpectralSequence h p R k M).page (n + 1)).X (s, t) ≅
      E.singularCohomology (ModuleCat.of R R) k M 0 :=
  letI := sphereRelCWComplex h
  sphereSerreCohomologySpectralSequencePageXIsoCohomology h p R k M s t (by lia) (by lia)
    (by rw [hs, ht]; rfl)
    (isZero_sphereSerreCohomologySpectralObject_abutmentFiltration_of_eq_zero h R k M hp s hs rfl)
    (hs ▸ isIso_sphereSerreCohomologySpectralObject_abutmentFiltrationι_zero h p R k M _)

end TopCat

end TauCeti
