/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.CellFiber
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Naturality
public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Sigma
public import TauCeti.Topology.Category.TopCat.Pullback
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# The cohomological Serre spectral sequence over an arbitrary base

Let `p : E ⟶ B` be a Serre fibration over an arbitrary space `B`, path-connected or not, with no
CW structure, and let `M` be a module over a ring `R`. Pull `p` back along the CW approximation
`f : ΓB ⟶ B` (`TauCeti.sigmaCWApproximationMap`) to the Serre fibration `p' : E' ⟶ ΓB`, where
`E' = ΓB ×_B E`. The cohomological Serre spectral sequence of `p` is the cohomological Serre
spectral sequence of `p'` over the CW complex `ΓB`
(`TopCat.Hom.arbitraryBaseSerreCohomologySpectralSequence`), the spectral sequence of the
filtration of the singular cochains of `E'` by the cochains vanishing on the preimages of the
skeleta of `ΓB`.

Since `f` is a weak homotopy equivalence, so is the projection `E' ⟶ E`
(`TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackSnd`), and it induces isomorphisms on singular
cohomology (`ContinuousMap.IsWeakHomotopyEquivalence.isIso_singularCohomologyMap`). So the
spectral sequence converges to the cohomology of `E` itself:

* **Abutment.** The abutment in degree `n` is `Hⁿ(E; M)`
  (`TauCeti.TopCat.arbitraryBaseSerreCohomologyAbutmentIso`), filtered by the images of the
  cohomology of `E'` relative to the preimages of the skeleta of `ΓB`.
* **First page.** The object at `(s, t)` of the first page, with `s = k` and `s + t = q + k`, is
  `∏ⱼ H^q(p⁻¹(f(χⱼ(0))); M)`, the product over the `k`-cells `j` of `ΓB` of the cohomology of the
  fibre of `p` over the image of the centre of the cell
  (`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceFirstPageXIsoPi`). It vanishes
  below the `s`-axis, that is in negative fibre degree
  (`TauCeti.TopCat.isZero_arbitraryBaseSerreCohomologySpectralSequence_page_one_X`).
* **Bounded filtration.** The piece `F^s Hⁿ(E; M)` of the filtration of the abutment is everything
  for `s ≤ 0`
  (`TauCeti.TopCat.isIso_arbitraryBaseSerreCohomologySpectralObject_abutmentFiltrationι`) and
  vanishes for `n < s`
  (`TauCeti.TopCat.isZero_arbitraryBaseSerreCohomologySpectralObject_abutmentFiltration`).
* **Strong convergence.** On every late enough page the object at `(s, t)` is the graded piece
  `F^s H^{s+t} / F^{s+1} H^{s+t}` of the filtration of `H^{s+t}(E; M)`
  (`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded`).

The abutment and first-page identifications hold for the base change of `p` along any weak
homotopy equivalence `g : B' ⟶ B`, over any relative CW complex `C ⊆ B'`
(`TauCeti.TopCat.serreCohomologySpectralObjectPullbackAbutmentIso`; the first-page identification
`TauCeti.TopCat.serreCohomologySpectralSequencePullbackFirstPageXIsoPi` needs no hypothesis on
`g`). The canonical spectral sequence instantiates them at the CW approximation.

No connectedness, finiteness or dimension hypothesis is imposed on `B` or on the fibres: the CW
approximation has one summand for each path component of `B`, so a disconnected base is covered
by the same construction. This is the cohomological counterpart of
`TopCat.Hom.arbitraryBaseSerreSpectralSequence`, built in the same way.

**Naturality.** A map `f : E ⟶ E'` over `B` induces the map `ΓB ×_B E ⟶ ΓB ×_B E'` of the
pullbacks over `ΓB`, hence, by pulling back cochains, a morphism from the cohomological Serre
spectral sequence of `p'` over an arbitrary base to that of `p`
(`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceMapOver`), functorial in `f`. Between
Serre fibrations, on the first page it is the product, over the cells of `ΓB`, of the maps induced
on the cohomology of the fibres
(`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceFirstPageXIsoPi_hom_naturality`). If
`f` induces isomorphisms on the cohomology of every fibre, the morphism is an isomorphism on every
page (`TauCeti.TopCat.isIso_arbitraryBaseSerreCohomologySpectralSequenceMapOver_hom_f`). The same
map of pullbacks induces a morphism of the spectral objects
(`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralObjectMapOver`), which is the map
`Hⁿ(f) : Hⁿ(E'; M) ⟶ Hⁿ(E; M)` on the abutments
(`TauCeti.TopCat.arbitraryBaseSerreCohomologyAbutmentIso_hom_naturality`). A change of
coefficients `g : M ⟶ M'` induces a morphism of spectral sequences
(`TopCat.Hom.arbitraryBaseSerreCohomologySpectralSequenceCoefficientMap`), which on the first page
is the product, over the cells of `ΓB`, of the changes of values on the cohomology of the fibres
(`arbitraryBaseSerreCohomologySpectralSequenceFirstPageXIsoPi_hom_coefficient_naturality`, in the
`TauCeti.TopCat` namespace), and which is an isomorphism on every page if `g` induces isomorphisms
on the cohomology of every fibre
(`TauCeti.TopCat.isIso_arbitraryBaseSerreCohomologySpectralSequenceCoefficientMap_hom_f`). The
change of coefficients also induces a morphism of the spectral objects
(`TopCat.Hom.arbitraryBaseSerreCohomologySpectralObjectCoefficientMap`), which is the map
`Hⁿ(E; M) ⟶ Hⁿ(E; M')` induced by `g` on the abutments
(`TauCeti.TopCat.arbitraryBaseSerreCohomologyAbutmentIso_hom_coefficient_naturality`).

The strong convergence isomorphisms are natural in `f` and in the coefficients: on every late enough
page, the morphisms of spectral sequences are the maps induced on the graded pieces of the
filtrations of the abutments. The results below
also identify the induced maps on filtration pieces with the restrictions of the maps on
the abutments.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Theorem 5.2 and Section 5.1.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1 (CW approximation).
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2 (the cohomology spectral sequence).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TopCat.Hom

variable {E B : TopCat.{u}} (p : E ⟶ B) (R : Type u) [Ring R] (k : Type*) [Ring k]
  [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

/-- **The cohomological Serre spectral sequence over an arbitrary base.** For `p : E ⟶ B`, the
cohomological Serre spectral sequence `TauCeti.TopCat.serreCohomologySpectralSequence` of the
pullback `ΓB ×_B E ⟶ ΓB` of `p` to the CW approximation `TauCeti.sigmaCWApproximation B` of `B`,
with coefficients in the `R`-module `M`. -/
abbrev arbitraryBaseSerreCohomologySpectralSequence :=
  TauCeti.TopCat.serreCohomologySpectralSequence (univ : Set (TauCeti.sigmaCWApproximation B))
    (TopCat.pullbackFst (TauCeti.sigmaCWApproximationMap B) p) R k M

/-- **The spectral object of the cohomological Serre spectral sequence over an arbitrary base**:
the spectral object `TauCeti.TopCat.serreCohomologySpectralObject` of the pullback of `p` to the CW
approximation of `B`. Its spectral sequence is
`TopCat.Hom.arbitraryBaseSerreCohomologySpectralSequence`, and its abutment in degree `n` is
`Hⁿ(E; M)` (`TauCeti.TopCat.arbitraryBaseSerreCohomologyAbutmentIso`). -/
abbrev arbitraryBaseSerreCohomologySpectralObject :=
  TauCeti.TopCat.serreCohomologySpectralObject (univ : Set (TauCeti.sigmaCWApproximation B))
    (TopCat.pullbackFst (TauCeti.sigmaCWApproximationMap B) p) R k M

end TopCat.Hom

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p) (R : Type u) [Ring R]
  (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

section Pullback

variable {B' : _root_.TopCat.{u}} [T2Space B'] {C D : Set B'} [RelCWComplex C D]

include hp in
variable (C) in
/-- **The abutment of the cohomological Serre spectral sequence of a base change along a weak
homotopy equivalence.** Let `p : E ⟶ B` be a Serre fibration, `g : B' ⟶ B` a weak homotopy
equivalence and `C ⊆ B'` a relative CW complex. The abutment in degree `n` of the cohomological
Serre spectral sequence over `C` of the base change `B' ×_B E ⟶ B'` is `Hⁿ(E; M)`: it is
`Hⁿ(B' ×_B E; M)`, followed by the inverse of the isomorphism induced by the projection
`B' ×_B E ⟶ E`. -/
def serreCohomologySpectralObjectPullbackAbutmentIso {g : B' ⟶ B}
    (hg : g.hom.IsWeakHomotopyEquivalence) (n : ℕ) :
    (serreCohomologySpectralObject C (_root_.TopCat.pullbackFst g p) R k M).abutment n ≅
      E.singularCohomology (ModuleCat.of R R) k M n :=
  -- The projection `B' ×_B E ⟶ E` is a weak homotopy equivalence, since `g` is one.
  haveI := (isWeakHomotopyEquivalence_pullbackSnd hp hg).isIso_singularCohomologyMap
    (ModuleCat.of R R) k M n
  filteredSpaceCohomologyAbutmentIso (ModuleCat.of R R) k M (monotone_preimageSkeleton _) n ≪≫
    (asIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (_root_.TopCat.pullbackSnd g p) n)).symm

/-- The inverse of `TauCeti.TopCat.serreCohomologySpectralObjectPullbackAbutmentIso` is the map
induced by the projection `B' ×_B E ⟶ E`, followed by the inverse of the abutment isomorphism of
the spectral sequence of the base change. -/
@[simp]
lemma serreCohomologySpectralObjectPullbackAbutmentIso_inv {g : B' ⟶ B}
    (hg : g.hom.IsWeakHomotopyEquivalence) (n : ℕ) :
    (serreCohomologySpectralObjectPullbackAbutmentIso hp R k M C hg n).inv =
      _root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
          (_root_.TopCat.pullbackSnd g p) n ≫
        (filteredSpaceCohomologyAbutmentIso (ModuleCat.of R R) k M
          (monotone_preimageSkeleton _) n).inv :=
  (rfl)

variable (C) in
/-- **The first page of the cohomological Serre spectral sequence of a base change.** Let
`p : E ⟶ B` be a Serre fibration, `g : B' ⟶ B` a map and `C ⊆ B'` a relative CW complex. The
object at `(s, t)` of the first page of the cohomological Serre spectral sequence over `C` of the
base change `B' ×_B E ⟶ B'`, with `s = n` and `s + t = q + n`, is `∏ⱼ H^q(p⁻¹(g(χⱼ(0))); M)`, the
product running over the `n`-cells `j` of `C`. The factors are the cohomology of fibres of `p`
itself, over the images under `g` of the centres of the cells. -/
def serreCohomologySpectralSequencePullbackFirstPageXIsoPi (g : B' ⟶ B) (n q : ℕ) (s t : ℤ)
    (hs : s = n) (hst : s + t = (q + n : ℕ)) :
    ((serreCohomologySpectralSequence C (_root_.TopCat.pullbackFst g p) R k M).page 1).X
        (s, t) ≅
      ∏ᶜ fun j : cell C n ↦ (p.fiber (g (map n j 0))).singularCohomology (ModuleCat.of R R) k M q :=
  serreCohomologySpectralSequenceFirstPageXIsoPi C (mem_serreFibrations_pullbackFst hp g) R k M n
      q s t hs hst ≪≫
    Pi.mapIso fun j ↦ (singularCohomologyFunctor (ModuleCat.of R R) k M q).mapIso
      (p.fiberPullbackFstIso g (map n j 0)).symm.op

/-- On the factor of the `n`-cell `j`,
`TauCeti.TopCat.serreCohomologySpectralSequencePullbackFirstPageXIsoPi` is the factor of
`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi` for the base change, followed by
the map induced by the identification of the fibre of `p` over `g(χⱼ(0))` with the fibre of the
base change over `χⱼ(0)`. -/
@[reassoc (attr := simp)]
lemma serreCohomologySpectralSequencePullbackFirstPageXIsoPi_hom_π (g : B' ⟶ B) (n q : ℕ)
    (s t : ℤ) (hs : s = n) (hst : s + t = (q + n : ℕ)) (j : cell C n) :
    (serreCohomologySpectralSequencePullbackFirstPageXIsoPi hp R k M C g n q s t hs hst).hom ≫
        Pi.π _ j =
      (serreCohomologySpectralSequenceFirstPageXIsoPi C (mem_serreFibrations_pullbackFst hp g) R k
          M n q s t hs hst).hom ≫
        Pi.π (fun j : cell C n ↦ ((_root_.TopCat.pullbackFst g p).fiber
          (map n j 0)).singularCohomology (ModuleCat.of R R) k M q) j ≫
        _root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
          (p.fiberPullbackFstIso g (map n j 0)).inv q := by
  rw [serreCohomologySpectralSequencePullbackFirstPageXIsoPi, Iso.trans_hom, Category.assoc]
  -- `rw [Pi.mapIso_hom_π]` fails: the factors of `Pi.mapIso` are objects of
  -- `TauCeti.singularCohomologyFunctor`, which match the product only up to unfolding, so the
  -- target is not type-correct at instance transparency. Unification by `exact` sees through this.
  exact congrArg (_ ≫ ·) ((Pi.mapIso_hom_π _ j).trans (congrArg (_ ≫ ·)
    ((Functor.mapIso_hom _ _).trans (singularCohomologyFunctor_map _ _ _ _ _))))

end Pullback

/-- **The abutment of the cohomological Serre spectral sequence over an arbitrary base** in degree
`n` is the singular cohomology `Hⁿ(E; M)` of the total space: the abutment `Hⁿ(ΓB ×_B E; M)` of
the spectral sequence of the pullback to the CW approximation, followed by the inverse of the
isomorphism induced by the projection `ΓB ×_B E ⟶ E`. -/
def arbitraryBaseSerreCohomologyAbutmentIso (n : ℕ) :
    (p.arbitraryBaseSerreCohomologySpectralObject R k M).abutment n ≅
      E.singularCohomology (ModuleCat.of R R) k M n :=
  serreCohomologySpectralObjectPullbackAbutmentIso hp R k M univ
    (isWeakHomotopyEquivalence_sigmaCWApproximationMap B) n

/-- The inverse of `TauCeti.TopCat.arbitraryBaseSerreCohomologyAbutmentIso` is the map induced by
the projection `ΓB ×_B E ⟶ E`, followed by the inverse of the abutment isomorphism of the
spectral sequence of the pullback. -/
@[simp]
lemma arbitraryBaseSerreCohomologyAbutmentIso_inv (n : ℕ) :
    (arbitraryBaseSerreCohomologyAbutmentIso hp R k M n).inv =
      _root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
          (_root_.TopCat.pullbackSnd (sigmaCWApproximationMap B) p) n ≫
        (filteredSpaceCohomologyAbutmentIso (ModuleCat.of R R) k M
          (monotone_preimageSkeleton _) n).inv :=
  serreCohomologySpectralObjectPullbackAbutmentIso_inv ..

/-- **The first page of the cohomological Serre spectral sequence over an arbitrary base.** For a
Serre fibration `p : E ⟶ B`, the object at `(s, t)` of the first page, with `s = n` and
`s + t = q + n`, is the product `∏ⱼ H^q(p⁻¹(f(χⱼ(0))); M)` over the `n`-cells `j` of the CW
approximation `ΓB`, where `f : ΓB ⟶ B` is the approximation map and `χⱼ(0)` the centre of the cell
`j`. In the classical indexing this is `E₁^{n,q}`. -/
def arbitraryBaseSerreCohomologySpectralSequenceFirstPageXIsoPi (n q : ℕ) (s t : ℤ) (hs : s = n)
    (hst : s + t = (q + n : ℕ)) :
    ((p.arbitraryBaseSerreCohomologySpectralSequence R k M).page 1).X (s, t) ≅
      ∏ᶜ fun j : cell (univ : Set (sigmaCWApproximation B)) n ↦
        (p.fiber (sigmaCWApproximationMap B (map n j 0))).singularCohomology (ModuleCat.of R R) k
          M q :=
  serreCohomologySpectralSequencePullbackFirstPageXIsoPi hp R k M univ (sigmaCWApproximationMap B)
    n q s t hs hst

/-- On the factor of the `n`-cell `j`,
`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceFirstPageXIsoPi` is the factor of
`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi` for the pullback, followed by the
map induced by the identification of the fibre of `p` over `f(χⱼ(0))` with the fibre of the
pullback over `χⱼ(0)`. -/
@[reassoc (attr := simp)]
lemma arbitraryBaseSerreCohomologySpectralSequenceFirstPageXIsoPi_hom_π (n q : ℕ) (s t : ℤ)
    (hs : s = n) (hst : s + t = (q + n : ℕ)) (j : cell (univ : Set (sigmaCWApproximation B)) n) :
    (arbitraryBaseSerreCohomologySpectralSequenceFirstPageXIsoPi hp R k M n q s t hs hst).hom ≫
        Pi.π _ j =
      (serreCohomologySpectralSequenceFirstPageXIsoPi univ
          (mem_serreFibrations_pullbackFst hp (sigmaCWApproximationMap B)) R k M n q s t hs
          hst).hom ≫
        Pi.π (fun j : cell (univ : Set (sigmaCWApproximation B)) n ↦
          ((_root_.TopCat.pullbackFst (sigmaCWApproximationMap B) p).fiber
            (map n j 0)).singularCohomology (ModuleCat.of R R) k M q) j ≫
        _root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
          (p.fiberPullbackFstIso (sigmaCWApproximationMap B) (map n j 0)).inv q :=
  serreCohomologySpectralSequencePullbackFirstPageXIsoPi_hom_π ..

include hp in
/-- **The first page of the cohomological Serre spectral sequence over an arbitrary base vanishes
below the `s`-axis.** The object at `(s, t)` of the first page vanishes when `t < 0`, which is
`E₁^{s,t} = 0` in negative fibre degree. -/
theorem isZero_arbitraryBaseSerreCohomologySpectralSequence_page_one_X (s t : ℤ) (ht : t < 0) :
    IsZero (((p.arbitraryBaseSerreCohomologySpectralSequence R k M).page 1).X (s, t)) :=
  isZero_serreCohomologySpectralSequence_page_one_X (mem_serreFibrations_pullbackFst hp _) R k M
    univ s t ht

include hp in
/-- **The filtration of the abutment of the cohomological Serre spectral sequence over an
arbitrary base vanishes above the degree.** The piece `F^s Hⁿ(E; M)` of the filtration of the
abutment, which sits at index `-s`, vanishes for `n < s`. -/
theorem isZero_arbitraryBaseSerreCohomologySpectralObject_abutmentFiltration {s n : ℤ}
    (hn : n < s) :
    IsZero ((p.arbitraryBaseSerreCohomologySpectralObject R k M).abutmentFiltration (-s) n) :=
  isZero_serreCohomologySpectralObject_abutmentFiltration (mem_serreFibrations_pullbackFst hp _)
    R k M univ (subset_univ _) hn

/-- **The filtration of the abutment of the cohomological Serre spectral sequence over an arbitrary
base is exhaustive.** For any map `p : E ⟶ B`, the piece `F^s` of the filtration of the abutment,
which sits at index `b = -s`, is the whole abutment for `s ≤ 0`, that is `0 ≤ b`. -/
theorem isIso_arbitraryBaseSerreCohomologySpectralObject_abutmentFiltrationι {b : ℤ} (hb : 0 ≤ b)
    (n : ℤ) :
    IsIso ((p.arbitraryBaseSerreCohomologySpectralObject R k M).abutmentFiltrationι b n) :=
  isIso_serreCohomologySpectralObject_abutmentFiltrationι R k M hb n

/-- **Strong convergence of the cohomological Serre spectral sequence over an arbitrary base.**
Let `p : E ⟶ B` be a Serre fibration, with no hypothesis on `B`. On every page `r ≥ 1` with
`s < r` and `t + 1 < r`, the object at `(s, t)` is the graded piece
`F^s H^{s+t} / F^{s+1} H^{s+t}` of the filtration of the abutment in degree `s + t`, which is
`H^{s+t}(E; M)` by `TauCeti.TopCat.arbitraryBaseSerreCohomologyAbutmentIso`. -/
def arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded (r : ℤ) (hr : 1 ≤ r) (s t : ℤ)
    (hs : s < r) (ht : t + 1 < r) :
    ((p.arbitraryBaseSerreCohomologySpectralSequence R k M).page r).X (s, t) ≅
      cokernel ((p.arbitraryBaseSerreCohomologySpectralObject R k M).abutmentFiltrationMap
        (-s - 1) (s + t)) :=
  serreCohomologySpectralSequencePageXIsoGraded (mem_serreFibrations_pullbackFst hp _) R k M
    (subset_univ _) r hr s t hs ht

/-- `TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded` is the strong
convergence isomorphism `TauCeti.TopCat.serreCohomologySpectralSequencePageXIsoGraded` of the
pullback of `p` to the CW approximation of `B`. -/
lemma arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded_eq (r : ℤ) (hr : 1 ≤ r) (s t : ℤ)
    (hs : s < r) (ht : t + 1 < r) :
    arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded hp R k M r hr s t hs ht =
      serreCohomologySpectralSequencePageXIsoGraded (mem_serreFibrations_pullbackFst hp _) R k M
        (subset_univ _) r hr s t hs ht :=
  (rfl)

end TopCat

end TauCeti

namespace TauCeti

namespace TopCat

section MapOver

variable {E E' B : _root_.TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'} (R : Type u) [Ring R]
  (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

/-- **The morphism of cohomological Serre spectral sequences over an arbitrary base induced by a map
over `B`.** A map `f : E ⟶ E'` with `f ≫ p' = p` induces the map `ΓB ×_B E ⟶ ΓB ×_B E'` over the
CW approximation `ΓB` of `B` (`TopCat.pullbackMapOfCompEq`), hence, by pulling back cochains, a
morphism from the cohomological Serre spectral sequence of `p'` over `ΓB` to that of `p`
(`TauCeti.TopCat.serreCohomologySpectralSequenceMapOver`). No fibration hypothesis is needed to
define it. -/
abbrev arbitraryBaseSerreCohomologySpectralSequenceMapOver (hf : f ≫ p' = p) :
    p'.arbitraryBaseSerreCohomologySpectralSequence R k M ⟶
      p.arbitraryBaseSerreCohomologySpectralSequence R k M :=
  serreCohomologySpectralSequenceMapOver univ R k M
    (_root_.TopCat.pullbackMapOfCompEq_comp_pullbackFst (sigmaCWApproximationMap B) hf)

/-- The identity of `E` induces the identity of the cohomological Serre spectral sequence over an
arbitrary base. -/
@[simp]
lemma arbitraryBaseSerreCohomologySpectralSequenceMapOver_id :
    arbitraryBaseSerreCohomologySpectralSequenceMapOver R k M (f := 𝟙 E) (Category.id_comp p) =
      𝟙 _ := by
  simp only [arbitraryBaseSerreCohomologySpectralSequenceMapOver,
    serreCohomologySpectralSequenceMapOver, serreCohomologySpectralSequenceMap,
    _root_.TopCat.pullbackMapOfCompEq_id, filteredSpaceCohomologySpectralSequenceMap_id]

/-- Composites of maps over `B` induce composites of morphisms of cohomological Serre spectral
sequences over an arbitrary base, in the opposite order. -/
@[reassoc]
lemma arbitraryBaseSerreCohomologySpectralSequenceMapOver_comp {E'' : _root_.TopCat.{u}}
    {p'' : E'' ⟶ B} {f' : E' ⟶ E''} (hf : f ≫ p' = p) (hf' : f' ≫ p'' = p') :
    arbitraryBaseSerreCohomologySpectralSequenceMapOver R k M (f := f ≫ f')
        (by rw [Category.assoc, hf', hf]) =
      arbitraryBaseSerreCohomologySpectralSequenceMapOver R k M hf' ≫
        arbitraryBaseSerreCohomologySpectralSequenceMapOver R k M hf := by
  simp only [arbitraryBaseSerreCohomologySpectralSequenceMapOver,
    serreCohomologySpectralSequenceMapOver, serreCohomologySpectralSequenceMap,
    ← _root_.TopCat.pullbackMapOfCompEq_comp_pullbackMapOfCompEq (sigmaCWApproximationMap B) hf hf']
  rw [filteredSpaceCohomologySpectralSequenceMap_comp]

/-- The map `ΓB ×_B E ⟶ ΓB ×_B E'` induced by a map over `B` carries the preimage of each skeleton
of `ΓB` in `ΓB ×_B E` into its preimage in `ΓB ×_B E'`, since it commutes with the projections to
`ΓB`. -/
lemma mapsTo_preimageSkeleton_pullbackMapOfCompEq (hf : f ≫ p' = p) (q : ℤ) :
    MapsTo (_root_.TopCat.pullbackMapOfCompEq (sigmaCWApproximationMap B) hf)
      (preimageSkeleton univ (_root_.TopCat.pullbackFst (sigmaCWApproximationMap B) p) q)
      (preimageSkeleton univ (_root_.TopCat.pullbackFst (sigmaCWApproximationMap B) p') q) :=
  mapsTo_preimageSkeleton (f' := _root_.TopCat.pullbackFst (sigmaCWApproximationMap B) p') _
    (fun x ↦ ConcreteCategory.congr_hom
      (_root_.TopCat.pullbackMapOfCompEq_comp_pullbackFst (sigmaCWApproximationMap B) hf) x) q

/-- **The morphism of spectral objects of the cohomological Serre spectral sequences over an
arbitrary base induced by a map over `B`**: the morphism
`TauCeti.TopCat.serreCohomologySpectralObjectMapOver` of spectral objects of the filtrations of
`ΓB ×_B E'` and `ΓB ×_B E` by the preimages of the skeleta of `ΓB`, induced by pulling back
cochains along the map `ΓB ×_B E ⟶ ΓB ×_B E'` over `ΓB`. It is built from the same morphism of
filtered cochain complexes as
`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceMapOver`
(`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceMapOver_hom_f_comp_pageXIso_hom`),
and on the abutments it is the map `Hⁿ(f)`
(`TauCeti.TopCat.arbitraryBaseSerreCohomologyAbutmentIso_hom_naturality`). -/
abbrev arbitraryBaseSerreCohomologySpectralObjectMapOver (hf : f ≫ p' = p) :
    p'.arbitraryBaseSerreCohomologySpectralObject R k M ⟶
      p.arbitraryBaseSerreCohomologySpectralObject R k M :=
  serreCohomologySpectralObjectMapOver univ R k M
    (_root_.TopCat.pullbackMapOfCompEq_comp_pullbackFst (sigmaCWApproximationMap B) hf)

/-- The identity of `E` induces the identity of the spectral object of the cohomological Serre
spectral sequence over an arbitrary base. -/
@[simp]
lemma arbitraryBaseSerreCohomologySpectralObjectMapOver_id :
    arbitraryBaseSerreCohomologySpectralObjectMapOver R k M (f := 𝟙 E) (Category.id_comp p) =
      𝟙 _ := by
  simp only [arbitraryBaseSerreCohomologySpectralObjectMapOver,
    serreCohomologySpectralObjectMapOver, serreCohomologySpectralObjectMap,
    _root_.TopCat.pullbackMapOfCompEq_id, filteredSpaceCohomologySpectralObjectMap_id]

/-- Composites of maps over `B` induce composites of morphisms of spectral objects of the
cohomological Serre spectral sequences over an arbitrary base, in the opposite order. -/
@[reassoc]
lemma arbitraryBaseSerreCohomologySpectralObjectMapOver_comp {E'' : _root_.TopCat.{u}}
    {p'' : E'' ⟶ B} {f' : E' ⟶ E''} (hf : f ≫ p' = p) (hf' : f' ≫ p'' = p') :
    arbitraryBaseSerreCohomologySpectralObjectMapOver R k M (f := f ≫ f')
        (by rw [Category.assoc, hf', hf]) =
      arbitraryBaseSerreCohomologySpectralObjectMapOver R k M hf' ≫
        arbitraryBaseSerreCohomologySpectralObjectMapOver R k M hf := by
  simp only [arbitraryBaseSerreCohomologySpectralObjectMapOver,
    serreCohomologySpectralObjectMapOver, serreCohomologySpectralObjectMap,
    ← _root_.TopCat.pullbackMapOfCompEq_comp_pullbackMapOfCompEq (sigmaCWApproximationMap B) hf hf']
  rw [filteredSpaceCohomologySpectralObjectMap_comp]

/-- Under the identifications `CochainComplex.decreasingFiltrationSpectralSequencePageXIso` of the
pages with the pages of the spectral sequences of the spectral objects, the morphism of
cohomological Serre spectral sequences over an arbitrary base induced by a map over `B` is, on page
`r` at `(s, t)`, the morphism of spectral sequences of
`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralObjectMapOver` on page `r + 1` at
`(2s + t + 1, -s - 1)`. -/
@[reassoc]
lemma arbitraryBaseSerreCohomologySpectralSequenceMapOver_hom_f_comp_pageXIso_hom
    (hf : f ≫ p' = p) (r r' : ℤ) (hr : 1 ≤ r) (hr' : r + 1 = r') (s t a b : ℤ)
    (ha : a = 2 * s + t + 1) (hb : b = -s - 1) :
    ((arbitraryBaseSerreCohomologySpectralSequenceMapOver R k M hf).hom r hr).f (s, t) ≫
        (CochainComplex.decreasingFiltrationSpectralSequencePageXIso _
          (antitone_singularCochainFiltration_sub_one (ModuleCat.of R R) k M
            (monotone_preimageSkeleton _)) r r' hr hr' s t a b ha hb).hom =
      (CochainComplex.decreasingFiltrationSpectralSequencePageXIso _
          (antitone_singularCochainFiltration_sub_one (ModuleCat.of R R) k M
            (monotone_preimageSkeleton _)) r r' hr hr' s t a b ha hb).hom ≫
        ((Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
          (arbitraryBaseSerreCohomologySpectralObjectMapOver R k M hf)).hom r' (by lia)).f
          (a, b) :=
  filteredSpaceCohomologySpectralSequenceMap_hom_f_comp_pageXIso_hom ..

/-- **The morphism of cohomological Serre spectral sequences over an arbitrary base on the
abutment.** Let `f` be a map over `B` between Serre fibrations `p` and `p'`. Under the
identifications `TauCeti.TopCat.arbitraryBaseSerreCohomologyAbutmentIso` of the abutments in
degree `n` with `Hⁿ(E'; M)` and `Hⁿ(E; M)`, the morphism of spectral objects induced by `f` is the
map `Hⁿ(f)`. This is the cohomological counterpart of
`TauCeti.TopCat.arbitraryBaseSerreAbutmentIso_hom_naturality`. -/
@[reassoc]
theorem arbitraryBaseSerreCohomologyAbutmentIso_hom_naturality (hp : serreFibrations p)
    (hp' : serreFibrations p') (hf : f ≫ p' = p) (n : ℕ) :
    ((arbitraryBaseSerreCohomologySpectralObjectMapOver R k M hf).hom n).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (arbitraryBaseSerreCohomologyAbutmentIso hp R k M n).hom =
      (arbitraryBaseSerreCohomologyAbutmentIso hp' R k M n).hom ≫
        _root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M) f n := by
  -- The abutment isomorphisms of the filtrations of the pullbacks are natural in the map of
  -- pullbacks.
  have e := filteredSpaceCohomologyAbutmentIso_hom_naturality (ModuleCat.of R R) k M
    (_root_.TopCat.pullbackMapOfCompEq (sigmaCWApproximationMap B) hf)
    (mapsTo_preimageSkeleton_pullbackMapOfCompEq hf)
    (monotone_preimageSkeleton (C := univ) _) (monotone_preimageSkeleton (C := univ) _) n
  -- Each abutment isomorphism is the abutment isomorphism of the filtration of the pullback,
  -- followed by the inverse of the map induced by the projection of the pullback to the total
  -- space.
  simp only [arbitraryBaseSerreCohomologyAbutmentIso,
    serreCohomologySpectralObjectPullbackAbutmentIso, Iso.trans_hom, Iso.symm_hom, asIso_inv,
    Category.assoc]
  rw [reassoc_of% e, cancel_epi]
  -- The map of pullbacks followed by the projection to `E'` is the projection to `E` followed by
  -- `f`, so the two composites agree in cohomology.
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp,
    ← _root_.TopCat.singularCohomologyMap_comp, ← _root_.TopCat.singularCohomologyMap_comp,
    _root_.TopCat.pullbackMapOfCompEq_comp_pullbackSnd]

/-- **The first page of the morphism of cohomological Serre spectral sequences over an arbitrary
base.** For a map `f` over `B` between Serre fibrations `p` and `p'`, the identifications
`E₁^{n,q} ≅ ∏ⱼ Hq(p⁻¹(f₀(χⱼ(0))); M)` of
`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceFirstPageXIsoPi`, where `f₀ : ΓB ⟶ B`
is the CW approximation, intertwine the morphism of spectral sequences induced by `f` with the
product, over the `n`-cells `j` of `ΓB`, of the maps induced on `Hq` by the restrictions
`p⁻¹(f₀(χⱼ(0))) ⟶ p'⁻¹(f₀(χⱼ(0)))` of `f`. -/
@[reassoc]
theorem arbitraryBaseSerreCohomologySpectralSequenceFirstPageXIsoPi_hom_naturality
    (hp : serreFibrations p) (hp' : serreFibrations p') (hf : f ≫ p' = p) (n q : ℕ) (s t : ℤ)
    (hs : s = n) (hst : s + t = (q + n : ℕ)) :
    ((arbitraryBaseSerreCohomologySpectralSequenceMapOver R k M hf).hom 1 le_rfl).f (s, t) ≫
        (arbitraryBaseSerreCohomologySpectralSequenceFirstPageXIsoPi hp R k M n q s t hs hst).hom =
      (arbitraryBaseSerreCohomologySpectralSequenceFirstPageXIsoPi hp' R k M n q s t hs hst).hom ≫
        Limits.Pi.map fun j ↦ _root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R)
          (k := k) (M := M) (f.preimageMap hf {sigmaCWApproximationMap B (map n j 0)}) q := by
  -- Compare the factors of each cell: on the fibres of the pullbacks the morphism is given by
  -- `TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi_hom_naturality`, and the fibres
  -- of the pullbacks are identified with the fibres of `p` and `p'`.
  refine Pi.hom_ext _ _ fun j ↦ ?_
  rw [Category.assoc, arbitraryBaseSerreCohomologySpectralSequenceFirstPageXIsoPi_hom_π,
    serreCohomologySpectralSequenceFirstPageXIsoPi_hom_naturality_assoc
      (mem_serreFibrations_pullbackFst hp _) (mem_serreFibrations_pullbackFst hp' _),
    Pi.map_π_assoc, Category.assoc, Pi.map_π,
    arbitraryBaseSerreCohomologySpectralSequenceFirstPageXIsoPi_hom_π_assoc,
    TopCat.Hom.preimageMap_pullbackMapOfCompEq]
  simp only [← _root_.TopCat.singularCohomologyMap_comp, Iso.inv_hom_id_assoc]

/-- **The comparison theorem for maps of Serre fibrations over an arbitrary base, in
cohomology.** Let `f` be a map over `B` between Serre fibrations `p` and `p'`, with no hypothesis
on `B`. If for every point `b` of `B` the restriction `p⁻¹(b) ⟶ p'⁻¹(b)` of `f` induces
isomorphisms on the singular cohomology `Hq(-; M)` of the fibres in every degree `q`, then the
morphism of cohomological Serre spectral sequences over an arbitrary base induced by `f` is an
isomorphism on every object of every page `r ≥ 1`. -/
theorem isIso_arbitraryBaseSerreCohomologySpectralSequenceMapOver_hom_f (hp : serreFibrations p)
    (hp' : serreFibrations p') (hf : f ≫ p' = p)
    (hfib : ∀ (b : B) (q : ℕ), IsIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R)
      (k := k) (M := M) (f.preimageMap hf {b}) q))
    (r : ℤ) (hr : 1 ≤ r) (st : ℤ × ℤ) :
    IsIso (((arbitraryBaseSerreCohomologySpectralSequenceMapOver R k M hf).hom r hr).f st) := by
  refine isIso_serreCohomologySpectralSequenceMapOver_hom_f (mem_serreFibrations_pullbackFst hp _)
    (mem_serreFibrations_pullbackFst hp' _) R k M _ (fun c _ q ↦ ?_) r hr st
  -- On the fibre over `c`, the map of pullbacks is the map of fibres of `f` over the image of `c`,
  -- through the identifications of the fibres of the pullbacks with fibres of `p` and `p'`.
  have := hfib (sigmaCWApproximationMap B c) q
  rw [TopCat.Hom.preimageMap_pullbackMapOfCompEq, _root_.TopCat.singularCohomologyMap_comp,
    _root_.TopCat.singularCohomologyMap_comp]
  infer_instance

open Abelian.SpectralObject

variable (hp : serreFibrations p) (hp' : serreFibrations p')

/-- **Over an arbitrary base, the maps of the pieces of the filtrations are the restrictions of
`Hⁿ(f)`.** Let `f` be a map over `B` between Serre fibrations `p` and `p'`. Under the
identifications `TauCeti.TopCat.arbitraryBaseSerreCohomologyAbutmentIso` of the abutments in degree
`n` with `Hⁿ(E'; M)` and `Hⁿ(E; M)`, the map induced by the morphism of spectral objects of `f` on
the pieces at index `b`, which are `F^s Hⁿ` for `b = -s`, followed by the inclusion into `Hⁿ(E; M)`,
is the inclusion into `Hⁿ(E'; M)` followed by `Hⁿ(f)`. -/
@[reassoc]
theorem arbitraryBaseSerreCohomologySpectralObjectMapOver_comp_abutmentFiltrationι
    (hf : f ≫ p' = p) (b : ℤ) (n : ℕ) :
    opcyclesMapOfHom (arbitraryBaseSerreCohomologySpectralObjectMapOver R k M hf)
        (homOfLE (bot_le : (⊥ : EInt) ≤ b)) (homOfLE (le_top : (b : EInt) ≤ ⊤)) n ≫
        (p.arbitraryBaseSerreCohomologySpectralObject R k M).abutmentFiltrationι b n ≫
          (arbitraryBaseSerreCohomologyAbutmentIso hp R k M n).hom =
      (p'.arbitraryBaseSerreCohomologySpectralObject R k M).abutmentFiltrationι b n ≫
        (arbitraryBaseSerreCohomologyAbutmentIso hp' R k M n).hom ≫
          _root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M) f n := by
  rw [abutmentFiltrationι_naturality_assoc,
    arbitraryBaseSerreCohomologyAbutmentIso_hom_naturality R k M hp hp']

/-- **Strong convergence of the cohomological Serre spectral sequence over an arbitrary base is
natural.** Let `f` be a map over `B` between Serre fibrations `p` and `p'`, with no hypothesis on
`B`. On every page `r ≥ 1` with `s < r` and `t + 1 < r`, the isomorphisms
`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded` carry the morphism of
cohomological Serre spectral sequences over an arbitrary base induced by `f` on the objects at
`(s, t)` to the map induced by `f` on the graded pieces `F^s H^{s+t} / F^{s+1} H^{s+t}` of the
cohomology of `E'` and `E`. -/
@[reassoc]
theorem arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded_hom_naturality
    (hf : f ≫ p' = p) (r : ℤ) (hr : 1 ≤ r) (s t : ℤ) (hs : s < r) (ht : t + 1 < r) :
    ((arbitraryBaseSerreCohomologySpectralSequenceMapOver R k M hf).hom r hr).f (s, t) ≫
        (arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded hp R k M r hr s t hs ht).hom =
      (arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded hp' R k M r hr s t hs ht).hom ≫
        abutmentGradedMap (arbitraryBaseSerreCohomologySpectralObjectMapOver R k M hf) (-s - 1)
          (s + t) := by
  rw [arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded_eq,
    arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded_eq]
  exact serreCohomologySpectralSequencePageXIsoGraded_hom_naturality_over ..

end MapOver

end TopCat

end TauCeti

/-! ### Naturality in the coefficients -/

namespace TopCat.Hom

variable {E B : TopCat.{u}} (p : E ⟶ B) (R : Type u) [Ring R] (k : Type*) [Ring k]
  [Linear k (ModuleCat.{u} R)] {M M' : ModuleCat.{u} R} (g : M ⟶ M')

/-- **The morphism of cohomological Serre spectral sequences over an arbitrary base induced by a
change of coefficients.** Postcomposition of cochains with `g : M ⟶ M'` induces a morphism from
the cohomological Serre spectral sequence of `p` over an arbitrary base with values in `M` to the
one with values in `M'`: the morphism
`TauCeti.TopCat.serreCohomologySpectralSequenceCoefficientMap` of the pullback of `p` to the CW
approximation `ΓB` of `B`. -/
abbrev arbitraryBaseSerreCohomologySpectralSequenceCoefficientMap :
    p.arbitraryBaseSerreCohomologySpectralSequence R k M ⟶
      p.arbitraryBaseSerreCohomologySpectralSequence R k M' :=
  TauCeti.TopCat.serreCohomologySpectralSequenceCoefficientMap univ
    (TopCat.pullbackFst (TauCeti.sigmaCWApproximationMap B) p) R k g

/-- **The morphism of spectral objects of cohomological Serre spectral sequences over an arbitrary
base induced by a change of coefficients**: the morphism
`TauCeti.TopCat.serreCohomologySpectralObjectCoefficientMap` of the pullback of `p` to the CW
approximation `ΓB` of `B`. On the abutments it is the change of coefficients
`Hⁿ(E; M) ⟶ Hⁿ(E; M')`
(`TauCeti.TopCat.arbitraryBaseSerreCohomologyAbutmentIso_hom_coefficient_naturality`). -/
abbrev arbitraryBaseSerreCohomologySpectralObjectCoefficientMap :
    p.arbitraryBaseSerreCohomologySpectralObject R k M ⟶
      p.arbitraryBaseSerreCohomologySpectralObject R k M' :=
  TauCeti.TopCat.serreCohomologySpectralObjectCoefficientMap univ
    (TopCat.pullbackFst (TauCeti.sigmaCWApproximationMap B) p) R k g

end TopCat.Hom

namespace TauCeti

namespace TopCat

section Coefficients

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} (R : Type u) [Ring R] (k : Type*) [Ring k]
  [Linear k (ModuleCat.{u} R)] {M M' : ModuleCat.{u} R} (g : M ⟶ M')

/-- **The change of coefficients on the abutment over an arbitrary base.** For a Serre fibration
`p`, under the identifications `TauCeti.TopCat.arbitraryBaseSerreCohomologyAbutmentIso` of the
abutments in degree `n` with `Hⁿ(E; M)` and `Hⁿ(E; M')`, the morphism of spectral objects induced by
`g : M ⟶ M'` is the change of coefficients of singular cohomology. -/
@[reassoc]
theorem arbitraryBaseSerreCohomologyAbutmentIso_hom_coefficient_naturality
    (hp : serreFibrations p) (n : ℕ) :
    ((p.arbitraryBaseSerreCohomologySpectralObjectCoefficientMap R k g).hom n).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (arbitraryBaseSerreCohomologyAbutmentIso hp R k M' n).hom =
      (arbitraryBaseSerreCohomologyAbutmentIso hp R k M n).hom ≫
        E.singularCohomologyValueMap (R := ModuleCat.of R R) k g n := by
  have e := filteredSpaceCohomologyAbutmentIso_hom_coefficient_naturality (ModuleCat.of R R) k g
    (monotone_preimageSkeleton (C := univ)
      (_root_.TopCat.pullbackFst (sigmaCWApproximationMap B) p)) n
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at e ⊢
  -- The inverses are the map induced by the projection of the pullback to `E`, followed by the
  -- inverses of the abutment isomorphisms of the filtration of the pullback.
  rw [arbitraryBaseSerreCohomologyAbutmentIso_inv, arbitraryBaseSerreCohomologyAbutmentIso_inv,
    Category.assoc, e, _root_.TopCat.singularCohomologyValueMap_naturality_assoc]

/-- **The first page of the morphism of cohomological Serre spectral sequences over an arbitrary
base induced by a change of coefficients.** For a Serre fibration `p`, the identifications
`E₁^{n,q} ≅ ∏ⱼ Hq(p⁻¹(f₀(χⱼ(0))); M)` of
`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequenceFirstPageXIsoPi`, where
`f₀ : ΓB ⟶ B` is the CW approximation, intertwine the morphism induced by `g : M ⟶ M'` with the
product, over the `n`-cells `j` of `ΓB`, of the changes of values
`Hq(p⁻¹(f₀(χⱼ(0))); M) ⟶ Hq(p⁻¹(f₀(χⱼ(0))); M')` of the fibres of `p`. -/
@[reassoc]
theorem arbitraryBaseSerreCohomologySpectralSequenceFirstPageXIsoPi_hom_coefficient_naturality
    (hp : serreFibrations p) (n q : ℕ) (s t : ℤ) (hs : s = n) (hst : s + t = (q + n : ℕ)) :
    ((p.arbitraryBaseSerreCohomologySpectralSequenceCoefficientMap R k g).hom 1 le_rfl).f (s, t) ≫
        (arbitraryBaseSerreCohomologySpectralSequenceFirstPageXIsoPi hp R k M' n q s t hs hst).hom =
      (arbitraryBaseSerreCohomologySpectralSequenceFirstPageXIsoPi hp R k M n q s t hs hst).hom ≫
        Limits.Pi.map fun j ↦ (p.fiber (sigmaCWApproximationMap B (map n j 0))
          ).singularCohomologyValueMap (R := ModuleCat.of R R) k g q := by
  -- Compare the factors of each cell: on the fibres of the pullback the morphism is given by
  -- `TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi_hom_coefficient_naturality`,
  -- and the change of values commutes with the identifications of the fibres of the pullback
  -- with the fibres of `p`.
  refine Pi.hom_ext _ _ fun j ↦ ?_
  rw [Category.assoc, arbitraryBaseSerreCohomologySpectralSequenceFirstPageXIsoPi_hom_π,
    serreCohomologySpectralSequenceFirstPageXIsoPi_hom_coefficient_naturality_assoc,
    Pi.map_π_assoc, Category.assoc, Pi.map_π,
    arbitraryBaseSerreCohomologySpectralSequenceFirstPageXIsoPi_hom_π_assoc,
    _root_.TopCat.singularCohomologyValueMap_naturality]

/-- **The comparison theorem for changes of coefficients of the cohomological Serre spectral
sequence over an arbitrary base.** Let `p` be a Serre fibration, with no hypothesis on its base
`B`. If `g : M ⟶ M'` induces isomorphisms `Hq(p⁻¹(b); M) ≅ Hq(p⁻¹(b); M')` on the cohomology of
the fibre over every point `b` of `B`, in every degree `q`, then the morphism of cohomological
Serre spectral sequences over an arbitrary base induced by `g` is an isomorphism on every object of
every page `r ≥ 1`. -/
theorem isIso_arbitraryBaseSerreCohomologySpectralSequenceCoefficientMap_hom_f
    (hp : serreFibrations p)
    (hfib : ∀ (b : B) (q : ℕ),
      IsIso ((p.fiber b).singularCohomologyValueMap (R := ModuleCat.of R R) k g q))
    (r : ℤ) (hr : 1 ≤ r) (st : ℤ × ℤ) :
    IsIso (((p.arbitraryBaseSerreCohomologySpectralSequenceCoefficientMap R k g).hom r hr).f
      st) := by
  refine isIso_serreCohomologySpectralSequenceCoefficientMap_hom_f univ R k g
    (mem_serreFibrations_pullbackFst hp _) (fun c _ q ↦ ?_) r hr st
  -- The fibre of the pullback over `c` is the fibre of `p` over the image of `c`, and the change of
  -- values commutes with the map induced by this identification.
  have := hfib (sigmaCWApproximationMap B c) q
  have e := _root_.TopCat.singularCohomologyValueMap_naturality (R := ModuleCat.of R R)
    (p.fiberPullbackFstIso (sigmaCWApproximationMap B) c).hom k g q
  have he : IsIso (_ ≫ _) := (congrArg IsIso e).mpr inferInstance
  exact IsIso.of_isIso_comp_left (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R)
    (k := k) (M := M) (p.fiberPullbackFstIso (sigmaCWApproximationMap B) c).hom q) _

open Abelian.SpectralObject

variable (hp : serreFibrations p)

/-- **Over an arbitrary base, the maps of the pieces of the filtrations are the restrictions of the
change of coefficients.** Let `p` be a Serre fibration. Under the identifications
`TauCeti.TopCat.arbitraryBaseSerreCohomologyAbutmentIso` of the abutments in degree `n` with
`Hⁿ(E; M)` and `Hⁿ(E; M')`, the map induced by the morphism of spectral objects of `g : M ⟶ M'` on
the pieces at index `b`, which are `F^s Hⁿ` for `b = -s`, followed by the inclusion into
`Hⁿ(E; M')`, is the inclusion into `Hⁿ(E; M)` followed by the change of coefficients. -/
@[reassoc]
theorem arbitraryBaseSerreCohomologySpectralObjectCoefficientMap_comp_abutmentFiltrationι (b : ℤ)
    (n : ℕ) :
    opcyclesMapOfHom (p.arbitraryBaseSerreCohomologySpectralObjectCoefficientMap R k g)
        (homOfLE (bot_le : (⊥ : EInt) ≤ b)) (homOfLE (le_top : (b : EInt) ≤ ⊤)) n ≫
        (p.arbitraryBaseSerreCohomologySpectralObject R k M').abutmentFiltrationι b n ≫
          (arbitraryBaseSerreCohomologyAbutmentIso hp R k M' n).hom =
      (p.arbitraryBaseSerreCohomologySpectralObject R k M).abutmentFiltrationι b n ≫
        (arbitraryBaseSerreCohomologyAbutmentIso hp R k M n).hom ≫
          E.singularCohomologyValueMap (R := ModuleCat.of R R) k g n := by
  rw [abutmentFiltrationι_naturality_assoc,
    arbitraryBaseSerreCohomologyAbutmentIso_hom_coefficient_naturality]

/-- **Strong convergence of the cohomological Serre spectral sequence over an arbitrary base is
natural in the coefficients.** Let `p : E ⟶ B` be a Serre fibration, with no hypothesis on `B`. On
every page `r ≥ 1` with `s < r` and `t + 1 < r`, the isomorphisms
`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded` for the coefficients `M`
and `M'` carry the morphism of cohomological Serre spectral sequences over an arbitrary base induced
by `g : M ⟶ M'` on the objects at `(s, t)` to the map induced by `g` on the graded pieces
`F^s H^{s+t} / F^{s+1} H^{s+t}` of the cohomology of `E`. -/
@[reassoc]
theorem arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded_hom_coefficient_naturality
    (r : ℤ) (hr : 1 ≤ r) (s t : ℤ) (hs : s < r) (ht : t + 1 < r) :
    ((p.arbitraryBaseSerreCohomologySpectralSequenceCoefficientMap R k g).hom r hr).f (s, t) ≫
        (arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded hp R k M' r hr s t hs ht).hom =
      (arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded hp R k M r hr s t hs ht).hom ≫
        abutmentGradedMap (p.arbitraryBaseSerreCohomologySpectralObjectCoefficientMap R k g)
          (-s - 1) (s + t) := by
  rw [arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded_eq,
    arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded_eq]
  exact serreCohomologySpectralSequencePageXIsoGraded_hom_coefficient_naturality ..

end Coefficients

end TopCat

end TauCeti
