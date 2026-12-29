/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import TauCeti.AlgebraicTopology.Singular.Fibration.CellFiber
public import TauCeti.CategoryTheory.Limits.Shapes.Products
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
import TauCeti.Topology.CWComplex.Classical.Image

/-!
# Serre fibrations over relative CW complexes with all cells attached along the base

Let `p : E ⟶ B` be a Serre fibration and `(C, D)` a relative CW complex in `B` each of whose
cells is attached directly along the base, `∂eⱼ ⊆ D`. Such a complex is `D` with a family of
discs glued on independently, as happens across a critical level of a Morse function. Over it,
the relative homology of `E` splits as a sum over the cells of the homology of the fibres over
their centres, each shifted by the dimension of its cell:

`Hₖ(p⁻¹(C), p⁻¹(D); R) ≅ ⨁_{dim j ≤ k} Hₖ₋dim j(p⁻¹(χⱼ(0)); R)`

(`TauCeti.TopCat.preimageComplexBasePairSingularHomologyIsoSigma`). For the identity fibration
this is `TauCeti.nonempty_singularHomology_complexBasePair_iso_sigma`; for a general fibration the
fibres may have homology in many degrees, so the summands of one cell spread over all degrees from
its dimension upwards.

The summands are induced by maps. Pulling `p` back along the characteristic map of a cell `j`
gives a Serre fibration `Pⱼ` over the disc, whose part over the boundary sphere lies over `D`, so
the projection is a map of pairs `(Pⱼ, ∂Pⱼ) ⟶ (p⁻¹(C), p⁻¹(D))`
(`TauCeti.TopCat.cellDiskPullbackComplexBasePairMap`). For a finite-dimensional complex these maps
exhibit `Hₖ(p⁻¹(C), p⁻¹(D))` as the coproduct of the `Hₖ(Pⱼ, ∂Pⱼ)` over all cells
(`TauCeti.TopCat.isColimitCofanSingularHomologyPreimageComplexBasePair`), and
`Hₖ(Pⱼ, ∂Pⱼ)` is `Hₖ₋dim j` of the fibre over the centre of `j`, and zero below the dimension.

The proof runs up the skeleta `Xⁿ⁻¹ = skeletonLT C n`, whose cells are those of dimension below
`n`. In the triple `(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹), p⁻¹(D))`, the maps from the pullbacks over the `n`-cells
into `(p⁻¹(Xⁿ), p⁻¹(D))`, followed by the projection onto `(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))`, give the
coproduct decomposition of the first page of the Serre spectral sequence
(`TauCeti.TopCat.isColimitCofanSingularHomologyPreimageSkeletonPair`). So they split the homology
sequence of the triple in every degree (`TauCeti.TopTriple.isIso_biprod_desc_singularHomology`):
`Hₖ(p⁻¹(Xⁿ), p⁻¹(D)) ≅ ⨁_{n-cells} Hₖ(Pⱼ, ∂Pⱼ) ⊞ Hₖ(p⁻¹(Xⁿ⁻¹), p⁻¹(D))`. Combined with the
decomposition of `Hₖ(p⁻¹(Xⁿ⁻¹), p⁻¹(D))` over the cells of dimension below `n`, this gives that of
`Hₖ(p⁻¹(Xⁿ), p⁻¹(D))` over the cells of dimension at most `n`
(`TauCeti.TopCat.isColimitCofanSingularHomologyPreimageSkeletonBasePair`). This is where the
attachment along the base enters: for a general complex the boundary of an `n`-cell only lies in
`Xⁿ⁻¹`, and the higher differentials of the Serre spectral sequence obstruct the splitting.

The last section replaces the cells by other complexes. If `g : U ⟶ B` carries the characteristic
map of a cell of a complex in `U` to that of a cell `j` of `C`, the pullback `g^*E` has the same
pullback `Pⱼ` over its cell (`TauCeti.TopCat.cellDiskPullbackPairPullbackFstIso`, in
`TauCeti.AlgebraicTopology.Singular.Fibration.CellFiber`). So when `U` is a base `S` with this
single cell attached, the pair of `g^*E` and its part over `S` has the relative homology of
`(Pⱼ, ∂Pⱼ)`, and the projections `g^*E ⟶ E` from such spaces, one for each cell, split the homology
of `(p⁻¹(C), p⁻¹(D))` just as the discs do
(`TauCeti.TopCat.nonempty_isColimit_cofan_singularHomologyMap_pullbackPreimagePairMap`). There `p`
need only be a Serre fibration over a set `A` containing `C`: the complex is read in the subspace
`A`, over which `E` restricts to `p⁻¹(A)`.

## Main definitions

* `TauCeti.TopCat.preimageSkeletonBasePair`: the pair `(p⁻¹(Xⁿ⁻¹), p⁻¹(D))`.
* `TauCeti.TopCat.preimageComplexBasePair`: the pair `(p⁻¹(C), p⁻¹(D))`.
* `TauCeti.TopCat.cellDiskPullbackBasePairMap`,
  `TauCeti.TopCat.cellDiskPullbackComplexBasePairMap`: the projections from the pullback over a
  cell attached along the base into these pairs.
* `TauCeti.TopCat.pullbackPreimagePairMap`: the projection `g^*E ⟶ E` from a change of base, as a
  map of pairs.

## Main results

* `TauCeti.TopCat.isColimitCofanSingularHomologyPreimageSkeletonBasePair`: the pullbacks over the
  cells of dimension below `n` give the relative homology of `(p⁻¹(Xⁿ⁻¹), p⁻¹(D))`.
* `TauCeti.TopCat.isColimitCofanSingularHomologyPreimageComplexBasePair`: for a
  finite-dimensional complex, the pullbacks over all cells give that of `(p⁻¹(C), p⁻¹(D))`.
* `TauCeti.TopCat.preimageComplexBasePairSingularHomologyIsoSigma`:
  `Hₖ(p⁻¹(C), p⁻¹(D)) ≅ ⨁_{dim j ≤ k} Hₖ₋dim j(p⁻¹(χⱼ(0)))`.
* `TauCeti.TopCat.isIso_singularHomologyMap_cellDiskPullbackComplexBasePairMap`: over a complex with
  one cell `j`, the pair `(Pⱼ, ∂Pⱼ)` has the relative homology of `(p⁻¹(C), p⁻¹(D))`.
* `TauCeti.TopCat.nonempty_isColimit_cofan_singularHomologyMap_pullbackPreimagePairMap`: the
  splitting of the relative homology of `E` by its pullbacks to one-cell complexes over the cells.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  Chapter II.
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 3, for a space with cells attached along a subspace.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2 (the fibration theorem).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] {C D : Set B} [RelCWComplex C D]

/-! ### The pairs over the base -/

variable (p C) in
/-- The pair `(p⁻¹(Xⁿ⁻¹), p⁻¹(D))` of the preimage of the skeleton `Xⁿ⁻¹ = skeletonLT C n`, of the
cells of dimension below `n`, relative to the preimage of the base `D`. -/
abbrev preimageSkeletonBasePair (n : ℕ) : TopPair.{u} :=
  TopPair.ofInclusion (X := E) (preimage_mono (f := p) (skeletonLT C (n : ℕ∞)).base_subset)

variable (p C) in
/-- The triple `(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹), p⁻¹(D))`. Its inner and total pairs are
`TauCeti.TopCat.preimageSkeletonBasePair p C n` and `preimageSkeletonBasePair p C (n + 1)`, and its
outer pair is the pair `TauCeti.TopCat.preimageSkeletonPair p C n` of consecutive skeleta. -/
abbrev preimageSkeletonBaseTriple (n : ℕ) : TopTriple.{u} :=
  TopTriple.ofInclusions (X := E) (preimage_mono (f := p) (skeletonLT C (n : ℕ∞)).base_subset)
    (preimage_mono (f := p) (skeletonLT_subset_skeletonLT_succ C n))

variable (p C) in
/-- The pair `(p⁻¹(C), p⁻¹(D))` of the preimages of a relative CW complex and of its base. -/
abbrev preimageComplexBasePair : TopPair.{u} :=
  TopPair.ofInclusion (X := E) (preimage_mono (f := p) (base_subset_complex (C := C)))

omit [T2Space B] in
/-- A point of the pullback over a cell attached along the base, lying over the boundary sphere,
lies over the base. -/
lemma cellDiskPullback_mem_preimage_base {m : ℕ} {j : cell C m} (hj : cellFrontier m j ⊆ D)
    (x : (cellDiskPullbackPair p C m j).snd) : x.val.val.snd ∈ p ⁻¹' D := by
  rw [mem_preimage, ← x.val.property]
  exact hj (cellULiftMap_mem_cellFrontier j ((mem_cellDiskPullbackPair_snd_iff m j _).1 x.property))

variable (p C) in
/-- **The projection from the pullback over a cell attached along the base.** For an `m`-cell `j`
with `∂eⱼ ⊆ D` and `m < n`, the projection `(q, e) ↦ e` from the pullback `Pⱼ` of `p` along the
characteristic map of `j`, as a map of pairs `(Pⱼ, ∂Pⱼ) ⟶ (p⁻¹(Xⁿ⁻¹), p⁻¹(D))`. -/
def cellDiskPullbackBasePairMap {m : ℕ} (j : cell C m) (hj : cellFrontier m j ⊆ D) {n : ℕ}
    (hmn : m < n) : cellDiskPullbackPair p C m j ⟶ preimageSkeletonBasePair p C n :=
  TopPair.ofHom
    (_root_.TopCat.ofHom ⟨fun x ↦ ⟨x.val.snd, cellDiskPullback_mem_preimage_skeletonLT hmn j x⟩,
      by fun_prop⟩)
    (_root_.TopCat.ofHom ⟨fun x ↦ ⟨x.val.val.snd, cellDiskPullback_mem_preimage_base hj x⟩,
      by fun_prop⟩)
    rfl

@[simp]
lemma coe_cellDiskPullbackBasePairMap_fst_apply {m : ℕ} (j : cell C m) (hj : cellFrontier m j ⊆ D)
    {n : ℕ} (hmn : m < n) (x : (cellDiskPullbackPair p C m j).fst) :
    (ConcreteCategory.hom (Y := _root_.TopCat.of (p ⁻¹' (skeletonLT C (n : ℕ∞) : Set B)))
      (TopPair.Hom.fst (cellDiskPullbackBasePairMap p C j hj hmn)) x).val = x.val.snd :=
  (rfl)

variable (p C) in
/-- **The projection from the pullback over a cell attached along the base**, as a map of pairs
`(Pⱼ, ∂Pⱼ) ⟶ (p⁻¹(C), p⁻¹(D))`. -/
def cellDiskPullbackComplexBasePairMap {m : ℕ} (j : cell C m) (hj : cellFrontier m j ⊆ D) :
    cellDiskPullbackPair p C m j ⟶ preimageComplexBasePair p C :=
  TopPair.ofHom
    (_root_.TopCat.ofHom ⟨fun x ↦ ⟨x.val.snd,
      (skeletonLT C ((m + 1 : ℕ) : ℕ∞)).subset_complex
        (cellDiskPullback_mem_preimage_skeletonLT (Nat.lt_succ_self m) j x)⟩, by fun_prop⟩)
    (_root_.TopCat.ofHom ⟨fun x ↦ ⟨x.val.val.snd, cellDiskPullback_mem_preimage_base hj x⟩,
      by fun_prop⟩)
    rfl

@[simp]
lemma coe_cellDiskPullbackComplexBasePairMap_fst_apply {m : ℕ} (j : cell C m)
    (hj : cellFrontier m j ⊆ D) (x : (cellDiskPullbackPair p C m j).fst) :
    (ConcreteCategory.hom (Y := _root_.TopCat.of (p ⁻¹' C))
      (TopPair.Hom.fst (cellDiskPullbackComplexBasePairMap p C j hj)) x).val = x.val.snd :=
  (rfl)

/-! ### Compatibilities with the triples of skeleta -/

variable (p C) in
/-- The inclusion `(p⁻¹(Xⁿ⁻¹), p⁻¹(D)) ⟶ (p⁻¹(C), p⁻¹(D))`. -/
abbrev preimageSkeletonBasePairToComplex (n : ℕ) :
    preimageSkeletonBasePair p C n ⟶ preimageComplexBasePair p C :=
  TopPair.ofInclusionMap _ _ (ContinuousMap.inclusion
    (preimage_mono (f := p) (skeletonLT C (n : ℕ∞)).subset_complex)) fun _ hx ↦ hx

@[simp, reassoc]
lemma cellDiskPullbackBasePairMap_comp_innerToTotal {m : ℕ} (j : cell C m)
    (hj : cellFrontier m j ⊆ D) {n : ℕ} (hmn : m < n) :
    cellDiskPullbackBasePairMap p C j hj hmn ≫
        TopTriple.innerToTotal.app (preimageSkeletonBaseTriple p C n) =
      cellDiskPullbackBasePairMap p C j hj (hmn.trans (Nat.lt_succ_self n)) :=
  TopPair.hom_ext_of_fst _ (by ext x; exact Subtype.ext rfl)

@[simp, reassoc]
lemma cellDiskPullbackBasePairMap_comp_totalToOuter (n : ℕ) (j : cell C n)
    (hj : cellFrontier n j ⊆ D) :
    cellDiskPullbackBasePairMap p C j hj (Nat.lt_succ_self n) ≫
        TopTriple.totalToOuter.app (preimageSkeletonBaseTriple p C n) =
      cellDiskPullbackPairMap p C n j :=
  TopPair.hom_ext_of_fst _ (by
    ext x
    exact Subtype.ext (coe_cellDiskPullbackPairMap_fst_apply n j x).symm)

@[reassoc (attr := simp)]
lemma cellDiskPullbackBasePairMap_comp_preimageSkeletonBasePairToComplex {m : ℕ} (j : cell C m)
    (hj : cellFrontier m j ⊆ D) {n : ℕ} (hmn : m < n) :
    cellDiskPullbackBasePairMap p C j hj hmn ≫ preimageSkeletonBasePairToComplex p C n =
      cellDiskPullbackComplexBasePairMap p C j hj :=
  TopPair.hom_ext_of_fst _ (by
    ext x
    rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
    exact Subtype.ext (congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ _)))

/-! ### The splitting up the skeleta -/

section Splitting

variable (hp : serreFibrations p) (R : Type u) [Ring R]
include hp

variable (hD : ∀ m (j : cell C m), cellFrontier m j ⊆ D)

/-- The pullbacks over the `n`-cells, mapped into `(p⁻¹(Xⁿ), p⁻¹(D))` and then projected onto
`(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))`, give the coproduct decomposition of the first page of the Serre spectral
sequence. -/
private theorem isIso_sigmaDesc_singularHomologyMap_comp_totalToOuter (n k : ℕ) :
    IsIso ((Sigma.desc fun j : cell C n ↦ (cellDiskPullbackPair p C n j).singularHomologyMap
        (cellDiskPullbackBasePairMap p C j (hD _ _) (Nat.lt_succ_self n)) (ModuleCat.of R R) k) ≫
      TopPair.singularHomologyMap (TopTriple.totalToOuter.app (preimageSkeletonBaseTriple p C n))
        (ModuleCat.of R R) k) := by
  have hc := isColimitCofanSingularHomologyPreimageSkeletonPair C hp R n k
  have h := (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc _).1 ⟨hc⟩
  have heq : ((Sigma.desc fun j : cell C n ↦ (cellDiskPullbackPair p C n j).singularHomologyMap
        (cellDiskPullbackBasePairMap p C j (hD _ _) (Nat.lt_succ_self n)) (ModuleCat.of R R) k) ≫
      TopPair.singularHomologyMap (TopTriple.totalToOuter.app (preimageSkeletonBaseTriple p C n))
        (ModuleCat.of R R) k) =
        Sigma.desc fun j ↦ (cellDiskPullbackPair p C n j).singularHomologyMap
          (cellDiskPullbackPairMap p C n j) (ModuleCat.of R R) k := by
    refine Sigma.hom_ext _ _ fun j ↦ ?_
    -- `erw`: the coproduct inclusions are stated for the family of homology groups written through
    -- the pair `TauCeti.TopCat.cellDiskPullbackPair`, which `rw` does not unfold.
    erw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
    exact (TopPair.singularHomologyMap_comp _ _ _ _).symm.trans (congrArg
      (TopPair.singularHomologyMap · (ModuleCat.of R R) k)
      (cellDiskPullbackBasePairMap_comp_totalToOuter n j (hD n j)))
  rw [heq]
  exact h

/-- **Up the skeleta of a complex with all cells attached along the base.** Let `p` be a Serre
fibration and `(C, D)` a relative CW complex each of whose cells is attached along the base. The
projections `(Pⱼ, ∂Pⱼ) ⟶ (p⁻¹(Xⁿ⁻¹), p⁻¹(D))` from the pullbacks of `p` over the cells `j` of
dimension below `n` exhibit `Hₖ(p⁻¹(Xⁿ⁻¹), p⁻¹(D); R)` as the coproduct of the
`Hₖ(Pⱼ, ∂Pⱼ; R)`. -/
def isColimitCofanSingularHomologyPreimageSkeletonBasePair (n k : ℕ) :
    IsColimit (Cofan.mk ((preimageSkeletonBasePair p C n).singularHomology (ModuleCat.of R R) k)
      fun c : {c : Σ m, cell C m // c.fst < n} ↦
        (cellDiskPullbackPair p C c.val.fst c.val.snd).singularHomologyMap
          (cellDiskPullbackBasePairMap p C c.val.snd (hD _ _) c.property)
          (ModuleCat.of R R) k) := by
  induction n generalizing k with
  | zero =>
    -- There are no cells of negative dimension, and `p⁻¹(X⁻¹) = p⁻¹(D)`.
    have h0 : (skeletonLT C ((0 : ℕ) : ℕ∞) : Set B) = D := by
      rw [Nat.cast_zero, skeletonLT_zero_eq_base]
    have hzero : IsZero ((preimageSkeletonBasePair p C 0).singularHomology (ModuleCat.of R R) k) :=
      TopPair.isZero_singularHomology_of_surjective_map _ _ (by
        rintro ⟨y, hy⟩
        exact ⟨⟨y, h0.subset hy⟩, rfl⟩) k
    exact Cofan.IsColimit.mk _ (fun _ ↦ 0) (fun _ c ↦ absurd c.property (Nat.not_lt_zero _))
      (fun _ _ _ ↦ hzero.eq_of_src _ _)
  | succ n ih =>
    let T := preimageSkeletonBaseTriple p C n
    -- The pullbacks over the `n`-cells, mapped into the total pair of the triple.
    let s (k : ℕ) : (∐ fun j : cell C n ↦
        (cellDiskPullbackPair p C n j).singularHomology (ModuleCat.of R R) k) ⟶
          (TopTriple.totalPair.obj T).singularHomology (ModuleCat.of R R) k :=
      Sigma.desc fun j ↦ (cellDiskPullbackPair p C n j).singularHomologyMap
        (cellDiskPullbackBasePairMap p C j (hD _ _) (Nat.lt_succ_self n)) (ModuleCat.of R R) k
    -- Followed by the projection onto the outer pair, they give the first page.
    have hs (k : ℕ) : IsIso (s k ≫ TopPair.singularHomologyMap
        (TopTriple.totalToOuter.app T) (ModuleCat.of R R) k) :=
      isIso_sigmaDesc_singularHomologyMap_comp_totalToOuter hp R hD n k
    -- So the homology of the total pair is the binary coproduct of that over the `n`-cells and
    -- that of the inner pair.
    have hbc : IsColimit (BinaryCofan.mk (s k)
        (TopPair.singularHomologyMap (TopTriple.innerToTotal.app T) (ModuleCat.of R R) k)) :=
      @IsColimit.ofPointIso _ _ _ _ _ _ _ (BinaryBiproduct.isColimit _ _)
        (TopTriple.isIso_biprod_desc_singularHomology T (ModuleCat.of R R) k (s k) (s (k + 1))
          (hs k) (hs (k + 1)))
    -- Split the cells of dimension at most `n` into the `n`-cells and those of lower dimension.
    refine (Cofan.isColimitEquivOfEquiv (cellLtSuccEquiv C n) _).symm ?_
    refine IsColimit.ofIsoColimit (Cofan.isColimitOfEquiv
      (Q := fun x ↦ (cellDiskPullbackPair p C (cellLtSuccEquiv C n x).val.fst
        (cellLtSuccEquiv C n x).val.snd).singularHomology (ModuleCat.of R R) k) _
      (Cofan.combPairIsColimit (coproductIsCoproduct _) (ih k) hbc) (Equiv.refl _)
      fun | .inl _ => Iso.refl _ | .inr _ => Iso.refl _) (Cofan.ext (Iso.refl _) fun x ↦ ?_)
    -- On `Sum.inl j` and `Sum.inr c`, `cellLtSuccEquiv` reduces to the cell itself, so the two
    -- families of summands agree definitionally and the legs are compared up to identities.
    rcases x with j | c
    · exact (Category.comp_id _).trans ((Category.id_comp _).trans
        (Sigma.ι_comp_desc (fun j : cell C n ↦ (cellDiskPullbackPair p C n j).singularHomologyMap
          (cellDiskPullbackBasePairMap p C j (hD _ _) (Nat.lt_succ_self n)) (ModuleCat.of R R) k)
          j))
    · exact (Category.comp_id _).trans ((Category.id_comp _).trans
        ((TopPair.singularHomologyMap_comp _ _ _ _).symm.trans (congrArg
          (TopPair.singularHomologyMap · (ModuleCat.of R R) k)
          (cellDiskPullbackBasePairMap_comp_innerToTotal c.val.snd (hD _ _) c.property))))

/-- **Over a finite-dimensional complex with all cells attached along the base.** The projections
`(Pⱼ, ∂Pⱼ) ⟶ (p⁻¹(C), p⁻¹(D))` from the pullbacks of `p` over all cells `j` exhibit
`Hₖ(p⁻¹(C), p⁻¹(D); R)` as the coproduct of the `Hₖ(Pⱼ, ∂Pⱼ; R)`. -/
def isColimitCofanSingularHomologyPreimageComplexBasePair [RelCWComplex.FiniteDimensional C]
    (k : ℕ) :
    IsColimit (Cofan.mk ((preimageComplexBasePair p C).singularHomology (ModuleCat.of R R) k)
      fun c : Σ m, cell C m ↦ (cellDiskPullbackPair p C c.fst c.snd).singularHomologyMap
        (cellDiskPullbackComplexBasePairMap p C c.snd (hD _ _)) (ModuleCat.of R R) k) := by
  have hN₀ :=
    Filter.eventually_atTop.1 (FiniteDimensional.eventually_isEmpty_cell (C := C) (D := D))
  let N := hN₀.choose
  have hN : ∀ m, N ≤ m → IsEmpty (cell C m) := hN₀.choose_spec
  have hNC : (skeletonLT C (N : ℕ∞) : Set B) = C := skeletonLT_eq_complex_of_isEmpty_cell C N hN
  -- The inclusion of `(p⁻¹(Xᴺ⁻¹), p⁻¹(D))` into `(p⁻¹(C), p⁻¹(D))` is the identity.
  have hiso : IsIso ((preimageSkeletonBasePair p C N).singularHomologyMap
      (preimageSkeletonBasePairToComplex p C N) (ModuleCat.of R R) k) := by
    refine (TopPair.isIso_singularHomologyMap_ofInclusion_congr (ModuleCat.of R R) id rfl
      (congrArg (p ⁻¹' ·) hNC) rfl rfl _ (𝟙 (preimageComplexBasePair p C))
      (fun x ↦ congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ x)) (fun _ ↦ rfl) k).2 ?_
    rw [TopPair.singularHomologyMap_id]
    infer_instance
  -- Every cell has dimension below `N`.
  have hlt (c : Σ m, cell C m) : c.fst < N := by
    by_contra h
    exact (hN c.fst (not_lt.1 h)).false c.snd
  refine (Cofan.isColimitEquivOfEquiv (Equiv.subtypeUnivEquiv hlt) _).symm ?_
  refine IsColimit.ofIsoColimit
    (Cofan.isColimitOfEquiv _ (isColimitCofanSingularHomologyPreimageSkeletonBasePair hp R hD N k)
      (Equiv.refl _) fun _ ↦ Iso.refl _) (Cofan.ext (@asIso _ _ _ _ _ hiso) fun c ↦ ?_)
  simp only [cofan_mk_inj, Iso.refl_hom, Category.id_comp, asIso_hom, Equiv.refl_apply]
  rw [← TopPair.singularHomologyMap_comp,
    cellDiskPullbackBasePairMap_comp_preimageSkeletonBasePairToComplex]
  -- The right side is the leg of the reindexed cofan at `c`; it is the left side once
  -- `cofan_mk_inj` and `Equiv.subtypeUnivEquiv_apply` unfold, which `rw` cannot do inside the
  -- cell-dependent family.
  rfl

/-- **The relative homology of a Serre fibration over a finite-dimensional complex with all cells
attached along the base.** For a Serre fibration `p : E ⟶ B` and a finite-dimensional relative CW
complex `(C, D)` in `B` with `∂eⱼ ⊆ D` for every cell `j`,

`Hₖ(p⁻¹(C), p⁻¹(D); R) ≅ ⨁_{dim j ≤ k} Hₖ₋dim j(p⁻¹(χⱼ(0)); R)`,

the sum running over the cells `j` of dimension at most `k`, and `χⱼ(0)` being the centre of `j`.
On the summand of `j` the inverse is
`Hₖ₋dim j(p⁻¹(χⱼ(0))) ≅ Hₖ(Pⱼ, ∂Pⱼ) ⟶ Hₖ(p⁻¹(C), p⁻¹(D))`
(`TauCeti.TopCat.ι_preimageComplexBasePairSingularHomologyIsoSigma_inv`). -/
def preimageComplexBasePairSingularHomologyIsoSigma [RelCWComplex.FiniteDimensional C] (k : ℕ) :
    (preimageComplexBasePair p C).singularHomology (ModuleCat.of R R) k ≅
      ∐ fun c : {c : Σ m, cell C m // c.fst ≤ k} ↦
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (k - c.val.fst)).obj
          (ModuleCat.of R R)).obj (_root_.TopCat.of (p ⁻¹' {map c.val.fst c.val.snd 0} : Set E)) :=
  (Cofan.isColimitOfEquiv _ (Cofan.isColimitRestrictOfIsInitial _
      (isColimitCofanSingularHomologyPreimageComplexBasePair hp R hD k) {c | c.fst ≤ k}
      fun c hc ↦ (isZero_singularHomology_cellDiskPullbackPair hp R (ModuleCat.of R R) c.snd
        (not_le.1 hc)).isInitial)
    (Equiv.refl _)
    fun c ↦ (cellDiskPullbackPairSingularHomologyIsoSub hp R c.val.snd c.property).symm
    ).coconePointUniqueUpToIso (coproductIsCoproduct _)

@[reassoc (attr := simp)]
lemma ι_preimageComplexBasePairSingularHomologyIsoSigma_inv [RelCWComplex.FiniteDimensional C]
    (k : ℕ)
    (c : {c : Σ m, cell C m // c.fst ≤ k}) :
    Sigma.ι _ c ≫ (preimageComplexBasePairSingularHomologyIsoSigma hp R hD k).inv =
      (cellDiskPullbackPairSingularHomologyIsoSub hp R c.val.snd c.property).inv ≫
        (cellDiskPullbackPair p C c.val.fst c.val.snd).singularHomologyMap
          (cellDiskPullbackComplexBasePairMap p C c.val.snd (hD _ _)) (ModuleCat.of R R) k :=
  IsColimit.comp_coconePointUniqueUpToIso_inv _ (coproductIsCoproduct _) ⟨c⟩

end Splitting

/-! ### Complexes with one cell, and change of base -/

section BaseChange

/-- **Over a complex with one cell.** Let `(C, D)` be a relative CW complex with exactly one cell
`j`, attached along the base `D`. For a Serre fibration `p`, the projection
`(Pⱼ, ∂Pⱼ) ⟶ (p⁻¹(C), p⁻¹(D))` from the pullback of `p` over this cell induces isomorphisms on
relative homology. -/
theorem isIso_singularHomologyMap_cellDiskPullbackComplexBasePairMap
    (hp : serreFibrations p) (R : Type u) [Ring R] {m : ℕ} (j : cell C m)
    (hj : cellFrontier m j ⊆ D)
    (huniq : ∀ c : Σ m, cell C m, c = ⟨m, j⟩) (k : ℕ) :
    IsIso ((cellDiskPullbackPair p C m j).singularHomologyMap
      (cellDiskPullbackComplexBasePairMap p C j hj) (ModuleCat.of R R) k) := by
  have hD (m' : ℕ) (j' : cell C m') : cellFrontier m' j' ⊆ D := by
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (huniq ⟨m', j'⟩)
    rwa [eq_of_heq h]
  have : Subsingleton (Σ m, cell C m) := ⟨fun a b ↦ (huniq a).trans (huniq b).symm⟩
  have := (finite_of_finite_cells (C := C) inferInstance).toFiniteDimensional
  exact Cofan.IsColimit.isIso_inj_of_isInitial
    (isColimitCofanSingularHomologyPreimageComplexBasePair hp R hD k) ⟨m, j⟩
      fun c hc ↦ absurd (huniq c) hc

variable {U : _root_.TopCat.{u}} (g : U ⟶ B)

variable (p) in
/-- **The projection from a change of base, as a map of pairs.** For `g : U ⟶ B` with values in
`A ⊆ B` and carrying `S ⊆ U` into `D ⊆ A`, the projection `(y, e) ↦ e` from the pullback `g^*E` of
`p`, relative to its part over `S`, to `(p⁻¹(A), p⁻¹(D))`. -/
def pullbackPreimagePairMap {A D : Set B} (hDA : D ⊆ A) {S : Set U} (hA : ∀ y, g y ∈ A)
    (hS : MapsTo g S D) :
    TopPair.ofSubset (_root_.TopCat.pullbackFst g p ⁻¹' S) ⟶
      TopPair.ofInclusion (X := E) (preimage_mono (f := p) hDA) :=
  TopPair.ofHom
    (_root_.TopCat.ofHom ⟨fun x ↦ ⟨x.val.2, mem_preimage.2 (x.property ▸ hA x.val.1)⟩, by fun_prop⟩)
    (_root_.TopCat.ofHom ⟨fun x ↦ ⟨x.val.val.2, mem_preimage.2 (x.val.property ▸ hS x.property)⟩,
      by fun_prop⟩)
    rfl

omit [T2Space B] in
/-- The projection from a change of base sends `(y, e)` to `e`. -/
lemma coe_pullbackPreimagePairMap_fst_apply {A D : Set B} (hDA : D ⊆ A) {S : Set U}
    (hA : ∀ y, g y ∈ A) (hS : MapsTo g S D) (x : {x : U × E // g x.1 = p x.2}) :
    (ConcreteCategory.hom (Y := _root_.TopCat.of (p ⁻¹' A))
      (TopPair.Hom.fst (pullbackPreimagePairMap p g hDA hA hS)) x).val = x.val.2 :=
  (rfl)

/-- **One-cell complexes over the cells of a complex.** Let `g : U ⟶ B` carry the characteristic map
of the only cell `j'` of a complex `(U, S)`, attached along `S`, to that of a cell `j` of a complex
`(C, D)`, attached along `D`. The relative homology of the pullback of `p` over `j` is that of the
base change `g^*E` relative to its part over `S`, compatibly with the projections to `E`. -/
private theorem exists_iso_comp_singularHomologyMap_eq [T2Space U] {A : Set B}
    (hDA : D ⊆ A) (hp : serreFibrations p) (R : Type u) [Ring R] {S : Set U}
    [RelCWComplex (univ : Set U) S] {m : ℕ} (j' : cell (univ : Set U) m)
    (hj' : cellFrontier m j' ⊆ S)
    (huniq : ∀ c : Σ m, cell (univ : Set U) m, c = ⟨m, j'⟩) (j : cell C m)
    (hj : cellFrontier m j ⊆ D)
    (h : ∀ z ∈ closedBall (0 : Fin m → ℝ) 1, g (map m j' z) = map m j z)
    (hA : ∀ y, g y ∈ A) (hS : MapsTo g S D)
    (φ : preimageComplexBasePair p C ⟶ TopPair.ofInclusion (X := E) (preimage_mono (f := p) hDA))
    (hφ : ∀ x : p ⁻¹' C, (ConcreteCategory.hom (X := _root_.TopCat.of (p ⁻¹' C))
      (Y := _root_.TopCat.of (p ⁻¹' A)) (TopPair.Hom.fst φ) x).val = x.val) (k : ℕ) :
    ∃ α : (TopPair.ofSubset (_root_.TopCat.pullbackFst g p ⁻¹' S)).singularHomology
        (ModuleCat.of R R) k ≅ (cellDiskPullbackPair p C m j).singularHomology (ModuleCat.of R R) k,
      α.hom ≫ TopPair.singularHomologyMap (cellDiskPullbackComplexBasePairMap p C j hj)
          (ModuleCat.of R R) k ≫
        TopPair.singularHomologyMap φ (ModuleCat.of R R) k =
      TopPair.singularHomologyMap (pullbackPreimagePairMap p g hDA hA hS) (ModuleCat.of R R) k := by
  let q := _root_.TopCat.pullbackFst g p
  let β := cellDiskPullbackPairPullbackFstIso (p := p) g j' j h
  let γ : preimageComplexBasePair q (univ : Set U) ≅ TopPair.ofSubset (q ⁻¹' S) :=
    TopPair.ofInclusionIsoOfSubset _ (fun _ ↦ mem_univ _) fun _ ↦ Iff.rfl
  have hγ : TopPair.Hom.fst γ.hom =
      _root_.TopCat.ofHom (ContinuousMap.subtypeVal (q ⁻¹' (univ : Set U))) := by
    ext y
    exact TopPair.ofInclusionIsoOfSubset_hom_fst_apply _ _ y
  have h₁ := isIso_singularHomologyMap_cellDiskPullbackComplexBasePairMap
    (mem_serreFibrations_pullbackFst hp g) R j' hj' huniq k
  let θ := cellDiskPullbackComplexBasePairMap q (univ : Set U) j' hj' ≫ γ.hom
  have hθ : IsIso (TopPair.singularHomologyMap θ (ModuleCat.of R R) k) := by
    rw [TopPair.singularHomologyMap_comp]
    have h₂ := (TopPair.singularHomologyMapIso (ModuleCat.of R R) γ k).isIso_hom
    rw [TopPair.singularHomologyMapIso_hom] at h₂
    exact IsIso.comp_isIso' h₁ h₂
  refine ⟨(asIso (TopPair.singularHomologyMap θ (ModuleCat.of R R) k)).symm ≪≫
    TopPair.singularHomologyMapIso (ModuleCat.of R R) β k, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc, IsIso.inv_comp_eq,
    TopPair.singularHomologyMapIso_hom, ← TopPair.singularHomologyMap_comp,
    ← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp]
  congr 1
  refine TopPair.hom_ext_of_fst _ ?_
  ext x
  simp only [θ, β, hγ, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    cellDiskPullbackPairPullbackFstIso_hom_fst]
  -- Both sides are the point of `E` over the point `x`.
  exact Subtype.ext ((hφ _).trans
    (congrArg Prod.snd (cellDiskPullbackPullbackFstHomeomorph_apply_val g j' j h x)))

/-- The splitting for a fibration over the whole base, the case to which
`TauCeti.TopCat.nonempty_isColimit_cofan_singularHomologyMap_pullbackPreimagePairMap` reduces by
passing to the base `A`. -/
private theorem nonempty_isColimit_cofan_of_mem_serreFibrations
    {A : Set B} [RelCWComplex.FiniteDimensional C]
    (hD : ∀ m (j : cell C m), cellFrontier m j ⊆ D) (hCA : C ⊆ A) (hp : serreFibrations p)
    (R : Type u) [Ring R]
    (hA : ∀ k, IsZero
      ((TopPair.ofInclusion (X := E) (preimage_mono (f := p) hCA)).singularHomology
        (ModuleCat.of R R) k))
    {ι : Type*} (e : ι ≃ Σ m, cell C m) {U : ι → _root_.TopCat.{u}} [∀ i, T2Space (U i)]
    (g : ∀ i, U i ⟶ B) {S : ∀ i, Set (U i)} (hgA : ∀ i y, g i y ∈ A)
    (hgS : ∀ i, MapsTo (g i) (S i) D)
    (hU : ∀ i, ∃ (_ : RelCWComplex (univ : Set (U i)) (S i))
      (j : cell (univ : Set (U i)) (e i).fst), cellFrontier (e i).fst j ⊆ S i ∧
        (∀ c : Σ m, cell (univ : Set (U i)) m, c = ⟨(e i).fst, j⟩) ∧
        ∀ z ∈ closedBall (0 : Fin (e i).fst → ℝ) 1,
          g i (map (e i).fst j z) = map (e i).fst (e i).snd z) (k : ℕ) :
    Nonempty (IsColimit (Cofan.mk
      ((TopPair.ofInclusion (X := E)
        (preimage_mono (f := p) (base_subset_complex.trans hCA))).singularHomology
          (ModuleCat.of R R) k)
      fun i ↦ TopPair.singularHomologyMap (pullbackPreimagePairMap p (g i)
        (base_subset_complex.trans hCA) (hgA i) (hgS i)) (ModuleCat.of R R) k)) := by
  -- The pair `(p⁻¹(C), p⁻¹(D))` has the relative homology of `(p⁻¹(A), p⁻¹(D))`.
  let T := TopTriple.ofInclusions (X := E) (preimage_mono (f := p) (base_subset_complex (C := C)))
    (preimage_mono (f := p) hCA)
  have hincl := TopTriple.isIso_singularHomologyMap_innerToTotal_of_isZero T (ModuleCat.of R R) k
    (hA k) (hA (k + 1))
  have hT : TopPair.Hom.fst (TopTriple.innerToTotal.app T) =
      _root_.TopCat.ofHom (ContinuousMap.inclusion (preimage_mono (f := p) hCA)) :=
    TopTriple.innerToTotal_app_fst.trans (TopTriple.of_outerMap _ _ _ _)
  choose cw j hj huniq h using hU
  have hα (i : ι) :=
    let := cw i
    exists_iso_comp_singularHomologyMap_eq (g i) (base_subset_complex.trans hCA) hp R (j i) (hj i)
      (huniq i) (e i).snd (hD _ _) (h i) (hgA i) (hgS i)
      (TopTriple.innerToTotal.app T)
      (fun x ↦ by rw [hT]; exact coe_inclusion (preimage_mono (f := p) hCA) x) k
  choose α hα using hα
  let ψ := asIso (TopPair.singularHomologyMap (TopTriple.innerToTotal.app T) (ModuleCat.of R R) k)
  refine ⟨IsColimit.ofIsoColimit (Cofan.isColimitOfEquiv _
    (isColimitCofanSingularHomologyPreimageComplexBasePair hp R hD k) e α)
      (Cofan.ext ψ fun i ↦ ?_)⟩
  simp only [cofan_mk_inj, asIso_hom, ψ]
  -- In the goal the composite passes through the homology of `TopTriple.innerPair.obj T`, in
  -- `hα i` through that of `(p⁻¹(C), p⁻¹(D))`. These pairs agree only after unfolding
  -- `TopTriple.ofInclusions`, which `rw [Category.assoc]` does not see, so reassociate by a term.
  exact (Category.assoc _ _ _).trans (hα i)

/-- **A relative CW complex read in a subspace containing it.** If `C ⊆ A`, the preimages of `C` and
`D` in the subspace `A` form a relative CW complex with the same cells and characteristic maps. -/
private theorem exists_relCWComplex_preimage_subtypeVal {A : Set B}
    [RelCWComplex.FiniteDimensional C] (hCA : C ⊆ A) (hA : A.Nonempty) :
    ∃ (_ : RelCWComplex (X := _root_.TopCat.of A) (Subtype.val ⁻¹' C) (Subtype.val ⁻¹' D))
      (_ : RelCWComplex.FiniteDimensional (Subtype.val ⁻¹' C : Set (_root_.TopCat.of A)))
      (ε : ∀ m, cell (X := _root_.TopCat.of A) (Subtype.val ⁻¹' C) m ≃ cell C m),
      ∀ m j, ∀ z ∈ closedBall (0 : Fin m → ℝ) 1,
        (map (C := (Subtype.val ⁻¹' C : Set (_root_.TopCat.of A))) m j z).val =
          map m (ε m j) z := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA
  -- Transport the complex along a retraction of sets `r : B → A`.
  let r : B → A := fun b ↦ if h : b ∈ A then ⟨b, h⟩ else ⟨a₀, ha₀⟩
  have hr (a : A) : r a = a := dite_eq_left a.property
  have hr' {b : B} (hb : b ∈ A) : (r b : B) = b := congrArg Subtype.val (hr ⟨b, hb⟩)
  have himage : r '' C = Subtype.val ⁻¹' C := by
    ext a
    exact ⟨fun ⟨b, hb, hba⟩ ↦ by rw [mem_preimage, ← hba, hr' (hCA hb)]; exact hb,
      fun ha ↦ ⟨a, ha, hr a⟩⟩
  have hemb : IsEmbedding (C.domRestrict r) :=
    (funext fun x ↦ hr ⟨x, hCA x.property⟩ : C.domRestrict r = inclusion hCA) ▸ .inclusion hCA
  have hclC : IsClosed C := RelCWComplex.isClosed (C := C) (D := D)
  have hclD : IsClosed (Subtype.val ⁻¹' D : Set A) :=
    (RelCWComplex.isClosedBase C).preimage continuous_subtypeVal
  have hpre : r ⁻¹' (Subtype.val ⁻¹' D) ∩ C = D := by
    ext b
    refine ⟨fun ⟨hb, hbC⟩ ↦ hr' (hCA hbC) ▸ hb, fun hb ↦ ⟨?_, base_subset_complex hb⟩⟩
    rw [mem_preimage, mem_preimage, hr' (hCA (base_subset_complex hb))]
    exact hb
  have hcl : closure (r '' (C \ D)) ⊆ r '' C :=
    closure_minimal (image_mono sdiff_subset)
      (himage ▸ hclC.preimage continuous_subtypeVal)
  have hC' : (Subtype.val ⁻¹' D ∪ r '' C : Set A) = Subtype.val ⁻¹' C := by
    rw [himage]
    exact union_eq_right.2 (preimage_mono base_subset_complex)
  refine ⟨hemb.relCWComplex hclC subset_rfl hclD hpre hcl hC',
    hemb.finiteDimensional_relCWComplex hclC subset_rfl hclD hpre hcl hC',
    hemb.relCWComplexCellEquiv hclC subset_rfl hclD hpre hcl hC', fun m j z hz ↦ ?_⟩
  refine (congrArg Subtype.val (congrFun
    (hemb.coe_map_relCWComplex hclC subset_rfl hclD hpre hcl hC' m j) z)).trans ?_
  exact hr' (hCA (closedCell_subset_complex _ _ (mem_image_of_mem _ hz)))

variable (p) in
/-- The restriction `p⁻¹(A) → A` of `p`, as a morphism of spaces. -/
private abbrev restrictOver (A : Set B) : _root_.TopCat.of (p ⁻¹' A) ⟶ _root_.TopCat.of A :=
  _root_.TopCat.ofHom (p.hom.restrictPreimage A)

/-- The corestriction to `A` of a map `g : U ⟶ B` with values in `A`. -/
private abbrev corestrict {A : Set B} (hgA : ∀ y, g y ∈ A) : U ⟶ _root_.TopCat.of A :=
  _root_.TopCat.ofHom ⟨fun y ↦ ⟨g y, hgA y⟩, by fun_prop⟩

omit [T2Space B] [RelCWComplex C D] in
variable (p) in
/-- For `s ⊆ t ⊆ A`, the pair `(p⁻¹(t), p⁻¹(s))` is the same for `p` and for its restriction
`p⁻¹(A) → A`. -/
private def preimagePairIso {A s t : Set B} (hst : s ⊆ t) (htA : t ⊆ A) :
    TopPair.ofInclusion (X := _root_.TopCat.of (p ⁻¹' A))
        (preimage_mono (f := restrictOver p A) (preimage_mono (f := Subtype.val) hst)) ≅
      TopPair.ofInclusion (X := E) (preimage_mono (f := p) hst) :=
  TopPair.isoOfHomeo
    { toFun x := ⟨x.val.val, x.property⟩
      invFun x := ⟨⟨x.val, htA x.property⟩, x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
    fun x ↦ by
      rw [TopPair.range_ofInclusion_map, TopPair.range_ofInclusion_map]
      exact Iff.rfl

omit [T2Space B] [RelCWComplex C D] in
variable (p) in
/-- For `g : U ⟶ B` with values in `A`, the pullback of `p` along `g`, with its part over `S'`, is
the pullback of the restriction `p⁻¹(A) → A` along the corestriction of `g`. -/
private def pullbackPairIso {A : Set B} (hgA : ∀ y, g y ∈ A) (S' : Set U) :
    TopPair.ofSubset (_root_.TopCat.pullbackFst g p ⁻¹' S') ≅
      TopPair.ofSubset (_root_.TopCat.pullbackFst (corestrict g hgA) (restrictOver p A) ⁻¹' S') :=
  TopPair.isoOfHomeo
    { toFun x := ⟨(x.val.1, ⟨x.val.2, mem_preimage.2 (x.property ▸ hgA x.val.1)⟩),
        Subtype.ext x.property⟩
      invFun x := ⟨(x.val.1, x.val.2.val), congrArg Subtype.val x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := ((continuous_fst.comp continuous_subtypeVal).prodMk
        (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal))).subtype_mk _ }
    fun x ↦ by
      rw [TopPair.range_ofSubset_map, TopPair.range_ofSubset_map]
      exact Iff.rfl

omit [T2Space B] [RelCWComplex C D] in
/-- The projection `g^*E ⟶ E` as a map of pairs factors through the restriction of `p` over `A`. -/
private theorem pullbackPairIso_hom_comp_pullbackPreimagePairMap {A : Set B} (hDA : D ⊆ A)
    (hgA : ∀ y, g y ∈ A) {S' : Set U} (hgS : MapsTo g S' D) :
    (pullbackPairIso p g hgA S').hom ≫ pullbackPreimagePairMap (restrictOver p A) (corestrict g hgA)
        (preimage_mono (f := Subtype.val) hDA) (fun y ↦ hgA y) (fun _ hy ↦ hgS hy) ≫
          (preimagePairIso p hDA subset_rfl).hom =
      pullbackPreimagePairMap p g hDA hgA hgS :=
  TopPair.hom_ext_of_fst _ <| by
    ext x
    exact (congrArg (TopPair.Hom.fst (preimagePairIso p hDA subset_rfl).hom)
      (congrArg (TopPair.Hom.fst (pullbackPreimagePairMap (restrictOver p A) (corestrict g hgA)
        (preimage_mono (f := Subtype.val) hDA) (fun y ↦ hgA y) fun _ hy ↦ hgS hy))
          (TopPair.isoOfHomeo_hom_fst_apply _ _ x))).trans
            (TopPair.isoOfHomeo_hom_fst_apply _ _ _)

/-- **The relative homology over a complex read on one-cell complexes over its cells.** Let `(C, D)`
be a finite-dimensional relative CW complex in `B` with all cells attached along the base, let `A`
contain `C`, and let `p` be a map whose restriction `p⁻¹(A) → A` is a Serre fibration, with
`H_*(p⁻¹(A), p⁻¹(C)) = 0`. Nothing is asked of `p` outside `A`. For each cell `i` let
`g i : U i ⟶ B` be a map with values in `A`, and `(U i, S i)` a complex with a single cell, attached
along `S i`, such that `g i` carries `S i` into `D` and its characteristic map to that of the cell
`i`. Then the projections `(g i)^*E ⟶ E` exhibit `H_*(p⁻¹(A), p⁻¹(D))` as the coproduct of the
relative homology of the `(g i)^*E` modulo their parts over the `S i`. -/
theorem nonempty_isColimit_cofan_singularHomologyMap_pullbackPreimagePairMap
    {A : Set B} [RelCWComplex.FiniteDimensional C]
    (hD : ∀ m (j : cell C m), cellFrontier m j ⊆ D) (hCA : C ⊆ A)
    (hp : serreFibrations (_root_.TopCat.ofHom (p.hom.restrictPreimage A)))
    (R : Type u) [Ring R]
    (hA : ∀ k, IsZero
      ((TopPair.ofInclusion (X := E) (preimage_mono (f := p) hCA)).singularHomology
        (ModuleCat.of R R) k))
    {ι : Type*} (e : ι ≃ Σ m, cell C m) {U : ι → _root_.TopCat.{u}} [∀ i, T2Space (U i)]
    (g : ∀ i, U i ⟶ B) {S : ∀ i, Set (U i)} (hgA : ∀ i y, g i y ∈ A)
    (hgS : ∀ i, MapsTo (g i) (S i) D)
    (hU : ∀ i, ∃ (_ : RelCWComplex (univ : Set (U i)) (S i))
      (j : cell (univ : Set (U i)) (e i).fst), cellFrontier (e i).fst j ⊆ S i ∧
        (∀ c : Σ m, cell (univ : Set (U i)) m, c = ⟨(e i).fst, j⟩) ∧
        ∀ z ∈ closedBall (0 : Fin (e i).fst → ℝ) 1,
          g i (map (e i).fst j z) = map (e i).fst (e i).snd z) (k : ℕ) :
    Nonempty (IsColimit (Cofan.mk
      ((TopPair.ofInclusion (X := E)
        (preimage_mono (f := p) (base_subset_complex.trans hCA))).singularHomology
          (ModuleCat.of R R) k)
      fun i ↦ TopPair.singularHomologyMap (pullbackPreimagePairMap p (g i)
        (base_subset_complex.trans hCA) (hgA i) (hgS i)) (ModuleCat.of R R) k)) := by
  have hDA : D ⊆ A := base_subset_complex.trans hCA
  rcases A.eq_empty_or_nonempty with rfl | hne
  · -- Over the empty set there are no cells, and the relative homology vanishes.
    have : IsEmpty ι := ⟨fun i ↦ hCA (openCell_subset_complex _ (e i).snd
      (mem_image_of_mem _ (mem_ball_self one_pos)))⟩
    have hzero := TopPair.isZero_singularHomology_of_surjective_map
      (TopPair.ofInclusion (X := E) (preimage_mono (f := p) hDA)) (ModuleCat.of R R)
      (fun x ↦ x.property.elim) k
    exact ⟨Cofan.IsColimit.mk _ (fun _ ↦ 0) (fun _ i ↦ isEmptyElim i)
      fun _ _ _ ↦ hzero.eq_of_src _ _⟩
  -- Read the complex in the subspace `A`, over which `p` is a fibration.
  obtain ⟨_, _, ε, hε⟩ := exists_relCWComplex_preimage_subtypeVal (C := C) (D := D) hCA hne
  obtain ⟨hcofan⟩ := nonempty_isColimit_cofan_of_mem_serreFibrations (p := restrictOver p A)
    (C := Subtype.val ⁻¹' C) (D := Subtype.val ⁻¹' D) (A := Subtype.val ⁻¹' A)
    (fun m j ↦ by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_preimage, hε m j z (sphere_subset_closedBall hz)]
      exact hD _ _ (mem_image_of_mem _ hz))
    (preimage_mono hCA) hp R
    (fun m ↦ (hA m).of_iso
      (TopPair.singularHomologyMapIso _ (preimagePairIso p hCA subset_rfl) m))
    (e.trans (Equiv.sigmaCongrRight fun m ↦ (ε m).symm)) (fun i ↦ corestrict (g i) (hgA i))
    (S := S) (fun i y ↦ hgA i y) (fun i y hy ↦ hgS i hy) (fun i ↦ by
      obtain ⟨cw, j, hj, huniq, h⟩ := hU i
      refine ⟨cw, j, hj, huniq, fun z hz ↦ Subtype.ext ((h z hz).trans ?_)⟩
      exact (hε _ ((ε _).symm (e i).snd) z hz).symm ▸ by rw [Equiv.apply_symm_apply]) k
  have hcofan' := Cofan.isColimitOfEquiv _ hcofan (Equiv.refl ι) fun i ↦
    TopPair.singularHomologyMapIso (ModuleCat.of R R) (pullbackPairIso p (g i) (hgA i) (S i)) k
  refine ⟨hcofan'.ofIsoColimit (Cofan.ext
    (TopPair.singularHomologyMapIso (ModuleCat.of R R) (preimagePairIso p hDA subset_rfl) k)
      fun i ↦ ?_)⟩
  -- The composites pass through pairs over `A` which agree only after unfolding, so they are pasted
  -- as terms.
  exact (Category.assoc _ _ _).trans <|
    (whisker_eq _ (TopPair.singularHomologyMap_comp _ _ _ _).symm).trans <|
      (TopPair.singularHomologyMap_comp _ _ _ _).symm.trans <|
        congrArg (TopPair.singularHomologyMap · (ModuleCat.of R R) k)
          (pullbackPairIso_hom_comp_pullbackPreimagePairMap (g i) hDA (hgA i) (hgS i))

end BaseChange

end TopCat

end TauCeti
