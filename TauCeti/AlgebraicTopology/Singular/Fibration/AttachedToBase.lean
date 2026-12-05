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

## Main definitions

* `TauCeti.TopCat.preimageSkeletonBasePair`: the pair `(p⁻¹(Xⁿ⁻¹), p⁻¹(D))`.
* `TauCeti.TopCat.preimageComplexBasePair`: the pair `(p⁻¹(C), p⁻¹(D))`.
* `TauCeti.TopCat.cellDiskPullbackBasePairMap`,
  `TauCeti.TopCat.cellDiskPullbackComplexBasePairMap`: the projections from the pullback over a
  cell attached along the base into these pairs.

## Main results

* `TauCeti.TopCat.isColimitCofanSingularHomologyPreimageSkeletonBasePair`: the pullbacks over the
  cells of dimension below `n` give the relative homology of `(p⁻¹(Xⁿ⁻¹), p⁻¹(D))`.
* `TauCeti.TopCat.isColimitCofanSingularHomologyPreimageComplexBasePair`: for a
  finite-dimensional complex, the pullbacks over all cells give that of `(p⁻¹(C), p⁻¹(D))`.
* `TauCeti.TopCat.isZero_singularHomology_cellDiskPullbackPair`: the pullback over an `m`-cell has
  no relative homology below degree `m`.
* `TauCeti.TopCat.preimageComplexBasePairSingularHomologyIsoSigma`:
  `Hₖ(p⁻¹(C), p⁻¹(D)) ≅ ⨁_{dim j ≤ k} Hₖ₋dim j(p⁻¹(χⱼ(0)))`.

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
/-- The characteristic map of an `m`-cell on the lifted closed ball sends the boundary sphere into
the frontier of the cell. -/
lemma cellULiftMap_mem_cellFrontier {m : ℕ} (j : cell C m)
    {x : closedBall (0 : ULift.{u} (Fin m → ℝ)) 1}
    (hx : (x : ULift.{u} (Fin m → ℝ)) ∈ sphere (0 : ULift.{u} (Fin m → ℝ)) 1) :
    cellULiftMap C m j x ∈ cellFrontier m j := by
  rw [cellULiftMap_apply]
  refine mem_image_of_mem _ ?_
  rw [mem_sphere_zero_iff_norm, ULift.norm_down]
  exact mem_sphere_zero_iff_norm.1 hx

/-- A point of the pullback over an `m`-cell lies over `Xⁿ⁻¹` for every `n > m`. -/
lemma cellDiskPullback_mem_preimage_skeletonLT {m n : ℕ} (hmn : m < n) (j : cell C m)
    (x : (cellDiskPullbackPair p C m j).fst) :
    x.val.snd ∈ p ⁻¹' (skeletonLT C (n : ℕ∞) : Set B) := by
  rw [mem_preimage, ← x.property]
  exact skeletonLT_mono (by exact_mod_cast hmn) (cellULiftMap_mem_skeletonLT_succ j x.val.fst)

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

variable (hp : serreFibrations p) (R : Type u) [Ring R]
include hp

omit [T2Space B] in
/-- **The pullback over an `m`-cell has no relative homology below degree `m`.** -/
theorem isZero_singularHomology_cellDiskPullbackPair (M : ModuleCat.{u} R) {m k : ℕ}
    (j : cell C m) (hk : k < m) : IsZero ((cellDiskPullbackPair p C m j).singularHomology M k) :=
  isZero_singularHomology_preimage_sphere M
    (mem_serreFibrations_pullbackFst hp (cellULiftMap C m j)) (by simpa using hk)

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

/-- The relative homology of the pullback over an `m`-cell in degree `k ≥ m` is the homology of
the fibre over the centre of the cell in degree `k - m`. -/
def cellDiskPullbackPairSingularHomologyIsoSub {m k : ℕ} (j : cell C m) (hmk : m ≤ k) :
    (cellDiskPullbackPair p C m j).singularHomology (ModuleCat.of R R) k ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (k - m)).obj
        (ModuleCat.of R R)).obj (_root_.TopCat.of (p ⁻¹' {map m j 0} : Set E)) :=
  eqToIso (congrArg ((cellDiskPullbackPair p C m j).singularHomology (ModuleCat.of R R))
      (Nat.sub_add_cancel hmk).symm) ≪≫
    cellDiskPullbackPairSingularHomologyIso hp R m (k - m) j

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
  (Cofan.isColimitOfEquiv _ (Cofan.isColimitRestrictOfIsZero _
      (isColimitCofanSingularHomologyPreimageComplexBasePair hp R hD k) {c | c.fst ≤ k}
      fun c hc ↦ isZero_singularHomology_cellDiskPullbackPair hp R (ModuleCat.of R R) c.snd
        (not_le.1 hc))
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

end TopCat

end TauCeti
