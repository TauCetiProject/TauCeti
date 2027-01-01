/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Products
public import TauCeti.AlgebraicTopology.Cellular.AttachCells
public import TauCeti.Topology.CWComplex.Abstract.CellAttachment
import Mathlib.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Category.ModuleCat.Colimits

/-!
# The homology of a cell attachment in the dimension of the cells and the one below

Let `Y` be obtained from a Hausdorff space `X` by attaching `(n + 1)`-cells along maps
`φ i : Sⁿ → X`, and let `f : X → Y` be the inclusion. With coefficients in a ring `R`, the map
`f_* : Hₙ(X; R) → Hₙ(Y; R)` is surjective
(`TauCeti.surjective_singularHomologyMap_cellAttachmentIncl`), and its kernel is the submodule
spanned by the classes `(φ i)_*[Sⁿ]` of the attaching spheres
(`TauCeti.ker_singularHomologyMap_cellAttachmentIncl`). Here `[Sⁿ]` is the standard generator of
the reduced homology of the sphere, included in its ordinary homology. So
`Hₙ(Y; R) ≅ Hₙ(X; R) ⧸ ⟨(φ i)_*[Sⁿ]⟩`: attaching cells kills exactly the homology classes of their
attaching spheres.

In the dimension `n + 1` of the cells, for a module `N` of coefficients, if `Hₙ₊₁(X; N)` and
`Hₙ(X; N)` vanish, then `Hₙ₊₁(Y; N)` is the coproduct of one copy of `N` for each attached cell
(`TauCeti.nonempty_singularHomology_cellAttachment_iso_sigma`); for `N = R` it is free on the
cells. If only `Hₙ₊₁(X; N)` vanishes, `Hₙ₊₁(Y; N)` still embeds into that coproduct
(`TauCeti.exists_mono_singularHomology_cellAttachment_sigma`). So, still assuming that
`Hₙ₊₁(X; N)` vanishes, for finitely many cells and Noetherian `N` the module `Hₙ₊₁(Y; N)` is
Noetherian (`TauCeti.isNoetherian_singularHomology_cellAttachment`). Under the same vanishing
hypothesis, for a free module `N` over a ring `R` with the strong rank condition, the rank of
`Hₙ₊₁(Y; N)` is at most the cardinality of the set of cells times the rank of `N`
(`TauCeti.rank_singularHomology_cellAttachment_le`), and for finitely many cells and finite free
`N` its `finrank` is at most their number times the `finrank` of `N`
(`TauCeti.finrank_singularHomology_cellAttachment_le`).

The proof uses the long exact sequence of the pair `(Y, X)`. The relative homology `Hₙ(Y, X)`
vanishes (`HomotopicalAlgebra.AttachCells.isZero_singularHomology_topPairOf_of_ne`), and
`Hₙ₊₁(Y, X)` is the coproduct of the relative homology of the cells
(`TauCeti.singularHomologyCellAttachmentPairIso`). By naturality, the
connecting morphism `Hₙ₊₁(Y, X) → Hₙ(X)` is given on the `i`-th cell by the connecting morphism of
`(Dⁿ⁺¹, Sⁿ)` followed by `(φ i)_*`. So its range, which is the kernel of `Hₙ(X) → Hₙ(Y)`, is spanned
by the attaching spheres; with coefficients in a module `M`, it is a sum of images of
`Hₙ₊₁(Dⁿ⁺¹, Sⁿ; M)` (`TauCeti.ker_singularHomologyMap_cellAttachmentIncl_eq_iSup`). In degree
`n + 1`, the same sequence maps `Hₙ₊₁(Y)` to `Hₙ₊₁(Y, X)`: vanishing of `Hₙ₊₁(X)` makes this map an
embedding, and vanishing of `Hₙ(X)` as well makes it an isomorphism.

## Main definitions

* `TauCeti.cellAttachmentPairMap`: a cell as a map of pairs `(Dⁿ, Sⁿ⁻¹) → (Y, X)`.
* `TauCeti.singularHomologyCellAttachmentPairIso`: for `n`-cells, `Hₙ(Y, X; N)` is the coproduct of
  one copy of `N` for each cell, for `N` in an abelian category with exact coproducts.

## Main results

* `TauCeti.surjective_singularHomologyMap_cellAttachmentIncl`: `Hₙ(X) → Hₙ(Y)` is onto.
* `TauCeti.ker_singularHomologyMap_cellAttachmentIncl_eq_iSup`: with coefficients in any module,
  its kernel is the sum of the images of the relative homology of the cells.
* `TauCeti.ker_singularHomologyMap_cellAttachmentIncl_le`: hence every class in the kernel is a sum
  of images of classes of the attaching spheres.
* `TauCeti.ker_singularHomologyMap_cellAttachmentIncl`: for coefficients in `R`, its kernel is
  spanned by the classes of the attaching spheres.
* `TauCeti.nonempty_singularHomology_cellAttachment_iso_sigma`: if `Hₙ₊₁(X; N)` and `Hₙ(X; N)`
  vanish, `Hₙ₊₁(Y; N)` is the coproduct of one copy of `N` for each cell.
* `TauCeti.exists_mono_singularHomology_cellAttachment_sigma`: if `Hₙ₊₁(X; N)` vanishes,
  `Hₙ₊₁(Y; N)` embeds into the coproduct of one copy of `N` for each cell.
* `TauCeti.isNoetherian_singularHomology_cellAttachment`: for finitely many attached cells and
  Noetherian coefficients `N`, if `Hₙ₊₁(X; N)` vanishes, `Hₙ₊₁(Y; N)` is a Noetherian module.
* `TauCeti.rank_singularHomology_cellAttachment_le`: for a free module `N` over a ring with the
  strong rank condition, if `Hₙ₊₁(X; N)` vanishes, the rank of `Hₙ₊₁(Y; N)` is at most the
  cardinality of the set of cells times the rank of `N`.
* `TauCeti.finrank_singularHomology_cellAttachment_le`: for finitely many attached cells and a
  finite free module `N` over a ring with the strong rank condition, if `Hₙ₊₁(X; N)` vanishes,
  the `finrank` of `Hₙ₊₁(Y; N)` is at most the number of cells times the `finrank` of `N`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Lemma 2.34 and the cellular boundary formula.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TauCeti

/-! ### The relative homology of a cell attachment -/

section Pair

variable {X : TopCat.{w}} {ι : Type w} {n : ℕ} (φ : ι → (TopCat.diskBoundary.{w} n ⟶ X))

/-- The `i`-th cell of a cell attachment, as a map from the pair of the disk and its boundary sphere
to the pair `(Y, X)`. -/
def cellAttachmentPairMap (i : ι) :
    diskBoundaryPair.{w} n ⟶
      TopPair.of (cellAttachmentIncl φ) (isClosedEmbedding_cellAttachmentIncl φ).isEmbedding :=
  TopPair.ofHom (cellAttachmentCell φ i) (φ i) (cellAttachment_boundary φ i)

/-- On the disk, `cellAttachmentPairMap φ i` is the characteristic map of the cell. -/
@[simp]
lemma cellAttachmentPairMap_fst (i : ι) :
    TopPair.Hom.fst (cellAttachmentPairMap φ i) = cellAttachmentCell φ i :=
  (rfl)

/-- On the boundary sphere, `cellAttachmentPairMap φ i` is the attaching map of the cell. -/
@[simp]
lemma cellAttachmentPairMap_snd (i : ι) : TopPair.Hom.snd (cellAttachmentPairMap φ i) = φ i :=
  (rfl)

variable [T2Space X] {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
  [HasExactColimitsOfShape (Discrete ι) A] (N : A)

private lemma isIso_sigmaDesc_singularHomologyMap_cellAttachmentPairMap :
    IsIso (Sigma.desc fun i ↦ TopPair.singularHomologyMap (cellAttachmentPairMap φ i) N n) :=
  -- The index type of the cells of `cellAttachmentAttachCells φ` is `ι` by definition.
  (cellAttachmentAttachCells φ).isIso_sigmaDesc_singularHomologyMap _ N (Equiv.refl ι)
    (cellAttachmentPairMap φ) fun i ↦
      (cellAttachmentPairMap_fst φ i).trans (cellAttachmentAttachCells_cell φ i).symm

/-- **The relative homology of a cell attachment**: if `Y` is obtained from a Hausdorff space `X` by
attaching `n`-cells, then `Hₙ(Y, X; N)` is the coproduct of one copy of `N` for each attached cell.
Coproducts indexed by the cells must be exact in the coefficient category. -/
def singularHomologyCellAttachmentPairIso :
    (TopPair.of (cellAttachmentIncl φ)
      (isClosedEmbedding_cellAttachmentIncl φ).isEmbedding).singularHomology N n ≅
        ∐ fun _ : ι ↦ N :=
  have := isIso_sigmaDesc_singularHomologyMap_cellAttachmentPairMap φ N
  (asIso (Sigma.desc fun i ↦ TopPair.singularHomologyMap (cellAttachmentPairMap φ i) N n)).symm ≪≫
    Sigma.mapIso fun _ ↦ singularHomologyDiskBoundaryPairIso N n

/-- The summand of the `i`-th cell in `Hₙ(Y, X; N)` is the image of `Hₙ(Dⁿ, Sⁿ⁻¹; N) ≅ N` under the
cell. -/
@[reassoc (attr := simp)]
lemma ι_singularHomologyCellAttachmentPairIso_inv (i : ι) :
    Sigma.ι (fun _ : ι ↦ N) i ≫ (singularHomologyCellAttachmentPairIso φ N).inv =
      (singularHomologyDiskBoundaryPairIso N n).inv ≫
        TopPair.singularHomologyMap (cellAttachmentPairMap φ i) N n := by
  simp [singularHomologyCellAttachmentPairIso]

end Pair

variable {X : TopCat.{w}} [T2Space X] {ι : Type w} {n : ℕ}
  (φ : ι → (TopCat.diskBoundary.{w} (n + 1) ⟶ X)) (R : Type w) [Ring R]

/-! ### Homology in the dimension below the cells -/

open AlgebraicTopology

variable {R} in
/-- **Attaching `(n + 1)`-cells is onto on `Hₙ`.** The inclusion `X → Y` of a Hausdorff space into
the space obtained by attaching `(n + 1)`-cells induces a surjection on `Hₙ(-; M)` for every module
`M` of coefficients. -/
theorem surjective_singularHomologyMap_cellAttachmentIncl (M : ModuleCat.{w} R) :
    Function.Surjective
      (((singularHomologyFunctor (ModuleCat.{w} R) n).obj M).map (cellAttachmentIncl φ)).hom := by
  rw [singularHomologyFunctor_obj_map]
  exact (ModuleCat.epi_iff_surjective _).1 <|
    (TopPair.of (cellAttachmentIncl φ)
      (isClosedEmbedding_cellAttachmentIncl φ).isEmbedding).epi_homologyMap_map_of_isZero _
        ((cellAttachmentAttachCells φ).isZero_singularHomology_topPairOf_of_ne _ _
          -- The index type of the cells of `cellAttachmentAttachCells φ` is `ι` by definition.
          (Equiv.refl ι) n.lt_succ_self.ne)

variable {R} in
/-- **The homology killed by attaching cells comes from the boundaries of the disks.** For every
module `M` of coefficients, the kernel of the map `Hₙ(X; M) → Hₙ(Y; M)` induced by attaching
`(n + 1)`-cells along the maps `φ i` to a Hausdorff space `X` is the sum of the images of
`Hₙ₊₁(Dⁿ⁺¹, Sⁿ; M)` under the connecting morphism to `Hₙ(Sⁿ; M)` followed by `(φ i)_*`. -/
theorem ker_singularHomologyMap_cellAttachmentIncl_eq_iSup (M : ModuleCat.{w} R) :
    LinearMap.ker (((singularHomologyFunctor (ModuleCat.{w} R) n).obj M).map
        (cellAttachmentIncl φ)).hom =
      ⨆ i, LinearMap.range ((diskBoundaryPair.{w} (n + 1)).singularHomologyδ M (n + 1) n ≫
        SSet.homologyMap (TopCat.toSSet.map (φ i)) M n).hom := by
  let P := TopPair.of (cellAttachmentIncl φ) (isClosedEmbedding_cellAttachmentIncl φ).isEmbedding
  -- The images of the relative homology of the cells span that of the pair `(Y, X)`.
  let χ (i : ι) := TopPair.singularHomologyMap (cellAttachmentPairMap φ i) M (n + 1)
  have htop : ⨆ i, LinearMap.range (χ i).hom = ⊤ :=
    (discreteEquiv.symm.iSup_comp (g := fun i : Discrete ι ↦ LinearMap.range (χ i.as).hom)).trans <|
      ModuleCat.iSup_range_eq_top_of_isColimit <| Cofan.isColimitOfIsIsoSigmaDesc (Cofan.mk _ χ)
        (hc := isIso_sigmaDesc_singularHomologyMap_cellAttachmentPairMap φ M)
  rw [singularHomologyFunctor_obj_map]
  -- By exactness, the kernel is the range of the connecting morphism of the pair `(Y, X)`.
  refine (P.singularHomology_exact_subspace M (n + 1) n).moduleCat_range_eq_ker.symm.trans ?_
  rw [LinearMap.range_eq_map, ← htop, Submodule.map_iSup]
  refine iSup_congr fun i ↦ ?_
  -- On a cell, the connecting morphism is natural.
  have hδ : (diskBoundaryPair.{w} (n + 1)).singularHomologyδ M (n + 1) n ≫
      SSet.homologyMap (TopCat.toSSet.map (φ i)) M n = χ i ≫ P.singularHomologyδ M (n + 1) n := by
    rw [← TopPair.singularHomologyδ_naturality M (cellAttachmentPairMap φ i) (n + 1) n,
      cellAttachmentPairMap_snd]
  rw [hδ]
  -- The left side has the connecting morphism as a map of the short complex of the exact sequence,
  -- so `ModuleCat.hom_comp` does not rewrite the composite, and the lemma is applied as a term.
  exact (LinearMap.range_comp _ _).symm

variable {R} in
/-- **The homology killed by attaching cells comes from the attaching spheres.** If `Y` is obtained
from a Hausdorff space `X` by attaching `(n + 1)`-cells along maps `φ i : Sⁿ → X`, every class of
`Hₙ(X; M)` that dies in `Hₙ(Y; M)` is a sum of images of classes of the spheres under the `φ i`. -/
theorem ker_singularHomologyMap_cellAttachmentIncl_le (M : ModuleCat.{w} R) :
    LinearMap.ker (((singularHomologyFunctor (ModuleCat.{w} R) n).obj M).map
        (cellAttachmentIncl φ)).hom ≤
      ⨆ i, LinearMap.range
        (((singularHomologyFunctor (ModuleCat.{w} R) n).obj M).map (φ i)).hom := by
  rw [ker_singularHomologyMap_cellAttachmentIncl_eq_iSup]
  refine iSup_mono fun i ↦ ?_
  rw [singularHomologyFunctor_obj_map]
  -- The connecting morphism lands in the homology of the sphere only up to unfolding, so
  -- `ModuleCat.hom_comp` does not rewrite the composite, and the lemma is applied as a term.
  exact LinearMap.range_comp_le_range _ _

/-- **Attaching `(n + 1)`-cells kills exactly the attaching spheres in `Hₙ`.** The kernel of the
map `Hₙ(X; R) → Hₙ(Y; R)` induced by attaching `(n + 1)`-cells along the maps `φ i` to a
Hausdorff space `X` is the submodule spanned by the images `(φ i)_*[Sⁿ]` of the standard generator
of the homology of the sphere. -/
theorem ker_singularHomologyMap_cellAttachmentIncl :
    LinearMap.ker (((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).map
        (cellAttachmentIncl φ)).hom =
      Submodule.span R (Set.range fun i ↦
        (((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).map (φ i)).hom
          ((reducedSingularHomologyι (ModuleCat.of R R) n).app (TopCat.diskBoundary.{w} (n + 1))
            ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of R R) n).inv 1))) := by
  rw [ker_singularHomologyMap_cellAttachmentIncl_eq_iSup, Submodule.span_range_eq_iSup]
  refine iSup_congr fun i ↦ ?_
  rw [singularHomologyFunctor_obj_map]
  -- The relative homology of the disk is generated by the class whose boundary is the standard
  -- generator of the homology of the sphere.
  let e := (singularHomologyDiskBoundaryPairIso.{w} (ModuleCat.of R R) (n + 1)).symm.toLinearEquiv
  let g := (SSet.homologyMap (TopCat.toSSet.map (φ i)) (ModuleCat.of R R) n).hom
  have h := ConcreteCategory.congr_hom
    (singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ.{w} (ModuleCat.of R R) n) 1
  have hspan {N : Type w} [AddCommGroup N] [Module R N] (f : R →ₗ[R] N) :
      LinearMap.range f = Submodule.span R {f 1} := by
    rw [← LinearMap.range_toSpanSingleton]
    exact congrArg _ (LinearMap.ext_ring (by simp))
  -- The connecting morphism lands in the homology of the sphere only up to unfolding, so the
  -- equations are composed as terms.
  exact (LinearEquiv.range_comp e _).symm.trans <| (hspan _).trans <|
    congrArg (fun y ↦ Submodule.span R {g y}) h

/-! ### Homology in the dimension of the cells -/

/-- The comparison morphism from `Hₙ₊₁(Y; N)` to the relative homology `Hₙ₊₁(Y, X; N)` of the
cell attachment, read as the coproduct of one copy of `N` for each attached cell. -/
private def singularHomologyToSigma (N : ModuleCat.{w} R) :
    ((singularHomologyFunctor (ModuleCat.{w} R) (n + 1)).obj N).obj (cellAttachment φ) ⟶
      ∐ fun _ : ι ↦ N :=
  (TopPair.of _ (isClosedEmbedding_cellAttachmentIncl φ).isEmbedding).singularHomologyπ N (n + 1) ≫
    (singularHomologyCellAttachmentPairIso φ N).hom

/-- If `Hₙ₊₁(X; N)` vanishes, the comparison morphism from `Hₙ₊₁(Y; N)` to the coproduct of one
copy of `N` for each cell is a monomorphism. -/
private lemma mono_singularHomologyToSigma (N : ModuleCat.{w} R)
    (h₁ : IsZero (((singularHomologyFunctor (ModuleCat.{w} R) (n + 1)).obj N).obj X)) :
    Mono (singularHomologyToSigma φ R N) := by
  -- As `Hₙ₊₁(X; N)` vanishes, the map from the homology of `Y` to that of the pair is injective.
  -- The homology functor at `X` is the homology of `TopCat.toSSet.obj X` by definition.
  have hmono : Mono ((TopPair.of _ (isClosedEmbedding_cellAttachmentIncl φ).isEmbedding
      ).singularHomologyπ N (n + 1)) :=
    ((TopPair.of _ _).singularHomology_exact_space N (n + 1)).mono_g (h₁.eq_of_src _ _)
  -- The second factor is an isomorphism.
  exact mono_comp' hmono inferInstance

/-- **Attaching `(n + 1)`-cells to a space without homology in degrees `n` and `n + 1`.** For
every module `N` of coefficients, if `Hₙ₊₁(X; N)` and `Hₙ(X; N)` vanish, for instance if `X` is a
point and `n ≥ 1`, then `Hₙ₊₁(Y; N)` is the coproduct of one copy of `N` for each attached cell.
For `N = R` this says that `Hₙ₊₁(Y; R)` is free on the attached cells. -/
theorem nonempty_singularHomology_cellAttachment_iso_sigma (N : ModuleCat.{w} R)
    (h₁ : IsZero (((singularHomologyFunctor (ModuleCat.{w} R) (n + 1)).obj N).obj X))
    (h₀ : IsZero (((singularHomologyFunctor (ModuleCat.{w} R) n).obj N).obj X)) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{w} R) (n + 1)).obj N).obj
      (cellAttachment φ) ≅ ∐ fun _ : ι ↦ N) := by
  -- As `Hₙ(X; N)` vanishes, the map from the homology of `Y` to that of the pair `(Y, X)` is onto;
  -- it is injective as `Hₙ₊₁(X; N)` vanishes. As above, `h₀` is read on `TopCat.toSSet.obj X`.
  have hepi : Epi ((TopPair.of _ (isClosedEmbedding_cellAttachmentIncl φ).isEmbedding
      ).singularHomologyπ N (n + 1)) :=
    ((TopPair.of _ _).singularHomology_exact_relative N (n + 1) n).epi_f (h₀.eq_of_tgt _ _)
  have : Epi (singularHomologyToSigma φ R N) := epi_comp' hepi inferInstance
  have := mono_singularHomologyToSigma φ R N h₁
  have : IsIso (singularHomologyToSigma φ R N) := isIso_of_mono_of_epi _
  exact ⟨asIso (singularHomologyToSigma φ R N)⟩

/-- **Attaching `(n + 1)`-cells to a space without homology in degree `n + 1`.** For every module
`N` of coefficients, if `Hₙ₊₁(X; N)` vanishes, then `Hₙ₊₁(Y; N)` embeds into the coproduct of one
copy of `N` for each attached cell: its map to the relative homology `Hₙ₊₁(Y, X; N)`, which is
that coproduct, is a monomorphism. -/
theorem exists_mono_singularHomology_cellAttachment_sigma (N : ModuleCat.{w} R)
    (h₁ : IsZero (((singularHomologyFunctor (ModuleCat.{w} R) (n + 1)).obj N).obj X)) :
    ∃ f : ((singularHomologyFunctor (ModuleCat.{w} R) (n + 1)).obj N).obj (cellAttachment φ) ⟶
      ∐ fun _ : ι ↦ N, Mono f :=
  ⟨_, mono_singularHomologyToSigma φ R N h₁⟩

/-- The comparison morphism from `Hₙ₊₁(Y; N)` to the relative homology of the cell attachment,
read as the module `ι →₀ N` of finitely supported families indexed by the attached cells. -/
private def singularHomologyToFinsupp (N : ModuleCat.{w} R) :
    ((singularHomologyFunctor (ModuleCat.{w} R) (n + 1)).obj N).obj (cellAttachment φ) →ₗ[R]
      (ι →₀ N) :=
  (ModuleCat.coprodLinearEquivFinsupp.{w, w, w} N ι).toLinearMap ∘ₗ
    (singularHomologyToSigma φ R N).hom

/-- If `Hₙ₊₁(X; N)` vanishes, then `Hₙ₊₁(Y; N)` embeds linearly into `ι →₀ N`. -/
private lemma injective_singularHomologyToFinsupp (N : ModuleCat.{w} R)
    (h₁ : IsZero (((singularHomologyFunctor (ModuleCat.{w} R) (n + 1)).obj N).obj X)) :
    Function.Injective (singularHomologyToFinsupp φ R N) := by
  have := mono_singularHomologyToSigma φ R N h₁
  exact (ModuleCat.coprodLinearEquivFinsupp.{w, w, w} N ι).injective.comp
    ((ModuleCat.mono_iff_injective _).1 inferInstance)

/-- **Attaching finitely many `(n + 1)`-cells to a space without homology in degree `n + 1`.**
With coefficients in a Noetherian module `N`, for instance a Noetherian ring such as `ℤ` or a
field, if `Hₙ₊₁(X; N)` vanishes, then `Hₙ₊₁(Y; N)` is a Noetherian `R`-module; in particular it
is finitely generated, and so are all its submodules. -/
theorem isNoetherian_singularHomology_cellAttachment [Finite ι] (N : ModuleCat.{w} R)
    [IsNoetherian R N]
    (h₁ : IsZero (((singularHomologyFunctor (ModuleCat.{w} R) (n + 1)).obj N).obj X)) :
    IsNoetherian R (((singularHomologyFunctor (ModuleCat.{w} R) (n + 1)).obj N).obj
      (cellAttachment φ)) :=
  isNoetherian_of_injective ((Finsupp.linearEquivFunOnFinite R N ι).toLinearMap ∘ₗ
      singularHomologyToFinsupp φ R N)
    ((Finsupp.linearEquivFunOnFinite R N ι).injective.comp
      (injective_singularHomologyToFinsupp φ R N h₁))

/-- **Attaching `(n + 1)`-cells to a space without homology in degree `n + 1`.** With coefficients
in a free module `N` over a ring `R` with the strong rank condition, for instance `R` itself for
`R = ℤ` or a division ring, if `Hₙ₊₁(X; N)` vanishes, then the rank of `Hₙ₊₁(Y; N)` is at most
the cardinality of the set of attached cells times the rank of `N`. -/
theorem rank_singularHomology_cellAttachment_le [StrongRankCondition R] (N : ModuleCat.{w} R)
    [Module.Free R N]
    (h₁ : IsZero (((singularHomologyFunctor (ModuleCat.{w} R) (n + 1)).obj N).obj X)) :
    Module.rank R (((singularHomologyFunctor (ModuleCat.{w} R) (n + 1)).obj N).obj
      (cellAttachment φ)) ≤ Cardinal.mk ι * Module.rank R N :=
  (LinearMap.rank_le_of_injective _ (injective_singularHomologyToFinsupp φ R N h₁)).trans_eq
    (rank_finsupp' R N ι)

/-- **Attaching finitely many `(n + 1)`-cells to a space without homology in degree `n + 1`.**
With coefficients in a finite free module `N` over a ring `R` with the strong rank condition, for
instance `R` itself for `R = ℤ` or a division ring, if `Hₙ₊₁(X; N)` vanishes, then the `finrank`
of `Hₙ₊₁(Y; N)` is at most the number of attached cells times the `finrank` of `N`. -/
theorem finrank_singularHomology_cellAttachment_le [Finite ι] [StrongRankCondition R]
    (N : ModuleCat.{w} R) [Module.Free R N] [Module.Finite R N]
    (h₁ : IsZero (((singularHomologyFunctor (ModuleCat.{w} R) (n + 1)).obj N).obj X)) :
    Module.finrank R (((singularHomologyFunctor (ModuleCat.{w} R) (n + 1)).obj N).obj
      (cellAttachment φ)) ≤ Nat.card ι * Module.finrank R N :=
  Module.finrank_le_of_rank_le <| (rank_singularHomology_cellAttachment_le φ R N h₁).trans_eq <| by
    rw [Nat.cast_mul, Nat.cast_card, Module.finrank_eq_rank]

end TauCeti
