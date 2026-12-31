/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Hyperplane
public import TauCeti.Geometry.Convex.Tessellation.Basic
import TauCeti.Analysis.Convex.Polyhedron.SignCell.Component
import TauCeti.Analysis.Convex.Polyhedron.SignCell.Face
import TauCeti.Topology.Algebra.Module.LocallyContractible

/-!
# Hyperplane tessellations

The *cells* of a set `S` of subsets of a topological space, in the applications a set of affine
hyperplanes, are the closures of the connected components of the complement of the union of `S`.
Since cells of tessellations are nonempty compact sets, `TauCeti.hyperplaneCells S` consists of the
compact ones among these closures.

A hyperplane is given here as the zero set of a continuous affine function; the empty set is
allowed, and it is the zero set of a nonzero constant. If the hyperplanes of `S` are locally finite,
none of them is the whole space, and all the closures above are compact, then the cells form a
tessellation. Any two cells of a set of hyperplanes meet in an exposed subset of each, that is, the
cells are face-to-face; for this no local finiteness is needed.

Two points of the complement lie in the same component exactly when they lie on the same side of
every hyperplane. So a cell is an intersection of closed half-spaces, and two cells meet in the part
of either of them that lies on all the hyperplanes separating them.

## Main definitions

* `TauCeti.hyperplaneCells S`: the compact closures of the connected components of the complement of
  the union of `S`.

## Main results

* `TauCeti.isTessellation_hyperplaneCells`: in a real topological vector space, the cells of a
  locally finite set of hyperplanes, none of them the whole space, form a tessellation if the
  closures of all components of the complement are compact.
* `TauCeti.isTessellation_hyperplaneCells_of_isBounded`: the same in a proper seminormed space,
  such as a finite-dimensional normed one, if all components of the complement are bounded.
* `TauCeti.isFaceToFace_hyperplaneCells`: in a real seminormed space, the cells of any set of
  hyperplanes are face-to-face.
* `TauCeti.isTessellation_hyperplaneCells_image_hyperplane` and
  `TauCeti.isFaceToFace_hyperplaneCells_image_hyperplane`: the same for a set of hyperplanes
  `{x | ⟪x, u⟫ = τ}` of a real inner product space, given by their parameters `(u, τ)`.
* `TauCeti.hyperplaneCells_image_homeomorph`: a homeomorphism carries the cells of `S` to the cells
  of the image of `S`.

## References

* R. Schneider, W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, §10.3, pp. 484–487.
-/

public section

noncomputable section

universe u

open Set TopologicalSpace

namespace TauCeti

open TauCeti.Convex

section TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set (Set X)}

/-- The **cells** of a set `S` of hyperplanes, or of any subsets of a topological space: the
nonempty compact sets that are the closure of a connected component of the complement of the union
of `S`. A component whose closure is not compact gives no cell. -/
def hyperplaneCells (S : Set (Set X)) : Set (NonemptyCompacts X) :=
  {K | ∃ x ∉ ⋃₀ S, (K : Set X) = closure (connectedComponentIn (⋃₀ S)ᶜ x)}

/-- A nonempty compact set is a cell of `S` exactly when it is the closure of the component of some
point in the complement of the union of `S`. -/
theorem mem_hyperplaneCells {K : NonemptyCompacts X} :
    K ∈ hyperplaneCells S ↔ ∃ x ∉ ⋃₀ S, (K : Set X) = closure (connectedComponentIn (⋃₀ S)ᶜ x) :=
  Iff.rfl

/-- There are no cells if the whole space is a member of `S`. -/
theorem hyperplaneCells_eq_empty_of_univ_mem (hS : univ ∈ S) : hyperplaneCells S = ∅ :=
  eq_empty_of_forall_notMem fun _ hK ↦
    let ⟨x, hx, _⟩ := mem_hyperplaneCells.1 hK
    hx (mem_sUnion_of_mem (mem_univ x) hS)

/-- The empty set of hyperplanes of a connected space has the whole space as its only cell if the
space is compact, and no cell otherwise. -/
@[simp]
theorem hyperplaneCells_empty [PreconnectedSpace X] :
    hyperplaneCells (∅ : Set (Set X)) = {K : NonemptyCompacts X | (K : Set X) = univ} := by
  ext K
  simp only [mem_hyperplaneCells, sUnion_empty, compl_empty, connectedComponentIn_univ,
    PreconnectedSpace.connectedComponent_eq_univ, closure_univ, mem_ofPred_eq, notMem_empty,
    not_false_eq_true, true_and, exists_const_iff, and_iff_right_iff_imp]
  exact fun _ ↦ K.nonempty.to_type

/-- A homeomorphism carries the cells of `S` to the cells of the image of `S`. -/
theorem hyperplaneCells_image_homeomorph (e : X ≃ₜ Y) (S : Set (Set X)) :
    hyperplaneCells (image e '' S) = (fun K ↦ K.map e e.continuous) '' hyperplaneCells S := by
  have hU : (⋃₀ (image e '' S))ᶜ = e '' (⋃₀ S)ᶜ := by
    rw [image_compl_eq e.bijective, image_sUnion]
  have hcl {x : X} (hx : x ∉ ⋃₀ S) :
      closure (connectedComponentIn (⋃₀ (image e '' S))ᶜ (e x)) =
        e '' closure (connectedComponentIn (⋃₀ S)ᶜ x) := by
    rw [hU, ← e.image_connectedComponentIn hx, e.image_closure]
  ext K
  simp only [mem_image, mem_hyperplaneCells]
  constructor
  · rintro ⟨y, hy, hK⟩
    obtain ⟨x, hx, rfl⟩ : y ∈ e '' (⋃₀ S)ᶜ := hU ▸ hy
    refine ⟨K.map e.symm e.symm.continuous, ⟨x, hx, ?_⟩, ?_⟩
    · rw [NonemptyCompacts.coe_map, hK, hcl hx, image_image]
      simp
    · exact NonemptyCompacts.ext (by simp [image_image])
  · rintro ⟨K, ⟨x, hx, hK⟩, rfl⟩
    refine ⟨e x, ?_, by rw [NonemptyCompacts.coe_map, hK, hcl hx]⟩
    rw [← mem_compl_iff, hU]
    exact mem_image_of_mem e hx

end TopologicalSpace

section TopologicalVectorSpace

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- A set of zero sets of continuous affine functions is the range of an injective family of zero
sets. -/
private theorem exists_eq_range_setOf_eq_zero {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {S : Set (Set E)}
    (hS : ∀ H ∈ S, ∃ g : E →ᴬ[ℝ] ℝ, H = {x | g x = 0}) :
    ∃ (ι : Type u) (g : ι → E →ᴬ[ℝ] ℝ), Function.Injective (fun i ↦ {x | g i x = 0}) ∧
      S = range fun i ↦ {x | g i x = 0} := by
  choose g hg using fun H : S ↦ hS H H.property
  have hg' : (fun H ↦ {x | g H x = 0}) = ((↑) : S → Set E) := (funext hg).symm
  exact ⟨S, g, hg' ▸ Subtype.val_injective, by rw [hg', Subtype.range_coe]⟩

omit [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- The complement of the union of the zero sets of an affine family. -/
private theorem compl_sUnion_range_setOf_eq_zero (g : ι → E →ᴬ[ℝ] ℝ) :
    (⋃₀ range fun i ↦ {x | g i x = 0})ᶜ = {x | ∀ i, g i x ≠ 0} := by
  ext x
  simp

/-- The cells of the zero sets of an affine family are the nonempty compact sets that are the
closure of a sign cell with no zero sign. -/
private theorem mem_hyperplaneCells_range_iff {g : ι → E →ᴬ[ℝ] ℝ} {K : NonemptyCompacts E} :
    K ∈ hyperplaneCells (range fun i ↦ {x | g i x = 0}) ↔
      ∃ σ : ι → SignType, (∀ i, σ i ≠ 0) ∧ (K : Set E) = closure (signCell g σ) := by
  simp only [mem_hyperplaneCells, ← mem_compl_iff, compl_sUnion_range_setOf_eq_zero]
  constructor
  · rintro ⟨x, hx, hK⟩
    exact ⟨_, fun i ↦ sign_ne_zero.2 (hx i), by
      rw [hK, connectedComponentIn_setOf_forall_ne_zero hx]⟩
  · rintro ⟨σ, hσ, hK⟩
    obtain ⟨x, hx⟩ := closure_nonempty_iff.1 (hK ▸ K.nonempty)
    obtain rfl : (fun i ↦ SignType.sign (g i x)) = σ := funext (mem_signCell.1 hx)
    have hx0 : ∀ i, g i x ≠ 0 := fun i ↦ sign_ne_zero.1 (hσ i)
    exact ⟨x, hx0, by rw [hK, connectedComponentIn_setOf_forall_ne_zero hx0]⟩

/-- The cells of the zero sets of an affine family form a tessellation if the zero sets are locally
finite, no function vanishes identically, and the sign cells with no zero sign have compact
closures. -/
private theorem isTessellation_hyperplaneCells_range {g : ι → E →ᴬ[ℝ] ℝ}
    (hg : LocallyFinite fun i ↦ {x | g i x = 0}) (hne : ∀ i, ∃ x, g i x ≠ 0)
    (hc : ∀ σ : ι → SignType, (∀ i, σ i ≠ 0) → IsCompact (closure (signCell g σ))) :
    IsTessellation (hyperplaneCells (range fun i ↦ {x | g i x = 0})) := by
  have : ContinuousNeg E := .of_continuousConstSMul ℝ E
  have : IsTopologicalAddGroup E := ⟨⟩
  have hcell (K : hyperplaneCells (range fun i ↦ {x | g i x = 0})) :=
    mem_hyperplaneCells_range_iff.1 K.property
  choose s hs hKs using hcell
  have hfin : LocallyFinite fun σ ↦ closure (signCell g σ) := (locallyFinite_signCell hg).closure
  have hint {σ : ι → SignType} (hσ : ∀ i, σ i ≠ 0) (hσne : (signCell g σ).Nonempty) :
      interior (closure (signCell g σ)) = signCell g σ := by
    have hopen := isOpen_signCell_of_locallyFinite hg hσ
    rw [(convex_signCell g σ).interior_closure_eq_interior_of_nonempty_interior
      (hopen.interior_eq.symm ▸ hσne), hopen.interior_eq]
  have hsne (K) : (signCell g (s K)).Nonempty :=
    closure_nonempty_iff.1 (hKs K ▸ K.val.nonempty)
  refine ⟨?_, fun K hK ↦ ?_, fun K hK ↦ ?_, ?_, fun K hK L hL hKL ↦ ?_⟩
  · simp only [hKs]
    refine hfin.comp_injective (g := s) fun K L hKL ↦ Subtype.ext (NonemptyCompacts.ext ?_)
    rw [hKs, hKs, hKL]
  · exact hKs ⟨K, hK⟩ ▸ (convex_signCell g _).closure
  · exact hKs ⟨K, hK⟩ ▸ (hint (hs _) (hsne ⟨K, hK⟩)).symm ▸ hsne _
  · refine eq_univ_of_forall fun x ↦ ?_
    -- The sign cells without a zero sign have a dense union and are locally finite.
    have hx : x ∈ closure (⋃ σ : {σ : ι → SignType // ∀ i, σ i ≠ 0}, signCell g σ) :=
      closure_mono (fun y hy ↦ mem_iUnion.2
        ⟨⟨_, fun i ↦ sign_ne_zero.2 (hy i)⟩, mem_signCell_sign g y⟩)
        (dense_setOf_forall_ne_zero hg hne x)
    have hfin' : LocallyFinite fun σ : {σ : ι → SignType // ∀ i, σ i ≠ 0} ↦ signCell g σ :=
      (locallyFinite_signCell hg).comp_injective Subtype.val_injective
    rw [hfin'.closure_iUnion] at hx
    obtain ⟨⟨σ, hσ⟩, hxσ⟩ := mem_iUnion.1 hx
    exact mem_biUnion (x := ⟨⟨_, hc σ hσ⟩, x, hxσ⟩)
      (mem_hyperplaneCells_range_iff.2 ⟨σ, hσ, rfl⟩) hxσ
  · dsimp only
    rw [hKs ⟨K, hK⟩, hKs ⟨L, hL⟩, hint (hs _) (hsne _), hint (hs _) (hsne _)]
    refine signCell_disjoint fun h ↦ hKL (NonemptyCompacts.ext ?_)
    rw [hKs ⟨K, hK⟩, hKs ⟨L, hL⟩, h]

/-- The cells of a locally finite set `S` of hyperplanes of a real topological vector space, none
of them the whole space, form a tessellation if the closure of every connected component of the
complement of their union is compact. A hyperplane is given as the zero set of a continuous affine
function, and the empty set is allowed. -/
theorem isTessellation_hyperplaneCells {S : Set (Set E)}
    (hS : ∀ H ∈ S, ∃ g : E →ᴬ[ℝ] ℝ, H = {x | g x = 0}) (huniv : univ ∉ S)
    (hfin : LocallyFinite fun H : S ↦ (H : Set E))
    (hc : ∀ x ∉ ⋃₀ S, IsCompact (closure (connectedComponentIn (⋃₀ S)ᶜ x))) :
    IsTessellation (hyperplaneCells S) := by
  obtain ⟨ι, g, hinj, rfl⟩ := exists_eq_range_setOf_eq_zero hS
  refine isTessellation_hyperplaneCells_range
    (hfin.comp_injective (g := rangeFactorization _) (rangeFactorization_injective.2 hinj))
    (fun i ↦ ?_) fun σ hσ ↦ ?_
  · by_contra! h
    exact huniv ⟨i, eq_univ_of_forall h⟩
  · rcases (signCell g σ).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    · obtain rfl : (fun i ↦ SignType.sign (g i x)) = σ := funext (mem_signCell.1 hx)
      have hx0 : ∀ i, g i x ≠ 0 := fun i ↦ sign_ne_zero.1 (hσ i)
      simp only [← mem_compl_iff, compl_sUnion_range_setOf_eq_zero] at hc
      rw [← connectedComponentIn_setOf_forall_ne_zero hx0]
      exact hc x hx0

end TopologicalVectorSpace

/-- The cells of a locally finite set `S` of hyperplanes of a proper real seminormed space, none of
them the whole space, form a tessellation if every connected component of the complement of their
union is bounded. Finite-dimensional normed spaces are proper. -/
theorem isTessellation_hyperplaneCells_of_isBounded {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {S : Set (Set E)}
    (hS : ∀ H ∈ S, ∃ g : E →ᴬ[ℝ] ℝ, H = {x | g x = 0}) (huniv : univ ∉ S)
    (hfin : LocallyFinite fun H : S ↦ (H : Set E))
    (hb : ∀ x ∉ ⋃₀ S, Bornology.IsBounded (connectedComponentIn (⋃₀ S)ᶜ x)) :
    IsTessellation (hyperplaneCells S) :=
  isTessellation_hyperplaneCells hS huniv hfin fun x hx ↦ (hb x hx).isCompact_closure

/-- Any two cells of a set of hyperplanes of a real seminormed space, locally finite or not, meet in
an exposed subset of each: the cells are face-to-face. A hyperplane is given as the zero set of a
continuous affine function. -/
theorem isFaceToFace_hyperplaneCells {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (Set E)} (hS : ∀ H ∈ S, ∃ g : E →ᴬ[ℝ] ℝ, H = {x | g x = 0}) :
    IsFaceToFace (hyperplaneCells S) := by
  obtain ⟨ι, g, -, rfl⟩ := exists_eq_range_setOf_eq_zero hS
  rw [isFaceToFace_iff]
  intro K hK L hL
  obtain ⟨σ, -, hKσ⟩ := mem_hyperplaneCells_range_iff.1 hK
  obtain ⟨τ, -, hLτ⟩ := mem_hyperplaneCells_range_iff.1 hL
  rw [closure_signCell (closure_nonempty_iff.1 (hKσ ▸ K.nonempty))] at hKσ
  rw [closure_signCell (closure_nonempty_iff.1 (hLτ ▸ L.nonempty))] at hLτ
  rw [hLτ, hKσ]
  exact isExposed_weakSignCell_inter (hKσ ▸ K.isCompact.isSeparable)

section InnerProductSpace

/-- The cells of the hyperplanes `{x | ⟪x, u⟫ = τ}` with parameters `(u, τ)` in `A`, in a real inner
product space, form a tessellation if these hyperplanes are locally finite, `(0, 0) ∉ A`, and the
closure of every connected component of the complement of their union is compact. -/
theorem isTessellation_hyperplaneCells_image_hyperplane {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : Set (E × ℝ)} (h0 : 0 ∉ A)
    (hfin : LocallyFinite fun H : hyperplane '' A ↦ (H : Set E))
    (hc : ∀ x ∉ ⋃₀ (hyperplane '' A),
      IsCompact (closure (connectedComponentIn (⋃₀ (hyperplane '' A))ᶜ x))) :
    IsTessellation (hyperplaneCells (hyperplane '' A)) :=
  isTessellation_hyperplaneCells
    (forall_mem_image.2 fun p _ ↦ exists_hyperplane_eq_setOf_continuousAffineMap_eq_zero p)
    (fun ⟨_, hp, h⟩ ↦ h0 (hyperplane_eq_univ_iff.1 h ▸ hp)) hfin hc

/-- The cells of any set of hyperplanes `{x | ⟪x, u⟫ = τ}` of a real inner product space, or of a
space with a degenerate inner product, are face-to-face. -/
theorem isFaceToFace_hyperplaneCells_image_hyperplane {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Set (E × ℝ)) :
    IsFaceToFace (hyperplaneCells (hyperplane '' A)) :=
  isFaceToFace_hyperplaneCells
    (forall_mem_image.2 fun p _ ↦ exists_hyperplane_eq_setOf_continuousAffineMap_eq_zero p)

end InnerProductSpace

end TauCeti
