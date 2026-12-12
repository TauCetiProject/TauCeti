/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Matrix.BlockFractionalLinear
import TauCeti.Analysis.Matrix.PosDef

/-!
# The Siegel upper half space as a complex manifold

The Siegel upper half space `H_g` (`TauCeti.SiegelUpperHalfSpace`) is an open subset of the
complex vector space of symmetric `g × g` matrices. A symmetric matrix is determined by its
entries on and above the diagonal, so `H_g` embeds as an open subset of the coordinate space
`ℂ^{g(g+1)/2}` (`TauCeti.SiegelUpperHalfSpace.Coordinates`, indexed by
`TauCeti.upperTriangle`) by `Ω ↦ (Ω i j)_{i ≤ j}` (`TauCeti.SiegelUpperHalfSpace.upperEntries`).
The inverse on the image fills in the lower triangle by symmetry
(`TauCeti.SiegelUpperHalfSpace.ofUpperEntries`).

This file gives `H_g` the complex manifold structure of this single chart, as Mathlib does for the
upper half plane (`UpperHalfPlane`'s `ChartedSpace ℂ ℍ` instance), and proves:

* `TauCeti.SiegelUpperHalfSpace.isOpenEmbedding_upperEntries`: the chart is an open embedding;
  its image is the set of coordinates whose symmetric matrix lies in `H_g`.
* `TauCeti.SiegelUpperHalfSpace.contMDiff_upperEntries` and
  `TauCeti.SiegelUpperHalfSpace.contMDiff_of_contMDiff_upperEntries`: a map into `H_g` is
  holomorphic exactly when its upper-triangular entries are.
* `TauCeti.SiegelUpperHalfSpace.analyticAt_ofUpperEntries_apply`: the entries of the symmetric
  matrix with analytic upper-triangular entries are analytic; together with the chart this is how
  holomorphy of maps out of `H_g` is checked.
* The `ContMDiffConstSMul` instance: the integral symplectic group `Sp_{2g}(ℤ)` acts on `H_g` by
  holomorphic maps `Ω ↦ (A Ω + B)(C Ω + D)⁻¹`.

## References

* C. L. Siegel, *Symplectic geometry*, Amer. J. Math. 65 (1943), 1–86, §1 and §6.
* Christina Birkenhake and Herbert Lange, *Complex Abelian Varieties*, second edition,
  Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, §8.1.
-/

public section

open Matrix Set Topology

open scoped Manifold ContDiff

namespace TauCeti.SiegelUpperHalfSpace

variable {g : ℕ}

/-! ### Upper-triangular coordinates -/

/-- The coordinate space of the Siegel upper half space: the complex entries `Ω i j` with `i ≤ j`
of a symmetric `g × g` matrix, indexed by `TauCeti.upperTriangle g`. -/
abbrev Coordinates (g : ℕ) : Type := upperTriangle g → ℂ

/-- The entries on and above the diagonal of a complex `g × g` matrix. -/
def upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ) : Coordinates g :=
  fun p ↦ Ω p.val.1 p.val.2

/-- The symmetric `g × g` matrix with prescribed entries on and above the diagonal: the entry at
`(i, j)` is the coordinate at `(min i j, max i j)`. -/
def ofUpperEntries (u : Coordinates g) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun i j ↦ if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), (not_le.1 h).le⟩

@[simp]
theorem upperEntries_apply (Ω : Matrix (Fin g) (Fin g) ℂ) (p : upperTriangle g) :
    upperEntries Ω p = Ω p.val.1 p.val.2 :=
  (rfl)

theorem ofUpperEntries_apply (u : Coordinates g) (i j : Fin g) :
    ofUpperEntries u i j =
      if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), (not_le.1 h).le⟩ :=
  (rfl)

/-- On and above the diagonal, `ofUpperEntries u` has the prescribed entries. -/
theorem ofUpperEntries_apply_of_le (u : Coordinates g) {i j : Fin g} (h : i ≤ j) :
    ofUpperEntries u i j = u ⟨(i, j), h⟩ := by
  rw [ofUpperEntries_apply, dite_eq_left h]

/-- The matrix `ofUpperEntries u` is symmetric. -/
@[simp]
theorem transpose_ofUpperEntries (u : Coordinates g) : (ofUpperEntries u)ᵀ = ofUpperEntries u := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [transpose_apply, ofUpperEntries_apply, ofUpperEntries_apply, dite_eq_right (not_le.2 h),
      dite_eq_left h.le]
  · rfl
  · rw [transpose_apply, ofUpperEntries_apply, ofUpperEntries_apply, dite_eq_left h.le,
      dite_eq_right (not_le.2 h)]

/-- Reading off the upper-triangular entries of `ofUpperEntries u` recovers `u`. -/
@[simp]
theorem upperEntries_ofUpperEntries (u : Coordinates g) : upperEntries (ofUpperEntries u) = u := by
  ext p
  rw [upperEntries_apply, ofUpperEntries_apply_of_le u p.property]

/-- A symmetric matrix is recovered from its upper-triangular entries. -/
theorem ofUpperEntries_upperEntries {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : Ωᵀ = Ω) :
    ofUpperEntries (upperEntries Ω) = Ω := by
  ext i j
  rw [ofUpperEntries_apply]
  split_ifs with h
  · rfl
  · rw [upperEntries_apply, ← transpose_apply Ω i j, hΩ]

theorem continuous_upperEntries : Continuous (upperEntries (g := g)) :=
  continuous_pi fun p ↦ (continuous_apply p.val.2).comp (continuous_apply p.val.1)

theorem continuous_ofUpperEntries : Continuous (ofUpperEntries (g := g)) :=
  continuous_matrix fun i j ↦ by
    rw [funext fun u ↦ ofUpperEntries_apply u i j]
    split_ifs <;> exact continuous_apply _

/-- If the upper-triangular entries of a family of matrices are analytic, then so are all the
entries of the symmetric matrices they determine. -/
theorem analyticAt_ofUpperEntries_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → Coordinates g} {x : E} (hf : AnalyticAt ℂ f x) (i j : Fin g) :
    AnalyticAt ℂ (fun y ↦ ofUpperEntries (f y) i j) x := by
  simp only [ofUpperEntries_apply]
  split_ifs <;> exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt _ |>.comp hf

/-! ### The chart -/

/-- A coordinate vector lies in the image of the chart exactly when the symmetric matrix it
determines lies in the Siegel upper half space. -/
theorem mem_range_upperEntries_iff {u : Coordinates g} :
    u ∈ range (fun Ω : SiegelUpperHalfSpace g ↦ upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ)) ↔
      ofUpperEntries u ∈ SiegelUpperHalfSpace g := by
  constructor
  · rintro ⟨Ω, rfl⟩
    rw [ofUpperEntries_upperEntries (transpose_eq Ω.property)]
    exact Ω.property
  · intro hu
    exact ⟨⟨_, hu⟩, upperEntries_ofUpperEntries u⟩

/-- The image of the chart is open: positive definiteness of the imaginary part is an open
condition on real symmetric matrices. -/
theorem isOpen_range_upperEntries :
    IsOpen (range fun Ω : SiegelUpperHalfSpace g ↦
      upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ)) := by
  let f : Coordinates g → selfAdjoint (Matrix (Fin g) (Fin g) ℝ) := fun u ↦
    ⟨(ofUpperEntries u).map Complex.im, by
      rw [selfAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
        ← transpose_map, transpose_ofUpperEntries]⟩
  have hf : Continuous f :=
    ((continuous_id.matrix_map Complex.continuous_im).comp continuous_ofUpperEntries).subtype_mk _
  convert isOpen_setOfPred_posDef_selfAdjoint.preimage hf using 1
  ext u
  rw [mem_range_upperEntries_iff, mem_siegelUpperHalfSpace_iff, transpose_ofUpperEntries]
  exact and_iff_right rfl

/-- **The chart of the Siegel upper half space.** The map `Ω ↦ (Ω i j)_{i ≤ j}` is an open
embedding of `H_g` into `ℂ^{g(g+1)/2}`. -/
theorem isOpenEmbedding_upperEntries :
    IsOpenEmbedding fun Ω : SiegelUpperHalfSpace g ↦ upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ) :=
  have hc : Continuous fun Ω : SiegelUpperHalfSpace g ↦
      upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ) :=
    continuous_upperEntries.comp continuous_subtypeVal
  have hind : IsInducing fun Ω : SiegelUpperHalfSpace g ↦
      upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ) :=
    .of_comp hc continuous_ofUpperEntries <| by
      convert (IsInducing.subtypeVal : IsInducing (Subtype.val : SiegelUpperHalfSpace g → _))
        using 1
      exact funext fun Ω ↦ ofUpperEntries_upperEntries (transpose_eq Ω.property)
  ⟨⟨hind, fun Ω Ω' h ↦ Subtype.ext <| by
    rw [← ofUpperEntries_upperEntries (transpose_eq Ω.property),
      ← ofUpperEntries_upperEntries (transpose_eq Ω'.property)]
    exact congrArg ofUpperEntries h⟩, isOpen_range_upperEntries⟩

/-- The Siegel upper half space contains the base point `i·1`. -/
instance : Nonempty (SiegelUpperHalfSpace g) :=
  ⟨basePoint⟩

/-- The Siegel upper half space is locally compact, being homeomorphic to an open subset of
`ℂ^{g(g+1)/2}`. -/
instance : LocallyCompactSpace (SiegelUpperHalfSpace g) :=
  isOpenEmbedding_upperEntries.locallyCompactSpace

/-- **The complex charted space structure on `H_g`**, with the single chart
`Ω ↦ (Ω i j)_{i ≤ j}` (`TauCeti.SiegelUpperHalfSpace.isOpenEmbedding_upperEntries`). -/
noncomputable instance : ChartedSpace (Coordinates g) (SiegelUpperHalfSpace g) :=
  isOpenEmbedding_upperEntries.singletonChartedSpace

/-- **The Siegel upper half space is a complex manifold.** -/
instance : IsManifold 𝓘(ℂ, Coordinates g) ω (SiegelUpperHalfSpace g) :=
  isOpenEmbedding_upperEntries.isManifold_singleton

/-! ### Holomorphic maps into and out of `H_g` -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- The chart `Ω ↦ (Ω i j)_{i ≤ j}` is holomorphic. -/
theorem contMDiff_upperEntries :
    ContMDiff 𝓘(ℂ, Coordinates g) 𝓘(ℂ, Coordinates g) n
      fun Ω : SiegelUpperHalfSpace g ↦ upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ) :=
  contMDiff_isOpenEmbedding isOpenEmbedding_upperEntries

/-- **Holomorphic maps into `H_g`.** A map into the Siegel upper half space is `C^n` when its
upper-triangular entries are. -/
theorem contMDiff_of_contMDiff_upperEntries {f : M → SiegelUpperHalfSpace g}
    (hf : ContMDiff I 𝓘(ℂ, Coordinates g) n fun x ↦ upperEntries (f x : Matrix (Fin g) (Fin g) ℂ)) :
    ContMDiff I 𝓘(ℂ, Coordinates g) n f :=
  ((contMDiffOn_isOpenEmbedding_symm isOpenEmbedding_upperEntries).comp_contMDiff hf
    fun x ↦ mem_range_self (f x)).congr fun x ↦
      (isOpenEmbedding_upperEntries.toOpenPartialHomeomorph_left_inv (x := f x)).symm

/-- A map into the Siegel upper half space is `C^n` exactly when its upper-triangular entries
are. -/
theorem contMDiff_iff_contMDiff_upperEntries {f : M → SiegelUpperHalfSpace g} :
    ContMDiff I 𝓘(ℂ, Coordinates g) n f ↔
      ContMDiff I 𝓘(ℂ, Coordinates g) n fun x ↦ upperEntries (f x : Matrix (Fin g) (Fin g) ℂ) :=
  ⟨contMDiff_upperEntries.comp, contMDiff_of_contMDiff_upperEntries⟩

/-- **Holomorphic maps out of `H_g`.** A map out of the Siegel upper half space is `C^n` if, in
upper-triangular coordinates, it is given by a map analytic at each point of the image of the
chart. -/
theorem contMDiff_of_analyticAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : SiegelUpperHalfSpace g → F} (φ : Coordinates g → F)
    (hφ : ∀ Ω : SiegelUpperHalfSpace g,
      AnalyticAt ℂ φ (upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ)))
    (hf : ∀ Ω : SiegelUpperHalfSpace g, f Ω = φ (upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ))) :
    ContMDiff 𝓘(ℂ, Coordinates g) 𝓘(ℂ, F) n f := fun Ω ↦
  ((hφ Ω).contDiffAt.contMDiffAt.comp Ω (contMDiff_upperEntries Ω)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hf)

/-- **Holomorphic maps out of `H_g × V`.** A map out of the product of the Siegel upper half space
with a normed space `V` is `C^n` if, in upper-triangular coordinates on the first factor, it is
given by a map analytic at each point of the image of the chart. -/
theorem contMDiff_prod_of_analyticAt {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : SiegelUpperHalfSpace g × V → F} (φ : Coordinates g × V → F)
    (hφ : ∀ (Ω : SiegelUpperHalfSpace g) (v : V),
      AnalyticAt ℂ φ (upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ), v))
    (hf : ∀ (Ω : SiegelUpperHalfSpace g) (v : V),
      f (Ω, v) = φ (upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ), v)) :
    ContMDiff (𝓘(ℂ, Coordinates g).prod 𝓘(ℂ, V)) 𝓘(ℂ, F) n f := fun p ↦
  have hchart : ContMDiff (𝓘(ℂ, Coordinates g).prod 𝓘(ℂ, V)) 𝓘(ℂ, Coordinates g × V) n
      fun q : SiegelUpperHalfSpace g × V ↦ (upperEntries (q.1 : Matrix (Fin g) (Fin g) ℂ), q.2) :=
    (contMDiff_upperEntries.comp contMDiff_fst).prodMk_space contMDiff_snd
  ((hφ p.1 p.2).contDiffAt.contMDiffAt.comp p (hchart p)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ hf q.1 q.2)

/-- **Holomorphy of the integral symplectic action.** Each `M ∈ Sp_{2g}(ℤ)` acts on the Siegel
upper half space by a holomorphic map `Ω ↦ (A Ω + B)(C Ω + D)⁻¹`. -/
instance : ContMDiffConstSMul 𝓘(ℂ, Coordinates g) ω (symplecticGroup (Fin g) ℤ)
    (SiegelUpperHalfSpace g) where
  contMDiff_const_smul M := by
    let M' := (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map ((↑) : ℤ → ℝ)
    refine contMDiff_of_contMDiff_upperEntries <|
      contMDiff_of_analyticAt (fun u ↦ upperEntries (siegelAction M' (ofUpperEntries u)))
        (fun Ω ↦ ?_) fun Ω ↦ ?_
    · have hdet := isUnit_det_siegelFactor_map_intCast M.property Ω.property
      rw [← ofUpperEntries_upperEntries (transpose_eq Ω.property),
        siegelFactor_eq_blockDenom] at hdet
      refine analyticAt_pi_iff.2 fun p ↦ ?_
      simp only [upperEntries_apply, siegelAction_eq_blockFractionalLinear]
      exact AnalyticAt.matrix_blockFractionalLinear_apply (G := fun _ ↦ M'.map ((↑) : ℝ → ℂ))
        (z := ofUpperEntries) (fun _ _ ↦ analyticAt_const)
        (analyticAt_ofUpperEntries_apply analyticAt_id) hdet.ne_zero _ _
    · rw [val_smul, ofUpperEntries_upperEntries (transpose_eq Ω.property)]

end TauCeti.SiegelUpperHalfSpace
