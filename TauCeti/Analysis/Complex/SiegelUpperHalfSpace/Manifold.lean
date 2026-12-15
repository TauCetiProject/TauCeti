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
public import TauCeti.LinearAlgebra.Matrix.UpperEntries
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Topology
import TauCeti.Analysis.Matrix.PosDef

/-!
# The Siegel upper half space as a complex manifold

The Siegel upper half space `H_g` (`TauCeti.SiegelUpperHalfSpace`) is an open subset of the
complex vector space of symmetric `g × g` matrices. A symmetric matrix is determined by its
entries on and above the diagonal, so `H_g` embeds as an open subset of the coordinate space
`ℂ^{g(g+1)/2}` (`TauCeti.SiegelUpperHalfSpace.Coordinates`, indexed by
`TauCeti.upperTriangle`) by `Ω ↦ (Ω i j)_{i ≤ j}` (`Matrix.upperEntries`). The inverse on the
image fills in the lower triangle by symmetry (`Matrix.ofUpperEntries`).

This file gives `H_g` the complex manifold structure of this single chart, as Mathlib does for the
upper half plane (`UpperHalfPlane`'s `ChartedSpace ℂ ℍ` instance), and proves:

* `TauCeti.SiegelUpperHalfSpace.isOpenEmbedding_upperEntries`: the chart is an open embedding;
  its image is the set of coordinates whose symmetric matrix lies in `H_g`.
* `TauCeti.SiegelUpperHalfSpace.contMDiff_upperEntries` and
  `TauCeti.SiegelUpperHalfSpace.contMDiff_of_contMDiff_upperEntries`: a map into `H_g` is
  holomorphic exactly when its upper-triangular entries are.
* `TauCeti.SiegelUpperHalfSpace.contMDiff_of_contDiffAt`: a map out of `H_g` is holomorphic
  when it is given in coordinates by a holomorphic map; combined with the analyticity of
  `Matrix.ofUpperEntries` (`Matrix.analyticAt_ofUpperEntries`) this is how holomorphy of maps out
  of `H_g` is checked.
* `TauCeti.SiegelUpperHalfSpace.contMDiff_siegelAction`: a real symplectic similitude with
  positive multiplier acts on `H_g` by the holomorphic map `Ω ↦ (A Ω + B)(C Ω + D)⁻¹`.
* The `ContMDiffConstSMul` instances: `GSp⁺_{2g}(ℝ)`, `Sp_{2g}(ℝ)` and the integral symplectic
  group `Sp_{2g}(ℤ)` act on `H_g` by holomorphic maps.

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

/-- A point of the Siegel upper half space is recovered from its upper-triangular entries. -/
@[simp]
theorem ofUpperEntries_upperEntries_coe (Ω : SiegelUpperHalfSpace g) :
    ofUpperEntries (upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ)) = Ω :=
  ofUpperEntries_upperEntries (transpose_eq Ω.property)

/-- At the upper-triangular coordinates of a point `Ω` of `H_g`, the automorphy factor
`C Ω + D` of a real matrix `M` scaling `J` by a nonzero `μ` is invertible; this is the form in
which holomorphy of the action and of the fibre maps is checked in coordinates. -/
theorem isUnit_det_siegelFactor_ofUpperEntries {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    {μ : ℝ} (hM : Mᵀ * J (Fin g) ℝ * M = μ • J (Fin g) ℝ) (hμ : μ ≠ 0)
    (Ω : SiegelUpperHalfSpace g) :
    IsUnit (siegelFactor M (ofUpperEntries (upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ)))).det := by
  rw [ofUpperEntries_upperEntries_coe]
  exact isUnit_det_siegelFactor hM hμ Ω.property

/-! ### The chart -/

/-- A coordinate vector lies in the image of the chart exactly when the symmetric matrix it
determines lies in the Siegel upper half space. -/
theorem mem_range_upperEntries_iff {u : Coordinates g} :
    u ∈ range (fun Ω : SiegelUpperHalfSpace g ↦ upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ)) ↔
      ofUpperEntries u ∈ SiegelUpperHalfSpace g := by
  constructor
  · rintro ⟨Ω, rfl⟩
    rw [ofUpperEntries_upperEntries_coe]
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
  simp [f]

/-- **The chart of the Siegel upper half space.** The map `Ω ↦ (Ω i j)_{i ≤ j}` is an open
embedding of `H_g` into `ℂ^{g(g+1)/2}`. -/
theorem isOpenEmbedding_upperEntries :
    IsOpenEmbedding fun Ω : SiegelUpperHalfSpace g ↦ upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ) :=
  have hc : Continuous fun Ω : SiegelUpperHalfSpace g ↦
      upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ) :=
    continuous_upperEntries.comp continuous_subtypeVal
  ⟨.of_comp hc continuous_ofUpperEntries <| by
    convert (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : SiegelUpperHalfSpace g → _))
      using 1
    exact funext ofUpperEntries_upperEntries_coe, isOpen_range_upperEntries⟩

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
  ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_upperEntries hf

/-- A map into the Siegel upper half space is `C^n` exactly when its upper-triangular entries
are. -/
theorem contMDiff_iff_contMDiff_upperEntries {f : M → SiegelUpperHalfSpace g} :
    ContMDiff I 𝓘(ℂ, Coordinates g) n f ↔
      ContMDiff I 𝓘(ℂ, Coordinates g) n fun x ↦ upperEntries (f x : Matrix (Fin g) (Fin g) ℂ) :=
  ⟨contMDiff_upperEntries.comp, contMDiff_of_contMDiff_upperEntries⟩

/-- **Holomorphic maps out of `H_g`.** A map out of the Siegel upper half space is `C^n` if, in
upper-triangular coordinates, it is given by a map that is `C^n` at each point of the image of
the chart. -/
theorem contMDiff_of_contDiffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : SiegelUpperHalfSpace g → F} (φ : Coordinates g → F)
    (hφ : ∀ Ω : SiegelUpperHalfSpace g,
      ContDiffAt ℂ n φ (upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ)))
    (hf : ∀ Ω : SiegelUpperHalfSpace g, f Ω = φ (upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ))) :
    ContMDiff 𝓘(ℂ, Coordinates g) 𝓘(ℂ, F) n f := fun Ω ↦
  ((hφ Ω).contMDiffAt.comp Ω (contMDiff_upperEntries Ω)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hf)

/-- **Holomorphic maps out of `H_g × V`.** A map out of the product of the Siegel upper half space
with a normed space `V` is `C^n` if, in upper-triangular coordinates on the first factor, it is
given by a map that is `C^n` at each point of the image of the chart. -/
theorem contMDiff_prod_of_contDiffAt {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : SiegelUpperHalfSpace g × V → F} (φ : Coordinates g × V → F)
    (hφ : ∀ (Ω : SiegelUpperHalfSpace g) (v : V),
      ContDiffAt ℂ n φ (upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ), v))
    (hf : ∀ (Ω : SiegelUpperHalfSpace g) (v : V),
      f (Ω, v) = φ (upperEntries (Ω : Matrix (Fin g) (Fin g) ℂ), v)) :
    ContMDiff (𝓘(ℂ, Coordinates g).prod 𝓘(ℂ, V)) 𝓘(ℂ, F) n f := fun p ↦
  have hchart : ContMDiff (𝓘(ℂ, Coordinates g).prod 𝓘(ℂ, V)) 𝓘(ℂ, Coordinates g × V) n
      fun q : SiegelUpperHalfSpace g × V ↦ (upperEntries (q.1 : Matrix (Fin g) (Fin g) ℂ), q.2) :=
    (contMDiff_upperEntries.comp contMDiff_fst).prodMk_space contMDiff_snd
  ((hφ p.1 p.2).contMDiffAt.comp p (hchart p)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ hf q.1 q.2)

open scoped Matrix.Norms.Elementwise in
/-- **Holomorphy of the action of real similitudes.** A real matrix `M = [[A, B], [C, D]]` scaling
`J` by `μ > 0` acts on the Siegel upper half space by the holomorphic map
`Ω ↦ (A Ω + B)(C Ω + D)⁻¹`. -/
theorem contMDiff_siegelAction {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} {μ : ℝ}
    (hM : Mᵀ * J (Fin g) ℝ * M = μ • J (Fin g) ℝ) (hμ : 0 < μ) :
    ContMDiff 𝓘(ℂ, Coordinates g) 𝓘(ℂ, Coordinates g) ω fun Ω : SiegelUpperHalfSpace g ↦
      (⟨siegelAction M Ω, siegelAction_mem hM hμ Ω.property⟩ : SiegelUpperHalfSpace g) := by
  refine contMDiff_of_contMDiff_upperEntries <|
    contMDiff_of_contDiffAt (fun u ↦ upperEntries (siegelAction M (ofUpperEntries u)))
      (fun Ω ↦ AnalyticAt.contDiffAt ?_) fun Ω ↦ ?_
  · have h := (analyticAt_siegelAction (isUnit_det_siegelFactor_ofUpperEntries hM hμ.ne' Ω)).comp
      (analyticAt_ofUpperEntries _)
    refine analyticAt_pi_iff.2 fun p ↦ ?_
    simp only [upperEntries_apply]
    exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h p.val.1) p.val.2
  · rw [ofUpperEntries_upperEntries_coe]

/-- **Holomorphy of the action of `GSp⁺_{2g}(ℝ)`.** Each positive real symplectic similitude acts
on the Siegel upper half space by a holomorphic map `Ω ↦ (A Ω + B)(C Ω + D)⁻¹`. -/
instance : ContMDiffConstSMul 𝓘(ℂ, Coordinates g) ω (GSpPos (Fin g) ℝ)
    (SiegelUpperHalfSpace g) where
  contMDiff_const_smul γ := by
    obtain ⟨μ, hμ, hγ⟩ := GSpPos.mem_iff'.1 γ.property
    exact contMDiff_siegelAction hγ hμ

/-- **Holomorphy of the action of `Sp_{2g}(ℝ)`.** Each real symplectic matrix acts on the Siegel
upper half space by a holomorphic map `Ω ↦ (A Ω + B)(C Ω + D)⁻¹`. -/
instance : ContMDiffConstSMul 𝓘(ℂ, Coordinates g) ω (GLSymplectic (Fin g) ℝ)
    (SiegelUpperHalfSpace g) where
  contMDiff_const_smul γ :=
    contMDiff_const_smul (Subgroup.inclusion (GSpPos.GLSymplectic_le_GSpPos (Fin g) ℝ) γ)

/-- **Holomorphy of the integral symplectic action.** Each `M ∈ Sp_{2g}(ℤ)` acts on the Siegel
upper half space by a holomorphic map `Ω ↦ (A Ω + B)(C Ω + D)⁻¹`. -/
instance : ContMDiffConstSMul 𝓘(ℂ, Coordinates g) ω (symplecticGroup (Fin g) ℤ)
    (SiegelUpperHalfSpace g) where
  contMDiff_const_smul M := by
    convert contMDiff_siegelAction (transpose_map_intCast_mul_J_mul M.property) one_pos
      using 2 with Ω
    exact Subtype.ext (val_smul M Ω)

end TauCeti.SiegelUpperHalfSpace
