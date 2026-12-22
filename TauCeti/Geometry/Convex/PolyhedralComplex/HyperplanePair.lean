/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.AmbientSubdivision

/-!
# The complexes cut out by one and by two linear hyperplanes

For a rational continuous linear functional `f`, the complex `hyperplaneComplex f hf` has `ker f`
as a cell (`ker_mem_hyperplaneComplex_cells`), and every wall equals `ker f`; when `f ≠ 0` the
hyperplane is its unique wall (`mem_hyperplaneComplex_walls_iff`), while for `f = 0` it has no
walls. Adding a second rational functional `g` gives `hyperplanePairComplex f g hf hg`, which
subdivides the first complex (`isSubdivision_hyperplanePairComplex`). Every wall of the pair lies
in `ker f` or `ker g`, and `ker f` is covered by walls when `f ≠ 0`. Whenever `g` does not vanish
on `ker f`, `ker f` is not a cell of the pair complex, so the two complexes differ
(`hyperplaneComplex_ne_hyperplanePairComplex`).

## References

* T. Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*, §2,
  [arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4).
* Adapted from `Mei/Geometry/Convex/PolyhedralComplex/HyperplanePair.lean` in
  [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
  `89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
  Original copyright (c) 2026 Mei contributors. Original author: Claude.
-/

public section

open Set
open TauCeti.Convex (closure_signCell weakSignCell)

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} {f g : V →L[ℝ] ℝ}

/-- The complex of closures of sign cells of the single linear functional `f`. -/
noncomputable def hyperplaneComplex (f : V →L[ℝ] ℝ)
    (hf : TauCeti.Toric.IsRationalFunctional h f.toLinearMap) : FinitePolyhedralComplex h :=
  ofArrangement (fun _ : Unit => f.toContinuousAffineMap) (fun _ => hf)

theorem hyperplaneComplex_def (hf : TauCeti.Toric.IsRationalFunctional h f.toLinearMap) :
    hyperplaneComplex f hf =
      ofArrangement (fun _ : Unit => f.toContinuousAffineMap) (fun _ => hf) := (rfl)

private def hyperplanePairRows (f g : V →L[ℝ] ℝ) : Bool → V →L[ℝ] ℝ := fun j => cond j g f

variable (hf : TauCeti.Toric.IsRationalFunctional h f.toLinearMap)
  (hg : TauCeti.Toric.IsRationalFunctional h g.toLinearMap)

include hf hg in
private theorem isRationalFunctional_hyperplanePairRows (j : Bool) :
    TauCeti.Toric.IsRationalFunctional h (hyperplanePairRows f g j).toLinearMap := by
  cases j <;> assumption

/-- The complex of closures of sign cells of the two linear functionals `f` and `g`. -/
noncomputable def hyperplanePairComplex (f g : V →L[ℝ] ℝ)
    (hf : TauCeti.Toric.IsRationalFunctional h f.toLinearMap)
    (hg : TauCeti.Toric.IsRationalFunctional h g.toLinearMap) : FinitePolyhedralComplex h :=
  ofArrangement (fun j => (hyperplanePairRows f g j).toContinuousAffineMap)
    (isRationalFunctional_hyperplanePairRows hf hg)

theorem hyperplanePairComplex_def :
    hyperplanePairComplex f g hf hg =
      ofArrangement (fun j => (cond j g f).toContinuousAffineMap)
        (fun j => by cases j <;> assumption) := (rfl)

/-- Every cell of the hyperplane complex is conical. -/
theorem isConical_hyperplaneComplex : (hyperplaneComplex f hf).IsConical :=
  isConical_ofArrangement (fun _ : Unit => f) (fun _ => hf)

/-- Every cell of the hyperplane-pair complex is conical. -/
theorem isConical_hyperplanePairComplex : (hyperplanePairComplex f g hf hg).IsConical :=
  isConical_ofArrangement (hyperplanePairRows f g) (isRationalFunctional_hyperplanePairRows hf hg)

/-- Adding a second hyperplane subdivides the complex of the first one. -/
theorem isSubdivision_hyperplanePairComplex :
    (hyperplanePairComplex f g hf hg).IsSubdivision (hyperplaneComplex f hf) :=
  ofArrangement_isSubdivision_comp (fun j => (hyperplanePairRows f g j).toContinuousAffineMap)
    (isRationalFunctional_hyperplanePairRows hf hg) (fun _ : Unit => false)

/-- The kernel `ker f` is always a cell of `hyperplaneComplex f hf`. -/
theorem ker_mem_hyperplaneComplex_cells : {θ | f θ = 0} ∈ (hyperplaneComplex f hf).cells := by
  have h0 : (0 : V) ∈ TauCeti.Convex.signCell
      (fun _ : Unit => f.toContinuousAffineMap) (fun _ => 0) :=
    TauCeti.Convex.mem_signCell.mpr fun _ => by simp
  refine mem_cells_ofArrangement.mpr ⟨fun _ => 0, ⟨0, h0⟩, Set.ext fun θ => ?_⟩
  rw [closure_signCell ⟨0, h0⟩]
  simp [TauCeti.Convex.mem_weakSignCell]

/-- Every wall of the hyperplane complex is the hyperplane `ker f`. -/
theorem eq_ker_of_mem_hyperplaneComplex_walls {P : Set V}
    (hP : P ∈ (hyperplaneComplex f hf).walls) : P = {θ | f θ = 0} := by
  obtain ⟨-, hPZ⟩ := exists_subset_zeroLocus_of_mem_ofArrangement_walls _ _ hP
  obtain ⟨σ, ⟨p, hp⟩, rfl⟩ := mem_cells_ofArrangement.mp (mem_cellsOfCodimension.mp hP).1
  have hσ : σ () = 0 := by
    rw [← TauCeti.Convex.mem_signCell.mp hp ()]
    simpa using hPZ (subset_closure hp)
  ext θ
  rw [closure_signCell ⟨p, hp⟩]
  simp [TauCeti.Convex.mem_weakSignCell, hσ]

/-- The hyperplane `ker f` of a nonzero rational functional is the unique wall of its complex. -/
theorem mem_hyperplaneComplex_walls_iff (hf0 : f ≠ 0) {P : Set V} :
    P ∈ (hyperplaneComplex f hf).walls ↔ P = {θ | f θ = 0} := by
  refine ⟨eq_ker_of_mem_hyperplaneComplex_walls hf, ?_⟩
  rintro rfl
  have hne : (f.toContinuousAffineMap : V →ᴬ[ℝ] ℝ).toAffineMap.linear ≠ 0 := fun h0 =>
    hf0 (ContinuousLinearMap.coe_injective h0)
  obtain ⟨Q, hQ, -, -⟩ := exists_mem_ofArrangement_walls_subset_zeroLocus
    (fun _ : Unit => f.toContinuousAffineMap) (fun _ => hf) (j := ()) hne (x := 0) (by simp)
  obtain rfl := eq_ker_of_mem_hyperplaneComplex_walls hf hQ
  exact hQ

/-- Every wall of the hyperplane-pair complex lies in `ker f` or in `ker g`. -/
theorem subset_ker_or_subset_ker_of_mem_hyperplanePairComplex_walls {P : Set V}
    (hP : P ∈ (hyperplanePairComplex f g hf hg).walls) :
    P ⊆ {θ | f θ = 0} ∨ P ⊆ {θ | g θ = 0} := by
  obtain ⟨j, hj⟩ := exists_subset_zeroLocus_of_mem_ofArrangement_walls _ _ hP
  cases j
  · exact Or.inl (by simpa [hyperplanePairRows] using hj)
  · exact Or.inr (by simpa [hyperplanePairRows] using hj)

private theorem exists_mem_hyperplanePairComplex_walls_subset_ker_row (j : Bool)
    (hne : hyperplanePairRows f g j ≠ 0) {θ : V} (hθ : hyperplanePairRows f g j θ = 0) :
    ∃ P ∈ (hyperplanePairComplex f g hf hg).walls, θ ∈ P ∧
      P ⊆ {v | hyperplanePairRows f g j v = 0} :=
  exists_mem_ofArrangement_walls_subset_zeroLocus
    (fun i => (hyperplanePairRows f g i).toContinuousAffineMap)
    (isRationalFunctional_hyperplanePairRows hf hg) (j := j)
    (fun h0 => hne (ContinuousLinearMap.coe_injective h0)) hθ

/-- Every point of `ker f` belongs to a wall of the hyperplane-pair complex contained in `ker f`
when `f ≠ 0`. -/
theorem exists_mem_hyperplanePairComplex_walls_subset_ker_left (hf0 : f ≠ 0) {θ : V}
    (hθ : f θ = 0) :
    ∃ P ∈ (hyperplanePairComplex f g hf hg).walls, θ ∈ P ∧ P ⊆ {v | f v = 0} :=
  exists_mem_hyperplanePairComplex_walls_subset_ker_row hf hg false hf0 hθ

/-- Each point of `ker g` lies on a wall contained in `ker g` when `g ≠ 0`. -/
theorem exists_mem_hyperplanePairComplex_walls_subset_ker_right (hg0 : g ≠ 0) {θ : V}
    (hθ : g θ = 0) :
    ∃ P ∈ (hyperplanePairComplex f g hf hg).walls, θ ∈ P ∧ P ⊆ {v | g v = 0} :=
  exists_mem_hyperplanePairComplex_walls_subset_ker_row hf hg true hg0 hθ

/-- The locus `ker f` is not a cell of the hyperplane-pair complex when `g` takes a nonzero value
on it, since it contains points on both sides of `ker g`. -/
theorem ker_notMem_hyperplanePairComplex_cells {θ₀ : V} (hf₀ : f θ₀ = 0) (hg₀ : g θ₀ ≠ 0) :
    {θ | f θ = 0} ∉ (hyperplanePairComplex f g hf hg).cells := by
  intro hcell
  obtain ⟨σ, hσ, hZ⟩ := mem_cells_ofArrangement.mp hcell
  have hmem (θ : V) (hθ : f θ = 0) : θ ∈ weakSignCell
      (fun j => (hyperplanePairRows f g j).toContinuousAffineMap) σ := by
    rw [← closure_signCell hσ, ← hZ]; simpa using hθ
  have h₁ := TauCeti.Convex.mem_weakSignCell.mp (hmem θ₀ hf₀) true
  have h₂ := TauCeti.Convex.mem_weakSignCell.mp (hmem (-θ₀) (by simp [hf₀])) true
  simp only [hyperplanePairRows, Bool.cond_true, ContinuousLinearMap.coe_toContinuousAffineMap,
    map_neg] at h₁ h₂
  cases hs : σ true
  · exact hg₀ (h₁.1 hs)
  · exact hg₀ (le_antisymm (h₁.2.1 hs) (by linarith [h₂.2.1 hs]))
  · exact hg₀ (le_antisymm (by linarith [h₂.2.2 hs]) (h₁.2.2 hs))

/-- The complexes cut out by one and by two linear functionals differ whenever the second
functional does not vanish on the kernel of the first. -/
theorem hyperplaneComplex_ne_hyperplanePairComplex {θ₀ : V} (hf₀ : f θ₀ = 0) (hg₀ : g θ₀ ≠ 0) :
    hyperplaneComplex f hf ≠ hyperplanePairComplex f g hf hg := fun heq =>
  ker_notMem_hyperplanePairComplex_cells hf hg hf₀ hg₀ (heq ▸ ker_mem_hyperplaneComplex_cells hf)

end TauCeti.FinitePolyhedralComplex
