/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Projection
public import TauCeti.Analysis.SierpinskiGasket.Harmonic
public import TauCeti.Analysis.SierpinskiGasket.Laplacian
public import TauCeti.Analysis.SierpinskiGasket.Resistance
import TauCeti.Analysis.SierpinskiGasket.Barycentric
import TauCeti.Analysis.SierpinskiGasket.Dirichlet
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Hutchinson

/-!
# The symmetries of the Sierpiński gasket

The corners `p₀, p₁, p₂` of the gasket are the corners of an equilateral triangle, so every
permutation `σ` of the three indices is realised by exactly one isometry of the plane,
`symmetry σ`, with `symmetry σ pᵢ = p_(σ i)`. The transposition of `i` and `j` gives the
reflection in the perpendicular bisector of `pᵢ` and `pⱼ` (`symmetry_swap`).

A symmetry carries the cell map `Fᵢ` to `F_(σ i)` (`symmetry_cellMap`). It therefore permutes the
vertices and the edges of every level graph and maps the gasket onto itself, and the analysis on
the gasket is invariant under it: the level energies, the energy and the resistance do not change,
harmonic functions are carried to harmonic functions, and the Laplacian commutes with it.

A harmonic function is determined by its corner values, so a symmetry of the corner values is a
symmetry of the function (`IsHarmonic.apply_symmetry_eq_mul`). For instance, if the corner values
change sign under a reflection, so does the function.

## Main definitions

* `TauCeti.SierpinskiGasket.symmetry`: the action of the permutations of the corners on the plane
  by isometries, as a group homomorphism.

## Main results

* `TauCeti.SierpinskiGasket.symmetry_swap`: transpositions act by reflections.
* `TauCeti.SierpinskiGasket.image_symmetry_of_isAttractor`: the gasket is mapped onto itself.
* `TauCeti.SierpinskiGasket.energy_comp_symmetry`,
  `TauCeti.SierpinskiGasket.resistance_symmetry`,
  `TauCeti.SierpinskiGasket.isHarmonic_comp_symmetry_iff` and
  `TauCeti.SierpinskiGasket.isLaplacianOn_comp_symmetry_iff`: invariance of the energies, the
  resistance, harmonicity and the Laplacian.
* `TauCeti.SierpinskiGasket.IsHarmonic.apply_symmetry_eq_mul`: a harmonic function inherits the
  symmetries of its corner values.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Example 8.2.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208.
-/

public section

noncomputable section

open Set AffineSubspace EuclideanGeometry
open scoped Matrix

namespace TauCeti.SierpinskiGasket

/-! ### The isometries permuting the corners -/

/-- The corners span the plane, so an affine isometry is determined by their images. -/
private theorem ext_of_corner {e e' : Plane ≃ᵃⁱ[ℝ] Plane}
    (h : ∀ i, e (corner i) = e' (corner i)) : e = e' := by
  refine AffineIsometryEquiv.toAffineEquiv_injective
    (AffineEquiv.ext_on (s := range corner) ?_ _ _ ?_)
  · rw [← coe_cornerBasis, AffineBasis.tot]
  · rintro _ ⟨i, rfl⟩
    exact h i

/-- The reflection in the perpendicular bisector of two corners exchanges them and fixes the
third. -/
private theorem reflection_perpBisector_corner (i j k : Fin 3) :
    reflection (perpBisector (corner i) (corner j)) (corner k) = corner (Equiv.swap i j k) := by
  obtain rfl | hi := eq_or_ne k i
  · rw [reflection_perpBisector_left, Equiv.swap_apply_left]
  obtain rfl | hj := eq_or_ne k j
  · rw [reflection_perpBisector_right, Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne hi hj, reflection_eq_self_iff, mem_perpBisector_iff_dist_eq,
      dist_corner hi, dist_corner hj]

private theorem exists_forall_apply_corner_eq (σ : Equiv.Perm (Fin 3)) :
    ∃ e : Plane ≃ᵃⁱ[ℝ] Plane, ∀ i, e (corner i) = corner (σ i) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, fun i ↦ rfl⟩
  | swap_mul σ i j _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨reflection (perpBisector (corner i) (corner j)) * e, fun k ↦ ?_⟩
    rw [AffineIsometryEquiv.coe_mul, Function.comp_apply, he, reflection_perpBisector_corner,
      Equiv.Perm.mul_apply]

/-- The symmetries of the gasket: the permutation `σ` of the corners acts on the plane by the
isometry with `symmetry σ pᵢ = p_(σ i)`. -/
def symmetry : Equiv.Perm (Fin 3) →* (Plane ≃ᵃⁱ[ℝ] Plane) :=
  MonoidHom.mk' (fun σ ↦ (exists_forall_apply_corner_eq σ).choose) fun σ τ ↦
    ext_of_corner fun i ↦ by
      rw [AffineIsometryEquiv.coe_mul, Function.comp_apply,
        (exists_forall_apply_corner_eq (σ * τ)).choose_spec,
        (exists_forall_apply_corner_eq τ).choose_spec,
        (exists_forall_apply_corner_eq σ).choose_spec, Equiv.Perm.mul_apply]

variable {σ : Equiv.Perm (Fin 3)} {m : ℕ} {x y : Plane} {K : Set Plane} {f u : Plane → ℝ}

@[simp]
theorem symmetry_corner (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    symmetry σ (corner i) = corner (σ i) :=
  (exists_forall_apply_corner_eq σ).choose_spec i

/-- `symmetry σ` is the only affine isometry that permutes the corners by `σ`. -/
theorem eq_symmetry_iff {e : Plane ≃ᵃⁱ[ℝ] Plane} :
    e = symmetry σ ↔ ∀ i, e (corner i) = corner (σ i) :=
  ⟨fun h i ↦ by rw [h, symmetry_corner],
    fun h ↦ ext_of_corner fun i ↦ by rw [h, symmetry_corner]⟩

/-- Different permutations of the corners give different isometries. -/
theorem symmetry_injective : Function.Injective symmetry := fun σ τ h ↦
  Equiv.ext fun i ↦ corner_injective <| by rw [← symmetry_corner, h, symmetry_corner]

/-- **Transpositions act by reflections.** The symmetry exchanging `pᵢ` and `pⱼ` is the reflection
in their perpendicular bisector. -/
theorem symmetry_swap (i j : Fin 3) :
    symmetry (Equiv.swap i j) = reflection (perpBisector (corner i) (corner j)) :=
  (eq_symmetry_iff.2 (reflection_perpBisector_corner i j)).symm

/-! ### Cells, vertices, edges and the gasket -/

/-- A symmetry carries the cell map `Fᵢ` to `F_(σ i)`. -/
theorem symmetry_cellMap (σ : Equiv.Perm (Fin 3)) (i : Fin 3) (x : Plane) :
    symmetry σ (cellMap i x) = cellMap (σ i) (symmetry σ x) := by
  rw [cellMap_apply, cellMap_apply, ← symmetry_corner]
  have h := (symmetry σ).toAffineEquiv.map_midpoint (corner i) x
  rwa [AffineIsometryEquiv.coe_toAffineEquiv] at h

/-- A symmetry carries `F_w` to the map of the word with permuted letters. -/
theorem symmetry_wordMap (σ : Equiv.Perm (Fin 3)) (w : List (Fin 3)) (x : Plane) :
    symmetry σ (sierpinskiIFS.wordMap w x) =
      sierpinskiIFS.wordMap (w.map σ) (symmetry σ x) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, IFS.wordMap_cons, Function.comp_apply, sierpinskiIFS_apply,
      symmetry_cellMap, ih]

private theorem symmetry_mem_vertices (σ : Equiv.Perm (Fin 3)) (hx : x ∈ vertices m) :
    symmetry σ x ∈ vertices m := by
  obtain ⟨w, i, rfl⟩ := mem_vertices.1 hx
  rw [symmetry_wordMap, symmetry_corner]
  simpa using wordMap_corner_mem_vertices ((List.ofFn w).map σ) (σ i)

/-- The symmetries permute the vertices of every level. -/
@[simp]
theorem symmetry_mem_vertices_iff : symmetry σ x ∈ vertices m ↔ x ∈ vertices m :=
  ⟨fun h ↦ by simpa using symmetry_mem_vertices σ⁻¹ h, symmetry_mem_vertices σ⟩

private theorem mk_symmetry_mem_edges (σ : Equiv.Perm (Fin 3)) (h : s(x, y) ∈ edges m) :
    s(symmetry σ x, symmetry σ y) ∈ edges m := by
  obtain ⟨w, i, h⟩ := mem_edges.1 h
  have key (a b : Fin 3) (hab : a ≠ b) :
      s(sierpinskiIFS.wordMap ((List.ofFn w).map σ) (corner a),
        sierpinskiIFS.wordMap ((List.ofFn w).map σ) (corner b)) ∈ edges m := by
    have hs (k : Fin 3) := mk_wordMap_corner_mem_edges ((List.ofFn w).map σ) k
    simp only [List.length_map, List.length_ofFn] at hs
    -- Two different corners are consecutive in one of the two orders.
    obtain rfl | rfl : b = a + 1 ∨ a = b + 1 := by decide +revert
    · exact hs a
    · exact Sym2.eq_swap ▸ hs b
  have := congrArg (Sym2.map (symmetry σ)) h
  rw [Sym2.map_mk, Sym2.map_mk, symmetry_wordMap, symmetry_wordMap, symmetry_corner,
    symmetry_corner] at this
  exact this ▸ key _ _ (σ.injective.ne (by simp))

/-- The symmetries are automorphisms of every level graph. -/
@[simp]
theorem mk_symmetry_mem_edges_iff :
    s(symmetry σ x, symmetry σ y) ∈ edges m ↔ s(x, y) ∈ edges m :=
  ⟨fun h ↦ by simpa using mk_symmetry_mem_edges σ⁻¹ h, mk_symmetry_mem_edges σ⟩

/-- The symmetries map the gasket onto itself. -/
theorem image_symmetry_of_isAttractor (hK : sierpinskiIFS.IsAttractor K)
    (σ : Equiv.Perm (Fin 3)) : symmetry σ '' K = K := by
  refine IFS.IsAttractor.unique (F := sierpinskiIFS)
    ⟨hK.isCompact.image (symmetry σ).continuous, hK.nonempty.image _, ?_⟩ hK
  conv_rhs => rw [← hK.iUnion_image_eq, image_iUnion]
  rw [← σ.surjective.iUnion_comp]
  simp only [image_image, sierpinskiIFS_apply, symmetry_cellMap]

/-- A point lies in the gasket exactly when its image under a symmetry does. -/
theorem symmetry_mem_iff_of_isAttractor (hK : sierpinskiIFS.IsAttractor K) :
    symmetry σ x ∈ K ↔ x ∈ K := by
  conv_lhs => rw [← image_symmetry_of_isAttractor hK σ]
  exact (symmetry σ).injective.mem_set_image

/-- The gasket is its own preimage under every symmetry. -/
theorem preimage_symmetry_of_isAttractor (hK : sierpinskiIFS.IsAttractor K)
    (σ : Equiv.Perm (Fin 3)) : symmetry σ ⁻¹' K = K :=
  Set.ext fun _ ↦ symmetry_mem_iff_of_isAttractor hK

/-! ### Energies and resistances -/

/-- The level energies are invariant under the symmetries. -/
@[simp]
theorem energy_comp_symmetry (m : ℕ) (f : Plane → ℝ) (σ : Equiv.Perm (Fin 3)) :
    energy m (f ∘ symmetry σ) = energy m f := by
  rw [energy_eq_sum_edges, energy_eq_sum_edges]
  congr 1
  refine Finset.sum_bijective (Sym2.map (symmetry σ)) ⟨Sym2.map.injective (symmetry σ).injective,
    fun e ↦ ⟨e.map (symmetry σ⁻¹), ?_⟩⟩ (fun e ↦ ?_) fun e _ ↦ ?_
  · induction e using Sym2.ind with | _ x y => simp
  · induction e using Sym2.ind with | _ x y => exact mk_symmetry_mem_edges_iff.symm
  · induction e using Sym2.ind with | _ x y => simp

/-- The energy is invariant under the symmetries. -/
@[simp]
theorem energyLimit_comp_symmetry (f : Plane → ℝ) (σ : Equiv.Perm (Fin 3)) :
    energyLimit (f ∘ symmetry σ) = energyLimit f := by
  simp only [energyLimit_def, energy_comp_symmetry]

/-- The symmetries are isometries for the resistance. -/
@[simp]
theorem resistance_symmetry (σ : Equiv.Perm (Fin 3)) (x y : Plane) :
    resistance (symmetry σ x) (symmetry σ y) = resistance x y := by
  have key (τ : Equiv.Perm (Fin 3)) (x y : Plane) :
      resistance (symmetry τ x) (symmetry τ y) ≤ resistance x y := by
    rw [← inv_inv (resistance x y), resistance_le_inv_iff]
    intro f hx hy
    rw [ENNReal.inv_le_iff_inv_le, ← energyLimit_comp_symmetry f τ]
    exact inv_energyLimit_le_resistance hx hy
  exact (key σ x y).antisymm (by simpa using key σ⁻¹ (symmetry σ x) (symmetry σ y))

/-! ### Harmonic functions -/

/-- Harmonicity is invariant under the symmetries. -/
@[simp]
theorem isHarmonic_comp_symmetry_iff : IsHarmonic (f ∘ symmetry σ) ↔ IsHarmonic f := by
  simp only [isHarmonic_iff, energy_comp_symmetry]

/-- **A harmonic function inherits the symmetries of its corner values.** If the corner values of
a harmonic function `f` continuous on the gasket are multiplied by `c` when the corners are
permuted by `σ`, then `f` is multiplied by `c` under the symmetry `σ` of the gasket. -/
theorem IsHarmonic.apply_symmetry_eq_mul (hK : sierpinskiIFS.IsAttractor K) (hf : IsHarmonic f)
    (hc : ContinuousOn f K) {c : ℝ} (h : ∀ i, f (corner (σ i)) = c * f (corner i)) (hx : x ∈ K) :
    f (symmetry σ x) = c * f x :=
  (isHarmonic_comp_symmetry_iff.2 hf).eqOn_of_isAttractor hK (hf.const_smul c)
    (hc.comp (symmetry σ).continuous.continuousOn
      fun _ ↦ (symmetry_mem_iff_of_isAttractor hK).2)
    (hc.const_smul c) (fun i ↦ by simp [h]) hx

/-! ### The Laplacian -/

/-- The level Laplacians commute with the symmetries. -/
theorem levelNetwork_laplacian_mulVec_comp_symmetry (f : Plane → ℝ) (σ : Equiv.Perm (Fin 3))
    (x : ↥(vertices m)) :
    ((levelNetwork m).laplacian *ᵥ fun y ↦ f (symmetry σ y)) x =
      ((levelNetwork m).laplacian *ᵥ fun y ↦ f y)
        ⟨symmetry σ x, symmetry_mem_vertices_iff.2 x.property⟩ := by
  classical
  rw [levelNetwork_laplacian_mulVec_apply, levelNetwork_laplacian_mulVec_apply]
  congr 1
  refine Finset.sum_equiv
    ((symmetry σ).toEquiv.subtypeEquiv fun _ ↦ symmetry_mem_vertices_iff.symm)
    (fun y ↦ ?_) fun y _ ↦ rfl
  simp only [Finset.mem_filter_univ]
  exact mk_symmetry_mem_edges_iff.symm

private theorem IsLaplacianOn.comp_symmetry (h : IsLaplacianOn K f u)
    (σ : Equiv.Perm (Fin 3)) :
    IsLaplacianOn (symmetry σ ⁻¹' K) (f ∘ symmetry σ) (u ∘ symmetry σ) := by
  have hσ := (symmetry σ).continuous.continuousOn (s := symmetry σ ⁻¹' K)
  refine isLaplacianOn_def.2 ⟨h.continuousOn.comp hσ (mapsTo_preimage _ _),
    h.continuousOn_laplacian.comp hσ (mapsTo_preimage _ _), fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := (isLaplacianOn_def.1 h).2.2 ε hε
  refine ⟨M, fun m hm x hx ↦ ?_⟩
  simp only [Function.comp_apply, levelNetwork_laplacian_mulVec_comp_symmetry]
  exact hM m hm ⟨symmetry σ x, _⟩ (symmetry_mem_vertices_iff.not.2 hx)

/-- **The Laplacian commutes with the symmetries.** On the gasket, where `symmetry σ ⁻¹' K = K`
(`preimage_symmetry_of_isAttractor`), this says that `Δf = u` exactly when
`Δ(f ∘ symmetry σ) = u ∘ symmetry σ`. -/
theorem isLaplacianOn_comp_symmetry_iff :
    IsLaplacianOn (symmetry σ ⁻¹' K) (f ∘ symmetry σ) (u ∘ symmetry σ) ↔
      IsLaplacianOn K f u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_symmetry σ⟩
  simpa [Function.comp_def, preimage_preimage] using h.comp_symmetry σ⁻¹

end TauCeti.SierpinskiGasket
