/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.SierpinskiGasket.Harmonic
import TauCeti.Analysis.Approximation.HaarSpace.Basic
import TauCeti.Analysis.SierpinskiGasket.Dirichlet

/-!
# The three-dimensional space of harmonic functions on the Sierpiński gasket

The restrictions to `K` of the harmonic functions continuous on `K` form a linear subspace
`harmonicSubmodule K` of `C(K, ℝ)`. When `K` is the Sierpiński gasket, the harmonic Dirichlet
problem has exactly one solution for each choice of values at the three corners, so evaluation at
the corners is a linear isomorphism `harmonicCornerEquiv` from this space onto `Fin 3 → ℝ`, and the
space has dimension three (`finrank_harmonicSubmodule`). By the maximum principle the isomorphism
is isometric for the supremum norms (`norm_harmonicCornerEquiv`).

The basis `harmonicBasis` dual to evaluation at the corners consists of the harmonic functions
`h₀, h₁, h₂` with `hᵢ(pⱼ) = δᵢⱼ`. They are nonnegative with sum `1`, and a harmonic function is
the combination `u = ∑ᵢ u(pᵢ) hᵢ` (`apply_eq_sum_corner_mul_harmonicBasis`): at each point of the
gasket it is the same weighted mean of its corner values, whatever these values are.

## Main definitions

* `TauCeti.SierpinskiGasket.harmonicSubmodule`: the space of harmonic functions continuous on `K`.
* `TauCeti.SierpinskiGasket.harmonicCornerEquiv`: a harmonic function is determined by its corner
  values, which are arbitrary.
* `TauCeti.SierpinskiGasket.harmonicBasis`: the harmonic functions `h₀, h₁, h₂`.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Theorems 2.9 and 4.7.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208, p. 1201.
-/

public section

noncomputable section

open Set

namespace TauCeti.SierpinskiGasket

variable {K : Set Plane}

/-- The space of harmonic functions continuous on `K`, as a subspace of `C(K, ℝ)`: the continuous
functions on `K` that are the restriction to `K` of a harmonic function on the plane. -/
def harmonicSubmodule (K : Set Plane) : Submodule ℝ C(K, ℝ) where
  carrier := {u | ∃ f : Plane → ℝ, IsHarmonic f ∧ ∀ x : K, f x = u x}
  zero_mem' := ⟨fun _ ↦ 0, isHarmonic_const 0, fun _ ↦ rfl⟩
  add_mem' := by
    rintro u v ⟨f, hf, hfu⟩ ⟨g, hg, hgv⟩
    exact ⟨f + g, hf.add hg, fun x ↦ by simp [hfu, hgv]⟩
  smul_mem' := by
    rintro c u ⟨f, hf, hfu⟩
    exact ⟨c • f, hf.const_smul c, fun x ↦ by simp [hfu]⟩

/-- A continuous function on `K` lies in `harmonicSubmodule K` exactly when some harmonic function
on the plane restricts to it. -/
theorem mem_harmonicSubmodule {u : C(K, ℝ)} :
    u ∈ harmonicSubmodule K ↔ ∃ f : Plane → ℝ, IsHarmonic f ∧ ∀ x : K, f x = u x :=
  Iff.rfl

/-- When `K` contains every vertex, a function continuous on `K` is harmonic exactly when its
restriction to `K` lies in `harmonicSubmodule K`. -/
theorem domRestrict_mem_harmonicSubmodule_iff (hV : vertexSet ⊆ K) {f : Plane → ℝ}
    (hc : ContinuousOn f K) :
    (⟨K.domRestrict f, hc.domRestrict⟩ : C(K, ℝ)) ∈ harmonicSubmodule K ↔ IsHarmonic f := by
  refine ⟨fun ⟨g, hg, hgf⟩ ↦ hg.congr fun x hx ↦ hgf ⟨x, hV hx⟩, fun hf ↦ ⟨f, hf, fun _ ↦ rfl⟩⟩

/-- The constant function `1` is harmonic. -/
theorem one_mem_harmonicSubmodule (K : Set Plane) : (1 : C(K, ℝ)) ∈ harmonicSubmodule K :=
  ⟨fun _ ↦ 1, isHarmonic_const 1, fun _ ↦ rfl⟩

/-- **The maximum principle.** A harmonic function continuous on the gasket takes at every point
a value between any two bounds for its corner values. -/
theorem mem_Icc_of_mem_harmonicSubmodule (hK : sierpinskiIFS.IsAttractor K) {u : C(K, ℝ)}
    (hu : u ∈ harmonicSubmodule K) {a b : ℝ}
    (h : ∀ i, u ⟨corner i, corner_mem_of_isAttractor hK i⟩ ∈ Icc a b) (x : K) :
    u x ∈ Icc a b := by
  obtain ⟨f, hf, hfu⟩ := hu
  have hc : ContinuousOn f K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact u.continuous.congr fun x ↦ (hfu x).symm
  have hi (i : Fin 3) : f (corner i) ∈ Icc a b :=
    hfu ⟨corner i, corner_mem_of_isAttractor hK i⟩ ▸ h i
  have hx := inf'_le_and_le_sup'_of_isHarmonic hK hf hc x.property
  rw [← hfu]
  exact ⟨(Finset.le_inf' _ _ fun i _ ↦ (hi i).1).trans hx.1,
    hx.2.trans (Finset.sup'_le _ _ fun i _ ↦ (hi i).2)⟩

/-- On the gasket, evaluation at the three corners is a bijection from the harmonic functions
continuous on `K` onto `Fin 3 → ℝ`: the harmonic Dirichlet problem has exactly one solution. -/
private theorem bijective_collocationMap_corner (hK : sierpinskiIFS.IsAttractor K) :
    Function.Bijective (collocationMap (harmonicSubmodule K)
      fun i ↦ ⟨corner i, corner_mem_of_isAttractor hK i⟩) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu ↦ ?_, fun b ↦ ?_⟩
  · ext x
    simpa using mem_Icc_of_mem_harmonicSubmodule hK u.property (a := 0) (b := 0)
      (fun i ↦ by simpa using congrFun hu i) x
  · obtain ⟨f, hf, hc, hb⟩ := exists_isHarmonic hK b
    refine ⟨⟨⟨K.domRestrict f, hc.domRestrict⟩, f, hf, fun _ ↦ rfl⟩, funext fun i ↦ ?_⟩
    rw [collocationMap_apply]
    exact hb i

/-- **Harmonic functions are parametrised by their corner values.** On the gasket, evaluation at
the three corners is a linear isomorphism from the harmonic functions continuous on `K` onto
`Fin 3 → ℝ`. -/
def harmonicCornerEquiv (hK : sierpinskiIFS.IsAttractor K) :
    harmonicSubmodule K ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.ofBijective _ (bijective_collocationMap_corner hK)

/-- `harmonicCornerEquiv` evaluates a harmonic function at the corners. -/
@[simp]
theorem harmonicCornerEquiv_apply (hK : sierpinskiIFS.IsAttractor K) (u : harmonicSubmodule K)
    (i : Fin 3) :
    harmonicCornerEquiv hK u i = (u : C(K, ℝ)) ⟨corner i, corner_mem_of_isAttractor hK i⟩ := by
  rw [harmonicCornerEquiv, LinearEquiv.ofBijective_apply, collocationMap_apply]

/-- The harmonic function with corner values `b` takes the value `b i` at the corner `pᵢ`. -/
@[simp]
theorem harmonicCornerEquiv_symm_apply_corner (hK : sierpinskiIFS.IsAttractor K) (b : Fin 3 → ℝ)
    (i : Fin 3) :
    ((harmonicCornerEquiv hK).symm b : C(K, ℝ)) ⟨corner i, corner_mem_of_isAttractor hK i⟩ =
      b i := by
  rw [← harmonicCornerEquiv_apply hK, LinearEquiv.apply_symm_apply]

/-- The parametrisation of the harmonic functions by their corner values is isometric for the
supremum norms: the greatest absolute value of a harmonic function on the gasket is attained at a
corner. -/
theorem norm_harmonicCornerEquiv [CompactSpace K] (hK : sierpinskiIFS.IsAttractor K)
    (u : harmonicSubmodule K) : ‖harmonicCornerEquiv hK u‖ = ‖u‖ := by
  rw [← Submodule.norm_coe u]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_) ?_
  · rw [harmonicCornerEquiv_apply]
    exact (u : C(K, ℝ)).norm_coe_le_norm _
  · have hn (i : Fin 3) : (u : C(K, ℝ)) ⟨corner i, corner_mem_of_isAttractor hK i⟩ ∈
        Icc (-‖harmonicCornerEquiv hK u‖) ‖harmonicCornerEquiv hK u‖ := by
      rw [← harmonicCornerEquiv_apply hK]
      exact abs_le.1 (norm_le_pi_norm (harmonicCornerEquiv hK u) i)
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦
      abs_le.2 (mem_Icc_of_mem_harmonicSubmodule hK u.property hn x)

/-- **The harmonic functions continuous on the Sierpiński gasket form a three-dimensional
space.** -/
theorem finrank_harmonicSubmodule (hK : sierpinskiIFS.IsAttractor K) :
    Module.finrank ℝ (harmonicSubmodule K) = 3 := by
  simp [(harmonicCornerEquiv hK).finrank_eq]

/-! ### The harmonic functions with corner values a unit vector -/

/-- The basis `h₀, h₁, h₂` of the space of harmonic functions on the gasket: `hᵢ` is `1` at the
corner `pᵢ` and `0` at the other two corners. -/
def harmonicBasis (hK : sierpinskiIFS.IsAttractor K) :
    Module.Basis (Fin 3) ℝ (harmonicSubmodule K) :=
  .ofEquivFun (harmonicCornerEquiv hK)

/-- The coordinates of a harmonic function in the basis `harmonicBasis` are its corner values. -/
@[simp]
theorem harmonicBasis_repr_apply (hK : sierpinskiIFS.IsAttractor K) (u : harmonicSubmodule K)
    (i : Fin 3) :
    (harmonicBasis hK).repr u i = (u : C(K, ℝ)) ⟨corner i, corner_mem_of_isAttractor hK i⟩ := by
  rw [harmonicBasis, Module.Basis.ofEquivFun_repr_apply, harmonicCornerEquiv_apply]

/-- The harmonic function `hᵢ` is `1` at the corner `pᵢ` and `0` at the other two corners. -/
@[simp]
theorem harmonicBasis_apply_corner (hK : sierpinskiIFS.IsAttractor K) (i j : Fin 3) :
    (harmonicBasis hK i : C(K, ℝ)) ⟨corner j, corner_mem_of_isAttractor hK j⟩ =
      (Pi.single i 1 : Fin 3 → ℝ) j := by
  rw [← harmonicBasis_repr_apply hK, Module.Basis.repr_self, Finsupp.coe_single]

/-- The harmonic functions `h₀, h₁, h₂` take values in `[0, 1]`. -/
theorem harmonicBasis_apply_mem_Icc (hK : sierpinskiIFS.IsAttractor K) (i : Fin 3) (x : K) :
    (harmonicBasis hK i : C(K, ℝ)) x ∈ Icc (0 : ℝ) 1 := by
  refine mem_Icc_of_mem_harmonicSubmodule hK (harmonicBasis hK i).property (fun j ↦ ?_) x
  rw [harmonicBasis_apply_corner, Pi.single_apply]
  split <;> simp

/-- A harmonic function on the gasket is the combination `∑ᵢ u(pᵢ) hᵢ` of `h₀, h₁, h₂` with its
corner values as coefficients. -/
theorem apply_eq_sum_corner_mul_harmonicBasis (hK : sierpinskiIFS.IsAttractor K) {u : C(K, ℝ)}
    (hu : u ∈ harmonicSubmodule K) (x : K) :
    u x = ∑ i, u ⟨corner i, corner_mem_of_isAttractor hK i⟩ * (harmonicBasis hK i : C(K, ℝ)) x := by
  have h := congrArg (fun v : harmonicSubmodule K ↦ (v : C(K, ℝ)) x)
    ((harmonicBasis hK).sum_repr ⟨u, hu⟩)
  simpa using h.symm

/-- The harmonic functions `h₀, h₁, h₂` sum to `1` at every point of the gasket. -/
theorem sum_harmonicBasis_apply (hK : sierpinskiIFS.IsAttractor K) (x : K) :
    ∑ i, (harmonicBasis hK i : C(K, ℝ)) x = 1 := by
  simpa using (apply_eq_sum_corner_mul_harmonicBasis hK (one_mem_harmonicSubmodule K) x).symm

end TauCeti.SierpinskiGasket
