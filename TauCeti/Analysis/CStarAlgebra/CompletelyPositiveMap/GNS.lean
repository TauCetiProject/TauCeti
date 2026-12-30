/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import TauCeti.Analysis.InnerProductSpace.Contraction.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Normed.Operator.Dense.Basic

/-!
# Contractive GNS implementers of completely positive maps

A subunital completely positive map `φ : A →CP B` with `g ∘ φ ≤ f` on positive elements
induces a contraction `f.GNS →L[ℂ] g.GNS` sending the class of `a` to that of `φ a`.
For tracial functionals this is the `L²` implementer used to formulate compact approximation
properties of finite von Neumann algebras. Neither faithfulness nor normalization of the
functionals is required: the norm estimate makes the map descend through the null spaces.

The implementer is uniquely determined by its action on algebra classes. It respects identity
maps and composition. Strong convergence to the identity can be checked on algebra classes.
The construction uses `LinearMap.extendOfNorm`, as does the domination
operator in `PositiveLinearMap.gnsDominationMap`, but here the algebra element itself is mapped
by `φ`.

## References

* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, §16.2.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder CStarAlgebra

namespace CompletelyPositiveMap

variable {A B C : Type*}
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- Subunitality and domination of positive functionals imply contractivity on GNS classes. -/
theorem norm_toGNS_map_le (φ : A →CP B) (f : A →ₚ[ℂ] ℂ) (g : B →ₚ[ℂ] ℂ)
    (hφ : φ 1 ≤ 1) (hfg : ∀ a, 0 ≤ a → g (φ a) ≤ f a) (a : A) :
    ‖g.toGNS (φ a)‖ ≤ ‖f.toGNS a‖ := by
  have hle : g (star (φ a) * φ a) ≤ f (star a * a) :=
    (g.monotone (CompletelyPositiveMapClass.star_map_mul_map_le_of_map_one_le φ hφ a)).trans
      (hfg _ (star_mul_self_nonneg a))
  rw [← g.norm_toGNS_sq, ← f.norm_toGNS_sq] at hle
  have hsq : ‖g.toGNS (φ a)‖ ^ 2 ≤ ‖f.toGNS a‖ ^ 2 := by exact_mod_cast hle
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The GNS extension of `a ↦ φ a`. Its evaluation and contraction laws hold when `φ` is
subunital and the target functional composed with `φ` is dominated by the source functional
on positive elements. -/
def gnsMap (φ : A →CP B) (f : A →ₚ[ℂ] ℂ) (g : B →ₚ[ℂ] ℂ) : f.GNS →L[ℂ] g.GNS :=
  (g.toGNS.toLinearMap.comp φ.toLinearMap).extendOfNorm f.toGNS.toLinearMap

/-- The GNS implementer sends the class of `a` to the class of `φ a`. -/
-- Not a simp lemma: `toGNS_apply` already rewrites algebra classes to completion embeddings.
theorem gnsMap_apply_toGNS (φ : A →CP B) (f : A →ₚ[ℂ] ℂ) (g : B →ₚ[ℂ] ℂ)
    (hφ : φ 1 ≤ 1) (hfg : ∀ a, 0 ≤ a → g (φ a) ≤ f a) (a : A) :
    φ.gnsMap f g (f.toGNS a) = g.toGNS (φ a) :=
  LinearMap.extendOfNorm_eq f.denseRange_toGNS
    ⟨1, fun a ↦ by simpa using φ.norm_toGNS_map_le f g hφ hfg a⟩ a

/-- The contractive GNS implementer is unique among continuous linear maps with the prescribed
values on algebra classes. -/
theorem eq_gnsMap_of_apply_toGNS (φ : A →CP B) (f : A →ₚ[ℂ] ℂ) (g : B →ₚ[ℂ] ℂ)
    (hφ : φ 1 ≤ 1) (hfg : ∀ a, 0 ≤ a → g (φ a) ≤ f a)
    {T : f.GNS →L[ℂ] g.GNS} (hT : ∀ a, T (f.toGNS a) = g.toGNS (φ a)) :
    T = φ.gnsMap f g := by
  symm
  exact LinearMap.extendOfNorm_unique f.denseRange_toGNS 1
    (fun a ↦ by simpa using φ.norm_toGNS_map_le f g hφ hfg a) T (by ext a; exact hT a)

/-- The GNS implementer of a subunital map dominated by the source functional is a contraction. -/
theorem norm_gnsMap_le_one (φ : A →CP B) (f : A →ₚ[ℂ] ℂ) (g : B →ₚ[ℂ] ℂ)
    (hφ : φ 1 ≤ 1) (hfg : ∀ a, 0 ≤ a → g (φ a) ≤ f a) :
    ‖φ.gnsMap f g‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le f.denseRange_toGNS zero_le_one
    fun a ↦ by simpa using φ.norm_toGNS_map_le f g hφ hfg a

/-- A GNS contraction preserves distances up to a square-root bound from a point `x`
where it preserves the norm, for points no farther from the origin than `x`. -/
theorem dist_toGNS_sq_le_of_norm_eq (E : A →CP B) (f : A →ₚ[ℂ] ℂ) (g : B →ₚ[ℂ] ℂ)
    (hE : E 1 ≤ 1) (hfg : ∀ a, 0 ≤ a → g (E a) ≤ f a) {x y : A}
    (hx : ‖g.toGNS (E x)‖ = ‖f.toGNS x‖) (hy : ‖f.toGNS y‖ ≤ ‖f.toGNS x‖) :
    dist (f.toGNS y) (f.toGNS x) ^ 2 ≤
      2 * ‖f.toGNS x‖ * dist (g.toGNS (E y)) (g.toGNS (E x)) := by
  have hnorm : ‖E.gnsMap f g (f.toGNS x)‖ = ‖f.toGNS x‖ := by
    rw [E.gnsMap_apply_toGNS f g hE hfg, hx]
  simpa only [E.gnsMap_apply_toGNS f g hE hfg] using
    ContinuousLinearMap.dist_sq_le_of_norm_apply_eq (E.norm_gnsMap_le_one f g hE hfg) hnorm hy

/-- Identity maps induce identity operators on GNS Hilbert spaces. -/
@[simp]
theorem gnsMap_id (f : A →ₚ[ℂ] ℂ) :
    (CompletelyPositiveMap.id A).gnsMap f f = ContinuousLinearMap.id ℂ f.GNS := by
  symm
  exact eq_gnsMap_of_apply_toGNS _ f f (by simp) (by simp) (by simp)

/-- The zero completely positive map induces the zero GNS operator. -/
@[simp]
theorem gnsMap_zero (f : A →ₚ[ℂ] ℂ) (g : B →ₚ[ℂ] ℂ) :
    (0 : A →CP B).gnsMap f g = 0 := by
  symm
  exact eq_gnsMap_of_apply_toGNS _ f g (by simp)
    (by simpa using fun a ha ↦ f.map_nonneg ha) (by simp)

/-- GNS implementers respect composition of subunital maps with compatible functional
domination. -/
theorem gnsMap_comp (φ : A →CP B) (ψ : B →CP C)
    (f : A →ₚ[ℂ] ℂ) (g : B →ₚ[ℂ] ℂ) (h : C →ₚ[ℂ] ℂ)
    (hφ : φ 1 ≤ 1) (hψ : ψ 1 ≤ 1)
    (hfg : ∀ a, 0 ≤ a → g (φ a) ≤ f a)
    (hgh : ∀ b, 0 ≤ b → h (ψ b) ≤ g b) :
    (ψ.comp φ).gnsMap f h = (ψ.gnsMap g h).comp (φ.gnsMap f g) := by
  have hmono : Monotone ψ := by simpa using ψ.toPositiveLinearMap.monotone
  have hcomp : (ψ.comp φ) 1 ≤ 1 := by
    simpa only [comp_apply] using (hmono hφ).trans hψ
  have hfh : ∀ a, 0 ≤ a → h ((ψ.comp φ) a) ≤ f a :=
    fun a ha ↦ by simpa only [comp_apply] using
      (hgh _ (map_nonneg φ ha)).trans (hfg a ha)
  symm
  apply eq_gnsMap_of_apply_toGNS _ f h hcomp hfh
  intro a
  simp only [ContinuousLinearMap.comp_apply, gnsMap_apply_toGNS _ _ _ hφ hfg,
    gnsMap_apply_toGNS _ _ _ hψ hgh, comp_apply]

/-- A unital map with functional domination sends the distinguished GNS vector to the
corresponding distinguished vector. -/
@[simp]
theorem gnsMap_apply_gnsVector (φ : A →CP B) (f : A →ₚ[ℂ] ℂ) (g : B →ₚ[ℂ] ℂ)
    (hφ : φ 1 = 1) (hfg : ∀ a, 0 ≤ a → g (φ a) ≤ f a) :
    φ.gnsMap f g f.gnsVector = g.gnsVector := by
  rw [f.gnsVector_eq_toGNS_one, φ.gnsMap_apply_toGNS f g hφ.le hfg, hφ,
    g.gnsVector_eq_toGNS_one]

/-- For subunital maps decreasing a positive functional, convergence to the identity on GNS
classes is equivalent to strong convergence of their contractive implementers. In particular,
pointwise `L²` convergence of tracial maps can be checked on the original algebra. -/
theorem tendsto_gnsMap_apply_iff {ι : Type*} {l : Filter ι}
    (φ : ι → A →CP A) (f : A →ₚ[ℂ] ℂ)
    (hφ : ∀ i, φ i 1 ≤ 1) (hff : ∀ i a, 0 ≤ a → f (φ i a) ≤ f a) :
    (∀ v : f.GNS, Tendsto (fun i ↦ (φ i).gnsMap f f v) l (𝓝 v)) ↔
      ∀ a : A, Tendsto (fun i ↦ f.toGNS (φ i a)) l (𝓝 (f.toGNS a)) := by
  constructor
  · intro hv a
    simpa only [gnsMap_apply_toGNS _ _ _ (hφ _) (hff _)] using hv (f.toGNS a)
  · intro ha v
    refine ContinuousLinearMap.tendsto_apply_of_dense
      (g := ContinuousLinearMap.id ℂ f.GNS) f.denseRange_toGNS
      (.of_forall fun i ↦ (φ i).norm_gnsMap_le_one f f (hφ i) (hff i)) ?_ v
    rintro _ ⟨a, rfl⟩
    simpa only [gnsMap_apply_toGNS _ _ _ (hφ _) (hff _), ContinuousLinearMap.id_apply]
      using ha a

end CompletelyPositiveMap
