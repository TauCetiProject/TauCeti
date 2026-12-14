/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import TauCeti.Geometry.Manifold.IsManifold.Prod
public import TauCeti.Geometry.Manifold.Morse.Bott.Chart.Basic
public import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Products of Morse–Bott charts

Let `φ` be a Morse–Bott chart (`TauCeti.MorseBottChart`) for `f` at `x ∈ M` and `ψ` one for `g`
at `y ∈ N`. The product chart `φ × ψ` of `M × N`, with the coordinates and weights of `φ` followed
by those of `ψ`, is a Morse–Bott chart for the separated sum `f ∘ Prod.fst + g ∘ Prod.snd` at
`(x, y)` (`TauCeti.MorseBottChart.prod`): the two normal forms add up. If a vector field `X` is
the linear field `z ↦ (-wᵢ zᵢ)ᵢ` in `φ` and `Y` is the linear field in `ψ`, then the product field
`(X, Y)` is the linear field in `φ × ψ` (`TauCeti.MorseBottChart.coord_mfderiv_prod`).

Taking the product of a Morse–Bott chart of `f` with a Morse–Bott chart of a constant function on
`N` (`TauCeti.MorseBottChart.const`, all of whose weights are `0`) gives the Morse–Bott charts of
`f ∘ Prod.fst` on `M × N` along the critical submanifolds `C × N`, whose coordinates along `N` all
have weight `0`.

Products of Morse charts (`TauCeti.MorseChart.prod`) are the products of their underlying
Morse–Bott charts.

Morse–Bott charts for the model `𝓘(ℝ, E × E')` are read in the product charts of `M × N` with
values in the normed space `E × E'` (`TauCeti.chartedSpaceProd`, a local instance).

## Main declarations

* `TauCeti.MorseBottChart.prodIndexEquiv`: the coordinates of `E × E'` are those of `E` followed
  by those of `E'`.
* `TauCeti.MorseBottChart.prod`: the product of Morse–Bott charts, a Morse–Bott chart for the
  separated sum.
* `TauCeti.MorseBottChart.coord_mfderiv_prod` and
  `TauCeti.MorseBottChart.forall_coord_mfderiv_prod`: the product of linear fields is linear in the
  product chart.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (Morse–Bott functions and their gradient flows).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N]
  [ChartedSpace E' N] {f : M → ℝ} {g : N → ℝ}

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

variable (E E') in
/-- The coordinates of `E × E'` in a product of Morse–Bott charts (`TauCeti.MorseBottChart.prod`)
are indexed by those of `E` followed by those of `E'`. -/
noncomputable def MorseBottChart.prodIndexEquiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] :
    Fin (Module.finrank ℝ (E × E')) ≃ Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ E') :=
  (finCongr Module.finrank_prod).trans finSumFinEquiv.symm

namespace MorseBottChart

section prodIndexEquiv

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- The coordinates of `E` come first among those of `E × E'`. -/
@[simp]
theorem prodIndexEquiv_symm_inl (j : Fin (Module.finrank ℝ E)) :
    (prodIndexEquiv E E').symm (Sum.inl j) =
      Fin.cast Module.finrank_prod.symm (Fin.castAdd _ j) := by
  simp [prodIndexEquiv]

/-- The coordinates of `E'` come last among those of `E × E'`. -/
@[simp]
theorem prodIndexEquiv_symm_inr (j : Fin (Module.finrank ℝ E')) :
    (prodIndexEquiv E E').symm (Sum.inr j) =
      Fin.cast Module.finrank_prod.symm (Fin.natAdd _ j) := by
  simp [prodIndexEquiv]

/-- The first coordinates of `E × E'` are those of `E`. -/
@[simp]
theorem prodIndexEquiv_cast_castAdd (j : Fin (Module.finrank ℝ E)) :
    prodIndexEquiv E E' (Fin.cast Module.finrank_prod.symm (Fin.castAdd _ j)) = Sum.inl j := by
  rw [← prodIndexEquiv_symm_inl, Equiv.apply_symm_apply]

/-- The last coordinates of `E × E'` are those of `E'`. -/
@[simp]
theorem prodIndexEquiv_cast_natAdd (j : Fin (Module.finrank ℝ E')) :
    prodIndexEquiv E E' (Fin.cast Module.finrank_prod.symm (Fin.natAdd _ j)) = Sum.inr j := by
  rw [← prodIndexEquiv_symm_inr, Equiv.apply_symm_apply]

end prodIndexEquiv

/-! ### Products of Morse–Bott charts -/

section Prod

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] {x : M} {y : N}

/-- **The product of two Morse–Bott charts.** If `φ` is a Morse–Bott chart for `f` at `x` and `ψ`
one for `g` at `y`, then the product chart `φ × ψ`, with the coordinates and weights of `φ`
followed by those of `ψ`, is a Morse–Bott chart for the separated sum
`f ∘ Prod.fst + g ∘ Prod.snd` at `(x, y)`. -/
noncomputable def prod (φ : MorseBottChart E f x) (ψ : MorseBottChart E' g y) :
    MorseBottChart (E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (x, y) :=
  haveI := φ.finiteDimensional
  haveI := ψ.finiteDimensional
  { toChart := φ.toChart.prod ψ.toChart
    mem_maximalAtlas := by
      have h := IsManifold.mem_maximalAtlas_prod φ.mem_maximalAtlas ψ.mem_maximalAtlas
      rwa [← modelWithCornersSelf_prod] at h
    mem_source := ⟨φ.mem_source, ψ.mem_source⟩
    apply_self := by simp
    coord := (φ.coord.prodCongr ψ.coord).trans
      ((LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.trans
        (LinearEquiv.funCongrLeft ℝ ℝ (prodIndexEquiv E E')))
    weight i := Sum.elim φ.weight ψ.weight (prodIndexEquiv E E' i)
    weight_eq_neg_one_or_eq_zero_or_eq_one i := by
      rcases prodIndexEquiv E E' i with j | j
      · exact φ.weight_eq_neg_one_or_eq_zero_or_eq_one j
      · exact ψ.weight_eq_neg_one_or_eq_zero_or_eq_one j
    eq_quadratic p hp := by
      obtain ⟨hp₁, hp₂⟩ := hp
      simp only [Pi.add_apply, comp_apply, φ.eq_quadratic p.1 hp₁, ψ.eq_quadratic p.2 hp₂]
      rw [← Equiv.sum_comp (prodIndexEquiv E E').symm, Fintype.sum_sum_type]
      simp
      ring }

variable (φ : MorseBottChart E f x) (ψ : MorseBottChart E' g y)

/-- The chart of a product of Morse–Bott charts is the product chart. -/
@[simp]
theorem prod_toChart : (φ.prod ψ).toChart = φ.toChart.prod ψ.toChart := by
  rw [prod]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- The coordinates of a product of Morse–Bott charts are those of the first chart followed by
those of the second. -/
@[simp]
theorem prod_coord_apply (v : E × E') (i : Fin (Module.finrank ℝ (E × E'))) :
    (φ.prod ψ).coord v i = Sum.elim (φ.coord v.1) (ψ.coord v.2) (prodIndexEquiv E E' i) := by
  rcases h : prodIndexEquiv E E' i with j | j <;> simp [prod, h]

/-- A vector of `E × E'` with given coordinates in a product of Morse–Bott charts: its components
have the coordinates of `E` and of `E'` respectively. -/
@[simp]
theorem prod_coord_symm_apply (c : Fin (Module.finrank ℝ (E × E')) → ℝ) :
    (φ.prod ψ).coord.symm c =
      (φ.coord.symm fun j ↦ c ((prodIndexEquiv E E').symm (Sum.inl j)),
        ψ.coord.symm fun j ↦ c ((prodIndexEquiv E E').symm (Sum.inr j))) := by
  rw [LinearEquiv.symm_apply_eq]
  ext i
  obtain ⟨k, rfl⟩ := (prodIndexEquiv E E').symm.surjective i
  rw [prod_coord_apply, Equiv.apply_symm_apply]
  rcases k with j | j <;> simp

/-- The weights of a product of Morse–Bott charts are those of the first chart followed by those
of the second. -/
@[simp]
theorem prod_weight_apply (i : Fin (Module.finrank ℝ (E × E'))) :
    (φ.prod ψ).weight i = Sum.elim φ.weight ψ.weight (prodIndexEquiv E E' i) := by
  rw [prod]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **The product of linear fields is linear in the product of Morse–Bott charts.** If, at `p.1`,
`X` is the linear field `z ↦ (-wᵢ zᵢ)ᵢ` in the Morse–Bott chart `φ`, and `Y` is the linear field
in the Morse–Bott chart `ψ` at `p.2`, then the product field `(X, Y)` is the linear field in the
product chart at `p`. -/
theorem coord_mfderiv_prod {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
    {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z} {p : M × N} (hp : p ∈ (φ.prod ψ).toChart.source)
    (hφ : φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart p.1 (X p.1)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart p.1) i))
    (hψ : ψ.coord (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') ψ.toChart p.2 (Y p.2)) =
      fun i ↦ -(ψ.weight i * ψ.coord (ψ.toChart p.2) i)) :
    (φ.prod ψ).coord (mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E × E') (φ.prod ψ).toChart p
      (Manifold.prodVectorField X Y p)) =
      fun i ↦ -((φ.prod ψ).weight i * (φ.prod ψ).coord ((φ.prod ψ).toChart p) i) := by
  have := φ.finiteDimensional
  have := ψ.finiteDimensional
  rw [prod_toChart] at hp ⊢
  obtain ⟨hp₁, hp₂⟩ := hp
  have hD : mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E × E') (φ.toChart.prod ψ.toChart) p
      (Manifold.prodVectorField X Y p) =
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart p.1 (X p.1),
        mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') ψ.toChart p.2 (Y p.2)) : E × E') := by
    -- Mathlib's `mfderiv_prodMap` is stated for the product model and product charts; the
    -- product model is `𝓘(ℝ, E × E')` and the product charts on `E × E'` are its own chart.
    have h := mfderiv_prodMap (φ.mdifferentiableAt_toChart hp₁) (ψ.mdifferentiableAt_toChart hp₂)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    rw [← Manifold.prodVectorField_fst X Y p, ← Manifold.prodVectorField_snd X Y p]
    exact congr($h (Manifold.prodVectorField X Y p))
  ext i
  rw [hD, prod_coord_apply, prod_weight_apply, prod_coord_apply]
  rcases prodIndexEquiv E E' i with j | j
  · exact congrFun hφ j
  · exact congrFun hψ j

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **The product of linear fields is linear in the product of Morse–Bott charts**, at every point
of its source, when `X` is the linear field in `φ` and `Y` the linear field in `ψ` at every point
of their sources. -/
theorem forall_coord_mfderiv_prod {X : (z : M) → TangentSpace 𝓘(ℝ, E) z}
    {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z}
    (hφ : ∀ z ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart z (X z)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart z) i))
    (hψ : ∀ z ∈ ψ.toChart.source, ψ.coord (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') ψ.toChart z (Y z)) =
      fun i ↦ -(ψ.weight i * ψ.coord (ψ.toChart z) i)) :
    ∀ p ∈ (φ.prod ψ).toChart.source, (φ.prod ψ).coord (mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E × E')
      (φ.prod ψ).toChart p (Manifold.prodVectorField X Y p)) =
      fun i ↦ -((φ.prod ψ).weight i * (φ.prod ψ).coord ((φ.prod ψ).toChart p) i) := by
  intro p hp
  have hp' := hp
  rw [prod_toChart] at hp'
  exact φ.coord_mfderiv_prod ψ hp (hφ p.1 hp'.1) (hψ p.2 hp'.2)

end Prod

end MorseBottChart

end TauCeti
