/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Prod
public import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice
public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
public import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Morse.Bott.PseudoGradient.Prod
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence

/-!
# Pseudo-gradients on a product manifold

Let `X` be a pseudo-gradient field adapted to a Morse function `f` on `M`, and `Y` one adapted to
a Morse function `g` on `N`. Then the product field `(X, Y)` is a pseudo-gradient field adapted to
the separated sum `f ∘ Prod.fst + g ∘ Prod.snd` on `M × N`. When `M` and `N` are compact Hausdorff,
so that these fields have global flows, the flow of `(X, Y)` is the product of the two flows, and
its stable and unstable manifolds are the products of those of `X` and `Y`. These are the product
Morse data with which the Morse complex of `M × N` is compared to the tensor product of the Morse
complexes of `M` and `N` (Hutchings, §3, Exercise 2). That the product field is Morse–Smale when
`X` and `Y` are is `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.prod`, in
`TauCeti.Geometry.Manifold.Morse.Stable.Pair.Prod`.

Near a critical point `(x, y)` the product field is linear in the product of Morse charts at `x`
and at `y`, whose coordinates and weights are those of the two factors placed side by side
(`TauCeti.MorseChart.prod`, `TauCeti.MorseChart.forall_coord_mfderiv_prod`). Away from the critical
points `f ∘ Prod.fst + g ∘ Prod.snd` strictly decreases along `(X, Y)`, because neither summand
increases and one of them strictly decreases.

The adapted pseudo-gradients of `TauCeti.IsAdaptedPseudoGradient` live on manifolds modelled on a
normed space `F` with the model `𝓘(ℝ, F)`. Mathlib's product charts on `M × N` take values in the
type synonym `ModelProd E E'`, with the product model `𝓘(ℝ, E).prod 𝓘(ℝ, E')`. This file reads the
same charts on the normed space `E × E'` (`TauCeti.chartedSpaceProd` and
`TauCeti.isManifold_chartedSpaceProd`, local instances), and transports Mathlib's product results
along `modelWithCornersSelf_prod`.

## Main declarations

* `TauCeti.MorseChart.forall_coord_mfderiv_prod`: the product of fields linear in Morse charts is
  linear in the product Morse chart.
* `TauCeti.IsAdaptedPseudoGradient.prod`: the product field is a pseudo-gradient adapted to the
  separated sum.
* `TauCeti.IsAdaptedPseudoGradient.prod_chartedSpaceSelf`: the same on a product `E × E'` of normed
  spaces, with the charts of the normed space `E × E'`.
* `TauCeti.IsAdaptedPseudoGradient.manifoldMorseIndex_prod_neg_add`: the Morse index of
  `f ∘ Prod.fst + (-g) ∘ Prod.snd`, the function of the product field `(X, -Y)`, at a pair of
  critical points.
* `TauCeti.IsAdaptedPseudoGradient.flow_prod` and `TauCeti.IsAdaptedPseudoGradient.flow_prod_apply`:
  on compact Hausdorff manifolds, its flow is the product of the flows (`Flow.prod`).
* `TauCeti.IsAdaptedPseudoGradient.stableSet_prod` and
  `TauCeti.IsAdaptedPseudoGradient.unstableSet_prod`: its stable and unstable manifolds are the
  products of the stable and unstable manifolds of the factors.
* `TauCeti.IsAdaptedPseudoGradient.flow_prod_neg_apply`,
  `TauCeti.IsAdaptedPseudoGradient.stableSet_prod_neg` and
  `TauCeti.IsAdaptedPseudoGradient.unstableSet_prod_neg`: the same for the product field
  `(X, -Y)`, adapted to `f ∘ Prod.fst + (-g) ∘ Prod.snd`
  (`TauCeti.comp_fst_add_comp_snd_neg_apply`), whose flow runs `Y` backwards.
* `TauCeti.IsAdaptedPseudoGradient.exists_flow_upperLevelPoint_prod_neg_eq`: the point of an orbit
  of `(X, -Y)` on a level is reached by flowing the two components for opposite times.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Definition 2.2.1 (pseudo-gradient fields) and Chapter 4.
* M. Hutchings, *Lecture notes on Morse homology*, 2002, §3, Exercise 2 (the Morse complex of a
  product).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N]
  [ChartedSpace E' N]

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

/-! ### Product fields in product Morse charts -/

/-- **The product of linear fields is linear in the product of Morse charts**, at every point of
its source, when `X` is the linear field in `φ` and `Y` the linear field in `ψ` at every point of
their sources: the Morse–Bott statement `TauCeti.MorseBottChart.forall_coord_mfderiv_prod`, read
for the underlying Morse–Bott charts. -/
theorem MorseChart.forall_coord_mfderiv_prod [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N]
    {f : M → ℝ} {g : N → ℝ} {x : M} {y : N} (φ : MorseChart E f x) (ψ : MorseChart E' g y)
    {X : (z : M) → TangentSpace 𝓘(ℝ, E) z} {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z}
    (hφ : ∀ z ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart z (X z)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart z) i))
    (hψ : ∀ z ∈ ψ.toChart.source, ψ.coord (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') ψ.toChart z (Y z)) =
      fun i ↦ -(ψ.weight i * ψ.coord (ψ.toChart z) i)) :
    ∀ p ∈ (φ.prod ψ).toChart.source, (φ.prod ψ).coord (mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E × E')
      (φ.prod ψ).toChart p (Manifold.prodVectorField X Y p)) =
      fun i ↦ -((φ.prod ψ).weight i * (φ.prod ψ).coord ((φ.prod ψ).toChart p) i) := by
  rw [MorseChart.toMorseBottChart_prod]
  exact φ.toMorseBottChart.forall_coord_mfderiv_prod ψ.toMorseBottChart hφ hψ

/-! ### Products of adapted pseudo-gradients -/

namespace IsAdaptedPseudoGradient

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] {f : M → ℝ} {g : N → ℝ}
  {X : (z : M) → TangentSpace 𝓘(ℝ, E) z} {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z}

/-- **The product of adapted pseudo-gradients.** If `X` is a pseudo-gradient adapted to `f` on `M`
and `Y` one adapted to `g` on `N`, then the product field `(X, Y)` is a pseudo-gradient adapted to
the separated sum `f ∘ Prod.fst + g ∘ Prod.snd` on `M × N`. -/
theorem prod (hX : IsAdaptedPseudoGradient f X) (hY : IsAdaptedPseudoGradient g Y) :
    IsAdaptedPseudoGradient (f ∘ Prod.fst + g ∘ Prod.snd) (Manifold.prodVectorField X Y) where
  contMDiff := (hX.isBottAdaptedPseudoGradient.prod hY.isBottAdaptedPseudoGradient).contMDiff
  mvfderiv_apply_lt_zero :=
    (hX.isBottAdaptedPseudoGradient.prod hY.isBottAdaptedPseudoGradient).mvfderiv_apply_lt_zero
  exists_morseChart p hp := by
    obtain ⟨p₁, p₂⟩ := p
    obtain ⟨h₁, h₂⟩ := (mfderiv_comp_fst_add_comp_snd_eq_zero_iff_chartedSpaceProd
      (hX.mdifferentiable p₁) (hY.mdifferentiable p₂)).1 hp
    obtain ⟨φ, hφ⟩ := hX.exists_morseChart p₁ h₁
    obtain ⟨ψ, hψ⟩ := hY.exists_morseChart p₂ h₂
    exact ⟨φ.prod ψ, φ.forall_coord_mfderiv_prod ψ hφ hψ⟩

/-- **The product of adapted pseudo-gradients on a product of normed spaces**, for the charts of
the normed space `E × E'` itself. These are its product charts (`chartedSpaceSelf_prod`), so if `X`
is a pseudo-gradient adapted to `f` on `E` and `Y` one adapted to `g` on `E'`, then `(X, Y)` is a
pseudo-gradient adapted to `f ∘ Prod.fst + g ∘ Prod.snd` on the normed space `E × E'`. -/
theorem prod_chartedSpaceSelf {f : E → ℝ} {g : E' → ℝ} {X : (z : E) → TangentSpace 𝓘(ℝ, E) z}
    {Y : (z : E') → TangentSpace 𝓘(ℝ, E') z} (hX : IsAdaptedPseudoGradient f X)
    (hY : IsAdaptedPseudoGradient g Y) :
    @IsAdaptedPseudoGradient (E × E') _ _ (E × E') _ (chartedSpaceSelf (E × E')) _
      (f ∘ Prod.fst + g ∘ Prod.snd) (Manifold.prodVectorField X Y) := by
  -- Adaptedness for the product charts transfers along their equality with the charts of `E × E'`.
  have key : ∀ (c : ChartedSpace (E × E') (E × E'))
      (m : @IsManifold _ _ _ _ _ _ _ 𝓘(ℝ, E × E') ∞ (E × E') _ c),
      c = chartedSpaceSelf (E × E') →
      @IsAdaptedPseudoGradient _ _ _ _ _ c m (f ∘ Prod.fst + g ∘ Prod.snd)
        (Manifold.prodVectorField X Y) →
      @IsAdaptedPseudoGradient _ _ _ _ _ (chartedSpaceSelf (E × E')) inferInstance
        (f ∘ Prod.fst + g ∘ Prod.snd) (Manifold.prodVectorField X Y) := by
    rintro c m rfl h
    exact h
  exact key _ _ chartedSpaceSelf_prod (hX.prod hY)

/-- **The Morse index of the function of the product field `(X, -Y)`** at a pair `d` of critical
points of `f` and `g` is `ind d.1 + (dim N - ind d.2)`: the index of
`f ∘ Prod.fst + (-g) ∘ Prod.snd` at `d`, plus the index of `g` at `d.2`, is the index of `f` at
`d.1` plus the dimension of `E'`. -/
theorem manifoldMorseIndex_prod_neg_add [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hX : IsAdaptedPseudoGradient f X) (hY : IsAdaptedPseudoGradient g Y)
    (hg : IsMorse 𝓘(ℝ, E') g) {d : M × N} (hd₀ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f d.1 = 0)
    (hd₁ : mfderiv 𝓘(ℝ, E') 𝓘(ℝ) g d.2 = 0) :
    manifoldMorseIndex 𝓘(ℝ, E × E') (f ∘ Prod.fst + (-g) ∘ Prod.snd) d +
        manifoldMorseIndex 𝓘(ℝ, E') g d.2 =
      manifoldMorseIndex 𝓘(ℝ, E) f d.1 + Module.finrank ℝ E' := by
  have hd₁' : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ) 2 (-g) d.2 :=
    (hY.contMDiffAt_of_mfderiv_eq_zero hd₁).neg.of_le (by simp)
  rw [manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd
    ((hX.contMDiffAt_of_mfderiv_eq_zero hd₀).of_le (by simp)) hd₁', add_assoc,
    (hg.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
      hd₁).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank]

/-! ### The flow, stable and unstable manifolds of a product -/

section Flow

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [CompactSpace M] [T2Space M]
  [CompactSpace N] [T2Space N] (hX : IsAdaptedPseudoGradient f X)
  (hY : IsAdaptedPseudoGradient g Y)

/-- **The flow of a product of pseudo-gradients is the product of the flows.** This is not a `simp`
lemma: `TauCeti.IsAdaptedPseudoGradient.flow_prod_apply`, `stableSet_prod` and `unstableSet_prod`
are the `simp` forms of its consequences. -/
theorem flow_prod : (hX.prod hY).flow = hX.flow.prod hY.flow := by
  rw [← (hX.prod hY).isBottAdaptedPseudoGradient_flow, ← hX.isBottAdaptedPseudoGradient_flow,
    ← hY.isBottAdaptedPseudoGradient_flow]
  exact hX.isBottAdaptedPseudoGradient.flow_prod hY.isBottAdaptedPseudoGradient

/-- The flow of a product of pseudo-gradients acts on each component by the flow of the
corresponding factor. -/
@[simp]
theorem flow_prod_apply (t : ℝ) (p : M × N) :
    (hX.prod hY).flow t p = (hX.flow t p.1, hY.flow t p.2) := by
  rw [hX.flow_prod hY, Flow.prod_apply]

/-- **The stable manifolds of a product of pseudo-gradients are the products of the stable
manifolds.** -/
@[simp]
theorem stableSet_prod (a : M × N) :
    (hX.prod hY).flow.stableSet a = hX.flow.stableSet a.1 ×ˢ hY.flow.stableSet a.2 := by
  rw [hX.flow_prod hY, Flow.stableSet_prod]

/-- **The unstable manifolds of a product of pseudo-gradients are the products of the unstable
manifolds.** -/
@[simp]
theorem unstableSet_prod (a : M × N) :
    (hX.prod hY).flow.unstableSet a = hX.flow.unstableSet a.1 ×ˢ hY.flow.unstableSet a.2 := by
  rw [hX.flow_prod hY, Flow.unstableSet_prod]

/-! ### The product field `(X, -Y)` -/

variable (hg : IsMorse 𝓘(ℝ, E') g)

/-- The unstable manifolds of the product field `(X, -Y)` are the products
`W^u_X × W^s_Y`. -/
theorem unstableSet_prod_neg (c : M × N) :
    (hX.prod (hY.neg hg)).flow.unstableSet c =
      hX.flow.unstableSet c.1 ×ˢ hY.flow.stableSet c.2 := by
  rw [hX.unstableSet_prod (hY.neg hg), ← hY.stableSet_eq_unstableSet_neg hg]

/-- The stable manifolds of the product field `(X, -Y)` are the products `W^s_X × W^u_Y`. -/
theorem stableSet_prod_neg (c : M × N) :
    (hX.prod (hY.neg hg)).flow.stableSet c =
      hX.flow.stableSet c.1 ×ˢ hY.flow.unstableSet c.2 := by
  rw [hX.stableSet_prod (hY.neg hg), ← hY.unstableSet_eq_stableSet_neg hg]

/-- The flow of the product field `(X, -Y)` runs `X` forwards and `Y` backwards. -/
theorem flow_prod_neg_apply (t : ℝ) (c : M × N) :
    (hX.prod (hY.neg hg)).flow t c = (hX.flow t c.1, hY.flow (-t) c.2) := by
  rw [hX.flow_prod_apply (hY.neg hg), hY.neg_flow hg, Flow.reverse_apply]

/-- The orbit of `d` under `(X, -Y)` runs through its point on a level: the first component of
that point flows to `d.1` under `X` in some time `t`, and its second to `d.2` under `Y` in time
`-t`. -/
theorem exists_flow_upperLevelPoint_prod_neg_eq (c : ℝ) (d : M × N) :
    ∃ t, hX.flow t ((hX.prod (hY.neg hg)).upperLevelPoint c d).1 = d.1 ∧
      hY.flow (-t) ((hX.prod (hY.neg hg)).upperLevelPoint c d).2 = d.2 := by
  obtain ⟨t, ht⟩ := (hX.prod (hY.neg hg)).exists_flow_upperLevelPoint_eq c d
  rw [hX.flow_prod_neg_apply hY hg] at ht
  exact ⟨t, congrArg Prod.fst ht, congrArg Prod.snd ht⟩

end Flow

end IsAdaptedPseudoGradient

end TauCeti
