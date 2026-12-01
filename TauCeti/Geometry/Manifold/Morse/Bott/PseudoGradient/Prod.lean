/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Chart.Prod
public import TauCeti.Geometry.Manifold.Morse.Bott.Flow
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence

/-!
# Morse–Bott pseudo-gradients on a product manifold

Let `X` be a pseudo-gradient field adapted to `f` on `M` in the Morse–Bott sense
(`TauCeti.IsBottAdaptedPseudoGradient`), and `Y` one adapted to `g` on `N`. Then the product field
`(X, Y)` is adapted to the separated sum `f ∘ Prod.fst + g ∘ Prod.snd` on `M × N`
(`TauCeti.IsBottAdaptedPseudoGradient.prod`). Near a critical point `(x, y)` it is linear in the
product of Morse–Bott charts at `x` and at `y` (`TauCeti.MorseBottChart.prod`), and away from the
critical points the separated sum strictly decreases along it, because neither summand increases
and one of them strictly decreases.

The zero field is adapted to every constant function (`TauCeti.IsBottAdaptedPseudoGradient.zero`):
every point is critical, and the zero field is linear, with all weights `0`, in the translated
preferred charts (`TauCeti.MorseBottChart.const`). So if `X` is adapted to `f` on `M`, then
`(X, 0)` is adapted to the pulled-back function `f ∘ Prod.fst` on `M × N`
(`TauCeti.IsBottAdaptedPseudoGradient.comp_fst`). For a Morse function `f`, this is the
pulled-back gradient of a trivial bundle `M × N → M`: the critical submanifolds of `f ∘ Prod.fst`
are the fibres `{p} × N` over the critical points `p` of `f`, and `(X, 0)` is the horizontal lift
of `X` for the product connection, with the standard normal flow of Morse–Bott theory. In
particular every Morse function on a compact manifold `M` pulls back to a Morse–Bott function on
`M × N` with an adapted pseudo-gradient
(`TauCeti.IsMorse.exists_isBottAdaptedPseudoGradient_comp_fst`).

On compact Hausdorff manifolds the flow of `(X, Y)` is the product of the two flows, and its stable
and unstable sets are the products of those of `X` and `Y`. For `(X, 0)` the flow moves only the
first component, so the stable set of `(p, q)` is `W^s(p) × {q}` and the forward endpoint of
`(y, z)` is `(ω(y), z)`: the trajectories from `{p} × N` to `{p'} × N` are the products of the
trajectories from `p` to `p'` with the points of `N`, and both endpoint maps to `N` are the second
projection. This is the trajectory description behind the Bott complex of a Morse function times a
manifold (`TauCeti.BottChainData.morseProd`).

Morse–Bott charts for the model `𝓘(ℝ, E × E')` are read in the product charts of `M × N` with
values in the normed space `E × E'` (`TauCeti.chartedSpaceProd`, a local instance).

## Main declarations

* `TauCeti.IsBottAdaptedPseudoGradient.prod`: the product field is adapted to the separated sum.
* `TauCeti.IsBottAdaptedPseudoGradient.zero`: the zero field is adapted to a constant function.
* `TauCeti.IsBottAdaptedPseudoGradient.comp_fst` and
  `TauCeti.IsBottAdaptedPseudoGradient.comp_snd`: `(X, 0)` is adapted to `f ∘ Prod.fst`, and
  `(0, Y)` to `g ∘ Prod.snd`.
* `TauCeti.IsMorse.exists_isBottAdaptedPseudoGradient_comp_fst`: a Morse function on a compact
  manifold, pulled back to `M × N`, has a Morse–Bott adapted pseudo-gradient.
* `TauCeti.IsBottAdaptedPseudoGradient.flow_prod`,
  `TauCeti.IsBottAdaptedPseudoGradient.stableSet_prod` and
  `TauCeti.IsBottAdaptedPseudoGradient.unstableSet_prod`: the flow, stable and unstable sets of a
  product field are products.
* `TauCeti.IsBottAdaptedPseudoGradient.flow_comp_fst_apply`,
  `TauCeti.IsBottAdaptedPseudoGradient.stableSet_comp_fst`,
  `TauCeti.IsBottAdaptedPseudoGradient.stableEndpoint_comp_fst` and their unstable counterparts:
  the flow of `(X, 0)` and its endpoint maps.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (Morse–Bott functions and their gradient flows).
* A. Banyaga and D. E. Hurtubise, *Lectures on Morse Homology*, Kluwer, 2004, Section 3.5
  (Morse–Bott functions).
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

namespace IsBottAdaptedPseudoGradient

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] {f : M → ℝ} {g : N → ℝ}
  {X : (z : M) → TangentSpace 𝓘(ℝ, E) z} {Y : (z : N) → TangentSpace 𝓘(ℝ, E') z}

/-- **The product of Morse–Bott pseudo-gradients.** If `X` is a pseudo-gradient adapted to `f` on
`M` and `Y` one adapted to `g` on `N`, both in the Morse–Bott sense, then the product field
`(X, Y)` is a pseudo-gradient adapted to the separated sum `f ∘ Prod.fst + g ∘ Prod.snd` on
`M × N`. -/
theorem prod (hX : IsBottAdaptedPseudoGradient f X) (hY : IsBottAdaptedPseudoGradient g Y) :
    IsBottAdaptedPseudoGradient (f ∘ Prod.fst + g ∘ Prod.snd) (Manifold.prodVectorField X Y) where
  contMDiff := Manifold.contMDiff_prodVectorField_chartedSpaceProd hX.contMDiff hY.contMDiff
  mvfderiv_apply_lt_zero p hp := by
    have hfp := hX.mdifferentiable p.1
    have hgp := hY.mdifferentiable p.2
    rw [Ne, mfderiv_comp_fst_add_comp_snd_eq_zero_iff_chartedSpaceProd hfp hgp, not_and_or] at hp
    rw [modelWithCornersSelf_prod, mvfderiv_comp_fst_add_comp_snd_apply hfp hgp,
      Manifold.prodVectorField_fst, Manifold.prodVectorField_snd]
    rcases hp with hp | hp
    · exact add_neg_of_neg_of_nonpos (hX.mvfderiv_apply_lt_zero _ hp) (hY.mvfderiv_apply_nonpos _)
    · exact add_neg_of_nonpos_of_neg (hX.mvfderiv_apply_nonpos _) (hY.mvfderiv_apply_lt_zero _ hp)
  exists_morseBottChart p hp := by
    obtain ⟨p₁, p₂⟩ := p
    obtain ⟨h₁, h₂⟩ := (mfderiv_comp_fst_add_comp_snd_eq_zero_iff_chartedSpaceProd
      (hX.mdifferentiable p₁) (hY.mdifferentiable p₂)).1 hp
    obtain ⟨φ, hφ⟩ := hX.exists_morseBottChart p₁ h₁
    obtain ⟨ψ, hψ⟩ := hY.exists_morseBottChart p₂ h₂
    exact ⟨φ.prod ψ, φ.forall_coord_mfderiv_prod ψ hφ hψ⟩

omit [IsManifold 𝓘(ℝ, E') ∞ N] in
variable (E M) in
/-- **The zero field is adapted to a constant function** in the Morse–Bott sense: every point is a
critical point, and the zero field is linear, with all weights `0`, in the Morse–Bott chart
`TauCeti.MorseBottChart.const` of the constant function. -/
theorem zero [FiniteDimensional ℝ E] (c : ℝ) :
    IsBottAdaptedPseudoGradient (fun _ : M ↦ c) (0 : (z : M) → TangentSpace 𝓘(ℝ, E) z) where
  contMDiff := (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E) : M → Type _)).of_le le_top
  mvfderiv_apply_lt_zero _ hx := absurd (mfderiv_const ..) hx
  exists_morseBottChart x _ :=
    ⟨MorseBottChart.const E c x, fun _ _ ↦ MorseBottChart.coord_mfderiv_const_zero c x⟩

/-- **The pulled-back pseudo-gradient on a product.** If `X` is adapted to `f` on `M` in the
Morse–Bott sense, then `(X, 0)` is adapted to `f ∘ Prod.fst` on `M × N`. Its critical submanifolds
are the products `C × N` of the critical submanifolds `C` of `f` with `N`. -/
theorem comp_fst [FiniteDimensional ℝ E'] (hX : IsBottAdaptedPseudoGradient f X) :
    IsBottAdaptedPseudoGradient (f ∘ Prod.fst)
      (Manifold.prodVectorField X (0 : (z : N) → TangentSpace 𝓘(ℝ, E') z)) := by
  have h := hX.prod (zero E' N 0)
  have hf : f ∘ Prod.fst + (fun _ : N ↦ (0 : ℝ)) ∘ Prod.snd = f ∘ Prod.fst := by
    ext
    simp
  rwa [hf] at h

/-- **The pulled-back pseudo-gradient on a product**, from the second factor: if `Y` is adapted to
`g` on `N` in the Morse–Bott sense, then `(0, Y)` is adapted to `g ∘ Prod.snd` on `M × N`. -/
theorem comp_snd [FiniteDimensional ℝ E] (hY : IsBottAdaptedPseudoGradient g Y) :
    IsBottAdaptedPseudoGradient (g ∘ Prod.snd)
      (Manifold.prodVectorField (0 : (z : M) → TangentSpace 𝓘(ℝ, E) z) Y) := by
  have h := (zero E M 0).prod hY
  have hg : (fun _ : M ↦ (0 : ℝ)) ∘ Prod.fst + g ∘ Prod.snd = g ∘ Prod.snd := by
    ext
    simp
  rwa [hg] at h

/-! ### The flow, stable and unstable sets of a product -/

section Flow

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [CompactSpace M] [T2Space M]
  [CompactSpace N] [T2Space N] (hX : IsBottAdaptedPseudoGradient f X)
  (hY : IsBottAdaptedPseudoGradient g Y)

/-- The flow of a field adapted to `f` in the Morse–Bott sense depends only on the field: two
proofs of adaptedness of the same field, to possibly different functions, have the same flow. -/
private theorem flow_eq_flow {f' : M → ℝ} (hX' : IsBottAdaptedPseudoGradient f' X) :
    hX.flow = hX'.flow :=
  Flow.ext fun t y ↦ by rw [hX.flow_apply, hX'.flow_apply]

/-- **The flow of a product of Morse–Bott pseudo-gradients is the product of the flows.** This is
not a `simp` lemma: `TauCeti.IsBottAdaptedPseudoGradient.flow_prod_apply`, `stableSet_prod` and
`unstableSet_prod` are the `simp` forms of its consequences. -/
theorem flow_prod : (hX.prod hY).flow = hX.flow.prod hY.flow := by
  refine Flow.ext fun t p ↦ ?_
  have hγ : IsMIntegralCurve (fun s ↦ (hX.flow s p.1, hY.flow s p.2))
      (Manifold.prodVectorField X Y) := by
    have h := (hX.isMIntegralCurve_flow p.1).prodMk (hY.isMIntegralCurve_flow p.2)
    rwa [← modelWithCornersSelf_prod] at h
  have h := globalFlow_eq_of_isMIntegralCurve ((hX.prod hY).contMDiff.of_le (by simp))
    (hX.prod hY).isCompleteVectorField hγ t
  simp only [Flow.map_zero_apply] at h
  rw [Flow.prod_apply, ← h, (hX.prod hY).flow_apply]
  exact (globalFlow_apply ..).symm

/-- The flow of a product of Morse–Bott pseudo-gradients acts on each component by the flow of the
corresponding factor. -/
@[simp]
theorem flow_prod_apply (t : ℝ) (p : M × N) :
    (hX.prod hY).flow t p = (hX.flow t p.1, hY.flow t p.2) := by
  rw [hX.flow_prod hY, Flow.prod_apply]

/-- **The stable sets of a product of Morse–Bott pseudo-gradients are the products of the stable
sets.** -/
@[simp]
theorem stableSet_prod (a : M × N) :
    (hX.prod hY).flow.stableSet a = hX.flow.stableSet a.1 ×ˢ hY.flow.stableSet a.2 := by
  rw [hX.flow_prod hY, Flow.stableSet_prod]

/-- **The unstable sets of a product of Morse–Bott pseudo-gradients are the products of the
unstable sets.** -/
@[simp]
theorem unstableSet_prod (a : M × N) :
    (hX.prod hY).flow.unstableSet a = hX.flow.unstableSet a.1 ×ˢ hY.flow.unstableSet a.2 := by
  rw [hX.flow_prod hY, Flow.unstableSet_prod]

omit [FiniteDimensional ℝ E'] [CompactSpace N] [T2Space N] in
/-- The flow of the zero field is the identity. -/
@[simp]
theorem flow_zero_apply (c : ℝ) (t : ℝ) (y : M) : (zero E M c).flow t y = y :=
  (zero E M c).flow_apply_of_mfderiv_eq_zero (mfderiv_const ..) t

omit [FiniteDimensional ℝ E'] [CompactSpace N] [T2Space N] in
/-- The stable set of a point for the zero field is the point itself. -/
@[simp]
theorem stableSet_zero (c : ℝ) (y : M) : (zero E M c).flow.stableSet y = {y} := by
  ext z
  rw [Flow.mem_stableSet, mem_singleton_iff]
  simp only [flow_zero_apply, tendsto_const_nhds_iff]

omit [FiniteDimensional ℝ E'] [CompactSpace N] [T2Space N] in
/-- The unstable set of a point for the zero field is the point itself. -/
@[simp]
theorem unstableSet_zero (c : ℝ) (y : M) : (zero E M c).flow.unstableSet y = {y} := by
  ext z
  rw [Flow.mem_unstableSet, mem_singleton_iff]
  simp only [flow_zero_apply, tendsto_const_nhds_iff]

/-- **The flow of the pulled-back pseudo-gradient** `(X, 0)` moves only the first component, by
the flow of `X`. -/
@[simp]
theorem flow_comp_fst_apply (t : ℝ) (p : M × N) :
    (hX.comp_fst (E' := E') (N := N)).flow t p = (hX.flow t p.1, p.2) := by
  rw [flow_eq_flow _ (hX.prod (zero E' N 0)), flow_prod_apply hX (zero E' N 0), flow_zero_apply]

/-- **The stable sets of the pulled-back pseudo-gradient** `(X, 0)`: the stable set of `(p, q)` is
`W^s(p) × {q}`. -/
@[simp]
theorem stableSet_comp_fst (a : M × N) :
    (hX.comp_fst (E' := E') (N := N)).flow.stableSet a = hX.flow.stableSet a.1 ×ˢ {a.2} := by
  rw [flow_eq_flow _ (hX.prod (zero E' N 0)), stableSet_prod hX (zero E' N 0), stableSet_zero]

/-- **The unstable sets of the pulled-back pseudo-gradient** `(X, 0)`: the unstable set of `(p, q)`
is `W^u(p) × {q}`. -/
@[simp]
theorem unstableSet_comp_fst (a : M × N) :
    (hX.comp_fst (E' := E') (N := N)).flow.unstableSet a = hX.flow.unstableSet a.1 ×ˢ {a.2} := by
  rw [flow_eq_flow _ (hX.prod (zero E' N 0)), unstableSet_prod hX (zero E' N 0), unstableSet_zero]

/-- **The forward endpoint map of the pulled-back pseudo-gradient** `(X, 0)` is the forward
endpoint map of `X` on the first component and the identity on the second. -/
@[simp]
theorem stableEndpoint_comp_fst (p : M × N) :
    (hX.comp_fst (E' := E') (N := N)).stableEndpoint p = (hX.stableEndpoint p.1, p.2) := by
  refine (hX.comp_fst (E' := E') (N := N)).stableEndpoint_eq_iff_mem_stableSet.2 ?_
  rw [stableSet_comp_fst hX]
  exact ⟨(hX.stableEndpoint_eq_iff_mem_stableSet).1 rfl, rfl⟩

/-- **The backward endpoint map of the pulled-back pseudo-gradient** `(X, 0)` is the backward
endpoint map of `X` on the first component and the identity on the second. -/
@[simp]
theorem unstableEndpoint_comp_fst (p : M × N) :
    (hX.comp_fst (E' := E') (N := N)).unstableEndpoint p = (hX.unstableEndpoint p.1, p.2) := by
  refine (hX.comp_fst (E' := E') (N := N)).unstableEndpoint_eq_iff_mem_unstableSet.2 ?_
  rw [unstableSet_comp_fst hX]
  exact ⟨(hX.unstableEndpoint_eq_iff_mem_unstableSet).1 rfl, rfl⟩

end Flow

end IsBottAdaptedPseudoGradient

/-- **Morse functions pulled back to a product have Morse–Bott pseudo-gradients.** For a Morse
function `f` on a compact boundaryless manifold `M` and any manifold `N` modelled on a
finite-dimensional space, the pulled-back function `f ∘ Prod.fst` on `M × N` has a pseudo-gradient
adapted to it in the Morse–Bott sense, of the form `(X, 0)` for an adapted pseudo-gradient `X` of
`f`. -/
theorem IsMorse.exists_isBottAdaptedPseudoGradient_comp_fst [IsManifold 𝓘(ℝ, E) ∞ M]
    [IsManifold 𝓘(ℝ, E') ∞ N] [CompactSpace M] [T2Space M] [FiniteDimensional ℝ E'] {f : M → ℝ}
    (hf : IsMorse 𝓘(ℝ, E) f) :
    ∃ X : (z : M) → TangentSpace 𝓘(ℝ, E) z, IsAdaptedPseudoGradient f X ∧
      IsBottAdaptedPseudoGradient (f ∘ Prod.fst)
        (Manifold.prodVectorField X (0 : (z : N) → TangentSpace 𝓘(ℝ, E') z)) :=
  let ⟨X, hX⟩ := hf.exists_isAdaptedPseudoGradient
  ⟨X, hX, hX.isBottAdaptedPseudoGradient.comp_fst⟩

end TauCeti
