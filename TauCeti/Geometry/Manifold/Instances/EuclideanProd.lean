/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import TauCeti.Geometry.Manifold.ContMDiffMap.Prod
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph

/-!
# Euclidean charts on products

Mathlib charts a product `M × N` of spaces charted on `H` and `H'` on the type synonym
`ModelProd H H'`. For spaces charted on Euclidean spaces this file reads those product charts on a
single Euclidean space: `TauCeti.prodEuclideanChartedSpace` charts `M × N` on
`EuclideanSpace 𝕜 (Fin (n + m))` when `M` and `N` are charted on `EuclideanSpace 𝕜 (Fin n)` and
`EuclideanSpace 𝕜 (Fin m)`, by following the product charts with
`EuclideanSpace.finAddEquivProd.symm` through `Homeomorph.chartedSpaceComp`. A chart `e` of `M`
and a chart `e'` of `N` give the **product chart** `e.prodEuclidean e'` of `M × N`,
`(x, y) ↦ Φ (e x, e' y)` with `Φ = EuclideanSpace.finAddEquivProd.symm`; the preferred charts of
`TauCeti.prodEuclideanChartedSpace` are product charts
(`TauCeti.prodEuclideanChartedSpace_chartAt`). `TauCeti.prodEuclideanChartedSpace_extChartAt`
describes its extended charts, and `TauCeti.nonempty_chartedSpace_prod` charts `M × N` on
`EuclideanSpace 𝕜 (Fin d)` for any `d = n + m`.

When `M` and `N` are `C^r` manifolds, these composite charts make `M × N` a `C^r` manifold
modelled on `EuclideanSpace 𝕜 (Fin (n + m))` (`TauCeti.isManifold_prodEuclideanChartedSpace`), and
the identity map is a `C^r` diffeomorphism between `TauCeti.prodEuclideanChartedSpace` and the
native product charted space (`TauCeti.prodEuclideanDiffeomorph`); in particular the inclusions of
the factors and the projections onto them are `C^r`
(`TauCeti.contMDiff_prodMk_left_prodEuclideanChartedSpace`,
`TauCeti.contMDiff_prodMk_right_prodEuclideanChartedSpace`,
`TauCeti.contMDiff_fst_prodEuclideanChartedSpace`,
`TauCeti.contMDiff_snd_prodEuclideanChartedSpace`). The charts are the change of
model (`Homeomorph.chartedSpaceComp`) along the diffeomorphism of models
`TauCeti.finAddEquivProdSymmDiffeomorph` (`TauCeti.prodEuclideanChartedSpace_eq_chartedSpaceComp`),
so the general results on changes of model along diffeomorphisms apply to them. The product of
charts of the maximal atlases of `M` and `N` lies in the maximal atlas of `M × N`
(`OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas`), and the product `(x, y) ↦ f x g y` of
smooth real functions is smooth for these charts (`ContMDiffMap.prodEuclideanMul`).

`TauCeti.prodEuclideanChartedSpace` is a definition rather than an instance, so that the Euclidean
model can be chosen explicitly alongside Mathlib's product model.
-/

public section

open scoped ContDiff Manifold Topology

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The **product chart** of charts `e` of `M` and `e'` of `N`: the chart `(x, y) ↦ Φ (e x, e' y)`
of `M × N` on `𝕜ⁿ⁺ᵐ`, for the identification `Φ = EuclideanSpace.finAddEquivProd.symm` of
`𝕜ⁿ × 𝕜ᵐ` with `𝕜ⁿ⁺ᵐ`. -/
noncomputable def prodEuclidean (e : OpenPartialHomeomorph M (EuclideanSpace 𝕜 (Fin n)))
    (e' : OpenPartialHomeomorph N (EuclideanSpace 𝕜 (Fin m))) :
    OpenPartialHomeomorph (M × N) (EuclideanSpace 𝕜 (Fin (n + m))) :=
  (e.prod e').trans
    (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm.toHomeomorph.toOpenPartialHomeomorph

variable (e : OpenPartialHomeomorph M (EuclideanSpace 𝕜 (Fin n)))
  (e' : OpenPartialHomeomorph N (EuclideanSpace 𝕜 (Fin m)))

/-- The product chart `e.prodEuclidean e'` is the product chart `e.prod e'` followed by
`EuclideanSpace.finAddEquivProd.symm`. -/
theorem prodEuclidean_eq_trans :
    e.prodEuclidean e' =
      (e.prod e').trans
        (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm.toHomeomorph.toOpenPartialHomeomorph :=
  (rfl)

@[simp, mfld_simps]
theorem prodEuclidean_apply (p : M × N) :
    e.prodEuclidean e' p = (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm (e p.1, e' p.2) :=
  (rfl)

@[simp, mfld_simps]
theorem prodEuclidean_symm_apply (z : EuclideanSpace 𝕜 (Fin (n + m))) :
    (e.prodEuclidean e').symm z =
      (e.symm (EuclideanSpace.finAddEquivProd z).1, e'.symm (EuclideanSpace.finAddEquivProd z).2) :=
  (rfl)

@[simp, mfld_simps]
theorem prodEuclidean_source : (e.prodEuclidean e').source = e.source ×ˢ e'.source := by
  simp [prodEuclidean]

@[simp, mfld_simps]
theorem prodEuclidean_target :
    (e.prodEuclidean e').target =
      EuclideanSpace.finAddEquivProd (𝕜 := 𝕜) ⁻¹' (e.target ×ˢ e'.target) := by
  ext z
  simp [prodEuclidean]

end OpenPartialHomeomorph

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace 𝕜 (Fin n)) M] [ChartedSpace (EuclideanSpace 𝕜 (Fin m)) N]

/-- The product `M × N` of spaces charted on `𝕜ⁿ` and `𝕜ᵐ`, charted on `𝕜ⁿ⁺ᵐ`: the product of
charts of `M` and `N`, followed by the identification `EuclideanSpace.finAddEquivProd` of
`𝕜ⁿ × 𝕜ᵐ` with `𝕜ⁿ⁺ᵐ`. -/
@[instance_reducible]
noncomputable def prodEuclideanChartedSpace :
    ChartedSpace (EuclideanSpace 𝕜 (Fin (n + m))) (M × N) :=
  Homeomorph.chartedSpaceComp (H := ModelProd (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin m)))
    (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm.toHomeomorph (M × N)

/-- The chart of `TauCeti.prodEuclideanChartedSpace` at `x` is the product chart of the charts of
the factors at `x.1` and `x.2`. -/
@[simp, mfld_simps]
theorem prodEuclideanChartedSpace_chartAt (x : M × N) :
    @chartAt _ _ _ _ (prodEuclideanChartedSpace (𝕜 := 𝕜)) x =
      (chartAt (EuclideanSpace 𝕜 (Fin n)) x.1).prodEuclidean
        (chartAt (EuclideanSpace 𝕜 (Fin m)) x.2) :=
  Homeomorph.chartAt_chartedSpaceComp
    (H := ModelProd (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin m))) _ x

/-- The extended chart of `TauCeti.prodEuclideanChartedSpace` at `x` is the product extended chart
at `x`, followed by `EuclideanSpace.finAddEquivProd.symm`. -/
theorem prodEuclideanChartedSpace_extChartAt (x : M × N) :
    (letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
     extChartAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) x) =
      (extChartAt (𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))) x).trans
        (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm.toEquiv.toPartialEquiv := by
  let := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  rw [extChartAt, prodEuclideanChartedSpace_chartAt]
  refine PartialEquiv.ext (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
  simp

/-- A product of spaces charted on `𝕜ⁿ` and `𝕜ᵐ` is charted on `𝕜ᵈ` whenever `n + m = d`, through
`TauCeti.prodEuclideanChartedSpace`. -/
theorem nonempty_chartedSpace_prod {d : ℕ} (h : n + m = d) :
    Nonempty (ChartedSpace (EuclideanSpace 𝕜 (Fin d)) (M × N)) := by
  subst h
  exact ⟨prodEuclideanChartedSpace⟩

/-- The identification `EuclideanSpace.finAddEquivProd.symm` of the product model `𝕜ⁿ × 𝕜ᵐ` with
`𝕜ⁿ⁺ᵐ`, as a `C^r` diffeomorphism of models. Following the product charts of `M × N` with it gives
`TauCeti.prodEuclideanChartedSpace`. -/
noncomputable def finAddEquivProdSymmDiffeomorph (r : ℕ∞ω) :
    ModelProd (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin m))
      ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)),
        𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))⟯
      EuclideanSpace 𝕜 (Fin (n + m)) where
  toEquiv := (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm.toEquiv
  contMDiff_toFun := by
    rw [← modelWithCornersSelf_prod]
    exact (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm.contDiff.contMDiff
  contMDiff_invFun := by
    rw [← modelWithCornersSelf_prod]
    exact (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).contDiff.contMDiff

/-- `TauCeti.finAddEquivProdSymmDiffeomorph r` is `EuclideanSpace.finAddEquivProd.symm`. -/
@[simp]
theorem coe_finAddEquivProdSymmDiffeomorph (r : ℕ∞ω) :
    ⇑(finAddEquivProdSymmDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) r) =
      (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm :=
  (rfl)

/-- The inverse of `TauCeti.finAddEquivProdSymmDiffeomorph r` is
`EuclideanSpace.finAddEquivProd`. -/
@[simp]
theorem coe_finAddEquivProdSymmDiffeomorph_symm (r : ℕ∞ω) :
    ⇑(finAddEquivProdSymmDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) r).symm =
      EuclideanSpace.finAddEquivProd (𝕜 := 𝕜) :=
  (rfl)

/-- The charts `TauCeti.prodEuclideanChartedSpace` are the product charts followed by the
diffeomorphism of models `TauCeti.finAddEquivProdSymmDiffeomorph r`, for every `r`. -/
theorem prodEuclideanChartedSpace_eq_chartedSpaceComp (r : ℕ∞ω) :
    prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) =
      (finAddEquivProdSymmDiffeomorph r).toHomeomorph.chartedSpaceComp (M × N) :=
  (rfl)

/-- When `M` and `N` are `C^r` manifolds modelled on `𝕜ⁿ` and `𝕜ᵐ`,
`TauCeti.prodEuclideanChartedSpace` makes `M × N` a `C^r` manifold modelled on `𝕜ⁿ⁺ᵐ`. -/
theorem isManifold_prodEuclideanChartedSpace (r : ℕ∞ω)
    [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) r M]
    [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) r N] :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r (M × N) :=
  (finAddEquivProdSymmDiffeomorph r).isManifold_chartedSpaceComp (M × N)

/-- The identity map of `M × N` as a `C^r` diffeomorphism between
`TauCeti.prodEuclideanChartedSpace` (modelled on `𝕜ⁿ⁺ᵐ`) and the product charted space (modelled
on `𝕜ⁿ × 𝕜ᵐ`). -/
noncomputable def prodEuclideanDiffeomorph (r : ℕ∞ω) :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    (M × N) ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))),
      𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))⟯ (M × N) :=
  (finAddEquivProdSymmDiffeomorph r).chartedSpaceCompDiffeomorph (M × N)

@[simp]
theorem coe_prodEuclideanDiffeomorph (r : ℕ∞ω) :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ⇑(prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r) = id :=
  (finAddEquivProdSymmDiffeomorph r).coe_chartedSpaceCompDiffeomorph (M × N)

@[simp]
theorem coe_prodEuclideanDiffeomorph_symm (r : ℕ∞ω) :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ⇑(prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r).symm = id :=
  (finAddEquivProdSymmDiffeomorph r).coe_chartedSpaceCompDiffeomorph_symm (M × N)

/-- For `TauCeti.prodEuclideanChartedSpace`, the inclusion `y ↦ (y, b)` of the first factor is
`C^r`. -/
theorem contMDiff_prodMk_left_prodEuclideanChartedSpace {r : ℕ∞ω} (b : N) :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r
      fun y : M ↦ (y, b) := by
  let := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  have h := (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    r).symm.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := b)))
  rwa [coe_prodEuclideanDiffeomorph_symm] at h

/-- For `TauCeti.prodEuclideanChartedSpace`, the inclusion `y ↦ (a, y)` of the second factor is
`C^r`. -/
theorem contMDiff_prodMk_right_prodEuclideanChartedSpace {r : ℕ∞ω} (a : M) :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r
      fun y : N ↦ (a, y) := by
  let := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  have h := (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    r).symm.contMDiff.comp ((contMDiff_const (c := a)).prodMk contMDiff_id)
  rwa [coe_prodEuclideanDiffeomorph_symm] at h

/-- For `TauCeti.prodEuclideanChartedSpace`, the projection `(x, y) ↦ x` onto the first factor is
`C^r`. -/
theorem contMDiff_fst_prodEuclideanChartedSpace {r : ℕ∞ω} :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) r
      (Prod.fst : M × N → M) := by
  let := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  have h := contMDiff_fst.comp
    (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r).contMDiff
  rwa [coe_prodEuclideanDiffeomorph] at h

/-- For `TauCeti.prodEuclideanChartedSpace`, the projection `(x, y) ↦ y` onto the second factor is
`C^r`. -/
theorem contMDiff_snd_prodEuclideanChartedSpace {r : ℕ∞ω} :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) r
      (Prod.snd : M × N → N) := by
  let := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  have h := contMDiff_snd.comp
    (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r).contMDiff
  rwa [coe_prodEuclideanDiffeomorph] at h

end TauCeti

namespace OpenPartialHomeomorph

open TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace 𝕜 (Fin n)) M] [ChartedSpace (EuclideanSpace 𝕜 (Fin m)) N]

attribute [local instance] prodEuclideanChartedSpace

variable {r : ℕ∞ω} [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) r M]
  [IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) r N]

/-- The product of charts of the maximal atlases of `C^r` manifolds `M` and `N` is a chart of the
maximal atlas of `M × N`, charted on `𝕜ⁿ⁺ᵐ` by `TauCeti.prodEuclideanChartedSpace`. -/
theorem prodEuclidean_mem_maximalAtlas {e : OpenPartialHomeomorph M (EuclideanSpace 𝕜 (Fin n))}
    {e' : OpenPartialHomeomorph N (EuclideanSpace 𝕜 (Fin m))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) r M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) r N) :
    e.prodEuclidean e' ∈
      IsManifold.maximalAtlas 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r (M × N) := by
  have : IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r (M × N) :=
    isManifold_prodEuclideanChartedSpace r
  -- Read through the identity diffeomorphism `D` with the product charted space, the product
  -- chart is the product of charts followed by the diffeomorphism of models `Φ`.
  let D := prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r
  let Φ := finAddEquivProdSymmDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) r
  have hp := IsManifold.mem_maximalAtlas_prod he he'
  refine (e.prodEuclidean e').mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · rw [prodEuclidean, coe_trans]
    refine (Φ.contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hp).comp
      (s := (e.prodEuclidean e').source) D.contMDiff.contMDiffOn
      fun p hp ↦ by simpa [D] using hp)).congr fun p _ ↦ ?_
    -- The product chart lands in `ModelProd`, where `prod_apply` does not fire syntactically.
    simp only [D, Φ, Function.comp_apply, coe_prodEuclideanDiffeomorph, id_eq,
      coe_finAddEquivProdSymmDiffeomorph]
    rfl
  · rw [prodEuclidean, coe_trans_symm]
    refine (D.symm.contMDiff.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas hp).comp
      (s := (e.prodEuclidean e').target) Φ.symm.contMDiff.contMDiffOn
      fun z hz ↦ ?_)).congr fun z _ ↦ ?_
    · rw [prodEuclidean_target] at hz
      simpa only [Φ, coe_finAddEquivProdSymmDiffeomorph_symm, Set.mem_preimage, prod_target]
        using hz
    · simp only [D, Φ, Function.comp_apply, coe_prodEuclideanDiffeomorph_symm, id_eq,
        coe_finAddEquivProdSymmDiffeomorph_symm]
      rfl

end OpenPartialHomeomorph

namespace ContMDiffMap

open TauCeti

variable {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]

attribute [local instance] prodEuclideanChartedSpace

/-- The **product** `(x, y) ↦ f x g y` of smooth real functions `f` on `M` and `g` on `N`, as a
smooth function on `M × N` for the charts `TauCeti.prodEuclideanChartedSpace`: the product
`ContMDiffMap.mulProd`, smooth for the product model, read through the identity diffeomorphism
`TauCeti.prodEuclideanDiffeomorph` between the two charted spaces. -/
noncomputable def prodEuclideanMul (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), M; ℝ⟯)
    (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), N; ℝ⟯) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))), M × N; ℝ⟯ :=
  ⟨f.mulProd g, by
    simpa only [coe_prodEuclideanDiffeomorph, Function.comp_id] using (f.mulProd g).contMDiff.comp
      (prodEuclideanDiffeomorph (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N) ∞).contMDiff⟩

/-- As a function, `f.prodEuclideanMul g` is `f.mulProd g`; only the charts of `M × N` differ. -/
theorem coe_prodEuclideanMul (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), M; ℝ⟯)
    (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), N; ℝ⟯) : ⇑(f.prodEuclideanMul g) = ⇑(f.mulProd g) :=
  (rfl)

@[simp]
theorem prodEuclideanMul_apply (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), M; ℝ⟯)
    (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), N; ℝ⟯) (p : M × N) :
    f.prodEuclideanMul g p = f p.1 * g p.2 := by
  rw [coe_prodEuclideanMul, mulProd_apply]

/-- The product `(x, y) ↦ f x g y` is supported in `tsupport f ×ˢ tsupport g`. -/
theorem tsupport_prodEuclideanMul_subset (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), M; ℝ⟯)
    (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), N; ℝ⟯) :
    tsupport (f.prodEuclideanMul g) ⊆ tsupport f ×ˢ tsupport g := by
  rw [coe_prodEuclideanMul]
  exact tsupport_mulProd_subset f g

end ContMDiffMap
