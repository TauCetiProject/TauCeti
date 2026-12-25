/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import TauCeti.Algebra.GroupAction.Prod
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.ContMDiffMap.Prod
public import TauCeti.Geometry.Manifold.Diffeomorph.Prod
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
native product charted space (`TauCeti.prodEuclideanDiffeomorph`); in particular a map into
`M × N` is `C^r` when its components are (`TauCeti.contMDiff_prodMk_prodEuclideanChartedSpace`),
and the inclusions of the factors and the projections onto them are `C^r`
(`TauCeti.contMDiff_prodMk_left_prodEuclideanChartedSpace`,
`TauCeti.contMDiff_prodMk_right_prodEuclideanChartedSpace`,
`TauCeti.contMDiff_fst_prodEuclideanChartedSpace`,
`TauCeti.contMDiff_snd_prodEuclideanChartedSpace`). For products of actions, the maps
`((g, h), (x, y)) ↦ (g, x)` and `((g, h), (x, y)) ↦ (h, y)` out of `(G × H) × (M × N)` are `C^r`
(`TauCeti.contMDiff_prodMap_fst_fst_prodEuclideanChartedSpace`,
`TauCeti.contMDiff_prodMap_snd_snd_prodEuclideanChartedSpace`), hence so is the moved base point
`((g, h), (x, y)) ↦ (u g x, u' h y)` of two smooth actions
(`TauCeti.contMDiff_prodMk_uncurry_prodEuclideanChartedSpace`); for scalar multiplications this
says that the coordinatewise action of `G × H` on `M × N` is `C^r`
(`TauCeti.contMDiffSMul_prodEuclideanChartedSpace`). The charts are the change of
model (`Homeomorph.chartedSpaceComp`) along the diffeomorphism of models
`TauCeti.finAddEquivProdSymmDiffeomorph` (`TauCeti.prodEuclideanChartedSpace_eq_chartedSpaceComp`),
so the general results on changes of model along diffeomorphisms apply to them. It is the
diffeomorphism `TauCeti.euclideanSpaceProdDiffeomorph` from the product manifold `𝕜ⁿ × 𝕜ᵐ`, read out
of the model (`Diffeomorph.toModelProd`). The product of
charts of the maximal atlases of `M` and `N` lies in the maximal atlas of `M × N`
(`OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas`), and the product `(x, y) ↦ f x g y` of
smooth real functions is smooth for these charts (`ContMDiffMap.prodEuclideanMul`).

The structural maps of products are diffeomorphisms for these charts. The swap
`TauCeti.prodEuclideanComm r : M × N ≃ N × M` goes from the atlas on `𝕜ⁿ⁺ᵐ` to the one on `𝕜ᵐ⁺ⁿ`,
and the reassociation `TauCeti.prodEuclideanAssoc r : (M × N) × P ≃ M × (N × P)` from the atlas on
`𝕜⁽ⁿ⁺ᵐ⁾⁺ᵏ` to the one on `𝕜ⁿ⁺⁽ᵐ⁺ᵏ⁾`; each is the native product diffeomorphism
(`Diffeomorph.prodComm`, `Diffeomorph.prodAssocOfModels`) conjugated by
`TauCeti.prodEuclideanDiffeomorph`. The identity law
`TauCeti.prodEuclideanUnique r : M × O ≃ M`, for a one-point space `O` charted on `𝕜⁰`, goes from
the atlas on `𝕜ⁿ⁺⁰` to the atlas of `M`: it is `TauCeti.prodEuclideanDiffeomorph` followed by the
projection `Diffeomorph.prodUniqueOfModels`. Their underlying maps are `Prod.swap`,
`Equiv.prodAssoc` and `Prod.fst`.

Diffeomorphisms `h₁ : M ≃ M'` and `h₂ : N ≃ N'` give the product diffeomorphism
`Diffeomorph.prodCongrProdEuclidean h₁ h₂ : M × N ≃ M' × N'`, `(x, y) ↦ (h₁ x, h₂ y)`, for these
charts. Restricted to the factors through the inclusions `x ↦ (x, y)` and `y ↦ (x, y)`, its
differential is the differential of `h₁`, respectively `h₂`
(`Diffeomorph.mfderiv_prodCongrProdEuclidean_comp_mfderiv_prodMk_left`,
`Diffeomorph.mfderiv_prodCongrProdEuclidean_comp_mfderiv_prodMk_right`). On diffeomorphism groups
it is a homomorphism (`Diffeomorph.prodCongrProdEuclideanHom`), through which actions of groups
`G` on `M` and `H` on `N` by diffeomorphisms give the product action of `G × H` on `M × N`.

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

/-- The identification `EuclideanSpace.finAddEquivProd.symm` of `𝕜ⁿ × 𝕜ᵐ` with `𝕜ⁿ⁺ᵐ`, as a `C^r`
diffeomorphism from the product manifold. -/
noncomputable def euclideanSpaceProdDiffeomorph (r : ℕ∞ω) :
    (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin m))
      ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)),
        𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))⟯ EuclideanSpace 𝕜 (Fin (n + m)) where
  toEquiv := (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm.toEquiv
  contMDiff_toFun := by
    rw [chartedSpaceSelf_prod, ← modelWithCornersSelf_prod]
    exact (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm.contDiff.contMDiff
  contMDiff_invFun := by
    rw [chartedSpaceSelf_prod, ← modelWithCornersSelf_prod]
    exact (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).contDiff.contMDiff

/-- `TauCeti.euclideanSpaceProdDiffeomorph r` is `EuclideanSpace.finAddEquivProd.symm`. -/
@[simp]
theorem coe_euclideanSpaceProdDiffeomorph (r : ℕ∞ω) :
    ⇑(euclideanSpaceProdDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) r) =
      (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm :=
  (rfl)

/-- The inverse of `TauCeti.euclideanSpaceProdDiffeomorph r` is `EuclideanSpace.finAddEquivProd`. -/
@[simp]
theorem coe_euclideanSpaceProdDiffeomorph_symm (r : ℕ∞ω) :
    ⇑(euclideanSpaceProdDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) r).symm =
      EuclideanSpace.finAddEquivProd (𝕜 := 𝕜) :=
  (rfl)

/-- `TauCeti.euclideanSpaceProdDiffeomorph r` read out of the product model `𝕜ⁿ × 𝕜ᵐ` charted over
itself, as a `C^r` diffeomorphism of models. Following the product charts of `M × N` with it gives
`TauCeti.prodEuclideanChartedSpace`. -/
noncomputable def finAddEquivProdSymmDiffeomorph (r : ℕ∞ω) :
    ModelProd (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin m))
      ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)),
        𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))⟯
      EuclideanSpace 𝕜 (Fin (n + m)) :=
  (euclideanSpaceProdDiffeomorph r).toModelProd le_rfl

/-- `TauCeti.finAddEquivProdSymmDiffeomorph r` is `EuclideanSpace.finAddEquivProd.symm`. -/
@[simp]
theorem coe_finAddEquivProdSymmDiffeomorph (r : ℕ∞ω) :
    ⇑(finAddEquivProdSymmDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) r) =
      (EuclideanSpace.finAddEquivProd (𝕜 := 𝕜)).symm := by
  rw [finAddEquivProdSymmDiffeomorph, Diffeomorph.coe_toModelProd,
    coe_euclideanSpaceProdDiffeomorph]

/-- The inverse of `TauCeti.finAddEquivProdSymmDiffeomorph r` is
`EuclideanSpace.finAddEquivProd`. -/
@[simp]
theorem coe_finAddEquivProdSymmDiffeomorph_symm (r : ℕ∞ω) :
    ⇑(finAddEquivProdSymmDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) r).symm =
      EuclideanSpace.finAddEquivProd (𝕜 := 𝕜) := by
  rw [finAddEquivProdSymmDiffeomorph, Diffeomorph.coe_toModelProd_symm,
    coe_euclideanSpaceProdDiffeomorph_symm]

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

/-- For `TauCeti.prodEuclideanChartedSpace`, a map `p ↦ (f p, g p)` into `M × N` is `C^r` when
its components `f` and `g` are. -/
theorem contMDiff_prodMk_prodEuclideanChartedSpace {EP HP : Type*} [NormedAddCommGroup EP]
    [NormedSpace 𝕜 EP] [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP} {P : Type*}
    [TopologicalSpace P] [ChartedSpace HP P] {r : ℕ∞ω} {f : P → M} {g : P → N}
    (hf : ContMDiff IP 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) r f)
    (hg : ContMDiff IP 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) r g) :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff IP 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r fun p ↦ (f p, g p) := by
  let := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  have h := (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    r).symm.contMDiff.comp (hf.prodMk hg)
  rwa [coe_prodEuclideanDiffeomorph_symm] at h

/-- For `TauCeti.prodEuclideanChartedSpace`, the inclusion `y ↦ (y, b)` of the first factor is
`C^r`. -/
theorem contMDiff_prodMk_left_prodEuclideanChartedSpace {r : ℕ∞ω} (b : N) :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r
      fun y : M ↦ (y, b) :=
  contMDiff_prodMk_prodEuclideanChartedSpace contMDiff_id contMDiff_const

/-- For `TauCeti.prodEuclideanChartedSpace`, the inclusion `y ↦ (a, y)` of the second factor is
`C^r`. -/
theorem contMDiff_prodMk_right_prodEuclideanChartedSpace {r : ℕ∞ω} (a : M) :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r
      fun y : N ↦ (a, y) :=
  contMDiff_prodMk_prodEuclideanChartedSpace contMDiff_const contMDiff_id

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

section ProdAction

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  {EH HH : Type*} [NormedAddCommGroup EH] [NormedSpace 𝕜 EH] [TopologicalSpace HH]
  {IH : ModelWithCorners 𝕜 EH HH} {H : Type*} [TopologicalSpace H] [ChartedSpace HH H]
  {r : ℕ∞ω}

/-- For `TauCeti.prodEuclideanChartedSpace` on `M × N`, the map `((g, h), (x, y)) ↦ (g, x)` is
`C^r`. -/
theorem contMDiff_prodMap_fst_fst_prodEuclideanChartedSpace :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff ((IG.prod IH).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))))
      (IG.prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))) r
      (Prod.map Prod.fst Prod.fst : (G × H) × (M × N) → G × M) :=
  letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  contMDiff_fst.prodMap contMDiff_fst_prodEuclideanChartedSpace

/-- For `TauCeti.prodEuclideanChartedSpace` on `M × N`, the map `((g, h), (x, y)) ↦ (h, y)` is
`C^r`. -/
theorem contMDiff_prodMap_snd_snd_prodEuclideanChartedSpace :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff ((IG.prod IH).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))))
      (IH.prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))) r
      (Prod.map Prod.snd Prod.snd : (G × H) × (M × N) → H × N) :=
  letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  contMDiff_snd.prodMap contMDiff_snd_prodEuclideanChartedSpace

/-- **The moved base point of a product action is smooth.** If `(g, x) ↦ u g x` and
`(h, y) ↦ u' h y` are `C^r`, so is `((g, h), (x, y)) ↦ (u g x, u' h y)`, for `M × N` charted by
`TauCeti.prodEuclideanChartedSpace`. For actions by diffeomorphisms `ρ g` and `ρ' h`, with
`u g x = (ρ g)⁻¹ x` and `u' h y = (ρ' h)⁻¹ y`, this is the smoothness of the action of `G × H` on
`M × N`. -/
theorem contMDiff_prodMk_uncurry_prodEuclideanChartedSpace {u : G → M → M} {u' : H → N → N}
    (hu : ContMDiff (IG.prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) r
      fun p : G × M ↦ u p.1 p.2)
    (hu' : ContMDiff (IH.prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) r
      fun p : H × N ↦ u' p.1 p.2) :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiff ((IG.prod IH).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))))
      𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r
      fun p : (G × H) × (M × N) ↦ (u p.1.1 p.2.1, u' p.1.2 p.2.2) :=
  letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  contMDiff_prodMk_prodEuclideanChartedSpace
    (hu.comp contMDiff_prodMap_fst_fst_prodEuclideanChartedSpace)
    (hu'.comp contMDiff_prodMap_snd_snd_prodEuclideanChartedSpace)

open scoped TauCeti.IndependentProd in
/-- **The product of two `C^r` actions is `C^r`** for the Euclidean product charts: if `G` acts on
`M` and `H` on `N`, both `C^r` jointly in the group element and the point, then the coordinatewise
action of `G × H` on `M × N`, charted by `TauCeti.prodEuclideanChartedSpace`, is `C^r`. -/
theorem contMDiffSMul_prodEuclideanChartedSpace [SMul G M] [SMul H N]
    [ContMDiffSMul IG 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) r G M]
    [ContMDiffSMul IH 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) r H N] :
    letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiffSMul (IG.prod IH) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) r (G × H) (M × N) :=
  letI := prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  ⟨contMDiff_prodMk_uncurry_prodEuclideanChartedSpace (u := fun g x ↦ g • x)
    (u' := fun h y ↦ h • y) contMDiff_smul contMDiff_smul⟩

end ProdAction

/-! ### Laws of the Euclidean product charts -/

section Laws

variable {k : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace 𝕜 (Fin k)) P]

attribute [local instance] prodEuclideanChartedSpace

/-- **Block permutation of the Euclidean product charts.** The swap `M × N → N × M` is a `C^r`
diffeomorphism from the Euclidean product atlas on `𝕜ⁿ⁺ᵐ` to the one on `𝕜ᵐ⁺ⁿ`. -/
noncomputable def prodEuclideanComm (r : ℕ∞ω) :
    (M × N) ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (m + n)))⟯
      (N × M) :=
  ((prodEuclideanDiffeomorph r).trans (Diffeomorph.prodComm _ _ M N r)).trans
    (prodEuclideanDiffeomorph r).symm

@[simp]
theorem coe_prodEuclideanComm (r : ℕ∞ω) :
    ⇑(prodEuclideanComm (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r) = Prod.swap := by
  simp [prodEuclideanComm, Diffeomorph.coe_trans]

/-- The inverse of the block permutation is the block permutation of the swapped product. -/
@[simp]
theorem prodEuclideanComm_symm (r : ℕ∞ω) :
    (prodEuclideanComm (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r).symm =
      prodEuclideanComm r :=
  Diffeomorph.ext fun _ ↦ (prodEuclideanComm r).toEquiv.symm_apply_eq.2 (by simp)

/-- **Associativity of the Euclidean product charts.** The reassociation
`(M × N) × P → M × (N × P)` is a `C^r` diffeomorphism from the Euclidean product atlas on
`𝕜⁽ⁿ⁺ᵐ⁾⁺ᵏ` to the one on `𝕜ⁿ⁺⁽ᵐ⁺ᵏ⁾`. -/
noncomputable def prodEuclideanAssoc (r : ℕ∞ω) :
    ((M × N) × P) ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m + k))),
      𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + (m + k))))⟯ (M × (N × P)) :=
  ((((prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n + m) (m := k) (M := M × N) (N := P) r).trans
    ((prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N) r).prodCongrOfModels
      (Diffeomorph.refl 𝓘(𝕜, EuclideanSpace 𝕜 (Fin k)) P r))).trans
      (Diffeomorph.prodAssocOfModels 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))
        𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin k)) M N P r)).trans
        (Diffeomorph.prodCongrOfModels (Diffeomorph.refl 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) M r)
          (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := m) (m := k) (M := N) (N := P) r).symm)).trans
    (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := m + k) (M := M) (N := N × P) r).symm

@[simp]
theorem coe_prodEuclideanAssoc (r : ℕ∞ω) :
    ⇑(prodEuclideanAssoc (𝕜 := 𝕜) (n := n) (m := m) (k := k) (M := M) (N := N) (P := P) r) =
      Equiv.prodAssoc M N P := by
  ext ⟨⟨x, y⟩, z⟩ <;>
    simp [prodEuclideanAssoc, Diffeomorph.coe_trans]

variable {O : Type*} [TopologicalSpace O] [ChartedSpace (EuclideanSpace 𝕜 (Fin 0)) O] [Unique O]

/-- The inverse of the reassociation is `(Equiv.prodAssoc M N P).symm`. -/
@[simp]
theorem coe_prodEuclideanAssoc_symm (r : ℕ∞ω) :
    ⇑(prodEuclideanAssoc (𝕜 := 𝕜) (n := n) (m := m) (k := k) (M := M) (N := N) (P := P) r).symm =
      (Equiv.prodAssoc M N P).symm := by
  funext x
  exact (prodEuclideanAssoc r).toEquiv.symm_apply_eq.2 (by simp)

/-- **Identity law of the Euclidean product charts.** For a one-point space `O` charted on `𝕜⁰`,
the projection `M × O → M` is a `C^r` diffeomorphism from the Euclidean product atlas on `𝕜ⁿ⁺⁰`
to the atlas of `M`. -/
noncomputable def prodEuclideanUnique (r : ℕ∞ω) :
    (M × O) ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + 0))), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))⟯ M :=
  (prodEuclideanDiffeomorph (𝕜 := 𝕜) (n := n) (m := 0) (M := M) (N := O) r).trans
    (Diffeomorph.prodUniqueOfModels _ _ M O r)

@[simp]
theorem coe_prodEuclideanUnique (r : ℕ∞ω) :
    ⇑(prodEuclideanUnique (𝕜 := 𝕜) (n := n) (M := M) (O := O) r) = Prod.fst := by
  -- Here, with `m = 0`, `simp` does not rewrite with `coe_prodEuclideanDiffeomorph`, so that lemma
  -- is rewritten first.
  rw [prodEuclideanUnique, Diffeomorph.coe_trans, coe_prodEuclideanDiffeomorph]
  simp

/-- The inverse of the identity law is the inclusion `x ↦ (x, default)`. -/
@[simp]
theorem coe_prodEuclideanUnique_symm (r : ℕ∞ω) :
    ⇑(prodEuclideanUnique (𝕜 := 𝕜) (n := n) (M := M) (O := O) r).symm = fun x ↦ (x, default) := by
  funext x
  exact (prodEuclideanUnique r).toEquiv.symm_apply_eq.2 (by simp)

end Laws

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

namespace Diffeomorph

open TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {M M' N N' : Type*} [TopologicalSpace M]
  [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace (EuclideanSpace 𝕜 (Fin n)) M] [ChartedSpace (EuclideanSpace 𝕜 (Fin n)) M']
  [ChartedSpace (EuclideanSpace 𝕜 (Fin m)) N] [ChartedSpace (EuclideanSpace 𝕜 (Fin m)) N']
  {r : ℕ∞ω}

attribute [local instance] prodEuclideanChartedSpace

/-- The **product** `(x, y) ↦ (h₁ x, h₂ y)` of `C^r` diffeomorphisms `h₁ : M ≃ M'` and
`h₂ : N ≃ N'`, as a `C^r` diffeomorphism for the Euclidean product charts
`TauCeti.prodEuclideanChartedSpace` on `𝕜ⁿ⁺ᵐ`: Mathlib's `Diffeomorph.prodCongr`, for the product
model, read through `TauCeti.prodEuclideanDiffeomorph`. -/
-- The body is exposed: fibres of bundles over `M' × N'` at its values, such as the external
-- tensor products `E (h₁ x) ⊗ F (h₂ y)`, are only well typed when `(h₁ x, h₂ y)` reduces.
@[expose]
def prodCongrProdEuclidean
    (h₁ : M ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))⟯ M')
    (h₂ : N ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))⟯ N') :
    (M × N) ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))⟯
      (M' × N') where
  toEquiv := h₁.toEquiv.prodCongr h₂.toEquiv
  contMDiff_toFun := by
    simpa using (prodEuclideanDiffeomorph r).symm.contMDiff.comp
      ((h₁.prodCongr h₂).contMDiff.comp (prodEuclideanDiffeomorph r).contMDiff)
  contMDiff_invFun := by
    simpa using (prodEuclideanDiffeomorph r).symm.contMDiff.comp
      ((h₁.symm.prodCongr h₂.symm).contMDiff.comp (prodEuclideanDiffeomorph r).contMDiff)

variable (h₁ : M ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))⟯ M')
  (h₂ : N ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))⟯ N')

/-- The product of two diffeomorphisms acts factorwise. -/
@[simp]
theorem coe_prodCongrProdEuclidean : ⇑(h₁.prodCongrProdEuclidean h₂) = Prod.map h₁ h₂ :=
  (rfl)

/-- The inverse of the product of two diffeomorphisms is the product of their inverses. -/
@[simp]
theorem prodCongrProdEuclidean_symm :
    (h₁.prodCongrProdEuclidean h₂).symm = h₁.symm.prodCongrProdEuclidean h₂.symm :=
  (rfl)

/-- **The differential of a product of diffeomorphisms along the first factor.** Restricted to the
first factor through the inclusion `x ↦ (x, y)`, the differential of `(h₁, h₂)` at `(x, y)` is
the differential of `h₁` followed by the inclusion `x' ↦ (x', h₂ y)`. -/
theorem mfderiv_prodCongrProdEuclidean_comp_mfderiv_prodMk_left (hr : r ≠ 0) (p : M × N) :
    (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))
        (h₁.prodCongrProdEuclidean h₂) p).comp
      (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))
        (fun x : M ↦ (x, p.2)) p.1) =
      (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))
        (fun x : M' ↦ (x, h₂ p.2)) (h₁ p.1)).comp
      (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)) h₁ p.1) := by
  rw [← mfderiv_comp p.1 ((h₁.prodCongrProdEuclidean h₂).mdifferentiable hr _)
      ((contMDiff_prodMk_left_prodEuclideanChartedSpace p.2).mdifferentiableAt hr),
    ← mfderiv_comp p.1 ((contMDiff_prodMk_left_prodEuclideanChartedSpace (h₂ p.2)).mdifferentiableAt
      hr) (h₁.mdifferentiable hr _)]
  -- Both composites are `x ↦ (h₁ x, h₂ y)` by `coe_prodCongrProdEuclidean`, which holds by `rfl`;
  -- `simp` cannot rewrite inside `mfderiv`, whose tangent spaces depend on the map's values.
  rfl

/-- **The differential of a product of diffeomorphisms along the second factor.** Restricted to
the second factor through the inclusion `y ↦ (x, y)`, the differential of `(h₁, h₂)` at `(x, y)`
is the differential of `h₂` followed by the inclusion `y' ↦ (h₁ x, y')`. -/
theorem mfderiv_prodCongrProdEuclidean_comp_mfderiv_prodMk_right (hr : r ≠ 0) (p : M × N) :
    (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))
        (h₁.prodCongrProdEuclidean h₂) p).comp
      (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))
        (fun y : N ↦ (p.1, y)) p.2) =
      (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))
        (fun y : N' ↦ (h₁ p.1, y)) (h₂ p.2)).comp
      (mfderiv 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) h₂ p.2) := by
  rw [← mfderiv_comp p.2 ((h₁.prodCongrProdEuclidean h₂).mdifferentiable hr _)
      ((contMDiff_prodMk_right_prodEuclideanChartedSpace p.1).mdifferentiableAt hr),
    ← mfderiv_comp p.2
      ((contMDiff_prodMk_right_prodEuclideanChartedSpace (h₁ p.1)).mdifferentiableAt hr)
      (h₂.mdifferentiable hr _)]
  -- Both composites are `y ↦ (h₁ x, h₂ y)` by `coe_prodCongrProdEuclidean`, which holds by `rfl`;
  -- `simp` cannot rewrite inside `mfderiv`, whose tangent spaces depend on the map's values.
  rfl

variable (𝕜 n m M N r) in
/-- The product of diffeomorphisms of `M` and of `N` as a homomorphism from pairs of
diffeomorphisms to the diffeomorphism group of `M × N`, for the Euclidean product charts. A pair
of actions of groups `G` on `M` and `H` on `N` by diffeomorphisms composes with it to the product
action of `G × H` on `M × N`. -/
-- The body is exposed for the reason given at `Diffeomorph.prodCongrProdEuclidean`: fibres of
-- bundles at the values of the product action must reduce.
@[expose]
def prodCongrProdEuclideanHom :
    (M ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))⟯ M) ×
        (N ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))⟯ N) →*
      ((M × N) ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))),
        𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))⟯ (M × N)) where
  toFun h := h.1.prodCongrProdEuclidean h.2
  map_one' := Diffeomorph.ext fun _ ↦ rfl
  map_mul' _ _ := Diffeomorph.ext fun _ ↦ rfl

@[simp]
theorem prodCongrProdEuclideanHom_apply
    (h : (M ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin n))⟯ M) ×
      (N ≃ₘ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)), 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))⟯ N)) :
    prodCongrProdEuclideanHom 𝕜 n m M N r h = h.1.prodCongrProdEuclidean h.2 :=
  (rfl)

end Diffeomorph
