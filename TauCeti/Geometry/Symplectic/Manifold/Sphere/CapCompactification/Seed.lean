/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pushforward
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.CapCompactification.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.ProductCurve

/-!
# The seed spheres of the capped manifold

Let `X′` be the capped manifold `TauCeti.IsStandardEnd.CapCompactification` of a four-manifold `X`
with a standard end, glued from a core of `X` and the cap of `S²(a) × S²(a)` outside a closed
polydisc of radius `r`. The cap contains the two spheres `S² × {∞}` and `{∞} × S²` at infinity,
which meet once, at `(∞, ∞)`. In Gromov's recognition of the standard symplectic `ℝ⁴` they seed
the two moduli spaces of holomorphic spheres of the ruling classes of `X′`. This file constructs
the seeds.

**The cap in `X′`.** The inclusion of the cap into `X′` is the partial diffeomorphism
`TauCeti.IsStandardEnd.capMap` from `S² × S²` to `X′` with source the cap
(`TauCeti.IsStandardEnd.capMap_source`). It is the canonical map of the gluing on the cap
(`TauCeti.IsStandardEnd.capMap_apply`), so it pulls the two-form of `X′` back to the product form
`a • ω_FS ⊕ a • ω_FS` (`TauCeti.IsStandardEnd.eval₂_capCompactificationForm_capMap`), also along
any smooth map with values in the cap (`TauCeti.IsStandardEnd.mpullback_capMap_comp`).

**The leaves of the cap.** Let `w` be a point of the sphere outside the closed disc of radius `r`
of the disc chart of `S²(a)`, for instance `w = ∞`. The horizontal leaf `S² × {w}` and the vertical
leaf `{w} × S²` lie in the cap (`TauCeti.prodMk_mem_polydiscCap_of_snd`,
`TauCeti.prodMk_mem_polydiscCap_of_fst`), and their images `z ↦ capMap (z, w)` and
`z ↦ capMap (w, z)` in `X′` are smooth (`TauCeti.IsStandardEnd.contMDiff_capMap_prodMk_const`) and
injective. For a second such point `w'`, the leaves `S² × {w}` and `{w'} × S²` meet in `X′` exactly
at `capMap (w', w)`
(`TauCeti.IsStandardEnd.range_capMap_prodMk_const_inter_range_capMap_const_prodMk`). The leaves
have area `a` for the two-form of `X′`
(`TauCeti.IsStandardEnd.integralTopForm_mpullback_capMap_prodMk_const`), the area of the ruling
classes, which is the minimum positive area of a sphere in `S²(a) × S²(a)`.

**A seed almost complex structure.** Let `ρ > r`. If the form of `X` is nondegenerate, there is an
almost complex structure `J` on `X′`, compatible with its two-form, for which the inclusion of the
cap is pseudoholomorphic from the product `J₀ = i × i` of the complex structures of the spheres at
every point of `(U × S²) ∪ (S² × U)`, where now `U` is the closed disc of points outside the
source of the disc chart or with disc coordinate of norm at least `ρ`
(`TauCeti.IsStandardEnd.exists_compatible_isPseudoholomorphicAt_capMap`). The structure `J` is
the push-forward of `J₀` there, extended by the relative existence of compatible structures. For
such a `J`, every leaf of the cap through `U`, and in particular each of the two spheres at
infinity, is a smooth `J`-holomorphic sphere
(`TauCeti.IsStandardEnd.isPseudoholomorphic_capMap_prodMk_const`,
`TauCeti.IsStandardEnd.isPseudoholomorphic_capMap_const_prodMk`).

## Main definitions

* `TauCeti.IsStandardEnd.capMap`: the inclusion of the cap into the capped manifold.

## Main results

* `TauCeti.IsStandardEnd.eval₂_capCompactificationForm_capMap`,
  `TauCeti.IsStandardEnd.mpullback_capMap_comp`: the inclusion of the cap is symplectic for the
  product form.
* `TauCeti.prodMk_mem_polydiscCap_of_snd`, `TauCeti.prodMk_mem_polydiscCap_of_fst`: the leaves
  of `S² × S²` near infinity lie in the cap.
* `TauCeti.IsStandardEnd.range_capMap_prodMk_const_inter_range_capMap_const_prodMk`: a horizontal
  and a vertical leaf of the cap meet exactly once.
* `TauCeti.IsStandardEnd.integralTopForm_mpullback_capMap_prodMk_const`,
  `TauCeti.IsStandardEnd.integralTopForm_mpullback_capMap_const_prodMk`: the leaves of the cap
  have area `a`.
* `TauCeti.IsStandardEnd.exists_compatible_isPseudoholomorphicAt_capMap`: a compatible almost
  complex structure on `X′` which is the product structure near the spheres at infinity.
* `TauCeti.IsStandardEnd.isPseudoholomorphic_capMap_prodMk_const`,
  `TauCeti.IsStandardEnd.isPseudoholomorphic_capMap_const_prodMk`: for it, the leaves of the cap
  near infinity are pseudoholomorphic.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347 (the recognition of the standard symplectic `ℝ⁴`).
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, proof of Theorem 9.4.7.
-/

public section

noncomputable section

open Set Function Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

/-! ### Leaves of `S²(a) × S²(a)` in the cap -/

section Leaves

variable {a : ℝ}

/-- The coordinates of a point in the source of the polydisc chart are in the source of the disc
chart. -/
private theorem mem_areaDiscChart_source_of_mem_areaPolydiscChart_source
    {y : OnePoint ℂ × OnePoint ℂ} (hy : y ∈ (areaPolydiscChart a).source) :
    y.1 ∈ (OnePoint.areaDiscChart a).source ∧ y.2 ∈ (OnePoint.areaDiscChart a).source := by
  rw [areaPolydiscChart_source] at hy
  rw [OnePoint.areaDiscChart_source]
  exact hy

/-- The polydisc coordinate has norm at least that of each of the two disc coordinates. -/
private theorem norm_areaDiscChart_le_norm_areaPolydiscChart (y : OnePoint ℂ × OnePoint ℂ) :
    ‖OnePoint.areaDiscChart a y.1‖ ≤ ‖areaPolydiscChart a y‖ ∧
      ‖OnePoint.areaDiscChart a y.2‖ ≤ ‖areaPolydiscChart a y‖ := by
  rw [areaPolydiscChart_apply, Prod.norm_def]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

/-- If `w` is outside the source of the disc chart or has disc coordinate of norm at least `ρ`,
then so is every point of the horizontal leaf `S² × {w}` for the polydisc chart. -/
private theorem prodMk_imp_le_norm_areaPolydiscChart {ρ : ℝ} {w : OnePoint ℂ}
    (hw : w ∈ (OnePoint.areaDiscChart a).source → ρ ≤ ‖OnePoint.areaDiscChart a w‖)
    (z : OnePoint ℂ) :
    (z, w) ∈ (areaPolydiscChart a).source → ρ ≤ ‖areaPolydiscChart a (z, w)‖ := fun h ↦
  (hw (mem_areaDiscChart_source_of_mem_areaPolydiscChart_source h).2).trans
    (norm_areaDiscChart_le_norm_areaPolydiscChart (z, w)).2

/-- If `w` is outside the source of the disc chart or has disc coordinate of norm at least `ρ`,
then so is every point of the vertical leaf `{w} × S²` for the polydisc chart. -/
private theorem mk_imp_le_norm_areaPolydiscChart {ρ : ℝ} {w : OnePoint ℂ}
    (hw : w ∈ (OnePoint.areaDiscChart a).source → ρ ≤ ‖OnePoint.areaDiscChart a w‖)
    (z : OnePoint ℂ) :
    (w, z) ∈ (areaPolydiscChart a).source → ρ ≤ ‖areaPolydiscChart a (w, z)‖ := fun h ↦
  (hw (mem_areaDiscChart_source_of_mem_areaPolydiscChart_source h).1).trans
    (norm_areaDiscChart_le_norm_areaPolydiscChart (w, z)).1

/-- The point `∞` is outside the source of the disc chart, so for every `ρ` it is outside the source
or has disc coordinate of norm at least `ρ`. -/
private theorem infty_imp_le_norm_areaDiscChart (ρ : ℝ) :
    (OnePoint.infty : OnePoint ℂ) ∈ (OnePoint.areaDiscChart a).source →
      ρ ≤ ‖OnePoint.areaDiscChart a OnePoint.infty‖ := fun h ↦ by
  simp [OnePoint.areaDiscChart_source] at h

variable {r : ℝ} (hr : r < √(a / Real.pi)) {w : OnePoint ℂ}
  (hw : w ∈ (OnePoint.areaDiscChart a).source → r < ‖OnePoint.areaDiscChart a w‖)

include hw in
/-- **The horizontal leaves near infinity lie in the cap**: if `w` is outside the closed disc of
radius `r` of the disc chart, the leaf `S² × {w}` lies in the cap. -/
theorem prodMk_mem_polydiscCap_of_snd (z : OnePoint ℂ) : (z, w) ∈ polydiscCap hr :=
  (mem_polydiscCap hr).2 fun h ↦
    (hw (mem_areaDiscChart_source_of_mem_areaPolydiscChart_source h).2).trans_le
      (norm_areaDiscChart_le_norm_areaPolydiscChart (z, w)).2

include hw in
/-- **The vertical leaves near infinity lie in the cap**: if `w` is outside the closed disc of
radius `r` of the disc chart, the leaf `{w} × S²` lies in the cap. -/
theorem prodMk_mem_polydiscCap_of_fst (z : OnePoint ℂ) : (w, z) ∈ polydiscCap hr :=
  (mem_polydiscCap hr).2 fun h ↦
    (hw (mem_areaDiscChart_source_of_mem_areaPolydiscChart_source h).1).trans_le
      (norm_areaDiscChart_le_norm_areaPolydiscChart (w, z)).1

end Leaves

namespace IsStandardEnd

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ModelProd ℂ ℂ) X] [T2Space X]
  [IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ X]
  {φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (ℂ × ℂ) X ∞}
  (hφ : IsStandardEnd φ) {r R a : ℝ} (hr : ∀ z : ℂ × ℂ, r < ‖z‖ → z ∈ φ.source) (hR₀ : 0 < R)
  (hrR : r < R) (hRa : R < √(a / Real.pi))

/-! ### The inclusion of the cap -/

/-- **The inclusion of the cap into the capped manifold**, as a partial diffeomorphism from
`S² × S²` to `X′` whose source is the cap (`TauCeti.IsStandardEnd.capMap_source`). On the cap it is
the canonical map of the gluing (`TauCeti.IsStandardEnd.capMap_apply`). -/
def capMap :
    PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (OnePoint ℂ × OnePoint ℂ) (hφ.CapCompactification hr hR₀ hrR hRa) ∞ :=
  (PartialDiffeomorph.subtypeVal _ ∞ _ inferInstance).symm.trans
    (((hφ.capGlueMap hr hR₀ hrR hRa).isLocalDiffeomorph_glueInr.isLocalDiffeomorphOn
      univ).partialDiffeomorphOfInjOn isOpen_univ
        (Injective.injOn fun _ _ h ↦ OpenPartialHomeomorph.glueInr_inj.1 h))

/-- The source of the inclusion of the cap is the cap. -/
@[simp]
theorem capMap_source :
    (hφ.capMap hr hR₀ hrR hRa).source = polydiscCap (hrR.trans hRa) := by
  ext y
  simp only [capMap, PartialDiffeomorph.trans_source, PartialDiffeomorph.symm_toPartialEquiv,
    PartialEquiv.symm_source, PartialDiffeomorph.subtypeVal_target, mem_inter_iff, mem_preimage,
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source, mem_univ, and_true]

/-- On the cap, the inclusion of the cap is the canonical map of the gluing. -/
theorem capMap_apply {y : OnePoint ℂ × OnePoint ℂ} (hy : y ∈ polydiscCap (hrR.trans hRa)) :
    hφ.capMap hr hR₀ hrR hRa y =
      (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInr ⟨y, hy⟩ := by
  simp only [capMap, PartialDiffeomorph.coe_trans, comp_apply,
    PartialDiffeomorph.symm_toPartialEquiv, PartialDiffeomorph.subtypeVal_symm_apply _ _ hy]
  exact congrFun (IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _) _

/-- The inclusion of the cap restricts to the canonical map of the gluing. -/
theorem capMap_comp_subtypeVal :
    hφ.capMap hr hR₀ hrR hRa ∘ (Subtype.val : polydiscCap (hrR.trans hRa) → _) =
      (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInr :=
  funext fun y ↦ hφ.capMap_apply hr hR₀ hrR hRa y.property

/-- The inclusion of the cap is injective on the cap. -/
theorem injOn_capMap :
    InjOn (hφ.capMap hr hR₀ hrR hRa) (polydiscCap (hrR.trans hRa)) := by
  rw [← hφ.capMap_source hr hR₀ hrR hRa]
  exact (hφ.capMap hr hR₀ hrR hRa).injOn

variable {σ : SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) X}
  (hσ : ∀ z ∈ φ.source, ∀ v w : ℂ × ℂ,
    σ.eval₂ (φ z) (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) φ z v)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) φ z w) =
      stdComplexSymplecticForm.prod stdComplexSymplecticForm v w)

/-- **The inclusion of the cap is symplectic**: at every point of the cap it pulls the two-form
of the capped manifold back to the product form `a • ω_FS ⊕ a • ω_FS`. -/
theorem eval₂_capCompactificationForm_capMap {y : OnePoint ℂ × OnePoint ℂ}
    (hy : y ∈ polydiscCap (hrR.trans hRa)) (v w : TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) y) :
    (hφ.capCompactificationForm hr hR₀ hrR hRa hσ).eval₂ (hφ.capMap hr hR₀ hrR hRa y)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (hφ.capMap hr hR₀ hrR hRa) y v)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (hφ.capMap hr hR₀ hrR hRa) y w) =
      ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).eval₂ y v w := by
  have h := SmoothBundleForm.ext_eval₂_iff.1
    (hφ.mpullback_glueInr_capCompactificationForm hr hR₀ hrR hRa hσ) ⟨y, hy⟩ v w
  have hg : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (hφ.capMap hr hR₀ hrR hRa ∘ (Subtype.val : polydiscCap (hrR.trans hRa) → _)) := by
    rw [capMap_comp_subtypeVal]
    exact (hφ.capGlueMap hr hR₀ hrR hRa).isLocalDiffeomorph_glueInr.contMDiff
  refine (SmoothTwoForm.eval₂_mpullback_comp_subtype_val hg _ ⟨y, hy⟩ v w).symm.trans ?_
  rw [SmoothForm.mpullback_congr hg
    (hφ.capGlueMap hr hR₀ hrR hRa).isLocalDiffeomorph_glueInr.contMDiff
    (hφ.capMap_comp_subtypeVal hr hR₀ hrR hRa)]
  exact h.trans (SmoothTwoForm.eval₂_mpullback_subtype_val _ _ _)

section Comp

variable {E H C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace C] [ChartedSpace H C]
  {u : C → OnePoint ℂ × OnePoint ℂ} (hu : ContMDiff I (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ u)
  (hmem : ∀ c, u c ∈ polydiscCap (hrR.trans hRa))

include hu hmem in
/-- A smooth map with values in the cap stays smooth when composed with the inclusion of the cap
into the capped manifold. -/
theorem contMDiff_capMap_comp :
    ContMDiff I (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (hφ.capMap hr hR₀ hrR hRa ∘ u) :=
  (hφ.capMap hr hR₀ hrR hRa).contMDiffOn.comp_contMDiff hu fun c ↦ by
    rw [capMap_source]
    exact hmem c

/-- **Pulling back along the inclusion of the cap**: for a smooth map `u` with values in the cap,
the pullback of the two-form of the capped manifold along `capMap ∘ u` is the pullback of the
product form `a • ω_FS ⊕ a • ω_FS` along `u`. -/
theorem mpullback_capMap_comp [IsManifold I 1 C] :
    SmoothForm.mpullback (hφ.capMap hr hR₀ hrR hRa ∘ u)
        (hφ.contMDiff_capMap_comp hr hR₀ hrR hRa hu hmem)
        (hφ.capCompactificationForm hr hR₀ hrR hRa hσ) =
      SmoothForm.mpullback u hu
        ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)) := by
  refine SmoothBundleForm.ext_eval₂ fun c v v' ↦ ?_
  have hc := (hφ.capMap hr hR₀ hrR hRa).mdifferentiableAt (by simp)
    (by rw [capMap_source]; exact hmem c)
  rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
    mfderiv_comp c hc ((hu c).mdifferentiableAt (by simp))]
  exact hφ.eval₂_capCompactificationForm_capMap hr hR₀ hrR hRa hσ (hmem c) _ _

end Comp

/-! ### The leaves of the cap in the capped manifold -/

section CapLeaves

variable {w w' : OnePoint ℂ}
  (hw : w ∈ (OnePoint.areaDiscChart a).source → r < ‖OnePoint.areaDiscChart a w‖)
  (hw' : w' ∈ (OnePoint.areaDiscChart a).source → r < ‖OnePoint.areaDiscChart a w'‖)

include hw in
/-- **The horizontal leaves of the cap are smooth**: for `w` outside the closed disc of radius `r`,
the image `z ↦ capMap (z, w)` of the leaf `S² × {w}` in `X′` is smooth. -/
theorem contMDiff_capMap_prodMk_const :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun z ↦ hφ.capMap hr hR₀ hrR hRa (z, w) :=
  hφ.contMDiff_capMap_comp hr hR₀ hrR hRa (contMDiff_id.prodMk contMDiff_const)
    (prodMk_mem_polydiscCap_of_snd _ hw)

include hw in
/-- **The vertical leaves of the cap are smooth**: for `w` outside the closed disc of radius `r`,
the image `z ↦ capMap (w, z)` of the leaf `{w} × S²` in `X′` is smooth. -/
theorem contMDiff_capMap_const_prodMk :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun z ↦ hφ.capMap hr hR₀ hrR hRa (w, z) :=
  hφ.contMDiff_capMap_comp hr hR₀ hrR hRa (contMDiff_const.prodMk contMDiff_id)
    (prodMk_mem_polydiscCap_of_fst _ hw)

include hw in
/-- The horizontal leaves of the cap map injectively into `X′`. -/
theorem injective_capMap_prodMk_const :
    Injective fun z ↦ hφ.capMap hr hR₀ hrR hRa (z, w) := fun _ _ h ↦
  (Prod.mk.inj (hφ.injOn_capMap hr hR₀ hrR hRa (prodMk_mem_polydiscCap_of_snd _ hw _)
    (prodMk_mem_polydiscCap_of_snd _ hw _) h)).1

include hw in
/-- The vertical leaves of the cap map injectively into `X′`. -/
theorem injective_capMap_const_prodMk :
    Injective fun z ↦ hφ.capMap hr hR₀ hrR hRa (w, z) := fun _ _ h ↦
  (Prod.mk.inj (hφ.injOn_capMap hr hR₀ hrR hRa (prodMk_mem_polydiscCap_of_fst _ hw _)
    (prodMk_mem_polydiscCap_of_fst _ hw _) h)).2

include hw hw' in
/-- **A horizontal and a vertical leaf of the cap meet exactly once**: the leaves `S² × {w}` and
`{w'} × S²` meet in `X′` exactly at the image of `(w', w)`. In particular the two spheres at
infinity meet exactly at the image of `(∞, ∞)`. -/
theorem range_capMap_prodMk_const_inter_range_capMap_const_prodMk :
    ((range fun z ↦ hφ.capMap hr hR₀ hrR hRa (z, w)) ∩
        range fun z ↦ hφ.capMap hr hR₀ hrR hRa (w', z)) =
      {hφ.capMap hr hR₀ hrR hRa (w', w)} := by
  ext p
  simp only [mem_inter_iff, mem_range, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨z, rfl⟩, z', h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hφ.injOn_capMap hr hR₀ hrR hRa
      (prodMk_mem_polydiscCap_of_fst _ hw' z') (prodMk_mem_polydiscCap_of_snd _ hw z) h)
    rfl
  · rintro rfl
    exact ⟨⟨w', rfl⟩, w, rfl⟩

include hw in
/-- **The horizontal leaves of the cap have area `a`**, the area of the ruling classes, for the
two-form of the capped manifold and the canonical orientation of the sphere. -/
theorem integralTopForm_mpullback_capMap_prodMk_const :
    integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (SmoothForm.mpullback (fun z ↦ hφ.capMap hr hR₀ hrR hRa (z, w))
        (hφ.contMDiff_capMap_prodMk_const hr hR₀ hrR hRa hw)
        (hφ.capCompactificationForm hr hR₀ hrR hRa hσ)).val = a := by
  rw [show SmoothForm.mpullback (fun z ↦ hφ.capMap hr hR₀ hrR hRa (z, w)) _
      (hφ.capCompactificationForm hr hR₀ hrR hRa hσ) = _ from
    hφ.mpullback_capMap_comp hr hR₀ hrR hRa hσ (contMDiff_id.prodMk contMDiff_const)
      (prodMk_mem_polydiscCap_of_snd _ hw)]
  rw [integralTopForm_mpullback_prod_smul_fubiniStudyForm_eq_degree_mul_add_degree_mul]
  have h1 : (Prod.fst ∘ fun z : OnePoint ℂ ↦ (id z, w)) = id := rfl
  have h2 : (Prod.snd ∘ fun z : OnePoint ℂ ↦ (id z, w)) = fun _ ↦ w := rfl
  rw [h1, h2, degree_id, degree_const (by simp)]
  ring

include hw in
/-- **The vertical leaves of the cap have area `a`**, the area of the ruling classes, for the
two-form of the capped manifold and the canonical orientation of the sphere. -/
theorem integralTopForm_mpullback_capMap_const_prodMk :
    integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (SmoothForm.mpullback (fun z ↦ hφ.capMap hr hR₀ hrR hRa (w, z))
        (hφ.contMDiff_capMap_const_prodMk hr hR₀ hrR hRa hw)
        (hφ.capCompactificationForm hr hR₀ hrR hRa hσ)).val = a := by
  rw [show SmoothForm.mpullback (fun z ↦ hφ.capMap hr hR₀ hrR hRa (w, z)) _
      (hφ.capCompactificationForm hr hR₀ hrR hRa hσ) = _ from
    hφ.mpullback_capMap_comp hr hR₀ hrR hRa hσ (contMDiff_const.prodMk contMDiff_id)
      (prodMk_mem_polydiscCap_of_fst _ hw)]
  rw [integralTopForm_mpullback_prod_smul_fubiniStudyForm_eq_degree_mul_add_degree_mul]
  have h1 : (Prod.fst ∘ fun z : OnePoint ℂ ↦ (w, id z)) = fun _ ↦ w := rfl
  have h2 : (Prod.snd ∘ fun z : OnePoint ℂ ↦ (w, id z)) = id := rfl
  rw [h1, h2, degree_id, degree_const (by simp)]
  ring

end CapLeaves

/-! ### The seed almost complex structure -/

section Seed

variable {ρ : ℝ}

/-- **A seed almost complex structure on the capped manifold.** Let `ρ > r`, and let `U` be the
closed disc of points of the sphere outside the source of the disc chart or with disc coordinate of
norm at least `ρ`. If the form `σ` of `X` is nondegenerate, there is an almost complex structure
`J` on `X′`, compatible with its two-form, such that the inclusion of the cap is pseudoholomorphic
from the product structure `J₀ = i × i` of `S² × S²` to `J` at every point of
`(U × S²) ∪ (S² × U)`, the points outside the source of the polydisc chart or with polydisc
coordinate of norm at least `ρ`. There `J` is the push-forward of `J₀`. -/
theorem exists_compatible_isPseudoholomorphicAt_capMap (hσn : σ.IsNondegenerate) (hrρ : r < ρ) :
    ∃ J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (hφ.CapCompactification hr hR₀ hrR hRa),
      (hφ.capCompactificationForm hr hR₀ hrR hRa hσ).Compatible J ∧
        ∀ y : OnePoint ℂ × OnePoint ℂ,
          (y ∈ (areaPolydiscChart a).source → ρ ≤ ‖areaPolydiscChart a y‖) →
            IsPseudoholomorphicAt
              ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
                (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)))
              J (hφ.capMap hr hR₀ hrR hRa) y := by
  have ha : 0 < a := (div_pos_iff_of_pos_right Real.pi_pos).1 (Real.sqrt_pos.1 (hR₀.trans hRa))
  -- The product structure is compatible with the product form, a positive multiple of the
  -- Fubini–Study form being compatible with the complex structure in every tangent space.
  have hFS : (a • OnePoint.fubiniStudyForm).Compatible
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) := by
    have hn := OnePoint.compatible_fubiniStudyForm.isNondegenerate.smul a ha.ne'
    refine hn.compatible_iff.2 fun x ↦ ?_
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_smul]
    exact (OnePoint.compatible_fubiniStudyForm.compatibleAt x).rescale_of_pos ha
  have hc := SmoothAlmostComplexStructure.compatible_prod hFS hFS
  have hKW : {y | y ∈ (areaPolydiscChart a).source → ρ ≤ ‖areaPolydiscChart a y‖} ⊆
      (hφ.capMap hr hR₀ hrR hRa).source := by
    rw [capMap_source]
    exact fun y hy ↦ (mem_polydiscCap _).2 fun hys ↦ hrρ.trans_le (hy hys)
  obtain ⟨J, hJ, hJK⟩ := (hφ.capMap hr hR₀ hrR hRa).exists_compatible_mfderiv_apply_eq _
    (hφ.isNondegenerate_capCompactificationForm hr hR₀ hrR hRa hσ hσn)
    (hφ.capMap hr hR₀ hrR hRa).open_source subset_rfl
    (fun y ↦ hc.isNondegenerate.symplecticFormAt y) (fun y _ ↦ hc.compatibleAt y)
    (fun y hy v w ↦ (hφ.eval₂_capCompactificationForm_capMap hr hR₀ hrR hRa hσ
      (by rwa [capMap_source] at hy) v w).trans
        (hc.isNondegenerate.symplecticFormAt_apply y v w).symm)
    (isCompact_setOf_imp_le_norm_areaPolydiscChart ρ) hKW
  exact ⟨J, hJ, fun y hy ↦ isPseudoholomorphicAt_of_hasMFDerivAt
    ((hφ.capMap hr hR₀ hrR hRa).mdifferentiableAt (by simp) (hKW hy)).hasMFDerivAt
    (hJK y hy)⟩

variable {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
    (hφ.CapCompactification hr hR₀ hrR hRa)}
  (hJ : ∀ y : OnePoint ℂ × OnePoint ℂ,
    (y ∈ (areaPolydiscChart a).source → ρ ≤ ‖areaPolydiscChart a y‖) →
      IsPseudoholomorphicAt
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
          (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)))
        J (hφ.capMap hr hR₀ hrR hRa) y)
  {w : OnePoint ℂ}

include hJ in
/-- **The horizontal leaves near infinity are pseudoholomorphic**: if the inclusion of the cap is
pseudoholomorphic for `J` at the points outside the source of the polydisc chart or with polydisc
coordinate of norm at least `ρ`, then for every `w` outside the source of the disc chart or with
disc coordinate of norm at least `ρ`, the leaf `z ↦ capMap (z, w)` is `J`-holomorphic. -/
theorem isPseudoholomorphic_capMap_prodMk_const
    (hw : w ∈ (OnePoint.areaDiscChart a).source → ρ ≤ ‖OnePoint.areaDiscChart a w‖) :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J
      fun z ↦ hφ.capMap hr hR₀ hrR hRa (z, w) := isPseudoholomorphic_iff.2 fun z ↦ by
  have h := isPseudoholomorphic_iff.1 (isPseudoholomorphic_smul_prodMk_const
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) 1 w) z
  simp only [one_smul] at h
  exact IsPseudoholomorphicAt.comp (u := fun z ↦ (z, w))
    (hJ (z, w) (prodMk_imp_le_norm_areaPolydiscChart hw z)) h

include hJ in
/-- **The vertical leaves near infinity are pseudoholomorphic**: if the inclusion of the cap is
pseudoholomorphic for `J` at the points outside the source of the polydisc chart or with polydisc
coordinate of norm at least `ρ`, then for every `w` outside the source of the disc chart or with
disc coordinate of norm at least `ρ`, the leaf `z ↦ capMap (w, z)` is `J`-holomorphic. -/
theorem isPseudoholomorphic_capMap_const_prodMk
    (hw : w ∈ (OnePoint.areaDiscChart a).source → ρ ≤ ‖OnePoint.areaDiscChart a w‖) :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J
      fun z ↦ hφ.capMap hr hR₀ hrR hRa (w, z) := isPseudoholomorphic_iff.2 fun z ↦ by
  have h := isPseudoholomorphic_iff.1 (isPseudoholomorphic_const_prodMk_smul
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) w 1) z
  simp only [one_smul] at h
  exact IsPseudoholomorphicAt.comp (u := fun z ↦ (w, z))
    (hJ (w, z) (mk_imp_le_norm_areaPolydiscChart hw z)) h

include hJ in
/-- **The horizontal sphere at infinity is pseudoholomorphic**: the seed `z ↦ capMap (z, ∞)` of
the moduli space of the first ruling class. -/
theorem isPseudoholomorphic_capMap_prodMk_infty :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J
      fun z ↦ hφ.capMap hr hR₀ hrR hRa (z, OnePoint.infty) :=
  hφ.isPseudoholomorphic_capMap_prodMk_const hr hR₀ hrR hRa hJ
    (infty_imp_le_norm_areaDiscChart ρ)

include hJ in
/-- **The vertical sphere at infinity is pseudoholomorphic**: the seed `z ↦ capMap (∞, z)` of the
moduli space of the second ruling class. -/
theorem isPseudoholomorphic_capMap_infty_prodMk :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J
      fun z ↦ hφ.capMap hr hR₀ hrR hRa (OnePoint.infty, z) :=
  hφ.isPseudoholomorphic_capMap_const_prodMk hr hR₀ hrR hRa hJ
    (infty_imp_le_norm_areaDiscChart ρ)

end Seed


end IsStandardEnd

end TauCeti
