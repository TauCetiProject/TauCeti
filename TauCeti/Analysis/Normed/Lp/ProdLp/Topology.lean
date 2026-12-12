/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Topology of `ℓ^p` products

The topology of `WithLp p (X × Y)` is the product topology, transported along `WithLp.ofLp`. So
an open set `B` of `WithLp p (X × Y)` contains, around each of its points `z`, a box
`ofLp ⁻¹' (u ×ˢ v)` of open sets `u ∋ z.fst` and `v ∋ z.snd`, and the box can be chosen inside
any given open neighbourhoods `s` of `z.fst` and `t` of `z.snd`
(`WithLp.exists_isOpen_prod_preimage_ofLp_subset`). This is the `ℓ^p` counterpart of Mathlib's
`isOpen_prod_iff`. The additive equivalence with the plain product and its inverse are
continuous (`WithLp.continuous_addEquiv_prod` and `WithLp.continuous_addEquiv_prod_symm`).

For the same reason the componentwise map `(x, y) ↦ (f x, g y)` of two maps with dense ranges has
dense range (`DenseRange.withLpMap_prodMap`), the `ℓ^p` counterpart of Mathlib's
`DenseRange.prodMap`.
-/

public section

open Set

namespace WithLp

variable {p : ENNReal} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Box neighbourhoods in an `ℓ^p` product.** An open set `B` of `WithLp p (X × Y)` contains,
around each of its points `z`, a box `ofLp ⁻¹' (u ×ˢ v)` of open sets `u ∋ z.fst` and
`v ∋ z.snd`, which can be taken inside any given open sets `s ∋ z.fst` and `t ∋ z.snd`. -/
theorem exists_isOpen_prod_preimage_ofLp_subset {B : Set (WithLp p (X × Y))} (hB : IsOpen B)
    {z : WithLp p (X × Y)} (hz : z ∈ B) {s : Set X} {t : Set Y} (hs : IsOpen s) (ht : IsOpen t)
    (hzs : z.fst ∈ s) (hzt : z.snd ∈ t) :
    ∃ u v, IsOpen u ∧ IsOpen v ∧ z.fst ∈ u ∧ z.snd ∈ v ∧ u ⊆ s ∧ v ⊆ t ∧
      ofLp ⁻¹' (u ×ˢ v) ⊆ B := by
  obtain ⟨u, v, hu, hv, hzu, hzv, huv⟩ := isOpen_prod_iff.1
    ((hB.preimage (prod_continuous_toLp p X Y)).inter (hs.prod ht)) z.fst z.snd ⟨hz, hzs, hzt⟩
  exact ⟨u, v, hu, hv, hzu, hzv, fun x hx ↦ (huv (mk_mem_prod hx hzv)).2.1,
    fun y hy ↦ (huv (mk_mem_prod hzu hy)).2.2, fun q hq ↦ by simpa using (huv hq).1⟩

variable [AddCommGroup X] [AddCommGroup Y]

/-- The additive equivalence from an `ℓ^p` product to the plain product is continuous. -/
@[fun_prop]
theorem continuous_addEquiv_prod : Continuous (WithLp.addEquiv p (X × Y)) := by
  simpa only [coe_addEquiv] using prod_continuous_ofLp p X Y

/-- The inverse additive equivalence from the plain product to its `ℓ^p` product is continuous. -/
@[fun_prop]
theorem continuous_addEquiv_prod_symm : Continuous (WithLp.addEquiv p (X × Y)).symm := by
  simpa only [coe_symm_addEquiv] using prod_continuous_toLp p X Y

end WithLp

/-- The componentwise map `(x, y) ↦ (f x, g y)` of two maps with dense ranges has dense range in the
`ℓ^p` products. -/
theorem DenseRange.withLpMap_prodMap {p : ENNReal} {X Y X' Y' : Type*} [TopologicalSpace X']
    [TopologicalSpace Y'] {f : X → X'} {g : Y → Y'} (hf : DenseRange f) (hg : DenseRange g) :
    DenseRange (WithLp.map p (Prod.map f g)) := by
  have h : DenseRange (Prod.map f g ∘ WithLp.ofLp (p := p)) := by
    rw [DenseRange, (WithLp.ofLp_surjective p).range_comp]
    exact hf.prodMap hg
  exact (WithLp.toLp_surjective p).denseRange.comp h (WithLp.prod_continuous_toLp p X' Y')
