/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Relative.Basic
public import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# The long exact sequence of an open pair in de Rham cohomology

Let `W` be an open subset of a manifold `M`, and write `r : H^k_dR(M) → H^k_dR(W)` for the
restriction of de Rham classes, the map induced by the inclusion of `W`. The relative de Rham
cohomology `H^n(M, W)` of the open pair (`TauCeti.relativeDeRhamCohomology`), with its map
`π : H^n(M, W) → H^n_dR(M)` to absolute cohomology and its connecting map
`δ : H^k(W) → H^(k+1)(M, W)`, `δ [b] = -[(0, b)]`, fits in the long exact sequence

`0 → H⁰(M, W) → H⁰(M) → H⁰(W) → H¹(M, W) → ⋯ → H^k(W) → H^(k+1)(M, W) → H^(k+1)(M) → ⋯`.

This file proves its exactness, directly from the relative coordinates of the cocone: a relative
cochain of degree `k + 1` is a pair `(α, β)` of a `(k + 1)`-form on `M` and a `k`-form on `W`, with
differential `d (α, β) = (dα, α|_W - dβ)`.

* At `H^(k+1)(M, W)`: if the class of a relative cocycle `(α, β)` vanishes in `H^(k+1)_dR(M)`,
  then `α = dγ`, and `(α, β)` differs from `(0, β - γ|_W)` by the coboundary of `γ`, so its class is
  `δ [γ|_W - β]`.
* At `H^n(M)`: a closed form `α` on `M` with exact restriction `α|_W = dβ` is the first component
  of the relative cocycle `(α, β)`.
* At `H^k(W)`: if `δ [b] = 0`, then `(0, b) = (dγ, γ|_W - dε)` for some `γ` and `ε`, so `γ` is
  closed and `[b] = r [γ]`.
* At `H⁰(M, W)`: a relative class of degree `0` is a function on `M` that is locally constant and
  vanishes on `W`, and its absolute class determines it.

The coboundaries of relative cocycles are described at the level of classes by
`TauCeti.relativeDeRhamCohomology.mk_zero_eq_zero_iff` and
`TauCeti.relativeDeRhamCohomology.mk_succ_eq_zero_iff`.

## Primitives vanishing on an open subset

In degree one the sequence answers the following question. Let `α` be a one-form on `M` that
vanishes on `W` and has a primitive, `α = df`. When does `α` have a primitive vanishing on `W`?
Since `df = 0` on `W`, the function `f` is locally constant on `W`: it is constant on each
connected component of `W`. The primitives of `α` are the functions `f - c` with `c` locally
constant on `M`, so `α` has a primitive vanishing on `W` exactly when the function `f|_W` extends
to a locally constant function `c` on `M`, and then `f - c` is such a primitive. That is, one
constant is subtracted on each connected component of `M`, and it must equal the value of `f` on
every component of `W` inside that component of `M`; on a component of `M` not meeting `W` the
constant is arbitrary. In cohomological terms, the obstruction is the class of `f|_W` in
`H⁰(W) / r(H⁰(M))`, which the connecting map embeds in `H¹(M, W)`, where it is the class
`δ [f|_W] = [(α, 0)]` of the relative cocycle `(α, 0)`
(`TauCeti.relativeDeRhamCohomology.δ_mk_of_mpullback_eq`).

For instance, when `W` is a collar `∂U × (0, ε)` of the boundary of a compact domain `U` with
interior `M`, this is the condition for a form vanishing on the collar to have a primitive
vanishing on the collar: the constant values of a primitive on the components of the collar must
be the restrictions of one constant on each component of `M`.

The results need no finite dimensionality, separation or countability of `M`.

## Main results

* `TauCeti.relativeDeRhamCohomology.exact_δ_π`: exactness at `H^(k+1)(M, W)`.
* `TauCeti.relativeDeRhamCohomology.exact_π_map_subtypeVal`: exactness at `H^n(M)`.
* `TauCeti.relativeDeRhamCohomology.exact_map_subtypeVal_δ`: exactness at `H^k(W)`.
* `TauCeti.relativeDeRhamCohomology.π_zero_injective`: exactness at `H⁰(M, W)`.
* `TauCeti.isLocallyConstant_restrict_of_mpullback_mextDerivₗ_eq_zero`: a function whose
  differential vanishes on `W` is locally constant on `W`.
* `TauCeti.exists_mextDerivₗ_eq_and_forall_eq_zero_iff`: a function `f` on `M` differs from a
  function vanishing on `W` by a locally constant function exactly when `f|_W` extends to a
  locally constant function on `M`.
* `TauCeti.exists_mextDerivₗ_eq_and_mpullback_eq_zero_iff`: when `df` vanishes on `W`, this
  happens exactly when the class of `f|_W` in `H⁰_dR(W)` is a restriction.
* `TauCeti.relativeDeRhamCohomology.mk_mextDerivₗ_prod_zero_eq_zero_iff`: and exactly when the
  relative class `[(df, 0)] ∈ H¹(M, W)` vanishes.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, Chapter I, §6 (the relative de Rham complex of a map and its long exact
  sequence).
-/

public section

noncomputable section

open TopologicalSpace
open scoped ContDiff

namespace TauCeti

universe u v

variable {E : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] (W : Opens M)

namespace relativeDeRhamCohomology

open relativeDeRhamComplex

section Coboundary

/-- The class of a relative cocycle `(α, β)` of degree `1` vanishes exactly when
`(α, β) = (dγ, γ|_W)` for a smooth function `γ` on `M`. -/
theorem mk_zero_eq_zero_iff (z : cocycles I W 0) :
    mk I W 0 z = 0 ↔ ∃ γ : SmoothForm I M ℝ 0, mextDerivₗ I (F := ℝ) 0 γ = z.val.1 ∧
      SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal γ = z.val.2 := by
  rw [mk_eq_zero_iff, ← coord_symm_mem_range_d_zero_iff, Prod.mk.eta, LinearMap.mem_range]

/-- The class of a relative cocycle `(α, β)` of degree `k + 2` vanishes exactly when
`(α, β) = (dγ, γ|_W - dε)` for a `(k + 1)`-form `γ` on `M` and a `k`-form `ε` on `W`. -/
theorem mk_succ_eq_zero_iff (k : ℕ) (z : cocycles I W (k + 1)) :
    mk I W (k + 1) z = 0 ↔ ∃ γ : SmoothForm I M ℝ (k + 1), ∃ ε : SmoothForm I W ℝ k,
      mextDerivₗ I (F := ℝ) (k + 1) γ = z.val.1 ∧
        SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal γ -
          mextDerivₗ I (F := ℝ) k ε = z.val.2 := by
  rw [mk_eq_zero_iff, ← coord_symm_mem_range_d_iff, Prod.mk.eta, LinearMap.mem_range]

end Coboundary

section Exact

/-- The connecting map followed by the map to absolute cohomology vanishes: `π (δ c) = 0`. -/
theorem π_δ (k : ℕ) (c : deRhamCohomology I W k) : π I W (k + 1) (δ I W k c) = 0 := by
  obtain ⟨b, rfl⟩ := deRhamCohomology.mk_surjective I k c
  rw [δ_mk, map_neg, π_mk, neg_eq_zero, deRhamCohomology.mk_eq_zero_iff]
  exact Submodule.zero_mem _

/-- The map to absolute cohomology followed by restriction to `W` vanishes: the restriction
`α|_W = dβ` of the first component of a relative cocycle `(α, β)` is exact. -/
@[simp]
theorem map_subtypeVal_π (n : ℕ) (x : relativeDeRhamCohomology I W n) :
    deRhamCohomology.map (Subtype.val : W → M) contMDiff_subtypeVal n (π I W n x) = 0 := by
  cases n with
  | zero =>
    obtain ⟨α, rfl⟩ := (classZero_bijective I W).surjective x
    rw [π_classZero, deRhamCohomology.map_mk, deRhamCohomology.mk_eq_zero_iff, exactForms_zero,
      Submodule.mem_bot, closedForms.coe_mpullback]
    exact ((mem_cocyclesZero_iff I W α).mp α.property).2
  | succ k =>
    obtain ⟨z, rfl⟩ := mk_surjective I W k x
    rw [π_mk, deRhamCohomology.map_mk, deRhamCohomology.mk_eq_zero_iff, exactForms_succ,
      closedForms.coe_mpullback]
    exact ⟨z.val.2, ((mem_cocycles_iff I W z.val).mp z.property).2.symm⟩

/-- Restriction to `W` followed by the connecting map vanishes: for a closed form `α` on `M`,
`δ [α|_W]` is the class of the relative cocycle `(dα, 0) = (0, 0)`. -/
theorem δ_map_subtypeVal (k : ℕ) (c : deRhamCohomology I M k) :
    δ I W k (deRhamCohomology.map (Subtype.val : W → M) contMDiff_subtypeVal k c) = 0 := by
  obtain ⟨α, rfl⟩ := deRhamCohomology.mk_surjective I k c
  rw [deRhamCohomology.map_mk,
    δ_mk_of_mpullback_eq I W k _ α.val (closedForms.coe_mpullback _ _ k α).symm]
  convert map_zero (mk I W k) using 2
  rw [Subtype.ext_iff, Submodule.coe_zero, Prod.mk_eq_zero]
  exact ⟨(mem_closedForms_iff_mextDerivₗ_eq_zero I _).mp α.property, rfl⟩

/-- **Exactness of the long exact sequence of an open pair at `H^(k+1)(M, W)`.** A relative class
whose image in `H^(k+1)_dR(M)` vanishes is in the image of the connecting map: if `(α, β)` is a
relative cocycle with `α = dγ`, its class is `δ [γ|_W - β]`. -/
theorem exact_δ_π (k : ℕ) : Function.Exact (δ I W k) (π I W (k + 1)) := by
  intro x
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ π_δ I W k c⟩
  obtain ⟨z, rfl⟩ := mk_surjective I W k x
  rw [π_mk, deRhamCohomology.mk_eq_zero_iff, exactForms_succ] at hx
  obtain ⟨γ, hγ⟩ := hx
  have hz := (mem_cocycles_iff I W z.val).mp z.property
  set b : SmoothForm I W ℝ k :=
    SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal γ - z.val.2 with hb_def
  have hb : b ∈ closedForms I W k := by
    rw [mem_closedForms_iff_mextDerivₗ_eq_zero, hb_def, map_sub, SmoothForm.mextDerivₗ_mpullback,
      hγ, hz.2, sub_self]
  refine ⟨deRhamCohomology.mk I k ⟨b, hb⟩, ?_⟩
  rw [δ_mk, neg_eq_iff_add_eq_zero, ← map_add, mk_eq_zero_iff]
  refine ⟨inl I W k γ, ?_⟩
  rw [d_inl, coord_symm_apply]
  simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, hγ, hb_def, sub_add_cancel,
    zero_add]

/-- **Exactness of the long exact sequence of an open pair at `H^n(M)`.** A class on `M` whose
restriction to `W` vanishes comes from relative cohomology: a closed form `α` with `α|_W = dβ` is
the first component of the relative cocycle `(α, β)`. -/
theorem exact_π_map_subtypeVal (n : ℕ) :
    Function.Exact (π I W n)
      (deRhamCohomology.map (Subtype.val : W → M) contMDiff_subtypeVal n) := by
  intro c
  refine ⟨fun hc ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ map_subtypeVal_π I W n x⟩
  obtain ⟨α, rfl⟩ := deRhamCohomology.mk_surjective I n c
  rw [deRhamCohomology.map_mk, deRhamCohomology.mk_eq_zero_iff, closedForms.coe_mpullback] at hc
  cases n with
  | zero =>
    rw [exactForms_zero, Submodule.mem_bot] at hc
    have hα : α.val ∈ cocyclesZero I W := (mem_cocyclesZero_iff I W _).mpr
      ⟨(mem_closedForms_iff_mextDerivₗ_eq_zero I _).mp α.property, hc⟩
    exact ⟨classZero I W ⟨α.val, hα⟩, by rw [π_classZero]⟩
  | succ k =>
    rw [exactForms_succ] at hc
    obtain ⟨β, hβ⟩ := hc
    have hz : (α.val, β) ∈ cocycles I W k := (mem_cocycles_iff I W _).mpr
      ⟨(mem_closedForms_iff_mextDerivₗ_eq_zero I _).mp α.property, hβ.symm⟩
    exact ⟨mk I W k ⟨_, hz⟩, by rw [π_mk]⟩

/-- **Exactness of the long exact sequence of an open pair at `H^k(W)`.** A class on `W` killed
by the connecting map is a restriction: if `(0, b) = (dγ, γ|_W - dε)`, then `γ` is closed and
`[b] = [γ|_W]`. -/
theorem exact_map_subtypeVal_δ (k : ℕ) :
    Function.Exact (deRhamCohomology.map (Subtype.val : W → M) contMDiff_subtypeVal k)
      (δ I W k) := by
  intro c
  refine ⟨fun hc ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ δ_map_subtypeVal I W k x⟩
  obtain ⟨b, rfl⟩ := deRhamCohomology.mk_surjective I k c
  rw [δ_mk, neg_eq_zero] at hc
  cases k with
  | zero =>
    obtain ⟨γ, hdγ, hγ⟩ := (mk_zero_eq_zero_iff I W _).mp hc
    have hγc : γ ∈ closedForms I M 0 := (mem_closedForms_iff_mextDerivₗ_eq_zero I _).mpr hdγ
    refine ⟨deRhamCohomology.mk I 0 ⟨γ, hγc⟩, ?_⟩
    rw [deRhamCohomology.map_mk]
    exact congrArg _ (Subtype.ext ((closedForms.coe_mpullback _ _ _ _).trans hγ))
  | succ k =>
    obtain ⟨γ, ε, hdγ, hγ⟩ := (mk_succ_eq_zero_iff I W k _).mp hc
    have hγc : γ ∈ closedForms I M (k + 1) :=
      (mem_closedForms_iff_mextDerivₗ_eq_zero I _).mpr hdγ
    refine ⟨deRhamCohomology.mk I (k + 1) ⟨γ, hγc⟩, ?_⟩
    rw [deRhamCohomology.map_mk, deRhamCohomology.mk_eq_mk_iff, closedForms.coe_mpullback,
      exactForms_succ]
    refine ⟨ε, ?_⟩
    dsimp only at hγ ⊢
    rw [← hγ, sub_sub_cancel]

/-- **Exactness of the long exact sequence of an open pair at `H⁰(M, W)`.** The map
`H⁰(M, W) → H⁰_dR(M)` is injective: a relative class of degree `0` is a locally constant function
on `M` vanishing on `W`, and it is determined by its class on `M`. -/
theorem π_zero_injective : Function.Injective (π I W 0) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨α, rfl⟩ := (classZero_bijective I W).surjective x
  rw [π_classZero, deRhamCohomology.mk_eq_zero_iff, exactForms_zero, Submodule.mem_bot] at hx
  convert map_zero (classZero I W)
  exact Subtype.ext hx

end Exact

end relativeDeRhamCohomology

section Primitive

/-- If the differential of a smooth function `f` on `M` vanishes on `W`, then `f` is locally
constant on `W`. -/
theorem isLocallyConstant_restrict_of_mpullback_mextDerivₗ_eq_zero (f : SmoothForm I M ℝ 0)
    (hf : SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal
      (mextDerivₗ I (F := ℝ) 0 f) = 0) :
    IsLocallyConstant fun x : W ↦ f.val x 0 := by
  have h : SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal f ∈
      closedForms I W 0 := by
    rw [mem_closedForms_iff_mextDerivₗ_eq_zero, SmoothForm.mextDerivₗ_mpullback, hf]
  convert (mem_closedForms_zero_iff I _).mp h using 2 with x
  rw [SmoothForm.mpullback_apply]
  exact congrArg (f.val x) (Subsingleton.elim _ _)

/-- **Primitives vanishing on an open subset.** A smooth function `f` on `M` differs by a locally
constant function from a smooth function vanishing on `W`, that is, `df` has a primitive vanishing
on `W`, exactly when `f|_W` is the restriction of a locally constant function `c` on `M`; then
`f - c` is such a primitive. -/
theorem exists_mextDerivₗ_eq_and_forall_eq_zero_iff (f : SmoothForm I M ℝ 0) :
    (∃ g : SmoothForm I M ℝ 0, mextDerivₗ I (F := ℝ) 0 g = mextDerivₗ I (F := ℝ) 0 f ∧
        ∀ x ∈ W, g.val x 0 = 0) ↔
      ∃ c : LocallyConstant M ℝ, ∀ x ∈ W, c x = f.val x 0 := by
  constructor
  · rintro ⟨g, hdg, hg⟩
    have hfg : f - g ∈ closedForms I M 0 := by
      rw [mem_closedForms_iff_mextDerivₗ_eq_zero, map_sub, hdg, sub_self]
    refine ⟨closedFormsZeroEquiv I M ⟨f - g, hfg⟩, fun x hx ↦ ?_⟩
    have hgx : g.val x ![] = 0 := (congrArg (g.val x) (Subsingleton.elim _ _)).trans (hg x hx)
    simp [hgx]
  · rintro ⟨c, hc⟩
    set c' := ((closedFormsZeroEquiv I M).symm c).val
    have hdc : mextDerivₗ I (F := ℝ) 0 c' = 0 :=
      (mem_closedForms_iff_mextDerivₗ_eq_zero I _).mp ((closedFormsZeroEquiv I M).symm c).property
    refine ⟨f - c', by rw [map_sub, hdc, sub_zero], fun x hx ↦ ?_⟩
    simp [c', hc x hx]

/-- **The obstruction to a primitive vanishing on an open subset.** Let `f` be a smooth function on
`M` whose restriction `f|_W` is a closed `0`-form on `W`, that is, `df` vanishes on `W`. Then `df`
has a primitive vanishing on `W` exactly when the class of `f|_W` in `H⁰_dR(W)` is the restriction
of a class on `M`; that is, exactly when the class of `f|_W` in `H⁰(W) / r(H⁰(M))` vanishes. -/
theorem exists_mextDerivₗ_eq_and_mpullback_eq_zero_iff (f : SmoothForm I M ℝ 0)
    (hf : SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal f ∈ closedForms I W 0) :
    (∃ g : SmoothForm I M ℝ 0, mextDerivₗ I (F := ℝ) 0 g = mextDerivₗ I (F := ℝ) 0 f ∧
        SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal g = 0) ↔
      deRhamCohomology.mk I 0 ⟨_, hf⟩ ∈
        LinearMap.range (deRhamCohomology.map (Subtype.val : W → M) contMDiff_subtypeVal 0) := by
  constructor
  · rintro ⟨g, hdg, hg⟩
    have hfg : f - g ∈ closedForms I M 0 := by
      rw [mem_closedForms_iff_mextDerivₗ_eq_zero, map_sub, hdg, sub_self]
    refine ⟨deRhamCohomology.mk I 0 ⟨f - g, hfg⟩, ?_⟩
    rw [deRhamCohomology.map_mk]
    exact congrArg _ (Subtype.ext (by rw [closedForms.coe_mpullback, map_sub, hg, sub_zero]))
  · rintro ⟨y, hy⟩
    obtain ⟨c, rfl⟩ := deRhamCohomology.mk_surjective I 0 y
    rw [deRhamCohomology.map_mk] at hy
    have hc := congrArg Subtype.val (deRhamCohomology.mk_zero_injective I hy)
    rw [closedForms.coe_mpullback] at hc
    refine ⟨f - c.val, ?_, by rw [map_sub, hc, sub_self]⟩
    rw [map_sub, (mem_closedForms_iff_mextDerivₗ_eq_zero I _).mp c.property, sub_zero]

end Primitive

namespace relativeDeRhamCohomology

/-- **The relative class of an exact form vanishing on an open subset.** If the restriction `f|_W`
of a smooth function `f` on `M` is closed, that is, `df` vanishes on `W`, then `(df, 0)` is a
relative cocycle, whose class `[(df, 0)] = δ [f|_W]` in `H¹(M, W)`
(`TauCeti.relativeDeRhamCohomology.δ_mk_of_mpullback_eq`) vanishes exactly when the class of `f|_W`
is the restriction of a class on `M`. -/
theorem mk_mextDerivₗ_prod_zero_eq_zero_iff (f : SmoothForm I M ℝ 0)
    (hf : SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal f ∈ closedForms I W 0) :
    mk I W 0 ⟨_, mextDerivₗ_prod_zero_mem_cocycles I W 0 ⟨_, hf⟩ f rfl⟩ = 0 ↔
      deRhamCohomology.mk I 0 ⟨_, hf⟩ ∈
        LinearMap.range (deRhamCohomology.map (Subtype.val : W → M) contMDiff_subtypeVal 0) := by
  rw [← δ_mk_of_mpullback_eq I W 0 ⟨_, hf⟩ f rfl, exact_map_subtypeVal_δ I W 0, LinearMap.mem_range,
    Set.mem_range]

end relativeDeRhamCohomology

end TauCeti
