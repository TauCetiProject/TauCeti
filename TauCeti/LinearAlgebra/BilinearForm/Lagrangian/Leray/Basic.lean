/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.Tactic.LinearCombination

/-!
# The Leray quadratic form of a transverse triple of Lagrangians

Let `B` be a bilinear form on a module `W` over a commutative ring `R`, and let `L₀`, `L₂` be
complementary submodules. Every vector `y` of a third submodule `L₁` has a unique `T y ∈ L₀` with
`y + T y ∈ L₂`, namely `T y = -π₀ y` for the projection `π₀` onto `L₀` along `L₂`
(`TauCeti.lerayGraphMap`). When moreover `L₀ + L₁ = W`, `L₂` is the graph
`{y + T y | y ∈ L₁}` of `T : L₁ → L₀`.

When two is invertible, the **Leray graph form** is the quadratic form `q_T(y) = ½ B(y, T y)` on
`L₁` (`LinearMap.BilinForm.lerayGraphForm`). For an alternating `B` and isotropic `L₀`, `L₁`,
`L₂`, its polar form is `(y, y') ↦ B(y, T y')`, which is symmetric, and for a nondegenerate `B`
with `L₀ + L₁ = W` its radical is `L₁ ∩ L₂`. So when moreover `L₁ ∩ L₂ = 0`, for
instance for a pairwise transverse triple of Lagrangians, the Leray graph form is nondegenerate. A
linear isometry carrying one triple to another restricts to an isometry between their Leray graph
forms.

For an alternating `B` with `B(e₀, e₁) = 1`, `L₀ = R e₀`, `L₁ = R e₁` and `L₂ = R (e₀ + e₁)`, the
form is `q_T(c e₁) = -c²/2` (`LinearMap.BilinForm.lerayGraphForm_smul_of_apply_eq_one`).

This is the transverse model of the Leray invariant of three Lagrangians. A general triple reduces
to it on the symplectic quotient `I^⊥ / I` by the isotropic submodule
`I = (L₀ ∩ L₁) + (L₁ ∩ L₂) + (L₂ ∩ L₀)`; this reduction and the resulting Leray form
`LinearMap.BilinForm.lerayForm` are in
`TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Leray.Reduction`.

## Main definitions

* `TauCeti.lerayGraphMap`: the map `T : L₁ → L₀` with `y + T y ∈ L₂`.
* `LinearMap.BilinForm.lerayGraphForm`: the quadratic form `y ↦ ½ B(y, T y)` on `L₁`.
* `LinearMap.BilinForm.lerayGraphFormIsometryEquiv`: the isometry of Leray graph forms induced by
  a linear isometry.

## Main results

* `TauCeti.add_lerayGraphMap_mem`, `TauCeti.lerayGraphMap_eq_of_mem`:
  `T y` is the unique `z ∈ L₀` with `y + z ∈ L₂`.
* `TauCeti.mem_iff_exists_add_lerayGraphMap`: `L₂` is the graph of `T`.
* `LinearMap.BilinForm.polar_lerayGraphForm`: the polar form is `B(y, T y')`.
* `LinearMap.BilinForm.map_radical_lerayGraphForm`: for self-orthogonal `L₁ = L₁^⊥`, the radical
  in the ambient space is `(L₀ ∩ L₁) + (L₁ ∩ L₂)`.
* `LinearMap.BilinForm.forall_polar_lerayGraphForm_eq_zero_iff`: for nondegenerate `B` and
  `L₀ + L₁ = W`, the radical is `L₁ ∩ L₂`.
* `LinearMap.BilinForm.nondegenerate_polarBilin_lerayGraphForm`: the form is nondegenerate when
  `L₁ ∩ L₂ = 0`.
* `LinearMap.BilinForm.lerayGraphForm_map`: invariance under linear isometries.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), I.3, pp. 11–13.
-/

public section

open Submodule
open LinearMap (BilinForm)

namespace TauCeti

variable {R W : Type*} [Ring R] [AddCommGroup W] [Module R W] {L₀ L₁ L₂ : Submodule R W}

section Graph

variable (h : IsCompl L₀ L₂) (L₁ : Submodule R W)

/-- The **Leray graph map** `T : L₁ → L₀`, sending `y` to the unique `T y ∈ L₀` with
`y + T y ∈ L₂`: minus the projection of `y` onto `L₀` along `L₂`. -/
noncomputable def lerayGraphMap : L₁ →ₗ[R] L₀ :=
  -(L₀.projectionOnto L₂ h ∘ₗ L₁.subtype)

/-- Unfolds `T` to the projection. Not `@[simp]`: `T` itself is the simp normal form. -/
theorem lerayGraphMap_apply (y : L₁) :
    lerayGraphMap h L₁ y = -L₀.projectionOnto L₂ h y := by
  simp only [lerayGraphMap, LinearMap.neg_apply, LinearMap.comp_apply, Submodule.subtype_apply]

/-- `y + T y` lies in `L₂`. -/
@[simp]
theorem add_lerayGraphMap_mem (y : L₁) : (y : W) + lerayGraphMap h L₁ y ∈ L₂ := by
  simpa [lerayGraphMap_apply, ← sub_eq_add_neg] using sub_projection_mem h (y : W)

variable {h L₁}

/-- `T y` is the unique `z ∈ L₀` with `y + z ∈ L₂`. -/
theorem lerayGraphMap_eq_of_mem {y : L₁} {z : W} (hz : z ∈ L₀) (hyz : (y : W) + z ∈ L₂) :
    (lerayGraphMap h L₁ y : W) = z := by
  have h1 : L₀.projectionOnto L₂ h ((y : W) + z) = 0 := projectionOnto_apply_of_mem_right h hyz
  rw [map_add, projectionOnto_apply_of_mem_left h hz, add_eq_zero_iff_eq_neg] at h1
  rw [lerayGraphMap_apply, h1, neg_neg]

/-- A vector `y ∈ L₁` lies in `L₂` exactly when `T y = 0`. -/
@[simp]
theorem lerayGraphMap_eq_zero_iff {y : L₁} : lerayGraphMap h L₁ y = 0 ↔ (y : W) ∈ L₂ := by
  rw [lerayGraphMap_apply, neg_eq_zero, projectionOnto_apply_eq_zero_iff]

/-- When moreover `L₀ + L₁ = W`, `L₂` is the graph `{y + T y}` of `T`. -/
theorem mem_iff_exists_add_lerayGraphMap (h₀₁ : Codisjoint L₀ L₁) {x : W} :
    x ∈ L₂ ↔ ∃ y : L₁, (y : W) + lerayGraphMap h L₁ y = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ add_lerayGraphMap_mem h L₁ y⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := codisjoint_iff_exists_add_eq.mp h₀₁ x
  refine ⟨⟨b, hb⟩, ?_⟩
  rw [lerayGraphMap_eq_of_mem ha (by rwa [add_comm]), add_comm]

end Graph

end TauCeti

namespace LinearMap.BilinForm

open TauCeti

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W] {L₀ L₁ L₂ : Submodule R W}

section Form

variable (B : BilinForm R W) (h : IsCompl L₀ L₂) (L₁ : Submodule R W) [Invertible (2 : R)]

/-- The **Leray graph form** `y ↦ ½ B(y, T y)` on `L₁`, where `T : L₁ → L₀` is the Leray graph map
of the complementary pair `(L₀, L₂)`. -/
noncomputable def lerayGraphForm : QuadraticForm R L₁ :=
  LinearMap.BilinMap.toQuadraticMap
    (⅟(2 : R) • B.compl₁₂ L₁.subtype (L₀.subtype ∘ₗ lerayGraphMap h L₁))

@[simp]
theorem lerayGraphForm_apply (y : L₁) :
    lerayGraphForm B h L₁ y = ⅟2 * B y (lerayGraphMap h L₁ y) := by
  simp only [lerayGraphForm, LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.smul_apply,
    LinearMap.compl₁₂_apply, LinearMap.comp_apply, Submodule.subtype_apply, smul_eq_mul]

variable {B h L₁}

omit [Invertible (2 : R)] in
/-- For an alternating form and isotropic `L₀`, `L₁`, `L₂`, the pairing `B(y, T y')` is symmetric
in `y, y' ∈ L₁`. -/
theorem apply_lerayGraphMap_comm (hB : B.IsAlt) (h₀ : L₀ ≤ B.orthogonal L₀)
    (h₁ : L₁ ≤ B.orthogonal L₁) (h₂ : L₂ ≤ B.orthogonal L₂) (y y' : L₁) :
    B y (lerayGraphMap h L₁ y') = B y' (lerayGraphMap h L₁ y) := by
  set T := lerayGraphMap h L₁
  have h22 : B ((y : W) + T y) ((y' : W) + T y') = 0 :=
    (mem_orthogonal_iff.mp (h₂ (add_lerayGraphMap_mem h L₁ y'))) _
      (add_lerayGraphMap_mem h L₁ y)
  have h11 : B y y' = 0 := (mem_orthogonal_iff.mp (h₁ y'.property)) _ y.property
  have h00 : B (T y) (T y') = 0 := (mem_orthogonal_iff.mp (h₀ (T y').property)) _ (T y).property
  simp only [map_add, LinearMap.add_apply, h11, h00, zero_add, add_zero] at h22
  rw [← (LinearMap.IsAlt.neg hB) (T y : W)]
  linear_combination h22

/-- For an alternating form and isotropic `L₀`, `L₁`, `L₂`, the polar form of the Leray graph form
is `(y, y') ↦ B(y, T y')`. -/
theorem polar_lerayGraphForm (hB : B.IsAlt) (h₀ : L₀ ≤ B.orthogonal L₀)
    (h₁ : L₁ ≤ B.orthogonal L₁) (h₂ : L₂ ≤ B.orthogonal L₂) (y y' : L₁) :
    QuadraticMap.polar (lerayGraphForm B h L₁) y y' = B y (lerayGraphMap h L₁ y') := by
  have hc := apply_lerayGraphMap_comm (h := h) hB h₀ h₁ h₂ y y'
  rw [lerayGraphForm, LinearMap.BilinMap.polar_toQuadraticMap]
  simp only [LinearMap.smul_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, smul_eq_mul, ← hc]
  have h2 : ⅟2 * (2 : R) = 1 := invOf_mul_self 2
  linear_combination (B (y : W) (lerayGraphMap h L₁ y' : W)) * h2

open QuadraticMap in
/-- For a middle submodule equal to its orthogonal and complementary isotropic outer
submodules, the radical of the Leray graph form in the ambient module is the sum of
the two intersections with the middle submodule. -/
theorem map_radical_lerayGraphForm (hB : B.IsAlt) (h₀ : L₀ ≤ B.orthogonal L₀)
    (h₁ : B.orthogonal L₁ = L₁) (h₂ : L₂ ≤ B.orthogonal L₂) :
    (lerayGraphForm B h L₁).radical.map L₁.subtype = (L₀ ⊓ L₁) ⊔ (L₁ ⊓ L₂) := by
  have key (y : L₁) : y ∈ (lerayGraphForm B h L₁).radical ↔
      (lerayGraphMap h L₁ y : W) ∈ L₁ := by
    simp only [radical_eq_ker_polarBilin, LinearMap.mem_ker, LinearMap.ext_iff,
      polarBilin_apply_apply, LinearMap.zero_apply, polar_comm _ y,
      polar_lerayGraphForm hB h₀ h₁.ge h₂]
    exact Iff.trans (show _ ↔ (lerayGraphMap h L₁ y : W) ∈ B.orthogonal L₁ from
      ⟨fun hy ↦ mem_orthogonal_iff.mpr fun x hx ↦ hy ⟨x, hx⟩,
        fun hy x ↦ mem_orthogonal_iff.mp hy x x.property⟩) (by rw [h₁])
  ext x
  rw [Submodule.mem_map, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have ht := (key y).mp hy
    exact ⟨-(lerayGraphMap h L₁ y : W), ⟨L₀.neg_mem (lerayGraphMap h L₁ y).property, L₁.neg_mem ht⟩,
      (y : W) + lerayGraphMap h L₁ y, ⟨L₁.add_mem y.property ht, add_lerayGraphMap_mem h L₁ y⟩,
      by simp⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    let y : L₁ := ⟨a + b, L₁.add_mem ha.2 hb.1⟩
    refine ⟨y, (key y).mpr ?_, rfl⟩
    rw [lerayGraphMap_eq_of_mem (y := y) (z := -a) (L₀.neg_mem ha.1) (by
      simpa [y, add_right_comm] using hb.2)]
    exact L₁.neg_mem ha.2

/-- **Radical of the Leray graph form.** For a nondegenerate alternating form, isotropic `L₀`,
`L₁`, `L₂`, and `L₀ + L₁ = W`, a vector `y ∈ L₁` is in the radical of the Leray
graph form exactly when it lies in `L₂`. See `nondegenerate_polarBilin_lerayGraphForm` for the
resulting nondegeneracy when `L₁ ∩ L₂ = 0`. -/
theorem forall_polar_lerayGraphForm_eq_zero_iff (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (h₀ : L₀ ≤ B.orthogonal L₀) (h₁ : L₁ ≤ B.orthogonal L₁) (h₂ : L₂ ≤ B.orthogonal L₂)
    (h₀₁ : Codisjoint L₀ L₁) (y : L₁) :
    (∀ y' : L₁, QuadraticMap.polar (lerayGraphForm B h L₁) y y' = 0) ↔ (y : W) ∈ L₂ := by
  have hd : Disjoint L₀ (B.orthogonal L₁) := by
    apply Disjoint.mono_left h₀
    rw [disjoint_iff, orthogonal, orthogonal, ← Submodule.orthogonalBilin_sup, h₀₁.eq_top]
    exact orthogonal_top_eq_bot hnd
  have he : B.orthogonal L₁ = L₁ := by
    simpa only [h₀₁.symm.eq_top, top_inf_eq, hd.eq_bot, sup_bot_eq] using
      sup_inf_assoc_of_le L₀ h₁
  have hr := map_radical_lerayGraphForm (h := h) hB h₀ he h₂
  rw [(hd.mono_right h₁).eq_bot, bot_sup_eq] at hr
  have hy : y ∈ (lerayGraphForm B h L₁).radical ↔ (y : W) ∈ L₂ := by
    rw [← Submodule.comap_map_eq_of_injective L₁.subtype_injective
      (lerayGraphForm B h L₁).radical, hr, Submodule.mem_comap, Submodule.mem_inf]
    exact and_iff_right y.property
  simpa only [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker, LinearMap.ext_iff,
    QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] using hy

/-- **Nondegeneracy of the Leray graph form.** For a nondegenerate alternating form, isotropic `L₀`,
`L₁`, `L₂`, `L₀ + L₁ = W` and `L₁ ∩ L₂ = 0` (for instance a pairwise transverse
triple of Lagrangians), the polar bilinear form of the Leray graph form is nondegenerate. -/
theorem nondegenerate_polarBilin_lerayGraphForm (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (h₀ : L₀ ≤ B.orthogonal L₀) (h₁ : L₁ ≤ B.orthogonal L₁) (h₂ : L₂ ≤ B.orthogonal L₂)
    (h₀₁ : Codisjoint L₀ L₁) (h₁₂ : Disjoint L₁ L₂) :
    (QuadraticMap.polarBilin (lerayGraphForm B h L₁)).Nondegenerate := by
  have key (y : L₁) (hy : ∀ y', QuadraticMap.polar (lerayGraphForm B h L₁) y y' = 0) : y = 0 :=
    Subtype.ext <| disjoint_def.mp h₁₂ _ y.property
      ((forall_polar_lerayGraphForm_eq_zero_iff hB hnd h₀ h₁ h₂ h₀₁ y).mp hy)
  refine ⟨fun y hy ↦ key y fun y' ↦ ?_, fun y hy ↦ key y fun y' ↦ ?_⟩
  · rw [← QuadraticMap.polarBilin_apply_apply, hy]
  · rw [QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hy]

/-- **Isometry invariance.** A linear isometry `f : W → W'` from `B` to `B'` carries the Leray
graph form of `(L₀, L₁, L₂)` to that of `(f L₀, f L₁, f L₂)`. -/
theorem lerayGraphForm_map {W' : Type*} [AddCommGroup W'] [Module R W'] {B' : BilinForm R W'}
    (f : B →bᵢ B') (h' : IsCompl (L₀.map f.toLinearMap) (L₂.map f.toLinearMap)) (y : L₁) :
    lerayGraphForm B' h' (L₁.map f.toLinearMap) ⟨f y, mem_map_of_mem y.property⟩ =
      lerayGraphForm B h L₁ y := by
  have hT : (lerayGraphMap h' (L₁.map f.toLinearMap) ⟨f y, mem_map_of_mem y.property⟩ : W') =
      f (lerayGraphMap h L₁ y) := by
    refine lerayGraphMap_eq_of_mem (mem_map_of_mem (lerayGraphMap h L₁ y).property) ?_
    rw [← map_add]
    exact mem_map_of_mem (add_lerayGraphMap_mem h L₁ y)
  rw [lerayGraphForm_apply, lerayGraphForm_apply, hT, Isometry.map_app]

/-- **Isometry invariance, bundled.** An isometry `e : W ≃ W'` from `B` to `B'` carrying
`(L₀, L₂)` to a complementary pair restricts to an isometry `L₁ ≃ e L₁` from the Leray graph form
of `(L₀, L₁, L₂)` to that of `(e L₀, e L₁, e L₂)`. The complement proof `h` and the submodule
`L₁` are explicit because `e` and `h'` do not determine them. -/
def lerayGraphFormIsometryEquiv (h : IsCompl L₀ L₂) (L₁ : Submodule R W) {W' : Type*}
    [AddCommGroup W'] [Module R W']
    {B' : BilinForm R W'} (e : IsometryEquiv B B')
    (h' : IsCompl (L₀.map e.toLinearEquiv.toLinearMap) (L₂.map e.toLinearEquiv.toLinearMap)) :
    (lerayGraphForm B h L₁).IsometryEquiv
      (lerayGraphForm B' h' (L₁.map e.toLinearEquiv.toLinearMap)) where
  toLinearEquiv := e.toLinearEquiv.submoduleMap L₁
  map_app' y := by
    have hy : e.toLinearEquiv.submoduleMap L₁ y = ⟨e y, mem_map_of_mem y.property⟩ :=
      Subtype.ext (e.toLinearEquiv.submoduleMap_apply L₁ y)
    exact (congrArg (lerayGraphForm B' h' _) hy).trans (lerayGraphForm_map e.toIsometry h' y)

/-- The isometry `lerayGraphFormIsometryEquiv` acts as `e`. -/
@[simp]
theorem lerayGraphFormIsometryEquiv_apply (h : IsCompl L₀ L₂) (L₁ : Submodule R W)
    {W' : Type*} [AddCommGroup W'] [Module R W']
    {B' : BilinForm R W'} (e : IsometryEquiv B B')
    (h' : IsCompl (L₀.map e.toLinearEquiv.toLinearMap) (L₂.map e.toLinearEquiv.toLinearMap))
    (y : L₁) :
    (lerayGraphFormIsometryEquiv h L₁ e h' y : W') = e y :=
  -- The underlying linear equivalence is `e.toLinearEquiv.submoduleMap L₁` by definition.
  e.toLinearEquiv.submoduleMap_apply L₁ y

/-- **Example.** If `B(e₀, e₁) = 1` for an alternating `B`, and `L₀ = R e₀` is complementary to
`L₂ = R (e₀ + e₁)`, then on `L₁ = R e₁` the Leray graph form is `q (c e₁) = -c²/2`. -/
theorem lerayGraphForm_smul_of_apply_eq_one (hB : B.IsAlt) {e₀ e₁ : W} (he : B e₀ e₁ = 1)
    (h : IsCompl (R ∙ e₀) (R ∙ (e₀ + e₁))) (c : R) :
    lerayGraphForm B h (R ∙ e₁) ⟨c • e₁, mem_span_singleton.mpr ⟨c, rfl⟩⟩ = -(⅟2 * c ^ 2) := by
  -- The Leray graph map is `T (c e₁) = c e₀`.
  have hT : (lerayGraphMap h (R ∙ e₁) ⟨c • e₁, mem_span_singleton.mpr ⟨c, rfl⟩⟩ : W) =
      c • e₀ := by
    refine lerayGraphMap_eq_of_mem (mem_span_singleton.mpr ⟨c, rfl⟩) ?_
    rw [add_comm, ← smul_add]
    exact mem_span_singleton.mpr ⟨c, rfl⟩
  rw [lerayGraphForm_apply, hT]
  have he' : B e₁ e₀ = -1 := by rw [← LinearMap.IsAlt.neg hB e₀ e₁, he]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, he']
  ring

end Form

end LinearMap.BilinForm
