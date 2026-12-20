/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The Ritz and pivot projections onto a trial space

Galerkin methods for a parabolic problem work with a real seminormed space `V` (the space in which
the solution lives), a real inner product space `H` (the pivot space, in which the equation is
tested), a continuous linear map `ι : V →L[ℝ] H` and a bilinear form `a : V →L[ℝ] V →L[ℝ] ℝ`
(the weak form of the elliptic operator). A finite-dimensional trial space `S : Submodule ℝ V`
carries two projections:

* the **Ritz** (or elliptic) projection `r` of `w ∈ V`: `r ∈ S` and `a(r, χ) = a(w, χ)` for every
  `χ ∈ S`;
* the **pivot** (or `L²`) projection `p` of `g ∈ H`: `p ∈ S` and `⟪ι p, ι χ⟫ = ⟪g, ι χ⟫` for every
  `χ ∈ S`.

The error of a Galerkin approximation of a parabolic problem is split as the difference of the
discrete solution and the Ritz projection of the exact solution, plus the Ritz defect; the pivot
projection supplies discrete initial values and the stable projection onto `S` in `H`. Following
the sources, both projections are predicates rather than chosen maps.

## Main definitions and results

* `TauCeti.IsRitzProjection a S w r`: `r` is a Ritz projection of `w` onto `S` for `a`.
* `TauCeti.existsUnique_isRitzProjection`: if `a` is nondegenerate on `S` (`a(r, χ) = 0` for all
  `χ ∈ S` forces `r = 0` for `r ∈ S`), every `w` has a unique Ritz projection;
  `TauCeti.existsUnique_isRitzProjection_of_pos` for a form positive on `S \ {0}`. Symmetry of `a`
  is not needed.
* `TauCeti.exists_continuousLinearMap_isRitzProjection`: the Ritz projection is then a continuous
  linear map, so it preserves continuity and differentiability in time;
  `TauCeti.hasDerivWithinAt_of_isRitzProjection`: for a normed `V`, the Ritz projections of a
  differentiable curve are differentiable, with derivative the Ritz projection of the derivative.
* `TauCeti.IsPivotProjection ι S g p`: `p` is a pivot projection of `g` onto `S`.
* `TauCeti.isPivotProjection_iff_mem_and_starProjection_eq`: `p` is a pivot projection of `g`
  iff `p ∈ S` and `ι p` is the orthogonal projection of `g` onto `ι(S)`.
* `TauCeti.existsUnique_isPivotProjection`: if `ι` is injective on `S`, every `g` has a unique
  pivot projection.
* `TauCeti.norm_le_of_isPivotProjection`: the stability bound `‖ι p‖ ≤ ‖g‖`.

Both projections are linear in the projected element (`IsRitzProjection.add`,
`IsPivotProjection.smul`, …), and `S` is fixed by them (`isRitzProjection_self`,
`isPivotProjection_self`).

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006:
  (1.22), p. 8, for the Ritz projection, and p. 40 for the `L²` projection `P_h`.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### The Ritz projection -/

section Ritz

variable {a : V →L[ℝ] V →L[ℝ] ℝ} {S : Submodule ℝ V} {w w' r r' : V}

variable (a S w r) in
/-- `r` is a Ritz (elliptic) projection of `w` onto the trial space `S` for the bilinear form
`a`: `r ∈ S` and `a(r, χ) = a(w, χ)` for every `χ ∈ S`. -/
structure IsRitzProjection : Prop where
  /-- The Ritz projection lies in the trial space. -/
  mem : r ∈ S
  /-- The Ritz projection has the same energy pairing as `w` with every element of `S`. -/
  apply_eq : ∀ χ ∈ S, a r χ = a w χ

/-- **Galerkin orthogonality** of the Ritz defect: `a(r - w, χ) = 0` for every `χ ∈ S`. -/
theorem IsRitzProjection.apply_sub_eq_zero (h : IsRitzProjection a S w r) {χ : V} (hχ : χ ∈ S) :
    a (r - w) χ = 0 := by
  simp [h.apply_eq χ hχ]

/-- An element of the trial space is its own Ritz projection. -/
theorem isRitzProjection_self (hw : w ∈ S) : IsRitzProjection a S w w :=
  ⟨hw, fun _ _ => rfl⟩

/-- The Ritz projection is additive. -/
theorem IsRitzProjection.add (h : IsRitzProjection a S w r) (h' : IsRitzProjection a S w' r') :
    IsRitzProjection a S (w + w') (r + r') :=
  ⟨S.add_mem h.mem h'.mem, fun χ hχ => by simp [h.apply_eq χ hχ, h'.apply_eq χ hχ]⟩

/-- The Ritz projection commutes with subtraction. -/
theorem IsRitzProjection.sub (h : IsRitzProjection a S w r) (h' : IsRitzProjection a S w' r') :
    IsRitzProjection a S (w - w') (r - r') :=
  ⟨S.sub_mem h.mem h'.mem, fun χ hχ => by simp [h.apply_eq χ hχ, h'.apply_eq χ hχ]⟩

/-- The Ritz projection is homogeneous. -/
theorem IsRitzProjection.smul (h : IsRitzProjection a S w r) (c : ℝ) :
    IsRitzProjection a S (c • w) (c • r) :=
  ⟨S.smul_mem c h.mem, fun χ hχ => by simp [h.apply_eq χ hχ]⟩

/-- Ritz projections are unique when `a` is nondegenerate on `S`. -/
theorem IsRitzProjection.unique (hnd : ∀ r ∈ S, (∀ χ ∈ S, a r χ = 0) → r = 0)
    (h : IsRitzProjection a S w r) (h' : IsRitzProjection a S w r') : r = r' :=
  sub_eq_zero.1 <| hnd _ (S.sub_mem h.mem h'.mem) fun χ hχ => by
    simpa using (h.sub h').apply_sub_eq_zero hχ

variable (a S) in
/-- If `a` is nondegenerate on the finite-dimensional trial space `S`, the Ritz projection onto
`S` is a continuous linear map `R : V →L[ℝ] V`. So a curve `w` that is continuous or
differentiable in time has Ritz projections `R ∘ w` that are continuous or differentiable too. -/
theorem exists_continuousLinearMap_isRitzProjection [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, a r χ = 0) → r = 0) :
    ∃ R : V →L[ℝ] V, ∀ w, IsRitzProjection a S w (R w) := by
  -- `a` restricted to `S` is an injective map `S → Dual S`; by dimension count it is bijective.
  let B : S →ₗ[ℝ] Module.Dual ℝ S := (ContinuousLinearMap.toLinearMap₁₂ a).domRestrict₁₂ S S
  have hB : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).2 fun r hr =>
      Subtype.ext <| hnd r r.property fun χ hχ => ?_
    simpa [B, LinearMap.domRestrict₁₂_apply] using congr($hr ⟨χ, hχ⟩)
  let e : S ≃ₗ[ℝ] Module.Dual ℝ S :=
    B.linearEquivOfInjective hB (Subspace.dual_finrank_eq (K := ℝ) (V := S)).symm
  -- Inverting `B` on the continuous functionals, a finite-dimensional normed space, is
  -- continuous.
  have : FiniteDimensional ℝ (S →L[ℝ] ℝ) :=
    .of_injective (ContinuousLinearMap.coeLM ℝ) ContinuousLinearMap.coe_injective
  let L : (S →L[ℝ] ℝ) →ₗ[ℝ] S := e.symm.toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℝ
  let φ := a.bilinearComp (ContinuousLinearMap.id ℝ V) S.subtypeL
  refine ⟨S.subtypeL ∘L LinearMap.toContinuousLinearMap L ∘L φ,
    fun w => ⟨by simp, fun χ hχ => ?_⟩⟩
  have h : B (L (φ w)) = φ w := e.apply_symm_apply _
  simpa [B, φ, LinearMap.domRestrict₁₂_apply] using congr($h ⟨χ, hχ⟩)

variable (a S) in
/-- **Existence and uniqueness of the Ritz projection.** If `a` is nondegenerate on the
finite-dimensional trial space `S`, every `w` has a unique Ritz projection onto `S`. -/
theorem existsUnique_isRitzProjection [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, a r χ = 0) → r = 0) (w : V) :
    ∃! r, IsRitzProjection a S w r := by
  obtain ⟨R, hR⟩ := exists_continuousLinearMap_isRitzProjection a S hnd
  exact ⟨R w, hR w, fun r' h' => h'.unique hnd (hR w)⟩

variable (a S) in
/-- **Existence and uniqueness of the Ritz projection** for a form positive on `S \ {0}`. -/
theorem existsUnique_isRitzProjection_of_pos [FiniteDimensional ℝ S]
    (hpos : ∀ χ ∈ S, χ ≠ 0 → 0 < a χ χ) (w : V) : ∃! r, IsRitzProjection a S w r :=
  existsUnique_isRitzProjection a S
    (fun r hr h => by_contra fun hne => (hpos r hr hne).ne' (h r hr)) w

end Ritz

/-! ### The pivot projection -/

section Pivot

variable {ι : V →L[ℝ] H} {S : Submodule ℝ V} {g g' : H} {w p p' : V}

variable (ι S g p) in
/-- `p` is a pivot projection of `g ∈ H` onto the trial space `S`: `p ∈ S` and
`⟪ι p, ι χ⟫ = ⟪g, ι χ⟫` for every `χ ∈ S`. For `H = L²` this is the `L²` projection. -/
structure IsPivotProjection : Prop where
  /-- The pivot projection lies in the trial space. -/
  mem : p ∈ S
  /-- The pivot projection has the same pivot inner product as `g` with every element of `S`. -/
  inner_eq : ∀ χ ∈ S, ⟪ι p, ι χ⟫_ℝ = ⟪g, ι χ⟫_ℝ

/-- The pivot defect `ι p - g` is orthogonal to `ι(S)`. -/
theorem IsPivotProjection.inner_sub_eq_zero (h : IsPivotProjection ι S g p) {χ : V}
    (hχ : χ ∈ S) : ⟪ι p - g, ι χ⟫_ℝ = 0 := by
  rw [inner_sub_left, h.inner_eq χ hχ, sub_self]

/-- An element of the trial space is the pivot projection of its image. -/
theorem isPivotProjection_self (hw : w ∈ S) : IsPivotProjection ι S (ι w) w :=
  ⟨hw, fun _ _ => rfl⟩

/-- The pivot projection is additive. -/
theorem IsPivotProjection.add (h : IsPivotProjection ι S g p) (h' : IsPivotProjection ι S g' p') :
    IsPivotProjection ι S (g + g') (p + p') :=
  ⟨S.add_mem h.mem h'.mem, fun χ hχ => by
    simp [inner_add_left, h.inner_eq χ hχ, h'.inner_eq χ hχ]⟩

/-- The pivot projection commutes with subtraction. -/
theorem IsPivotProjection.sub (h : IsPivotProjection ι S g p) (h' : IsPivotProjection ι S g' p') :
    IsPivotProjection ι S (g - g') (p - p') :=
  ⟨S.sub_mem h.mem h'.mem, fun χ hχ => by
    simp [inner_sub_left, h.inner_eq χ hχ, h'.inner_eq χ hχ]⟩

/-- The pivot projection is homogeneous. -/
theorem IsPivotProjection.smul (h : IsPivotProjection ι S g p) (c : ℝ) :
    IsPivotProjection ι S (c • g) (c • p) :=
  ⟨S.smul_mem c h.mem, fun χ hχ => by simp [real_inner_smul_left, h.inner_eq χ hχ]⟩

/-- A pivot projection is a preimage in `S` of the orthogonal projection of `g` onto `ι(S)`. -/
theorem isPivotProjection_iff_mem_and_starProjection_eq
    [(S.map (ι : V →ₗ[ℝ] H)).HasOrthogonalProjection] :
    IsPivotProjection ι S g p ↔
      p ∈ S ∧ (S.map (ι : V →ₗ[ℝ] H)).starProjection g = ι p := by
  refine ⟨fun h => ⟨h.mem, ?_⟩, fun ⟨hp, hg⟩ => ⟨hp, fun χ hχ => ?_⟩⟩
  · refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.mem_map_of_mem h.mem) ?_
    rintro _ ⟨χ, hχ, rfl⟩
    rw [← neg_sub, inner_neg_left, neg_eq_zero]
    exact h.inner_sub_eq_zero hχ
  · have hmem : ι χ ∈ S.map (ι : V →ₗ[ℝ] H) := Submodule.mem_map_of_mem hχ
    rw [← hg, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 hmem]

/-- **Stability of the pivot projection**: `‖ι p‖ ≤ ‖g‖`. -/
theorem norm_le_of_isPivotProjection (h : IsPivotProjection ι S g p) : ‖ι p‖ ≤ ‖g‖ := by
  have hp := h.inner_eq p h.mem
  rw [real_inner_self_eq_norm_sq] at hp
  have := real_inner_le_norm g (ι p)
  nlinarith [norm_nonneg (ι p), norm_nonneg g]

/-- If `Th u` lies in the pivot image of the trial space, pairing `T u` with the pivot
defect of `g` is bounded by the operator difference `T - Th`. -/
theorem IsPivotProjection.abs_inner_defect_le (hp : IsPivotProjection ι S g p)
    (T Th : H →L[ℝ] H) {u : H}
    (horth : ∃ z ∈ S, Th u = ι z) :
    |⟪T u, ι p - g⟫_ℝ| ≤ ‖T - Th‖ * ‖u‖ * (2 * ‖g‖) := by
  obtain ⟨z, hz, hzEq⟩ := horth
  have he : ⟪Th u, ι p - g⟫_ℝ = 0 := by
    rw [hzEq, real_inner_comm (ι p - g) (ι z)]
    exact hp.inner_sub_eq_zero hz
  have hn : ‖ι p - g‖ ≤ 2 * ‖g‖ := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_le_of_isPivotProjection hp) _)
  rw [← sub_zero ⟪T u, ι p - g⟫_ℝ, ← he, ← inner_sub_left]
  change |⟪(T - Th) u, ι p - g⟫_ℝ| ≤ _
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul ((T - Th).le_opNorm _) hn (norm_nonneg _) (by positivity))

/-- Pivot projections are unique when `ι` is injective on `S`. -/
theorem IsPivotProjection.unique (hι : ∀ χ ∈ S, ι χ = 0 → χ = 0)
    (h : IsPivotProjection ι S g p) (h' : IsPivotProjection ι S g p') : p = p' := by
  have hd := h.sub h'
  rw [sub_self] at hd
  exact sub_eq_zero.1 <| hι _ hd.mem <| by
    simpa using norm_le_of_isPivotProjection hd

variable (ι S) in
/-- **Existence and uniqueness of the pivot projection.** If `ι` is injective on the
finite-dimensional trial space `S`, every `g ∈ H` has a unique pivot projection onto `S`. -/
theorem existsUnique_isPivotProjection [FiniteDimensional ℝ S]
    (hι : ∀ χ ∈ S, ι χ = 0 → χ = 0) (g : H) : ∃! p, IsPivotProjection ι S g p := by
  obtain ⟨p, hp, hpg⟩ :=
    Submodule.mem_map.1 ((S.map (ι : V →ₗ[ℝ] H)).starProjection_apply_mem g)
  have h : IsPivotProjection ι S g p :=
    isPivotProjection_iff_mem_and_starProjection_eq.2 ⟨hp, hpg.symm⟩
  exact ⟨p, h, fun p' h' => h'.unique hι h⟩

end Pivot

/-! ### Ritz projections of a differentiable curve -/

section RitzMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If `a` is nondegenerate on the finite-dimensional trial space `S` and `u` is differentiable
at `t` within `s`, the Ritz projections `Ru` of `u` on `s` are differentiable at `t` within `s`,
with derivative the Ritz projection of `u'(t)`. -/
theorem hasDerivWithinAt_of_isRitzProjection {a : V →L[ℝ] V →L[ℝ] ℝ} {S : Submodule ℝ V}
    [FiniteDimensional ℝ S] (hnd : ∀ r ∈ S, (∀ χ ∈ S, a r χ = 0) → r = 0) {u Ru : ℝ → V}
    {u' r : V} {s : Set ℝ} {t : ℝ} (hR : ∀ τ ∈ s, IsRitzProjection a S (u τ) (Ru τ))
    (hu : HasDerivWithinAt u u' s t) (hr : IsRitzProjection a S u' r) (ht : t ∈ s) :
    HasDerivWithinAt Ru r s t := by
  obtain ⟨R, hRw⟩ := exists_continuousLinearMap_isRitzProjection a S hnd
  rw [hr.unique hnd (hRw u')]
  exact (R.hasFDerivAt.comp_hasDerivWithinAt t hu).congr_of_mem
    (fun τ hτ ↦ (hR τ hτ).unique hnd (hRw (u τ))) ht

end RitzMap

end TauCeti
