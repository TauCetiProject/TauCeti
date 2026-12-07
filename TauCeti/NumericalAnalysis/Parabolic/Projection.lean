/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.Calculus.Deriv.ContinuousLinearMap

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
  is not needed. The map in `TauCeti.IsRitzProjection.exists_continuousLinearMap` also
  gives the derivative rule `TauCeti.IsRitzProjection.hasDerivWithinAt`.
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
/-- On a finite-dimensional trial space `S` where `a` is nondegenerate, the Ritz projections
are given by a single continuous linear map. -/
theorem IsRitzProjection.exists_continuousLinearMap [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, a r χ = 0) → r = 0) :
    ∃ R : V →L[ℝ] V, ∀ w, IsRitzProjection a S w (R w) := by
  let D := (ContinuousLinearMap.precomp ℝ S.subtypeL).comp a
  let B : S →ₗ[ℝ] Module.Dual ℝ S :=
    (ContinuousLinearMap.coeLM ℝ).comp (D.comp S.subtypeL).toLinearMap
  have hD (w : V) (χ : S) : D w χ = a w χ := by
    simp only [D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
      Submodule.subtypeL_apply]
  have hBeval (v χ : S) : B v χ = a v χ := by
    simpa only [B, LinearMap.comp_apply, ContinuousLinearMap.coeLM_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      using hD (v : V) χ
  have hB : Function.Injective B := (injective_iff_map_eq_zero B).2 fun v hv ↦
    Subtype.ext <| hnd v v.property fun χ hχ ↦ by
      rw [← hBeval v ⟨χ, hχ⟩, hv, LinearMap.zero_apply]
  let e := B.linearEquivOfInjective hB Subspace.dual_finrank_eq.symm
  let L : StrongDual ℝ S →L[ℝ] S :=
    LinearMap.toContinuousLinearMap (e.symm.toLinearMap.comp (ContinuousLinearMap.coeLM ℝ))
  refine ⟨S.subtypeL.comp (L.comp D), fun w ↦ ?_⟩
  have htest : B (L (D w)) = (D w).toLinearMap := by
    rw [← LinearMap.linearEquivOfInjective_apply hB Subspace.dual_finrank_eq.symm]
    exact e.apply_symm_apply ((D w).toLinearMap)
  refine ⟨(L (D w)).property, fun χ hχ ↦ ?_⟩
  simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hBeval, hD,
    ContinuousLinearMap.coe_coe] using DFunLike.congr_fun htest ⟨χ, hχ⟩

variable (a S) in
/-- **Existence and uniqueness of the Ritz projection.** If `a` is nondegenerate on the
finite-dimensional trial space `S`, every `w` has a unique Ritz projection onto `S`. -/
theorem existsUnique_isRitzProjection [FiniteDimensional ℝ S]
    (hnd : ∀ r ∈ S, (∀ χ ∈ S, a r χ = 0) → r = 0) (w : V) :
    ∃! r, IsRitzProjection a S w r := by
  obtain ⟨R, hR⟩ := IsRitzProjection.exists_continuousLinearMap a S hnd
  exact ⟨R w, hR w, fun _ hr ↦ hr.unique hnd (hR w)⟩

/-- A form positive on the nonzero vectors of `S` is left-nondegenerate on `S`. -/
theorem IsRitzProjection.eq_zero_of_pos_of_forall_apply_eq_zero
    (hpos : ∀ v ∈ S, v ≠ 0 → 0 < a v v) {r : V} (hr : r ∈ S)
    (h : ∀ χ ∈ S, a r χ = 0) : r = 0 := by
  by_contra hn
  exact (hpos r hr hn).ne' (h r hr)

variable (a S) in
/-- **Existence and uniqueness of the Ritz projection** for a form positive on `S \ {0}`. -/
theorem existsUnique_isRitzProjection_of_pos [FiniteDimensional ℝ S]
    (hpos : ∀ χ ∈ S, χ ≠ 0 → 0 < a χ χ) (w : V) : ∃! r, IsRitzProjection a S w r :=
  existsUnique_isRitzProjection a S
    (fun _ hr ↦ IsRitzProjection.eq_zero_of_pos_of_forall_apply_eq_zero hpos hr) w

/-- On a finite-dimensional trial space with nondegenerate form, a trajectory of Ritz
projections has derivative given by the Ritz projection of the original derivative. -/
theorem IsRitzProjection.hasDerivWithinAt [FiniteDimensional ℝ S]
    {u Ru : ℝ → V} {I : Set ℝ} {t : ℝ} {du Rdu : V}
    (hRdu : IsRitzProjection a S du Rdu)
    (hu : HasDerivWithinAt u du I t) (ht : t ∈ I)
    (hR : ∀ s ∈ I, IsRitzProjection a S (u s) (Ru s))
    (hnd : ∀ v ∈ S, (∀ χ ∈ S, a v χ = 0) → v = 0) :
    HasDerivWithinAt Ru Rdu I t := by
  obtain ⟨R, hproj⟩ := IsRitzProjection.exists_continuousLinearMap a S hnd
  have heq {w r : V} (hr : IsRitzProjection a S w r) : r = R w :=
    hr.unique hnd (hproj w)
  rw [heq hRdu]
  -- `HasDerivWithinAt.congr` requires `NormedAddCommGroup V`, so use the Fréchet form here.
  exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 <|
    (hasDerivWithinAt_iff_hasFDerivWithinAt.1 (R.comp_hasDerivWithinAt hu)).congr
      (fun s hs ↦ heq (hR s hs)) (heq (hR t ht))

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

end TauCeti
