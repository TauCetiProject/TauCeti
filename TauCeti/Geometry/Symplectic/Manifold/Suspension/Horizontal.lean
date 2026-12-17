/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Basic

/-!
# Horizontal tangent planes and the vertical energy density of a symplectic suspension

Let `φ` be a diffeomorphism of a locally compact Hausdorff smooth manifold `M`, let
`Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` be its smooth mapping torus, with projection
`p : Y_φ → ℝ / ℤ`, vector field `T = ∂_t` and fiber form `σ_v` of a `φ`-invariant two-form `σ`, and
let `X_φ = (ℝ / ℤ)_s × Y_φ`. At each point of `X_φ` this file splits the tangent space as

`T X_φ = H ⊕ V`,

where the *horizontal plane* `H = span(∂_s, T)`
(`TauCeti.SmoothMappingTorus.suspensionHorizontalSubspace`) consists of the vectors whose mapping
torus component is a multiple of `T`, and the *vertical space* `V`
(`TauCeti.SmoothMappingTorus.suspensionVerticalSubspace`) is the pullback along the projection
`X_φ → Y_φ` of the vertical tangent space `ker dp` of the mapping torus. The vertical component
`ξ_V` of a tangent vector `ξ` is its image under Mathlib's projection
`Submodule.projection` onto `V` along `H`.

Write `ω_v` for the fiber form `σ_v` pulled back to `X_φ`. Since `ω_v` kills both `∂_s` and `T`,
it only sees vertical components: `ω_v(ξ, η) = ω_v(ξ_V, η_V)`. Now let `J` be a smooth almost
complex structure on `X_φ` of *block* form at a point: `J ∂_s = T` (hence `J T = -∂_s`) and `J`
preserves `V`. Then `J` preserves `H` too, and

`ω_v(ξ, J ξ) = ω_v(ξ_V, J ξ_V)`

(`TauCeti.SmoothMappingTorus.eval₂_mpullback_snd_fiberForm_apply_eq_projection`).
If moreover `ω_v` tames the restriction of `J` to `V`, this is nonnegative, and it vanishes exactly
when `ξ` is horizontal. For a smooth map `u` from an almost complex manifold `(C, j)` that is
pseudoholomorphic at `c`, the Cauchy–Riemann equation `du (j e) = J (du e)` turns this into the
pointwise identity for the vertical energy density

`(u^* ω_v)(e, j e) = ω_v((du e)_V, J (du e)_V) ≥ 0`,

with equality exactly when `du e` lies in the horizontal plane
(`TauCeti.SmoothMappingTorus.eval₂_mpullback_mpullback_snd_fiberForm_apply_eq_zero_iff`).
These pointwise statements are the local input to the classification of compact
pseudoholomorphic curves of zero `ω_v`-area in `X_φ` as tori `(ℝ / ℤ) × γ` over closed orbits `γ`
of the suspension flow. The block hypotheses are imposed only at the points used, and no
compatibility of `J` with the full symplectic form `Ω = ds ∧ dt + σ_v` is needed.

Every tangent vector splits as `ξ = v + a ∂_s + b T` with `v ∈ V`
(`TauCeti.SmoothMappingTorus.exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul`), and in
this splitting `Ω(ξ, η) = a d - c b + ω_v(v, w)` for `η = w + c ∂_s + d T`
(`TauCeti.SmoothMappingTorus.eval₂_suspensionForm_add_smul_add_smul`). For a block structure,
`J ξ = J v - b ∂_s + a T`, so `Ω(ξ, J ξ) = a² + b² + ω_v(v, J v)`. Hence when `ω_v` tames `J` on
`V`, the form `Ω` tames `J` at that point
(`TauCeti.SmoothMappingTorus.eval₂_suspensionForm_apply_pos`). Conversely, the block form is
automatic for `Ω`-invariant structures: if `J ∂_s = T` and `J` preserves `Ω`, then `J` preserves `V`
(`TauCeti.SmoothMappingTorus.apply_mem_suspensionVerticalSubspace`).

## Main definitions

* `TauCeti.SmoothMappingTorus.suspensionHorizontalSubspace φ q`: the plane `H = span(∂_s, T)`
  at `q`.
* `TauCeti.SmoothMappingTorus.suspensionVerticalSubspace φ q`: the vertical space `V`, the pullback
  of `ker dp`.

## Main results

* `TauCeti.SmoothMappingTorus.suspensionHorizontalSubspace_eq_span`: `H` is the span of `∂_s`
  and `T`.
* `TauCeti.SmoothMappingTorus.mfderiv_snd_comp_mem_span_of_mem_suspensionHorizontalSubspace`: if
  the tangent image `du e` of a map `u` into `X_φ` is horizontal, then the mapping torus component
  of `u` maps `e` into the line spanned by `T`.
* `TauCeti.SmoothMappingTorus.isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace`:
  `T X_φ = V ⊕ H`.
* `TauCeti.SmoothMappingTorus.symm_tangentSpaceProdEquiv_mem_suspensionVerticalSubspace_iff`,
  `TauCeti.SmoothMappingTorus.mem_suspensionVerticalSubspace_mk_iff`: in the coordinates
  `(s, t, x)`, the vertical vectors are those of the form `0 ∂_s + 0 ∂_t + v`.
* `TauCeti.SmoothMappingTorus.eval₂_mpullback_snd_fiberForm_projection_projection`: `ω_v` only sees
  vertical components.
* `TauCeti.SmoothMappingTorus.eval₂_mpullback_snd_fiberForm_mk`: in the coordinates `(s, t, x)`,
  `ω_v` pairs `a ∂_s + b ∂_t + v` with `a' ∂_s + b' ∂_t + v'` to `σ(v, v')`.
* `TauCeti.SmoothMappingTorus.apply_mem_suspensionHorizontalSubspace`: a block structure
  preserves `H`.
* `TauCeti.SmoothMappingTorus.eval₂_mpullback_snd_fiberForm_apply_eq_projection`:
  `ω_v(ξ, J ξ) = ω_v(ξ_V, J ξ_V)` for a block structure.
* `TauCeti.SmoothMappingTorus.eval₂_mpullback_snd_fiberForm_apply_nonneg`,
  `TauCeti.SmoothMappingTorus.eval₂_mpullback_snd_fiberForm_apply_eq_zero_iff`: under vertical
  tameness, `ω_v(ξ, J ξ) ≥ 0`, with equality exactly for horizontal `ξ`.
* `TauCeti.SmoothMappingTorus.exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul`,
  `TauCeti.SmoothMappingTorus.eval₂_suspensionForm_add_smul_add_smul`: the splitting
  `ξ = v + a ∂_s + b T` of a tangent vector, and `Ω` in this splitting.
* `TauCeti.SmoothMappingTorus.eval₂_suspensionForm_apply_pos`: under vertical tameness, `Ω` tames
  a block structure.
* `TauCeti.SmoothMappingTorus.apply_mem_suspensionVerticalSubspace`: an `Ω`-invariant structure
  with `J ∂_s = T` preserves `V`.
* `TauCeti.SmoothMappingTorus.eval₂_mpullback_mpullback_snd_fiberForm_apply_eq_projection`,
  `TauCeti.SmoothMappingTorus.eval₂_mpullback_mpullback_snd_fiberForm_apply_nonneg`,
  `TauCeti.SmoothMappingTorus.eval₂_mpullback_mpullback_snd_fiberForm_apply_eq_zero_iff`: the
  vertical energy density of a pseudoholomorphic map.
* `TauCeti.SmoothMappingTorus.mpullback_mpullback_snd_fiberForm_apply_basis_nonneg`: on a surface
  oriented so that the frames `(e, j e)` are positive, the top form `u^* ω_v` is nonnegative on
  positively oriented frames.
* `TauCeti.SmoothMappingTorus.mpullback_mpullback_snd_fiberForm_eq_zero`: `ω_v` pulls back to zero
  along a map whose tangent images are horizontal.

## References

* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354 (block almost complex structures on `ℝ × Y_φ` and the
  pointwise nonnegativity of `ω_φ` on their holomorphic curves).
* Eleny-Nicoleta Ionel and Thomas H. Parker, *Gromov invariants and symplectic maps*,
  Mathematische Annalen 314 (1999), 127–158 (pseudoholomorphic tori over periodic orbits in
  `S¹ × Y_φ`).
-/

public section

noncomputable section

open Function
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [LocallyCompactSpace M]
  (φ : M ≃ₘ⟮I, I⟯ M)

/-! ### The horizontal and vertical subspaces -/

/-- The horizontal plane `H = span(∂_s, T)` of `X_φ = (ℝ / ℤ)_s × Y_φ` at `q`: the tangent vectors
whose mapping torus component is a multiple of the vector field `T = ∂_t`. -/
def suspensionHorizontalSubspace (q : UnitAddCircle × SmoothMappingTorus φ) :
    Submodule ℝ (TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :=
  ((⊤ : Submodule ℝ (TangentSpace 𝓘(ℝ) q.1)).prod (ℝ ∙ timeVectorField φ q.2)).comap
    (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).toLinearEquiv.toLinearMap

/-- The vertical space `V` of `X_φ = (ℝ / ℤ)_s × Y_φ` at `q`: the pullback along the projection
`X_φ → Y_φ` of the vertical tangent space `ker dp` of the mapping torus, so the tangent vectors
with zero circle component and vertical mapping torus component. -/
def suspensionVerticalSubspace (q : UnitAddCircle × SmoothMappingTorus φ) :
    Submodule ℝ (TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :=
  ((⊥ : Submodule ℝ (TangentSpace 𝓘(ℝ) q.1)).prod
      (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) q.2).ker).comap
    (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).toLinearEquiv.toLinearMap

variable {φ} {q : UnitAddCircle × SmoothMappingTorus φ}
  {ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q}

/-- A tangent vector of `X_φ` is horizontal exactly when its mapping torus component is a multiple
of `T`. -/
@[simp]
theorem mem_suspensionHorizontalSubspace_iff :
    ξ ∈ suspensionHorizontalSubspace φ q ↔
      (Manifold.tangentSpaceProdEquiv q ξ).2 ∈ ℝ ∙ timeVectorField φ q.2 := by
  simp only [suspensionHorizontalSubspace, Submodule.mem_comap, Submodule.mem_prod,
    Submodule.mem_top, true_and, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv]

/-- A tangent vector of `X_φ` is vertical exactly when its circle component vanishes and its
mapping torus component is vertical. -/
@[simp]
theorem mem_suspensionVerticalSubspace_iff :
    ξ ∈ suspensionVerticalSubspace φ q ↔
      (Manifold.tangentSpaceProdEquiv q ξ).1 = 0 ∧
        mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (proj φ) q.2 (Manifold.tangentSpaceProdEquiv q ξ).2 = 0 := by
  simp only [suspensionVerticalSubspace, Submodule.mem_comap, Submodule.mem_prod, Submodule.mem_bot,
    LinearMap.mem_ker, LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearMap.coe_coe]

variable (φ q) in
/-- The vector `∂_s` of the circle factor is horizontal. -/
theorem symm_one_zero_mem_suspensionHorizontalSubspace :
    (Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) ∈ suspensionHorizontalSubspace φ q := by
  rw [mem_suspensionHorizontalSubspace_iff, ContinuousLinearEquiv.apply_symm_apply]
  exact Submodule.zero_mem _

variable (φ q) in
/-- The vector field `T` of the mapping torus factor is horizontal. -/
theorem symm_zero_timeVectorField_mem_suspensionHorizontalSubspace :
    (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2) ∈
      suspensionHorizontalSubspace φ q := by
  rw [mem_suspensionHorizontalSubspace_iff, ContinuousLinearEquiv.apply_symm_apply]
  exact Submodule.mem_span_singleton_self _

variable (φ q) in
/-- The horizontal plane is the span of `∂_s` and `T`. -/
theorem suspensionHorizontalSubspace_eq_span :
    suspensionHorizontalSubspace φ q = Submodule.span ℝ
      {(Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0),
        (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)} := by
  refine le_antisymm (fun ξ hξ ↦ Submodule.mem_span_pair.2 ?_) (Submodule.span_le.2 ?_)
  · set e := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (mem_suspensionHorizontalSubspace_iff.1 hξ)
    -- The circle tangent space `TangentSpace 𝓘(ℝ) q.1` is `ℝ` by definition, so the circle
    -- component of `ξ` is a real number `a`, the coefficient of `∂_s`.
    obtain ⟨a, ha⟩ : ∃ a : ℝ, (e ξ).1 = a := ⟨_, rfl⟩
    refine ⟨a, b, e.injective ?_⟩
    rw [map_add, map_smul, map_smul, e.apply_symm_apply, e.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, ha]
      -- In `ℝ`, the scalar action is multiplication.
      exact (show a * 1 + b * 0 = a by ring)
    · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
      exact hb
  · exact Set.insert_subset (symm_one_zero_mem_suspensionHorizontalSubspace φ q)
      (Set.singleton_subset_iff.2 (symm_zero_timeVectorField_mem_suspensionHorizontalSubspace φ q))

open Module in
/-- The horizontal space has dimension two at every point, independently of the dimension
of the fibre manifold. -/
@[simp]
theorem finrank_suspensionHorizontalSubspace [IsManifold I ∞ M] (φ : M ≃ₘ⟮I, I⟯ M)
    (q : UnitAddCircle × SmoothMappingTorus φ) :
    finrank ℝ (suspensionHorizontalSubspace φ q) = 2 := by
  let e := (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q).toLinearEquiv
  rw [suspensionHorizontalSubspace, (e.ofSubmodule' _).finrank_eq,
    (Submodule.prodEquiv _ _).finrank_eq]
  simp [finrank_span_singleton (timeVectorField_ne_zero φ q.2)]

section Differential

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {C : Type*} [TopologicalSpace C]
  [ChartedSpace H' C] {u : C → UnitAddCircle × SmoothMappingTorus φ}

/-- If the tangent image `du e` of a map `u` into `X_φ = (ℝ / ℤ) × Y_φ` lies in the horizontal
plane `span(∂_s, T)`, then the tangent image of `e` under the mapping torus component of `u` lies
in the line spanned by `T`. -/
theorem mfderiv_snd_comp_mem_span_of_mem_suspensionHorizontalSubspace {c : C}
    (hu : MDifferentiableAt I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c) {e : TangentSpace I' c}
    (hH : mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c e ∈ suspensionHorizontalSubspace φ (u c)) :
    mfderiv I' (𝓘(ℝ).prod I) (Prod.snd ∘ u) c e ∈ ℝ ∙ timeVectorField φ (u c).2 := by
  have h := mem_suspensionHorizontalSubspace_iff.1 hH
  rw [Manifold.tangentSpaceProdEquiv_apply] at h
  rwa [mfderiv_comp c mdifferentiableAt_snd hu, mfderiv_snd]

end Differential

variable [IsManifold I ∞ M]

/-- In the coordinates `(s, t, x)`, the tangent vector `a ∂_s + b ∂_t + v` of
`X_φ = (ℝ / ℤ) × Y_φ` at `(θ, [t, x])` is vertical exactly when `a` and `b` vanish. -/
theorem symm_tangentSpaceProdEquiv_mem_suspensionVerticalSubspace_iff (θ : UnitAddCircle) (t : ℝ)
    (x : M) (a b : ℝ) (v : TangentSpace I x) :
    (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) (θ, mk φ t x)).symm
        (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))) ∈
        suspensionVerticalSubspace φ (θ, mk φ t x) ↔
      a = 0 ∧ b = 0 := by
  rw [mem_suspensionVerticalSubspace_iff, ContinuousLinearEquiv.apply_symm_apply]
  -- The circle component is `a`, and `dp` sends the mapping torus component to `b`.
  dsimp only
  rw [mfderiv_proj_mfderiv_uncurry_mk]
  -- The circle tangent space `TangentSpace 𝓘(ℝ) θ` is `ℝ` by definition, so its zero is `0 : ℝ`.
  exact Iff.rfl

/-- At `(θ, [t, x])`, a tangent vector of `X_φ = (ℝ / ℤ) × Y_φ` is vertical exactly when, in the
coordinates `(s, t, x)`, it is `0 ∂_s + 0 ∂_t + v` for a tangent vector `v` of `M` at `x`. -/
theorem mem_suspensionVerticalSubspace_mk_iff {θ : UnitAddCircle} {t : ℝ} {x : M}
    {ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (θ, mk φ t x)} :
    ξ ∈ suspensionVerticalSubspace φ (θ, mk φ t x) ↔
      ∃ v : TangentSpace I x, ξ = (Manifold.tangentSpaceProdEquiv _).symm
        ((0 : ℝ), mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), v))) := by
  refine ⟨fun hξ ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸
    (symm_tangentSpaceProdEquiv_mem_suspensionVerticalSubspace_iff θ t x 0 0 v).2 ⟨rfl, rfl⟩⟩
  obtain ⟨a, b, v, rfl⟩ := exists_eq_symm_tangentSpaceProdEquiv θ t x ξ
  obtain ⟨rfl, rfl⟩ :=
    (symm_tangentSpaceProdEquiv_mem_suspensionVerticalSubspace_iff θ t x a b v).1 hξ
  exact ⟨v, rfl⟩

variable (φ q) in
/-- The tangent space of `X_φ` is the direct sum `V ⊕ H` of the vertical space and the horizontal
plane `span(∂_s, T)`. -/
theorem isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace :
    IsCompl (suspensionVerticalSubspace φ q) (suspensionHorizontalSubspace φ q) := by
  have hY := isCompl_span_timeVectorField_ker_mfderiv_proj φ q.2
  set e := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) q
  refine ⟨Submodule.disjoint_def.2 fun ξ hV hH ↦ ?_, codisjoint_iff.2 ?_⟩
  · rw [mem_suspensionVerticalSubspace_iff] at hV
    rw [mem_suspensionHorizontalSubspace_iff] at hH
    -- The mapping torus component lies in `ℝ T ⊓ ker dp = 0`.
    have h₂ : (e ξ).2 = 0 := Submodule.disjoint_def.1 hY.disjoint _ hH (LinearMap.mem_ker.2 hV.2)
    exact e.map_eq_zero_iff.1 (Prod.ext hV.1 h₂)
  · refine Submodule.eq_top_iff'.2 fun ξ ↦ ?_
    -- Split the mapping torus component as `w = c T + w_V`, and put `∂_s` in the horizontal part.
    obtain ⟨c, hc, w, hw, hcw⟩ :=
      Submodule.mem_sup.1 (hY.sup_eq_top.symm ▸ Submodule.mem_top : (e ξ).2 ∈ _)
    refine Submodule.mem_sup.2 ⟨e.symm (0, w), ?_, e.symm ((e ξ).1, c), ?_, ?_⟩
    · rw [mem_suspensionVerticalSubspace_iff, ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨rfl, hw⟩
    · rw [mem_suspensionHorizontalSubspace_iff, ContinuousLinearEquiv.apply_symm_apply]
      exact hc
    · rw [← map_add, e.symm_apply_eq]
      exact Prod.ext (zero_add _) ((add_comm _ _).trans hcw)

variable (q) in
/-- Every tangent vector of `X_φ` is a vertical vector plus a combination `a ∂_s + b T`. -/
theorem exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul
    (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    ∃ v ∈ suspensionVerticalSubspace φ q, ∃ a b : ℝ,
      ξ = v + a • (Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) +
        b • (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2) := by
  obtain ⟨v, hv, h, hh, rfl⟩ := Submodule.mem_sup.1
    ((isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ q).sup_eq_top ▸
      Submodule.mem_top : ξ ∈ _)
  rw [suspensionHorizontalSubspace_eq_span] at hh
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hh
  exact ⟨v, hv, a, b, by rw [add_assoc]⟩

/-! ### The pulled back fiber form and vertical components -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {σ : SmoothForm I M F 2}
  {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}

/-- The fiber form `σ_v`, pulled back to `X_φ`, vanishes when a horizontal vector fills its first
slot. -/
theorem eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_left
    (hξ : ξ ∈ suspensionHorizontalSubspace φ q) (η : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q ξ
      η = 0 := by
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (mem_suspensionHorizontalSubspace_iff.1 hξ)
  rw [SmoothForm.eval₂_mpullback_snd, ← hb, SmoothBundleForm.eval₂_smul_left,
    eval₂_fiberForm_timeVectorField_left, smul_zero]

/-- The fiber form `σ_v`, pulled back to `X_φ`, vanishes when a horizontal vector fills its second
slot. -/
theorem eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_right
    (η : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) (hξ : ξ ∈ suspensionHorizontalSubspace φ q) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q η
      ξ = 0 := by
  rw [SmoothBundleForm.eval₂_swap,
    eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_left hξ, neg_zero]

/-- The fiber form `σ_v`, pulled back to `X_φ`, only sees vertical components:
`ω_v(ξ, η) = ω_v(ξ_V, η_V)`. -/
theorem eval₂_mpullback_snd_fiberForm_projection_projection
    (ξ η : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q
        ((suspensionVerticalSubspace φ q).projection (suspensionHorizontalSubspace φ q)
          (isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ q) ξ)
        ((suspensionVerticalSubspace φ q).projection (suspensionHorizontalSubspace φ q)
          (isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ q) η) =
      SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q
        ξ η := by
  set hc := isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ q
  -- Split both vectors into their vertical and horizontal components.
  conv_rhs => rw [← Submodule.projection_add_projection_eq_self hc ξ,
    ← Submodule.projection_add_projection_eq_self hc η]
  have hH (ζ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
      (suspensionHorizontalSubspace φ q).projection (suspensionVerticalSubspace φ q) hc.symm ζ ∈
        suspensionHorizontalSubspace φ q :=
    Submodule.projection_apply_mem _ _
  rw [SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
    SmoothBundleForm.eval₂_add_right,
    eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_right _ (hH η),
    eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_left (hH ξ),
    eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_left (hH ξ)]
  simp

/-- In the coordinates `(s, t, x)` of `ℝ × ℝ × M`, the fiber form `σ_v` pulled back to `X_φ` is
`σ`: at `(θ, [t, x])` it pairs `a ∂_s + b ∂_t + v` with `a' ∂_s + b' ∂_t + v'` to `σ(v, v')`. -/
theorem eval₂_mpullback_snd_fiberForm_mk (θ : UnitAddCircle) (t : ℝ) (x : M) (a a' b b' : ℝ)
    (v v' : TangentSpace I x) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))
        (θ, mk φ t x)
        ((Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) _).symm
          (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))))
        ((Manifold.tangentSpaceProdEquiv _).symm
          (a', mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b', v')))) =
      SmoothBundleForm.eval₂ σ x v v' := by
  rw [SmoothForm.eval₂_mpullback_snd]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [eval₂_fiberForm_mfderiv_uncurry_mk]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

/-! ### Block almost complex structures -/

variable {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
  (UnitAddCircle × SmoothMappingTorus φ)}

/-- An almost complex structure with `J ∂_s = T` sends `T` to `-∂_s`. -/
theorem apply_symm_zero_timeVectorField
    (hS : J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) :
    J q ((Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) =
      -(Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) := by
  rw [← hS, SmoothAlmostComplexStructure.apply_apply]

/-- An almost complex structure with `J ∂_s = T` preserves the horizontal plane `span(∂_s, T)`. -/
theorem apply_mem_suspensionHorizontalSubspace
    (hS : J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hξ : ξ ∈ suspensionHorizontalSubspace φ q) : J q ξ ∈ suspensionHorizontalSubspace φ q := by
  rw [suspensionHorizontalSubspace_eq_span, Submodule.mem_span_pair] at hξ ⊢
  obtain ⟨a, b, rfl⟩ := hξ
  -- `J (a ∂_s + b T) = a T - b ∂_s`.
  have hJ : J q (a • (Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) +
      b • (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) =
      a • J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) +
        b • J q ((Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) := by
    -- `J q` is the underlying continuous linear endomorphism of the tangent space.
    rw [← map_smul (J.toEndomorphism q), ← map_smul (J.toEndomorphism q),
      ← map_add (J.toEndomorphism q)]
  rw [hJ, hS, apply_symm_zero_timeVectorField hS]
  exact ⟨-b, a, by rw [smul_neg, neg_smul, add_comm]⟩

/-- For an almost complex structure of block form at `q`, with `J ∂_s = T` and `J V ⊆ V`, the
fiber form `σ_v` pulled back to `X_φ` evaluates on `ξ` and `J ξ` through the vertical component:
`ω_v(ξ, J ξ) = ω_v(ξ_V, J ξ_V)`. -/
theorem eval₂_mpullback_snd_fiberForm_apply_eq_projection
    (hS : J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hV : ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
    (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q ξ
        (J q ξ) =
      SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q
        ((suspensionVerticalSubspace φ q).projection (suspensionHorizontalSubspace φ q)
          (isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ q) ξ)
        (J q ((suspensionVerticalSubspace φ q).projection (suspensionHorizontalSubspace φ q)
          (isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ q) ξ)) := by
  set hc := isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ q
  set v := (suspensionVerticalSubspace φ q).projection (suspensionHorizontalSubspace φ q) hc ξ
  set h := (suspensionHorizontalSubspace φ q).projection (suspensionVerticalSubspace φ q) hc.symm ξ
  have hv : v ∈ suspensionVerticalSubspace φ q := Submodule.projection_apply_mem _ _
  have hh : h ∈ suspensionHorizontalSubspace φ q := Submodule.projection_apply_mem _ _
  -- Write `ξ = v + h`; then `J ξ = J v + J h` with `J v` vertical and `J h` horizontal.
  have hξ : ξ = v + h := (Submodule.projection_add_projection_eq_self hc ξ).symm
  have hJ : J q ξ = J q v + J q h := by
    rw [hξ]
    -- `J q` is the underlying continuous linear endomorphism of the tangent space.
    exact map_add (J.toEndomorphism q) v h
  have hJv : (suspensionVerticalSubspace φ q).projection (suspensionHorizontalSubspace φ q) hc
      (J q v) = J q v :=
    Submodule.projection_apply_of_mem_left hc (hV v hv)
  have hJh : (suspensionVerticalSubspace φ q).projection (suspensionHorizontalSubspace φ q) hc
      (J q h) = 0 :=
    (Submodule.projection_apply_eq_zero_iff hc).2 (apply_mem_suspensionHorizontalSubspace hS hh)
  rw [← eval₂_mpullback_snd_fiberForm_projection_projection ξ (J q ξ), hJ, map_add, hJv, hJh,
    add_zero]

/-- For an almost complex structure of block form at `q` whose restriction to the vertical space is
tamed by `ω_v`, the fiber form `σ_v` pulled back to `X_φ` is nonnegative on `ξ` and `J ξ`. -/
theorem eval₂_mpullback_snd_fiberForm_apply_nonneg {σ : SmoothTwoForm I M}
    {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
    (hS : J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hV : ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
    (htame : ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) q v (J q v))
    (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    0 ≤ SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q ξ
      (J q ξ) := by
  rw [eval₂_mpullback_snd_fiberForm_apply_eq_projection hS hV]
  set v := (suspensionVerticalSubspace φ q).projection (suspensionHorizontalSubspace φ q)
    (isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ q) ξ
  rcases eq_or_ne v 0 with hv | hv
  · rw [hv,
      eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_left (Submodule.zero_mem _)]
  · exact (htame v (Submodule.projection_apply_mem _ _) hv).le

/-- For an almost complex structure of block form at `q` whose restriction to the vertical space is
tamed by `ω_v`, the value `ω_v(ξ, J ξ)` vanishes exactly when `ξ` lies in the horizontal plane
`span(∂_s, T)`. -/
theorem eval₂_mpullback_snd_fiberForm_apply_eq_zero_iff {σ : SmoothTwoForm I M}
    {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
    (hS : J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hV : ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
    (htame : ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) q v (J q v))
    (ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q ξ
        (J q ξ) = 0 ↔ ξ ∈ suspensionHorizontalSubspace φ q := by
  set hc := isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ q
  rw [eval₂_mpullback_snd_fiberForm_apply_eq_projection hS hV,
    ← Submodule.projection_apply_eq_zero_iff hc]
  set v := (suspensionVerticalSubspace φ q).projection (suspensionHorizontalSubspace φ q) hc ξ
  refine ⟨fun h ↦ ?_, fun hv ↦ ?_⟩
  · by_contra hv
    exact (htame v (Submodule.projection_apply_mem _ _) hv).ne' h
  · rw [hv,
      eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_left (Submodule.zero_mem _)]

/-! ### The suspension form in the splitting `V ⊕ H` -/

variable (q) in
/-- In the splitting `ξ = v + a ∂_s + b T`, `η = w + c ∂_s + d T` with `v` and `w` vertical, the
suspension form is `Ω(ξ, η) = a d - c b + ω_v(v, w)`. -/
theorem eval₂_suspensionForm_add_smul_add_smul {σ : SmoothTwoForm I M}
    {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ} {v w : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q}
    (hv : v ∈ suspensionVerticalSubspace φ q) (hw : w ∈ suspensionVerticalSubspace φ q)
    (a b c d : ℝ) :
    SmoothBundleForm.eval₂ (suspensionForm φ σ hσ) q
        (v + a • (Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) +
          b • (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
        (w + c • (Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) +
          d • (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) =
      a * d - c * b + SmoothBundleForm.eval₂
        (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q v w := by
  -- The horizontal parts lie in the horizontal plane `H`, which `ω_v` kills.
  have hH (a b : ℝ) : a • (Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) +
      b • (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2) ∈
        suspensionHorizontalSubspace φ q :=
    add_mem (Submodule.smul_mem _ _ (symm_one_zero_mem_suspensionHorizontalSubspace φ q))
      (Submodule.smul_mem _ _ (symm_zero_timeVectorField_mem_suspensionHorizontalSubspace φ q))
  have hω : SmoothBundleForm.eval₂
      (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q
      (v + a • (Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) +
        b • (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
      (w + c • (Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0) +
        d • (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2)) =
      SmoothBundleForm.eval₂
        (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) q v w := by
    rw [add_assoc v, add_assoc w, SmoothBundleForm.eval₂_add_left,
      eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_left (hH a b), add_zero,
      SmoothBundleForm.eval₂_add_right,
      eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_right _ (hH c d), add_zero]
  -- `Ω = ds ∧ dt + ω_v`, where `ds` and `dt` read off the coefficients of `∂_s` and `T`.
  rw [← hω, eval₂_suspensionForm, SmoothForm.eval₂_mpullback_snd, add_left_inj]
  obtain ⟨hv₁, hv₂⟩ := mem_suspensionVerticalSubspace_iff.1 hv
  obtain ⟨hw₁, hw₂⟩ := mem_suspensionVerticalSubspace_iff.1 hw
  have hT := mfderiv_proj_timeVectorField φ q.2
  -- The tangent lines `TangentSpace 𝓘(ℝ) y` of the circle are `ℝ`, where scalar multiplication
  -- is multiplication.
  have hmul : ∀ (y : UnitAddCircle) (c x : ℝ), c • (show TangentSpace 𝓘(ℝ) y from x) = c * x :=
    fun _ _ _ ↦ rfl
  simp only [AddCircle.timeForm_apply, timeForm_apply, Matrix.cons_val_zero, map_add, map_smul,
    ContinuousLinearEquiv.apply_symm_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_zero, hv₁, hv₂, hw₁, hw₂, hT, hmul, map_zero]
  -- The remaining arithmetic takes place in the tangent lines of the circle, which are `ℝ`.
  exact (by ring : ((0 : ℝ) + a * 1 + b * 0) * (0 + 0 + d * 1) -
    (0 + c * 1 + d * 0) * (0 + 0 + b * 1) = a * d - c * b)

/-- **`Ω` tames an almost complex structure of block form.** If at `q` the almost complex
structure `J` has block form (`J ∂_s = T` and `J` preserves the vertical space `V`) and its
restriction to `V` is tamed by `ω_v`, then `Ω(ξ, J ξ) > 0` for every nonzero tangent vector `ξ`
at `q`: writing `ξ = v + a ∂_s + b T`, `Ω(ξ, J ξ) = a² + b² + ω_v(v, J v)`. -/
theorem eval₂_suspensionForm_apply_pos {σ : SmoothTwoForm I M}
    {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
    (hS : J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hV : ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
    (htame : ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) q v (J q v))
    {ξ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q} (hξ : ξ ≠ 0) :
    0 < SmoothBundleForm.eval₂ (suspensionForm φ σ hσ) q ξ (J q ξ) := by
  obtain ⟨v, hv, a, b, rfl⟩ := exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul q ξ
  -- `J q` is the underlying continuous linear endomorphism of the tangent space.
  have hadd : ∀ x y : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q, J q (x + y) = J q x + J q y :=
    fun x y ↦ map_add (J.toEndomorphism q) x y
  have hsmul : ∀ (c : ℝ) (x : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q),
      J q (c • x) = c • J q x :=
    fun c x ↦ map_smul (J.toEndomorphism q) c x
  rw [hadd, hadd, hsmul, hsmul, hS, apply_symm_zero_timeVectorField hS, smul_neg, ← neg_smul,
    add_assoc (J q v), add_comm (a • _), ← add_assoc,
    eval₂_suspensionForm_add_smul_add_smul q hv (hV v hv)]
  rcases eq_or_ne v 0 with rfl | hv0
  · -- A nonzero horizontal vector `a ∂_s + b T` has `a² + b² > 0`.
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! hab
      rw [hab.1, hab.2, zero_smul, zero_smul, add_zero, add_zero] at hξ
      exact hξ rfl
    rw [SmoothBundleForm.eval₂_zero_left]
    rcases hab with ha | hb
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
  · -- A nonzero vertical component: `ω_v` tames `J` on `V`.
    nlinarith [htame v hv hv0, sq_nonneg a, sq_nonneg b]

/-- **An `Ω`-invariant structure with `J ∂_s = T` preserves `V`.** If at `q` the almost complex
structure `J` sends `∂_s` to `T` and preserves `Ω = ds ∧ dt + σ_v`, then it preserves the vertical
space `V`: writing `J v = w + c ∂_s + d T`, invariance gives `c = Ω(J v, J ∂_s) = Ω(v, ∂_s) = 0`
and `d = Ω(J v, J T) = Ω(v, T) = 0`. -/
theorem apply_mem_suspensionVerticalSubspace {σ : SmoothTwoForm I M}
    {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
    (hS : J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
    (hinv : ∀ ξ η : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q,
      SmoothBundleForm.eval₂ (suspensionForm φ σ hσ) q (J q ξ) (J q η) =
        SmoothBundleForm.eval₂ (suspensionForm φ σ hσ) q ξ η)
    {v : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) q} (hv : v ∈ suspensionVerticalSubspace φ q) :
    J q v ∈ suspensionVerticalSubspace φ q := by
  obtain ⟨w, hw, c, d, hJv⟩ := exists_mem_suspensionVerticalSubspace_eq_add_smul_add_smul q (J q v)
  have h0 := (suspensionVerticalSubspace φ q).zero_mem
  -- Pair `J v` with `J ∂_s = T` and with `J T = -∂_s`, and `v` with `∂_s` and with `T`.
  have hc := hinv v ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0))
  have hd := hinv v ((Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
  rw [hS, hJv] at hc
  rw [apply_symm_zero_timeVectorField hS, hJv] at hd
  have hcT := eval₂_suspensionForm_add_smul_add_smul (hσ := hσ) q hw h0 c d 0 1
  have hdS := eval₂_suspensionForm_add_smul_add_smul (hσ := hσ) q hw h0 c d (-1) 0
  have hvS := eval₂_suspensionForm_add_smul_add_smul (hσ := hσ) q hv h0 0 0 1 0
  have hvT := eval₂_suspensionForm_add_smul_add_smul (hσ := hσ) q hv h0 0 0 0 1
  simp only [zero_smul, one_smul, neg_smul, add_zero, zero_add, SmoothBundleForm.eval₂_zero_right,
    mul_zero, zero_mul, mul_one, sub_zero, zero_sub, neg_mul, one_mul, neg_neg] at hcT hdS hvS hvT
  rw [hcT, hvS] at hc
  rw [hdS, hvT] at hd
  rw [hJv, hc, hd, zero_smul, zero_smul, add_zero, add_zero]
  exact hw

/-! ### The vertical energy density of a pseudoholomorphic map -/

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {C : Type*} [TopologicalSpace C]
  [ChartedSpace H' C] [IsManifold I' ∞ C] {j : SmoothAlmostComplexStructure I' C}
  {u : C → UnitAddCircle × SmoothMappingTorus φ} {c : C}

/-- For a smooth map `u` that is pseudoholomorphic at `c`, into `X_φ` with an almost complex
structure of block form at `u c`, the pullback of `ω_v` evaluates on `e` and `j e` through the
vertical component of `du e`: `(u^* ω_v)(e, j e) = ω_v((du e)_V, J (du e)_V)`. -/
theorem eval₂_mpullback_mpullback_snd_fiberForm_apply_eq_projection
    (hhol : IsPseudoholomorphicAt j J u c)
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u)
    (hS : J (u c) ((Manifold.tangentSpaceProdEquiv (u c)).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv (u c)).symm ((0 : ℝ), timeVectorField φ (u c).2))
    (hV : ∀ v ∈ suspensionVerticalSubspace φ (u c), J (u c) v ∈ suspensionVerticalSubspace φ (u c))
    (e : TangentSpace I' c) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback u hu
        (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))) c e (j c e) =
      SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))
        (u c)
        ((suspensionVerticalSubspace φ (u c)).projection (suspensionHorizontalSubspace φ (u c))
          (isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ (u c))
          (mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c e))
        (J (u c) ((suspensionVerticalSubspace φ (u c)).projection
          (suspensionHorizontalSubspace φ (u c))
          (isCompl_suspensionVerticalSubspace_suspensionHorizontalSubspace φ (u c))
          (mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c e))) := by
  rw [SmoothForm.eval₂_mpullback, hhol.mfderiv_apply_commute,
    eval₂_mpullback_snd_fiberForm_apply_eq_projection hS hV]

/-- For a smooth map `u` that is pseudoholomorphic at `c`, into `X_φ` with an almost complex
structure of block form at `u c` whose vertical restriction is tamed by `ω_v`, the vertical energy
density `(u^* ω_v)(e, j e)` is nonnegative. -/
theorem eval₂_mpullback_mpullback_snd_fiberForm_apply_nonneg {σ : SmoothTwoForm I M}
    {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
    (hhol : IsPseudoholomorphicAt j J u c) (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u)
    (hS : J (u c) ((Manifold.tangentSpaceProdEquiv (u c)).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv (u c)).symm ((0 : ℝ), timeVectorField φ (u c).2))
    (hV : ∀ v ∈ suspensionVerticalSubspace φ (u c), J (u c) v ∈ suspensionVerticalSubspace φ (u c))
    (htame : ∀ v ∈ suspensionVerticalSubspace φ (u c), v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) (u c) v (J (u c) v))
    (e : TangentSpace I' c) :
    0 ≤ SmoothBundleForm.eval₂ (SmoothForm.mpullback u hu
      (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))) c e (j c e) := by
  rw [SmoothForm.eval₂_mpullback, hhol.mfderiv_apply_commute]
  exact eval₂_mpullback_snd_fiberForm_apply_nonneg hS hV htame _

/-- For a smooth map `u` that is pseudoholomorphic at `c`, into `X_φ` with an almost complex
structure of block form at `u c` whose vertical restriction is tamed by `ω_v`, the vertical energy
density `(u^* ω_v)(e, j e)` vanishes exactly when `du e` lies in the horizontal plane
`span(∂_s, T)`. -/
theorem eval₂_mpullback_mpullback_snd_fiberForm_apply_eq_zero_iff {σ : SmoothTwoForm I M}
    {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
    (hhol : IsPseudoholomorphicAt j J u c) (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u)
    (hS : J (u c) ((Manifold.tangentSpaceProdEquiv (u c)).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv (u c)).symm ((0 : ℝ), timeVectorField φ (u c).2))
    (hV : ∀ v ∈ suspensionVerticalSubspace φ (u c), J (u c) v ∈ suspensionVerticalSubspace φ (u c))
    (htame : ∀ v ∈ suspensionVerticalSubspace φ (u c), v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) (u c) v (J (u c) v))
    (e : TangentSpace I' c) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback u hu
        (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))) c e (j c e) = 0 ↔
      mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c e ∈ suspensionHorizontalSubspace φ (u c) := by
  rw [SmoothForm.eval₂_mpullback, hhol.mfderiv_apply_commute]
  exact eval₂_mpullback_snd_fiberForm_apply_eq_zero_iff hS hV htame _

/-- The fiber form `σ_v`, pulled back to `X_φ`, pulls back to zero along a smooth map whose tangent
images all lie in the horizontal plane `span(∂_s, T)`. -/
theorem mpullback_mpullback_snd_fiberForm_eq_zero
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u)
    (hH : ∀ c (e : TangentSpace I' c),
      mfderiv I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) u c e ∈ suspensionHorizontalSubspace φ (u c)) :
    SmoothForm.mpullback u hu (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) =
      0 := by
  refine SmoothBundleForm.ext_eval₂ fun c e e' ↦ ?_
  rw [SmoothForm.eval₂_mpullback,
    eval₂_mpullback_snd_fiberForm_of_mem_suspensionHorizontalSubspace_left (hH c e)]
  simp

open Module in
/-- Let `u` be a smooth map from a surface `C`, oriented so that the frames `(e, j e)` are positive,
that is pseudoholomorphic at `c`, into `X_φ` with an almost complex structure of block form at `u c`
whose vertical restriction is tamed by `ω_v`. Then the top form `u^* ω_v` is nonnegative on every
positively oriented frame of the tangent plane at `c`. -/
theorem mpullback_mpullback_snd_fiberForm_apply_basis_nonneg [FiniteDimensional ℝ E']
    {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
    {o : Manifold.Orientation I' C (Fin 2)}
    (hu : ContMDiff I' (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ u)
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I' c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hhol : IsPseudoholomorphicAt j J u c)
    (hS : J (u c) ((Manifold.tangentSpaceProdEquiv (u c)).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv (u c)).symm ((0 : ℝ), timeVectorField φ (u c).2))
    (hV : ∀ v ∈ suspensionVerticalSubspace φ (u c), J (u c) v ∈ suspensionVerticalSubspace φ (u c))
    (htame : ∀ v ∈ suspensionVerticalSubspace φ (u c), v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm φ σ hσ)) (u c) v (J (u c) v))
    (b : Basis (Fin 2) ℝ (TangentSpace I' c)) (hb : b.orientation = o.orientationAt c) :
    0 ≤ (SmoothForm.mpullback u hu
      (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))).val c b :=
  j.apply_basis_nonneg_of_forall_nonneg (ho c) (fun e ↦ by
    rw [← SmoothBundleForm.eval₂_apply]
    exact eval₂_mpullback_mpullback_snd_fiberForm_apply_nonneg hhol hu hS hV htame e) b hb

end SmoothMappingTorus

end TauCeti
