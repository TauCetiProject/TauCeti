/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.MFDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Linear vector fields on projective space

An endomorphism `A` of `𝕜ⁿ⁺¹` defines a vector field on the projective space `ℙⁿ` of lines of
`𝕜ⁿ⁺¹`: at `[v]` it is the velocity at `t = 0` of the curve `t ↦ [v + t A v]`, the derivative at `v`
of the projection `w ↦ [w]` along `A v` (`Projectivization.linearVectorField`). It depends only on
the line `[v]`, because the projection is invariant under scaling, and it is `C^r` for every `r`;
for `𝕜 = ℂ` it is holomorphic (`Projectivization.contMDiff_linearVectorField`).

Since some endomorphism sends a given `v ≠ 0` to any given vector, and the derivative of the
projection is onto, the values of the linear vector fields at every point are all the tangent
vectors there (`Projectivization.exists_linearVectorField_eq`). So the tangent bundle of projective
space is globally generated (`Projectivization.evalLinearMap_tangentSpace_surjective`), a property
which, for holomorphic vector fields, is special among complex manifolds and is inherited by the
pullback of the tangent bundle along every holomorphic map.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley (1978), Chapter 3.3 (the
  Euler sequence of projective space).
-/

public section

open Bundle Filter Function TauCeti
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

noncomputable section

namespace Projectivization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}

/-- The derivative at `v` of the projection `w ↦ [w]` along `A v`, for a linear map `A`, depends
only on the line `[v]`. -/
private theorem mfderivMk_rep_apply (A : (Fin (n + 1) → 𝕜) →L[𝕜] Fin (n + 1) → 𝕜)
    {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0) :
    mfderivMk (mk 𝕜 v hv).rep (A (mk 𝕜 v hv).rep) = mfderivMk v (A v) := by
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep 𝕜 v hv
  rw [← hc, Units.smul_def, map_smul, mfderivMk_smul_smul hv c.ne_zero]

open scoped Classical in
/-- **Vector fields along a map given in homogeneous coordinates.** Let `f` be a map to projective
space given near `x` by homogeneous coordinates `F`, `C^r` at `x`, and let `G` be a map to `𝕜ⁿ⁺¹`
that is `C^r` at `x`. The vector field along `f` which at `y` is the derivative at `F y` of the
projection `w ↦ [w]` along `G y` is `C^r` at `x`. -/
theorem contMDiffAt_totalSpaceMk_mfderivMk_of_eventually_eq_mk {M E H : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℙ 𝕜 (Fin (n + 1) → 𝕜)} {F G : M → Fin (n + 1) → 𝕜} {x : M} {r : ℕ∞ω}
    (hF : ContMDiffAt I 𝓘(𝕜, Fin (n + 1) → 𝕜) r F x)
    (hG : ContMDiffAt I 𝓘(𝕜, Fin (n + 1) → 𝕜) r G x)
    (hf : ∀ᶠ y in 𝓝 x, ∃ hy : F y ≠ 0, f y = mk 𝕜 (F y) hy) :
    ContMDiffAt I (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, Fin n → 𝕜)) r
      (fun y ↦ TotalSpace.mk' (Fin n → 𝕜) (E := TangentSpace 𝓘(𝕜, Fin n → 𝕜)) (f y)
        (mfderivMk (F y) (G y))) x := by
  -- Near `F x` the projection, with any value at `0`, is a `C^(r + 1)` map `g`, and the vector
  -- field is its tangent map along `y ↦ (F y, G y)`.
  set g : (Fin (n + 1) → 𝕜) → ℙ 𝕜 (Fin (n + 1) → 𝕜) :=
    fun w ↦ if hw : w = 0 then mk 𝕜 (Pi.single 0 1) (by simp) else mk 𝕜 w hw
  obtain ⟨hx, -⟩ := hf.self_of_nhds
  have hg : ContMDiffAt 𝓘(𝕜, Fin (n + 1) → 𝕜) 𝓘(𝕜, Fin n → 𝕜) (r + 1) g (F x) :=
    contMDiffAt_of_eventually_eq_mk contMDiffAt_id (by
      filter_upwards [isOpen_ne.mem_nhds hx] with w hw
      exact ⟨hw, by simp [g, hw]⟩)
  have hs := contMDiffAt_tangentBundle_mk_modelSpace hF hG
  refine (hg.mfderiv_apply_sectionAlong hs le_rfl).congr_of_eventuallyEq ?_
  filter_upwards [hf] with y ⟨hy, hfy⟩
  have hgy : f y = g (F y) := by simp [g, hy, hfy]
  rw [hgy]
  -- `mfderivMk (F y)` is by definition the derivative of `g` at `F y`.
  exact congrArg (fun L : (Fin (n + 1) → 𝕜) →L[𝕜] Fin n → 𝕜 ↦ TotalSpace.mk' (Fin n → 𝕜)
    (E := TangentSpace 𝓘(𝕜, Fin n → 𝕜)) (g (F y)) (L (G y))) (hasMFDerivAt_mk hy).mfderiv.symm

/-- The **linear vector field** on projective space of an endomorphism `A` of `𝕜ⁿ⁺¹`: at `[v]` it is
the derivative at `v` of the projection `w ↦ [w]` along `A v`
(`Projectivization.linearVectorField_mk`). It is defined with the representative
`Projectivization.rep` of the line, and does not depend on this choice. -/
def linearVectorField (A : (Fin (n + 1) → 𝕜) →L[𝕜] Fin (n + 1) → 𝕜)
    (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) : TangentSpace 𝓘(𝕜, Fin n → 𝕜) x :=
  mfderivMk x.rep (A x.rep)

/-- At `[v]`, for any `v ≠ 0`, the linear vector field of `A` is the derivative at `v` of the
projection `w ↦ [w]` along `A v`. -/
@[simp]
theorem linearVectorField_mk (A : (Fin (n + 1) → 𝕜) →L[𝕜] Fin (n + 1) → 𝕜)
    {v : Fin (n + 1) → 𝕜} (hv : v ≠ 0) :
    linearVectorField A (mk 𝕜 v hv) = mfderivMk v (A v) :=
  mfderivMk_rep_apply A hv

/-- The linear vector field of a sum of endomorphisms is the sum of their linear vector fields. -/
theorem linearVectorField_add (A B : (Fin (n + 1) → 𝕜) →L[𝕜] Fin (n + 1) → 𝕜) :
    linearVectorField (A + B) = linearVectorField A + linearVectorField B :=
  funext fun x ↦ map_add (mfderivMk x.rep) (A x.rep) (B x.rep)

/-- The linear vector field of a multiple of an endomorphism is the multiple of its linear vector
field. -/
theorem linearVectorField_smul (c : 𝕜) (A : (Fin (n + 1) → 𝕜) →L[𝕜] Fin (n + 1) → 𝕜) :
    linearVectorField (c • A) = c • linearVectorField A :=
  funext fun x ↦ map_smul (mfderivMk x.rep) c (A x.rep)

/-- The identity of `𝕜ⁿ⁺¹` acts trivially on lines, so its linear vector field vanishes. -/
@[simp]
theorem linearVectorField_id :
    linearVectorField (ContinuousLinearMap.id 𝕜 (Fin (n + 1) → 𝕜)) = 0 :=
  funext fun x ↦ mfderivMk_self x.rep

/-- Linear vector fields on projective space are `C^r` for every `r`. For `r = ω` they are analytic,
hence holomorphic when `𝕜 = ℂ`. -/
theorem contMDiff_linearVectorField (A : (Fin (n + 1) → 𝕜) →L[𝕜] Fin (n + 1) → 𝕜) (r : ℕ∞ω) :
    ContMDiff 𝓘(𝕜, Fin n → 𝕜) (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, Fin n → 𝕜)) r
      (fun x : ℙ 𝕜 (Fin (n + 1) → 𝕜) ↦ TotalSpace.mk' (Fin n → 𝕜)
        (E := TangentSpace 𝓘(𝕜, Fin n → 𝕜)) x (linearVectorField A x)) := by
  intro x
  obtain ⟨F, hF, hFx⟩ := exists_contMDiffAt_eventually_eq_mk
    (contMDiffAt_id (I := 𝓘(𝕜, Fin n → 𝕜)) (x := x) (n := r))
  refine (contMDiffAt_totalSpaceMk_mfderivMk_of_eventually_eq_mk hF
    (A.contMDiff.contMDiffAt.comp x hF) hFx).congr_of_eventuallyEq ?_
  filter_upwards [hFx] with y ⟨hy, hyF⟩
  -- Read the values as pairs of a point and a vector of the model fibre `𝕜ⁿ`.
  have key {z : ℙ 𝕜 (Fin (n + 1) → 𝕜)} (hz : z = mk 𝕜 (F y) hy) :
      (linearVectorField A z : Fin n → 𝕜) = mfderivMk (F y) (A (F y)) := by
    subst hz
    exact linearVectorField_mk A hy
  exact congrArg (TotalSpace.mk' (Fin n → 𝕜) (E := TangentSpace 𝓘(𝕜, Fin n → 𝕜)) y) (key hyF)

/-- **Linear vector fields span the tangent spaces of projective space.** Every tangent vector of
projective space is the value of a linear vector field. -/
theorem exists_linearVectorField_eq (x : ℙ 𝕜 (Fin (n + 1) → 𝕜))
    (w : TangentSpace 𝓘(𝕜, Fin n → 𝕜) x) :
    ∃ A : (Fin (n + 1) → 𝕜) →L[𝕜] Fin (n + 1) → 𝕜, linearVectorField A x = w := by
  induction x using Projectivization.ind with | h v hv
  obtain ⟨u, hu⟩ := surjective_mfderivMk hv w
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  -- The endomorphism `z ↦ (z i / v i) • u` sends `v` to `u`.
  refine ⟨((v i)⁻¹ • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ ↦ 𝕜) i).smulRight u, ?_⟩
  rw [linearVectorField_mk, ← hu]
  congr 1
  simp [inv_mul_cancel₀ hi]

/-- **The tangent bundle of projective space is globally generated.** At every point, the global
`C^r` vector fields on projective space take every value, for every `r`. For `𝕜 = ℂ` and `r = ω`
these are the holomorphic vector fields. -/
theorem evalLinearMap_tangentSpace_surjective (r : ℕ∞ω) (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    Surjective (ContMDiffSection.evalLinearMap 𝓘(𝕜, Fin n → 𝕜) (Fin n → 𝕜) r
      (TangentSpace 𝓘(𝕜, Fin n → 𝕜) : ℙ 𝕜 (Fin (n + 1) → 𝕜) → Type _) x) := fun w ↦ by
  obtain ⟨A, hA⟩ := exists_linearVectorField_eq x w
  exact ⟨⟨linearVectorField A, contMDiff_linearVectorField A r⟩,
    (ContMDiffSection.evalLinearMap_apply _ _).trans hA⟩

end Projectivization
