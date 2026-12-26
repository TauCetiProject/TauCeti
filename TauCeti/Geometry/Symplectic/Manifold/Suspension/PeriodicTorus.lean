/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.AddCircle
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.AlmostComplex
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Periodic tori in symplectic suspensions

A periodic point `x` of a diffeomorphism `φ`, with positive period `d`, determines the torus
`(s, t) ↦ (s, [t, x])` in `(ℝ / ℤ) × Y_φ`; it is the orbit torus
`TauCeti.SmoothMappingTorus.orbitTorus` of the closed orbit through `x`
(`TauCeti.SmoothMappingTorus.periodicTorus_eq_orbitTorus`). For a `C^n` diffeomorphism with
`1 ≤ n` of a finite-dimensional boundaryless fiber manifold it is a `C^n` immersion, and is an
embedding exactly when `d` is the least period of `x`. Its image is the product of the independent
time circle with the closed suspension orbit, so changing the starting point along the
periodic orbit does not change this image.

The pullback of `Ω = ds ∧ dt + σ_v` is `ds ∧ dt`, while the pullback of the fiber form is zero.
These identities hold for every invariant two-form `σ`; neither its nondegeneracy nor
compactness of the fiber manifold is needed. The area integral over the fundamental
parameter rectangle `[0, 1] × [0, d]` is `d`, with the order `ds ∧ dt` fixing the sign. As an
integral of a top form over the parameter torus, oriented by the positive orientations of its two
circles with the `s`-direction first, the `Ω`-area of the periodic torus is `d` and its
`σ_v`-area is zero.

Give the parameter torus `(ℝ / ℤ) × (ℝ / dℤ)` its standard almost complex structure
`TauCeti.SmoothAlmostComplexStructure.addCircleProd 1 d`, which sends `∂_s` to `∂_t`. The
differential of the periodic torus sends `∂_s` to `∂_s` and `∂_t` to the suspension vector field
`T`, so the periodic torus is pseudoholomorphic for an almost complex structure `J` on
`(ℝ / ℤ) × Y_φ` exactly when `J ∂_s = T` along it. In particular it is pseudoholomorphic for every
block structure descended from a periodic family of vertical structures satisfying the seam
identity (`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`); no `φ`-invariant
almost complex structure on the fiber is needed.

## Main results

* `TauCeti.SmoothMappingTorus.isSmoothEmbedding_periodicTorus_iff`: the periodic torus is a smooth
  embedding exactly when `d` is the least period.
* `TauCeti.SmoothMappingTorus.mpullback_periodicTorus_suspensionForm`,
  `TauCeti.SmoothMappingTorus.mpullback_periodicTorus_fiberForm`: it pulls `Ω` back to `ds ∧ dt`
  and the fiber form back to zero.
* `TauCeti.SmoothMappingTorus.integralTopForm_mpullback_periodicTorus_suspensionForm`,
  `TauCeti.SmoothMappingTorus.integralTopForm_mpullback_periodicTorus_fiberForm`: its `Ω`-area
  is `d` and its `σ_v`-area is zero.
* `TauCeti.SmoothMappingTorus.isPseudoholomorphic_periodicTorus_iff`: it is pseudoholomorphic
  exactly when `J ∂_s = T` at every point of its image.
* `TauCeti.SmoothMappingTorus.isPseudoholomorphicAt_addCircleProd_of_orbitTorus_comp_eq`: a
  differentiable factor through the orbit torus of a pseudoholomorphic map is pseudoholomorphic.
* `TauCeti.SmoothMappingTorus.isPseudoholomorphic_periodicTorus_suspensionAlmostComplexStructure`:
  it is pseudoholomorphic for the descended block structures.

## References

* E. Ionel and T. Parker, *Gromov invariants and symplectic maps*, Mathematische Annalen
  314 (1999), 127–158 (tori associated to periodic orbits).
* M. Hutchings and M. Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (the suspension form and closed orbits).
-/

public noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold

namespace TauCeti.SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  (φ : M ≃ₘ^n⟮I, I⟯ M) {d : ℕ} {x : M}

/-- The torus over a periodic suspension orbit, parametrized by the independent unit circle
and the orbit's period circle. A nonminimal period traverses the same image several times. -/
def periodicTorus (hx : IsPeriodicPt φ d x) :
    UnitAddCircle × AddCircle (d : ℝ) → UnitAddCircle × SmoothMappingTorus φ :=
  Prod.map id (closedOrbit φ hx)

variable {φ} (hx : IsPeriodicPt φ d x)

/-- The periodic torus preserves the first circle and follows the closed orbit in the second
factor. -/
@[simp]
theorem periodicTorus_apply (p : UnitAddCircle × AddCircle (d : ℝ)) :
    periodicTorus φ hx p = (p.1, closedOrbit φ hx p.2) := (rfl)

/-- The periodic torus is the orbit torus of the same closed orbit
(`TauCeti.SmoothMappingTorus.orbitTorus`); both send `(s, θ)` to `(s, γ θ)`. -/
theorem periodicTorus_eq_orbitTorus : periodicTorus φ hx = orbitTorus φ hx :=
  funext fun p ↦ by rw [periodicTorus_apply, orbitTorus_apply]

/-- The image is the product of the independent time circle with the closed suspension orbit. -/
theorem range_periodicTorus :
    range (periodicTorus φ hx) = univ ×ˢ range (closedOrbit φ hx) := by
  rw [periodicTorus, range_prodMap, range_id]

/-- Changing the starting point along the periodic orbit rotates the second parameter. -/
theorem periodicTorus_apply_iterate (j : ℕ) (p : UnitAddCircle × AddCircle (d : ℝ)) :
    periodicTorus φ (hx.apply_iterate j) p = periodicTorus φ hx (p.1, p.2 + (j : ℝ)) := by
  simp only [periodicTorus_apply]
  exact congrArg (p.1, ·) (closedOrbit_apply_iterate hx j p.2)

/-- All starting points on one periodic orbit determine the same torus image. -/
theorem range_periodicTorus_apply_iterate (j : ℕ) :
    range (periodicTorus φ (hx.apply_iterate j)) = range (periodicTorus φ hx) := by
  rw [range_periodicTorus, range_periodicTorus, range_closedOrbit_apply_iterate]

section Manifold

variable [IsManifold I n M] [T2Space M] [LocallyCompactSpace M] [Fact (0 < (d : ℝ))]

/-- The periodic torus is `C^n` for every positive period. -/
theorem contMDiff_periodicTorus :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n (periodicTorus φ hx) :=
  contMDiff_id.prodMap (contMDiff_closedOrbit hx)

/-- Every positive period gives an immersed torus, even when it is not the least period. -/
theorem isImmersion_periodicTorus [I.Boundaryless] [FiniteDimensional ℝ E] (hn : 1 ≤ n) :
    IsImmersion (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
      (periodicTorus φ hx) :=
  IsImmersion.id.prodMap (isImmersion_closedOrbit hx hn)

/-- The periodic torus is a smooth embedding exactly when its period is the least period.
The fiber manifold need not be compact. -/
theorem isSmoothEmbedding_periodicTorus_iff [I.Boundaryless] [FiniteDimensional ℝ E]
    (hn : 1 ≤ n) :
    IsSmoothEmbedding (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) n
      (periodicTorus φ hx) ↔ minimalPeriod φ x = d := by
  constructor
  · intro h
    apply (injective_closedOrbit_iff hx).1
    intro t u htu
    have hh : periodicTorus φ hx ((0 : UnitAddCircle), t) = periodicTorus φ hx (0, u) :=
      congrArg ((0 : UnitAddCircle), ·) htu
    exact congrArg Prod.snd (h.isEmbedding.injective hh)
  · intro hd
    exact IsSmoothEmbedding.id.prodMap ((isSmoothEmbedding_closedOrbit_iff hx hn).2 hd)

end Manifold

section Smooth

variable [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} (hx : IsPeriodicPt φ d x) [Fact (0 < (d : ℝ))]

/-- The tangent map preserves the independent time direction and sends the orbit direction
to the suspension vector field. -/
theorem mfderiv_periodicTorus (p : UnitAddCircle × AddCircle (d : ℝ))
    (v : ℝ × ℝ) :
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (periodicTorus φ hx) p v =
      (Manifold.tangentSpaceProdEquiv _).symm
        (v.1, v.2 • timeVectorField φ (closedOrbit φ hx p.2)) := by
  have hγ : mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) (closedOrbit φ hx) p.2 v.2 =
      v.2 • timeVectorField φ (closedOrbit φ hx p.2) := by
    have h := congrArg (fun L : ℝ →L[ℝ] TangentSpace (𝓘(ℝ).prod I)
      (closedOrbit φ hx p.2) ↦ L v.2) (mfderiv_closedOrbit hx p.2)
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self] at h
    convert! h using 1
  have h := Manifold.mfderiv_prodMap_apply (I := 𝓘(ℝ)) (J := 𝓘(ℝ))
    (I' := 𝓘(ℝ)) (J' := 𝓘(ℝ).prod I) (f := id) (g := closedOrbit φ hx) (p := p)
    mdifferentiableAt_id ((contMDiff_closedOrbit hx).mdifferentiableAt (by simp))
    ((v.1 : ℝ), (v.2 : ℝ))
  -- The source circle tangent spaces are the real model lines.
  erw [Manifold.tangentSpaceProdEquiv_symm_apply] at h
  simp only [mfderiv_id, hγ] at h
  convert! h using 1

/-- The tangent map of the periodic torus is injective at every point. -/
theorem injective_mfderiv_periodicTorus (p : UnitAddCircle × AddCircle (d : ℝ)) :
    Injective (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (periodicTorus φ hx) p) := by
  intro v w hvw
  have hvw' := Prod.mk.inj ((Manifold.tangentSpaceProdEquiv _).symm.injective
    ((mfderiv_periodicTorus hx p v).symm.trans (hvw.trans (mfderiv_periodicTorus hx p w))))
  refine Prod.ext hvw'.1 (injective_mfderiv_closedOrbit hx (by simp) p.2 ?_)
  rw [mfderiv_closedOrbit]
  exact hvw'.2

variable {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}

/-- The fiber two-form vanishes on the periodic torus: both of its mapping-torus tangent
components are multiples of the suspension vector field. -/
@[simp]
theorem mpullback_periodicTorus_fiberForm :
    SmoothForm.mpullback (periodicTorus φ hx) (contMDiff_periodicTorus hx)
      (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)) = 0 := by
  apply SmoothBundleForm.ext_eval₂
  intro p v w
  rw [SmoothForm.eval₂_mpullback]
  -- Circle tangent spaces are the real model lines; `erw` unfolds their type synonyms.
  erw [mfderiv_periodicTorus, mfderiv_periodicTorus,
    SmoothForm.eval₂_mpullback_snd]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  erw [SmoothBundleForm.eval₂_smul_left, eval₂_fiberForm_timeVectorField_left]
  rw [SmoothBundleForm.eval₂_apply]
  simp

/-- The suspension form on a periodic torus is the standard area form, with the independent
time direction first. -/
theorem mpullback_periodicTorus_suspensionForm :
    SmoothForm.mpullback (periodicTorus φ hx) (contMDiff_periodicTorus hx)
        (suspensionForm φ σ hσ) =
      SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
        (SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm (d : ℝ))) := by
  apply SmoothBundleForm.ext_eval₂
  intro p v w
  have htime (c : ℝ) :
      (timeForm φ).val (closedOrbit φ hx p.2)
        ![c • timeVectorField φ (closedOrbit φ hx p.2)] = c := by
    simp only [timeForm_apply, Matrix.cons_val_zero, map_smul]
    rw [mfderiv_proj_timeVectorField]
    exact mul_one c
  rw [SmoothForm.eval₂_mpullback]
  -- Circle tangent spaces are the real model lines; `erw` unfolds their type synonyms.
  erw [mfderiv_periodicTorus, mfderiv_periodicTorus,
    eval₂_suspensionForm, SmoothForm.eval₂_wedge_one_one]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  erw [htime, htime, SmoothBundleForm.eval₂_smul_left,
    eval₂_fiberForm_timeVectorField_left]
  simp only [smul_zero, add_zero, SmoothForm.mpullback_fst_apply,
    SmoothForm.mpullback_snd_apply, AddCircle.timeForm_apply]
  erw [Manifold.tangentSpaceProdEquiv_apply, Manifold.tangentSpaceProdEquiv_apply]
  rfl

/-- Evaluation of the pulled-back suspension form in the circle's real tangent coordinates is
the determinant `v₁ w₂ - w₁ v₂`. -/
theorem eval₂_mpullback_periodicTorus_suspensionForm
    (p : UnitAddCircle × AddCircle (d : ℝ)) (v w : ℝ × ℝ) :
    (SmoothForm.mpullback (periodicTorus φ hx) (contMDiff_periodicTorus hx)
      (suspensionForm φ σ hσ)).eval₂ p v w =
        v.1 * w.2 - w.1 * v.2 := by
  rw [mpullback_periodicTorus_suspensionForm]
  exact AddCircle.eval₂_wedge_timeForm 1 d p v w

/-- The signed area integral of the actual pulled-back form over one fundamental parameter
rectangle is the period `d`. The tangent vectors are the positive real time directions on
the two circles. -/
theorem integral_periodicTorus_suspensionForm :
    (∫ s : ℝ in 0..1, ∫ t : ℝ in 0..(d : ℝ),
      (SmoothForm.mpullback (periodicTorus φ hx) (contMDiff_periodicTorus hx)
        (suspensionForm φ σ hσ)).eval₂ ((s : UnitAddCircle), (t : AddCircle (d : ℝ)))
          ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))) = d := by
  simp [eval₂_mpullback_periodicTorus_suspensionForm]

/-- **The `Ω`-area of a periodic torus.** Orient the parameter torus `(ℝ / ℤ) × (ℝ / dℤ)` as the
product of the positive orientations of its two circles, the `s`-direction first. Then the
suspension form `Ω = ds ∧ dt + σ_v` integrates to the period `d` over the periodic torus. For a
multiple `d = k d₀` of the least period `d₀`, the periodic torus is the `k`-fold cover of the
embedded one, and its area is `k d₀`. -/
theorem integralTopForm_mpullback_periodicTorus_suspensionForm :
    integralTopForm ((AddCircle.orientation (1 : ℝ)).prod (AddCircle.orientation (d : ℝ)))
      (SmoothForm.mpullback (periodicTorus φ hx) (contMDiff_periodicTorus hx)
        (suspensionForm φ σ hσ)).val = d := by
  rw [mpullback_periodicTorus_suspensionForm, AddCircle.integralTopForm_wedge_timeForm, one_mul]

/-- The fiber form `σ_v` has zero area on the periodic torus, for either orientation. -/
theorem integralTopForm_mpullback_periodicTorus_fiberForm
    (o : Manifold.Orientation (𝓘(ℝ).prod 𝓘(ℝ)) (UnitAddCircle × AddCircle (d : ℝ)) (Fin 2)) :
    integralTopForm o (SmoothForm.mpullback (periodicTorus φ hx) (contMDiff_periodicTorus hx)
      (SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ))).val = 0 := by
  rw [mpullback_periodicTorus_fiberForm]
  exact integralTopForm_zero o

/-! ### Pseudoholomorphicity -/

variable {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
  (UnitAddCircle × SmoothMappingTorus φ)}

/-- In the real coordinates `(a, b)` of the parameter torus, the differential of the periodic
torus is `a ∂_s + b T`. -/
private theorem mfderiv_periodicTorus_symm (p : UnitAddCircle × AddCircle (d : ℝ)) (a b : ℝ) :
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (periodicTorus φ hx) p
        ((Manifold.tangentSpaceProdEquiv p).symm (a, b)) =
      a • (Manifold.tangentSpaceProdEquiv (periodicTorus φ hx p)).symm ((1 : ℝ), 0) +
        b • (Manifold.tangentSpaceProdEquiv (periodicTorus φ hx p)).symm
          ((0 : ℝ), timeVectorField φ (periodicTorus φ hx p).2) := by
  rw [← map_smul, ← map_smul, ← map_add, Manifold.tangentSpaceProdEquiv_symm_apply]
  refine (mfderiv_periodicTorus hx p (a, b)).trans (congrArg _ ?_)
  -- The circle tangent spaces are the real model lines.
  ext
  · exact (by simp : a = a * 1 + b * 0)
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
    -- `(periodicTorus φ hx p).2` is `closedOrbit φ hx p.2` by definition (`periodicTorus_apply`);
    -- `simp` cannot rewrite it inside the dependent argument of `timeVectorField`.
    rfl

/-- At a parameter `p`, the periodic torus is pseudoholomorphic, for the standard almost complex
structure of the parameter torus `(ℝ / ℤ) × (ℝ / dℤ)`, exactly when `J` sends `∂_s` to the
suspension vector field `T` at the image point. -/
theorem isPseudoholomorphicAt_periodicTorus_iff (p : UnitAddCircle × AddCircle (d : ℝ)) :
    IsPseudoholomorphicAt (SmoothAlmostComplexStructure.addCircleProd 1 d) J
        (periodicTorus φ hx) p ↔
      J (periodicTorus φ hx p)
          ((Manifold.tangentSpaceProdEquiv (periodicTorus φ hx p)).symm ((1 : ℝ), 0)) =
        (Manifold.tangentSpaceProdEquiv (periodicTorus φ hx p)).symm
          ((0 : ℝ), timeVectorField φ (periodicTorus φ hx p).2) := by
  -- In the real coordinates of the parameter torus, `j` is the standard structure of the plane,
  -- so the Cauchy-Riemann equation is the coordinate equation `du ∂_t = J (du ∂_s)` of the
  -- standard complex line, and the differential sends `∂_s` to `∂_s` and `∂_t` to `T`.
  rw [isPseudoholomorphicAt_iff_mfderiv, and_iff_right
      ((contMDiff_periodicTorus hx).mdifferentiableAt (by simp)), eq_comm]
  refine Iff.trans ?_ ((isComplexLinearMap_stdComplexLine_iff
    (J := J.almostComplexStructureAt (periodicTorus φ hx p))
    (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (periodicTorus φ hx)
      p).toLinearMap).trans ?_)
  · refine Iff.trans (forall_congr' fun w ↦ ?_)
      (isComplexLinearMap_iff_apply (AlmostComplexStructure.product ℝ) _ _).symm
    simp only [SmoothAlmostComplexStructure.addCircleProd_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    -- Both sides read `du (-w.2, w.1) = J (du w)`, as `product ℝ w = (-w.2, w.1)` by definition.
    exact Iff.rfl
  · -- The coordinate vectors `(1, 0)` and `(0, 1)` are `∂_s` and `∂_t` of the parameter torus.
    simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply, stdComplexLineReal_eq,
      stdComplexLineImag_eq]
    have hs := mfderiv_periodicTorus_symm hx p 1 0
    have ht := mfderiv_periodicTorus_symm hx p 0 1
    simp only [zero_smul, zero_add, one_smul, add_zero] at hs ht
    rw [Manifold.tangentSpaceProdEquiv_symm_apply p] at hs ht
    -- The goal applies `du` as a linear map on `ℝ × ℝ`; `erw` sees through that coercion.
    erw [hs, ht]

/-- **The factor through the orbit torus is pseudoholomorphic.** Let `u = τ ∘ v` be a
pseudoholomorphic map at `c` that factors through the orbit torus `τ` by a map `v` differentiable
at `c`, and let `J` have block form `J ∂_s = T` at `u c`. Then `v` is pseudoholomorphic at `c` for
the standard structure of the torus. -/
theorem isPseudoholomorphicAt_addCircleProd_of_orbitTorus_comp_eq
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {C : Type*} [TopologicalSpace C] [ChartedSpace H' C]
    [IsManifold I' ∞ C] {j : SmoothAlmostComplexStructure I' C}
    {u : C → UnitAddCircle × SmoothMappingTorus φ} {v : C → UnitAddCircle × AddCircle (d : ℝ)}
    {c : C} (hv : MDifferentiableAt I' (𝓘(ℝ).prod 𝓘(ℝ)) v c) (hτv : orbitTorus φ hx ∘ v = u)
    (hhol : IsPseudoholomorphicAt j J u c)
    (hS : J (u c) ((Manifold.tangentSpaceProdEquiv (u c)).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv (u c)).symm ((0 : ℝ), timeVectorField φ (u c).2)) :
    IsPseudoholomorphicAt j (SmoothAlmostComplexStructure.addCircleProd 1 d) v c := by
  subst hτv
  -- The orbit torus is a pseudoholomorphic immersion, so the Cauchy–Riemann equation of `u`
  -- lifts to `v`. The orbit torus is the periodic torus `periodicTorus φ hx`.
  have hPO := periodicTorus_eq_orbitTorus hx
  have hP : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.addCircleProd 1 d) J
      (orbitTorus φ hx) (v c) := by
    rw [← hPO]
    refine (isPseudoholomorphicAt_periodicTorus_iff hx (v c)).2 ?_
    rw [← hPO] at hS
    exact hS
  exact hhol.of_comp hP (hPO ▸ injective_mfderiv_periodicTorus hx (v c)) hv

/-- The periodic torus is pseudoholomorphic, for the standard almost complex structure of the
parameter torus `(ℝ / ℤ) × (ℝ / dℤ)`, exactly when `J ∂_s = T` along its image: `J` sends the
direction `∂_s` of the circle factor to the suspension vector field `T` at every point of the
image. -/
theorem isPseudoholomorphic_periodicTorus_iff :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.addCircleProd 1 d) J
        (periodicTorus φ hx) ↔
      ∀ y ∈ range (periodicTorus φ hx),
        J y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
          (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2) := by
  simp only [isPseudoholomorphic_iff, isPseudoholomorphicAt_periodicTorus_iff,
    forall_mem_range]

section Block

variable [FiniteDimensional ℝ E]
  {K : ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2)}
  {hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 (K p).toLinearMap.toContinuousLinearMap)}
  {hs : ∀ p : (ℝ × ℝ) × M, K (p.1 + (1, 0), p.2) = K p}
  {ht : ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
    mfderiv I I φ.symm p.2 (K p v) = K (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v)}

/-- The periodic torus is pseudoholomorphic for the block almost complex structure descended from
any periodic family of vertical structures satisfying the seam identity. -/
theorem isPseudoholomorphic_periodicTorus_suspensionAlmostComplexStructure :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.addCircleProd 1 d)
      (suspensionAlmostComplexStructure φ hK hs ht) (periodicTorus φ hx) :=
  (isPseudoholomorphic_periodicTorus_iff hx).2 fun y _ ↦
    suspensionAlmostComplexStructure_apply_symm_one_zero φ hK hs ht y

end Block

end Smooth

end TauCeti.SmoothMappingTorus
