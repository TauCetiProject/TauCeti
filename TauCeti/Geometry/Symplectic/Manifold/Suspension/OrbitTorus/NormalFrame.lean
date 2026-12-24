/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Label
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.NormalOperator
public import TauCeti.Geometry.Symplectic.Manifold.Torus.RiemannSurface
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Descended normal sections of an orbit torus and its normal operator

Let `φ` be a diffeomorphism of a manifold `M`, `x` a periodic point of least period `d` with
linearized return map `R = dφ^d_x`, and let `X_φ = (ℝ / ℤ) × Y_φ` be the suspension of `φ`, covered
by `(ℝ × ℝ) × M`. The orbit torus of `x` is parametrized by the Riemann surface `ℂ ⧸ (ℤ + d i ℤ)`,
through `[s + t i] ↦ ([s], [t, x])` (`TauCeti.SmoothMappingTorus.orbitTorusUniformization`). This
file describes normal sections of this embedded torus through paths of vertical vectors at `x`, and
computes its normal Cauchy–Riemann operator on them.

* **Descent.** The deck transformations of the cover act on the vertical vectors along the slice
  `z ↦ (z, x)` through `R`. So a path `u : ℝ → T_x M` with `R (u (t + d)) = u t` defines a normal
  section of the orbit torus, whose value at `[s + t i]` is the class of the image of the vertical
  vector `(0, u t)` at `((s, t), x)` (`TauCeti.SmoothMappingTorus.orbitTorusNormalSection`,
  `TauCeti.SmoothMappingTorus.orbitTorusNormalSection_mk`). It is smooth when `u` is
  (`TauCeti.SmoothMappingTorus.contMDiff_orbitTorusNormalSection`), and vanishes at `[s + t i]`
  exactly when `u t = 0` (`TauCeti.SmoothMappingTorus.orbitTorusNormalSection_mk_eq_zero_iff`).
* **The complex structure.** For the block almost complex structure descended from a vertical family
  `K`, the complex structure of the normal bundle acts on the classes of vertical vectors at
  `((s, t), x)` as `K_((s, t), x)`
  (`TauCeti.SmoothMappingTorus.normalComplexStructure_orbitTorusNormalMap`).
* **The normal operator.** On the section descended from a smooth `u`, the normal operator sends the
  tangent vector `1` at `[s + t i]` to half the class of `(0, K_((s, t), x) (u' t))`
  (`fiberEquiv_normalCauchyRiemannOperator_orbitTorusNormalSection_apply_one`, in
  `TauCeti.SmoothMappingTorus`). The section lifts to the section `(0, u t)` of the normal bundle of
  the slice, on which the operator is half the vertical operator `∂s + K ∂t`.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893 (the normal operators of the tori of a count).
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158, Section 3 (the tori of periodic orbits in a symplectic suspension).
-/

public noncomputable section

open Bundle Set Module Filter Function
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {d : ℕ} {x : M} (hx : IsPeriodicPt φ d x) [Fact (0 < (d : ℝ))]
  (hmin : minimalPeriod φ x = d)

/-! ### The uniformized orbit torus -/

/-- The orbit torus of a point `x` of least period `d`, parametrized by the Riemann surface
`ℂ ⧸ (ℤ + d i ℤ)` through `[s + t i] ↦ ([s], [t, x])`, as a smooth embedding. -/
def orbitTorusUniformization :
    SmoothEmbedding 𝓘(ℝ, ℂ) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ (ℂ ⧸ rectangularLattice 1 d)
      (UnitAddCircle × SmoothMappingTorus φ) :=
  have h := (isSmoothEmbedding_orbitTorus_iff (I := I) (n := ∞) hx (by simp)).2 hmin
  .ofIsSmoothEmbedding (orbitTorus φ hx ∘ rectangularLatticeQuotientAddEquiv 1 d)
    ⟨isImmersion_comp_rectangularLatticeQuotientAddEquiv h.isImmersion, by
      rw [← coe_rectangularLatticeQuotientDiffeomorph 1 d ∞]
      exact h.isEmbedding.comp
        (rectangularLatticeQuotientDiffeomorph 1 d ∞).toHomeomorph.isEmbedding⟩

@[simp]
theorem coe_orbitTorusUniformization :
    ⇑(orbitTorusUniformization hx hmin) =
      orbitTorus φ hx ∘ rectangularLatticeQuotientAddEquiv 1 d :=
  SmoothEmbedding.coe_ofIsSmoothEmbedding _ _

/-- The uniformized orbit torus has the image of the orbit torus. -/
theorem range_orbitTorusUniformization :
    range (orbitTorusUniformization hx hmin) = range (orbitTorus φ hx) := by
  rw [coe_orbitTorusUniformization]
  exact (rectangularLatticeQuotientAddEquiv 1 d).surjective.range_comp _

/-- The uniformized orbit torus sends `[z]` to the image of `((Re z, Im z), x)` under the covering
map of the suspension. -/
theorem orbitTorusUniformization_mk (z : ℂ) :
    orbitTorusUniformization hx hmin (z : ℂ ⧸ rectangularLattice 1 d) =
      suspensionCover φ ((z.re, z.im), x) := by
  simp [closedOrbit_coe]

/-- **The covering square of the uniformized orbit torus.** The slice `z ↦ (z, x)` of
`(ℝ × ℝ) × M`, followed by the covering map of the suspension, is `(s, t) ↦ [s + t i]` followed by
the uniformized orbit torus. -/
theorem suspensionCover_comp_prodMkLeft_eq_orbitTorusUniformization_comp :
    suspensionCover φ ∘ SmoothEmbedding.prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x =
      orbitTorusUniformization hx hmin ∘
        ((↑) : ℂ → ℂ ⧸ rectangularLattice 1 d) ∘ Complex.equivRealProdCLM.symm :=
  funext fun ⟨s, t⟩ ↦ by simp [closedOrbit_coe]

/-! ### Descending vertical vector fields along the orbit -/

variable (φ x) in
/-- The image under the covering map of the vertical vector `u t` at `((s, t), x)`. The tangent
spaces of the suspension are its model space `ℝ × (ℝ × E)` by definition. -/
private def coverVertical (u : ℝ → E) (c : ℝ × ℝ) : ℝ × (ℝ × E) :=
  mfderiv (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (suspensionCover φ) (c, x)
    ((0, u c.2) : (ℝ × ℝ) × E)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The covering map along the fibre `{c} × M` has the vertical part of its differential. -/
private theorem hasMFDerivAt_suspensionCover_prodMk (c : ℝ × ℝ) (y : M) :
    HasMFDerivAt I (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (fun y : M ↦ suspensionCover φ (c, y)) y
      ((mfderiv (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (suspensionCover φ) (c, y)).comp
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) E)) :=
  (((isLocalDiffeomorph_suspensionCover φ).contMDiff.mdifferentiable (by simp) (c, y)).hasMFDerivAt
    ).comp y ((hasMFDerivAt_const _ _).prodMk (hasMFDerivAt_id y))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [Fact (0 < (d : ℝ))] in
include hx in
/-- Across the seam, the covering map sends the vertical vector `u` at `((s, t + d), x)` to the
image of the vertical vector `R u` at `((s, t), x)`, for the return map `R = dφ^d_x`. -/
private theorem mfderiv_suspensionCover_add_natCast {R : E →L[ℝ] E}
    (hR : HasMFDerivAt I I (⇑φ)^[d] x R) (s t : ℝ) (u : E) :
    (mfderiv (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (suspensionCover φ) ((s, t + d), x)
        ((0, u) : (ℝ × ℝ) × E) : ℝ × (ℝ × E)) =
      mfderiv (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (suspensionCover φ) ((s, t), x)
        ((0, R u) : (ℝ × ℝ) × E) := by
  -- The vertical vectors `(0, v)` are read in the tangent spaces of the product `(ℝ × ℝ) × M`.
  have e (c : ℝ × ℝ) (v : TangentSpace I x) := congrArg
    (mfderiv (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (suspensionCover φ) (c, x))
    ((Manifold.tangentSpaceProdEquiv_symm_apply (c, x)
      ((0 : TangentSpace 𝓘(ℝ, ℝ × ℝ) c), v)).symm)
  have hseam : mfderiv I (𝓘(ℝ).prod I) (mk φ t) ((⇑φ)^[d] x) (mfderiv I I (⇑φ)^[d] x u) =
      mfderiv I (𝓘(ℝ).prod I) (mk φ t) x (R u) := by
    rw [hR.mfderiv]
    exact congrArg (fun T : E →L[ℝ] ℝ × E ↦ T (R u)) (mfderiv_congr_point hx.eq)
  have key := (mfderiv_mk_apply φ (by simp) (t + d) x u).symm.trans
    ((mfderiv_mk_add_natCast φ (by simp) t d x u).trans
      (hseam.trans (mfderiv_mk_apply φ (by simp) t x (R u))))
  refine (e _ u).trans ((mfderiv_suspensionCover_mk_zero φ s (t + d) x u).trans (Eq.trans ?_
    ((mfderiv_suspensionCover_mk_zero φ s t x (R u)).symm.trans (e _ (R u)).symm)))
  exact (Manifold.tangentSpaceProdEquiv_symm_apply (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) _ _).trans
    ((congrArg (fun w ↦ ((0 : ℝ), w)) key).trans
      (Manifold.tangentSpaceProdEquiv_symm_apply (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) _ _).symm)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
include hx in
/-- A path `u` of vertical vectors at `x` compatible with the seam, `R (u (t + d)) = u t`, has
an image in the suspension that is periodic for the lattice of the orbit torus. -/
private theorem coverVertical_add {R : E →L[ℝ] E} (hR : HasMFDerivAt I I (⇑φ)^[d] x R)
    {u : ℝ → E} (hu : ∀ t, R (u (t + d)) = u t) (z : ℂ) {g : ℂ}
    (hg : g ∈ rectangularLattice 1 d) :
    coverVertical φ x u ((z + g).re, (z + g).im) = coverVertical φ x u (z.re, z.im) := by
  have h₁ : Periodic (fun z : ℂ ↦ coverVertical φ x u (z.re, z.im)) 1 := fun z ↦ by
    have h := hasMFDerivAt_suspensionCover_prodMk (φ := φ) (z.re + 1, z.im) x
    have heq : (fun y : M ↦ suspensionCover φ ((z.re + 1, z.im), y)) =
        fun y : M ↦ suspensionCover φ ((z.re, z.im), y) := funext fun y ↦ by simp
    rw [heq] at h
    refine (congrArg (coverVertical φ x u) (by simp : _ = (z.re + 1, z.im))).trans ?_
    exact congrArg (fun L : E →L[ℝ] ℝ × (ℝ × E) ↦ L (u z.im))
      (hasMFDerivAt_unique h (hasMFDerivAt_suspensionCover_prodMk (φ := φ) (z.re, z.im) x))
  have h₂ : Periodic (fun z : ℂ ↦ coverVertical φ x u (z.re, z.im)) (d * Complex.I) := fun z ↦ by
    have h := mfderiv_suspensionCover_add_natCast hx hR z.re z.im (u (z.im + d))
    rw [hu] at h
    exact (congrArg (coverVertical φ x u) (by simp : _ = (z.re, z.im + d))).trans h
  obtain ⟨m, n, rfl⟩ := (mem_rectangularLattice_iff_exists_int 1 d).1 hg
  simpa using ((h₁.int_mul m).add_period (h₂.int_mul n)) z

/-- The vector field along the orbit torus of `x` that descends a path `u` of vertical vectors at
`x` compatible with the seam: at `[z]` it is the image under the covering map of the suspension of
the vertical vector `u (Im z)` at `((Re z, Im z), x)`. -/
private def verticalField (u : ℝ → E) (p : ℂ ⧸ rectangularLattice 1 d) :
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (orbitTorusUniformization hx hmin p) :=
  show ℝ × (ℝ × E) from coverVertical φ x u ((Quotient.out p).re, (Quotient.out p).im)

private theorem verticalField_mk {R : E →L[ℝ] E} (hR : HasMFDerivAt I I (⇑φ)^[d] x R)
    {u : ℝ → E} (hu : ∀ t, R (u (t + d)) = u t) (z : ℂ) :
    (verticalField hx hmin u (z : ℂ ⧸ rectangularLattice 1 d) : ℝ × (ℝ × E)) =
      coverVertical φ x u (z.re, z.im) := by
  obtain ⟨g, hg⟩ := QuotientAddGroup.mk_out_eq_add (rectangularLattice 1 d) z
  exact (congrArg (fun w : ℂ ↦ coverVertical φ x u (w.re, w.im)) hg).trans
    (coverVertical_add hx hR hu z g.property)

omit [T2Space M] [LocallyCompactSpace M] [FiniteDimensional ℝ E] in
/-- The vertical vectors `(0, u t)` along the slice `z ↦ (z, x)` vary smoothly. -/
private theorem contMDiff_vertical {u : ℝ → E} (hus : ContDiff ℝ ∞ u) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod I).tangent ∞ fun z : ℝ × ℝ ↦
      TotalSpace.mk' ((ℝ × ℝ) × E) (E := TangentSpace (𝓘(ℝ, ℝ × ℝ).prod I))
        (SmoothEmbedding.prodMkLeft 𝓘(ℝ, ℝ × ℝ) I x z) ((0, u z.2) : (ℝ × ℝ) × E) := by
  refine (contMDiff_equivTangentBundleProd_symm.comp
    ((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ))).prodMk
      (contMDiff_tangentBundle_mk_constBase (hus.comp contDiff_snd).contMDiff x))).congr fun z ↦ ?_
  -- The inverse of `equivTangentBundleProd` pairs tangent vectors, by definition.
  exact congrArg (fun b ↦ TotalSpace.mk' ((ℝ × ℝ) × E)
    (E := TangentSpace (𝓘(ℝ, ℝ × ℝ).prod I)) b ((0, u z.2) : (ℝ × ℝ) × E))
    (SmoothEmbedding.prodMkLeft_apply x z)

private theorem contMDiff_verticalField {R : E →L[ℝ] E} (hR : HasMFDerivAt I I (⇑φ)^[d] x R)
    {u : ℝ → E} (hu : ∀ t, R (u (t + d)) = u t) (hus : ContDiff ℝ ∞ u) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ).prod (𝓘(ℝ).prod I)).tangent ∞ fun p ↦
      TotalSpace.mk' (ℝ × (ℝ × E)) (orbitTorusUniformization hx hmin p)
        (verticalField hx hmin u p) := by
  refine ((rectangularLattice 1 d).contMDiff_quotient_iff (I := 𝓘(ℝ, ℂ)) (n := ω) le_top _).2 ?_
  refine (((isLocalDiffeomorph_suspensionCover φ).contMDiff.contMDiff_tangentMap (m := ∞)
    (by simp)).comp ((contMDiff_vertical (I := I) (x := x) hus).comp
      Complex.equivRealProdCLM.contDiff.contMDiff)).congr fun z ↦ ?_
  have hz := SmoothEmbedding.prodMkLeft_apply (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I) x (z.re, z.im)
  -- Both sides are the vector `coverVertical φ x u (z.re, z.im)` over equal base points.
  refine TotalSpace.ext ((orbitTorusUniformization_mk hx hmin z).trans
    (congrArg (suspensionCover φ) hz.symm)) (heq_of_eq ?_)
  refine (verticalField_mk hx hmin hR hu z).trans ?_
  exact congrArg (fun y ↦ (mfderiv (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (suspensionCover φ) y ((0, u z.im) : (ℝ × ℝ) × E) : ℝ × (ℝ × E))) hz.symm

/-! ### The descended normal sections -/

section Normal

variable (hn : (∞ : ℕ∞ω) ≠ 0)

/-- The uniformized orbit torus. -/
local notation "fU" => orbitTorusUniformization hx hmin

/-- The slice `z ↦ (z, x)` of the cover. -/
local notation "gS" => SmoothEmbedding.prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x

/-- The covering map `(s, t) ↦ [s + t i]` of the uniformized orbit torus. -/
local notation "πU" => ((↑) : ℂ → ℂ ⧸ rectangularLattice 1 d) ∘ Complex.equivRealProdCLM.symm

/-- The covering map `(s, t) ↦ [s + t i]` has derivative `(a, b) ↦ a + b i`. -/
private theorem mfderiv_mk_comp_equivRealProdCLM_symm (z : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) πU z = (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) :=
  (((rectangularLattice 1 d).hasMFDerivAt_quotientMk (𝕜 := ℝ)
    (Complex.equivRealProdCLM.symm z)).comp z
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasMFDerivAt).mfderiv

private theorem mfderiv_mk_comp_equivRealProdCLM_symm_stdComplexLineReal (z : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) πU z stdComplexLineReal = (1 : ℂ) := by
  rw [mfderiv_mk_comp_equivRealProdCLM_symm]
  exact (Complex.equivRealProdCLM_symm_apply _).trans (by simp [stdComplexLineReal_eq])

private theorem surjective_mfderiv_mk_comp_equivRealProdCLM_symm (z : ℝ × ℝ) :
    Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) πU z) := by
  rw [mfderiv_mk_comp_equivRealProdCLM_symm]
  exact Complex.equivRealProdCLM.symm.surjective

/-- **The descent of a path of vertical vectors to a normal section of the orbit torus.** For a
path `u : ℝ → T_x M` compatible with the seam, `R (u (t + d)) = u t`, this is the section of the
normal bundle of the uniformized orbit torus whose value at `[s + t i]` is the class of the image
under the covering map of the suspension of the vertical vector `(0, u t)` at `((s, t), x)`
(`TauCeti.SmoothMappingTorus.orbitTorusNormalSection_mk`). Without the compatibility its values
depend on a choice of representatives. -/
def orbitTorusNormalSection (u : ℝ → E) (p : ℂ ⧸ rectangularLattice 1 d) :
    (fU).isImmersion.NormalSpace p hn :=
  (fU).isImmersion.normalClass p hn (verticalField hx hmin u p)

/-- The normal map of the covering square at `z`, from the normal space of the slice at `z` to the
normal space of the uniformized orbit torus at `[z.1 + z.2 i]`. -/
def orbitTorusNormalMap (z : ℝ × ℝ) :
    (gS).isImmersion.NormalSpace z hn →L[ℝ] (fU).isImmersion.NormalSpace (πU z) hn :=
  (gS).normalMap fU hn hn
    (.of_eq (suspensionCover_comp_prodMkLeft_eq_orbitTorusUniformization_comp hx hmin))

/-- The normal maps of the covering square are injective. -/
theorem injective_orbitTorusNormalMap (z : ℝ × ℝ) :
    Injective (orbitTorusNormalMap hx hmin hn z) := by
  rw [orbitTorusNormalMap, ← SmoothEmbedding.normalSpaceEquiv_toContinuousLinearMap (gS) fU hn hn
    ((isLocalDiffeomorph_suspensionCover φ _).isInvertible_mfderiv (by simp))
    (surjective_mfderiv_mk_comp_equivRealProdCLM_symm z)]
  exact ContinuousLinearEquiv.injective _

/-- **The descended normal section on the cover.** The normal map of the covering square sends the
class of `(0, u t)` in the normal space of the slice `z ↦ (z, x)` at `(s, t)` to the value at
`[s + t i]` of the normal section descended from `u`. -/
theorem orbitTorusNormalSection_mk {R : E →L[ℝ] E} (hR : HasMFDerivAt I I (⇑φ)^[d] x R)
    {u : ℝ → E} (hu : ∀ t, R (u (t + d)) = u t) (z : ℝ × ℝ) :
    orbitTorusNormalSection hx hmin hn u (πU z) =
      orbitTorusNormalMap hx hmin hn z
        ((gS).isImmersion.normalClass z hn ((0, u z.2) : (ℝ × ℝ) × E)) := by
  refine Eq.trans ?_ (SmoothEmbedding.normalMap_normalClass (gS) fU hn hn _ _).symm
  refine congrArg ((fU).isImmersion.normalClass (πU z) hn) ?_
  refine (verticalField_mk hx hmin hR hu (Complex.equivRealProdCLM.symm z)).trans ?_
  -- `tangentSpaceCast` is the identity of the model space of the tangent spaces of the suspension,
  -- and the slice sends `z` to `(z, x)`.
  exact TauCeti.apply_eq_of_tangentSpaceCast (fun y w ↦ (mfderiv (𝓘(ℝ, ℝ × ℝ).prod I)
    (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (suspensionCover φ) y w : ℝ × (ℝ × E)))
      (SmoothEmbedding.prodMkLeft_apply x z).symm rfl

/-- The normal section descended from a path of vertical vectors compatible with the seam vanishes
at `[s + t i]` exactly when the path vanishes at `t`. -/
theorem orbitTorusNormalSection_mk_eq_zero_iff {R : E →L[ℝ] E}
    (hR : HasMFDerivAt I I (⇑φ)^[d] x R) {u : ℝ → E} (hu : ∀ t, R (u (t + d)) = u t)
    (z : ℝ × ℝ) : orbitTorusNormalSection hx hmin hn u (πU z) = 0 ↔ u z.2 = 0 := by
  rw [orbitTorusNormalSection_mk hx hmin hn hR hu,
    map_eq_zero_iff _ (injective_orbitTorusNormalMap hx hmin hn z)]
  exact ((gS).isImmersion.normalClass_eq_zero_iff z hn _).trans
    (SmoothEmbedding.mem_tangentRange_prodMkLeft_iff hn x z _)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  (hdim : finrank ℝ P = finrank ℝ (ℝ × (ℝ × E)) - finrank ℝ ℂ)

/-- The normal section descended from a smooth path of vertical vectors compatible with the seam
is smooth. -/
theorem contMDiff_orbitTorusNormalSection {R : E →L[ℝ] E} (hR : HasMFDerivAt I I (⇑φ)^[d] x R)
    {u : ℝ → E} (hu : ∀ t, R (u (t + d)) = u t) (hus : ContDiff ℝ ∞ u) :
    letI := (fU).normalSpaceFiberBundle hn hdim
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, P)) ∞ fun p ↦
      TotalSpace.mk' P p (orbitTorusNormalSection hx hmin hn u p) :=
  (fU).contMDiff_normalClass_section hn (m := ∞) (by simp) hdim _
    (contMDiff_verticalField hx hmin hR hu hus)

/-! ### The normal operator -/

variable (K : ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2))
  (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 (K p).toLinearMap.toContinuousLinearMap))
  (hs : ∀ p : (ℝ × ℝ) × M, K (p.1 + (1, 0), p.2) = K p)
  (ht : ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
    mfderiv I I φ.symm p.2 (K p v) = K (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v))

/-- The descended block structure on `(ℝ / ℤ) × Y_φ`. -/
local notation "JX" => suspensionAlmostComplexStructure φ hK hs ht

/-- The structure `(a, b) ↦ (-b, a)` on the plane, the horizontal block of the suspension. -/
local notation "j₀" => AlmostComplexStructure.constSmooth (AlmostComplexStructure.product ℝ)

/-- The block structure `j₀ ⊕ K` on the cover `(ℝ × ℝ) × M`. -/
local notation "KC" => SmoothAlmostComplexStructure.prodFamily j₀ K hK

/-- The uniformized orbit torus is pseudoholomorphic for the descended block structures. -/
theorem isPseudoholomorphic_orbitTorusUniformization :
    IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (ℂ ⧸ rectangularLattice 1 d)) JX fU := by
  rw [coe_orbitTorusUniformization, ← periodicTorus_eq_orbitTorus]
  exact (isPseudoholomorphic_periodicTorus_suspensionAlmostComplexStructure hx).comp
    (isPseudoholomorphic_rectangularLatticeQuotientAddEquiv 1 d)

/-- The covering map `(s, t) ↦ [s + t i]` is pseudoholomorphic. -/
private theorem isPseudoholomorphicAt_mk_comp_equivRealProdCLM_symm (z : ℝ × ℝ) :
    IsPseudoholomorphicAt j₀
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (ℂ ⧸ rectangularLattice 1 d)) πU z :=
  (isPseudoholomorphicAt_ofComplexManifold_iff.2
    (((rectangularLattice 1 d).isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ)) (n := ∞)
      ).contMDiff.mdifferentiable (by simp) (Complex.equivRealProdCLM.symm z))).comp
    (isPseudoholomorphic_iff.1 isPseudoholomorphic_equivRealProdCLM_symm z)

/-- The tangent planes of the uniformized orbit torus are invariant under the descended block
structure. -/
theorem mapsTo_tangentRange_orbitTorusUniformization (p : ℂ ⧸ rectangularLattice 1 d) :
    MapsTo (JX (fU p)) ((fU).isImmersion.tangentRange p hn)
      ((fU).isImmersion.tangentRange p hn) :=
  SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt hn
    ((isPseudoholomorphic_orbitTorusUniformization hx hmin K hK hs ht).isPseudoholomorphicAt p)

/-- The complex structure of the normal bundle of the uniformized orbit torus. -/
local notation "JN" => SmoothEmbedding.normalComplexStructure fU hn JX hdim
  (mapsTo_tangentRange_orbitTorusUniformization hx hmin hn K hK hs ht)

/-- **The normal complex structure on descended classes.** The normal complex structure of the orbit
torus sends the image of the class of `(0, v)` at `z` to the image of the class of
`(0, K_(z, x) v)`. -/
theorem normalComplexStructure_orbitTorusNormalMap (z : ℝ × ℝ) (v : E) :
    letI := (fU).normalSpaceFiberBundle hn hdim
    letI := (fU).normalSpaceVectorBundle hn hdim
    (JN) (πU z) (orbitTorusNormalMap hx hmin hn z
        ((gS).isImmersion.normalClass z hn ((0, v) : (ℝ × ℝ) × E))) =
      orbitTorusNormalMap hx hmin hn z
        ((gS).isImmersion.normalClass z hn ((0, K (z, x) v) : (ℝ × ℝ) × E)) := by
  let := (fU).normalSpaceFiberBundle hn hdim
  let := (fU).normalSpaceVectorBundle hn hdim
  have hKC : KC (z, x) ((0, v) : (ℝ × ℝ) × E) = ((0, K (z, x) v) : (ℝ × ℝ) × E) := by
    have h := SmoothAlmostComplexStructure.prodFamily_apply j₀ K hK (z, x)
      ((Manifold.tangentSpaceProdEquiv (z, x)).symm (0, v))
    rw [ContinuousLinearEquiv.apply_symm_apply, Manifold.tangentSpaceProdEquiv_symm_apply,
      Manifold.tangentSpaceProdEquiv_symm_apply] at h
    exact h.trans (Prod.ext (map_zero ((j₀).toEndomorphism z)) rfl)
  have hKC' : KC (gS z) ((0, v) : (ℝ × ℝ) × E) = ((0, K (z, x) v) : (ℝ × ℝ) × E) :=
    (congrArg (fun y ↦ (KC y ((0, v) : (ℝ × ℝ) × E) : (ℝ × ℝ) × E))
      (SmoothEmbedding.prodMkLeft_apply x z)).trans hKC
  have h := SmoothEmbedding.normalMap_normalComplexStructureAt (f := gS) (g := fU) (J := KC)
    (K := JX) (x := z) hn hn
    (.of_eq (suspensionCover_comp_prodMkLeft_eq_orbitTorusUniformization_comp hx hmin))
    ((isPseudoholomorphic_suspensionCover φ hK hs ht).isPseudoholomorphicAt _)
    (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x z)
    (mapsTo_tangentRange_orbitTorusUniformization hx hmin hn K hK hs ht (πU z))
    ((gS).isImmersion.normalClass z hn ((0, v) : (ℝ × ℝ) × E))
  rw [SmoothEmbedding.normalComplexStructure_apply]
  refine h.symm.trans (congrArg (orbitTorusNormalMap hx hmin hn z) ?_)
  exact (SmoothEmbedding.normalComplexStructureAt_normalClass ..).trans
    (congrArg ((gS).isImmersion.normalClass z hn) hKC')

omit [FiniteDimensional ℝ P] in
/-- The normal spaces of the slice and of the orbit torus have the same dimension. -/
private theorem finrank_eq_of_finrank_eq_sub_complex
    (hdim : finrank ℝ P = finrank ℝ (ℝ × (ℝ × E)) - finrank ℝ ℂ) :
    finrank ℝ P = finrank ℝ ((ℝ × ℝ) × E) - finrank ℝ (ℝ × ℝ) := by
  rw [hdim]
  simp only [finrank_prod, finrank_self, Complex.finrank_real_complex]
  omega

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] in
/-- The vertical operator of the loop `t ↦ K_((s, t), x)` on a path `u` that does not depend on `s`
is `K (u')`. -/
private theorem orbitTorusVerticalOperator_comp_snd (x : M) {u : ℝ → E} {z : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u z.2) :
    orbitTorusVerticalOperator (verticalFamilyAt K z.1 x) (fun y ↦ u y.2) z =
      K (z, x) (deriv u z.2) := by
  have hu' : fderiv ℝ (fun y : ℝ × ℝ ↦ u y.2) z =
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv u z.2)).comp (.snd ℝ ℝ ℝ) :=
    (hu.hasDerivAt.hasFDerivAt.comp z hasFDerivAt_snd).fderiv
  have hre : fderiv ℝ (fun y : ℝ × ℝ ↦ u y.2) z stdComplexLineReal = 0 := by
    simp [hu', stdComplexLineReal_eq]
  have him : fderiv ℝ (fun y : ℝ × ℝ ↦ u y.2) z stdComplexLineImag = deriv u z.2 := by
    simp [hu', stdComplexLineImag_eq]
  rw [orbitTorusVerticalOperator_apply, verticalFamilyAt_apply, hre, him]
  exact zero_add _

variable [SigmaCompactSpace M]
  [RiemannianBundle (fun y : UnitAddCircle × SmoothMappingTorus φ ↦
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I)) 1 (ℝ × (ℝ × E))
    (fun y : UnitAddCircle × SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]

/-- **The normal operator of the orbit torus on descended sections.** Let `u` be a smooth path of
vertical vectors at `x` compatible with the seam. The normal Cauchy–Riemann operator of the
uniformized orbit torus on the normal section descended from `u` sends the tangent vector `1` at
`[z]`, `z = (s, t)`, to half the image of the class of the vertical vector
`(0, K_((s, t), x) (u' t))`. -/
theorem fiberEquiv_normalCauchyRiemannOperator_orbitTorusNormalSection_apply_one (G : Type*)
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ P = 2 * finrank ℂ G)] {R : E →L[ℝ] E}
    (hR : HasMFDerivAt I I (⇑φ)^[d] x R) {u : ℝ → E} (hu : ∀ t, R (u (t + d)) = u t)
    (hus : ContDiff ℝ ∞ u) (z : ℝ × ℝ) :
    letI := (fU).normalSpaceFiberBundle hn hdim
    letI := (fU).normalSpaceVectorBundle hn hdim
    (JN).fiberEquiv (πU z) ((fU).normalCauchyRiemannOperator P hn
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (ℂ ⧸ rectangularLattice 1 d)) JX hdim
        (mapsTo_tangentRange_orbitTorusUniformization hx hmin hn K hK hs ht)
        (fun p ↦ ((JN).fiberEquiv p).symm (orbitTorusNormalSection hx hmin hn u p))
          (πU z) (1 : ℂ)) =
      (2⁻¹ : ℝ) • orbitTorusNormalMap hx hmin hn z
        ((gS).isImmersion.normalClass z hn ((0, K (z, x) (deriv u z.2)) : (ℝ × ℝ) × E)) := by
  let := (fU).normalSpaceFiberBundle hn hdim
  let := (fU).normalSpaceVectorBundle hn hdim
  have hdim' := finrank_eq_of_finrank_eq_sub_complex hdim
  let := (gS).normalSpaceFiberBundle hn hdim'
  let := (gS).normalSpaceVectorBundle hn hdim'
  -- An auxiliary metric on the cover, through which the normal operator of the slice is defined.
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, ℝ × ℝ).prod I) (n := 1)
    (F := (ℝ × ℝ) × E) (E := fun y : (ℝ × ℝ) × M ↦ TangentSpace (𝓘(ℝ, ℝ × ℝ).prod I) y)
  let : RiemannianBundle (fun y : (ℝ × ℝ) × M ↦ TangentSpace (𝓘(ℝ, ℝ × ℝ).prod I) y) :=
    ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ × ℝ).prod I) 1 ((ℝ × ℝ) × E)
      (fun y : (ℝ × ℝ) × M ↦ TangentSpace (𝓘(ℝ, ℝ × ℝ).prod I) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  -- The lift of the section to the slice.
  have hν := (JN).contMDiff_section_fiberEquiv_symm G ((fU).contMDiff_normalComplexStructure
    (m := ∞) hn JX (by simp) hdim _) (contMDiff_orbitTorusNormalSection hx hmin hn hdim hR hu hus)
  set JS := (gS).normalComplexStructure hn KC hdim'
    (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x)
  have hν' := JS.contMDiff_section_fiberEquiv_symm G ((gS).contMDiff_normalComplexStructure
    (m := ∞) hn KC (by simp) hdim' _)
    ((gS).contMDiff_normalClass_section hn (m := ∞) (by simp) hdim' _
      (contMDiff_vertical (I := I) (x := x) hus))
  have h := SmoothEmbedding.normalMap_fiberEquiv_normalCauchyRiemannOperator_of_comp_eq_comp hn hn
    (suspensionCover_comp_prodMkLeft_eq_orbitTorusUniformization_comp hx hmin) (by simp) (by simp)
    hdim hdim' ((isLocalDiffeomorph_suspensionCover φ).contMDiff.of_le (by simp))
    (.of_forall (SmoothEmbedding.isPseudoholomorphicAt_prodMkLeft j₀ K hK x))
    (.of_forall (isPseudoholomorphic_suspensionCover φ hK hs ht).isPseudoholomorphicAt)
    (isPseudoholomorphicAt_mk_comp_equivRealProdCLM_symm z)
    (Eventually.of_forall fun y ↦
      (isLocalDiffeomorph_suspensionCover φ _).isInvertible_mfderiv (by simp))
    (Eventually.of_forall surjective_mfderiv_mk_comp_equivRealProdCLM_symm)
    (mapsTo_tangentRange_orbitTorusUniformization hx hmin hn K hK hs ht)
    (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x)
    (hν.mdifferentiable (by simp) _) (hν'.mdifferentiable (by simp) z)
    (Eventually.of_forall fun y ↦ by
      rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      exact (orbitTorusNormalSection_mk hx hmin hn hR hu y).symm)
    stdComplexLineReal
  have h₂ :=
    SmoothEmbedding.fiberEquiv_normalCauchyRiemannOperator_prodMkLeft_apply_stdComplexLineReal hn K
      hK hdim' (SmoothEmbedding.mdifferentiableAt_section_fiberEquiv (by simp) hdim'
        (SmoothEmbedding.mapsTo_tangentRange_prodMkLeft hn j₀ K hK x)
        (hν'.mdifferentiable (by simp) z))
    (v := fun y ↦ u y.2) (Eventually.of_forall fun y ↦
      (ContinuousLinearEquiv.apply_symm_apply (JS.fiberEquiv y) _).symm)
  rw [mfderiv_mk_comp_equivRealProdCLM_symm_stdComplexLineReal] at h
  refine h.symm.trans ((congrArg (orbitTorusNormalMap hx hmin hn z) h₂).trans ?_)
  rw [orbitTorusVerticalOperator_comp_snd K x (hus.differentiable (by simp) z.2)]
  exact map_smul _ _ _

end Normal

end TauCeti.SmoothMappingTorus
