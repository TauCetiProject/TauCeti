/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family.Chart
import TauCeti.Analysis.Normed.Module.Alternating.Curry
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.Diffeomorph.Prod
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Symplectic.Floer.Manifold.Limit

/-!
# The Floer equation in a chart of a manifold

Let `u : ℝ × ℝ → M` solve the Floer equation `(du - X_K)^{0,1} = 0` on a manifold `M` for a
perturbation `K = K_s ds + K_t dt` and domain-dependent almost complex structures `J(z, x)` on the
tangent spaces of `M`. This file reads the equation in a chart, where it becomes a coordinate
Floer equation on a vector space, so that analytic arguments for coordinate equations (elliptic
estimates, compactness) apply to the pieces of a solution with values in one chart. Two kinds of
chart are treated: the charts of the atlas of `M`, which need no closedness of `ω` and no inner
product on the model space, and symplectic charts, which carry `ω` to a constant symplectic form.

## Charts of the atlas

In the chart at a point `α`, the equation becomes a coordinate Floer equation on the model space
`E`.

* `TauCeti.Floer.almostComplexInChartAt I α J` and
  `TauCeti.SmoothTwoForm.hamiltonianVectorFieldInChartAt ω α K` are `J` and the Hamiltonian
  vector field of `K`, read in the chart: at a chart coordinate `y`, the structure or the vector
  at `(extChartAt I α).symm y`, written in the tangent coordinates of the chart at `α` (the
  trivialization `trivializationAt E (TangentSpace I) α`). The structure in the chart squares to
  `-1` on the chart target (`TauCeti.Floer.almostComplexInChartAt_apply_apply`). For a jointly
  `Cⁿ` family it is the coordinate expression `ContMDiffAlmostComplexStructureFamily.inChart`
  (`TauCeti.Floer.almostComplexInChartAt_eq_inChart`), which is `Cⁿ` on the chart target; for a
  family of smooth structures `J z`, such as a domain-independent one, it is
  `SmoothAlmostComplexStructure.inChart` of `J z`
  (`TauCeti.Floer.almostComplexInChartAt_almostComplexStructureAt`). A family over a normed space
  of parameters whose section of the tangent endomorphism bundle is only jointly `Cⁿ` over a set
  `U` of parameters, as are the structures of families of punctured domains, is `Cⁿ` in the chart
  over `U` (`TauCeti.Floer.contDiffOn_almostComplexInChartAt`, and
  `TauCeti.Floer.contDiffOn_almostComplexInChartAt_almostComplexStructureAt` for families of
  smooth structures). More generally, jointly continuous or `Cⁿ` parametrized families of almost
  complex structures or Hamiltonian vector fields have jointly continuous or `Cⁿ` chart expressions
  (`TauCeti.Floer.continuousOn_almostComplexInChartAt`,
  `TauCeti.Floer.contDiffOn_almostComplexInChartAt_of_contMDiffOn`,
  `TauCeti.SmoothTwoForm.continuousOn_hamiltonianVectorFieldInChartAt`,
  `TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt`).
* For a nondegenerate `ω` and Hamiltonians `K(z)` which are jointly `C^(n+1)` in `z` and the
  target point, the Hamiltonian vector field in the chart is `C^n` on the chart target
  (`TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt`): it is
  the coordinate expression of the `C^n` section `(z, x) ↦ X_{K(z)}(x)` of the tangent bundle.
  Here `z` ranges over any normed space, such as the domain `ℝ × ℝ` or a space of parameters times
  it.
* Both readings take a parameter of any type. For a family over a further parameter `p`, the
  uncurried family read in the chart at `((p, z), y)` is the member at `p` read in the chart at
  `(z, y)` (`TauCeti.Floer.almostComplexInChartAt_uncurry`,
  `TauCeti.SmoothTwoForm.hamiltonianVectorFieldInChartAt_uncurry`). So a single member of a jointly
  continuous family is continuous
  (`TauCeti.SmoothTwoForm.continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry`), and a single
  datum, as a constant family, is as regular as the datum
  (`TauCeti.Floer.contDiffOn_almostComplexInChartAt_uncurry_const`,
  `TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const`). A smooth
  structure, as a constant family, is `Cⁿ` in every chart
  (`TauCeti.Floer.contDiffOn_almostComplexInChartAt_const`), and the Hamiltonian vector field of
  the zero Hamiltonian vanishes in every chart
  (`TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_zero`) and under every
  pushforward (`TauCeti.SmoothTwoForm.norm_mvfderiv_hamiltonianVectorField_zero_le_zero`). The
  Hamiltonian vector field in the chart of the rescaled family `ε K(c + ε w)` is `ε` times that of
  `K` at `c + ε w` (`TauCeti.SmoothTwoForm.hamiltonianVectorFieldInChartAt_rescale`).
* `TauCeti.SmoothTwoForm.associatedBilinFormInChartAt ω α J` is the bilinear form
  `ω(·, J(z, x) ·)` read in the chart, at `x = (extChartAt I α).symm y` and on tangent coordinates
  (`TauCeti.SmoothTwoForm.associatedBilinFormInChartAt_extChartAt`), that is, the coordinate
  expression of `ω` on a vector and the image of another under the structure read in the chart
  (`TauCeti.SmoothTwoForm.associatedBilinFormInChartAt_apply_eq_inChartAt`). It is continuous
  wherever the structures in the chart are
  (`TauCeti.SmoothTwoForm.continuousOn_associatedBilinFormInChartAt`), so tameness of `J` by `ω`
  becomes coercivity of a continuous family of forms on the model space.
* For a map `u` into the chart source, with coordinate expression `v = extChartAt I α ∘ u`, the
  perturbed derivative `du - X_K` in tangent coordinates is `dv` minus the Hamiltonian vector
  fields in the chart (`TauCeti.SmoothTwoForm.continuousLinearMapAt_perturbedMFDeriv_apply`).
  So `u` solves the Floer equation exactly when `v` solves `∂ₜv - X_{K_t} = J (∂ₛv - X_{K_s})`
  with the data read in the chart (in the namespace `TauCeti.SmoothTwoForm`,
  `isComplexLinearMap_perturbedMFDeriv_iff_fderiv_extChartAt_comp_stdComplexLineImag_sub`). The
  two vector fields together form the Hamiltonian one-form `X_K = ds ⊗ X_{K_s} + dt ⊗ X_{K_t}`
  read in the chart (`TauCeti.SmoothTwoForm.hamiltonianOneFormInChartAt`), the one-form of this
  coordinate equation. A `Cⁿ` solution, `n ≠ 0`, on an open set with values in the chart source
  has a `Cⁿ` coordinate expression solving this coordinate equation
  (`TauCeti.SmoothTwoForm.contDiffOn_extChartAt_comp_and_fderiv_stdComplexLineImag_sub`).
* `ContinuousLinearEquiv.chartTransportEquiv`, `ModelWithCorners.transportedAlmostComplexInChartAt`
  and `TauCeti.SmoothTwoForm.transportedHamiltonianOneFormInChartAt` transport chart data along
  linear equivalences on parameters and model spaces and complex identification on the domain, with
  shared regularity (`contDiffOn_transportedAlmostComplexInChartAt`,
  `contDiffOn_transportedHamiltonianOneFormInChartAt`) and equation equivalence
  (`transportedAlmostComplexInChartAt_fderiv_comp_equivRealProdCLM_sub_iff`).

Compactness of solutions with values in one chart, of either kind, is
`TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold`, and the mean-value inequality in a chart
of the atlas is `TauCeti.Geometry.Symplectic.Floer.Compactness.MeanValue`.

## Symplectic charts

Let `ω` be a nondegenerate two-form on a finite-dimensional manifold `M`, such as a closed
symplectic manifold, and let `φ : M → V` be a map into a vector space with a constant symplectic
form `ω₀` which pulls `ω₀` back to `ω` at a point `x`:

`ω_x(v, w) = ω₀(dφ_x v, dφ_x w)`.

A Darboux chart (`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart`) has this property at
every point of its source. This file shows that, at such a point, every ingredient of the
inhomogeneous Floer equation `(du - X_K)^{0,1} = 0` on the manifold is carried by `dφ_x` to the
corresponding ingredient of the Floer equation on `(V, ω₀)` for the coordinate expressions
`K'(z, y)` of the Hamiltonians, with `K(z, ·) = K'(z, ·) ∘ φ` near `x`. So solutions of the
Floer equation in `M` whose image stays in the chart are, read in the chart, solutions of the
Floer equation of a symplectic vector space, with the same energy density. This is how the
analysis of `TauCeti.Geometry.Symplectic.Floer`, carried out for a symplectic vector space target,
applies to a manifold target.

The pointwise symplectic linear algebra of such a map is in
`TauCeti.Geometry.Symplectic.Manifold.TwoForm` and
`TauCeti.Geometry.Symplectic.Hamiltonian.Manifold`: `dφ_x` is injective
(`TauCeti.SmoothTwoForm.IsNondegenerate.injective_mvfderiv`), and if it is also surjective it
carries the Hamiltonian vector field of `g ∘ φ` at `x` to the Hamiltonian vector field of `g` for
`ω₀` at `φ x` (`TauCeti.SmoothTwoForm.IsNondegenerate.mvfderiv_hamiltonianVectorField_comp`) and a
structure `J` tamed by `ω_x` to a structure tamed by `ω₀`
(`TauCeti.SmoothTwoForm.IsNondegenerate.tames_of_isComplexLinearMap_mvfderiv`). This file applies
them to the Floer equation.

* For `u : ℝ × ℝ → M` with `u z = x`, the perturbed derivative `d(φ ∘ u) - X_{K'}` of the coordinate
  map is `dφ_x ∘ (du - X_K)` (`TauCeti.SmoothTwoForm.IsNondegenerate.perturbedFDeriv_comp`), and
  the Floer energy densities agree
  (`TauCeti.SmoothTwoForm.IsNondegenerate.floerEnergyDensity_comp`).
* If `dφ_x ∘ J = J' ∘ dφ_x`, that is, `J'` is the structure `J` read in the chart, then `φ ∘ u`
  solves the coordinate Floer equation for `J'` at `z` exactly when `u` solves the Floer equation
  for `J` (`TauCeti.SmoothTwoForm.IsNondegenerate.isComplexLinearMap_perturbedFDeriv_comp_iff`).

All statements are pointwise and need differentiability only at the point; the chart is any map
with the pullback property there, not necessarily a chart of the manifold structure.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 8.1
  (the inhomogeneous Cauchy–Riemann equation and its energy).
-/

public section

noncomputable section

section

open Bundle ContinuousLinearMap Set
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

namespace Floer

/-- The almost complex structures `J(z, x)` on the tangent spaces of `M`, read in the chart at
`α`: at `(z, y)`, the structure `J(z, x)` at the point `x = (extChartAt I α).symm y` with chart
coordinate `y`, written in the tangent coordinates of the chart at `α`. Outside the chart target
the value is junk. The parameter `z` ranges over any type `P`, such as the domain `ℝ × ℝ` of the
Floer equation.

This is the coordinate expression `ContMDiffAlmostComplexStructureFamily.inChart` for the unbundled
families of structures in which the manifold Floer equation `SmoothTwoForm.perturbedMFDeriv` is
stated (`TauCeti.Floer.almostComplexInChartAt_eq_inChart`). -/
def almostComplexInChartAt (I : ModelWithCorners ℝ E H) [IsManifold I (⊤ : ℕ∞) M] (α : M)
    {P : Type*} (J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)) (p : P × E) :
    E →L[ℝ] E :=
  inCoordinates E (TangentSpace I) E (TangentSpace I) α ((extChartAt I α).symm p.2) α
    ((extChartAt I α).symm p.2)
    (J p.1 ((extChartAt I α).symm p.2)).toLinearMap.toContinuousLinearMap

variable {α : M} {P : Type*} {J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- At a chart coordinate `y`, the structure in the chart is the structure at
`x = (extChartAt I α).symm y` conjugated by the tangent coordinates of the chart. -/
theorem almostComplexInChartAt_apply (z : P) (y v : E) :
    almostComplexInChartAt I α J (z, y) v =
      (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ ((extChartAt I α).symm y)
        (J z ((extChartAt I α).symm y)
          ((trivializationAt E (TangentSpace I) α).symmL ℝ ((extChartAt I α).symm y) v)) := by
  rw [almostComplexInChartAt, inCoordinates, comp_apply, comp_apply,
    LinearMap.coe_toContinuousLinearMap']

/-- For a family `J_p(q)` of structures depending on a parameter `p` and a point `q`, the
uncurried family read in the chart at `((p, q), y)` is the family `J_p` read in the chart at
`(q, y)`. -/
@[simp]
theorem almostComplexInChartAt_uncurry {Q : Type*}
    (J : P → Q → (x : M) → AlmostComplexStructure (TangentSpace I x)) (p : P) (q : Q) (y : E) :
    almostComplexInChartAt I α (Function.uncurry J) ((p, q), y) =
      almostComplexInChartAt I α (J p) (q, y) :=
  (rfl)

/-- On the chart target, the structure in the chart squares to `-1`. -/
theorem almostComplexInChartAt_apply_apply {y : E} (hy : y ∈ (extChartAt I α).target)
    (z : P) (v : E) :
    almostComplexInChartAt I α J (z, y) (almostComplexInChartAt I α J (z, y) v) = -v := by
  have hx : (extChartAt I α).symm y ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hy
  rw [almostComplexInChartAt_apply, almostComplexInChartAt_apply,
    Trivialization.symmL_continuousLinearMapAt _ hx, AlmostComplexStructure.apply_apply, map_neg,
    Trivialization.continuousLinearMapAt_symmL _ hx]

/-- Reparametrizing a family of structures reparametrizes the family read in the chart. -/
theorem almostComplexInChartAt_comp {Q : Type*} (f : Q → P) (p : Q × E) :
    almostComplexInChartAt I α (fun z ↦ J (f z)) p = almostComplexInChartAt I α J (f p.1, p.2) :=
  (rfl)

/-- The family read in the chart of the constant family `(r, q) ↦ J q` over a further parameter
`r` is continuous wherever the family `J` read in the chart is, after forgetting `r`. -/
theorem continuousOn_almostComplexInChartAt_uncurry_const {R : Type*} [TopologicalSpace P]
    [TopologicalSpace R] {S : Set (P × E)} {T : Set ((R × P) × E)}
    (hJ : ContinuousOn (almostComplexInChartAt I α J) S)
    (hT : MapsTo (fun q : (R × P) × E ↦ (q.1.2, q.2)) T S) :
    ContinuousOn (almostComplexInChartAt I α (Function.uncurry fun (_ : R) ↦ J)) T :=
  (hJ.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn hT).congr
    fun _ _ ↦ almostComplexInChartAt_uncurry _ _ _ _

/-- The family read in the chart of the constant family `(r, q) ↦ J q` over a further parameter
`r` is as regular as the family `J` read in the chart, after forgetting `r`. -/
theorem contDiffOn_almostComplexInChartAt_uncurry_const {R : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup R] [NormedSpace ℝ R] {n : WithTop ℕ∞}
    {S : Set (P × E)} {T : Set ((R × P) × E)}
    (hJ : ContDiffOn ℝ n (almostComplexInChartAt I α J) S)
    (hT : MapsTo (fun q : (R × P) × E ↦ (q.1.2, q.2)) T S) :
    ContDiffOn ℝ n (almostComplexInChartAt I α (Function.uncurry fun (_ : R) ↦ J)) T :=
  (hJ.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn hT).congr
    fun _ _ ↦ almostComplexInChartAt_uncurry _ _ _ _

/-- For a jointly regular family of structures over the domain `ℝ × ℝ`, the structure in the chart
is the coordinate expression of the family in the product chart at `(p, α)`, whatever `p`. In
particular it is `Cⁿ` on the chart target for a `Cⁿ` family
(`ContMDiffAlmostComplexStructureFamily.contDiffOn_inChart`). -/
theorem almostComplexInChartAt_eq_inChart {n : ℕ∞}
    (J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) n) (p : ℝ × ℝ) (α : M) :
    almostComplexInChartAt I α (fun z x ↦ J.almostComplexStructureAt (z, x)) =
      J.inChart (p, α) := by
  ext ⟨z, y⟩ v
  refine (almostComplexInChartAt_apply (J := fun z x ↦ J.almostComplexStructureAt (z, x))
    z y v).trans ?_
  rw [ContMDiffAlmostComplexStructureFamily.inChart_mk,
    ContMDiffAlmostComplexStructure.inChart_def, extChartAt_model_space_eq_id, inCoordinates,
    comp_apply, comp_apply]
  simp only [ContMDiffAlmostComplexStructureFamily.almostComplexStructureAt_toLinearMap,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, id_eq]
  -- The two sides apply the same endomorphism, once through its underlying linear map.
  rfl

/-- For a family of smooth structures `J p`, the structure in the chart at `(p, y)` is `J p` read
in the chart at `α`. For a domain-independent structure (a constant family) it is therefore smooth
on the chart target (`SmoothAlmostComplexStructure.contDiffOn_inChart`). -/
@[simp]
theorem almostComplexInChartAt_almostComplexStructureAt (J : P → SmoothAlmostComplexStructure I M)
    (α : M) (p : P × E) :
    almostComplexInChartAt I α (fun z ↦ (J z).almostComplexStructureAt) p =
      (J p.1).inChart α p.2 := by
  rw [almostComplexInChartAt, SmoothAlmostComplexStructure.inChart_def,
    SmoothAlmostComplexStructure.toContinuousLinearMap_almostComplexStructureAt]

/-- A smooth almost complex structure `J₀`, as a family constant over a normed space `Q` of
parameters, such as the domain `ℝ × ℝ`, is `Cⁿ` in the chart at every point. -/
theorem contDiffOn_almostComplexInChartAt_const (J₀ : SmoothAlmostComplexStructure I M) (α : M)
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ∞} :
    ContDiffOn ℝ n (almostComplexInChartAt I α fun (_ : Q) ↦ J₀.almostComplexStructureAt)
      (univ ×ˢ (extChartAt I α).target) := by
  refine (((J₀.contDiffOn_inChart α).of_le (by exact_mod_cast le_top)).comp
    (contDiff_snd.contDiffOn (s := univ ×ˢ (extChartAt I α).target))
    fun p hp ↦ hp.2).congr fun p _ ↦ ?_
  simp

/-- **A jointly regular family of structures is regular in a chart.** Let `J_q(x)` be structures
on the tangent spaces of `M`, depending on a point `q` of a normed space `Q`, such as the domain
`ℝ × ℝ` of the Floer equation or a space of parameters times it, and let the section
`(q, x) ↦ J_q(x)` of the tangent endomorphism bundle be jointly `Cⁿ` at every point of `U × M` for
a set `U ⊆ Q`. Then the family read in the chart at `α` is `Cⁿ` on `U × (extChartAt I α).target`.
Unlike `ContMDiffAlmostComplexStructureFamily.contDiffOn_inChart`, the family need only be regular
over `U`, as are the structures of families of punctured domains. -/
theorem contDiffOn_almostComplexInChartAt {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {U : Set Q} {J : Q → (x : M) → AlmostComplexStructure (TangentSpace I x)} {n : ℕ∞}
    (hJ : ∀ q ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, Q).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : Q × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
        (J p.1 p.2).toLinearMap.toContinuousLinearMap) (q, x))
    (α : M) :
    ContDiffOn ℝ n (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target) :=
  -- In the trivialization at `α`, the section is the family in tangent coordinates.
  (Manifold.contDiffOn_trivializationAt_extChartAt_symm_prod (V := fun x : M ↦
      TangentSpace I x →L[ℝ] TangentSpace I x)
    (σ := fun q x ↦ (J q x).toLinearMap.toContinuousLinearMap)
    (fun _ hw ↦ by simpa using TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hw)
    hJ).congr fun _ _ ↦ by rw [almostComplexInChartAt, hom_trivializationAt_apply]

/-- **A jointly regular family of smooth structures is regular in a chart.** For smooth almost
complex structures `J q` depending on a point `q` of a normed space `Q`, whose endomorphism
sections form a section `(q, x) ↦ J q x` of the tangent endomorphism bundle which is jointly `Cⁿ`
at every point of `U × M` for a set `U ⊆ Q`, the family read in the chart at `α` is `Cⁿ` on
`U × (extChartAt I α).target`. This is `TauCeti.Floer.contDiffOn_almostComplexInChartAt` for the
pointwise structures of `J`. -/
theorem contDiffOn_almostComplexInChartAt_almostComplexStructureAt {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {U : Set Q} {J : Q → SmoothAlmostComplexStructure I M}
    {n : ℕ∞}
    (hJ : ∀ q ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, Q).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : Q × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
        ((J p.1).toEndomorphism p.2)) (q, x))
    (α : M) :
    ContDiffOn ℝ n (almostComplexInChartAt I α fun q ↦ (J q).almostComplexStructureAt)
      (U ×ˢ (extChartAt I α).target) :=
  contDiffOn_almostComplexInChartAt (J := fun q ↦ (J q).almostComplexStructureAt)
    (fun q hq x ↦ (hJ q hq x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦
      congrArg (TotalSpace.mk' _ p.2)
        ((J p.1).toContinuousLinearMap_almostComplexStructureAt p.2))) α

/-- **Chart continuity of a parametrized family of almost complex structures.** If `J` is jointly
continuous on a set `W ⊆ P × ((ℝ × ℝ) × M)` as a map into the tangent endomorphism bundle for a
topological parameter space `P`, then its coordinate expression in the chart at `α` is jointly
continuous on the preimage of `W` in `P × ((ℝ × ℝ) × (extChartAt I α).target)`. -/
theorem continuousOn_almostComplexInChartAt {P : Type*} [TopologicalSpace P] (α : M)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × ((ℝ × ℝ) × M))}
    (hJ : ContinuousOn (fun q : P × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2
      (J q.1 q.2.1 q.2.2).toLinearMap.toContinuousLinearMap) W) :
    ContinuousOn (fun q : P × ((ℝ × ℝ) × E) ↦ almostComplexInChartAt I α (J q.1) q.2)
      {q | q.2.2 ∈ (extChartAt I α).target ∧ (q.1, (q.2.1, (extChartAt I α).symm q.2.2)) ∈ W} :=
  ((Manifold.continuousOn_trivializationAt_extChartAt_symm_of_continuousOn (I := I) (F := E →L[ℝ] E)
    (V := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
    (σ := fun q : P × (ℝ × ℝ) ↦ fun x ↦ (J q.1 q.2 x).toLinearMap.toContinuousLinearMap)
    (W := {q : (P × (ℝ × ℝ)) × M | (q.1.1, (q.1.2, q.2)) ∈ W}) (α := α)
    (fun _ hw ↦ by simpa using TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hw)
    (hJ.comp (Homeomorph.prodAssoc P (ℝ × ℝ) M).continuous.continuousOn
      fun _ h ↦ h)).comp
    (Homeomorph.prodAssoc P (ℝ × ℝ) E).symm.continuous.continuousOn fun _ h ↦ h).congr
    fun _ _ ↦ by rw [Function.comp_apply, almostComplexInChartAt, hom_trivializationAt_apply]; rfl

/-- **Chart continuity of an uncurried parametrized family of almost complex structures.**
Reassociates `TauCeti.Floer.continuousOn_almostComplexInChartAt` along `Homeomorph.prodAssoc` so
that `J` appears uncurried on `(P × (ℝ × ℝ)) × E`. -/
theorem continuousOn_almostComplexInChartAt_uncurry {P : Type*} [TopologicalSpace P] (α : M)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × ((ℝ × ℝ) × M))}
    (hJ : ContinuousOn (fun q : P × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2
      (J q.1 q.2.1 q.2.2).toLinearMap.toContinuousLinearMap) W) :
    ContinuousOn (almostComplexInChartAt I α (Function.uncurry J))
      {q : (P × (ℝ × ℝ)) × E |
        q.2 ∈ (extChartAt I α).target ∧ (q.1.1, (q.1.2, (extChartAt I α).symm q.2)) ∈ W} :=
  ((continuousOn_almostComplexInChartAt α hJ).comp
    (Homeomorph.prodAssoc P (ℝ × ℝ) E).continuous.continuousOn
    (mapsTo_preimage _ _)).congr
    fun ⟨⟨p, z⟩, y⟩ _ ↦ almostComplexInChartAt_uncurry J p z y

/-- **Chart regularity of a parametrized family of almost complex structures.** If `J` is jointly
`Cⁿ` on a set `W ⊆ P × ((ℝ × ℝ) × M)` as a map into the tangent endomorphism bundle, then its
coordinate expression in the chart at `α` is jointly `Cⁿ` on the preimage of `W` in
`P × ((ℝ × ℝ) × (extChartAt I α).target)`. -/
theorem contDiffOn_almostComplexInChartAt_of_contMDiffOn {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : WithTop ℕ∞} (hn : n ≤ (⊤ : ℕ∞)) (α : M)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × ((ℝ × ℝ) × M))}
    (hJ : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q : P × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2
        (J q.1 q.2.1 q.2.2).toLinearMap.toContinuousLinearMap) W) :
    ContDiffOn ℝ n (fun q : P × ((ℝ × ℝ) × E) ↦ almostComplexInChartAt I α (J q.1) q.2)
      {q | q.2.2 ∈ (extChartAt I α).target ∧ (q.1, (q.2.1, (extChartAt I α).symm q.2.2)) ∈ W} := by
  have : IsManifold I n M := IsManifold.of_le (n := (⊤ : ℕ∞)) hn
  have : ContMDiffVectorBundle n (E →L[ℝ] E)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) I :=
    ContMDiffVectorBundle.of_le (B := M) (n := (⊤ : ℕ∞)) hn
  let a := Diffeomorph.prodAssocOfModels 𝓘(ℝ, P) 𝓘(ℝ, ℝ × ℝ) I P (ℝ × ℝ) M n
  have hJ' : ContMDiffOn (𝓘(ℝ, P × (ℝ × ℝ)).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q : (P × (ℝ × ℝ)) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
      {q | (q.1.1, (q.1.2, q.2)) ∈ W} :=
    (hJ.comp (a.contMDiff.comp
      (((contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff).comp contMDiff_fst).prodMk
        contMDiff_snd)).contMDiffOn
      fun _ h ↦ by
        rw [Set.mem_preimage, Function.comp_apply, Diffeomorph.prodAssocOfModels_apply]
        exact h).congr
      fun _ _ ↦ by
        dsimp only [a, Function.comp_apply]
        rw [Diffeomorph.prodAssocOfModels_apply]
        rfl
  exact ((Manifold.contDiffOn_trivializationAt_extChartAt_symm_of_contMDiffOn (I := I)
    (F := E →L[ℝ] E) (V := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (n := n)
    (σ := fun q : P × (ℝ × ℝ) ↦ fun x ↦ (J q.1 q.2 x).toLinearMap.toContinuousLinearMap)
    (α := α)
    (fun _ hw ↦ by simpa using TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hw)
    hJ').comp (contDiff_prodAssoc_symm (E := P) (F := ℝ × ℝ) (G := E)).contDiffOn
    fun _ h ↦ h).congr
    fun _ _ ↦ by rw [Function.comp_apply, almostComplexInChartAt, hom_trivializationAt_apply]; rfl

/-- **Chart regularity of an uncurried parametrized family of almost complex structures.**
Reassociates `TauCeti.Floer.contDiffOn_almostComplexInChartAt_of_contMDiffOn` along
`contDiff_prodAssoc` so that `J` appears uncurried on `(P × (ℝ × ℝ)) × E`. -/
theorem contDiffOn_almostComplexInChartAt_uncurry_of_contMDiffOn {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : WithTop ℕ∞} (hn : n ≤ (⊤ : ℕ∞)) (α : M)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × ((ℝ × ℝ) × M))}
    (hJ : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q : P × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2
        (J q.1 q.2.1 q.2.2).toLinearMap.toContinuousLinearMap) W) :
    ContDiffOn ℝ n (almostComplexInChartAt I α (Function.uncurry J))
      {q : (P × (ℝ × ℝ)) × E |
        q.2 ∈ (extChartAt I α).target ∧ (q.1.1, (q.1.2, (extChartAt I α).symm q.2)) ∈ W} :=
  ((contDiffOn_almostComplexInChartAt_of_contMDiffOn hn α hJ).comp
    (contDiff_prodAssoc (E := P) (F := ℝ × ℝ) (G := E)).contDiffOn
    (mapsTo_preimage _ _)).congr
    fun ⟨⟨p, z⟩, y⟩ _ ↦ almostComplexInChartAt_uncurry J p z y

end Floer

namespace SmoothTwoForm

variable {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M} {z : ℝ × ℝ} {α : M}

/-- The Hamiltonian vector field of a family of Hamiltonians `K(z)`, read in the chart at `α`: at
`(z, y)`, the vector `X_{K(z)}(x)` at `x = (extChartAt I α).symm y`, in the tangent coordinates of
the chart at `α`. Outside the chart target the value is junk. The parameter `z` ranges over any
type `Q`, such as the domain `ℝ × ℝ` of the Floer equation. -/
def hamiltonianVectorFieldInChartAt (ω : SmoothTwoForm I M) (α : M) {Q : Type*} (K : Q → M → ℝ)
    (p : Q × E) : E :=
  (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ ((extChartAt I α).symm p.2)
    (ω.hamiltonianVectorField (K p.1) ((extChartAt I α).symm p.2))

omit [FiniteDimensional ℝ E] in
/-- At a chart coordinate `y`, the Hamiltonian vector field in the chart is the tangent coordinate
of `X_{K(z)}` at `x = (extChartAt I α).symm y`. -/
theorem hamiltonianVectorFieldInChartAt_apply (ω : SmoothTwoForm I M) (α : M) {Q : Type*}
    (K : Q → M → ℝ) (z : Q) (y : E) :
    ω.hamiltonianVectorFieldInChartAt α K (z, y) =
      (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ ((extChartAt I α).symm y)
        (ω.hamiltonianVectorField (K z) ((extChartAt I α).symm y)) :=
  (rfl)

omit [FiniteDimensional ℝ E] in
/-- **The coordinate expression of `ω` on two vectors.** At a coordinate `y` in the target of the
chart at `α`, the coordinate expression of `ω` on vectors `a` and `b` is `ω_x(a', b')` at the point
`x = (extChartAt I α).symm y`, for the tangent vectors `a'` and `b'` at `x` with tangent coordinates
`a` and `b`. -/
theorem inChartAt_apply_eq_eval₂ (ω : SmoothTwoForm I M) {y : E}
    (hy : y ∈ (extChartAt I α).target) (a b : E) :
    RoughForm.inChartAt (ω : RoughForm I M ℝ 2) α y ![a, b] =
      SmoothBundleForm.eval₂ ω ((extChartAt I α).symm y)
        ((trivializationAt E (TangentSpace I) α).symmL ℝ ((extChartAt I α).symm y) a)
        ((trivializationAt E (TangentSpace I) α).symmL ℝ ((extChartAt I α).symm y) b) := by
  -- The coordinate expression of `ω` feeds it the vectors with the given tangent coordinates.
  have hS := TangentBundle.symmL_trivializationAt (I := I) (𝕜 := ℝ) (x₀ := α)
    (by simpa only [extChartAt_source] using (extChartAt I α).map_target hy)
  rw [(extChartAt I α).right_inv hy] at hS
  rw [RoughForm.inChartAt_apply, SmoothBundleForm.eval₂_apply, ← hS]
  congr 1
  funext i
  -- Each entry is `extChartAt_coe_symm` unfolded; the trivialization occurs in an instance
  -- argument of `symmL`, so it cannot be rewritten and `rfl` closes both goals.
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] in
/-- For a family `K_p(q)` of Hamiltonians depending on a parameter `p` and a point `q`, the
Hamiltonian vector field of the uncurried family read in the chart at `((p, q), y)` is that of the
family `K_p` read in the chart at `(q, y)`. -/
@[simp]
theorem hamiltonianVectorFieldInChartAt_uncurry (ω : SmoothTwoForm I M) (α : M) {P Q : Type*}
    (K : P → Q → M → ℝ) (p : P) (q : Q) (y : E) :
    ω.hamiltonianVectorFieldInChartAt α (Function.uncurry K) ((p, q), y) =
      ω.hamiltonianVectorFieldInChartAt α (K p) (q, y) :=
  (rfl)

omit [FiniteDimensional ℝ E] in
/-- For a family `K_p(q)` of Hamiltonians depending on a parameter `p`, the Hamiltonian vector field
of a single member `K_p` read in the chart is continuous wherever the vector field of the uncurried
family read in the chart is, at the parameter `p`. -/
theorem continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry {P Q : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] {K : P → Q → M → ℝ} {p : P} {S : Set (Q × E)}
    {T : Set ((P × Q) × E)}
    (hX : ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (Function.uncurry K)) T)
    (hS : MapsTo (fun q : Q × E ↦ ((p, q.1), q.2)) S T) :
    ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (K p)) S :=
  (hX.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn hS).congr
    fun _ _ ↦ (ω.hamiltonianVectorFieldInChartAt_uncurry α _ _ _ _).symm

omit [FiniteDimensional ℝ E] in
/-- The Hamiltonian vector field read in the chart of the constant family `(r, q) ↦ K q` over a
further parameter `r` is continuous wherever that of `K` is, after forgetting `r`. -/
theorem continuousOn_hamiltonianVectorFieldInChartAt_uncurry_const {Q R : Type*}
    [TopologicalSpace Q] [TopologicalSpace R] {K : Q → M → ℝ} {S : Set (Q × E)}
    {T : Set ((R × Q) × E)} (hX : ContinuousOn (ω.hamiltonianVectorFieldInChartAt α K) S)
    (hT : MapsTo (fun q : (R × Q) × E ↦ (q.1.2, q.2)) T S) :
    ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (Function.uncurry fun (_ : R) ↦ K)) T :=
  (hX.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn hT).congr
    fun _ _ ↦ ω.hamiltonianVectorFieldInChartAt_uncurry α _ _ _ _

omit [FiniteDimensional ℝ E] in
/-- The Hamiltonian vector field read in the chart of the constant family `(r, q) ↦ K q` over a
further parameter `r` is as regular as that of `K`, after forgetting `r`. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const {Q R : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R]
    {n : WithTop ℕ∞} {K : Q → M → ℝ} {S : Set (Q × E)} {T : Set ((R × Q) × E)}
    (hX : ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α K) S)
    (hT : MapsTo (fun q : (R × Q) × E ↦ (q.1.2, q.2)) T S) :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α (Function.uncurry fun (_ : R) ↦ K)) T :=
  (hX.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn hT).congr
    fun _ _ ↦ ω.hamiltonianVectorFieldInChartAt_uncurry α _ _ _ _

/-- **The Hamiltonian vector field in a chart is smooth.** For a nondegenerate two-form `ω` and a
family of Hamiltonians `K(z)`, depending on a point `z` of a normed space `Q` such as the domain
`ℝ × ℝ` of the Floer equation or a space of parameters times it, which is jointly `C^(n+1)` at
every point of `U × M` for a set `U ⊆ Q`, the Hamiltonian vector field of `K` read in the chart at
`α` is `C^n` on `U × (extChartAt I α).target`. With `n = 2` this is the regularity of the data
assumed by the compactness theorems for Floer solutions in a manifold. -/
theorem IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt (hω : ω.IsNondegenerate)
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {U : Set Q} {K : Q → M → ℝ} {n : ℕ∞}
    (hK : ∀ z ∈ U, ∀ x, ContMDiffAt (𝓘(ℝ, Q).prod I) 𝓘(ℝ) (n + 1) (Function.uncurry K) (z, x))
    (α : M) :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α K) (U ×ˢ (extChartAt I α).target) := by
  have hbase {w : E} (hw : w ∈ (extChartAt I α).target) :
      (extChartAt I α).symm w ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa using (extChartAt I α).map_target hw
  -- The Hamiltonian vector fields form a section of the tangent bundle which is `C^n` on `U × M`,
  -- and in the trivialization at `α` it is the vector field in tangent coordinates.
  refine (Manifold.contDiffOn_trivializationAt_extChartAt_symm_prod (V := TangentSpace I)
    (σ := fun z ↦ ω.hamiltonianVectorField (K z)) (fun _ ↦ hbase) fun z hz x ↦
      hω.contMDiffAt_hamiltonianVectorField_uncurry (n := n) (by exact_mod_cast le_top)
        (hK z hz x)).congr fun p hp ↦ ?_
  rw [hamiltonianVectorFieldInChartAt_apply]
  exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ (hbase hp.2) _

omit [FiniteDimensional ℝ E] in
/-- The Hamiltonian vector field of the zero Hamiltonian, read in a chart, vanishes. -/
@[simp]
theorem hamiltonianVectorFieldInChartAt_zero (ω : SmoothTwoForm I M) (α : M) {Q : Type*} :
    ω.hamiltonianVectorFieldInChartAt α (fun (_ : Q) _ ↦ 0) = 0 := by
  funext ⟨z, y⟩
  rw [hamiltonianVectorFieldInChartAt_apply, hamiltonianVectorField_const]
  exact map_zero _

omit [FiniteDimensional ℝ E] in
/-- The Hamiltonian vector field of the zero Hamiltonian, read in a chart, is `Cⁿ` on every set. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_zero (ω : SmoothTwoForm I M) (α : M)
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : WithTop ℕ∞} {s : Set (Q × E)} :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α (fun (_ : Q) _ ↦ 0)) s := by
  rw [hamiltonianVectorFieldInChartAt_zero]
  exact contDiffOn_const

omit [FiniteDimensional ℝ E] in
/-- The pushforward by any map `e` of the Hamiltonian vector field of the zero Hamiltonian
vanishes, so it satisfies every bound `‖d e (X_K)‖ ≤ B` with `B = 0`. -/
theorem norm_mvfderiv_hamiltonianVectorField_zero_le_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ω : SmoothTwoForm I M) (e : M → F) (x : M) :
    ‖mvfderiv I e x (ω.hamiltonianVectorField (fun _ ↦ (0 : ℝ)) x)‖ ≤ 0 := by
  rw [hamiltonianVectorField_const, Pi.zero_apply, map_zero, norm_zero]

omit [FiniteDimensional ℝ E] in
/-- The Hamiltonian vector field of the rescaled Hamiltonian `ε K(c + ε w)`, read in a chart, is
`ε` times that of `K` at `c + ε w`. -/
theorem hamiltonianVectorFieldInChartAt_rescale (ω : SmoothTwoForm I M) (α : M)
    (K : ℝ × ℝ → M → ℝ) (c : ℝ × ℝ) (ε : ℝ) (w : ℝ × ℝ) (y : E) :
    ω.hamiltonianVectorFieldInChartAt α (fun w x ↦ ε * K (c + ε • w) x) (w, y) =
      ε • ω.hamiltonianVectorFieldInChartAt α K (c + ε • w, y) := by
  rw [hamiltonianVectorFieldInChartAt_apply, hamiltonianVectorFieldInChartAt_apply, ← map_smul]
  exact congrArg _ (ω.hamiltonianVectorField_const_smul (f := K (c + ε • w)) ε _)

/-- The bilinear forms `ω(·, J(z, x) ·)` of the structures `J(z, x)`, read in the chart at `α`: at
`(z, y)`, the form at the point `x = (extChartAt I α).symm y` with both arguments in the tangent
coordinates of the chart at `α` (`associatedBilinFormInChartAt_apply`). The structures are tamed
by `ω` at `x` exactly when this form is positive on nonzero vectors. It is continuous wherever the
structures in the chart are (`continuousOn_associatedBilinFormInChartAt`). Outside the chart target
the value is junk. -/
def associatedBilinFormInChartAt (ω : SmoothTwoForm I M) (α : M) {P : Type*}
    (J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)) (p : P × E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  ((compL ℝ E E ℝ).flip (Floer.almostComplexInChartAt I α J p)).comp
    (ContinuousAlternatingMap.flatL ℝ E ℝ (RoughForm.inChartAt (ω : RoughForm I M ℝ 2) α p.2))

/-- The form `ω(·, J ·)` in the chart evaluates the coordinate expression of `ω` on the first
vector and the image of the second under the structure read in the chart. -/
theorem associatedBilinFormInChartAt_apply_eq_inChartAt (ω : SmoothTwoForm I M) {P : Type*}
    (J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)) (p : P × E)
    (a b : E) :
    ω.associatedBilinFormInChartAt α J p a b =
      RoughForm.inChartAt (ω : RoughForm I M ℝ 2) α p.2
        ![a, Floer.almostComplexInChartAt I α J p b] := by
  simp only [associatedBilinFormInChartAt, comp_apply, flip_apply, compL_apply,
    ContinuousAlternatingMap.flatL_apply_apply]

/-- At a chart coordinate `y`, the form `ω(·, J ·)` in the chart evaluates `ω` at
`x = (extChartAt I α).symm y` on the tangent vectors with chart coordinates `a` and `b`, the
second one rotated by `J(z, x)`. -/
theorem associatedBilinFormInChartAt_apply (ω : SmoothTwoForm I M) {P : Type*}
    (J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)) (z : P) {y : E}
    (hy : y ∈ (extChartAt I α).target) (a b : E) :
    ω.associatedBilinFormInChartAt α J (z, y) a b =
      SmoothBundleForm.eval₂ ω ((extChartAt I α).symm y)
        ((trivializationAt E (TangentSpace I) α).symmL ℝ ((extChartAt I α).symm y) a)
        (J z ((extChartAt I α).symm y)
          ((trivializationAt E (TangentSpace I) α).symmL ℝ ((extChartAt I α).symm y) b)) := by
  have hx : (extChartAt I α).symm y ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hy
  rw [associatedBilinFormInChartAt_apply_eq_inChartAt, ω.inChartAt_apply_eq_eval₂ hy]
  -- The second vector is rotated by the structure read in the chart.
  exact congrArg _ ((congrArg _ (Floer.almostComplexInChartAt_apply z y b)).trans
    (Trivialization.symmL_continuousLinearMapAt _ hx _))

/-- At the chart image of a point `x` of the chart source, the form `ω(·, J ·)` in the chart,
evaluated on the chart coordinates of tangent vectors `v` and `w` at `x`, is `ω_x(v, J(z, x) w)`. -/
theorem associatedBilinFormInChartAt_extChartAt (ω : SmoothTwoForm I M) {P : Type*}
    (J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)) (z : P) {x : M}
    (hx : x ∈ (extChartAt I α).source) (v w : TangentSpace I x) :
    ω.associatedBilinFormInChartAt α J (z, extChartAt I α x)
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x v)
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x w) =
      SmoothBundleForm.eval₂ ω x v (J z x w) := by
  have hxT : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source hx
  have h := ω.associatedBilinFormInChartAt_apply J z ((extChartAt I α).map_source hx)
    ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x v)
    ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ x w)
  rwa [(extChartAt I α).left_inv hx, Trivialization.symmL_continuousLinearMapAt _ hxT,
    Trivialization.symmL_continuousLinearMapAt _ hxT] at h

/-- The form `ω(·, J ·)` in the chart is continuous on every set of pairs `(z, y)` with `y` in the
chart target on which the structures in the chart are continuous. -/
theorem continuousOn_associatedBilinFormInChartAt {ω : SmoothTwoForm I M} {P : Type*}
    [TopologicalSpace P] {J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {S : Set (P × E)}
    (hS : ∀ p ∈ S, p.2 ∈ (extChartAt I α).target)
    (hJ : ContinuousOn (Floer.almostComplexInChartAt I α J) S) :
    ContinuousOn (ω.associatedBilinFormInChartAt α J) S :=
  ((compL ℝ E E ℝ).flip.continuous.comp_continuousOn hJ).clm_comp
    ((ContinuousAlternatingMap.flatL ℝ E ℝ).continuous.comp_continuousOn
      ((ω.isSmoothForm.continuousOn_inChartAt α).comp continuousOn_snd hS))

/-- The Hamiltonian one-form `X_K = ds ⊗ X_{K_s} + dt ⊗ X_{K_t}` of a perturbation
`K = K_s ds + K_t dt`, read in the chart at `α`: at `(z, y)` it sends a tangent vector `(a, b)` of
the domain to `a X_{K_s} + b X_{K_t}`, with the Hamiltonian vector fields read in the chart. This is
the one-form of the coordinate Floer equation solved by the coordinate expressions of solutions
(in the namespace `TauCeti.SmoothTwoForm`,
`isComplexLinearMap_perturbedMFDeriv_iff_fderiv_extChartAt_comp_stdComplexLineImag_sub`). -/
def hamiltonianOneFormInChartAt (ω : SmoothTwoForm I M) (α : M) {Q : Type*} (Ks Kt : Q → M → ℝ)
    (p : Q × E) : ℝ × ℝ →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorFieldInChartAt α Ks p) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorFieldInChartAt α Kt p)

omit [FiniteDimensional ℝ E] in
theorem hamiltonianOneFormInChartAt_apply (ω : SmoothTwoForm I M) (α : M) {Q : Type*}
    (Ks Kt : Q → M → ℝ) (p : Q × E) (v : ℝ × ℝ) :
    ω.hamiltonianOneFormInChartAt α Ks Kt p v =
      v.1 • ω.hamiltonianVectorFieldInChartAt α Ks p +
        v.2 • ω.hamiltonianVectorFieldInChartAt α Kt p :=
  (rfl)

omit [FiniteDimensional ℝ E] in
@[simp]
theorem hamiltonianOneFormInChartAt_stdComplexLineReal (ω : SmoothTwoForm I M) (α : M)
    {Q : Type*} (Ks Kt : Q → M → ℝ) (p : Q × E) :
    ω.hamiltonianOneFormInChartAt α Ks Kt p stdComplexLineReal =
      ω.hamiltonianVectorFieldInChartAt α Ks p := by
  simp [hamiltonianOneFormInChartAt_apply]

omit [FiniteDimensional ℝ E] in
@[simp]
theorem hamiltonianOneFormInChartAt_stdComplexLineImag (ω : SmoothTwoForm I M) (α : M)
    {Q : Type*} (Ks Kt : Q → M → ℝ) (p : Q × E) :
    ω.hamiltonianOneFormInChartAt α Ks Kt p stdComplexLineImag =
      ω.hamiltonianVectorFieldInChartAt α Kt p := by
  simp [hamiltonianOneFormInChartAt_apply]

omit [FiniteDimensional ℝ E] in
/-- For families `K_{s,p}`, `K_{t,p}` of Hamiltonians depending on a parameter `p`, the Hamiltonian
one-form of the uncurried families read in the chart at `((p, q), y)` is that of `K_p` read in the
chart at `(q, y)`. -/
@[simp]
theorem hamiltonianOneFormInChartAt_uncurry (ω : SmoothTwoForm I M) (α : M) {P Q : Type*}
    (Ks Kt : P → Q → M → ℝ) (p : P) (q : Q) (y : E) :
    ω.hamiltonianOneFormInChartAt α (Function.uncurry Ks) (Function.uncurry Kt) ((p, q), y) =
      ω.hamiltonianOneFormInChartAt α (Ks p) (Kt p) (q, y) :=
  (rfl)

omit [FiniteDimensional ℝ E] in
/-- The Hamiltonian one-form in a chart is as regular as the two Hamiltonian vector fields. -/
theorem contDiffOn_hamiltonianOneFormInChartAt {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {n : WithTop ℕ∞} {Ks Kt : Q → M → ℝ} {W : Set (Q × E)}
    (hXs : ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α Ks) W)
    (hXt : ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α Kt) W) :
    ContDiffOn ℝ n (ω.hamiltonianOneFormInChartAt α Ks Kt) W :=
  (contDiffOn_const.smulRight hXs).add (contDiffOn_const.smulRight hXt)

omit [FiniteDimensional ℝ E] in
/-- **Chart continuity of a parametrized family of Hamiltonian vector fields.** If the Hamiltonian
vector fields of `K` form a jointly continuous map into `TangentBundle I M` on
`W ⊆ P × ((ℝ × ℝ) × M)` for a topological parameter space `P`, then their coordinate expressions in
the chart at `α` are jointly continuous on the preimage of `W` in
`P × ((ℝ × ℝ) × (extChartAt I α).target)`. -/
theorem continuousOn_hamiltonianVectorFieldInChartAt {P : Type*} [TopologicalSpace P]
    (ω : SmoothTwoForm I M) (α : M) {K : P → ℝ × ℝ → M → ℝ} {W : Set (P × ((ℝ × ℝ) × M))}
    (hX : ContinuousOn (fun q : P × ((ℝ × ℝ) × M) ↦
      (⟨q.2.2, ω.hamiltonianVectorField (K q.1 q.2.1) q.2.2⟩ : TangentBundle I M)) W) :
    ContinuousOn (fun q : P × ((ℝ × ℝ) × E) ↦ ω.hamiltonianVectorFieldInChartAt α (K q.1) q.2)
      {q | q.2.2 ∈ (extChartAt I α).target ∧ (q.1, (q.2.1, (extChartAt I α).symm q.2.2)) ∈ W} :=
  ((Manifold.continuousOn_trivializationAt_extChartAt_symm_of_continuousOn (I := I)
    (V := TangentSpace I) (σ := fun q : P × (ℝ × ℝ) ↦ ω.hamiltonianVectorField (K q.1 q.2))
    (W := {q : (P × (ℝ × ℝ)) × M | (q.1.1, (q.1.2, q.2)) ∈ W}) (α := α)
    (fun _ hw ↦ TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hw)
    (hX.comp (Homeomorph.prodAssoc P (ℝ × ℝ) M).continuous.continuousOn
      fun _ h ↦ h)).comp
    (Homeomorph.prodAssoc P (ℝ × ℝ) E).symm.continuous.continuousOn fun _ h ↦ h).congr
    fun _ hq ↦ by
      rw [Function.comp_apply, hamiltonianVectorFieldInChartAt_apply]
      exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _
        (TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hq.1) _

omit [FiniteDimensional ℝ E] in
/-- **Chart continuity of an uncurried parametrized family of Hamiltonian vector fields.**
Reassociates `TauCeti.SmoothTwoForm.continuousOn_hamiltonianVectorFieldInChartAt` along
`Homeomorph.prodAssoc` so that `K` appears uncurried on `(P × (ℝ × ℝ)) × E`. -/
theorem continuousOn_hamiltonianVectorFieldInChartAt_uncurry {P : Type*} [TopologicalSpace P]
    (ω : SmoothTwoForm I M) (α : M) {K : P → ℝ × ℝ → M → ℝ} {W : Set (P × ((ℝ × ℝ) × M))}
    (hX : ContinuousOn (fun q : P × ((ℝ × ℝ) × M) ↦
      (⟨q.2.2, ω.hamiltonianVectorField (K q.1 q.2.1) q.2.2⟩ : TangentBundle I M)) W) :
    ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (Function.uncurry K))
      {q : (P × (ℝ × ℝ)) × E |
        q.2 ∈ (extChartAt I α).target ∧ (q.1.1, (q.1.2, (extChartAt I α).symm q.2)) ∈ W} :=
  ((ω.continuousOn_hamiltonianVectorFieldInChartAt α hX).comp
    (Homeomorph.prodAssoc P (ℝ × ℝ) E).continuous.continuousOn
    (mapsTo_preimage _ _)).congr
    fun ⟨⟨p, z⟩, y⟩ _ ↦ ω.hamiltonianVectorFieldInChartAt_uncurry α K p z y

omit [FiniteDimensional ℝ E] in
/-- **Chart regularity of a parametrized family of Hamiltonian vector fields.** If the Hamiltonian
vector fields of `K` form a jointly `Cⁿ` map into `TangentBundle I M` on `W ⊆ P × ((ℝ × ℝ) × M)`,
then their coordinate expressions in the chart at `α` are jointly `Cⁿ` on the preimage of `W` in
`P × ((ℝ × ℝ) × (extChartAt I α).target)`. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {n : WithTop ℕ∞} (hn : n ≤ (⊤ : ℕ∞)) (ω : SmoothTwoForm I M) (α : M)
    {K : P → ℝ × ℝ → M → ℝ} {W : Set (P × ((ℝ × ℝ) × M))}
    (hX : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod I)) I.tangent n
      (fun q : P × ((ℝ × ℝ) × M) ↦
        (⟨q.2.2, ω.hamiltonianVectorField (K q.1 q.2.1) q.2.2⟩ : TangentBundle I M)) W) :
    ContDiffOn ℝ n (fun q : P × ((ℝ × ℝ) × E) ↦ ω.hamiltonianVectorFieldInChartAt α (K q.1) q.2)
      {q | q.2.2 ∈ (extChartAt I α).target ∧ (q.1, (q.2.1, (extChartAt I α).symm q.2.2)) ∈ W} := by
  have : IsManifold I n M := IsManifold.of_le (n := (⊤ : ℕ∞)) hn
  have : ContMDiffVectorBundle n E (TangentSpace I) I :=
    ContMDiffVectorBundle.of_le (B := M) (n := (⊤ : ℕ∞)) hn
  let a := Diffeomorph.prodAssocOfModels 𝓘(ℝ, P) 𝓘(ℝ, ℝ × ℝ) I P (ℝ × ℝ) M n
  have hX' : ContMDiffOn (𝓘(ℝ, P × (ℝ × ℝ)).prod I) I.tangent n
      (fun q : (P × (ℝ × ℝ)) × M ↦
        (⟨q.2, ω.hamiltonianVectorField (K q.1.1 q.1.2) q.2⟩ : TangentBundle I M))
      {q | (q.1.1, (q.1.2, q.2)) ∈ W} :=
    (hX.comp (a.contMDiff.comp
      (((contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff).comp contMDiff_fst).prodMk
        contMDiff_snd)).contMDiffOn
      fun _ h ↦ by
        rw [Set.mem_preimage, Function.comp_apply, Diffeomorph.prodAssocOfModels_apply]
        exact h).congr
      fun _ _ ↦ by
        dsimp only [a, Function.comp_apply]
        rw [Diffeomorph.prodAssocOfModels_apply]
  exact ((Manifold.contDiffOn_trivializationAt_extChartAt_symm_of_contMDiffOn (I := I)
    (V := TangentSpace I) (n := n)
    (σ := fun q : P × (ℝ × ℝ) ↦ ω.hamiltonianVectorField (K q.1 q.2)) (α := α)
    (fun _ hw ↦ TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hw) hX').comp
    (contDiff_prodAssoc_symm (E := P) (F := ℝ × ℝ) (G := E)).contDiffOn fun _ h ↦ h).congr
    fun _ hq ↦ by
      rw [Function.comp_apply, hamiltonianVectorFieldInChartAt_apply]
      exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _
        (TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hq.1) _

omit [FiniteDimensional ℝ E] in
/-- **Chart regularity of an uncurried parametrized family of Hamiltonian vector fields.**
Reassociates `TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt` along
`contDiff_prodAssoc` so that `K` appears uncurried on `(P × (ℝ × ℝ)) × E`. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_uncurry {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {n : WithTop ℕ∞} (hn : n ≤ (⊤ : ℕ∞)) (ω : SmoothTwoForm I M) (α : M)
    {K : P → ℝ × ℝ → M → ℝ} {W : Set (P × ((ℝ × ℝ) × M))}
    (hX : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod I)) I.tangent n
      (fun q : P × ((ℝ × ℝ) × M) ↦
        (⟨q.2.2, ω.hamiltonianVectorField (K q.1 q.2.1) q.2.2⟩ : TangentBundle I M)) W) :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α (Function.uncurry K))
      {q : (P × (ℝ × ℝ)) × E |
        q.2 ∈ (extChartAt I α).target ∧ (q.1.1, (q.1.2, (extChartAt I α).symm q.2)) ∈ W} :=
  ((ω.contDiffOn_hamiltonianVectorFieldInChartAt hn α hX).comp
    (contDiff_prodAssoc (E := P) (F := ℝ × ℝ) (G := E)).contDiffOn
    (mapsTo_preimage _ _)).congr
    fun ⟨⟨p, z⟩, y⟩ _ ↦ ω.hamiltonianVectorFieldInChartAt_uncurry α K p z y

omit [FiniteDimensional ℝ E] in
/-- **The perturbed derivative in a chart.** In the tangent coordinates of the chart at `α`, the
perturbed derivative `du - X_K` of a map `u` into the chart source is the derivative of its
coordinate expression `extChartAt I α ∘ u` minus the Hamiltonian vector fields read in the
chart. -/
theorem continuousLinearMapAt_perturbedMFDeriv_apply (ω : SmoothTwoForm I M)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z) (hz : u z ∈ (extChartAt I α).source)
    (v : ℝ × ℝ) :
    (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ (u z)
        (ω.perturbedMFDeriv Ks Kt u z v) =
      fderiv ℝ (extChartAt I α ∘ u) z v -
        v.1 • ω.hamiltonianVectorFieldInChartAt α Ks (z, extChartAt I α (u z)) -
        v.2 • ω.hamiltonianVectorFieldInChartAt α Kt (z, extChartAt I α (u z)) := by
  rw [hamiltonianVectorFieldInChartAt_apply, hamiltonianVectorFieldInChartAt_apply,
    (extChartAt I α).left_inv hz, hu.continuousAt.fderiv_extChartAt_comp_apply hz,
    ← TangentBundle.continuousLinearMapAt_trivializationAt (by rwa [← extChartAt_source I]),
    perturbedMFDeriv_apply, map_sub, map_sub, map_smul, map_smul]
  -- The two sides differ only in the identification of `TangentSpace 𝓘(ℝ, E)` with `E`.
  rfl

/-- **The Floer equation in a chart.** Let `u` be differentiable at `z`, with `u z` in the source
of the chart at `α`. Then `u` solves the Floer equation `∂ₛu - X_{K_s} + J (∂ₜu - X_{K_t}) = 0` at
`z` exactly when its coordinate expression `v = extChartAt I α ∘ u` solves the coordinate Floer
equation `∂ₜv - X_{K_t} = J (∂ₛv - X_{K_s})` at `z`, where `J` and the Hamiltonian vector fields
are read in the chart. -/
theorem isComplexLinearMap_perturbedMFDeriv_iff_fderiv_extChartAt_comp_stdComplexLineImag_sub
    (ω : SmoothTwoForm I M) (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z)
    (hz : u z ∈ (extChartAt I α).source) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap ↔
      fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineImag -
          ω.hamiltonianVectorFieldInChartAt α Kt (z, extChartAt I α (u z)) =
        Floer.almostComplexInChartAt I α J (z, extChartAt I α (u z))
          (fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineReal -
            ω.hamiltonianVectorFieldInChartAt α Ks (z, extChartAt I α (u z))) := by
  have hb : u z ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source hz
  have hre := ω.continuousLinearMapAt_perturbedMFDeriv_apply (Ks := Ks) (Kt := Kt) hu hz
    stdComplexLineReal
  have him := ω.continuousLinearMapAt_perturbedMFDeriv_apply (Ks := Ks) (Kt := Kt) hu hz
    stdComplexLineImag
  simp only [stdComplexLineReal_fst, stdComplexLineReal_snd, stdComplexLineImag_fst,
    stdComplexLineImag_snd, zero_smul, one_smul, sub_zero] at hre him
  rw [isComplexLinearMap_stdComplexLine_iff, ← hre, ← him, Floer.almostComplexInChartAt_apply,
    (extChartAt I α).left_inv hz, Trivialization.symmL_continuousLinearMapAt _ hb]
  simp only [ContinuousLinearMap.coe_coe]
  -- The tangent coordinates of the chart are injective on the fibre over `u z`.
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have h' := congrArg ((trivializationAt E (TangentSpace I) α).symmL ℝ (u z)) h
  rwa [Trivialization.symmL_continuousLinearMapAt _ hb,
    Trivialization.symmL_continuousLinearMapAt _ hb] at h'

/-- **Floer solutions in a chart solve the coordinate Floer equation.** Let `u` be `Cⁿ`, `n ≠ 0`,
on an open set `U`, with values in the source of the chart at `α`, and solve the Floer equation for
`J(z, u)` on `U`. Then its coordinate expression `v = extChartAt I α ∘ u` is `Cⁿ` on `U` and solves
the coordinate Floer equation `∂ₜv - X(z, v) i = J(z, v) (∂ₛv - X(z, v) 1)` on `U`, for the
structure `J` and the Hamiltonian one-form `X` of `K_s ds + K_t dt` read in the chart. -/
theorem contDiffOn_extChartAt_comp_and_fderiv_stdComplexLineImag_sub (ω : SmoothTwoForm I M)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {n : WithTop ℕ∞}
    [IsManifold I n M] {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u U)
    (hn : n ≠ 0) (hus : MapsTo u U (extChartAt I α).source)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) :
    ContDiffOn ℝ n (extChartAt I α ∘ u) U ∧ ∀ z ∈ U,
      fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineImag -
          ω.hamiltonianOneFormInChartAt α Ks Kt (z, (extChartAt I α ∘ u) z) stdComplexLineImag =
        Floer.almostComplexInChartAt I α J (z, (extChartAt I α ∘ u) z)
          (fderiv ℝ (extChartAt I α ∘ u) z stdComplexLineReal -
            ω.hamiltonianOneFormInChartAt α Ks Kt (z, (extChartAt I α ∘ u) z)
              stdComplexLineReal) := by
  refine ⟨contMDiffOn_iff_contDiffOn.1 <| (contMDiffOn_extChartAt (n := n)).comp hu
    fun z hz ↦ by rw [mem_preimage, ← extChartAt_source I]; exact hus hz, fun z hz ↦ ?_⟩
  simpa only [hamiltonianOneFormInChartAt_stdComplexLineReal,
    hamiltonianOneFormInChartAt_stdComplexLineImag, Function.comp_apply] using
    (ω.isComplexLinearMap_perturbedMFDeriv_iff_fderiv_extChartAt_comp_stdComplexLineImag_sub
      ((hu.mdifferentiableOn hn).mdifferentiableAt (hU.mem_nhds hz)) (hus hz)).1
      (hfl z hz)

omit [FiniteDimensional ℝ E] in
/-- **Continuity of a Hamiltonian vector field at a point from its reading in one chart.** On a
boundaryless manifold, let the Hamiltonian vector field of a family of Hamiltonians `K(z)`, read in
the chart at `x₀`, be continuous on `U × (extChartAt I x₀).target` for an open set `U` of the
domain. Then `(z, x) ↦ X_{K(z)}(x)` is continuous at `(z₀, x₀)` for `z₀ ∈ U`, as a map into the
tangent bundle. -/
theorem continuousAt_hamiltonianVectorField_of_continuousOn_inChartAt [I.Boundaryless]
    (ω : SmoothTwoForm I M) {K : ℝ × ℝ → M → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ U) {x₀ : M}
    (hK : ContinuousOn (ω.hamiltonianVectorFieldInChartAt x₀ K) (U ×ˢ (extChartAt I x₀).target)) :
    ContinuousAt (fun p : (ℝ × ℝ) × M ↦
      (⟨p.2, ω.hamiltonianVectorField (K p.1) p.2⟩ : TangentBundle I M)) (z₀, x₀) := by
  refine (FiberBundle.continuousAt_totalSpace E _).2 ⟨continuousAt_snd, ?_⟩
  -- Near `(z₀, x₀)`, the fibre coordinate in the trivialization at `x₀` is the vector field read
  -- in the chart at `x₀`.
  have hev : (fun p : (ℝ × ℝ) × M ↦ ω.hamiltonianVectorFieldInChartAt x₀ K
      (p.1, extChartAt I x₀ p.2)) =ᶠ[𝓝 (z₀, x₀)] fun p ↦
      (trivializationAt E (TangentSpace I) x₀ ⟨p.2, ω.hamiltonianVectorField (K p.1) p.2⟩).2 := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) x₀)]
      with p hp
    rw [hamiltonianVectorFieldInChartAt_apply, (extChartAt I x₀).left_inv hp,
      Trivialization.continuousLinearMapAt_apply_of_mem]
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  refine ContinuousAt.congr ?_ hev
  exact (hK.continuousAt ((hU.prod (isOpen_extChartAt_target x₀)).mem_nhds
    ⟨hz₀, mem_extChartAt_target x₀⟩)).comp
    (continuousAt_fst.prodMk ((continuousAt_extChartAt (I := I) x₀).comp continuousAt_snd))

omit [FiniteDimensional ℝ E] in
/-- **Continuity of a Hamiltonian vector field from its chart readings.** On a boundaryless
manifold, let the Hamiltonian vector field of a family of Hamiltonians `K(z)`, read in the chart at
every point `α`, be continuous on `U × (extChartAt I α).target` for an open set `U` of the domain.
Then `(z, x) ↦ X_{K(z)}(x)` is continuous on `U × M` as a map into the tangent bundle. -/
theorem continuousOn_hamiltonianVectorField_of_continuousOn_inChartAt [I.Boundaryless]
    (ω : SmoothTwoForm I M) {K : ℝ × ℝ → M → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hK : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α K)
      (U ×ˢ (extChartAt I α).target)) :
    ContinuousOn (fun p : (ℝ × ℝ) × M ↦
      (⟨p.2, ω.hamiltonianVectorField (K p.1) p.2⟩ : TangentBundle I M)) (U ×ˢ univ) := by
  rintro ⟨z₀, x₀⟩ ⟨hz₀, -⟩
  exact (ω.continuousAt_hamiltonianVectorField_of_continuousOn_inChartAt hU hz₀
    (hK x₀)).continuousWithinAt

omit [FiniteDimensional ℝ E] in
/-- **Continuity of the Floer energy density from chart readings.** On a boundaryless manifold, if
`u` is `C¹` on an open set `U` of the domain and the Hamiltonian vector fields of `K_s` and `K_t`,
read in the chart at every point `α`, are continuous on `U × (extChartAt I α).target`, then the
Floer energy density of `u` is continuous on `U`. -/
theorem continuousOn_floerEnergyDensity_of_continuousOn_inChartAt [I.Boundaryless]
    (ω : SmoothTwoForm I M) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target)) :
    ContinuousOn (ω.floerEnergyDensity Ks Kt u) U :=
  ω.continuousOn_floerEnergyDensity hU hu
    (ω.continuousOn_hamiltonianVectorField_of_continuousOn_inChartAt hU hXs)
    (ω.continuousOn_hamiltonianVectorField_of_continuousOn_inChartAt hU hXt)

end SmoothTwoForm

section ChartTransport

variable {P P' E' : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P']
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

namespace Floer

/-- Product linear equivalence transporting parameters, domain coordinates, and model-space chart
coordinates along `LP.symm`, `Complex.equivRealProdCLM`, and `L.symm`. -/
def _root_.ContinuousLinearEquiv.chartTransportEquiv (LP : P ≃L[ℝ] P') (L : E ≃L[ℝ] E') :
    (P' × (ℂ × E')) ≃L[ℝ] (P × ((ℝ × ℝ) × E)) :=
  LP.symm.prodCongr (Complex.equivRealProdCLM.prodCongr L.symm)

omit [FiniteDimensional ℝ E] in
/-- Evaluating `chartTransportEquiv` applies `LP.symm`, `Complex.equivRealProdCLM`, and `L.symm`
componentwise. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.chartTransportEquiv_apply (LP : P ≃L[ℝ] P') (L : E ≃L[ℝ] E')
    (q : P' × (ℂ × E')) :
    LP.chartTransportEquiv L q = (LP.symm q.1, (Complex.equivRealProdCLM q.2.1, L.symm q.2.2)) := by
  simp [ContinuousLinearEquiv.chartTransportEquiv]

/-- Almost complex structures `J` read in the chart at `α` and transported along linear
equivalences `LP : P ≃L[ℝ] P'` on the parameter space and `L : E ≃L[ℝ] E'` on the model space,
together with `Complex.equivRealProdCLM` on the domain. -/
def _root_.ModelWithCorners.transportedAlmostComplexInChartAt (I : ModelWithCorners ℝ E H)
    [IsManifold I (⊤ : ℕ∞) M] (α : M) (LP : P ≃L[ℝ] P') (L : E ≃L[ℝ] E')
    (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (p' : P') (q' : ℂ × E') : E' →L[ℝ] E' :=
  L.toContinuousLinearMap.comp
    ((almostComplexInChartAt I α (J (LP.symm p'))
      (Complex.equivRealProdCLM q'.1, L.symm q'.2)).comp L.symm.toContinuousLinearMap)

/-- Evaluating `transportedAlmostComplexInChartAt` conjugates `almostComplexInChartAt` by `L`. -/
@[simp]
theorem transportedAlmostComplexInChartAt_apply (α : M) (LP : P ≃L[ℝ] P') (L : E ≃L[ℝ] E')
    (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (p' : P') (q' : ℂ × E') (v : E') :
    I.transportedAlmostComplexInChartAt α LP L J p' q' v =
      L (almostComplexInChartAt I α (J (LP.symm p'))
        (Complex.equivRealProdCLM q'.1, L.symm q'.2) (L.symm v)) :=
  (rfl)

/-- On the chart target, `transportedAlmostComplexInChartAt` squares to `-1`. -/
theorem transportedAlmostComplexInChartAt_apply_apply (α : M) (LP : P ≃L[ℝ] P') (L : E ≃L[ℝ] E')
    (J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (p' : P') {q' : ℂ × E'} (hq' : L.symm q'.2 ∈ (extChartAt I α).target) (v : E') :
    I.transportedAlmostComplexInChartAt α LP L J p' q'
        (I.transportedAlmostComplexInChartAt α LP L J p' q' v) = -v := by
  simp only [transportedAlmostComplexInChartAt_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [almostComplexInChartAt_apply_apply hq', map_neg, ContinuousLinearEquiv.apply_symm_apply]

/-- Joint `C^n` regularity of `transportedAlmostComplexInChartAt` on the lifted open window
when `J` is jointly `C^n` on `W`. -/
theorem contDiffOn_transportedAlmostComplexInChartAt {n : WithTop ℕ∞} (hn : n ≤ (⊤ : ℕ∞))
    (α : M) (LP : P ≃L[ℝ] P') (L : E ≃L[ℝ] E')
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × ((ℝ × ℝ) × M))}
    (hJ : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun q : P × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2
        (J q.1 q.2.1 q.2.2).toLinearMap.toContinuousLinearMap) W) :
    ContDiffOn ℝ n (Function.uncurry (I.transportedAlmostComplexInChartAt α LP L J))
      {q : P' × (ℂ × E') | L.symm q.2.2 ∈ (extChartAt I α).target ∧
        (LP.symm q.1, (Complex.equivRealProdCLM q.2.1, (extChartAt I α).symm (L.symm q.2.2))) ∈
          W} :=
  contDiffOn_const.clm_comp
    (((contDiffOn_almostComplexInChartAt_of_contMDiffOn hn α hJ).comp
      (LP.chartTransportEquiv L).contDiff.contDiffOn (mapsTo_preimage _ _)).clm_comp
      contDiffOn_const)

end Floer

namespace SmoothTwoForm

/-- Hamiltonian one-form `X_K` read in the chart at `α` and transported along linear
equivalences `LP : P ≃L[ℝ] P'` and `L : E ≃L[ℝ] E'`, and `Complex.equivRealProdCLM`. -/
def transportedHamiltonianOneFormInChartAt (ω : SmoothTwoForm I M) (α : M)
    (LP : P ≃L[ℝ] P') (L : E ≃L[ℝ] E') (Ks Kt : P → ℝ × ℝ → M → ℝ)
    (p' : P') (q' : ℂ × E') : ℂ →L[ℝ] E' :=
  L.toContinuousLinearMap.comp
    ((ω.hamiltonianOneFormInChartAt α (Ks (LP.symm p')) (Kt (LP.symm p'))
      (Complex.equivRealProdCLM q'.1, L.symm q'.2)).comp
      Complex.equivRealProdCLM.toContinuousLinearMap)

omit [FiniteDimensional ℝ E] in
/-- Evaluating the transported Hamiltonian one-form on `1 : ℂ` gives the transported `s`-component
`L (X_{K_s})`. -/
@[simp]
theorem transportedHamiltonianOneFormInChartAt_one (ω : SmoothTwoForm I M) (α : M)
    (LP : P ≃L[ℝ] P') (L : E ≃L[ℝ] E') (Ks Kt : P → ℝ × ℝ → M → ℝ)
    (p' : P') (q' : ℂ × E') :
    ω.transportedHamiltonianOneFormInChartAt α LP L Ks Kt p' q' 1 =
      L (ω.hamiltonianVectorFieldInChartAt α (Ks (LP.symm p'))
        (Complex.equivRealProdCLM q'.1, L.symm q'.2)) := by
  simp [transportedHamiltonianOneFormInChartAt, hamiltonianOneFormInChartAt_apply]

omit [FiniteDimensional ℝ E] in
/-- Evaluating the transported Hamiltonian one-form on `I : ℂ` gives the transported `t`-component
`L (X_{K_t})`. -/
@[simp]
theorem transportedHamiltonianOneFormInChartAt_I (ω : SmoothTwoForm I M) (α : M)
    (LP : P ≃L[ℝ] P') (L : E ≃L[ℝ] E') (Ks Kt : P → ℝ × ℝ → M → ℝ)
    (p' : P') (q' : ℂ × E') :
    ω.transportedHamiltonianOneFormInChartAt α LP L Ks Kt p' q' Complex.I =
      L (ω.hamiltonianVectorFieldInChartAt α (Kt (LP.symm p'))
        (Complex.equivRealProdCLM q'.1, L.symm q'.2)) := by
  simp [transportedHamiltonianOneFormInChartAt, hamiltonianOneFormInChartAt_apply]

omit [FiniteDimensional ℝ E] in
/-- Joint `C^n` regularity of `transportedHamiltonianOneFormInChartAt` on the lifted open window
when the Hamiltonian vector fields of `Ks, Kt` are jointly `C^n` on `W`. -/
theorem contDiffOn_transportedHamiltonianOneFormInChartAt {n : WithTop ℕ∞} (hn : n ≤ (⊤ : ℕ∞))
    (ω : SmoothTwoForm I M) (α : M) (LP : P ≃L[ℝ] P') (L : E ≃L[ℝ] E')
    {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × ((ℝ × ℝ) × M))}
    (hXs : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod I)) I.tangent n
      (fun q : P × ((ℝ × ℝ) × M) ↦
        (⟨q.2.2, ω.hamiltonianVectorField (Ks q.1 q.2.1) q.2.2⟩ : TangentBundle I M)) W)
    (hXt : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod I)) I.tangent n
      (fun q : P × ((ℝ × ℝ) × M) ↦
        (⟨q.2.2, ω.hamiltonianVectorField (Kt q.1 q.2.1) q.2.2⟩ : TangentBundle I M)) W) :
    ContDiffOn ℝ n (Function.uncurry (ω.transportedHamiltonianOneFormInChartAt α LP L Ks Kt))
      {q : P' × (ℂ × E') | L.symm q.2.2 ∈ (extChartAt I α).target ∧
        (LP.symm q.1, (Complex.equivRealProdCLM q.2.1, (extChartAt I α).symm (L.symm q.2.2))) ∈
          W} :=
  contDiffOn_const.clm_comp
    ((((contDiffOn_const.smulRight (ω.contDiffOn_hamiltonianVectorFieldInChartAt hn α hXs)).add
        (contDiffOn_const.smulRight (ω.contDiffOn_hamiltonianVectorFieldInChartAt hn α hXt))).comp
      (LP.chartTransportEquiv L).contDiff.contDiffOn (mapsTo_preimage _ _)).clm_comp
      contDiffOn_const)

/-- **Coordinate Floer equation under linear chart transport.** For any map `v : ℝ × ℝ → E`, its
transported coordinate expression `w = fun z ↦ L (v (Complex.equivRealProdCLM z))` satisfies the
transported Floer equation with data `(transportedAlmostComplexInChartAt,
transportedHamiltonianOneFormInChartAt)` at `y` if and only if `v` satisfies the chart Floer
equation at `Complex.equivRealProdCLM y`. -/
theorem transportedAlmostComplexInChartAt_fderiv_comp_equivRealProdCLM_sub_iff
    (ω : SmoothTwoForm I M) (α : M) (LP : P ≃L[ℝ] P') (L : E ≃L[ℝ] E')
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : P → ℝ × ℝ → M → ℝ} (p : P) (v : ℝ × ℝ → E) (y : ℂ) :
    let w : ℂ → E' := fun z ↦ L (v (Complex.equivRealProdCLM z))
    fderiv ℝ w y Complex.I -
        ω.transportedHamiltonianOneFormInChartAt α LP L Ks Kt (LP p) (y, w y) Complex.I =
      I.transportedAlmostComplexInChartAt α LP L J (LP p) (y, w y)
        (fderiv ℝ w y 1 -
          ω.transportedHamiltonianOneFormInChartAt α LP L Ks Kt (LP p) (y, w y) 1) ↔
    fderiv ℝ v (Complex.equivRealProdCLM y) stdComplexLineImag -
        ω.hamiltonianVectorFieldInChartAt α (Kt p)
          (Complex.equivRealProdCLM y, v (Complex.equivRealProdCLM y)) =
      Floer.almostComplexInChartAt I α (J p)
          (Complex.equivRealProdCLM y, v (Complex.equivRealProdCLM y))
        (fderiv ℝ v (Complex.equivRealProdCLM y) stdComplexLineReal -
          ω.hamiltonianVectorFieldInChartAt α (Ks p)
            (Complex.equivRealProdCLM y, v (Complex.equivRealProdCLM y))) := by
  dsimp only
  simp only [L.fderiv_comp_equivRealProdCLM_apply, equivRealProdCLM_one, equivRealProdCLM_I,
    transportedHamiltonianOneFormInChartAt_one, transportedHamiltonianOneFormInChartAt_I,
    Floer.transportedAlmostComplexInChartAt_apply, ContinuousLinearEquiv.symm_apply_apply,
    ← map_sub]
  exact L.injective.eq_iff

end SmoothTwoForm

end ChartTransport

end TauCeti

end

section

open Function
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {ω : SmoothTwoForm I M} {ω₀ : SymplecticForm V} {φ : M → V}
  {Ks Kt : ℝ × ℝ → M → ℝ} {Ks' Kt' : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → M} {z : ℝ × ℝ}

/-- **The perturbed derivative in a symplectic chart.** Let `φ` be differentiable at `u z` with
surjective differential there, pulling the symplectic form `ω₀` back to the nondegenerate form `ω`
at `u z`, and let the Hamiltonians `Ks z`, `Kt z` agree near `u z` with `Ks' z ∘ φ`, `Kt' z ∘ φ`
for functions `Ks' z`, `Kt' z` differentiable at `φ (u z)`. If `u` is differentiable at `z`, the
perturbed derivative `d(φ ∘ u) - X_{K'}` of the coordinate map for `ω₀` is the differential of `φ`
applied to the perturbed derivative `du - X_K` of `u` for `ω`. -/
theorem perturbedFDeriv_comp (hω : ω.IsNondegenerate) (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z)
    (hφ : MDifferentiableAt I 𝓘(ℝ, V) φ (u z)) (hsurj : Surjective (mvfderiv I φ (u z)))
    (hform : ∀ v w : TangentSpace I (u z),
      ω.eval₂ (u z) v w = ω₀ (mvfderiv I φ (u z) v) (mvfderiv I φ (u z) w))
    (hKs : Ks z =ᶠ[𝓝 (u z)] Ks' z ∘ φ) (hKt : Kt z =ᶠ[𝓝 (u z)] Kt' z ∘ φ)
    (hKs' : DifferentiableAt ℝ (Ks' z) (φ (u z))) (hKt' : DifferentiableAt ℝ (Kt' z) (φ (u z))) :
    ω₀.perturbedFDeriv Ks' Kt' (φ ∘ u) z =
      (mvfderiv I φ (u z)).comp (ω.perturbedMFDeriv Ks Kt u z) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hd : fderiv ℝ (φ ∘ u) z v = mvfderiv I φ (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z v) :=
    (mvfderiv_eq_fderiv_apply (φ ∘ u) z v).symm.trans (mvfderiv_comp_apply z hφ hu v)
  rw [SymplecticForm.perturbedFDeriv_apply, ContinuousLinearMap.comp_apply, perturbedMFDeriv_apply,
    map_sub, map_sub, map_smul, map_smul, hd, comp_apply, hKs.hamiltonianVectorField_eq,
    hKt.hamiltonianVectorField_eq, hω.mvfderiv_hamiltonianVectorField_comp hφ hsurj hform hKs',
    hω.mvfderiv_hamiltonianVectorField_comp hφ hsurj hform hKt', mvfderiv_apply_eq_mfderiv_apply]

/-- **The energy density in a symplectic chart.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.perturbedFDeriv_comp`, the Floer energy density of the
coordinate map `φ ∘ u` for `ω₀` and the coordinate Hamiltonians is the Floer energy density of `u`
for `ω`. -/
theorem floerEnergyDensity_comp (hω : ω.IsNondegenerate)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z) (hφ : MDifferentiableAt I 𝓘(ℝ, V) φ (u z))
    (hsurj : Surjective (mvfderiv I φ (u z)))
    (hform : ∀ v w : TangentSpace I (u z),
      ω.eval₂ (u z) v w = ω₀ (mvfderiv I φ (u z) v) (mvfderiv I φ (u z) w))
    (hKs : Ks z =ᶠ[𝓝 (u z)] Ks' z ∘ φ) (hKt : Kt z =ᶠ[𝓝 (u z)] Kt' z ∘ φ)
    (hKs' : DifferentiableAt ℝ (Ks' z) (φ (u z))) (hKt' : DifferentiableAt ℝ (Kt' z) (φ (u z))) :
    ω₀.floerEnergyDensity Ks' Kt' (φ ∘ u) z = ω.floerEnergyDensity Ks Kt u z := by
  rw [SymplecticForm.floerEnergyDensity_def, floerEnergyDensity_def,
    hω.perturbedFDeriv_comp hu hφ hsurj hform hKs hKt hKs' hKt', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hform]

/-- **The Floer equation in a symplectic chart.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsNondegenerate.perturbedFDeriv_comp`, let `J'` be the structure `J` on
`T_(u z) M` read in the chart, `dφ ∘ J = J' ∘ dφ`. Then the coordinate map `φ ∘ u` solves the
Floer equation for `ω₀` and `J'` at `z` exactly when `u` solves the Floer equation for `ω` and
`J`. -/
theorem isComplexLinearMap_perturbedFDeriv_comp_iff (hω : ω.IsNondegenerate)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z) (hφ : MDifferentiableAt I 𝓘(ℝ, V) φ (u z))
    (hsurj : Surjective (mvfderiv I φ (u z)))
    (hform : ∀ v w : TangentSpace I (u z),
      ω.eval₂ (u z) v w = ω₀ (mvfderiv I φ (u z) v) (mvfderiv I φ (u z) w))
    (hKs : Ks z =ᶠ[𝓝 (u z)] Ks' z ∘ φ) (hKt : Kt z =ᶠ[𝓝 (u z)] Kt' z ∘ φ)
    (hKs' : DifferentiableAt ℝ (Ks' z) (φ (u z))) (hKt' : DifferentiableAt ℝ (Kt' z) (φ (u z)))
    {J : AlmostComplexStructure (TangentSpace I (u z))} {J' : AlmostComplexStructure V}
    (hJ : IsComplexLinearMap J J' (mvfderiv I φ (u z)).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J'
        (ω₀.perturbedFDeriv Ks' Kt' (φ ∘ u) z).toLinearMap ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap := by
  rw [hω.perturbedFDeriv_comp hu hφ hsurj hform hKs hKt hKs' hKt']
  refine ⟨fun h ↦ ?_, fun h ↦ hJ.comp h⟩
  -- The differential of `φ` is injective and intertwines `J` with `J'`.
  rw [isComplexLinearMap_stdComplexLine_iff] at h ⊢
  refine hω.injective_mvfderiv hform ?_
  have hJv := LinearMap.congr_fun hJ (ω.perturbedMFDeriv Ks Kt u z stdComplexLineReal)
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_comp] at h hJv ⊢
  exact h.trans hJv.symm

end TauCeti.SmoothTwoForm.IsNondegenerate

end

end
