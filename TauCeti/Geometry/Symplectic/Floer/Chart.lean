/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family.Chart
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Analysis.Normed.Module.Alternating.Curry
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality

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
  smooth structures). Conversely, a family which is `Cⁿ` at a point in the chart there is a `Cⁿ`
  section of the tangent endomorphism bundle at that point
  (`TauCeti.Floer.contMDiffAt_mk_of_contDiffWithinAt_almostComplexInChartAt`, and
  `TauCeti.Floer.contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt` for a family which is `Cⁿ`
  in the chart over a neighbourhood of the parameter, and
  `TauCeti.Floer.contMDiffAt_mk_apply_of_contDiffOn_almostComplexInChartAt` for a single structure
  of a family which is `Cⁿ` in the chart over a set containing its parameter), and the structures
  of a family which is `Cⁿ` in the charts over an open set `U`, along a `Cⁿ` map into `U`, form a
  `Cⁿ` section
  (`TauCeti.Floer.contMDiff_mk_of_contDiffOn_almostComplexInChartAt_of_eq`).
* For a nondegenerate `ω` and Hamiltonians `K(z)` which are jointly `C^(n+1)` in `z` and the
  target point, the Hamiltonian vector field in the chart is `C^n` on the chart target
  (`TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt`): it is
  the coordinate expression of the `C^n` section `(z, x) ↦ X_{K(z)}(x)` of the tangent bundle.
  Here `z` ranges over any normed space, such as the domain `ℝ × ℝ` or a space of parameters times
  it. For the cylindrical datum `K_t dt` of a jointly `C^(n+1)` time-dependent Hamiltonian this is
  `TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_snd`.
* Both readings take a parameter of any type. For a family over a further parameter `p`, the
  uncurried family read in the chart at `((p, z), y)` is the member at `p` read in the chart at
  `(z, y)` (`TauCeti.Floer.almostComplexInChartAt_uncurry`,
  `TauCeti.SmoothTwoForm.hamiltonianVectorFieldInChartAt_uncurry`). So a single member of a jointly
  continuous family is continuous
  (`TauCeti.SmoothTwoForm.continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry`) and a single
  member of a jointly `Cⁿ` family is `Cⁿ`
  (`TauCeti.Floer.contDiffOn_almostComplexInChartAt_of_uncurry`,
  `TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_of_uncurry`), and a single
  datum, as a constant family, is as regular as the datum
  (`TauCeti.Floer.contDiffOn_almostComplexInChartAt_uncurry_const`,
  `TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const`). The end
  structures `J(a, t)` of a family over the strip, read along the line, are as regular as on the
  strip (`TauCeti.Floer.contDiffOn_almostComplexInChartAt_of_snd`). A smooth
  structure, as a constant family, is `Cⁿ` in every chart
  (`TauCeti.Floer.contDiffOn_almostComplexInChartAt_const`) and does not depend on the parameter
  there (`TauCeti.Floer.almostComplexInChartAt_const`), and the Hamiltonian vector field of
  the zero Hamiltonian vanishes in every chart
  (`TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_zero`) and under every
  pushforward (`TauCeti.SmoothTwoForm.norm_mvfderiv_hamiltonianVectorField_zero_le_zero`). The
  Hamiltonian vector field in the chart of the rescaled family `ε K(c + ε w)` is `ε` times that of
  `K` at `c + ε w` (`TauCeti.SmoothTwoForm.hamiltonianVectorFieldInChartAt_rescale`). So the
  rescaled data `J_p(z + ε v)`, `ε K_p(z + ε v)`, as one family over the parameters `((p, z), ε)`,
  are as regular in the chart as the data `J_p(z)`, `K_p(z)`
  (`TauCeti.Floer.contDiffOn_almostComplexInChartAt_rescale`,
  `TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_rescale`). That of
  `-K(f(w))` is minus that of `K` at `f(w)`
  (`TauCeti.SmoothTwoForm.hamiltonianVectorFieldInChartAt_neg_comp`).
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

Continuity of a Hamiltonian vector field in the chart at `x₀` over a parameter set `U` gives
continuity of the tangent bundle section within `U × M` at `(z₀, x₀)` for every `z₀ ∈ U`
(`TauCeti.SmoothTwoForm.continuousWithinAt_hamiltonianVectorField_of_continuousOn_inChartAt`).
Applying this in every chart gives continuity over the whole set
(`TauCeti.SmoothTwoForm.continuousOn_hamiltonianVectorField_of_continuousOn_inChartAt`). For a
`C¹` map on an open set this gives continuity of its Floer energy density
(`TauCeti.SmoothTwoForm.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt`). These
statements allow manifolds with boundary. Likewise, a `C¹` map which solves the Floer equation off
one point, with `J` and the Hamiltonian vector fields continuous in the chart at the image of that
point, solves it at that point as well, since both sides of the equation in the chart are
continuous (`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_of_forall_ne`). So a
solution filled at a removable puncture is a solution there.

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
`TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality`: `dφ_x` is injective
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
* For a smooth partial diffeomorphism `φ` with this property on a set `B ⊆ φ.source`, a
  Hamiltonian `H_t` read in the chart and a map `u` which is `Cⁿ` on an open set, both facts hold
  at every point `z` of that set with `u z ∈ B`, for the cylindrical perturbation `H_t dt`
  (`IsNondegenerate.floerEnergyDensity_comp_and_isComplexLinearMap_of_contMDiffOn`).

The first three statements are pointwise and need differentiability only at the point; the chart
is any map with the pullback property there, not necessarily a chart of the manifold structure.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 8.1
  (the inhomogeneous Cauchy–Riemann equation and its energy).
-/

public section

noncomputable section

section Atlas

open Bundle ContinuousLinearMap Set
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

namespace Floer

section Families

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

/-- On the chart target, the structure in the chart squares to `-1`. -/
theorem almostComplexInChartAt_apply_apply {y : E} (hy : y ∈ (extChartAt I α).target)
    (z : P) (v : E) :
    almostComplexInChartAt I α J (z, y) (almostComplexInChartAt I α J (z, y) v) = -v := by
  have hx : (extChartAt I α).symm y ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hy
  rw [almostComplexInChartAt_apply, almostComplexInChartAt_apply,
    Trivialization.symmL_continuousLinearMapAt _ hx, AlmostComplexStructure.apply_apply, map_neg,
    Trivialization.continuousLinearMapAt_symmL _ hx]

/-- On the chart target, the structure in the chart squares to `-1`, as an operator. -/
theorem almostComplexInChartAt_comp_self {y : E} (hy : y ∈ (extChartAt I α).target) (z : P) :
    almostComplexInChartAt I α J (z, y) ∘L almostComplexInChartAt I α J (z, y) =
      -ContinuousLinearMap.id ℝ E :=
  ContinuousLinearMap.ext fun v ↦ by simpa using almostComplexInChartAt_apply_apply hy z v

/-- Reparametrizing a family of structures reparametrizes the family read in the chart. -/
theorem almostComplexInChartAt_comp {Q : Type*} (f : Q → P) (p : Q × E) :
    almostComplexInChartAt I α (fun z ↦ J (f z)) p = almostComplexInChartAt I α J (f p.1, p.2) :=
  (rfl)

/-- A constant family of structures read in the chart does not depend on the parameter. -/
theorem almostComplexInChartAt_const (J : (x : M) → AlmostComplexStructure (TangentSpace I x))
    (z z' : P) (y : E) :
    almostComplexInChartAt I α (fun (_ : P) ↦ J) (z, y) =
      almostComplexInChartAt I α (fun (_ : P) ↦ J) (z', y) :=
  (rfl)

/-- In a chart of the model space `V`, a family of almost complex structures is itself. -/
@[simp]
theorem almostComplexInChartAt_model_space {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (J : Q → V → AlmostComplexStructure V) (α : V) (q : Q × V) :
    almostComplexInChartAt 𝓘(ℝ, V) α J q = (J q.1 q.2).toLinearMap.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun v ↦
    (almostComplexInChartAt_apply (I := 𝓘(ℝ, V)) (J := J) q.1 q.2 v).trans ?_
  rw [TangentBundle.continuousLinearMapAt_model_space, TangentBundle.symmL_model_space]
  -- Both tangent coordinate maps are now `1`. The two sides differ by the identification of
  -- `TangentSpace 𝓘(ℝ, V) x` with `V`, which is the definition of `TangentSpace`; the instances
  -- on the two types are not syntactically equal, so `one_apply` does not rewrite here.
  rfl

/-- For a family `J_p(q)` of structures depending on a parameter `p` and a point `q`, the
uncurried family read in the chart at `((p, q), y)` is the family `J_p` read in the chart at
`(q, y)`. -/
@[simp]
theorem almostComplexInChartAt_uncurry {Q : Type*}
    (J : P → Q → (x : M) → AlmostComplexStructure (TangentSpace I x)) (p : P) (q : Q) (y : E) :
    almostComplexInChartAt I α (Function.uncurry J) ((p, q), y) =
      almostComplexInChartAt I α (J p) (q, y) :=
  (rfl)

/-- For a family `J_p(q)` of structures depending on a parameter `p`, a single member `J_p` read in
the chart is as regular as the uncurried family read in the chart, at the parameter `p`. -/
theorem contDiffOn_almostComplexInChartAt_of_uncurry {Q : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : WithTop ℕ∞}
    {J : P → Q → (x : M) → AlmostComplexStructure (TangentSpace I x)} {p : P} {S : Set (Q × E)}
    {T : Set ((P × Q) × E)}
    (hJ : ContDiffOn ℝ n (almostComplexInChartAt I α (Function.uncurry J)) T)
    (hS : MapsTo (fun q : Q × E ↦ ((p, q.1), q.2)) S T) :
    ContDiffOn ℝ n (almostComplexInChartAt I α (J p)) S :=
  (hJ.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn hS).congr
    fun _ _ ↦ (almostComplexInChartAt_uncurry _ _ _ _).symm

/-- A family of structures reparametrized by a `Cⁿ` map `f` of the parameter, read in the chart, is
as regular as the family read in the chart. -/
theorem contDiffOn_almostComplexInChartAt_comp {Q : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : WithTop ℕ∞} {f : Q → P}
    {S : Set (Q × E)} {T : Set (P × E)} (hJ : ContDiffOn ℝ n (almostComplexInChartAt I α J) T)
    (hf : ContDiff ℝ n f) (hS : MapsTo (fun q : Q × E ↦ (f q.1, q.2)) S T) :
    ContDiffOn ℝ n (almostComplexInChartAt I α fun q ↦ J (f q)) S :=
  (hJ.comp ((hf.comp contDiff_fst).prodMk contDiff_snd).contDiffOn hS).congr
    fun p _ ↦ almostComplexInChartAt_comp f p

/-- **The end structures read along a line are as regular as on the strip.** If the end structures
`J(a, t)` of a family over the strip, read as the family `z ↦ J(a, z.2)` over the strip, are `Cⁿ`
in the charts of `M`, then so are the structures `t ↦ J(a, t)` over the line. These are the data at
a positive end of a cylinder; for a negative end, read through the reflection, see
`TauCeti.Floer.contMDiff_and_periodic_and_contDiffOn_almostComplexInChartAt_neg`. -/
theorem contDiffOn_almostComplexInChartAt_of_snd {n : WithTop ℕ∞}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {a : ℝ}
    (hJ : ∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (a, z.2))
      (univ ×ˢ (extChartAt I α).target)) :
    ∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α fun t ↦ J (a, t))
      (univ ×ˢ (extChartAt I α).target) :=
  fun α ↦ contDiffOn_almostComplexInChartAt_comp (J := fun z : ℝ × ℝ ↦ J (a, z.2))
    (f := fun t ↦ ((0 : ℝ), t)) (hJ α) (contDiff_const.prodMk contDiff_id)
    fun _ hp ↦ ⟨mem_univ _, hp.2⟩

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

/-- **The structures of rescaled maps form one family.** For a family `J_p(z)` of structures over
parameters `p` and domain points `z`, the structures `J_p(z + ε v)` of the rescaled maps, as one
family over the parameters `((p, z), ε)` and the points `v`, read in the chart are as regular as
the family `J_p(z)` read in the chart, at the parameters `(p, z + ε v)`. -/
theorem contDiffOn_almostComplexInChartAt_rescale [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : WithTop ℕ∞} {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {S : Set ((((P × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ)) × E)} {T : Set ((P × (ℝ × ℝ)) × E)}
    (hJ : ContDiffOn ℝ n (almostComplexInChartAt I α (Function.uncurry J)) T)
    (hS : MapsTo (fun q : (((P × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ)) × E ↦
      ((q.1.1.1.1, q.1.1.1.2 + q.1.1.2 • q.1.2), q.2)) S T) :
    ContDiffOn ℝ n (almostComplexInChartAt I α
      (Function.uncurry fun (q : (P × (ℝ × ℝ)) × ℝ) (v : ℝ × ℝ) ↦ J q.1.1 (q.1.2 + q.2 • v))) S :=
  (hJ.comp (by fun_prop) hS).congr fun ⟨⟨q, v⟩, x⟩ _ ↦ by
    simp only [Function.comp_apply, almostComplexInChartAt_uncurry]
    exact almostComplexInChartAt_comp (f := fun v ↦ q.1.2 + q.2 • v) (v, x)

end Families

section Regularity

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
theorem almostComplexInChartAt_almostComplexStructureAt {P : Type*}
    (J : P → SmoothAlmostComplexStructure I M) (α : M) (p : P × E) :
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

/-- **A family of almost complex structures which is `Cⁿ` in the charts of `M` is a `Cⁿ` section**
of the bundle of endomorphisms of the tangent spaces, jointly in the parameter and the point. At a
point `(z, x)` it suffices to know this in the chart at `x`, within the range of the model with
corners. This is the converse of `TauCeti.Floer.contDiffOn_almostComplexInChartAt`. -/
theorem contMDiffAt_mk_of_contDiffWithinAt_almostComplexInChartAt {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ∞}
    {J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)} {z : P} {x : M}
    (hJ : ContDiffWithinAt ℝ n (almostComplexInChartAt I x J) (univ ×ˢ range I)
      (z, extChartAt I x x)) :
    ContMDiffAt (𝓘(ℝ, P).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, x) := by
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_snd, ?_⟩
  have hc : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, P × E) n
      (fun p : P × M ↦ (p.1, extChartAt I x p.2)) (z, x) :=
    contMDiffAt_fst.prodMk_space
      ((contMDiffAt_extChartAt.of_le (by exact_mod_cast le_top)).comp (z, x) contMDiffAt_snd)
  have hmaps : MapsTo (fun p : P × M ↦ (p.1, extChartAt I x p.2)) univ (univ ×ˢ range I) :=
    fun p _ ↦ ⟨mem_univ _, by rw [extChartAt_coe]; exact mem_range_self _⟩
  refine (contMDiffWithinAt_univ.1 (hJ.contMDiffWithinAt.comp (z, x) hc.contMDiffWithinAt
    hmaps)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := I) x)] with p hp
  -- The coordinates of the bundle at `x` are those in which `J` is read in the chart at `x`.
  ext v
  rw [Function.comp_apply, almostComplexInChartAt_apply, (extChartAt I x).left_inv hp,
    ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']

/-- **A family of almost complex structures which is `Cⁿ` in the chart at `x` over a neighbourhood
`U` of `z` is a `Cⁿ` section** of the bundle of endomorphisms of the tangent spaces at `(z, x)`,
jointly in the parameter and the point. This is
`TauCeti.Floer.contMDiffAt_mk_of_contDiffWithinAt_almostComplexInChartAt` for a family which is
`Cⁿ` on `U × (extChartAt I x).target`, as given by
`TauCeti.Floer.contDiffOn_almostComplexInChartAt`. -/
theorem contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ∞}
    {J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)} {U : Set P} {z : P} {x : M}
    (hJ : ContDiffOn ℝ n (almostComplexInChartAt I x J) (U ×ˢ (extChartAt I x).target))
    (hU : U ∈ 𝓝 z) :
    ContMDiffAt (𝓘(ℝ, P).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, x) := by
  have hx : U ×ˢ (extChartAt I x).target ∈ 𝓝[univ ×ˢ range I] (z, extChartAt I x x) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact Filter.prod_mem_prod hU (extChartAt_target_mem_nhdsWithin x)
  exact contMDiffAt_mk_of_contDiffWithinAt_almostComplexInChartAt
    ((hJ.contDiffWithinAt ⟨mem_of_mem_nhds hU, mem_extChartAt_target x⟩).mono_of_mem_nhdsWithin hx)

/-- **Every structure of a `Cⁿ` family is a `Cⁿ` section.** If the family `J` of almost complex
structures is `Cⁿ` in the chart at `x` over a set `U` containing `z`, then the single structure
`J z` is a `Cⁿ` section of the bundle of endomorphisms of the tangent spaces at `x`. Unlike in
`TauCeti.Floer.contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt`, which gives regularity jointly
in the parameter, `U` need not be a neighbourhood of `z`. -/
theorem contMDiffAt_mk_apply_of_contDiffOn_almostComplexInChartAt {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ∞}
    {J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)} {U : Set P} {z : P} {x : M}
    (hJ : ContDiffOn ℝ n (almostComplexInChartAt I x J) (U ×ˢ (extChartAt I x).target))
    (hz : z ∈ U) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y
          (J z y).toLinearMap.toContinuousLinearMap) x :=
  -- The constant family `J z` is `Cⁿ` in the chart over all parameters.
  (contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt (z := z)
    (contDiffOn_almostComplexInChartAt_comp (f := fun _ : P ↦ z) hJ contDiff_const
      fun _ hq ↦ ⟨hz, hq.2⟩) Filter.univ_mem).comp x (contMDiffAt_const.prodMk contMDiffAt_id)

/-- **Structures along a map into the parameters form a `Cⁿ` section.** Let `J` be a family of
almost complex structures which is `Cⁿ` in the charts of `M` over an open set `U` of parameters,
and let `φ` be a `Cⁿ` map with values in `U`. Then the structures `Jₑ t = J (φ t)` form a section
`(t, x) ↦ Jₑ t x` of the bundle of endomorphisms of the tangent spaces which is jointly `Cⁿ`. The
end structures of the Floer data on a surface with cylindrical ends are of this form, with `φ` a
circle far out on an end. -/
theorem contMDiff_mk_of_contDiffOn_almostComplexInChartAt_of_eq {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ∞}
    {J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)} {U : Set P} (hU : IsOpen U)
    (hJ : ∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    {φ : Q → P} (hφ : ContDiff ℝ n φ) (hφU : ∀ t, φ t ∈ U)
    {Jₑ : Q → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJₑ : ∀ t x, J (φ t) x = Jₑ t x) :
    ContMDiff (𝓘(ℝ, Q).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : Q × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (Jₑ p.1 p.2).toLinearMap.toContinuousLinearMap) := fun q ↦
  ((contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt (hJ q.2) (hU.mem_nhds (hφU q.1))).comp q
    ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd q)).congr_of_eventuallyEq
    (.of_forall fun q ↦ by simp only [Function.comp_apply, hJₑ])

/-- **A family of almost complex structures which is `C^∞` in the charts of `M` consists of smooth
almost complex structures**: for every parameter `z`, the structures `J z x` are those of a
`SmoothAlmostComplexStructure`. -/
theorem exists_smoothAlmostComplexStructure_apply_eq {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target)) (z : P) :
    ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v := by
  refine ⟨⟨⟨fun x ↦ (J z x).toLinearMap.toContinuousLinearMap, fun x ↦ ?_⟩, fun x ↦ ?_⟩,
    fun _ _ ↦ rfl⟩
  · exact contMDiffAt_mk_apply_of_contDiffOn_almostComplexInChartAt (hJ x) (mem_univ z)
  · ext v
    exact (J z x).apply_apply v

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

end Regularity

end Floer

namespace SmoothTwoForm

variable {ω : SmoothTwoForm I M}

section HamiltonianVectorField

omit [FiniteDimensional ℝ E]

variable {α : M}

/-- The Hamiltonian vector field of a family of Hamiltonians `K(z)`, read in the chart at `α`: at
`(z, y)`, the vector `X_{K(z)}(x)` at `x = (extChartAt I α).symm y`, in the tangent coordinates of
the chart at `α`. Outside the chart target the value is junk. The parameter `z` ranges over any
type `Q`, such as the domain `ℝ × ℝ` of the Floer equation. -/
def hamiltonianVectorFieldInChartAt (ω : SmoothTwoForm I M) (α : M) {Q : Type*} (K : Q → M → ℝ)
    (p : Q × E) : E :=
  (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ ((extChartAt I α).symm p.2)
    (ω.hamiltonianVectorField (K p.1) ((extChartAt I α).symm p.2))

/-- At a chart coordinate `y`, the Hamiltonian vector field in the chart is the tangent coordinate
of `X_{K(z)}` at `x = (extChartAt I α).symm y`. -/
theorem hamiltonianVectorFieldInChartAt_apply (ω : SmoothTwoForm I M) (α : M) {Q : Type*}
    (K : Q → M → ℝ) (z : Q) (y : E) :
    ω.hamiltonianVectorFieldInChartAt α K (z, y) =
      (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ ((extChartAt I α).symm y)
        (ω.hamiltonianVectorField (K z) ((extChartAt I α).symm y)) :=
  (rfl)

/-- Reparametrizing a family of Hamiltonians reparametrizes its Hamiltonian vector field read in
the chart. -/
theorem hamiltonianVectorFieldInChartAt_comp (ω : SmoothTwoForm I M) (α : M) {P Q : Type*}
    (K : P → M → ℝ) (f : Q → P) (p : Q × E) :
    ω.hamiltonianVectorFieldInChartAt α (fun z ↦ K (f z)) p =
      ω.hamiltonianVectorFieldInChartAt α K (f p.1, p.2) :=
  (rfl)

/-- For a family `K_p(q)` of Hamiltonians depending on a parameter `p` and a point `q`, the
Hamiltonian vector field of the uncurried family read in the chart at `((p, q), y)` is that of the
family `K_p` read in the chart at `(q, y)`. -/
@[simp]
theorem hamiltonianVectorFieldInChartAt_uncurry (ω : SmoothTwoForm I M) (α : M) {P Q : Type*}
    (K : P → Q → M → ℝ) (p : P) (q : Q) (y : E) :
    ω.hamiltonianVectorFieldInChartAt α (Function.uncurry K) ((p, q), y) =
      ω.hamiltonianVectorFieldInChartAt α (K p) (q, y) :=
  (rfl)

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

/-- For a family `K_p(q)` of Hamiltonians depending on a parameter `p`, the Hamiltonian vector field
of a single member `K_p` read in the chart is as regular as that of the uncurried family read in
the chart, at the parameter `p`. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_of_uncurry {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {n : WithTop ℕ∞} {K : P → Q → M → ℝ} {p : P} {S : Set (Q × E)} {T : Set ((P × Q) × E)}
    (hX : ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α (Function.uncurry K)) T)
    (hS : MapsTo (fun q : Q × E ↦ ((p, q.1), q.2)) S T) :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α (K p)) S :=
  (hX.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn hS).congr
    fun _ _ ↦ (ω.hamiltonianVectorFieldInChartAt_uncurry α _ _ _ _).symm

/-- The Hamiltonian vector field of a family of Hamiltonians reparametrized by a `Cⁿ` map `f` of
the parameter, read in the chart, is as regular as that of the family read in the chart. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_comp {P Q : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : WithTop ℕ∞} {K : P → M → ℝ}
    {f : Q → P} {S : Set (Q × E)} {T : Set (P × E)}
    (hX : ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α K) T) (hf : ContDiff ℝ n f)
    (hS : MapsTo (fun q : Q × E ↦ (f q.1, q.2)) S T) :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α fun q ↦ K (f q)) S :=
  (hX.comp ((hf.comp contDiff_fst).prodMk contDiff_snd).contDiffOn hS).congr
    fun p _ ↦ ω.hamiltonianVectorFieldInChartAt_comp α K f p

/-- The Hamiltonian vector field read in the chart of the constant family `(r, q) ↦ K q` over a
further parameter `r` is continuous wherever that of `K` is, after forgetting `r`. -/
theorem continuousOn_hamiltonianVectorFieldInChartAt_uncurry_const {Q R : Type*}
    [TopologicalSpace Q] [TopologicalSpace R] {K : Q → M → ℝ} {S : Set (Q × E)}
    {T : Set ((R × Q) × E)} (hX : ContinuousOn (ω.hamiltonianVectorFieldInChartAt α K) S)
    (hT : MapsTo (fun q : (R × Q) × E ↦ (q.1.2, q.2)) T S) :
    ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (Function.uncurry fun (_ : R) ↦ K)) T :=
  (hX.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn hT).congr
    fun _ _ ↦ ω.hamiltonianVectorFieldInChartAt_uncurry α _ _ _ _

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

/-- The Hamiltonian vector field of the zero Hamiltonian, read in a chart, vanishes. -/
@[simp]
theorem hamiltonianVectorFieldInChartAt_zero (ω : SmoothTwoForm I M) (α : M) {Q : Type*} :
    ω.hamiltonianVectorFieldInChartAt α (fun (_ : Q) _ ↦ 0) = 0 := by
  funext ⟨z, y⟩
  rw [hamiltonianVectorFieldInChartAt_apply, hamiltonianVectorField_const]
  exact map_zero _

/-- In a chart of the model space `V`, the Hamiltonian vector field of the constant form `ω` is the
one of the symplectic vector space. -/
@[simp]
theorem hamiltonianVectorFieldInChartAt_constSmooth {V Q : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (ω : SymplecticForm V) (K : Q → V → ℝ) (α : V)
    (q : Q × V) : ω.constSmooth.hamiltonianVectorFieldInChartAt α K q =
      ω.hamiltonianVectorField (K q.1) q.2 := by
  rw [hamiltonianVectorFieldInChartAt_apply, TangentBundle.continuousLinearMapAt_model_space,
    SymplecticForm.hamiltonianVectorField_constSmooth]
  -- The tangent coordinate map is now `1`, applied to a vector of `TangentSpace 𝓘(ℝ, V) x`, which
  -- is `V` by definition; `one_apply` does not rewrite across this identification.
  rfl

/-- The Hamiltonian vector field of the zero Hamiltonian, read in a chart, is `Cⁿ` on every set. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_zero (ω : SmoothTwoForm I M) (α : M)
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : WithTop ℕ∞} {s : Set (Q × E)} :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α (fun (_ : Q) _ ↦ 0)) s := by
  rw [hamiltonianVectorFieldInChartAt_zero]
  exact contDiffOn_const

/-- The pushforward by any map `e` of the Hamiltonian vector field of the zero Hamiltonian
vanishes, so it satisfies every bound `‖d e (X_K)‖ ≤ B` with `B = 0`. -/
theorem norm_mvfderiv_hamiltonianVectorField_zero_le_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ω : SmoothTwoForm I M) (e : M → F) (x : M) :
    ‖mvfderiv I e x (ω.hamiltonianVectorField (fun _ ↦ (0 : ℝ)) x)‖ ≤ 0 := by
  rw [hamiltonianVectorField_const, Pi.zero_apply, map_zero, norm_zero]

/-- The Hamiltonian vector field of the rescaled Hamiltonian `ε K(c + ε w)`, read in a chart, is
`ε` times that of `K` at `c + ε w`. -/
theorem hamiltonianVectorFieldInChartAt_rescale (ω : SmoothTwoForm I M) (α : M)
    (K : ℝ × ℝ → M → ℝ) (c : ℝ × ℝ) (ε : ℝ) (w : ℝ × ℝ) (y : E) :
    ω.hamiltonianVectorFieldInChartAt α (fun w x ↦ ε * K (c + ε • w) x) (w, y) =
      ε • ω.hamiltonianVectorFieldInChartAt α K (c + ε • w, y) := by
  rw [hamiltonianVectorFieldInChartAt_apply, hamiltonianVectorFieldInChartAt_apply, ← map_smul]
  exact congrArg _ (ω.hamiltonianVectorField_const_smul (f := K (c + ε • w)) ε _)

/-- **The rescaled Hamiltonians form one family.** For a family `K_p(z)` of Hamiltonians over
parameters `p` and domain points `z`, the Hamiltonian vector fields of the rescaled Hamiltonians
`ε K_p(z + ε v)`, as one family over the parameters `((p, z), ε)` and the points `v`, read in the
chart are as regular as those of `K_p(z)` read in the chart, at the parameters `(p, z + ε v)`. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_rescale {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {n : WithTop ℕ∞} {K : P → ℝ × ℝ → M → ℝ}
    {S : Set ((((P × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ)) × E)} {T : Set ((P × (ℝ × ℝ)) × E)}
    (hX : ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α (Function.uncurry K)) T)
    (hS : MapsTo (fun q : (((P × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ)) × E ↦
      ((q.1.1.1.1, q.1.1.1.2 + q.1.1.2 • q.1.2), q.2)) S T) :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α
      (Function.uncurry fun (q : (P × (ℝ × ℝ)) × ℝ) (v : ℝ × ℝ) (x : M) ↦
        q.2 * K q.1.1 (q.1.2 + q.2 • v) x)) S :=
  ((contDiff_fst.fst.snd.contDiffOn).smul (hX.comp (by fun_prop) hS)).congr
    fun ⟨⟨q, v⟩, x⟩ _ ↦ by
      rw [hamiltonianVectorFieldInChartAt_uncurry, hamiltonianVectorFieldInChartAt_rescale]
      simp only [Pi.smul_apply', Function.comp_apply, hamiltonianVectorFieldInChartAt_uncurry]

/-- The Hamiltonian vector field of the family `-K(f(w))`, read in a chart, is minus that of `K` at
`f(w)`. For the reflection `f(s, t) = (s, -t)` this reads the vector fields of the reflected
Hamiltonian `-H_{-t}` off those of `H_t`. -/
theorem hamiltonianVectorFieldInChartAt_neg_comp (ω : SmoothTwoForm I M) (α : M) {P Q : Type*}
    (K : Q → M → ℝ) (f : P → Q) (w : P) (y : E) :
    ω.hamiltonianVectorFieldInChartAt α (fun w x ↦ -K (f w) x) (w, y) =
      -ω.hamiltonianVectorFieldInChartAt α K (f w, y) := by
  rw [hamiltonianVectorFieldInChartAt_apply, hamiltonianVectorFieldInChartAt_apply, ← map_neg]
  exact congrArg _ (ω.hamiltonianVectorField_neg (f := K (f w)) _)

end HamiltonianVectorField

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

/-- For a nondegenerate two-form `ω` and a time-dependent Hamiltonian `K_t` which is jointly
`C^(n+1)`, the Hamiltonian vector field of the cylindrical datum `K_t dt`, that is, of the family
`(s, t) ↦ K_t` over the domain `ℝ × ℝ` of the Floer equation, read in the chart at `α` is `C^n` on
`ℝ × ℝ × (extChartAt I α).target`. -/
theorem IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_snd (hω : ω.IsNondegenerate)
    {K : ℝ → M → ℝ} {n : ℕ∞} (hK : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (n + 1) (Function.uncurry K))
    (α : M) :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ K z.2)
      (univ ×ˢ (extChartAt I α).target) :=
  hω.contDiffOn_hamiltonianVectorFieldInChartAt (fun _ _ _ ↦ (hK.comp
    ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt) α

section AssociatedBilinForm

variable {α : M}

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

end AssociatedBilinForm

section HamiltonianOneForm

omit [FiniteDimensional ℝ E]

variable {α : M}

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

theorem hamiltonianOneFormInChartAt_apply (ω : SmoothTwoForm I M) (α : M) {Q : Type*}
    (Ks Kt : Q → M → ℝ) (p : Q × E) (v : ℝ × ℝ) :
    ω.hamiltonianOneFormInChartAt α Ks Kt p v =
      v.1 • ω.hamiltonianVectorFieldInChartAt α Ks p +
        v.2 • ω.hamiltonianVectorFieldInChartAt α Kt p :=
  (rfl)

@[simp]
theorem hamiltonianOneFormInChartAt_stdComplexLineReal (ω : SmoothTwoForm I M) (α : M)
    {Q : Type*} (Ks Kt : Q → M → ℝ) (p : Q × E) :
    ω.hamiltonianOneFormInChartAt α Ks Kt p stdComplexLineReal =
      ω.hamiltonianVectorFieldInChartAt α Ks p := by
  simp [hamiltonianOneFormInChartAt_apply]

@[simp]
theorem hamiltonianOneFormInChartAt_stdComplexLineImag (ω : SmoothTwoForm I M) (α : M)
    {Q : Type*} (Ks Kt : Q → M → ℝ) (p : Q × E) :
    ω.hamiltonianOneFormInChartAt α Ks Kt p stdComplexLineImag =
      ω.hamiltonianVectorFieldInChartAt α Kt p := by
  simp [hamiltonianOneFormInChartAt_apply]

/-- For families `K_{s,p}`, `K_{t,p}` of Hamiltonians depending on a parameter `p`, the Hamiltonian
one-form of the uncurried families read in the chart at `((p, q), y)` is that of `K_p` read in the
chart at `(q, y)`. -/
@[simp]
theorem hamiltonianOneFormInChartAt_uncurry (ω : SmoothTwoForm I M) (α : M) {P Q : Type*}
    (Ks Kt : P → Q → M → ℝ) (p : P) (q : Q) (y : E) :
    ω.hamiltonianOneFormInChartAt α (Function.uncurry Ks) (Function.uncurry Kt) ((p, q), y) =
      ω.hamiltonianOneFormInChartAt α (Ks p) (Kt p) (q, y) :=
  (rfl)

/-- The Hamiltonian one-form in a chart is as regular as the two Hamiltonian vector fields. -/
theorem contDiffOn_hamiltonianOneFormInChartAt {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {n : WithTop ℕ∞} {Ks Kt : Q → M → ℝ} {W : Set (Q × E)}
    (hXs : ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α Ks) W)
    (hXt : ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α Kt) W) :
    ContDiffOn ℝ n (ω.hamiltonianOneFormInChartAt α Ks Kt) W :=
  (contDiffOn_const.smulRight hXs).add (contDiffOn_const.smulRight hXt)

end HamiltonianOneForm

variable {Ks Kt : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M}

section FloerEquation

variable {z : ℝ × ℝ} {α : M}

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
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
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
  refine ⟨hu.contDiffOn_extChartAt_comp hus, fun z hz ↦ ?_⟩
  simpa only [hamiltonianOneFormInChartAt_stdComplexLineReal,
    hamiltonianOneFormInChartAt_stdComplexLineImag, Function.comp_apply] using
    (ω.isComplexLinearMap_perturbedMFDeriv_iff_fderiv_extChartAt_comp_stdComplexLineImag_sub
      ((hu.mdifferentiableOn hn).mdifferentiableAt (hU.mem_nhds hz)) (hus hz)).1
      (hfl z hz)

/-- **The Floer equation extends across a point.** Let `u` be `C¹` on an open set `U` of `ℝ × ℝ`,
with values in a manifold `M`, and solve the Floer equation `(du - X_K)^{0,1} = 0` for the
perturbation `K = K_s ds + K_t dt` and the structures `J(z, u)` at every point of `U` except
possibly `z₀ ∈ U`. If `J` and the Hamiltonian vector fields of `K_s` and `K_t`, read in the chart at
`u z₀`, are continuous on `U` times the chart target, then `u` solves the equation at `z₀` too: both
sides of the equation in the chart are continuous. -/
theorem isComplexLinearMap_perturbedMFDeriv_of_forall_ne (ω : SmoothTwoForm I M)
    {Ks Kt : ℝ × ℝ → M → ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → M} {z₀ : ℝ × ℝ} (hU : IsOpen U)
    (hJ : ContinuousOn (Floer.almostComplexInChartAt I (u z₀) J)
      (U ×ˢ (extChartAt I (u z₀)).target))
    (hXs : ContinuousOn (ω.hamiltonianVectorFieldInChartAt (u z₀) Ks)
      (U ×ˢ (extChartAt I (u z₀)).target))
    (hXt : ContinuousOn (ω.hamiltonianVectorFieldInChartAt (u z₀) Kt)
      (U ×ˢ (extChartAt I (u z₀)).target))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U) (hz₀ : z₀ ∈ U)
    (hfl : ∀ z ∈ U, z ≠ z₀ → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z₀ (u z₀))
      (ω.perturbedMFDeriv Ks Kt u z₀).toLinearMap := by
  set α := u z₀
  set φ := extChartAt I α
  set U' : Set (ℝ × ℝ) := U ∩ u ⁻¹' φ.source
  have hU' : IsOpen U' := hu.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source α)
  have hz₀U : z₀ ∈ U' := ⟨hz₀, mem_extChartAt_source α⟩
  have hv : ContDiffOn ℝ 1 (φ ∘ u) U' :=
    (hu.mono inter_subset_left).contDiffOn_extChartAt_comp fun _ hy ↦ hy.2
  have hdv : ContinuousOn (fderiv ℝ (φ ∘ u)) U' := hv.continuousOn_fderiv_of_isOpen hU' le_rfl
  -- The graph of the coordinate expression lies where the data are continuous.
  have hgr : ContinuousOn (fun z ↦ (z, φ (u z))) U' := continuousOn_id.prodMk hv.continuousOn
  have hmaps : MapsTo (fun z ↦ (z, φ (u z))) U' (U ×ˢ φ.target) :=
    fun z hz ↦ ⟨hz.1, φ.map_source hz.2⟩
  have hiff (z : ℝ × ℝ) (hz : z ∈ U') :=
    ω.isComplexLinearMap_perturbedMFDeriv_iff_fderiv_extChartAt_comp_stdComplexLineImag_sub
      (Ks := Ks) (Kt := Kt) (J := J) (((hu.mono inter_subset_left).mdifferentiableOn
        one_ne_zero).mdifferentiableAt (hU'.mem_nhds hz)) hz.2
  -- Both sides of the equation in the chart are continuous on `U'` and agree off `z₀`.
  have hcont₁ := ((hdv.clm_apply continuousOn_const).sub (hXt.comp hgr hmaps)).continuousAt
    (f := fun z ↦ fderiv ℝ (φ ∘ u) z stdComplexLineImag -
      ω.hamiltonianVectorFieldInChartAt α Kt (z, φ (u z))) (hU'.mem_nhds hz₀U)
  have hcont₂ := ((hJ.comp hgr hmaps).clm_apply
    ((hdv.clm_apply continuousOn_const).sub (hXs.comp hgr hmaps))).continuousAt
    (f := fun z ↦ Floer.almostComplexInChartAt I α J (z, φ (u z)) (fderiv ℝ (φ ∘ u) z
      stdComplexLineReal - ω.hamiltonianVectorFieldInChartAt α Ks (z, φ (u z))))
    (hU'.mem_nhds hz₀U)
  refine (hiff z₀ hz₀U).2 (tendsto_nhds_unique (l := 𝓝[≠] z₀)
    (hcont₁.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcont₂.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_))
  filter_upwards [nhdsWithin_le_nhds (hU'.mem_nhds hz₀U), self_mem_nhdsWithin] with z hz hne
  exact ((hiff z hz).1 (hfl z hz.1 hne)).symm

end FloerEquation

section Continuity

omit [FiniteDimensional ℝ E]

/-- Continuity of the coordinate vector field in the chart at `x₀` gives continuity of the
tangent bundle section within `U × M` at `(z₀, x₀)`. Only continuity *within* the chart target is
needed, even when `x₀` lies on the boundary. -/
theorem continuousWithinAt_hamiltonianVectorField_of_continuousOn_inChartAt
    (ω : SmoothTwoForm I M) {Q : Type*} [TopologicalSpace Q] {K : Q → M → ℝ} {U : Set Q}
    {z₀ : Q} (hz₀ : z₀ ∈ U) {x₀ : M}
    (hK : ContinuousOn (ω.hamiltonianVectorFieldInChartAt x₀ K) (U ×ˢ (extChartAt I x₀).target)) :
    ContinuousWithinAt (fun p : Q × M ↦
      (⟨p.2, ω.hamiltonianVectorField (K p.1) p.2⟩ : TangentBundle I M)) (U ×ˢ univ) (z₀, x₀) := by
  refine (FiberBundle.continuousWithinAt_totalSpace E _).2 ⟨continuousWithinAt_snd, ?_⟩
  -- Work over the chart source, a neighbourhood of the base point.
  have hsrc : U ×ˢ (extChartAt I x₀).source ∈ 𝓝[U ×ˢ univ] (z₀, x₀) :=
    nhdsWithin_prod self_mem_nhdsWithin (extChartAt_source_mem_nhdsWithin x₀)
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hsrc
  have hc := (continuousOn_id (s := U)).prodMap (continuousOn_extChartAt (I := I) x₀)
  refine ((hK.comp hc ((mapsTo_id U).prodMap (extChartAt I x₀).mapsTo)).congr
    ?_) _ ⟨hz₀, mem_extChartAt_source x₀⟩
  intro p hp
  rw [Function.comp_apply, Prod.map_apply, hamiltonianVectorFieldInChartAt_apply,
    (extChartAt I x₀).left_inv hp.2]
  exact (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _
    (TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source hp.2) _).symm

/-- If the Hamiltonian vector field is continuous in the chart at `x₀` over a neighbourhood
of `z₀`, then it is continuous at `(z₀, x₀)` as a map into the tangent bundle. -/
theorem continuousAt_hamiltonianVectorField_of_continuousOn_inChartAt
    (ω : SmoothTwoForm I M) {Q : Type*} [TopologicalSpace Q] {K : Q → M → ℝ} {U : Set Q}
    {z₀ : Q} (hU : U ∈ 𝓝 z₀) {x₀ : M}
    (hK : ContinuousOn (ω.hamiltonianVectorFieldInChartAt x₀ K) (U ×ˢ (extChartAt I x₀).target)) :
    ContinuousAt (fun p : Q × M ↦
      (⟨p.2, ω.hamiltonianVectorField (K p.1) p.2⟩ : TangentBundle I M)) (z₀, x₀) :=
  (ω.continuousWithinAt_hamiltonianVectorField_of_continuousOn_inChartAt
    (mem_of_mem_nhds hU) hK).continuousAt (prod_mem_nhds hU Filter.univ_mem)

/-- If the Hamiltonian vector field in every chart is continuous over a parameter set `U`, then
the field is continuous on `U × M` as a map into the tangent bundle. -/
theorem continuousOn_hamiltonianVectorField_of_continuousOn_inChartAt
    (ω : SmoothTwoForm I M) {Q : Type*} [TopologicalSpace Q] {K : Q → M → ℝ} {U : Set Q}
    (hK : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α K)
      (U ×ˢ (extChartAt I α).target)) :
    ContinuousOn (fun p : Q × M ↦
      (⟨p.2, ω.hamiltonianVectorField (K p.1) p.2⟩ : TangentBundle I M)) (U ×ˢ univ) := by
  rintro ⟨z₀, x₀⟩ ⟨hz₀, -⟩
  exact ω.continuousWithinAt_hamiltonianVectorField_of_continuousOn_inChartAt hz₀ (hK x₀)

/-- **Continuity of the Floer energy density from chart readings.** If
`u` is `C¹` on an open set `U` of the domain and the Hamiltonian vector fields of `K_s` and `K_t`,
read in the chart at every point `α`, are continuous on `U × (extChartAt I α).target`, then the
Floer energy density of `u` is continuous on `U`. -/
theorem continuousOn_floerEnergyDensity_of_continuousOn_inChartAt
    (ω : SmoothTwoForm I M) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Ks)
      (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α Kt)
      (U ×ˢ (extChartAt I α).target)) :
    ContinuousOn (ω.floerEnergyDensity Ks Kt u) U :=
  ω.continuousOn_floerEnergyDensity hU hu
    (ω.continuousOn_hamiltonianVectorField_of_continuousOn_inChartAt hXs)
    (ω.continuousOn_hamiltonianVectorField_of_continuousOn_inChartAt hXt)

end Continuity

end SmoothTwoForm

end TauCeti

end Atlas

section SymplecticChart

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
    hω.mvfderiv_hamiltonianVectorField_comp hφ hsurj hform hKt',
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]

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

end SymplecticChart

section CylindricalChart

open Filter Function
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SmoothTwoForm I M} {ω₀ : SymplecticForm V} {H : ℝ → M → ℝ} {H' : ℝ → V → ℝ} {B : Set M}

/-- **The cylindrical Floer equation in a symplectic chart.** Let `φ` be a smooth partial
diffeomorphism from `M` onto an open subset of `V`, pulling the symplectic form `ω₀` back to the
nondegenerate form `ω` at the points of `B ⊆ φ.source`, and let `H'` be a `C¹` Hamiltonian on `V`
with `H t = H' t ∘ φ` near every point of `B`. At a point `z` of an open set on which `u` is `Cⁿ`,
`n ≠ 0`, with `u z ∈ B`, the coordinate map `φ ∘ u` has the energy density of `u` for the
cylindrical perturbation `H_t dt`, and solves the coordinate Floer equation for the structure `J'`
read in the chart wherever `u` solves the Floer equation for `J`. -/
theorem floerEnergyDensity_comp_and_isComplexLinearMap_of_contMDiffOn (hω : ω.IsNondegenerate)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ) (hH' : ContDiff ℝ 1 (uncurry H'))
    (hBφ : B ⊆ φ.source) {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u U) {z : ℝ × ℝ} (hz : z ∈ U) (huz : u z ∈ B) :
    ω₀.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) (φ ∘ u) z =
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ∧
      ∀ {J : AlmostComplexStructure (TangentSpace I (u z))} {J' : AlmostComplexStructure V},
        IsComplexLinearMap J J' (mvfderiv I φ (u z)).toLinearMap →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) J'
          (ω₀.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H' w.2) (φ ∘ u) z).toLinearMap := by
  have hum := (hu.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt hn
  have hφx := φ.mdifferentiableAt (by simp) (hBφ huz)
  have hsurj := (φ.bijective_mvfderiv (by simp) (hBφ huz)).surjective
  have hH'z := (hH'.comp (contDiff_prodMk_right z.2)).differentiable one_ne_zero (φ (u z))
  exact ⟨hω.floerEnergyDensity_comp hum hφx hsurj (hφ _ huz) EventuallyEq.rfl (hHH' z.2 _ huz)
      (differentiableAt_const _) hH'z,
    fun hJJ' hfl ↦ (hω.isComplexLinearMap_perturbedFDeriv_comp_iff hum hφx hsurj (hφ _ huz)
      EventuallyEq.rfl (hHH' z.2 _ huz) (differentiableAt_const _) hH'z hJJ').2 hfl⟩

end TauCeti.SmoothTwoForm.IsNondegenerate

end CylindricalChart

end
