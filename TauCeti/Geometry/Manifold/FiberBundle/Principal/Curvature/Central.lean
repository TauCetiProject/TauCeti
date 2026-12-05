/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Coadjoint
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge

/-!
# The central curvature class of a principal bundle

Let `P → B` be a smooth principal `G`-bundle with Lie algebra `𝔤`, and let `ν ∈ 𝔤*` be fixed by the
coadjoint action, `ν ∘ Ad(g) = ν` for every `g ∈ G`. Such a covector vanishes on `[𝔤, 𝔤]`, so it
is a functional on `𝔤/[𝔤, 𝔤]` and sees a `𝔤`-valued form only modulo brackets. This file shows
that pairing the curvature of a connection with `ν` gives a closed two-form on the base whose de
Rham class depends only on the bundle.

The name *central* comes from the case `𝔤 = 𝔷 ⊕ [𝔤, 𝔤]`, with `𝔷` the centre, which holds for
instance for a compact group with its invariant splitting. There `𝔤/[𝔤, 𝔤] = 𝔷`, so `ν` only sees
the central part of a form, and for a compact connected group every functional on `𝔷` extended by
zero on `[𝔤, 𝔤]` is coadjoint-fixed: the classes over all `ν` are then the components of the class
of the central curvature in `H²(B; 𝔷)`. In general `𝔤/[𝔤, 𝔤]` need not be `𝔷`: for the Heisenberg
group `𝔷 = [𝔤, 𝔤]`, so every coadjoint-fixed `ν` vanishes on the centre. For a disconnected group
the component group may act nontrivially, and only the components along coadjoint-fixed covectors
are treated here.

The pairing of a tensorial form `η` with `ν` descends to the base as the form `⟨ν, η⟩_B`
(`TauCeti.PrincipalBundle.descendedPairing`, for the `Ad`-invariant map `L = ν`); no
connectedness of `G` is needed.

**The central curvature form.** The curvature `F_A` of a connection form `A` is tensorial, so it
gives the two-form `c_ν(A) = ⟨ν, F_A⟩_B` on the base, with `π^* c_ν(A) = ⟨ν, F_A⟩`
(`TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing`). As `ν` kills brackets, the bracket
term of `F_A = dA + ½ [A ∧ A]` drops out and `π^* c_ν(A) = d⟨ν, A⟩`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_proj_curvaturePairing_eq_mextDerivₗ`). The
one-form `⟨ν, A⟩` on the total space is in general not basic, since `⟨ν, A⟩(ξ♯) = ν(ξ)`, so this
does not make `c_ν(A)` exact; but it makes `c_ν(A)` closed
(`TauCeti.PrincipalBundle.IsConnectionForm.isClosed_curvaturePairing`).

**Change of connection.** Every connection form is `A + a` for a tensorial one-form `a`, and

`c_ν(A + a) = c_ν(A) + d ⟨ν, a⟩_B`

(`TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_add`): the pairings of the curvatures
with `ν` differ by the exterior derivative of the pairing `⟨ν, a⟩_B` of `a` with `ν`, which, unlike
`⟨ν, A⟩`, is a form on the base. Hence the de Rham class `[c_ν(A)] ∈ H²(B)` is the same for all
connection forms
(`TauCeti.PrincipalBundle.IsConnectionForm.deRhamCohomology_mk_curvaturePairing_eq`), so it is an
invariant of the principal bundle. A flat connection, `F_A = 0`, has `c_ν(A) = 0`, so if some
connection is flat then the class of every connection vanishes
(`IsConnectionForm.deRhamCohomology_mk_curvaturePairing_eq_zero_of_gaugeCurvature_eq_zero`):
a principal bundle with a nonzero central curvature class carries no flat connection.

**Gauge invariance.** A gauge transformation `Φ_u` transforms the curvature by `Ad(u⁻¹)`, which `ν`
does not see, so the central curvature form itself is gauge invariant, `c_ν(Φ_u^* A) = c_ν(A)`
(`TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_mpullback_gaugeMap`), for the whole
gauge group and whether or not `G` is connected.

## Main definitions

* `TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing`: the central curvature form
  `c_ν(A) = ⟨ν, F_A⟩_B`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.isClosed_curvaturePairing`: `c_ν(A)` is closed.
* `TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_add`:
  `c_ν(A + a) = c_ν(A) + d ⟨ν, a⟩_B`.
* `TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_eq_add_mextDerivₗ`:
  `c_ν(A) = c_ν(A') + d ⟨ν, A - A'⟩_B` for two connection forms.
* `TauCeti.PrincipalBundle.IsConnectionForm.deRhamCohomology_mk_curvaturePairing_eq`: the class
  `[c_ν(A)]` does not depend on the connection.
* `IsConnectionForm.deRhamCohomology_mk_curvaturePairing_eq_zero_of_gaugeCurvature_eq_zero`: the
  class vanishes when the bundle has a flat connection.
* `TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_mpullback_gaugeMap`: `c_ν(A)` is
  gauge invariant.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969,
  Chapter XII, §1 (the Weil homomorphism: invariant polynomials of the curvature give closed forms
  on the base whose classes do not depend on the connection).
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, Appendix C (closed curvature forms and the independence of
  their classes from the connection).
-/

public section

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {ν : Module.Dual ℝ (GroupLieAlgebra IG G)}

/-! ### The central curvature form -/

namespace IsConnectionForm

variable [IB.Boundaryless] [IG.Boundaryless]
  {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- The **central curvature form** `c_ν(A) = ⟨ν, F_A⟩_B` of a connection form `A` and a covector
`ν` fixed by the coadjoint action: the two-form on the base whose pullback along the bundle
projection is the pairing `⟨ν, F_A⟩` of `ν` with the curvature
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_proj_curvaturePairing`). Here `β` is the
bracket of the Lie algebra, read on the model space. -/
def curvaturePairing (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (hν : ∀ g : G, Lie.coadjointRepresentation ℝ IG G g ν = ν) :
    SmoothForm IB B ℝ 2 :=
  descendedPairing (fun g ↦ Lie.toContinuousLinearMap_apply_adjointContinuousLinearMap (hν g))
    ⟨gaugeCurvature β A, mem_adTensorialForms.2 (hA.isAdTensorialForm_gaugeCurvature hβ)⟩

variable {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆}
  {hν : ∀ g : G, Lie.coadjointRepresentation ℝ IG G g ν = ν}

/-- The central curvature form pulls back to the pairing `⟨ν, F_A⟩` of `ν` with the curvature. -/
@[simp]
theorem mpullback_proj_curvaturePairing (hA : IsConnectionForm A) :
    SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
        (hA.curvaturePairing hβ hν) =
      SmoothForm.mapCoeff (F := EG) (LinearMap.toContinuousLinearMap ν) (gaugeCurvature β A) :=
  mpullback_proj_descendedPairing

/-- The central curvature form is the unique form on the base pulling back to `⟨ν, F_A⟩`. -/
theorem eq_curvaturePairing_iff (hA : IsConnectionForm A) {φ : SmoothForm IB B ℝ 2} :
    φ = hA.curvaturePairing hβ hν ↔
      SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) φ =
        SmoothForm.mapCoeff (F := EG) (LinearMap.toContinuousLinearMap ν) (gaugeCurvature β A) :=
  eq_descendedPairing_iff

/-- The central curvature form, evaluated on images of tangent vectors of the total space under
the derivative of the projection, is `⟨ν, F_A⟩`. -/
theorem curvaturePairing_apply_mfderiv (hA : IsConnectionForm A) (x : ManifoldTotalSpace G P)
    (v : Fin 2 → TangentSpace (IB.prod IG) x) :
    (hA.curvaturePairing hβ hν).val (proj G P x)
        (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)) =
      ν ((gaugeCurvature β A).val x v) := by
  -- Read `ν` as the wrapper `LinearMap.toContinuousLinearMap ν` on the model space `EG`.
  rw [← show ⇑(LinearMap.toContinuousLinearMap ν : EG →L[ℝ] ℝ) = ν from
    LinearMap.coe_toContinuousLinearMap' _]
  exact descendedPairing_apply_mfderiv x v

/-- **The central curvature form pulls back to an exact form.** Since `ν` kills brackets, the
pullback of `c_ν(A)` to the total space is `d⟨ν, A⟩`. The one-form `⟨ν, A⟩` is in general not
basic, so this does not make `c_ν(A)` exact on the base. -/
theorem mpullback_proj_curvaturePairing_eq_mextDerivₗ (hA : IsConnectionForm A) :
    SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
        (hA.curvaturePairing hβ hν) =
      mextDerivₗ (IB.prod IG) 1
        (SmoothForm.mapCoeff (F := EG) (LinearMap.toContinuousLinearMap ν) A) := by
  rw [mpullback_proj_curvaturePairing]
  exact Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ hβ hν A

/-- **The central curvature form is closed.** -/
theorem isClosed_curvaturePairing (hA : IsConnectionForm A) :
    (hA.curvaturePairing hβ hν).IsClosed := by
  rw [← (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).isClosed_mpullback_iff
    (ManifoldTotalSpace.proj_surjective G P), ← SmoothForm.mem_closedForms_iff_isClosed]
  -- Its pullback to the total space is exact.
  rw [mpullback_proj_curvaturePairing_eq_mextDerivₗ]
  exact mextDerivₗ_mem_closedForms _ 1 _

/-- **Change of connection.** For a connection form `A` and a tensorial one-form `a`, the central
curvature forms of `A + a` and `A` differ by the exterior derivative of the pairing `⟨ν, a⟩_B` of
`a` with `ν`: `c_ν(A + a) = c_ν(A) + d ⟨ν, a⟩_B`. -/
theorem curvaturePairing_add {a : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) (ha : IsAdTensorialForm a) :
    (hA.add_isAdTensorialForm ha).curvaturePairing hβ hν =
      hA.curvaturePairing hβ hν + mextDerivₗ IB 1
        (descendedPairing
          (fun g ↦ Lie.toContinuousLinearMap_apply_adjointContinuousLinearMap (hν g))
          ⟨a, mem_adTensorialForms.2 ha⟩) := by
  symm
  simp only [eq_curvaturePairing_iff, map_add, mpullback_proj_curvaturePairing_eq_mextDerivₗ,
    ← SmoothForm.mextDerivₗ_mpullback, mpullback_proj_descendedPairing]
  simpa only [map_add] using (Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ hβ hν (A + a)).symm

/-- **Two connections.** The central curvature forms of two connection forms `A` and `A'` differ
by the exterior derivative of the pairing with `ν` of the tensorial one-form `A - A'`:
`c_ν(A) = c_ν(A') + d ⟨ν, A - A'⟩_B`. -/
theorem curvaturePairing_eq_add_mextDerivₗ (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    hA.curvaturePairing hβ hν = hA'.curvaturePairing hβ hν +
      mextDerivₗ IB 1
        (descendedPairing
          (fun g ↦ Lie.toContinuousLinearMap_apply_adjointContinuousLinearMap (hν g))
          ⟨A - A', mem_adTensorialForms.2 (hA.isAdTensorialForm_sub hA')⟩) := by
  -- `A = A' + (A - A')`, and `curvaturePairing` does not depend on the proof of being a connection.
  simpa only [add_sub_cancel] using
    curvaturePairing_add (hβ := hβ) (hν := hν) hA' (hA.isAdTensorialForm_sub hA')

/-- **The central curvature class does not depend on the connection.** Any two connection forms
`A` and `A'` have cohomologous central curvature forms, `[c_ν(A)] = [c_ν(A')]` in `H²(B)`: the
class is an invariant of the principal bundle. -/
theorem deRhamCohomology_mk_curvaturePairing_eq (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') :
    deRhamCohomology.mk IB 2
        ⟨hA.curvaturePairing hβ hν, hA.isClosed_curvaturePairing.mem_closedForms⟩ =
      deRhamCohomology.mk IB 2
        ⟨hA'.curvaturePairing hβ hν, hA'.isClosed_curvaturePairing.mem_closedForms⟩ := by
  -- The two forms differ by the exact form `d ⟨ν, A - A'⟩_B`.
  rw [← sub_eq_zero, ← map_sub, deRhamCohomology.mk_eq_zero_iff]
  simp only [Submodule.coe_sub, curvaturePairing_eq_add_mextDerivₗ hA hA', add_sub_cancel_left,
    exactForms_succ]
  exact LinearMap.mem_range_self _ _

/-- A flat connection form, `F_A = 0`, has vanishing central curvature form. -/
theorem curvaturePairing_eq_zero_of_gaugeCurvature_eq_zero (hA : IsConnectionForm A)
    (hflat : gaugeCurvature β A = 0) : hA.curvaturePairing hβ hν = 0 := by
  rw [eq_comm, eq_curvaturePairing_iff, map_zero, hflat, map_zero]

/-- **Flat connections force the central curvature class to vanish.** If the bundle carries a
flat connection form `A'`, then the central curvature class `[c_ν(A)]` of every connection form
`A` is zero. -/
theorem deRhamCohomology_mk_curvaturePairing_eq_zero_of_gaugeCurvature_eq_zero
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A') (hflat : gaugeCurvature β A' = 0) :
    deRhamCohomology.mk IB 2
        ⟨hA.curvaturePairing hβ hν, hA.isClosed_curvaturePairing.mem_closedForms⟩ = 0 := by
  refine (deRhamCohomology_mk_curvaturePairing_eq hA hA').trans ?_
  rw [deRhamCohomology.mk_eq_zero_iff]
  simp only [curvaturePairing_eq_zero_of_gaugeCurvature_eq_zero hA' hflat, zero_mem]

/-- **The central curvature form is gauge invariant.** For every element `u` of the gauge group,
`c_ν(Φ_u^* A) = c_ν(A)`: the gauge transformation changes the curvature by `Ad(u⁻¹)`, which the
coadjoint-fixed covector `ν` does not see. -/
theorem curvaturePairing_mpullback_gaugeMap (hA : IsConnectionForm A)
    {u : ManifoldTotalSpace G P → G} (hu : u ∈ gaugeGroup G P IB IG) :
    (hA.mpullback_gaugeMap hu).curvaturePairing hβ hν = hA.curvaturePairing hβ hν := by
  rw [eq_curvaturePairing_iff, mpullback_proj_curvaturePairing]
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  simp only [SmoothBundleForm.eval₂_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    hA.gaugeCurvature_mpullback_gaugeMap_apply hβ (contMDiff_of_mem_gaugeGroup hu)]
  exact Lie.toContinuousLinearMap_apply_adjointContinuousLinearMap (hν (u x)⁻¹)
    ((gaugeCurvature β A).val x ![v, w])

end IsConnectionForm

end TauCeti.PrincipalBundle
