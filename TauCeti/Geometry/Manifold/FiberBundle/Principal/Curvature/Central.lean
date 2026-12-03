/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Coadjoint
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge

/-!
# The central curvature class of a principal bundle

Let `P → B` be a smooth principal `G`-bundle with Lie algebra `𝔤`, and let `ν ∈ 𝔤*` be fixed by the
coadjoint action, `ν ∘ Ad(g) = ν` for every `g ∈ G`. Such a covector vanishes on `[𝔤, 𝔤]`, so it
only sees the central part of a `𝔤`-valued form: for a compact group, with its invariant splitting
`𝔤 = 𝔷 ⊕ [𝔤, 𝔤]`, the coadjoint-fixed covectors are functionals on the centre `𝔷`, and for a
connected one they are all of them. This file shows that pairing the curvature of a connection
with `ν` gives a closed two-form on the base whose de Rham class depends only on the bundle. For a
connected group these classes, over all `ν`, are the components of the class of the central
curvature in `H²(B; 𝔷)`. For a disconnected group the component group acts on `𝔷`, possibly
nontrivially, and the central curvature has a class with coefficients in the flat bundle
`P ×_Ad 𝔷`; only its components along the coadjoint-fixed covectors are treated here.

**Pairings of tensorial forms descend.** A tensorial form `η` of type `Ad` on the total space
(`TauCeti.PrincipalBundle.IsAdTensorialForm`) is horizontal and satisfies `R_g^* η = Ad(g⁻¹) ∘ η`,
so the real form `⟨ν, η⟩` is horizontal and invariant under the action. It is therefore basic for
the bundle projection `π` (`TauCeti.PrincipalBundle.IsAdTensorialForm.isBasic_mapCoeff`), and it is
the pullback of a unique form `⟨ν, η⟩_B` on the base
(`TauCeti.PrincipalBundle.IsAdTensorialForm.descendedPairing`,
`TauCeti.PrincipalBundle.IsAdTensorialForm.eq_descendedPairing_iff`). No connectedness of `G` is
needed: `ν` is fixed by the whole group, so the pairing is invariant under every component.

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

(`TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_add`): the central parts of the
curvatures differ by the exterior derivative of the central part of `a`, which, unlike `⟨ν, A⟩`, is
a form on the base. Hence the de Rham class `[c_ν(A)] ∈ H²(B)` is the same for all connection forms
(`TauCeti.PrincipalBundle.IsConnectionForm.deRhamCohomology_mk_curvaturePairing_eq`), so it is an
invariant of the principal bundle. A flat connection, `F_A = 0`, has `c_ν(A) = 0`, so if some
connection is flat then the class of every connection vanishes
(`TauCeti.PrincipalBundle.IsConnectionForm.deRhamCohomology_mk_curvaturePairing_eq_zero_of_flat`):
a principal bundle with a nonzero central curvature class carries no flat connection.

**Gauge invariance.** A gauge transformation `Φ_u` transforms the curvature by `Ad(u⁻¹)`, which `ν`
does not see, so the central curvature form itself is gauge invariant, `c_ν(Φ_u^* A) = c_ν(A)`
(`TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_mpullback_gaugeMap`), for the whole
gauge group and whether or not `G` is connected.

## Main definitions

* `TauCeti.PrincipalBundle.IsAdTensorialForm.descendedPairing`: the form `⟨ν, η⟩_B` on the base
  whose pullback is the pairing of a tensorial form `η` with a coadjoint-fixed `ν`.
* `TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing`: the central curvature form
  `c_ν(A) = ⟨ν, F_A⟩_B`.

## Main results

* `TauCeti.PrincipalBundle.IsAdTensorialForm.isBasic_mapCoeff`: the pairing of a tensorial form
  with a coadjoint-fixed covector is basic.
* `TauCeti.PrincipalBundle.IsConnectionForm.isClosed_curvaturePairing`: `c_ν(A)` is closed.
* `TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_add`:
  `c_ν(A + a) = c_ν(A) + d ⟨ν, a⟩_B`.
* `TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_eq_add_mextDerivₗ`:
  `c_ν(A) = c_ν(A') + d ⟨ν, A - A'⟩_B` for two connection forms.
* `TauCeti.PrincipalBundle.IsConnectionForm.deRhamCohomology_mk_curvaturePairing_eq`: the class
  `[c_ν(A)]` does not depend on the connection.
* `TauCeti.PrincipalBundle.IsConnectionForm.deRhamCohomology_mk_curvaturePairing_eq_zero_of_flat`:
  the class vanishes when the bundle has a flat connection.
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

open Bundle Function Manifold MulOpposite Set
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj proj_smul)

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

/-! ### Pairings of tensorial forms with coadjoint-fixed covectors -/

namespace IsAdTensorialForm

variable {k : ℕ} {η η' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k}

/-- **Central pairings of tensorial forms are basic.** For a tensorial form `η` of type `Ad` and a
covector `ν` fixed by the coadjoint action, the real form `⟨ν, η⟩` is horizontal and invariant
under the action, so it is basic for the bundle projection. -/
theorem isBasic_mapCoeff (hη : IsAdTensorialForm η)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ IG G g ν = ν) :
    RoughForm.IsBasic (V := ℝ) IB (proj G P)
      (SmoothForm.mapCoeff (F := EG) (LinearMap.toContinuousLinearMap ν) η).val := by
  refine RoughForm.isBasic_of_mpullback_eq (σ := fun g : G ↦ fun x ↦ op g • x)
    (ManifoldTotalSpace.contMDiff_proj 1 G P IB IG |>.mdifferentiable one_ne_zero)
    (fun g ↦ (contMDiff_const_smul (op g)).mdifferentiable one_ne_zero)
    (fun g ↦ funext (proj_smul (op g)))
    (fun x y h ↦ .inr (exists_op_smul_eq_of_proj_eq h))
    (fun x v j hj ↦ ?_) fun g ↦ ?_
  · rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      hη.apply_eq_zero_of_mfderiv_proj_eq_zero v hj, map_zero]
  · refine funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [mpullback_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      RoughForm.mapCoeff_apply, hη.apply_mfderiv_op_smul]
    -- `ν` is fixed by the coadjoint action of `g`, which reads `ν ∘ Ad(g⁻¹)`.
    exact (Lie.coadjointRepresentation_apply g ν (η.val x v)).symm.trans
      (LinearMap.congr_fun (hν g) (η.val x v))

variable [IB.Boundaryless] [IG.Boundaryless]

/-- The **central pairing** `⟨ν, η⟩_B` of a tensorial form `η` of type `Ad` with a covector `ν`
fixed by the coadjoint action: the unique form on the base whose pullback along the bundle
projection is `⟨ν, η⟩` (`TauCeti.PrincipalBundle.IsAdTensorialForm.eq_descendedPairing_iff`). -/
def descendedPairing (hη : IsAdTensorialForm η)
    (hν : ∀ g : G, Lie.coadjointRepresentation ℝ IG G g ν = ν) : SmoothForm IB B ℝ k :=
  SmoothForm.descendedForm (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG)
    (ManifoldTotalSpace.proj_surjective G P) _ (hη.isBasic_mapCoeff hν)

variable {hν : ∀ g : G, Lie.coadjointRepresentation ℝ IG G g ν = ν}

/-- The central pairing of a tensorial form pulls back to `⟨ν, η⟩` on the total space. -/
@[simp]
theorem mpullback_proj_descendedPairing (hη : IsAdTensorialForm η) :
    SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
        (hη.descendedPairing hν) =
      SmoothForm.mapCoeff (F := EG) (LinearMap.toContinuousLinearMap ν) η :=
  SmoothForm.mpullback_descendedForm

/-- The central pairing of a tensorial form `η` is the unique form on the base pulling back to
`⟨ν, η⟩`. -/
theorem eq_descendedPairing_iff (hη : IsAdTensorialForm η) {β : SmoothForm IB B ℝ k} :
    β = hη.descendedPairing hν ↔
      SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) β =
        SmoothForm.mapCoeff (F := EG) (LinearMap.toContinuousLinearMap ν) η :=
  SmoothForm.eq_descendedForm_iff

/-- The central pairing of a tensorial form, evaluated on images of tangent vectors of the total
space under the derivative of the projection, is `⟨ν, η⟩`. -/
theorem descendedPairing_apply_mfderiv (hη : IsAdTensorialForm η) (x : ManifoldTotalSpace G P)
    (v : Fin k → TangentSpace (IB.prod IG) x) :
    (hη.descendedPairing hν).val (proj G P x) (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)) =
      ν (η.val x v) := by
  rw [descendedPairing, SmoothForm.descendedForm_apply_mfderiv, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply]
  -- `ν` read as a continuous functional on the model space `EG`.
  rfl

/-- The central pairing is additive in the tensorial form. -/
theorem descendedPairing_add (hη : IsAdTensorialForm η) (hη' : IsAdTensorialForm η') :
    (hη.add hη').descendedPairing hν = hη.descendedPairing hν + hη'.descendedPairing hν := by
  symm
  rw [eq_descendedPairing_iff, map_add, mpullback_proj_descendedPairing,
    mpullback_proj_descendedPairing, map_add]

end IsAdTensorialForm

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
  (hA.isAdTensorialForm_gaugeCurvature hβ).descendedPairing hν

variable {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆}
  {hν : ∀ g : G, Lie.coadjointRepresentation ℝ IG G g ν = ν}

/-- The central curvature form pulls back to the pairing `⟨ν, F_A⟩` of `ν` with the curvature. -/
@[simp]
theorem mpullback_proj_curvaturePairing (hA : IsConnectionForm A) :
    SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
        (hA.curvaturePairing hβ hν) =
      SmoothForm.mapCoeff (F := EG) (LinearMap.toContinuousLinearMap ν) (gaugeCurvature β A) :=
  IsAdTensorialForm.mpullback_proj_descendedPairing _

/-- The central curvature form is the unique form on the base pulling back to `⟨ν, F_A⟩`. -/
theorem eq_curvaturePairing_iff (hA : IsConnectionForm A) {φ : SmoothForm IB B ℝ 2} :
    φ = hA.curvaturePairing hβ hν ↔
      SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) φ =
        SmoothForm.mapCoeff (F := EG) (LinearMap.toContinuousLinearMap ν) (gaugeCurvature β A) :=
  IsAdTensorialForm.eq_descendedPairing_iff _

/-- The central curvature form, evaluated on images of tangent vectors of the total space under
the derivative of the projection, is `⟨ν, F_A⟩`. -/
theorem curvaturePairing_apply_mfderiv (hA : IsConnectionForm A) (x : ManifoldTotalSpace G P)
    (v : Fin 2 → TangentSpace (IB.prod IG) x) :
    (hA.curvaturePairing hβ hν).val (proj G P x)
        (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)) =
      ν ((gaugeCurvature β A).val x v) :=
  IsAdTensorialForm.descendedPairing_apply_mfderiv _ x v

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
curvature forms of `A + a` and `A` differ by the exterior derivative of the central pairing of `a`:
`c_ν(A + a) = c_ν(A) + d ⟨ν, a⟩_B`. -/
theorem curvaturePairing_add {a : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) (ha : IsAdTensorialForm a) :
    (hA.add_isAdTensorialForm ha).curvaturePairing hβ hν =
      hA.curvaturePairing hβ hν + mextDerivₗ IB 1 (ha.descendedPairing hν) := by
  symm
  rw [eq_curvaturePairing_iff, map_add, mpullback_proj_curvaturePairing_eq_mextDerivₗ,
    ← SmoothForm.mextDerivₗ_mpullback, IsAdTensorialForm.mpullback_proj_descendedPairing,
    ← map_add, ← map_add]
  exact (Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ hβ hν (A + a)).symm

/-- **Two connections.** The central curvature forms of two connection forms `A` and `A'` differ
by the exterior derivative of the central pairing of the tensorial one-form `A - A'`:
`c_ν(A) = c_ν(A') + d ⟨ν, A - A'⟩_B`. -/
theorem curvaturePairing_eq_add_mextDerivₗ (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    hA.curvaturePairing hβ hν = hA'.curvaturePairing hβ hν +
      mextDerivₗ IB 1 ((hA.isAdTensorialForm_sub hA').descendedPairing hν) := by
  symm
  rw [eq_curvaturePairing_iff, map_add, mpullback_proj_curvaturePairing_eq_mextDerivₗ,
    ← SmoothForm.mextDerivₗ_mpullback, IsAdTensorialForm.mpullback_proj_descendedPairing,
    ← map_add, ← map_add, add_sub_cancel]
  exact (Lie.mapCoeff_gaugeCurvature_eq_mextDerivₗ hβ hν A).symm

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
theorem curvaturePairing_eq_zero_of_flat (hA : IsConnectionForm A)
    (hflat : gaugeCurvature β A = 0) : hA.curvaturePairing hβ hν = 0 := by
  rw [eq_comm, eq_curvaturePairing_iff, map_zero, hflat, map_zero]

/-- **Flat connections force the central curvature class to vanish.** If the bundle carries a
flat connection form `A'`, then the central curvature class `[c_ν(A)]` of every connection form
`A` is zero. -/
theorem deRhamCohomology_mk_curvaturePairing_eq_zero_of_flat (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (hflat : gaugeCurvature β A' = 0) :
    deRhamCohomology.mk IB 2
        ⟨hA.curvaturePairing hβ hν, hA.isClosed_curvaturePairing.mem_closedForms⟩ = 0 := by
  refine (deRhamCohomology_mk_curvaturePairing_eq hA hA').trans ?_
  rw [deRhamCohomology.mk_eq_zero_iff]
  simp only [curvaturePairing_eq_zero_of_flat hA' hflat, zero_mem]

/-- **The central curvature form is gauge invariant.** For every element `u` of the gauge group,
`c_ν(Φ_u^* A) = c_ν(A)`: the gauge transformation changes the curvature by `Ad(u⁻¹)`, which the
coadjoint-fixed covector `ν` does not see. -/
theorem curvaturePairing_mpullback_gaugeMap (hA : IsConnectionForm A)
    {u : ManifoldTotalSpace G P → G} (hu : u ∈ gaugeGroup G P IB IG) :
    (hA.mpullback_gaugeMap hu).curvaturePairing hβ hν = hA.curvaturePairing hβ hν := by
  rw [eq_curvaturePairing_iff, mpullback_proj_curvaturePairing]
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, SmoothForm.coe_mapCoeff,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, RoughForm.mapCoeff_apply,
    hA.gaugeCurvature_mpullback_gaugeMap_apply hβ (contMDiff_of_mem_gaugeGroup hu)]
  -- `ν` is fixed by the coadjoint action of `u(x)`, which reads `ν ∘ Ad(u(x)⁻¹)`.
  exact (Lie.coadjointRepresentation_apply (u x) ν _).symm.trans
    (LinearMap.congr_fun (hν (u x)) ((gaugeCurvature β A).val x ![v, w]))

end IsConnectionForm

end TauCeti.PrincipalBundle
