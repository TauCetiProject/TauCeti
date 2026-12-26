/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge

import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer

/-!
# The central curvature class of a principal bundle

Let `P → B` be a smooth principal `G`-bundle with Lie algebra `𝔤`, and let `L : 𝔤 → F` be a
continuous linear map invariant under the adjoint action, `L ∘ Ad(g) = L` for every `g ∈ G`. Such
a map vanishes on `[𝔤, 𝔤]` (`TauCeti.Lie.apply_lie_eq_zero_of_apply_adjointContinuousLinearMap_eq`),
so it factors through `𝔤/[𝔤, 𝔤]` and sees a `𝔤`-valued form only modulo brackets. This file shows
that applying `L` to the curvature of a connection gives a closed `F`-valued two-form on the base,
which changes by an exact form when the connection changes; for real-valued `L` its de Rham class
depends only on the bundle.

The basic example is a covector `ν ∈ 𝔤*` fixed by the coadjoint action, read on the model space
(`TauCeti.Lie.toContinuousLinearMap_apply_adjointContinuousLinearMap`). The name *central* comes
from the case `𝔤 = 𝔷 ⊕ [𝔤, 𝔤]`, with `𝔷` the centre, which holds for instance for a compact group
with its invariant splitting. There `𝔤/[𝔤, 𝔤] = 𝔷`, and for a compact connected group the
projection `L : 𝔤 → 𝔷` along `[𝔤, 𝔤]` is `Ad`-invariant: the form below is then the central part
`F^𝔷_A` of the curvature. In general `𝔤/[𝔤, 𝔤]` need not be `𝔷`: for the Heisenberg group
`𝔷 = [𝔤, 𝔤]`, so every `Ad`-invariant `L` vanishes on the centre. For a disconnected group the
component group may act nontrivially on `𝔷`, and only its `Ad`-invariant quotients are treated
here; the projection onto `𝔷`, which is `Ad`-equivariant but not invariant, and the central part
of the curvature with values in the flat bundle `P ×_Ad 𝔷` are treated in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Projection`.

The image under `L` of a tensorial form `η` descends to the base as the form `⟨L, η⟩_B`
(`TauCeti.PrincipalBundle.descendedPairing`); no connectedness of `G` is needed.

**The central curvature form.** The curvature `F_A` of a connection form `A` is tensorial, so it
gives the two-form `c_L(A) = ⟨L, F_A⟩_B` on the base, with `π^* c_L(A) = L ∘ F_A`
(`TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing`). As `L` kills brackets, the bracket
term of `F_A = dA + ½ [A ∧ A]` drops out and `π^* c_L(A) = d(L ∘ A)`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_proj_curvaturePairing_eq_mextDerivₗ`). The
one-form `L ∘ A` on the total space is in general not basic, since `(L ∘ A)(ξ♯) = L ξ`, so this
does not make `c_L(A)` exact; but it makes `c_L(A)` closed
(`TauCeti.PrincipalBundle.IsConnectionForm.isClosed_curvaturePairing`).

**Change of connection.** Every connection form is `A + a` for a tensorial one-form `a`, and

`c_L(A + a) = c_L(A) + d ⟨L, a⟩_B`

(`TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_add`): the images of the curvatures
under `L` differ by the exterior derivative of the descended form `⟨L, a⟩_B`, which, unlike
`L ∘ A`, is a form on the base. For real-valued `L`, hence the de Rham class
`[c_L(A)] ∈ H²(B)` is the same for all connection forms
(`TauCeti.PrincipalBundle.IsConnectionForm.deRhamCohomology_mk_curvaturePairing_eq`), so it is an
invariant of the principal bundle. A flat connection, `F_A = 0`, has `c_L(A) = 0`, so if some
connection is flat then the class of every connection vanishes
(`IsConnectionForm.deRhamCohomology_mk_curvaturePairing_eq_zero_of_gaugeCurvature_eq_zero`):
a principal bundle with a nonzero central curvature class carries no flat connection.

**Gauge invariance.** A gauge transformation `Φ_u` transforms the curvature by `Ad(u⁻¹)`, which `L`
does not see, so the central curvature form itself is gauge invariant, `c_L(Φ_u^* A) = c_L(A)`
(`TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_mpullback_gaugeMap`), for the whole
gauge group and whether or not `G` is connected.

**The affine space of central curvatures.** For real-valued `L`, suppose that some `ξ ∈ 𝔤` fixed
by the adjoint action has `L ξ = 1`. Then the one-form `π^* b ⊗ ξ` is tensorial for every one-form
`b` on the base, and adding it to `A` adds `db` to the central curvature. So the central
curvatures of the connections on `P` are exactly the forms `c_L(A) + η` with `η` exact
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_curvaturePairing_eq_add_iff`).

## Main definitions

* `TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing`: the central curvature form
  `c_L(A) = ⟨L, F_A⟩_B`.

## Main results

* `TauCeti.PrincipalBundle.descendedPairing_mpullback_proj_mapCoeff`: `⟨L, π^* (ℓ ∘ b)⟩_B = b`
  when `L ∘ ℓ = id`.
* `TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_apply_eq_mpullback`: along a local
  section `s` of `P`, `c_L(A) = L ∘ s^* F_A`.
* `TauCeti.PrincipalBundle.IsConnectionForm.isClosed_curvaturePairing`: `c_L(A)` is closed.
* `TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_add`:
  `c_L(A + a) = c_L(A) + d ⟨L, a⟩_B`.
* `TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_eq_add_mextDerivₗ`:
  `c_L(A) = c_L(A') + d ⟨L, A - A'⟩_B` for two connection forms.
* `TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_mpullback_gaugeMap`: `c_L(A)` is
  gauge invariant.
* `TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing_sub_mem_exactForms`: for real `L`,
  `c_L(A) - c_L(A')` is exact.
* `TauCeti.PrincipalBundle.IsConnectionForm.deRhamCohomology_mk_curvaturePairing_eq`: for real
  `L`, the class `[c_L(A)]` does not depend on the connection.
* `TauCeti.PrincipalBundle.IsConnectionForm.exists_curvaturePairing_eq_add_iff`: given `ξ` fixed by
  the adjoint action with `L ξ = 1`, the central curvatures form the affine space
  `c_L(A) + d Ω¹(B)`.
* `IsConnectionForm.deRhamCohomology_mk_curvaturePairing_eq_zero_of_gaugeCurvature_eq_zero`: the
  class vanishes when the bundle has a flat connection.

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

/-! ### Descended pairings of forms pulled back from the base -/

section DescendedPairing

variable [IB.Boundaryless] [IG.Boundaryless] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L : EG →L[ℝ] F} {hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X}
  {k : ℕ}

omit [FiniteDimensional ℝ EG] in
/-- **The descended pairing of a pulled-back form.** If `ℓ` is a right inverse of `L`,
`L ∘ ℓ = id`, and the pullback `π^* (ℓ ∘ b)` of a form `b` on the base is tensorial, then
`⟨L, π^* (ℓ ∘ b)⟩_B = b`. -/
theorem descendedPairing_mpullback_proj_mapCoeff {ℓ : F →L[ℝ] EG}
    (hℓ : L.comp ℓ = ContinuousLinearMap.id ℝ F) {b : SmoothForm IB B F k}
    (ha : IsAdTensorialForm (SmoothForm.mpullback (proj G P)
      (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) (SmoothForm.mapCoeff ℓ b))) :
    descendedPairing hL ⟨_, mem_adTensorialForms.2 ha⟩ = b := by
  rw [eq_comm, eq_descendedPairing_iff, ← SmoothForm.mpullback_mapCoeff,
    SmoothForm.mapCoeff_mapCoeff, hℓ, SmoothForm.mapCoeff_id, LinearMap.id_apply]

end DescendedPairing

/-! ### The central curvature form -/

namespace IsConnectionForm

variable [IB.Boundaryless] [IG.Boundaryless]
  {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {β : EG →L[ℝ] EG →L[ℝ] EG}

section Form

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {L : EG →L[ℝ] F}

/-- The **central curvature form** `c_L(A) = ⟨L, F_A⟩_B` of a connection form `A` and a
continuous linear map `L` invariant under the adjoint action, `L ∘ Ad(g) = L`: the two-form on the
base whose pullback along the bundle projection is the image `L ∘ F_A` of the curvature
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_proj_curvaturePairing`). Here `β` is the
bracket of the Lie algebra, read on the model space. -/
def curvaturePairing (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A)
    (hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X) :
    SmoothForm IB B F 2 :=
  descendedPairing hL
    ⟨gaugeCurvature β A, mem_adTensorialForms.2 (hA.isAdTensorialForm_gaugeCurvature hβ)⟩

variable {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆}
  {hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X}

/-- The central curvature form pulls back to the image `L ∘ F_A` of the curvature. -/
@[simp]
theorem mpullback_proj_curvaturePairing (hA : IsConnectionForm A) :
    SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
        (hA.curvaturePairing hβ hL) =
      SmoothForm.mapCoeff L (gaugeCurvature β A) :=
  mpullback_proj_descendedPairing

/-- The central curvature form is the unique form on the base pulling back to `L ∘ F_A`. -/
theorem eq_curvaturePairing_iff (hA : IsConnectionForm A) {φ : SmoothForm IB B F 2} :
    φ = hA.curvaturePairing hβ hL ↔
      SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) φ =
        SmoothForm.mapCoeff L (gaugeCurvature β A) :=
  eq_descendedPairing_iff

/-- The central curvature form, evaluated on images of tangent vectors of the total space under
the derivative of the projection, is `L ∘ F_A`. -/
theorem curvaturePairing_apply_mfderiv (hA : IsConnectionForm A) (x : ManifoldTotalSpace G P)
    (v : Fin 2 → TangentSpace (IB.prod IG) x) :
    (hA.curvaturePairing hβ hL).val (proj G P x)
        (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)) =
      L ((gaugeCurvature β A).val x v) :=
  descendedPairing_apply_mfderiv x v

/-- **The central curvature form along a local section.** For a local section `s` of `P`
differentiable at `x`, `c_L(A)(v₁, v₂) = L ((s^* F_A)(v₁, v₂))` at `x`. -/
theorem curvaturePairing_apply_eq_mpullback (hA : IsConnectionForm A) {s : ∀ y, P y} {x : B}
    (hs : MDifferentiableAt IB (IB.prod IG)
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩) x)
    (v : Fin 2 → TangentSpace IB x) :
    (hA.curvaturePairing hβ hL).val x v =
      L (TauCeti.mpullback (F := EG) IB (IB.prod IG)
        (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, s y⟩)
        (gaugeCurvature β A).val x v) := by
  -- The projection carries the lifts `ds(v₁)`, `ds(v₂)` back to `v₁`, `v₂`; the base point of `s x`
  -- is `x` only propositionally, so the form is transported along that equality.
  have hpt : ∀ (y : B), y = x → ∀ w : Fin 2 → EB,
      (hA.curvaturePairing hβ hL).val y w = (hA.curvaturePairing hβ hL).val x w := by
    rintro _ rfl w
    rfl
  rw [TauCeti.mpullback_apply, ← curvaturePairing_apply_mfderiv (hβ := hβ) (hL := hL) hA]
  refine .symm ((hpt _ (ManifoldTotalSpace.proj_homeomorph G x _) _).trans ?_)
  exact congrArg _ (funext fun i ↦ ManifoldTotalSpace.mfderiv_proj_mfderiv_homeomorph_mk hs _)

/-- **The central curvature form pulls back to an exact form.** Since `L` kills brackets, the
pullback of `c_L(A)` to the total space is `d(L ∘ A)`. The one-form `L ∘ A` is in general not
basic, so this does not make `c_L(A)` exact on the base. -/
theorem mpullback_proj_curvaturePairing_eq_mextDerivₗ (hA : IsConnectionForm A) :
    SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
        (hA.curvaturePairing hβ hL) =
      mextDerivₗ (IB.prod IG) 1 (SmoothForm.mapCoeff L A) := by
  rw [mpullback_proj_curvaturePairing]
  -- `L` applied to the bracket `β a b = ⁅a, b⁆` vanishes, as `L` is `Ad`-invariant.
  exact mapCoeff_gaugeCurvature_eq_mextDerivₗ β L (fun a b ↦ (congrArg L (hβ a b)).trans
    (Lie.apply_lie_eq_zero_of_apply_adjointContinuousLinearMap_eq hL a b)) A

/-- **The central curvature form is closed.** -/
theorem isClosed_curvaturePairing (hA : IsConnectionForm A) :
    (hA.curvaturePairing hβ hL).IsClosed := by
  rw [← (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).isClosed_mpullback_iff
    (ManifoldTotalSpace.proj_surjective G P)]
  -- Its pullback to the total space is exact.
  rw [mpullback_proj_curvaturePairing_eq_mextDerivₗ]
  exact SmoothForm.isClosed_mextDerivₗ _

/-- **Change of connection.** For a connection form `A` and a tensorial one-form `a`, the central
curvature forms of `A + a` and `A` differ by the exterior derivative of the descended form
`⟨L, a⟩_B` of `a`: `c_L(A + a) = c_L(A) + d ⟨L, a⟩_B`. -/
theorem curvaturePairing_add {a : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) (ha : IsAdTensorialForm a) :
    (hA.add_isAdTensorialForm ha).curvaturePairing hβ hL =
      hA.curvaturePairing hβ hL +
        mextDerivₗ IB 1 (descendedPairing hL ⟨a, mem_adTensorialForms.2 ha⟩) := by
  rw [eq_comm, eq_curvaturePairing_iff,
    ← mpullback_proj_curvaturePairing (hβ := hβ) (hL := hL) (hA.add_isAdTensorialForm ha)]
  simp only [map_add, mpullback_proj_curvaturePairing_eq_mextDerivₗ,
    ← SmoothForm.mextDerivₗ_mpullback, mpullback_proj_descendedPairing]

/-- **Two connections.** The central curvature forms of two connection forms `A` and `A'` differ
by the exterior derivative of the descended form of the tensorial one-form `A - A'`:
`c_L(A) = c_L(A') + d ⟨L, A - A'⟩_B`. -/
theorem curvaturePairing_eq_add_mextDerivₗ (hA : IsConnectionForm A) (hA' : IsConnectionForm A') :
    hA.curvaturePairing hβ hL = hA'.curvaturePairing hβ hL +
      mextDerivₗ IB 1
        (descendedPairing hL ⟨A - A', mem_adTensorialForms.2 (hA.isAdTensorialForm_sub hA')⟩) := by
  -- `A = A' + (A - A')`, and `curvaturePairing` does not depend on the proof of being a connection.
  simpa only [add_sub_cancel] using
    curvaturePairing_add (hβ := hβ) (hL := hL) hA' (hA.isAdTensorialForm_sub hA')

/-- A flat connection form, `F_A = 0`, has vanishing central curvature form. -/
theorem curvaturePairing_eq_zero_of_gaugeCurvature_eq_zero (hA : IsConnectionForm A)
    (hflat : gaugeCurvature β A = 0) : hA.curvaturePairing hβ hL = 0 := by
  rw [eq_comm, eq_curvaturePairing_iff, map_zero, hflat, map_zero]

/-- **The central curvature form of a connection with constant curvature direction**: if
`F_A = π^* φ ⊗ ξ` for a real two-form `φ` on the base and a fixed vector `ξ` of the Lie algebra,
then `c_L(A) = φ ⊗ L ξ`. -/
theorem curvaturePairing_eq_mapCoeff_toSpanSingleton (hA : IsConnectionForm A)
    {φ : SmoothForm IB B ℝ 2} {ξ : EG}
    (hF : ∀ (x : ManifoldTotalSpace G P) (v : Fin 2 → TangentSpace (IB.prod IG) x),
      (gaugeCurvature β A).val x v =
        φ.val (proj G P x) (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)) • ξ) :
    hA.curvaturePairing hβ hL =
      SmoothForm.mapCoeff (ContinuousLinearMap.toSpanSingleton ℝ (L ξ)) φ := by
  rw [eq_comm, eq_curvaturePairing_iff]
  refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [SmoothForm.mpullback_apply, SmoothForm.coe_mapCoeff, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply, RoughForm.mapCoeff_apply, hF,
    ContinuousLinearMap.toSpanSingleton_apply, map_smul]

/-- **The central curvature form is gauge invariant.** For every element `u` of the gauge group,
`c_L(Φ_u^* A) = c_L(A)`: the gauge transformation changes the curvature by `Ad(u⁻¹)`, which the
`Ad`-invariant map `L` does not see. -/
theorem curvaturePairing_mpullback_gaugeMap (hA : IsConnectionForm A)
    {u : ManifoldTotalSpace G P → G} (hu : u ∈ gaugeGroup G P IB IG) :
    (hA.mpullback_gaugeMap hu).curvaturePairing hβ hL = hA.curvaturePairing hβ hL := by
  rw [eq_curvaturePairing_iff, mpullback_proj_curvaturePairing]
  refine SmoothBundleForm.ext_eval₂ fun x v w ↦ ?_
  simp only [SmoothBundleForm.eval₂_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    hA.gaugeCurvature_mpullback_gaugeMap_apply hβ (contMDiff_of_mem_gaugeGroup hu)]
  exact hL (u x)⁻¹ ((gaugeCurvature β A).val x ![v, w])

end Form

/-! ### The central curvature class -/

variable {L : EG →L[ℝ] ℝ} {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆}
  {hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X}

/-- **Two central curvature forms differ by an exact form**: for a real-valued `Ad`-invariant `L`,
`c_L(A) - c_L(A') = d ⟨L, A - A'⟩_B` is exact. -/
theorem curvaturePairing_sub_mem_exactForms (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') :
    hA.curvaturePairing hβ hL - hA'.curvaturePairing hβ hL ∈ exactForms IB B 2 := by
  rw [curvaturePairing_eq_add_mextDerivₗ hA hA', add_sub_cancel_left, exactForms_succ]
  exact LinearMap.mem_range_self _ _

/-- **The central curvature class does not depend on the connection.** For a real-valued
`Ad`-invariant `L`, any two connection forms `A` and `A'` have cohomologous central curvature
forms, `[c_L(A)] = [c_L(A')]` in `H²(B)`: the class is an invariant of the principal bundle. -/
theorem deRhamCohomology_mk_curvaturePairing_eq (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') :
    deRhamCohomology.mk IB 2
        ⟨hA.curvaturePairing hβ hL, hA.isClosed_curvaturePairing.mem_closedForms⟩ =
      deRhamCohomology.mk IB 2
        ⟨hA'.curvaturePairing hβ hL, hA'.isClosed_curvaturePairing.mem_closedForms⟩ := by
  rw [← sub_eq_zero, ← map_sub, deRhamCohomology.mk_eq_zero_iff, Submodule.coe_sub]
  exact curvaturePairing_sub_mem_exactForms (hβ := hβ) hA hA'

/-- **Flat connections force the central curvature class to vanish.** If the bundle carries a
flat connection form `A'`, then the central curvature class `[c_L(A)]` of every connection form
`A` is zero. -/
theorem deRhamCohomology_mk_curvaturePairing_eq_zero_of_gaugeCurvature_eq_zero
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A') (hflat : gaugeCurvature β A' = 0) :
    deRhamCohomology.mk IB 2
        ⟨hA.curvaturePairing hβ hL, hA.isClosed_curvaturePairing.mem_closedForms⟩ = 0 := by
  refine (deRhamCohomology_mk_curvaturePairing_eq hA hA').trans ?_
  rw [deRhamCohomology.mk_eq_zero_iff]
  simp only [curvaturePairing_eq_zero_of_gaugeCurvature_eq_zero hA' hflat, zero_mem]

/-! ### The affine space of central curvatures -/

omit [FiniteDimensional ℝ EG] in
/-- The tensorial one-form `π^* b ⊗ ξ` of a one-form `b` on the base and an element `ξ` fixed by
the adjoint action, with descended pairing `⟨L, π^* b ⊗ ξ⟩ = L(ξ) b`. -/
private theorem exists_descendedPairing_eq {ξ : EG}
    (hξ : ∀ g : G, Lie.adjointContinuousLinearMap (I := IG) g ξ = ξ) (hLξ : L ξ = 1)
    (b : SmoothForm IB B ℝ 1) :
    ∃ (a : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (ha : IsAdTensorialForm a),
      descendedPairing hL ⟨a, mem_adTensorialForms.2 ha⟩ = b := by
  let c := SmoothForm.mapCoeff (ContinuousLinearMap.toSpanSingleton ℝ ξ) b
  -- The values `b(v) ξ` of `c` are fixed by the adjoint action.
  have hc : ∀ (g : G) (x : B) (v : Fin 1 → TangentSpace IB x),
      Lie.adjointContinuousLinearMap (I := IG) g (c.val x v) = c.val x v := fun g x v ↦ by
    simp only [c, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    exact ((Lie.adjointContinuousLinearMap (I := IG) g).map_smul _ ξ).trans
      (congrArg _ (hξ g))
  have ha := isAdTensorialForm_mpullback_proj_of_forall_adjoint (P := P) c hc
  -- `L ∘ (t ↦ t ξ)` is the identity of `ℝ`, so `⟨L, π^* c⟩ = b`.
  exact ⟨_, ha, descendedPairing_mpullback_proj_mapCoeff (hL := hL)
    (ContinuousLinearMap.ext fun t ↦ by simp [hLξ]) ha⟩

/-- **The central curvatures form an affine space modelled on the exact two-forms.** Let `ξ` be
an element of the Lie algebra fixed by the adjoint action with `L ξ = 1`. A two-form `η` on the
base satisfies `c_L(A') = c_L(A) + η` for some connection form `A'` exactly when `η` is exact.
The forward direction holds for every `Ad`-invariant `L`; the element `ξ` provides, for a
primitive `b` of `η`, the connection form `A + π^* b ⊗ ξ`. -/
theorem exists_curvaturePairing_eq_add_iff {ξ : EG}
    (hξ : ∀ g : G, Lie.adjointContinuousLinearMap (I := IG) g ξ = ξ) (hLξ : L ξ = 1)
    (hA : IsConnectionForm A) {η : SmoothForm IB B ℝ 2} :
    (∃ (A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
        (hA' : IsConnectionForm A'), hA'.curvaturePairing hβ hL = hA.curvaturePairing hβ hL + η) ↔
      η ∈ exactForms IB B 2 := by
  rw [exactForms_succ]
  constructor
  · rintro ⟨A', hA', h⟩
    rw [curvaturePairing_eq_add_mextDerivₗ hA' hA, add_left_cancel_iff] at h
    exact ⟨_, h⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨a, ha, hab⟩ := exists_descendedPairing_eq (P := P) hξ hLξ b
    exact ⟨A + a, hA.add_isAdTensorialForm ha, by rw [curvaturePairing_add hA ha, hab]⟩

end IsConnectionForm

end TauCeti.PrincipalBundle
