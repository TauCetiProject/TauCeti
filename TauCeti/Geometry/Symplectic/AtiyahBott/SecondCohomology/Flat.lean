/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AtiyahBott.SecondCohomology
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Frame
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
import TauCeti.Geometry.Manifold.DeRham.Integration.Localization
import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective
import TauCeti.Geometry.Manifold.DifferentialForm.Poincare
import TauCeti.Geometry.Manifold.PartitionOfUnity.Basic

/-!
# Duality `H²_A ≃ (H⁰_A)*` at a central curvature over a closed connected surface

Let `P → Σ` be a smooth principal `G`-bundle over a closed oriented surface, `κ` a symmetric
nondegenerate bilinear form on the Lie algebra `𝔤` invariant under the adjoint action, and `A` a
connection form whose curvature `F_A` takes values fixed by the adjoint action of `G`, hence in the
centre of `𝔤`: a flat connection, or a connection of constant central curvature
`F_A = X ⊗ vol_Σ` with `X` fixed by the adjoint action. The second cohomology
`H²_A(Σ; ad P) = Ω²(Σ; ad P) / im d_A` (`TauCeti.PrincipalBundle.adCohomologyTwo`) pairs with
the parallel sections `H⁰_A(Σ; ad P) = ker d_A` by `([c], ξ) ↦ ∫_Σ κ(c, ξ)`
(`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing`). This file proves that the map
`H²_A → (H⁰_A)*` of the pairing is injective, and bijective when `Σ` is preconnected, with no
further hypothesis on the structure group
(`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_injective`,
`TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_bijective`).
The curvature of the connection that `A` induces on `ad P` is `[F_A, ·] = 0`, so this is twisted
Poincaré duality in top degree for the flat local system `ad P`; for a commutative structure group
it is `TauCeti.PrincipalBundle.adCohomologyTwo.poincarePairing_bijective_of_isMulCommutative`.

Surjectivity holds for every connection once `H⁰_A` is finite-dimensional, as it is over a
preconnected base (`adCohomologyTwo.poincarePairing_surjective`). Injectivity follows from a
representation theorem: **every linear functional `λ` on `H²_A` is integration against a parallel
section**, `λ [c] = ∫_Σ κ(c, ξ)` for some `ξ ∈ H⁰_A`
(`TauCeti.PrincipalBundle.adCohomologyTwo.exists_mem_ker_forall_apply_mk_eq`). So a class pairing
to zero with every parallel section is killed by every functional, and is zero. The proof uses
local parallel frames of `ad P`, and reduces to real forms through them:

* **Local flattening.** The curvature is the pullback `π^* c` of a two-form `c` on the surface
  with fixed values. Near each point `c = dα` for a one-form `α` with fixed values, and the
  connection `A - π^* α` is flat there. Its local parallel frames of `ad P`
  (`TauCeti.PrincipalBundle.IsConnectionForm.exists_parallelFrame`) are parallel for `A`, because
  adding a one-form with central values does not change the covariant derivative of sections of
  `ad P` (`TauCeti.gaugeCovariantDeriv_add_of_apply_eq_zero`).
* **Parallel charts.** So every point has arbitrarily small open neighbourhoods `U` diffeomorphic
  to the plane, with a frame `v ↦ ζ_v` of `ad P` parallel over `U`.
* **Local exactness.** For a real two-form `f` supported in such a `U`, `d_A ((π^* b) ζ_v)` is
  `(π^* db) ζ_v` when `b` is supported in `U`
  (`TauCeti.PrincipalBundle.IsConnectionForm.adCovariantExtDeriv_baseFormSMul`), so `(π^* f) ζ_v`
  is exact as soon as `f = db` for a one-form `b` supported in `U`, that is, as soon as
  `∫_Σ f = 0` (`TauCeti.exists_mextDeriv_eq_of_tsupport_subset_of_integralTopForm_eq_zero`). So
  `λ [(π^* f) ζ_v] = (∫_Σ f) κ(w, v)` for a vector `w` of the Lie algebra depending only on the
  chart (the private `ParallelChart.exists_forall_apply_mk_baseFormSMul_eq`).
* **Gluing.** On the overlap of two charts the parallel sections `ζ_w` and `ζ'_{w'}` that these
  vectors define agree: both are parallel, so it suffices to compare them at one point, which a bump
  form concentrated near that point does through `λ`. A partition of unity glues them into one
  parallel section `ξ`.
* **Representation.** In a chart every tensorial two-form is a combination `Σ_k (π^* f_k) ζ_{e_k}`
  over a basis `e_k`, so `λ [c] = ∫_Σ κ(c, ξ)` follows from the local formula.

For a disconnected structure group the centre of `𝔤` need not consist of fixed vectors, and a
curvature with central but not fixed values is not treated here.

## Main results

All in the namespace `TauCeti.PrincipalBundle.adCohomologyTwo`, for a connection form whose
curvature takes values fixed by the adjoint action.

* `exists_mem_ker_forall_apply_mk_eq`: every functional on `H²_A` is integration against a
  parallel section.
* `poincarePairing_injective`: the pairing `H²_A → (H⁰_A)*` is injective.
* `poincarePairing_bijective`, `poincarePairingEquiv`: over a closed preconnected oriented surface
  it is a linear isomorphism.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2 (the duality
  `H²_A ≅ (H⁰_A)*` of the deformation complex of a flat connection, and the central constant
  curvature `X_P ⊗ vol_Σ` of a central Yang–Mills connection).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §§5 and 7 (Poincaré
  duality in top degree, and cohomology with values in a flat bundle).
-/

public section

noncomputable section

open Bundle Function Manifold Module Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B]
  [FiniteDimensional ℝ EG]
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  (o : Manifold.Orientation IB B (Fin 2))
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- A **parallel chart** of a connection form `A`: an open set `U` of the base diffeomorphic to
the model space, with a frame `v ↦ ζ_v` of the adjoint bundle whose sections are parallel at every
point over `U`. -/
private structure ParallelChart (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (β : EG →L[ℝ] EG →L[ℝ] EG) where
  /-- The open set of the base. -/
  U : TopologicalSpace.Opens B
  /-- A diffeomorphism from the model space onto `U`. -/
  Φ : EB ≃ₘ⟮𝓘(ℝ, EB), IB⟯ U
  /-- The frame of the adjoint bundle. -/
  Z : EG →ₗ[ℝ] adTensorialForms G P IB IG 0
  frame : ∀ x, proj G P x ∈ U → ∃ g : G, ∀ v,
    (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
      Lie.adjointContinuousLinearMap (I := IG) g v
  parallel : ∀ v x, proj G P x ∈ U →
    (gaugeCovariantDeriv β A (Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).val
      x = 0

/-! ### Flattening by central one-forms -/

/-- A connection form `A` is **flat up to central one-forms near every point** when every point of
the base has a neighbourhood over which `A + a` is flat, for some tensorial one-form `a` all of
whose brackets `[a(v), z]` vanish. Such an `a` does not change the covariant derivative of sections
of `ad P` (`TauCeti.gaugeCovariantDeriv_add_of_apply_eq_zero`): the connection that `A` induces on
`ad P` is flat. -/
private def IsFlatModCenter (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (β : EG →L[ℝ] EG →L[ℝ] EG) : Prop :=
  ∀ b : B, ∃ a : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1, IsAdTensorialForm a ∧
    (∀ x v z, β (a.val x v) z = 0) ∧
    ∀ᶠ b' in 𝓝 b, ∀ x, proj G P x = b' → (gaugeCurvature β (A + a)).val x = 0

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] [IB.Boundaryless] [IG.Boundaryless]
  [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] in
include hβ in
/-- A vector fixed by the adjoint action has vanishing brackets: it is central. -/
private theorem apply_eq_zero_of_forall_adjoint {y : EG}
    (hy : ∀ g : G, Lie.adjointContinuousLinearMap (I := IG) g y = y) (z : EG) : β y z = 0 := by
  have := IG.t2Space_of_lieGroup (G := G) ∞
  have hz := (LieModule.mem_maxTrivSubmodule ℝ (GroupLieAlgebra IG G) (GroupLieAlgebra IG G)
    _).1 (Lie.mem_center_of_forall_adjointContinuousLinearMap_eq hy) z
  exact (hβ _ _).trans ((lie_skew (L := GroupLieAlgebra IG G) _ _).symm.trans
    (by rw [hz, neg_zero]; rfl))

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] [IB.Boundaryless] [IG.Boundaryless]
  [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] in
/-- The vectors fixed by the adjoint action are the image of a continuous linear projection. -/
private theorem exists_projection_forall_adjoint :
    ∃ p : EG →L[ℝ] EG, (∀ y (g : G), Lie.adjointContinuousLinearMap (I := IG) g (p y) = p y) ∧
      ∀ y, (∀ g : G, Lie.adjointContinuousLinearMap (I := IG) g y = y) → p y = y := by
  let Ad (g : G) : EG →L[ℝ] EG := Lie.adjointContinuousLinearMap (I := IG) g
  let W : Submodule ℝ EG :=
    ⨅ g : G, LinearMap.ker ((Ad g - ContinuousLinearMap.id ℝ EG : EG →L[ℝ] EG) : EG →ₗ[ℝ] EG)
  have hW {y : EG} : y ∈ W ↔ ∀ g : G, Lie.adjointContinuousLinearMap (I := IG) g y = y := by
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact forall_congr' fun g ↦ sub_eq_zero
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  exact ⟨LinearMap.toContinuousLinearMap (W.subtype ∘ₗ W.projectionOnto W' hW'),
    fun y ↦ hW.1 (W.projectionOnto W' hW' y).property,
    fun y hy ↦ congrArg Subtype.val (W.projectionOnto_apply_left hW' ⟨y, hW.2 hy⟩)⟩

omit [CompactSpace B] [FiniteDimensional ℝ EB] [T2Space B] in
include hβ in
/-- A curvature with values fixed by the adjoint action is the pullback `π^* c` of a two-form `c`
on the base with fixed values: it is tensorial and its values are invariant, so it is basic. -/
private theorem exists_mpullback_eq_gaugeCurvature (hA : IsConnectionForm A)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v) :
    ∃ c : SmoothForm IB B EG 2,
      SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) c =
        gaugeCurvature β A ∧
      ∀ (g : G) b u, Lie.adjointContinuousLinearMap (I := IG) g (c.val b u) = c.val b u := by
  have hπ := ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG
  have hFt := hA.isAdTensorialForm_gaugeCurvature hβ
  have hbasic : RoughForm.IsBasic (V := EG) IB (proj G P) (gaugeCurvature β A).val :=
    isBasic_proj_of_mpullback_eq (fun x v j hj ↦ hFt.apply_eq_zero_of_mfderiv_proj_eq_zero v hj)
      fun g ↦ funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
        rw [mpullback_apply, hFt.apply_mfderiv_op_smul, hF]
  refine ⟨SmoothForm.descendedForm hπ (ManifoldTotalSpace.proj_surjective G P) _ hbasic,
    SmoothForm.mpullback_descendedForm, fun g b u ↦ ?_⟩
  -- Every tangent vector of the base is the image of one of the total space.
  obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
  choose v hv using fun k ↦ hπ.surjective_mfderiv (by simp) x (u k)
  rw [show u = fun k ↦ mfderiv (IB.prod IG) IB (proj G P) x (v k) from
    funext fun k ↦ (hv k).symm, SmoothForm.descendedForm_apply_mfderiv]
  exact hF g x v

omit [CompactSpace B] in
include hβ in
/-- **Local flattening.** Over a base of dimension at most two, a connection form whose curvature
takes values fixed by the adjoint action is flat up to central one-forms near every point. The
curvature is the pullback `π^* c` of a two-form `c` on the base with fixed values, closed for
dimension reasons. A primitive of `c` near a point, projected onto the fixed vectors, is a one-form
`α` with fixed values and `dα = c` there, and `a = -π^* α` is tensorial with central values, so
that `F_(A + a) = F_A + da = π^* (c - dα)` vanishes there. -/
private theorem isFlatModCenter_of_forall_adjoint (hA : IsConnectionForm A)
    (hdim : finrank ℝ EB ≤ 2)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v) :
    IsFlatModCenter A β := by
  intro b₀
  obtain ⟨c, hcF, hc⟩ := exists_mpullback_eq_gaugeCurvature hβ hA hF
  obtain ⟨p, hpW, hp⟩ := exists_projection_forall_adjoint (G := G) (IG := IG)
  -- A primitive `ψ` of `c` near `b₀`, projected onto the fixed vectors.
  obtain ⟨U, hU, ψ, hψ, hdψ⟩ := exists_mextDeriv_eq_nhds (I := IB) (r := ⊤) le_top
    c.isSmoothForm (x := b₀) (.of_forall fun _ ↦ by
      rw [mextDeriv_eq_zero_of_finrank_le hdim]; rfl)
  set α : SmoothForm IB B EG 1 := SmoothForm.mapCoeff p ⟨ψ, hψ.mem_smoothBundleForms⟩
  have hαc : ∀ b ∈ U, (mextDerivₗ IB 1 α).val b = c.val b := fun b hb ↦
    ContinuousAlternatingMap.ext fun u ↦ by
      rw [SmoothForm.mextDerivₗ_mapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
        mextDerivₗ_apply, hdψ b hb, hp _ (fun g ↦ hc g b u)]
  have hα (g : G) (b : B) (u : Fin 1 → TangentSpace IB b) :
      Lie.adjointContinuousLinearMap (I := IG) g ((-α).val b u) = (-α).val b u := by
    simp only [α, Submodule.coe_neg, Pi.neg_apply, neg_apply, SmoothForm.coe_mapCoeff,
      RoughForm.mapCoeff_apply]
    exact (map_neg (Lie.adjointContinuousLinearMap (I := IG) g : EG →L[ℝ] EG) _).trans
      (congrArg Neg.neg (hpW _ g))
  -- The one-form `a = -π^* α` is tensorial with central values.
  set a := SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) (-α)
  have hcent (x : ManifoldTotalSpace G P) (v : Fin 1 → TangentSpace (IB.prod IG) x) (z : EG) :
      β (a.val x v) z = 0 := by
    rw [SmoothForm.coe_mpullback, mpullback_apply]
    exact apply_eq_zero_of_forall_adjoint hβ (fun g ↦ hα g _ _) z
  refine ⟨a, isAdTensorialForm_mpullback_proj_of_forall_adjoint (-α) hα, hcent,
    Filter.mem_of_superset hU fun b hb x hx ↦ ?_⟩
  -- `F_(A + a) = F_A + da = π^* (c - dα)`, and `dα = c` over `U`.
  have hskew (u w : EG) : β u w = -β w u :=
    (hβ u w).trans ((lie_skew (L := GroupLieAlgebra IG G) u w).symm.trans
      (congrArg Neg.neg (hβ w u).symm))
  rw [gaugeCurvature_add_of_apply_eq_zero β hskew hcent, ← hcF, SmoothForm.mextDerivₗ_mpullback,
    ← map_add, SmoothForm.coe_mpullback]
  refine mpullback_apply_eq_zero ?_
  rw [hx, map_neg,
    Submodule.coe_add, Pi.add_apply, Submodule.coe_neg, Pi.neg_apply, hαc b hb, add_neg_cancel]

/-! ### Parallel charts -/

omit [CompactSpace B] in
include hβ in
/-- **Parallel charts exist.** For a connection form flat up to central one-forms near every
point, every point has parallel charts inside any of its neighbourhoods. -/
private theorem exists_parallelChart (hA : IsConnectionForm A) (hF : IsFlatModCenter A β)
    (b : B) {N : Set B} (hN : N ∈ 𝓝 b) :
    ∃ C : ParallelChart A β, b ∈ C.U ∧ (C.U : Set B) ⊆ N := by
  obtain ⟨a, ha, hcent, hflat⟩ := hF b
  obtain ⟨U, hU, hbU, hUN, Z, hframe, hpar⟩ :=
    (hA.add_isAdTensorialForm ha).exists_parallelFrame hβ hflat hN
  obtain ⟨W, hbW, hWU, ⟨Ψ⟩⟩ := exists_opens_subset_diffeomorph_euclideanSpace (n := ⊤)
    (BoundarylessManifold.isInteriorPoint (I := IB) (x := b)) (hU.mem_nhds hbU)
  exact ⟨⟨W, (toEuclidean (E := EB)).toDiffeomorph.trans Ψ.symm, Z,
    fun x hx ↦ hframe x (hWU hx), fun v x hx ↦ by
      rw [← gaugeCovariantDeriv_add_of_apply_eq_zero β hcent]
      exact hpar v x (hWU hx)⟩, hbW, hWU.trans hUN⟩

omit [CompactSpace B] [T2Space B] in
/-- **Uniqueness of parallel sections.** For a connection form flat up to central one-forms near
every point, a section of `ad P` parallel over an open set `W` and vanishing at a point `x` over
`W` vanishes over a neighbourhood of `π x`. -/
private theorem eventually_apply_eq_zero_of_isFlatModCenter (hA : IsConnectionForm A)
    (hF : IsFlatModCenter A β) {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0}
    (hξ : IsAdTensorialForm ξ) {W : Set B} (hW : IsOpen W)
    (hd : ∀ x, proj G P x ∈ W → (gaugeCovariantDeriv β A ξ).val x = 0)
    {x : ManifoldTotalSpace G P} (hx : proj G P x ∈ W) (h0 : ξ.val x 0 = 0) :
    ∀ᶠ b in 𝓝 (proj G P x), ∀ x', proj G P x' = b → ξ.val x' 0 = 0 := by
  -- Near `π x`, `A + a` is flat for a central `a`, which does not change `d_A ξ`.
  obtain ⟨a, ha, hcent, hflat⟩ := hF (proj G P x)
  exact (hA.add_isAdTensorialForm ha).eventually_apply_eq_zero_of_gaugeCovariantDeriv_eq_zero hξ
    hW (fun x' hx' ↦ by rw [gaugeCovariantDeriv_add_of_apply_eq_zero β hcent, hd x' hx'])
    ((((ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).continuous.tendsto x).eventually
      hflat).mono fun _ h ↦ h _ rfl) hx h0

omit [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B]
  [FiniteDimensional ℝ EG] in
/-- Two sections of `ad P` that agree over the support of a two-form `f` on the base have the
same products `(π^* f) ζ = (π^* f) ζ'`. -/
private theorem baseFormSMul_eq_of_forall_mem_tsupport {f : SmoothForm IB B ℝ 2}
    {ζ ζ' : adTensorialForms G P IB IG 0}
    (h : ∀ x, proj G P x ∈ tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) f.val →
      (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        (ζ' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) :
    baseFormSMul f ζ = baseFormSMul f ζ' :=
  adTensorialForms_ext fun x v ↦ by
    rw [baseFormSMul_apply, baseFormSMul_apply]
    by_cases hx : proj G P x ∈ tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) f.val
    · rw [h x hx]
    · have h0 : f.val (proj G P x) (fun i ↦ mfderiv (IB.prod IG) IB (proj G P) x (v i)) = 0 := by
        rw [image_eq_zero_of_notMem_tsupport hx]
        -- The zero map at `π x` is applied to images of tangent vectors at `x`, through the
        -- identification of both tangent spaces with `EB`, so `zero_apply` does not match.
        rfl
      rw [h0, zero_smul, zero_smul]

namespace ParallelChart

/-- **Local exactness.** Over a parallel chart of a connection form `A`, the product `(π^* f) ζ_v`
of a real two-form `f` supported in the chart with a frame section is `d_A`-exact as soon as the
integral of `f` vanishes. -/
private theorem baseFormSMul_mem_range (hA : IsConnectionForm A) (C : ParallelChart A β) (v : EG)
    {f : SmoothForm IB B ℝ 2} (hfU : tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) f.val ⊆ C.U)
    (h0 : integralTopForm o f.val = 0) :
    baseFormSMul f (C.Z v) ∈ LinearMap.range (adCovariantExtDeriv hβ hA) := by
  obtain ⟨b, -, hbU, hdb⟩ := exists_mextDeriv_eq_of_tsupport_subset_of_integralTopForm_eq_zero
    (k := 1) o C.Φ (isClosed_tsupport _).isCompact hfU h0
  refine ⟨baseFormSMul b (C.Z v), ?_⟩
  rw [hA.adCovariantExtDeriv_baseFormSMul hβ b (C.Z v) fun x hx ↦ C.parallel v x (hbU hx)]
  exact congrArg (baseFormSMul · (C.Z v)) (Subtype.ext (by rw [mextDerivₗ_apply, hdb]))

/-- **The local form of a functional on `H²_A`.** Over a parallel chart, a linear functional `λ` on
`H²_A` sends the class of `(π^* f) ζ_v`, for a real two-form `f` supported in the chart, to
`(∫ f) κ(w, v)`, for a vector `w` of the Lie algebra depending only on `λ` and the chart. -/
private theorem exists_forall_apply_mk_baseFormSMul_eq (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0)
    (hA : IsConnectionForm A) (C : ParallelChart A β) (l : Module.Dual ℝ (adCohomologyTwo hβ hA)) :
    ∃ w : EG, ∀ (v : EG) (f : SmoothForm IB B ℝ 2),
      tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) f.val ⊆ C.U →
        l (adCohomologyTwo.mk hβ hA (baseFormSMul f (C.Z v))) =
          integralTopForm o f.val * κ w v := by
  -- A form `θ` of integral one supported in the chart.
  obtain ⟨θ, hθU, hθ⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one o (C.Φ 0)
    (C.U.isOpen.mem_nhds (C.Φ 0).property)
  set θ' : SmoothForm IB B ℝ 2 := θ.val
  -- The functional `v ↦ λ [(π^* θ) ζ_v]` is `κ(w, ·)` for some `w`.
  let φ : Module.Dual ℝ EG := l ∘ₗ adCohomologyTwo.mk hβ hA ∘ₗ baseFormSMulₗ θ' ∘ₗ C.Z
  have hN : κ.toBilinForm.Nondegenerate := .ofSeparatingLeft hκ'
  set w := (κ.toBilinForm.toDual hN).symm φ
  have hw (v : EG) : κ w v = l (adCohomologyTwo.mk hβ hA (baseFormSMul θ' (C.Z v))) := by
    rw [← baseFormSMulₗ_apply]
    exact (ContinuousLinearMap.toBilinForm_apply κ w v).symm.trans
      (LinearMap.BilinForm.apply_toDual_symm_apply (B := κ.toBilinForm) φ v)
  refine ⟨w, fun v f hfU ↦ ?_⟩
  -- The form `f - (∫ f) θ` has integral zero, so its product with `ζ_v` is exact.
  have hex := baseFormSMul_mem_range o hβ hA C v (f := f - integralTopForm o f.val • θ')
    (by
      rw [Submodule.coe_sub, Submodule.coe_smul]
      exact (tsupport_sub _ _).trans (union_subset hfU
        ((RoughForm.tsupport_smul_subset _ _).trans hθU))) (by
      rw [← SmoothForm.integralTopFormₗ_apply, map_sub, map_smul, SmoothForm.integralTopFormₗ_apply,
        SmoothForm.integralTopFormₗ_apply, hθ, smul_eq_mul, mul_one, sub_self])
  obtain ⟨b, hb⟩ := hex
  have hmk := (adCohomologyTwo.mk_eq_zero_iff hβ hA _).2 ⟨b, hb⟩
  rw [← baseFormSMulₗ_apply, LinearMap.map_sub₂, LinearMap.map_smul₂, baseFormSMulₗ_apply,
    baseFormSMulₗ_apply, map_sub, map_smul, sub_eq_zero] at hmk
  rw [hmk, map_smul, hw, smul_eq_mul]

omit [CompactSpace B] in
include hκ in
/-- **Compatibility of the local forms.** On the overlap of two parallel charts of a connection
flat up to central one-forms, the sections `ζ_w` and `ζ'_{w'}` attached to a functional on `H²_A`
by the local formula agree. Comparing `ζ_v` with `ζ'_u` for `ζ_v(x) = ζ'_u(x)`, which agree near
`x` as both are parallel, through a form of integral one concentrated near `x` gives
`κ(w, v) = κ(w', u)`. -/
private theorem apply_eq_apply (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : IsFlatModCenter A β) (C C' : ParallelChart A β)
    (l : Module.Dual ℝ (adCohomologyTwo hβ hA)) {w w' : EG}
    (hw : ∀ (v : EG) (f : SmoothForm IB B ℝ 2), tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) f.val ⊆ C.U →
      l (adCohomologyTwo.mk hβ hA (baseFormSMul f (C.Z v))) = integralTopForm o f.val * κ w v)
    (hw' : ∀ (v : EG) (f : SmoothForm IB B ℝ 2),
      tsupport (α := EB [⋀^Fin 2]→L[ℝ] ℝ) f.val ⊆ C'.U →
        l (adCohomologyTwo.mk hβ hA (baseFormSMul f (C'.Z v))) =
          integralTopForm o f.val * κ w' v)
    {x : ManifoldTotalSpace G P} (hx : proj G P x ∈ C.U) (hx' : proj G P x ∈ C'.U) :
    (C.Z w : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
      (C'.Z w' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 := by
  obtain ⟨g, hg⟩ := C.frame x hx
  obtain ⟨g', hg'⟩ := C'.frame x hx'
  refine sub_eq_zero.1 (hκ' _ fun y ↦ ?_)
  -- The frame vectors `v` and `u` with `ζ_v(x) = ζ'_u(x) = y`.
  set v : EG := Lie.adjointContinuousLinearMap (I := IG) g⁻¹ y
  set u : EG := Lie.adjointContinuousLinearMap (I := IG) g'⁻¹ y
  have hv : (C.Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 = y := by
    rw [hg]
    exact Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv (I := IG) g y
  have hu : (C'.Z u : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 = y := by
    rw [hg']
    exact Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv (I := IG) g' y
  -- The difference `ζ_v - ζ'_u` is parallel over the overlap and vanishes at `x`, hence near it.
  set ζ : adTensorialForms G P IB IG 0 := C.Z v - C'.Z u
  have hζval (x' : ManifoldTotalSpace G P) :
      (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x' 0 =
        (C.Z v : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x' 0 -
          (C'.Z u : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x' 0 := by
    simpa only [evalAdTensorialForms_apply] using
      map_sub (evalAdTensorialForms IB IG x') (C.Z v) (C'.Z u)
  have hζd (x' : ManifoldTotalSpace G P) (hx' : proj G P x' ∈ C.U ⊓ C'.U) :
      (gaugeCovariantDeriv β A (ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).val
        x' = 0 := by
    rw [Submodule.coe_sub, map_sub, Submodule.coe_sub, Pi.sub_apply, C.parallel v x' hx'.1,
      C'.parallel u x' hx'.2, sub_self]
  obtain ⟨O, hO, hOζ⟩ := (eventually_apply_eq_zero_of_isFlatModCenter hA hF
    (mem_adTensorialForms.1 ζ.property) (C.U ⊓ C'.U).isOpen hζd ⟨hx, hx'⟩
    (by rw [hζval, hv, hu, sub_self])).exists_mem
  -- A form `θ` of integral one supported near `π x`, in both charts.
  obtain ⟨θ, hθU, hθ⟩ := exists_compactlySupportedClosedForms_integralTopForm_eq_one o (proj G P x)
    (inter_mem hO (inter_mem (C.U.isOpen.mem_nhds hx) (C'.U.isOpen.mem_nhds hx')))
  have heq : baseFormSMul θ.val (C.Z v) = baseFormSMul θ.val (C'.Z u) :=
    baseFormSMul_eq_of_forall_mem_tsupport fun x' h ↦
      sub_eq_zero.1 ((hζval x').symm.trans (hOζ _ (hθU h).1 x' rfl))
  have h := (hw v θ.val fun b hb ↦ (hθU hb).2.1).symm.trans
    ((congrArg (fun η ↦ l (adCohomologyTwo.mk hβ hA η)) heq).trans
      (hw' u θ.val fun b hb ↦ (hθU hb).2.2))
  rw [hθ, one_mul, one_mul] at h
  -- Through the frames, `κ(ζ_w(x), y) = κ(w, v)` and `κ(ζ'_{w'}(x), y) = κ(w', u)`.
  have e₁ : κ ((C.Z w : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) y =
      κ w v := by
    rw [← hv, hg w, hg v, hκ]
  have e₂ : κ ((C'.Z w' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) y =
      κ w' u := by
    rw [← hu, hg' w', hg' u, hκ]
  rw [map_sub, sub_apply, e₁, e₂, h, sub_self]

end ParallelChart

/-! ### The representation theorem -/

namespace adCohomologyTwo

omit [IG.Boundaryless] [FiniteDimensional ℝ EG] [CompactSpace B] [FiniteDimensional ℝ EB]
  [T2Space B] in
include hκ in
/-- **Frame expansion.** In the frame `Ad(g) e_j` of a basis `e`, with `κ(e'_j, ·)` the coordinate
functionals of `e`, a vector `y` is `Σ_j κ(y, Ad(g) e'_j) Ad(g) e_j`. -/
private theorem sum_apply_smul_adjoint_eq {n : ℕ} (e : Basis (Fin n) ℝ EG) {e' : Fin n → EG}
    (hκs : ∀ u v, κ u v = κ v u) (he' : ∀ j z, κ (e' j) z = e.coord j z) (g : G) (y : EG) :
    ∑ j, κ y (Lie.adjointContinuousLinearMap (I := IG) g (e' j)) •
      Lie.adjointContinuousLinearMap (I := IG) g (e j) = y := by
  set y' : EG := Lie.adjointContinuousLinearMap (I := IG) g⁻¹ y
  have hy : Lie.adjointContinuousLinearMap (I := IG) g y' = y :=
    Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv (I := IG) g y
  have hcoef (j : Fin n) :
      κ y (Lie.adjointContinuousLinearMap (I := IG) g (e' j)) = e.repr y' j := by
    rw [← hy]
    exact (hκ g y' (e' j)).trans ((hκs _ _).trans ((he' j y').trans (e.coord_apply j y')))
  simp_rw [hcoef]
  set adg : EG →L[ℝ] EG := Lie.adjointContinuousLinearMap (I := IG) g
  have key : ∑ j, e.repr y' j • adg (e j) = adg y' := by
    conv_rhs => rw [← e.sum_repr y']
    rw [map_sum]
    simp only [map_smul]
  exact key.trans hy

omit [CompactSpace B] [FiniteDimensional ℝ EB] [T2Space B] [IB.Boundaryless] [IG.Boundaryless]
  [FiniteDimensional ℝ EG] in
/-- The section `Σ_i ρ_i ζ_i` of the adjoint bundle, for functions `ρ_i` on the base, takes the
value `Σ_i ρ_i(π x) ζ_i(x)` at `x`. -/
private theorem sum_baseFormSMul_ofFunction_apply {ι : Type*} [Fintype ι]
    (ρ : ι → C^∞⟮IB, B; 𝓘(ℝ), ℝ⟯) (ζ : ι → adTensorialForms G P IB IG 0)
    (x : ManifoldTotalSpace G P) :
    ((∑ i, baseFormSMul (SmoothForm.ofFunction (ρ i)) (ζ i) : adTensorialForms G P IB IG 0) :
      SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
      ∑ i, ρ i (proj G P x) •
        (ζ i : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 := by
  have h := map_sum (evalAdTensorialForms IB IG x)
    (fun i ↦ baseFormSMul (SmoothForm.ofFunction (ρ i)) (ζ i)) Finset.univ
  simp only [evalAdTensorialForms_apply, baseFormSMul_apply, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply] at h
  exact h

omit [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] [IB.Boundaryless] in
/-- **Gluing.** Frame sections `ζ^i_{w_i}` of parallel charts covering the base, which agree on the
overlaps, glue through a subordinate partition of unity to a parallel section of `ad P` equal to
`ζ^i_{w_i}` over each chart. -/
private theorem exists_mem_ker_forall_apply_eq (hA : IsConnectionForm A) {ι : Type*} [Finite ι]
    (C : ι → ParallelChart A β) (hcover : ∀ b, ∃ i, b ∈ (C i).U)
    (ρ : SmoothPartitionOfUnity ι IB B) (hρ : ρ.IsSubordinate fun i ↦ ((C i).U : Set B))
    (w : ι → EG)
    (hcompat : ∀ i j x, proj G P x ∈ (C i).U → proj G P x ∈ (C j).U →
      ((C i).Z (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        ((C j).Z (w j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) :
    ∃ ξ ∈ LinearMap.ker (adCovariantDeriv hβ hA), ∀ i x, proj G P x ∈ (C i).U →
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        ((C i).Z (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 := by
  classical
  have := Fintype.ofFinite ι
  set ξ : adTensorialForms G P IB IG 0 :=
    ∑ i, baseFormSMul (SmoothForm.ofFunction (ρ i)) ((C i).Z (w i))
  have hloc (i : ι) (x : ManifoldTotalSpace G P) (hx : proj G P x ∈ (C i).U) :
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        ((C i).Z (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 := by
    rw [sum_baseFormSMul_ofFunction_apply]
    exact ρ.sum_smul_eq_of_forall_eq (mem_univ _) fun j h ↦
      hcompat j i x (hρ j (subset_tsupport _ h)) hx
  refine ⟨ξ, (mem_ker_adCovariantDeriv_iff hβ hA).2 (Subtype.ext (funext fun x ↦ ?_)), hloc⟩
  obtain ⟨i, hi⟩ := hcover (proj G P x)
  -- Near `x` the section `ξ` is `ζ^i_{w_i}`, which is parallel at `x`.
  have hev : ∀ᶠ y in 𝓝 x, (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y =
      ((C i).Z (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y := by
    filter_upwards [((C i).U.isOpen.preimage
      (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG).continuous).mem_nhds hi] with y hy
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [show v = 0 from Subsingleton.elim _ _]
    exact hloc i y hy
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [gaugeCovariantDeriv_val, mextDeriv_congr_of_eventuallyEq hev, hev.self_of_nhds,
    ← gaugeCovariantDeriv_val, (C i).parallel (w i) x hi, SmoothBundleForm.val_zero_apply,
    zero_apply]

omit [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] [FiniteDimensional ℝ EG] in
include hκ in
/-- **Decomposition in parallel frames.** With a partition of unity `ρ_i` subordinate to parallel
charts, a basis `e_j` of the Lie algebra and vectors `e'_j` with `κ(e'_j, ·)` the coordinate
functionals, every tensorial two-form is `c = Σ_i Σ_j (π^* (ρ_i κ(c, ζ^i_{e'_j}))) ζ^i_{e_j}`. -/
private theorem eq_sum_sum_baseFormSMul (hκs : ∀ u v, κ u v = κ v u) {ι : Type*} [Fintype ι]
    (C : ι → ParallelChart A β) (ρ : SmoothPartitionOfUnity ι IB B)
    (hρ : ρ.IsSubordinate fun i ↦ ((C i).U : Set B)) {n : ℕ} (e : Basis (Fin n) ℝ EG)
    {e' : Fin n → EG} (he' : ∀ j z, κ (e' j) z = e.coord j z) (c : adTensorialForms G P IB IG 2) :
    c = ∑ i, ∑ j, baseFormSMul (SmoothForm.funSMulₗ (ρ i)
      (adPairing κ hκ c ((C i).Z (e' j)) : SmoothForm IB B ℝ 2)) ((C i).Z (e j)) := by
  refine adTensorialForms_ext fun x v ↦ ?_
  -- Evaluation at `(x, v)` is linear.
  let ev : adTensorialForms G P IB IG 2 →ₗ[ℝ] EG :=
    { toFun := fun η ↦ (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2).val x v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  -- The right side is `ev` applied to the sum, by definition of `ev`.
  change _ = ev _
  simp only [map_sum]
  have hval (i : ι) (j : Fin n) : ev (baseFormSMul (SmoothForm.funSMulₗ (ρ i)
      (adPairing κ hκ c ((C i).Z (e' j)) : SmoothForm IB B ℝ 2)) ((C i).Z (e j))) =
      ρ i (proj G P x) • (κ ((c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2).val x v)
        (((C i).Z (e' j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) •
          ((C i).Z (e j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) := by
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, baseFormSMul_apply, SmoothForm.coe_funSMulₗ]
    rw [smul_apply, adPairing_apply_mfderiv, SmoothForm.wedgeWith_apply_zero_right, smul_assoc]
  simp only [hval, ← Finset.smul_sum]
  refine (ρ.sum_smul_eq_of_forall_eq (mem_univ _) fun i h ↦ ?_).symm
  obtain ⟨g, hg⟩ := (C i).frame x (hρ i (subset_tsupport _ h))
  simp only [hg]
  exact sum_apply_smul_adjoint_eq hκ e hκs he' g _

omit [FiniteDimensional ℝ EB] [CompactSpace B] [T2Space B] [FiniteDimensional ℝ EG] in
/-- **The pairing with the glued section.** If a section `ξ` of `ad P` is `ζ^i_{w_i}` over every
parallel chart, then `κ(c, ξ) = Σ_i Σ_j κ(w_i, e_j) ρ_i κ(c, ζ^i_{e'_j})`. -/
private theorem adPairing_eq_sum_sum {ι : Type*}
    [Fintype ι] (C : ι → ParallelChart A β) (ρ : SmoothPartitionOfUnity ι IB B)
    (hρ : ρ.IsSubordinate fun i ↦ ((C i).U : Set B)) {n : ℕ} (e : Basis (Fin n) ℝ EG)
    {e' : Basis (Fin n) ℝ EG} (he' : ∀ z j, e'.repr z j = κ z (e j)) (w : ι → EG)
    {ξ : adTensorialForms G P IB IG 0}
    (hξ : ∀ i x, proj G P x ∈ (C i).U →
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 =
        ((C i).Z (w i) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0)
    (c : adTensorialForms G P IB IG 2) :
    (adPairing κ hκ c ξ : SmoothForm IB B ℝ 2) = ∑ i, ∑ j, κ (w i) (e j) •
      SmoothForm.funSMulₗ (ρ i) (adPairing κ hκ c ((C i).Z (e' j)) : SmoothForm IB B ℝ 2) := by
  refine SmoothBundleForm.ext fun b u ↦ ?_
  -- Lift the base point and the tangent vectors to the total space.
  obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
  choose v hv using fun k ↦ (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv
    (by simp) x (u k)
  rw [show u = fun k ↦ mfderiv (IB.prod IG) IB (proj G P) x (v k) from funext fun k ↦ (hv k).symm]
  let ev : SmoothForm IB B ℝ 2 →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ φ.val (proj G P x) fun k ↦ mfderiv (IB.prod IG) IB (proj G P) x (v k)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  -- Both sides are `ev` applied to a form, by definition of `ev`.
  change ev _ = ev _
  set y := (c : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2).val x v
  have hp (ζ : adTensorialForms G P IB IG 0) : ev (adPairing κ hκ c ζ : SmoothForm IB B ℝ 2) =
      κ y ((ζ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) :=
    (adPairing_apply_mfderiv x v).trans (SmoothForm.wedgeWith_apply_zero_right _ _ _ x v)
  have hf (i : ι) (φ : SmoothForm IB B ℝ 2) :
      ev (SmoothForm.funSMulₗ (ρ i) φ) = ρ i (proj G P x) * ev φ := by
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, SmoothForm.coe_funSMulₗ, smul_apply,
      smul_eq_mul]
  simp only [map_sum, map_smul, hf, hp, smul_eq_mul]
  -- Over each chart, `ξ = ζ^i_{w_i} = Σ_j κ(w_i, e_j) ζ^i_{e'_j}`.
  have hξi (i : ι) (h : ρ i (proj G P x) ≠ 0) : ∑ j, κ (w i) (e j) * κ y
      (((C i).Z (e' j) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) =
      κ y ((ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0) := by
    have hZ : (C i).Z (w i) = ∑ j, κ (w i) (e j) • (C i).Z (e' j) := by
      conv_lhs => rw [← e'.sum_repr (w i)]
      rw [map_sum]
      simp only [map_smul, he']
    rw [hξ i x (hρ i (subset_tsupport _ h)), ← evalAdTensorialForms_apply, hZ, map_sum]
    simp only [map_smul, evalAdTensorialForms_apply, map_sum, smul_eq_mul]
  refine (ρ.sum_smul_eq_of_forall_eq (mem_univ _) hξi).symm.trans ?_
  simp only [smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Every functional on `H²_A` is integration against a parallel section.** For a connection
form `A` over a closed oriented surface whose curvature takes values fixed by the adjoint action,
for instance a flat connection, and for a symmetric nondegenerate invariant `κ`, every linear
functional `λ` on `H²_A(Σ; ad P)` is `[c] ↦ ∫_Σ κ(c, ξ)` for a parallel section
`ξ ∈ H⁰_A(Σ; ad P)`. -/
theorem exists_mem_ker_forall_apply_mk_eq (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v)
    (l : Module.Dual ℝ (adCohomologyTwo hβ hA)) :
    ∃ ξ ∈ LinearMap.ker (adCovariantDeriv hβ hA), ∀ c : adTensorialForms G P IB IG 2,
      l (mk hβ hA c) = integralTopForm o (adPairing κ hκ c ξ).val := by
  classical
  have hF' := isFlatModCenter_of_forall_adjoint hβ hA (by rw [← o.card_eq, Fintype.card_fin]) hF
  -- Finitely many parallel charts cover the base; a subordinate partition of unity.
  have hC (b : B) : ∃ C : ParallelChart A β, b ∈ C.U :=
    (exists_parallelChart hβ hA hF' b univ_mem).imp fun _ h ↦ h.1
  choose C hbC using hC
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun b ↦ ((C b).U : Set B))
    (fun b ↦ (C b).U.isOpen) (fun b _ ↦ mem_iUnion.2 ⟨b, hbC b⟩)
  have hcover (b : B) : ∃ i : t, b ∈ (C i).U := by
    obtain ⟨i, hi, hbi⟩ := mem_iUnion₂.1 (ht (mem_univ b))
    exact ⟨⟨i, hi⟩, hbi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := IB) isClosed_univ
    (fun i : t ↦ ((C i).U : Set B)) (fun i ↦ (C i).U.isOpen)
    (fun b _ ↦ mem_iUnion.2 (hcover b))
  -- The local forms of `l`, and the parallel section they glue to.
  choose w hw using fun i : t ↦ (C i).exists_forall_apply_mk_baseFormSMul_eq o hβ hκ' hA l
  obtain ⟨ξ, hξ, hξU⟩ := exists_mem_ker_forall_apply_eq hβ hA (fun i : t ↦ C i) hcover ρ hρ w
    fun i j x hi hj ↦ (C i).apply_eq_apply hκ o hβ hκ' hA hF' (C j) l (hw i) (hw j) hi hj
  refine ⟨ξ, hξ, fun c ↦ ?_⟩
  -- Decompose `c` in the parallel frames, with a basis `e` and its `κ`-dual vectors `e'`.
  let e := Module.finBasis ℝ EG
  have hN : κ.toBilinForm.Nondegenerate := .ofSeparatingLeft hκ'
  let e' := κ.toBilinForm.dualBasis hN e
  have he' (j : Fin (finrank ℝ EG)) (z : EG) : κ (e' j) z = e.coord j z := by
    have h : κ.toBilinForm (e' j) = e.coord j := e.ext fun k ↦ by
      rw [LinearMap.BilinForm.apply_dualBasis_left, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    exact LinearMap.congr_fun h z
  have hdec := eq_sum_sum_baseFormSMul hκ hκs (fun i : t ↦ C i) ρ hρ e he' c
  have hpair := adPairing_eq_sum_sum hκ (fun i : t ↦ C i) ρ hρ e
    (fun z j ↦ LinearMap.BilinForm.dualBasis_repr_apply hN e z j) w hξU c
  calc l (mk hβ hA c)
      = ∑ i : t, ∑ j, l (mk hβ hA (baseFormSMul (SmoothForm.funSMulₗ (ρ i)
          (adPairing κ hκ c ((C i).Z (e' j)) : SmoothForm IB B ℝ 2)) ((C i).Z (e j)))) := by
        conv_lhs => rw [hdec]
        simp only [map_sum]
    _ = ∑ i : t, ∑ j, integralTopForm o (SmoothForm.funSMulₗ (ρ i)
          (adPairing κ hκ c ((C i).Z (e' j)) : SmoothForm IB B ℝ 2)).val * κ (w i) (e j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          hw i (e j) _ ((SmoothForm.tsupport_funSMulₗ_subset_left _ _).trans (hρ i))
    _ = integralTopForm o (adPairing κ hκ c ξ).val := by
        rw [← SmoothForm.integralTopFormₗ_apply, hpair]
        simp only [map_sum, map_smul, SmoothForm.integralTopFormₗ_apply, smul_eq_mul, mul_comm, e']

/-- **Injectivity of the pairing at a central curvature.** For a connection form over a closed
oriented surface whose curvature takes values fixed by the adjoint action, for instance a flat
connection, and for a symmetric nondegenerate invariant `κ`, a class of `H²_A(Σ; ad P)` pairing
to zero with every parallel section is zero. -/
theorem poincarePairing_injective (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v) :
    Injective (poincarePairing hκ o hβ hκs hA) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨c, rfl⟩ := mk_surjective hβ hA x
  -- Every functional kills the class, since it is integration against a parallel section.
  -- Instance search for the projectivity of this quotient times out; supply its freeness.
  have : Module.Free ℝ (adCohomologyTwo hβ hA) := Module.Free.of_divisionRing ℝ _
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun l ↦ ?_
  obtain ⟨ξ, hξ, hl⟩ := exists_mem_ker_forall_apply_mk_eq hκ o hβ hκs hκ' hA hF l
  rw [hl, ← poincarePairing_mk_apply hκ o hβ hκs hA c ⟨ξ, hξ⟩, hx, LinearMap.zero_apply]

/-- **Duality `H²_A ≃ (H⁰_A)*` at a central curvature**: over a closed preconnected oriented
surface, for a connection form whose curvature takes values fixed by the adjoint action, for
instance a flat connection, and for a symmetric nondegenerate invariant `κ`, the pairing
`H²_A(Σ; ad P) → H⁰_A(Σ; ad P)*`, `[c] ↦ (ξ ↦ ∫_Σ κ(c, ξ))`, is bijective. -/
theorem poincarePairing_bijective [PreconnectedSpace B]
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v) :
    Bijective (poincarePairing hκ o hβ hκs hA) := by
  have := IG.t2Space_of_lieGroup (G := G) ∞
  have : FiniteDimensional ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) :=
    hA.finiteDimensional_ker_adCovariantDeriv hβ
  exact ⟨poincarePairing_injective hκ o hβ hκs hκ' hA hF,
    poincarePairing_surjective hκ o hβ hκs hκ' hA⟩

/-- The **duality isomorphism `H²_A ≃ (H⁰_A)*` at a central curvature**, given by the pairing
`[c] ↦ (ξ ↦ ∫_Σ κ(c, ξ))` over a closed preconnected oriented surface, for a connection form
whose curvature takes values fixed by the adjoint action and a symmetric nondegenerate invariant
`κ`. -/
def poincarePairingEquiv [PreconnectedSpace B] (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v) :
    adCohomologyTwo hβ hA ≃ₗ[ℝ] Module.Dual ℝ (LinearMap.ker (adCovariantDeriv hβ hA)) :=
  .ofBijective _ (poincarePairing_bijective hκ o hβ hκs hκ' hA hF)

@[simp]
theorem poincarePairingEquiv_apply [PreconnectedSpace B]
    (hκs : ∀ u v, κ u v = κ v u) (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v)
    (x : adCohomologyTwo hβ hA) :
    poincarePairingEquiv hκ o hβ hκs hκ' hA hF x = poincarePairing hκ o hβ hκs hA x :=
  (rfl)

end adCohomologyTwo

end TauCeti.PrincipalBundle
