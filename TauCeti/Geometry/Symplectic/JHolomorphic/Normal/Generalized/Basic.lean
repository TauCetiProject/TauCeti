/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Quotient
public import TauCeti.Geometry.Symplectic.JHolomorphic.GeneralizedTangent
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.Operator
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Symplectic.Finrank

/-!
# The generalized normal bundle of a pseudoholomorphic curve

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a connected Riemann surface
into a manifold of dimension `2m` with a smooth almost complex structure `J`. Its generalized
tangent bundle `T_u ⊆ u*TN` (`TauCeti.generalizedTangentSpace`) is a smooth `J`-invariant
subbundle of real rank two which agrees with `im du` off the critical points of `u`. The
*generalized normal bundle* is the quotient

`N_u = u*TN ⧸ T_u`,

a smooth vector bundle of real rank `2m - 2` (`TauCeti.generalizedNormalPrebundle`,
`TauCeti.contMDiffVectorBundle_generalizedNormalPrebundle`,
`TauCeti.finrank_quotient_generalizedTangentSpace`) with the smooth quotient map
`π : u*TN → N_u`, `(x, v) ↦ (x, [v])`
(`TauCeti.contMDiff_totalSpace_mkQ_generalizedNormalPrebundle`).
Since `T_u` is `J`-invariant, `J` descends to a smooth complex structure
`J_N [v] = [J v]` on `N_u` (`TauCeti.generalizedNormalComplexStructure`,
`TauCeti.generalizedNormalComplexStructure_mk`), so `N_u` is a smooth complex vector bundle
(`TauCeti.contMDiffVectorBundle_generalizedNormalComplexStructure`) of complex rank `m - 1`
(`TauCeti.two_mul_finrank_generalizedNormalComplexStructure_fiber_add_two`); for `m = 1` it is the
zero bundle. Smooth sections of `N_u` lift locally to smooth sections of `u*TN`
(`TauCeti.exists_contMDiffOn_mk_eq_generalizedNormalPrebundle`), and a map into `N_u` is smooth
exactly when it is locally the class of a smooth map into `u*TN`
(`TauCeti.contMDiffAt_totalSpace_generalizedNormalPrebundle_iff_exists_mk_eq`).

At a regular point `x` of `u`, the fibre `T_u(x)` is `im du_x`
(`TauCeti.generalizedTangentSpace_eq_range_mfderiv`), so the fibre of `N_u` there is the normal
space `T_{u x} N ⧸ im du_x`, and for an immersion `N_u` is the usual normal bundle
`u*TN ⧸ du(TS)`. At a critical point `du_x = 0`, and the fibre is still the quotient by the
complex line `T_u(x)` spanned by the leading value of `du`. This is the bundle on which the normal
Cauchy–Riemann operator `D_u^N [ξ] = [D_u ξ]` of a curve with critical points acts.

## Main definitions

* `TauCeti.generalizedNormalPrebundle`: the generalized normal bundle `N_u`, as a vector
  prebundle with model fibre `Fin (dim N - 2) → ℝ`.
* `TauCeti.generalizedNormalComplexStructure`: the complex structure `J_N [v] = [J v]` on `N_u`.
* `TauCeti.generalizedNormalProjection`: the complex linear projection `u^*(TN, J) → (N_u, J_N)`.

## Main results

* `TauCeti.card_add_card_generalizedNormal`: the ranks `2` and `dim N - 2` of the generalized
  tangent and normal bundles add up to `dim N`.
* `TauCeti.contMDiffVectorBundle_generalizedNormalPrebundle`: `N_u` is a smooth vector bundle.
* `TauCeti.contMDiff_totalSpace_mkQ_generalizedNormalPrebundle`: the quotient map `u*TN → N_u` is
  smooth.
* `TauCeti.exists_contMDiffOn_mk_eq_generalizedNormalPrebundle`: smooth sections of `N_u` lift
  locally.
* `TauCeti.exists_contMDiffAt_linearMap_mk_eq_generalizedNormalPrebundle`: `N_u` has smooth
  fibrewise linear local lifts to `u*TN`.
* `TauCeti.contMDiffAt_totalSpace_generalizedNormalPrebundle_iff_exists_mk_eq`: a map into `N_u`
  is smooth exactly when it is locally the class of a smooth map into `u*TN`.
* `TauCeti.contMDiff_generalizedNormalComplexStructure`: `J_N` is a smooth section of the
  endomorphism bundle of `N_u`.
* `TauCeti.contMDiffVectorBundle_generalizedNormalComplexStructure`: `(N_u, J_N)` is a smooth
  complex vector bundle.
* `TauCeti.two_mul_finrank_generalizedNormalComplexStructure_fiber_add_two`: its complex rank is
  `m - 1`.
* `TauCeti.exists_fact_finrank_generalizedNormal_eq_two_mul`: it has a complex model fibre `ℂ^k`.
* `TauCeti.generalizedNormalProjection_surjective`,
  `TauCeti.contMDiff_generalizedNormalProjection`: the projection `u^*(TN, J) → (N_u, J_N)` is
  surjective in every fibre and smooth.

## References

* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in dimension
  four*, Comment. Math. Helv. 85 (2010), §3.3 (the generalized normal bundle).
* S. Ivashkovich and V. Shevchishin, *Structure of the moduli space in a neighborhood of a cusp
  curve and meromorphic hulls*, Invent. Math. 136 (1999), §1.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [PreconnectedSpace S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}

/-- **The ranks of the generalized tangent and normal bundles.** The model fibre of `u*TN` has
dimension `2 + (dim N - 2)`: the generalized tangent bundle has rank `2`
(`TauCeti.finrank_generalizedTangentSpace`), so the generalized normal bundle has rank
`dim N - 2`. This is the rank hypothesis `hκ` of the generic quotient-bundle API
(`TauCeti.HasLocalContMDiffSubbundleFrames.quotientPrebundle` and its lemmas) for `N_u`. -/
theorem card_add_card_generalizedNormal
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    Fintype.card (Fin 2) + Fintype.card (Fin (finrank ℝ E - 2)) = finrank ℝ E := by
  have h := (generalizedTangentSpace I u hne.choose).finrank_le
  rw [finrank_generalizedTangentSpace u.contMDiff hJu hne] at h
  simp only [Fintype.card_fin]
  -- The tangent space at a point of `N` is the model space `E`.
  exact Nat.add_sub_of_le h

variable (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)

/-- **The generalized normal bundle** `N_u = u*TN ⧸ T_u` of a nonconstant smooth
pseudoholomorphic curve `u` on a connected Riemann surface: the quotients of the tangent spaces
`T_{u x} N` by the generalized tangent spaces `T_u(x)`
(`TauCeti.generalizedTangentSpace`), each with its quotient topology, form a vector prebundle with
model fibre `Fin (dim N - 2) → ℝ`. It is the quotient of the pullback `u *ᵖ TangentSpace I` by the
smooth subbundle `T_u` (`TauCeti.hasLocalContMDiffSubbundleFrames_generalizedTangentSpace`). Install
the total-space topology `(generalizedNormalPrebundle hJu hne).totalSpaceTopology` and the fibre
bundle structure `(generalizedNormalPrebundle hJu hne).toFiberBundle` with `letI`. -/
def generalizedNormalPrebundle :
    VectorPrebundle ℝ (Fin (finrank ℝ E - 2) → ℝ)
      fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x :=
  (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).quotientPrebundle
    (card_add_card_generalizedNormal hJu hne)

/-- **The generalized normal bundle is a smooth vector bundle.** -/
theorem contMDiffVectorBundle_generalizedNormalPrebundle :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    ContMDiffVectorBundle ∞ (Fin (finrank ℝ E - 2) → ℝ)
      (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x) 𝓘(ℝ, ℂ) :=
  (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne
    ).contMDiffVectorBundle_quotientPrebundle (card_add_card_generalizedNormal hJu hne)

include hJu hne in
/-- **The rank of the generalized normal bundle.** Each fibre `T_{u x} N ⧸ T_u(x)` of the
generalized normal bundle has real dimension `dim N - 2`. -/
theorem finrank_quotient_generalizedTangentSpace (x : S) :
    finrank ℝ (((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x) =
      finrank ℝ E - 2 := by
  -- The fibre of the pullback at `x` is the model space `E`.
  have h : finrank ℝ (((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x) +
      finrank ℝ (generalizedTangentSpace I u x) = finrank ℝ E :=
    (generalizedTangentSpace I u x).finrank_quotient_add_finrank
  rw [finrank_generalizedTangentSpace u.contMDiff hJu hne x] at h
  omega

/-- **The quotient map `u*TN → N_u` is smooth.** -/
theorem contMDiff_totalSpace_mkQ_generalizedNormalPrebundle :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (finrank ℝ E - 2) → ℝ)) ∞
      (fun p : TotalSpace E ((u : S → N) *ᵖ (TangentSpace I)) ↦
        (⟨p.proj, Submodule.Quotient.mk p.snd⟩ : TotalSpace (Fin (finrank ℝ E - 2) → ℝ)
          fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x)) :=
  (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).contMDiff_totalSpace_mkQ
    (card_add_card_generalizedNormal hJu hne)

/-- **Sections of `N_u` lift locally to sections of `u*TN`.** A smooth section of the generalized
normal bundle on an open set `W` is, near every point of `W`, the class of a smooth section of the
pullback `u *ᵖ TangentSpace I`. -/
theorem exists_contMDiffOn_mk_eq_generalizedNormalPrebundle {W : Set S} (hW : IsOpen W)
    {s : Π x, ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x}
    (hs : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (finrank ℝ E - 2) → ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (Fin (finrank ℝ E - 2) → ℝ)
          (E := fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x)
          x (s x)) W)
    {x₀ : S} (hx₀ : x₀ ∈ W) :
    ∃ U : Set S, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ W ∧
      ∃ σ : Π x, ((u : S → N) *ᵖ (TangentSpace I)) x,
        ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
          (fun x ↦ TotalSpace.mk' E (E := (u : S → N) *ᵖ (TangentSpace I)) x (σ x)) U ∧
        ∀ x ∈ U, Submodule.Quotient.mk (σ x) = s x :=
  (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).exists_contMDiffOn_mk_eq
    (card_add_card_generalizedNormal hJu hne) hW hs hx₀

/-- **Linear local lifts of `N_u`.** Near every point `x₀`, the generalized normal bundle has a
fibrewise linear lift to `u*TN`: linear maps `L x : T_{u x} N ⧸ T_u(x) → T_{u x} N`, right inverse
to the quotient map on an open neighbourhood `U` of `x₀`, whose map of total spaces
`(x, w) ↦ (x, L x w)` is smooth at every point over `U`. -/
theorem exists_contMDiffAt_linearMap_mk_eq_generalizedNormalPrebundle (x₀ : S) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    ∃ U : Set S, IsOpen U ∧ x₀ ∈ U ∧ ∃ L : Π x, (((u : S → N) *ᵖ (TangentSpace I)) x ⧸
        generalizedTangentSpace I u x) →ₗ[ℝ] ((u : S → N) *ᵖ (TangentSpace I)) x,
      (∀ x ∈ U, ∀ w, Submodule.Quotient.mk (L x w) = w) ∧
      ∀ p : TotalSpace (Fin (finrank ℝ E - 2) → ℝ)
          (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x),
        p.proj ∈ U →
        ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (finrank ℝ E - 2) → ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
          (fun p ↦ (⟨p.proj, L p.proj p.snd⟩ :
            TotalSpace E ((u : S → N) *ᵖ (TangentSpace I)))) p :=
  (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne
    ).exists_contMDiffAt_linearMap_mk_eq (card_add_card_generalizedNormal hJu hne) x₀

/-- **Smooth maps into `N_u`.** A map `f` from a manifold `M` into the generalized normal bundle is
smooth at `q` exactly when, near `q`, it is the class of a map into `u*TN` over the same base
points which is smooth at `q`. -/
theorem contMDiffAt_totalSpace_generalizedNormalPrebundle_iff_exists_mk_eq
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {f : M → TotalSpace (Fin (finrank ℝ E - 2) → ℝ)
      fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x} {q : M} :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    ContMDiffAt IM (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (finrank ℝ E - 2) → ℝ)) ∞ f q ↔
      ∃ g : Π q, ((u : S → N) *ᵖ (TangentSpace I)) (f q).proj,
        ContMDiffAt IM (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
          (fun q ↦ (⟨(f q).proj, g q⟩ : TotalSpace E ((u : S → N) *ᵖ (TangentSpace I)))) q ∧
          ∀ᶠ q' in 𝓝 q, Submodule.Quotient.mk (g q') = (f q').snd :=
  (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne
    ).contMDiffAt_totalSpace_iff_exists_mk_eq (card_add_card_generalizedNormal hJu hne)

/-! ### The complex structure -/

include hJu hne in
/-- The generalized tangent bundle is invariant under the pulled-back structure `x ↦ J (u x)`. -/
private theorem generalizedTangentSpace_le_comap_pullbackComplexStructure (x : S) :
    generalizedTangentSpace I u x ≤
      (generalizedTangentSpace I u x).comap (J.pullbackComplexStructure u x).toLinearMap :=
  fun _ hw ↦ by
    have h := toEndomorphism_apply_mem_generalizedTangentSpace u.contMDiff hJu hne hw
    rw [← pullbackComplexStructure_apply J u x] at h
    exact h

/-- **The complex structure of the generalized normal bundle.** The almost complex structure `J`
preserves the generalized tangent bundle `T_u`, so it descends to the complex structure
`J_N [v] = [J v]` on `N_u = u*TN ⧸ T_u` (`TauCeti.generalizedNormalComplexStructure_mk`). Its
fibres `(TauCeti.generalizedNormalComplexStructure hJu hne).Fiber x` form the complex vector bundle
`(N_u, J_N)`. -/
def generalizedNormalComplexStructure :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    Bundle.ContinuousComplexStructure (Fin (finrank ℝ E - 2) → ℝ)
      (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x) :=
  (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne).quotientComplexStructure
    (card_add_card_generalizedNormal hJu hne) (J.pullbackComplexStructure u)
    (J.contMDiff_totalSpace_pullbackComplexStructure u)
    (generalizedTangentSpace_le_comap_pullbackComplexStructure hJu hne)

/-- The quotient map `u*TN → N_u` is complex linear: `J_N [v] = [J v]`. -/
@[simp]
theorem generalizedNormalComplexStructure_mk (x : S) (v : ((u : S → N) *ᵖ (TangentSpace I)) x) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    generalizedNormalComplexStructure hJu hne x (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (J.toEndomorphism (u x) v) := by
  refine (HasLocalContMDiffSubbundleFrames.quotientComplexStructure_mk _ _ _ _ _ x v).trans ?_
  rw [pullbackComplexStructure_apply]
  -- The two classes agree; they are formed in the quotient of the pullback fibre at `x` and of
  -- `TangentSpace I (u x)`, which is that fibre by the definition of the pullback bundle.
  rfl

/-- **The complex structure of `N_u` is smooth**, as a map of total spaces. -/
theorem contMDiff_totalSpace_generalizedNormalComplexStructure :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (finrank ℝ E - 2) → ℝ))
      (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (finrank ℝ E - 2) → ℝ)) ∞
      (fun p : TotalSpace (Fin (finrank ℝ E - 2) → ℝ)
          (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x) ↦
        TotalSpace.mk' (Fin (finrank ℝ E - 2) → ℝ)
          (E := fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x)
          p.proj (generalizedNormalComplexStructure hJu hne p.proj p.snd)) :=
  (hasLocalContMDiffSubbundleFrames_generalizedTangentSpace u hJu hne
    ).contMDiff_totalSpace_quotientComplexStructure (card_add_card_generalizedNormal hJu hne)
    (J.pullbackComplexStructure u) (J.contMDiff_totalSpace_pullbackComplexStructure u)
    (generalizedTangentSpace_le_comap_pullbackComplexStructure hJu hne)

/-- **The complex structure of `N_u` is a smooth section** of the endomorphism bundle of `N_u`. -/
theorem contMDiff_generalizedNormalComplexStructure :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    ContMDiff 𝓘(ℝ, ℂ)
      (𝓘(ℝ, ℂ).prod 𝓘(ℝ, (Fin (finrank ℝ E - 2) → ℝ) →L[ℝ] Fin (finrank ℝ E - 2) → ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ((Fin (finrank ℝ E - 2) → ℝ) →L[ℝ] Fin (finrank ℝ E - 2) → ℝ)
        (E := fun x ↦ (((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x) →L[ℝ]
          ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x)
        x (generalizedNormalComplexStructure hJu hne x)) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  exact (contMDiff_hom_bundle_iff _).2
    (contMDiff_totalSpace_generalizedNormalComplexStructure hJu hne)

/-- **The generalized normal bundle is a smooth complex vector bundle.** With the complex
structure `J_N`, the fibres of `N_u` form a complex vector bundle with model fibre any complex
space `G` of complex dimension `m - 1`, where `dim N = 2m`; viewed as a real vector bundle it is
smooth. -/
theorem contMDiffVectorBundle_generalizedNormalComplexStructure
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ G)] :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (generalizedNormalComplexStructure hJu hne).Fiber
    ContMDiffVectorBundle ∞ G (generalizedNormalComplexStructure hJu hne).Fiber 𝓘(ℝ, ℂ) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := contMDiffVectorBundle_generalizedNormalPrebundle hJu hne
  exact (generalizedNormalComplexStructure hJu hne).contMDiffVectorBundle_fiber G
    (contMDiff_generalizedNormalComplexStructure hJu hne)

/-- **The complex rank of the generalized normal bundle.** Each fibre of `(N_u, J_N)` has complex
dimension `m - 1`, where `dim N = 2m`: twice its complex dimension, plus two, is `dim N`. For
`m = 1` the generalized normal bundle is the zero bundle. -/
theorem two_mul_finrank_generalizedNormalComplexStructure_fiber_add_two (x : S) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    2 * finrank ℂ ((generalizedNormalComplexStructure hJu hne).Fiber x) + 2 = finrank ℝ E := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  have h := ((generalizedNormalComplexStructure hJu hne).almostComplexStructureAt x
    ).finrank_real_eq_two_mul_complexFinrank
  rw [finrank_quotient_generalizedTangentSpace hJu hne x] at h
  have h2 := card_add_card_generalizedNormal hJu hne
  simp only [Fintype.card_fin] at h2
  -- The complex dimension of `J_N` at `x` is that of the fibre `J_N.Fiber x`.
  have hc : ((generalizedNormalComplexStructure hJu hne).almostComplexStructureAt x
      ).complexFinrank = finrank ℂ ((generalizedNormalComplexStructure hJu hne).Fiber x) := rfl
  omega

include hJu hne in
/-- The generalized normal bundle has a complex model fibre `ℂ^k`: its real rank `dim N - 2` is
`2k` for some `k`. The statement is a `Fact`, the form in which a complex model fibre is supplied to
`TauCeti.contMDiffVectorBundle_generalizedNormalComplexStructure`. -/
theorem exists_fact_finrank_generalizedNormal_eq_two_mul :
    ∃ k, Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ (Fin k → ℂ)) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * k + 2 = finrank ℝ E :=
    ⟨_, two_mul_finrank_generalizedNormalComplexStructure_fiber_add_two hJu hne hne.choose⟩
  exact ⟨k, ⟨by rw [finrank_fin_fun, finrank_fin_fun]; omega⟩⟩

/-! ### The projection `u*TN → N_u` -/

local notation "V" => ((u : S → N) *ᵖ (TangentSpace I))

/-- The complex structure of the generalized normal bundle. -/
local notation "K" => generalizedNormalComplexStructure hJu hne

/-- The complex structure `x ↦ J (u x)` of the restricted tangent bundle. -/
local notation "P" => SmoothAlmostComplexStructure.pullbackComplexStructure J u

/-- The quotient maps `T_{u x} N → N_u(x)` intertwine the complex structures of `u*TN` and
`N_u`. -/
private theorem mkQL_pullbackComplexStructure_apply (x : S) (v : V x) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    (generalizedTangentSpace I u x).mkQL (J.pullbackComplexStructure u x v) =
      generalizedNormalComplexStructure hJu hne x ((generalizedTangentSpace I u x).mkQL v) :=
  (congrArg (Submodule.Quotient.mk (p := generalizedTangentSpace I u x))
    (pullbackComplexStructure_apply_apply J u x v)).trans
      (generalizedNormalComplexStructure_mk hJu hne x v).symm

/-- The complex linear projection of the fibre of `u^*(TN, J)` at `x` onto the fibre of the
generalized normal bundle `(N_u, J_N)`, `v ↦ [v]`. -/
def generalizedNormalProjection (x : S) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    (J.pullbackComplexStructure u).Fiber x →L[ℂ]
      (generalizedNormalComplexStructure hJu hne).Fiber x :=
  letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
  letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
  (P).fiberMapOfIntertwines K (fun x ↦ (generalizedTangentSpace I u x).mkQL)
    (mkQL_pullbackComplexStructure_apply hJu hne) x

/-- The projection `u^*(TN, J) → (N_u, J_N)` takes classes of the underlying tangent vectors. -/
@[simp]
theorem fiberEquiv_generalizedNormalProjection (x : S)
    (v : (J.pullbackComplexStructure u).Fiber x) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    (generalizedNormalComplexStructure hJu hne).fiberEquiv x
        (generalizedNormalProjection hJu hne x v) =
      Submodule.Quotient.mk ((J.pullbackComplexStructure u).fiberEquiv x v) :=
  letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
  letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
  (P).fiberEquiv_fiberMapOfIntertwines (f := id) K
    (fun x ↦ (generalizedTangentSpace I u x).mkQL)
    (mkQL_pullbackComplexStructure_apply hJu hne) x v

/-- The projection `u^*(TN, J) → (N_u, J_N)` is surjective in every fibre. -/
theorem generalizedNormalProjection_surjective (x : S) :
    Function.Surjective (generalizedNormalProjection hJu hne x) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  intro w
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ ((K).fiberEquiv x w)
  refine ⟨((P).fiberEquiv x).symm v, ((K).fiberEquiv x).injective ?_⟩
  rw [fiberEquiv_generalizedNormalProjection, ContinuousLinearEquiv.apply_symm_apply, hv]

variable (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ G')]

/-- The projection `u^*(TN, J) → (N_u, J_N)` is a smooth bundle map. -/
theorem contMDiff_generalizedNormalProjection :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (J.pullbackComplexStructure u).Fiber
    letI := VectorBundle.restrictScalars ℝ ℂ G' (generalizedNormalComplexStructure hJu hne).Fiber
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G →L[ℝ] G')) ∞ fun x ↦
      TotalSpace.mk' (G →L[ℝ] G') (E := fun x ↦ (J.pullbackComplexStructure u).Fiber x →L[ℝ]
        (generalizedNormalComplexStructure hJu hne).Fiber x) x
        ((generalizedNormalProjection hJu hne x).restrictScalars ℝ) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  exact (P).contMDiff_hom_fiberMapOfIntertwines_id G
    (fun x ↦ J.contMDiffAt_pullbackComplexStructure (u.contMDiff x)) G'
    (contMDiff_generalizedNormalComplexStructure hJu hne) _
    ((contMDiff_hom_bundle_iff (E₁ := V) (E₂ := fun x ↦ V x ⧸ generalizedTangentSpace I u x)
      (fun y ↦ (generalizedTangentSpace I u y).mkQL)).2
        (contMDiff_totalSpace_mkQ_generalizedNormalPrebundle hJu hne))

end TauCeti
