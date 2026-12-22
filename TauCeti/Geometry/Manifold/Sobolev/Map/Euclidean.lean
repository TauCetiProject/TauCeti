/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Analysis.InnerProductSpace.OrientedJacobian
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Measure.EuclideanOpens

/-!
# Sobolev maps of Euclidean domains

Let `E` be a finite-dimensional real normed space with additive Haar measure `volume`, `Ω ⊆ E` open
and `F` a Banach space. Seen as a manifold, `Ω` has the charts it inherits from `E`, and its tangent
spaces and those of `F` are `E` and `F` themselves. This file identifies the first-order Sobolev
class of maps between manifolds with the Euclidean one for `Ω` and `F`. Maps of the open submanifold
are written as restrictions `f ∘ (↑)` of functions `f : E → F`; the values of `f` off `Ω` play no
role.

* `TauCeti.isSobolevMap_opens_iff_memW1pLoc`, `TauCeti.isSobolevMap_opens_iff`: the restriction of
  `f` to `Ω` is in `W^{1,p}_loc(Ω, F)` (`TauCeti.IsSobolevMap`) exactly when `f` is continuous on
  `Ω` and `TauCeti.MemW1pLoc p Ω f`, that is, `f` is continuous on `Ω` with a weak derivative whose
  norm is locally `Lᵖ`. The version for functions on the manifold `Ω` without continuity is
  `TauCeti.memW1pLocM_opens_iff`.
* `TauCeti.hasWeakMFDerivMap_opens_iff`, `TauCeti.HasWeakMFDerivMap.ae_eq_of_hasWeakFDerivOn`: the
  weak differentials of the restriction are the weak derivatives of `f` on `Ω`.
* `TauCeti.HasWeakMFDerivMap.ae_norm_eq_of_hasWeakFDerivOn`: `‖Df‖ = ‖Du‖` almost everywhere, for
  the norms of `E` and `F` on the tangent spaces. For inner product spaces these are the norms of
  the flat Riemannian metrics (`TauCeti.norm_clm_tangentSpace_opens`).
* `TauCeti.HasWeakMFDerivMap.ae_orientedJacobian_eq_det`: if `E` is an inner product space with an
  orientation `o`, used on `Ω` and on the target `E`, then `J_f = det Du` almost everywhere. With
  `o` on `Ω` and `-o` on the target, `J_f = -det Du`
  (`TauCeti.HasWeakMFDerivMap.ae_orientedJacobian_eq_neg_det`).

## References

* S. Heikkilä, P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds are
  Euclidean*, Ann. of Math. 201 (2025), no. 2, p. 1 of arXiv 2302.11440v2: the class
  `W^{1,n}_loc(M, N)`, with `‖Df‖` and `J_f`.
-/

public section

open Bundle MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold Topology TauCeti

namespace TauCeti

section Charts

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {p : ℝ≥0∞} {Ω : Opens E} {f : E → F}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The representative of the restriction of `f` to `Ω` in an inherited chart is `f`. -/
private theorem eqOn_comp_extChartAt_symm (x : Ω) :
    EqOn ((f ∘ ((↑) : Ω → E)) ∘ (extChartAt 𝓘(ℝ, E) x).symm) f Ω := fun y hy ↦ by
  simp only [Function.comp_apply, Opens.extChartAt_opens_model_space_symm_apply x hy]

private theorem opens_interior_extChartAt_target (x : Ω) :
    (⟨interior (extChartAt 𝓘(ℝ, E) x).target, isOpen_interior⟩ : Opens E) = Ω :=
  Opens.ext (by rw [Opens.coe_mk, Opens.extChartAt_opens_target, Ω.isOpen.interior_eq])

/-- The inverse of an inherited chart of `Ω` has the identity as differential. -/
private theorem mfderiv_extChartAt_symm_opens (x : Ω) {y : E} (hy : y ∈ Ω) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm y v = v := by
  have hyt : y ∈ (extChartAt 𝓘(ℝ, E) x).target := by rwa [Opens.extChartAt_opens_target]
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm y :=
    (((contMDiffOn_extChartAt_symm (n := 1) x) y hyt).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hyt)).mdifferentiableAt one_ne_zero
  have hv : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ((↑) : Ω → E) ((extChartAt 𝓘(ℝ, E) x).symm y) :=
    contMDiff_subtypeVal.mdifferentiableAt (n := 1) one_ne_zero
  have hcomp := mfderiv_comp y hv hd
  have hid : ((↑) : Ω → E) ∘ (extChartAt 𝓘(ℝ, E) x).symm =ᶠ[𝓝 y] id :=
    Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hy) fun z hz ↦ by
      simp only [Function.comp_apply, Opens.extChartAt_opens_model_space_symm_apply x hz, id]
  rw [hid.mfderiv_eq, mfderiv_id, Manifold.mfderiv_subtype_val] at hcomp
  exact ((Manifold.tangentSpaceOpenEquiv_apply _ _).symm.trans
    (DFunLike.congr_fun hcomp v).symm :)

variable [MeasureSpace E]

/-- **Functions on an open subset of a normed space.** For `Ω ⊆ E` open, the restriction of
`f : E → F` to the open submanifold `Ω` is in `W^{1,p}_loc(Ω; F)` as a function on a manifold
exactly when `f` is in the Euclidean class on `Ω`. -/
theorem memW1pLocM_opens_iff [CompleteSpace F] [FiniteDimensional ℝ E] [BorelSpace E] :
    MemW1pLocM 𝓘(ℝ, E) p (f ∘ ((↑) : Ω → E)) ↔ MemW1pLoc p Ω f := by
  rw [memW1pLocM_iff]
  refine ⟨fun h ↦ memW1pLoc_iff_locally.2 fun x hx ↦ ⟨Ω, hx, le_rfl, ?_⟩, fun h x ↦ ?_⟩
  · have := h ⟨x, hx⟩
    rw [opens_interior_extChartAt_target] at this
    exact this.congr (eqOn_comp_extChartAt_symm _).symm
  · rw [opens_interior_extChartAt_target]
    exact h.congr (eqOn_comp_extChartAt_symm _)

variable [FiniteDimensional ℝ E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- **Weak differentials of functions on an open subset of a normed space.** Let `Df` be a family of
linear maps on the tangent spaces of the open submanifold `Ω`, and `Du : E → E →L[ℝ] F` a field
with `Df x = Du x` on `Ω`, the tangent spaces of `Ω` being read as `E`. Then `Df` is a weak
differential of the restriction of `f` to `Ω` exactly when `Du` is a weak derivative of `f` on
`Ω`. -/
theorem hasWeakMFDerivFun_opens_iff [CompleteSpace F]
    {Df : (x : Ω) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] F} {Du : E → E →L[ℝ] F}
    (h : ∀ x : Ω, Df x = Du x) :
    HasWeakMFDerivFun 𝓘(ℝ, E) (f ∘ ((↑) : Ω → E)) Df ↔ HasWeakFDerivOn volume Ω f Du := by
  have key (x : Ω) : HasWeakFDerivOn volume
      ⟨interior (extChartAt 𝓘(ℝ, E) x).target, isOpen_interior⟩
      ((f ∘ ((↑) : Ω → E)) ∘ (extChartAt 𝓘(ℝ, E) x).symm)
      (chartWeakMFDeriv 𝓘(ℝ, E) (chartAt E x) Df) ↔ HasWeakFDerivOn volume Ω f Du := by
    rw [opens_interior_extChartAt_target]
    have hf := ae_restrict_of_forall_mem (μ := volume) Ω.isOpen.measurableSet
      (eqOn_comp_extChartAt_symm (f := f) x)
    have hD : ∀ᵐ y ∂volume.restrict (Ω : Set E),
        chartWeakMFDeriv 𝓘(ℝ, E) (chartAt E x) Df y = Du y :=
      ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun y hy ↦ by
        have hxy : (extChartAt 𝓘(ℝ, E) x).symm y = ⟨y, hy⟩ :=
          Opens.extChartAt_opens_model_space_symm_apply x hy
        ext v
        rw [chartWeakMFDeriv_apply]
        refine (congrArg (Df ((extChartAt 𝓘(ℝ, E) x).symm y))
          (mfderiv_extChartAt_symm_opens x hy v)).trans ?_
        exact (DFunLike.congr_fun (h _) v).trans
          (congrArg (fun z : Ω ↦ Du z v) hxy)
    exact ⟨fun h ↦ (h.congr_ae hf).congr_ae_deriv hD, fun h ↦
      (h.congr_ae (hf.mono fun _ h ↦ h.symm)).congr_ae_deriv (hD.mono fun _ h ↦ h.symm)⟩
  rw [hasWeakMFDerivFun_iff]
  refine ⟨fun h ↦ ?_, fun h x ↦ (key x).2 h⟩
  have hsup : Ω = ⨆ _ : Ω, Ω := le_antisymm
    (fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hx⟩) (iSup_le fun _ ↦ le_rfl)
  rw [hsup]
  exact (hasWeakFDerivOn_iSup_iff _).2 fun x ↦ (key x).1 (h x)

omit [FiniteDimensional ℝ E] in
/-- **Weak differentials of maps from an open subset of a normed space.** The version of
`TauCeti.hasWeakMFDerivFun_opens_iff` for maps into the manifold `F`, with the tangent spaces of
`F` also read as `F`. -/
theorem hasWeakMFDerivMap_opens_iff [CompleteSpace F]
    {Df : (x : Ω) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, F) (f x)}
    {Du : E → E →L[ℝ] F} (h : ∀ x : Ω, Df x = Du x) :
    HasWeakMFDerivMap 𝓘(ℝ, E) 𝓘(ℝ, F) (f ∘ ((↑) : Ω → E)) Df ↔ HasWeakFDerivOn volume Ω f Du :=
  hasWeakMFDerivMap_modelWithCornersSelf_iff.trans (hasWeakMFDerivFun_opens_iff h)

variable [CompleteSpace F]

/-- **Agreement with the Euclidean class.** For `Ω ⊆ E` open, the restriction of `f : E → F` to the
open submanifold `Ω` is in `W^{1,p}_loc(Ω, F)` as a map of manifolds exactly when `f` is continuous
on `Ω` and in the Euclidean class on `Ω`. -/
theorem isSobolevMap_opens_iff_memW1pLoc :
    IsSobolevMap 𝓘(ℝ, E) 𝓘(ℝ, F) p (f ∘ ((↑) : Ω → E)) ↔ ContinuousOn f Ω ∧ MemW1pLoc p Ω f := by
  rw [isSobolevMap_iff_memW1pLocM, memW1pLocM_opens_iff, continuousOn_iff_continuous_domRestrict]
  exact Iff.rfl

variable [(volume : Measure E).IsAddHaarMeasure]

/-- **Sobolev maps of Euclidean domains.** For `Ω ⊆ E` open, the restriction of `f : E → F` to the
open submanifold `Ω` is in `W^{1,p}_loc(Ω, F)` exactly when `f` is continuous on `Ω` and has a weak
derivative on `Ω` whose norm is locally `Lᵖ`. -/
theorem isSobolevMap_opens_iff :
    IsSobolevMap 𝓘(ℝ, E) 𝓘(ℝ, F) p (f ∘ ((↑) : Ω → E)) ↔ ContinuousOn f Ω ∧
      ∃ Du : E → E →L[ℝ] F, HasWeakFDerivOn volume Ω f Du ∧ MemLpLoc p Ω (fun x ↦ ‖Du x‖) := by
  rw [isSobolevMap_opens_iff_memW1pLoc]
  refine and_congr_right fun hf ↦ (hf.memW1pLoc_iff).trans <| exists_congr fun Du ↦
    and_congr_right fun hDu ↦ ?_
  have hm : AEStronglyMeasurable Du (volume.restrict (Ω : Set E)) :=
    hDu.locallyIntegrableOn_deriv.aestronglyMeasurable
  exact ⟨fun h ↦ h.of_le hm.norm (.of_forall fun x ↦ (norm_norm _).le),
    fun h ↦ h.of_le hm (.of_forall fun x ↦ (norm_norm _).ge)⟩

omit [CompleteSpace F] in
/-- **The weak differential is the weak derivative.** Every weak differential of the restriction of
`f` to the open submanifold `Ω` agrees almost everywhere with every weak derivative of `f` on `Ω`,
the tangent spaces being read as `E` and `F`. No continuity of `f` is assumed. -/
theorem HasWeakMFDerivMap.ae_eq_of_hasWeakFDerivOn
    {Df : (x : Ω) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, F) (f x)}
    {Du : E → E →L[ℝ] F} (hDf : HasWeakMFDerivMap 𝓘(ℝ, E) 𝓘(ℝ, F) (f ∘ ((↑) : Ω → E)) Df)
    (hDu : HasWeakFDerivOn volume Ω f Du) :
    ∀ᶠ x : Ω in Manifold.ae 𝓘(ℝ, E) Ω, Df x = Du x := by
  classical
  have := hDu.completeSpace
  -- Extend `Df` by zero to a field on `E`, which is then a weak derivative of `f` on `Ω`.
  let D : E → E →L[ℝ] F := fun y ↦ if hy : y ∈ Ω then Df ⟨y, hy⟩ else 0
  have hD (x : Ω) : Df x = D x := by simp [D]
  refine (Manifold.ae_opens_iff volume).2 ?_
  filter_upwards [((hasWeakMFDerivMap_opens_iff hD).1 hDf).ae_eq hDu] with y hy hyΩ
  exact (hD ⟨y, hyΩ⟩).trans hy

omit [CompleteSpace F] in
/-- **The norm of the weak differential.** The norm of a weak differential of the restriction of
`f` to `Ω`, for the norms of `E` and `F` on the tangent spaces, is that of a weak derivative of `f`,
almost everywhere. -/
theorem HasWeakMFDerivMap.ae_norm_eq_of_hasWeakFDerivOn
    {Df : (x : Ω) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, F) (f x)}
    {Du : E → E →L[ℝ] F} (hDf : HasWeakMFDerivMap 𝓘(ℝ, E) 𝓘(ℝ, F) (f ∘ ((↑) : Ω → E)) Df)
    (hDu : HasWeakFDerivOn volume Ω f Du) :
    ∀ᶠ x : Ω in Manifold.ae 𝓘(ℝ, E) Ω, norm (E := E →L[ℝ] F) (Df x) = ‖Du x‖ :=
  (hDf.ae_eq_of_hasWeakFDerivOn hDu).mono fun _ hx ↦ congrArg (norm (E := E →L[ℝ] F)) hx

end Charts

/-! ### Flat metrics and the Jacobian -/

section Inner

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {Ω : Opens E}

/-- For the flat Riemannian metrics of an open subset `Ω` of `E` and of `F`, the operator norm of a
map between tangent spaces is its operator norm as a map `E →L[ℝ] F`. -/
theorem norm_clm_tangentSpace_opens (x : Ω) (y : F) (A : E →L[ℝ] F) :
    norm (E := TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, F) y) A = ‖A‖ := by
  have hE (v : E) : norm (E := TangentSpace 𝓘(ℝ, E) x) v = ‖v‖ :=
    Manifold.norm_tangentSpace_open_vectorSpace Ω x v
  have hF (w : F) : norm (E := TangentSpace 𝓘(ℝ, F) y) w = ‖w‖ := norm_tangentSpace_vectorSpace
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun v ↦ ?_)
  · exact ((hF (A v)).trans_le (A.le_opNorm v)).trans_eq (congrArg (‖A‖ * ·) (hE v).symm)
  · exact ((hF (A v)).symm.trans_le (ContinuousLinearMap.le_opNorm
      (E := TangentSpace 𝓘(ℝ, E) x) (F := TangentSpace 𝓘(ℝ, F) y) A v)).trans_eq
        (congrArg (_ * ·) (hE v))

variable [FiniteDimensional ℝ E] {n : ℕ}

/-- For the flat metric and one constant orientation of `E`, restricted to `Ω` on the source, the
oriented Jacobian of a map between tangent spaces is the determinant of the endomorphism of `E`. -/
theorem orientedJacobian_opens (o : Orientation ℝ E (Fin n))
    (hn : Fintype.card (Fin n) = Module.finrank ℝ E) (x : Ω) (y : E) (A : E →ₗ[ℝ] E) :
    letI := ((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).restrict
      Ω).fact_finrank_tangentSpace x
    letI := (Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).fact_finrank_tangentSpace y
    (((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).restrict Ω).orientationAt x).orientedJacobian
      ((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).orientationAt y)
        (A : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) y) = LinearMap.det A := by
  let _ := ((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).restrict
    Ω).fact_finrank_tangentSpace x
  let _ := (Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).fact_finrank_tangentSpace y
  have _ : Fact (Module.finrank ℝ E = n) := ⟨by rw [← hn, Fintype.card_fin]⟩
  -- The identity of `E` is an oriented isometry from each tangent space.
  let eV : TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ] E :=
    ⟨LinearEquiv.refl ℝ E, fun v ↦ (Manifold.norm_tangentSpace_open_vectorSpace Ω x v).symm⟩
  let eW : TangentSpace 𝓘(ℝ, E) y ≃ₗᵢ[ℝ] E :=
    ⟨LinearEquiv.refl ℝ E, fun v ↦ (norm_tangentSpace_vectorSpace (x := y) (v := v)).symm⟩
  have hV : _root_.Orientation.map (Fin n) eV.toLinearEquiv
      (((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).restrict Ω).orientationAt x) = o := by
    rw [Manifold.Orientation.orientationAt_restrict, Manifold.Orientation.orientationAt_model]
    exact Equiv.ext_iff.mp (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin n)) o
  have hW : _root_.Orientation.map (Fin n) eW.toLinearEquiv
      ((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).orientationAt y) = o := by
    rw [Manifold.Orientation.orientationAt_model]
    exact Equiv.ext_iff.mp (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin n)) o
  have h1 := Orientation.orientedJacobian_linearIsometryEquiv_of_map_eq _ o eV hV
  have h2 := Orientation.orientedJacobian_linearIsometryEquiv_of_map_eq _ o eW hW
  refine (Orientation.orientedJacobian_eq_det_comp_mul_div _ _ o eV.toLinearEquiv eW.toLinearEquiv
    _).trans ((congrArg₂ (fun a b ↦ _ * (a / b)) h1 h2).trans ?_)
  rw [div_one, mul_one]
  rfl

/-- For the constant orientation `o` on `Ω` and the opposite one `-o` on the target `E`, the
oriented Jacobian of a map between tangent spaces is minus the determinant of the endomorphism of
`E`. -/
theorem orientedJacobian_opens_neg (o : Orientation ℝ E (Fin n))
    (hn : Fintype.card (Fin n) = Module.finrank ℝ E) (x : Ω) (y : E) (A : E →ₗ[ℝ] E) :
    letI := ((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).restrict
      Ω).fact_finrank_tangentSpace x
    letI := (Manifold.Orientation.model (I := 𝓘(ℝ, E)) (-o) hn).fact_finrank_tangentSpace y
    (((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).restrict Ω).orientationAt x).orientedJacobian
      ((Manifold.Orientation.model (I := 𝓘(ℝ, E)) (-o) hn).orientationAt y)
        (A : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) y) = -LinearMap.det A := by
  let _ := ((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).restrict
    Ω).fact_finrank_tangentSpace x
  let _ := (Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).fact_finrank_tangentSpace y
  have h : (Manifold.Orientation.model (I := 𝓘(ℝ, E)) (-o) hn).orientationAt y =
      -(Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).orientationAt y := by
    rw [Manifold.Orientation.orientationAt_model, Manifold.Orientation.orientationAt_model]
    rfl
  rw [h]
  exact (Orientation.orientedJacobian_neg_right _ _ _).trans
    (congrArg Neg.neg (orientedJacobian_opens o hn x y A))

variable [MeasurableSpace E] [BorelSpace E]

/-- **The Jacobian of a Sobolev map of a Euclidean domain.** For the flat metric and one constant
orientation of `E` on both sides, the oriented Jacobian of a weak differential is the determinant
of a weak derivative, almost everywhere. -/
theorem HasWeakMFDerivMap.ae_orientedJacobian_eq_det (o : Orientation ℝ E (Fin n))
    (hn : Fintype.card (Fin n) = Module.finrank ℝ E) {f : E → E}
    {Df : (x : Ω) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) (f x)}
    {Du : E → E →L[ℝ] E}
    (hDf : HasWeakMFDerivMap 𝓘(ℝ, E) 𝓘(ℝ, E) (f ∘ ((↑) : Ω → E)) Df)
    (hDu : HasWeakFDerivOn volume Ω f Du) :
    ∀ᶠ x : Ω in Manifold.ae 𝓘(ℝ, E) Ω,
      letI := ((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).restrict
        Ω).fact_finrank_tangentSpace x
      letI := (Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).fact_finrank_tangentSpace (f x)
      (((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).restrict
        Ω).orientationAt x).orientedJacobian
          ((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).orientationAt (f x))
          (Df x).toLinearMap = LinearMap.det (Du x : E →ₗ[ℝ] E) := by
  filter_upwards [hDf.ae_eq_of_hasWeakFDerivOn hDu] with x hx
  rw [hx]
  exact orientedJacobian_opens o hn x (f x) (Du x : E →ₗ[ℝ] E)

/-- With the constant orientation `o` on `Ω` and the opposite one `-o` on the target `E`, the
oriented Jacobian of a weak differential is minus the determinant of a weak derivative, almost
everywhere. -/
theorem HasWeakMFDerivMap.ae_orientedJacobian_eq_neg_det (o : Orientation ℝ E (Fin n))
    (hn : Fintype.card (Fin n) = Module.finrank ℝ E) {f : E → E}
    {Df : (x : Ω) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) (f x)}
    {Du : E → E →L[ℝ] E}
    (hDf : HasWeakMFDerivMap 𝓘(ℝ, E) 𝓘(ℝ, E) (f ∘ ((↑) : Ω → E)) Df)
    (hDu : HasWeakFDerivOn volume Ω f Du) :
    ∀ᶠ x : Ω in Manifold.ae 𝓘(ℝ, E) Ω,
      letI := ((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).restrict
        Ω).fact_finrank_tangentSpace x
      letI := (Manifold.Orientation.model (I := 𝓘(ℝ, E)) (-o) hn).fact_finrank_tangentSpace (f x)
      (((Manifold.Orientation.model (I := 𝓘(ℝ, E)) o hn).restrict
        Ω).orientationAt x).orientedJacobian
          ((Manifold.Orientation.model (I := 𝓘(ℝ, E)) (-o) hn).orientationAt (f x))
          (Df x).toLinearMap = -LinearMap.det (Du x : E →ₗ[ℝ] E) := by
  filter_upwards [hDf.ae_eq_of_hasWeakFDerivOn hDu] with x hx
  rw [hx]
  exact orientedJacobian_opens_neg o hn x (f x) (Du x : E →ₗ[ℝ] E)

end Inner

end TauCeti
