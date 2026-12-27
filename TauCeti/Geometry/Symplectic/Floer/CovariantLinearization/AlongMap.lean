/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FrameCoeff
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Continuity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic
import TauCeti.Topology.VectorBundle.Tendsto

/-!
# The linearized Floer operator through the covariant derivative along the map

Let `u` be a map from the `(s, t)`-plane to a manifold `M` and `ξ` a field along `u`. The covariant
linearization `D_u ξ` of the Floer operator (`TauCeti.SmoothTwoForm.floerLinearization`) is defined
by the covariant derivatives of `ξ` along the two coordinate curves through a point. When `ξ` is
differentiable as a map into the tangent bundle, these are the values on `∂_s` and `∂_t` of one
linear map, the covariant derivative `∇ξ` along `u` (`CovariantDerivative.alongMap`), and

`D_u ξ = ∇_s ξ - ∇_ξ X_{K_s} + (∇_ξ J)(∂_t u - X_{K_t}) + J (∇_t ξ - ∇_ξ X_{K_t})`

(`TauCeti.SmoothTwoForm.floerLinearization_eq_alongMap`). In this form the behaviour of `D_u` under
changes of the domain coordinates is the chain rule for `∇ξ`.

The file also shows that `D_u ξ` is a continuous field for data that depend on the domain point:
when the structures `J(z, ·)` and the Hamiltonian vector fields of `K_s(z, ·)`, `K_t(z, ·)` are `C¹`
jointly in the domain and target points, and `ξ` is `C¹`, then `D_u ξ` is continuous into the
tangent bundle (`TauCeti.SmoothTwoForm.continuousAt_floerLinearization`). Consequently the
zeroth-order coefficient of `D_u` in a `C¹` frame along `u` is continuous
(`TauCeti.SmoothTwoForm.continuousAt_floerFrameCoeff`). The hypothesis on the Hamiltonian vector
fields holds when `K_s` and `K_t` are the components of a perturbation which is `C²` in the domain
and target points
(`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffAt_hamiltonianVectorField_perturbation`), and then
the coefficient is continuous on the whole plane
(`TauCeti.SmoothTwoForm.IsNondegenerate.continuous_floerFrameCoeff`). For such a perturbation the
functions `K_s(z, ·)`, `K_t(z, ·)` at a fixed domain point and their Hamiltonian vector fields are
differentiable (`TauCeti.eventually_mdifferentiableAt_perturbation`,
`TauCeti.SmoothTwoForm.IsNondegenerate.mdifferentiableAt_hamiltonianVectorField_perturbation`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (the linearized operator along a map).
-/

public section

open Bundle CovariantDerivative Filter TauCeti.Manifold
open scoped Manifold Topology

namespace TauCeti

section Slices

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- **The slices of a perturbation are differentiable.** If the component `K(·)(v)` of a
perturbation is `C²` at the point `(z, y)` of `ℂ × M`, then the function `K(z, ·)(v)` on `M` is
differentiable at every point near `y`. -/
theorem eventually_mdifferentiableAt_perturbation {K : ℂ → M → ℂ →L[ℝ] ℝ} {v : ℂ}
    {z : ℝ × ℝ} {y : M}
    (hK : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2 v) (z, y)) :
    ∀ᶠ x in 𝓝 y, MDifferentiableAt I 𝓘(ℝ)
      (fun x ↦ K (Complex.equivRealProdCLM.symm z) x v) x := by
  have : IsManifold I 2 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1
    (hK.comp y (contMDiffAt_const.prodMk contMDiffAt_id))).mono
      fun x hx ↦ hx.mdifferentiableAt two_ne_zero

end Slices

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  (ω : SmoothTwoForm I M) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  {J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
  {Ks Kt : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M} {ξ : ∀ z, TangentSpace I (u z)} {z : ℝ × ℝ}

/-- **The linearized operator through the covariant derivative along the map.** For a field `ξ`
along `u` differentiable at `z` as a map into the tangent bundle, the two covariant derivatives in
the definition of `D_u ξ` are the values on the coordinate vectors of the covariant derivative of
`ξ` along `u`. -/
theorem floerLinearization_eq_alongMap
    (hξ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun w ↦ (⟨u w, ξ w⟩ : TangentBundle I M)) z) :
    ω.floerLinearization cov J Ks Kt u ξ z =
      cov.alongMap 𝓘(ℝ, ℝ × ℝ) u ξ z stdComplexLineReal -
          cov (ω.hamiltonianVectorField (Ks z)) (u z) (ξ z) +
        cov.hom cov (J z) (u z) (ξ z) (ω.perturbedMFDeriv Ks Kt u z stdComplexLineImag) +
        J z (u z) (cov.alongMap 𝓘(ℝ, ℝ × ℝ) u ξ z stdComplexLineImag -
          cov (ω.hamiltonianVectorField (Kt z)) (u z) (ξ z)) := by
  have hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z := ((mdifferentiableAt_totalSpace_iff _ _).1 hξ).1
  obtain ⟨s, t⟩ := z
  have hγs : HasDerivAt (fun r : ℝ ↦ (r, t)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have hγt : HasDerivAt (fun r : ℝ ↦ (s, r)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have hs := cov.alongMap_curveVelocity u ξ hγs.differentiableAt.mdifferentiableAt hξ
  have ht := cov.alongMap_curveVelocity u ξ hγt.differentiableAt.mdifferentiableAt hξ
  rw [curveVelocity_eq_deriv, hγs.deriv] at hs
  rw [curveVelocity_eq_deriv, hγt.deriv] at ht
  simp only [Function.comp_def] at hs ht
  rw [floerLinearization_def, perturbedMFDeriv_apply_stdComplexLineImag,
    curveVelocity_eq_mfderiv_snd (f := fun s t ↦ u (s, t)) hu, stdComplexLineReal_eq,
    stdComplexLineImag_eq, ← hs, ← ht]

/-- **The zeroth-order coefficient in a differentiable frame.** For a frame `Φ` along `u` which is
invertible at `z` and whose values `Φ v` are differentiable at `z` as maps into the tangent bundle,
the coefficient `C z` satisfies `Φ z (C z v) = D_u (Φ v) z` for every vector `v`. -/
theorem apply_floerFrameCoeff_of_mdifferentiableAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {Φ : ∀ w, F →L[ℝ] TangentSpace I (u w)}
    (hΦi : (Φ z).IsInvertible)
    (hΦ : ∀ v, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun w ↦ (⟨u w, Φ w v⟩ : TangentBundle I M)) z) (v : F) :
    Φ z (ω.floerFrameCoeff cov J Ks Kt u Φ z v) =
      ω.floerLinearization cov J Ks Kt u (fun w ↦ Φ w v) z :=
  ω.apply_floerFrameCoeff cov J Ks Kt u hΦi (fun v ↦ (hΦ v).differentiableAt_sectionCoord_fst)
    (fun v ↦ (hΦ v).differentiableAt_sectionCoord_snd) v

variable {ω} in
/-- **Regularity of the Hamiltonian vector fields of a perturbation.** Let `K` be a family of
one-forms on `ℂ` with values in the functions on `M`, and let its component `K(·)(v)` be `C²` at a
point `q` of `ℂ × M`. Then the Hamiltonian vector fields of the functions `K(z, ·)(v)` are jointly
`C¹` at `q`. -/
theorem IsNondegenerate.contMDiffAt_hamiltonianVectorField_perturbation (hω : ω.IsNondegenerate)
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {v : ℂ} {q : (ℝ × ℝ) × M}
    (hK : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2 v) q) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent 1 (fun p : (ℝ × ℝ) × M ↦
      (⟨p.2, ω.hamiltonianVectorField
        (fun x ↦ K (Complex.equivRealProdCLM.symm p.1) x v) p.2⟩ : TangentBundle I M)) q := by
  let G : ℝ × ℝ → M → ℝ := fun w x ↦ K (Complex.equivRealProdCLM.symm w) x v
  have hG : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (1 + 1) (Function.uncurry G) q := by
    rw [one_add_one_eq_two]
    exact hK
  exact hω.contMDiffAt_hamiltonianVectorField_uncurry (by simp) hG

variable {ω} in
/-- **The Hamiltonian vector fields of the slices of a perturbation are differentiable.** If the
component `K(·)(v)` of a perturbation is `C²` at the point `(z, y)` of `ℂ × M`, then the Hamiltonian
vector field of the function `K(z, ·)(v)` is differentiable at `y`. -/
theorem IsNondegenerate.mdifferentiableAt_hamiltonianVectorField_perturbation
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {v : ℂ} {y : M}
    (hK : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2 v) (z, y)) :
    MDiffAt (T% (ω.hamiltonianVectorField
      fun x ↦ K (Complex.equivRealProdCLM.symm z) x v)) y :=
  ((hω.contMDiffAt_hamiltonianVectorField_perturbation hK).comp y
    (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero

variable [T2Space M] [ContMDiffCovariantDerivative cov (⊤ : ℕ∞)]

/-- **The linearized operator of a `C¹` field is continuous.** Let the structures `J(z, ·)` and the
Hamiltonian vector fields of `K_s(z, ·)` and `K_t(z, ·)` be `C¹` in the domain and target points
jointly, at `(z, u z)`, and let `ξ` be a field along `u` which is `C¹` at `z` as a map into the
tangent bundle. Then `D_u ξ` is continuous at `z` as a map into the tangent bundle. -/
theorem continuousAt_floerLinearization
    (hJ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2 (J p.1 p.2)) (z, u z))
    (hXs : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent 1
      (fun p : (ℝ × ℝ) × M ↦ (⟨p.2, ω.hamiltonianVectorField (Ks p.1) p.2⟩ : TangentBundle I M))
      (z, u z))
    (hXt : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent 1
      (fun p : (ℝ × ℝ) × M ↦ (⟨p.2, ω.hamiltonianVectorField (Kt p.1) p.2⟩ : TangentBundle I M))
      (z, u z))
    (hξ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 1
      (fun w ↦ (⟨u w, ξ w⟩ : TangentBundle I M)) z) :
    ContinuousAt (fun w ↦ (⟨u w, ω.floerLinearization cov J Ks Kt u ξ w⟩ : TangentBundle I M))
      z := by
  have h0 : ContMDiffCovariantDerivative cov 0 :=
    .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) inferInstance (by simp)
  have h0' : ContMDiffCovariantDerivative (cov.hom cov) 0 :=
    .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) inferInstance (by simp)
  have : IsManifold I 1 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have hu : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 u z :=
    (Bundle.contMDiffAt_proj (IB := I) (F := E) (TangentSpace I : M → Type _)).comp z hξ
  have hid : Tendsto (fun w : ℝ × ℝ ↦ w) (𝓝 z) (𝓝 z) := tendsto_id
  have hpt : Tendsto (fun w ↦ (w, u w)) (𝓝 z) (𝓝 (z, u z)) := hid.prodMk_nhds hu.continuousAt
  -- The covariant derivatives of `ξ` in the two coordinate directions.
  have hD (v : ℝ × ℝ) := cov.tendsto_alongMap_apply hξ
    (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.tendsto (z, v)).comp
      (hid.prodMk_nhds (tendsto_const_nhds (x := v))))
  -- The perturbed derivative in the direction `∂_t`.
  have hut : Tendsto (fun w ↦ (⟨u w, mfderiv 𝓘(ℝ, ℝ × ℝ) I u w stdComplexLineImag⟩ :
      TangentBundle I M)) (𝓝 z) (𝓝 ⟨u z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag⟩) :=
    (hu.mfderiv_apply_modelSpace (n := 0) (b := id) contDiffAt_id contDiffAt_const
      (by simp)).continuousAt.tendsto
  have hP := tendsto_mk_sub ℝ hut (hXt.continuousAt.tendsto.comp hpt)
  have hdXs := cov.tendsto_family_apply (W := fun w y ↦ ω.hamiltonianVectorField (Ks w) y) hXs hid
    hξ.continuousAt.tendsto
  have hdXt := cov.tendsto_family_apply (W := fun w y ↦ ω.hamiltonianVectorField (Kt w) y) hXt hid
    hξ.continuousAt.tendsto
  have hdJ := (cov.hom cov).tendsto_family_apply hJ hid hξ.continuousAt.tendsto
  have h := tendsto_mk_add ℝ (tendsto_mk_add ℝ (tendsto_mk_sub ℝ (hD stdComplexLineReal) hdXs)
    (tendsto_mk_clm_apply hdJ hP)) (tendsto_mk_clm_apply (hJ.continuousAt.tendsto.comp hpt)
      (tendsto_mk_sub ℝ (hD stdComplexLineImag) hdXt))
  -- Near `z` the field is differentiable, and the formula along the map applies.
  have hξn := ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hξ).mono
    fun w hw ↦ hw.mdifferentiableAt one_ne_zero
  have key (w : ℝ × ℝ) (hw : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun w ↦ (⟨u w, ξ w⟩ : TangentBundle I M)) w) := congrArg (TotalSpace.mk' E (u w))
    ((ω.floerLinearization_eq_alongMap cov (J := J) (Ks := Ks) (Kt := Kt) hw).trans
      (by rw [perturbedMFDeriv_apply_stdComplexLineImag])).symm
  exact (h.congr' (hξn.mono key)).trans_eq (congrArg 𝓝 (key z hξn.self_of_nhds))

/-- **The zeroth-order coefficient in a `C¹` frame is continuous.** Let the structures `J(z, ·)` and
the Hamiltonian vector fields of `K_s(z, ·)` and `K_t(z, ·)` be jointly `C¹` at `(z, u z)`, and let
`Φ` be a frame along `u`, invertible at `z`, whose values `Φ v` are `C¹` at `z` as maps into the
tangent bundle. Then the zeroth-order coefficient of `D_u` in the frame `Φ` is continuous at `z`. -/
theorem continuousAt_floerFrameCoeff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {Φ : ∀ w, F →L[ℝ] TangentSpace I (u w)}
    (hJ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2 (J p.1 p.2)) (z, u z))
    (hXs : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent 1
      (fun p : (ℝ × ℝ) × M ↦ (⟨p.2, ω.hamiltonianVectorField (Ks p.1) p.2⟩ : TangentBundle I M))
      (z, u z))
    (hXt : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) I.tangent 1
      (fun p : (ℝ × ℝ) × M ↦ (⟨p.2, ω.hamiltonianVectorField (Kt p.1) p.2⟩ : TangentBundle I M))
      (z, u z))
    (hΦi : (Φ z).IsInvertible)
    (hΦ : ∀ v, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 1
      (fun w ↦ (⟨u w, Φ w v⟩ : TangentBundle I M)) z) :
    ContinuousAt (ω.floerFrameCoeff cov J Ks Kt u Φ) z := by
  refine ω.tendsto_floerFrameCoeff_of_tendsto_floerLinearization cov J Ks Kt u hΦi
    (fun v ↦ (hΦ v).continuousAt.tendsto) fun v ↦ ?_
  rw [ω.apply_floerFrameCoeff_of_mdifferentiableAt cov hΦi
    (fun v ↦ (hΦ v).mdifferentiableAt one_ne_zero)]
  exact (ω.continuousAt_floerLinearization cov hJ hXs hXt (hΦ v)).tendsto

variable {ω} in
/-- **The zeroth-order coefficient for a `C²` perturbation is continuous.** Let `ω` be
nondegenerate, let the structures `J(z, ·)` be jointly `C¹` and the components of the perturbation
`K` jointly `C²` along the graph of `u`, and let `Φ` be an invertible `C¹` frame along `u`. Then the
zeroth-order coefficient of `D_u` in the frame `Φ` is continuous. -/
theorem IsNondegenerate.continuous_floerFrameCoeff (hω : ω.IsNondegenerate) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {Φ : ∀ w, F →L[ℝ] TangentSpace I (u w)}
    (hJ : ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun p : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2 (J p.1 p.2)) (z, u z))
    (hK : ∀ v : ℂ, ∀ z, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (fun p : (ℝ × ℝ) × M ↦ K (Complex.equivRealProdCLM.symm p.1) p.2 v) (z, u z))
    (hΦi : ∀ z, (Φ z).IsInvertible)
    (hΦ : ∀ v, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 1 fun w ↦ (⟨u w, Φ w v⟩ : TangentBundle I M)) :
    Continuous (ω.floerFrameCoeff cov J (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u Φ) :=
  continuous_iff_continuousAt.2 fun z ↦ ω.continuousAt_floerFrameCoeff cov (hJ z)
    (hω.contMDiffAt_hamiltonianVectorField_perturbation (hK 1 z))
    (hω.contMDiffAt_hamiltonianVectorField_perturbation (hK Complex.I z))
    (hΦi z) fun v ↦ (hΦ v).contMDiffAt

end SmoothTwoForm

end TauCeti
