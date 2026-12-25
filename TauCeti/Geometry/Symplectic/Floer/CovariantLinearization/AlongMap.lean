/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FrameCoeff
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Continuity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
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
(`TauCeti.SmoothTwoForm.continuousAt_floerFrameCoeff`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (the linearized operator along a map).
-/

public section

open Bundle CovariantDerivative Filter TauCeti.Manifold
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm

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
  rw [floerLinearization_def, perturbedMFDeriv_apply_stdComplexLineImag,
    curveVelocity_eq_mfderiv_snd (f := fun s t ↦ u (s, t)) hu, stdComplexLineReal_eq,
    stdComplexLineImag_eq]
  exact congrArg₂ (fun a b ↦ a - cov (ω.hamiltonianVectorField (Ks (s, t))) (u (s, t)) (ξ (s, t)) +
    cov.hom cov (J (s, t)) (u (s, t)) (ξ (s, t)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) (0, 1) -
      ω.hamiltonianVectorField (Kt (s, t)) (u (s, t))) + J (s, t) (u (s, t))
        (b - cov (ω.hamiltonianVectorField (Kt (s, t))) (u (s, t)) (ξ (s, t)))) hs.symm ht.symm

omit [FiniteDimensional ℝ E] in
/-- A section along a map `u` of the plane which is differentiable at `(s, t)` as a map into the
tangent bundle has differentiable coordinate readings at `s` along the horizontal line through
`(s, t)`. -/
theorem _root_.MDifferentiableAt.differentiableAt_sectionCoord_fst
    {u : ℝ × ℝ → M} {ξ : ∀ w, TangentSpace I (u w)} {z : ℝ × ℝ}
    (hξ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun w ↦ (⟨u w, ξ w⟩ : TangentBundle I M)) z) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E) (fun s ↦ u (s, z.2)) (fun s ↦ ξ (s, z.2)) (u z))
      z.1 :=
  (mdifferentiableAt_sectionCoord (fun s ↦ u (s, z.2)) (fun s ↦ ξ (s, z.2))
    (hξ.comp z.1 (f := fun s : ℝ ↦ (s, z.2))
      (differentiableAt_id.prodMk (differentiableAt_const _)).mdifferentiableAt)
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (u z))).differentiableAt

omit [FiniteDimensional ℝ E] in
/-- A section along a map `u` of the plane which is differentiable at `(s, t)` as a map into the
tangent bundle has differentiable coordinate readings at `t` along the vertical line through
`(s, t)`. -/
theorem _root_.MDifferentiableAt.differentiableAt_sectionCoord_snd
    {u : ℝ × ℝ → M} {ξ : ∀ w, TangentSpace I (u w)} {z : ℝ × ℝ}
    (hξ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I.tangent
      (fun w ↦ (⟨u w, ξ w⟩ : TangentBundle I M)) z) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E) (fun t ↦ u (z.1, t)) (fun t ↦ ξ (z.1, t)) (u z))
      z.2 :=
  (mdifferentiableAt_sectionCoord (fun t ↦ u (z.1, t)) (fun t ↦ ξ (z.1, t))
    (hξ.comp z.2 (f := fun t : ℝ ↦ (z.1, t))
      ((differentiableAt_const _).prodMk differentiableAt_id).mdifferentiableAt)
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (u z))).differentiableAt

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
  let b := Module.finBasis ℝ F
  have hΦ' (v : F) := (hΦ v).continuousAt.tendsto
  have hinv := eventually_isInvertible_of_tendsto_mk_apply (F := E) hΦi hΦ'
  -- On the basis, `Φ w (C w b i) = D_u (Φ b i) w` is continuous at `z`.
  have hb (i : Fin (Module.finrank ℝ F)) : Tendsto (fun w ↦ ω.floerFrameCoeff cov J Ks Kt u Φ w
      (b i)) (𝓝 z) (𝓝 (ω.floerFrameCoeff cov J Ks Kt u Φ z (b i))) := by
    refine tendsto_of_tendsto_mk_apply (F := E) hΦi hΦ' ?_
    rw [ω.apply_floerFrameCoeff_finBasis cov J Ks Kt u hΦi i]
    refine (ω.continuousAt_floerLinearization cov hJ hXs hXt (hΦ (b i))).tendsto.congr' ?_
    filter_upwards [hinv] with w hw
    exact congrArg (TotalSpace.mk' E (u w))
      (ω.apply_floerFrameCoeff_finBasis cov J Ks Kt u hw i).symm
  refine ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional.1 fun v ↦ ?_
  rw [← b.sum_repr v]
  simp only [map_sum, map_smul]
  exact tendsto_finsetSum _ fun i _ ↦ (hb i).const_smul _

end TauCeti.SmoothTwoForm
