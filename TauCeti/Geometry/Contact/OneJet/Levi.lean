/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.OneJet.Cartan
public import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection
import TauCeti.Geometry.Contact.Levi
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The Levi form of the Cartan distribution of a first-jet bundle

Let `V` be a smooth real line bundle over a smooth finite-dimensional manifold `M` without
boundary, and let `ξ` be the Cartan distribution of its first-jet bundle `J¹V`
(`TauCeti.FirstJetBundle.cartanDistribution`), the kernel of the `V`-valued Cartan form `θ`
(`TauCeti.FirstJetBundle.cartanForm`). Since `θ` at a first jet `j` over `x` is onto `Vₓ`, it
identifies the contact line `T_j J¹V ⧸ ξ_j` with `Vₓ`. This file computes the Levi form of `ξ`
through this identification: it is the exterior derivative of the Cartan form,

`θ (L_ξ (u, v)) = dθ (u, v) = B' a - B a'`

for tangent vectors `u = (a, w, B)` and `v = (a', w', B')` of `ξ_j`, read in the chart at `j`
(`TauCeti.FirstJetBundle.liftQ_distributionLeviForm_cartanDistribution`). The proof transports
the Levi form along the chart at `j`, a local diffeomorphism, to the Levi form of the kernel of
the first-jet contact form `dz - A dq`, whose exterior derivative is the evaluation pairing
`dq ∧ dA` (`TauCeti.mextDeriv_firstJetContactForm_apply`).

Along the zero section the tangent space of `J¹V` splits canonically as `TₓM × J¹Vₓ`
(`TauCeti.Bundle.zeroSectionTangentEquiv`): the first summand is the differential of the zero
section, the second the vertical vectors. A vector `(a, J)` lies in the Cartan distribution exactly
when the value of the jet `J` vanishes
(`TauCeti.FirstJetBundle.zeroSectionTangentEquiv_symm_mem_cartanDistribution_iff`), that is, when
`J` is the jet of a homomorphism `B : TₓM →L Vₓ` (`TauCeti.FirstJetBundle.ofDeriv`). On such
vectors the Levi form is the **tautological pairing** between `TₓM` and `Hom(TₓM, Vₓ)`:

`θ (L_ξ ((a, B), (a', B'))) = B' a - B a'`

(`TauCeti.FirstJetBundle.liftQ_distributionLeviForm_cartanDistribution_zeroSection`). In
particular the Levi form pairs the tangent vector `a` of the zero section with the vertical
vector `B` to `B a ∈ Vₓ`, and it vanishes on pairs of vectors tangent to the zero section, which
is Legendrian. No connection, trivialization or contact form is chosen, and the line bundle `V`
may be nontrivial: this is the line-valued symplectic structure of the twisted one-jet model of a
neighbourhood of a Legendrian submanifold.

## Main results

* `TauCeti.FirstJetBundle.liftQ_distributionLeviForm_cartanDistribution`: the Cartan form carries
  the Levi form of the Cartan distribution to `dq ∧ dA`.
* `TauCeti.FirstJetBundle.zeroSectionTangentEquiv_symm_mem_cartanDistribution_iff`: the Cartan
  distribution along the zero section.
* `TauCeti.FirstJetBundle.liftQ_distributionLeviForm_cartanDistribution_zeroSection`: along the
  zero section, the Levi form is the tautological pairing of `TₓM` and `Hom(TₓM, Vₓ)`.

## References

* S. Courte and S. Guillermou, *Introduction to symplectic and contact geometry*, course notes,
  Université Grenoble Alpes (2018), pp. 34–38 (the line-valued Levi form of a contact structure
  and the one-jet model of a Legendrian neighbourhood).
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer (1989), Appendix 4 (the contact structure of the space of one-jets).
-/

public section

noncomputable section

open Bundle Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

namespace FirstJetBundle

section ZeroSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]

/-- **The Cartan distribution along the zero section.** At the zero jet over `x`, a tangent vector
`(a, J)` of `J¹V`, in the canonical splitting `TₓM × J¹Vₓ` along the zero section, lies in the
Cartan distribution exactly when the value of the jet `J` vanishes, that is, when `J` is the first
jet `TauCeti.FirstJetBundle.ofDeriv x B` of a homomorphism `B : TₓM →L Vₓ`
(`TauCeti.FirstJetBundle.range_ofDeriv`). -/
theorem zeroSectionTangentEquiv_symm_mem_cartanDistribution_iff (x : M) (a : TangentSpace I x)
    (J : FirstJetBundle I F V x) :
    (Bundle.zeroSectionTangentEquiv (I := I) x).symm (a, J) ∈
        cartanDistribution I F V (zeroSection (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x) ↔
      value I F x J = 0 := by
  have hx := mem_baseSet_trivializationAt F V x
  rw [mem_cartanDistribution_iff, Bundle.zeroSectionTangentEquiv_symm_apply,
    continuousLinearMapAt_trivializationAt_self, value_apply]
  -- The zero jet has derivative coordinate `0`, so the Cartan condition is `J.1 = 0`. This holds
  -- by unfolding the zero jet and the zero map: `simp` cannot rewrite `0 a` here, since `a` lives
  -- in the type synonym `TangentSpace I x` of the domain `E` of the zero map.
  refine (Iff.rfl : _ ↔ J.1 = 0).trans
    ⟨fun h ↦ by rw [h, ← Trivialization.symmL_apply (R := 𝕜) _ hx, map_zero], fun h ↦ ?_⟩
  rw [← (trivializationAt F V x).continuousLinearMapAt_symmL (R := 𝕜) hx J.1,
    Trivialization.symmL_apply _ hx, h, map_zero]

/-- The tangent vector `(a, B)` of `J¹V` at the zero jet over `x`, for `a ∈ TₓM` and a vertical
vector given by the first jet of a homomorphism `B : TₓM →L Vₓ`, lies in the Cartan
distribution. -/
theorem zeroSectionTangentEquiv_symm_ofDeriv_mem_cartanDistribution
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] (x : M)
    (a : TangentSpace I x) (B : TangentSpace I x →L[𝕜] V x) :
    (Bundle.zeroSectionTangentEquiv (I := I) x).symm (a, ofDeriv I F x B) ∈
      cartanDistribution I F V (zeroSection (F × (E →L[𝕜] F)) (FirstJetBundle I F V) x) :=
  (zeroSectionTangentEquiv_symm_mem_cartanDistribution_iff x a _).2
    (congrArg (fun T ↦ T B) (value_comp_ofDeriv I F x))

end ZeroSection

section LineBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]
  [ContMDiffVectorBundle ∞ ℝ V I]

/-- **The Levi form of the Cartan distribution is the exterior derivative of the Cartan form.**
For a smooth real line bundle `V`, the Cartan form `θ` at a first jet `j` over `x` vanishes on
the Cartan distribution `ξ_j`, so it descends to the contact line `T_j J¹V ⧸ ξ_j`, which it maps
isomorphically onto `Vₓ` since `θ` is onto (`TauCeti.FirstJetBundle.cartanForm_surjective`). It
carries the Levi form of `ξ` to `dθ = dq ∧ dA`: for `u = (a, w, B)` and `v = (a', w', B')` in
`ξ_j`, read in the chart at `j`, `θ (L_ξ (u, v)) = B' a - B a'`, read back in `Vₓ` through the
trivialization at `x`. -/
theorem liftQ_distributionLeviForm_cartanDistribution
    (j : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V))
    (u v : cartanDistribution I ℝ V j) :
    (cartanDistribution I ℝ V j).liftQ
        (cartanForm I ℝ V j : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j →ₗ[ℝ] V j.proj)
        (cartanDistribution_def j).le (distributionLeviForm (cartanDistribution I ℝ V) j u v) =
      (trivializationAt ℝ V j.proj).symmL ℝ j.proj
        ((v : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j).2.2
            (u : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j).1 -
          (u : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j).2.2
            (v : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j).1) := by
  set κ := extChartAt (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j with hκ_def
  have hσ := isContactForm_firstJetContactForm E
  -- The chart at `j` is a smooth local diffeomorphism at `j` with differential the identity, and
  -- it pulls the kernel of `dz - A dq` back to the Cartan distribution near `j`.
  have hloc : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
      𝓘(ℝ, E × (ℝ × (E →L[ℝ] ℝ))) ∞ κ j :=
    isLocalDiffeomorphAt_extChartAt (mem_extChartAt_source j) (by
      rw [(isOpen_extChartAt_target j).interior_eq]
      exact mem_extChartAt_target j)
  have hid (w : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j) :
      mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) 𝓘(ℝ, E × (ℝ × (E →L[ℝ] ℝ))) κ j w = w :=
    (DFunLike.congr_fun (mfderiv_extChartAt_eq_id j) w).trans (ContinuousLinearMap.id_apply w)
  have hDf := eventually_cartanDistribution_eq_comap_kerDistribution j
  have hnat := distributionLeviForm_mfderivRestrictEquiv
    (hσ.isContMDiffDistribution_kerDistribution (n := 1)) le_rfl hloc (by simp) hDf u v
  -- Choose a representative `w` of the Levi form; its chart image represents the Levi form of
  -- the kernel of `dz - A dq` at the chart image of `j`.
  obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _
    (distributionLeviForm (cartanDistribution I ℝ V) j u v)
  rw [← hw, Submodule.mkQ_apply, IsLocalDiffeomorphAt.mfderivQuotientEquiv_mk] at hnat
  have hθ := SmoothForm.liftQ_distributionLeviForm_kerDistribution
    (SmoothForm.isContactForm_iff_forall_isContactFormAt.1 hσ (κ j)).ne_zero
    (hloc.mfderivRestrictEquiv (by simp) hDf.self_of_nhds u)
    (hloc.mfderivRestrictEquiv (by simp) hDf.self_of_nhds v)
  rw [hnat, Submodule.liftQ_apply, SmoothForm.degreeOneEquiv_coe_apply, firstJetContactForm_apply,
    mextDeriv_firstJetContactForm_apply, IsLocalDiffeomorphAt.coe_mfderivRestrictEquiv_apply,
    IsLocalDiffeomorphAt.coe_mfderivRestrictEquiv_apply] at hθ
  -- The left side is the coordinate Cartan form of the chart at `j`, which reads the Cartan form
  -- in the trivialization at `x`.
  have hc := coordCartanForm_mvfderiv_extChartAt (mem_baseSet_self (H := H) ℝ V j.proj)
    (mdifferentiableAt_extChartAt (mem_chart_source _ j)) w
  rw [coordCartanForm_apply, mvfderiv_apply_eq_mfderiv_apply, ← hκ_def] at hc
  simp only [hid] at hθ hc
  rw [hθ] at hc
  rw [← hw, Submodule.mkQ_apply, Submodule.liftQ_apply, ContinuousLinearMap.coe_coe, hc,
    (trivializationAt ℝ V j.proj).symmL_continuousLinearMapAt (R := ℝ)
      (mem_baseSet_trivializationAt ℝ V j.proj)]

/-- **Along the zero section, the Levi form of the Cartan distribution is the tautological
pairing.** At the zero jet over `x`, write tangent vectors of `J¹V` in the canonical splitting
`TₓM × J¹Vₓ` along the zero section. The Cartan form carries the Levi form of the Cartan
distribution on the vectors `(a, B)` and `(a', B')`, for `a, a' ∈ TₓM` and vertical vectors given
by the first jets of homomorphisms `B, B' : TₓM →L Vₓ`, to `B' a - B a' ∈ Vₓ`. In particular the
Levi form pairs the tangent vector `a` of the zero section with the vertical vector `B` to `B a`,
and it vanishes on vectors tangent to the zero section. -/
theorem liftQ_distributionLeviForm_cartanDistribution_zeroSection
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] (x : M)
    (a a' : TangentSpace I x) (B B' : TangentSpace I x →L[ℝ] V x) :
    (cartanDistribution I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) x)).liftQ
        (cartanForm I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) x) :
          TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))
              (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) x) →ₗ[ℝ]
            V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) x).proj)
        (cartanDistribution_def (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) x)).le
        (distributionLeviForm (cartanDistribution I ℝ V)
          (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) x)
          ⟨_, zeroSectionTangentEquiv_symm_ofDeriv_mem_cartanDistribution x a B⟩
          ⟨_, zeroSectionTangentEquiv_symm_ofDeriv_mem_cartanDistribution x a' B'⟩) =
      B' a - B a' := by
  have hx := mem_baseSet_trivializationAt ℝ V x
  rw [liftQ_distributionLeviForm_cartanDistribution]
  simp only [Bundle.zeroSectionTangentEquiv_symm_apply, continuousLinearMapAt_trivializationAt_self,
    ofDeriv_snd]
  -- The derivative coordinates of the jets of `B` and `B'` are `B` and `B'` read in the
  -- trivialization at `x`; reading back through that trivialization recovers `B' a - B a'`. The
  -- remaining step is `ContinuousLinearMap.comp_apply`, closed by `rfl`: `rw` cannot match it,
  -- since `a` and `a'` live in the type synonym `TangentSpace I x` of the model space `E`.
  rw [← (trivializationAt ℝ V x).symmL_continuousLinearMapAt (R := ℝ) hx (B' a - B a')]
  exact congrArg _ (by rw [map_sub]; rfl)

end LineBundle

end FirstJetBundle

end TauCeti
