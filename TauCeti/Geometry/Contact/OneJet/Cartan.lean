/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Distribution
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Cartan
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Submersion

/-!
# The contact structure of the first jets of a real line bundle

On the model space `E × (ℝ × (E →L[ℝ] ℝ))` of the first-jet bundles of real line bundles over
manifolds modelled on `E`, with coordinates `(q, z, A)`, the coordinate Cartan form is the one-form
`dz - A dq` (`TauCeti.firstJetContactForm`), whose exterior derivative is the evaluation pairing
`dq ∧ dA` (`TauCeti.mextDeriv_firstJetContactForm_apply`). It is a contact form
(`TauCeti.isContactForm_firstJetContactForm`): a kernel vector `(u, A u, B)` orthogonal under
`dq ∧ dA` to every kernel vector `(0, 0, B')` has `u = 0`, since the dual of `E` separates its
points, and orthogonal to every `(u', A u', 0)` it has `B = 0`.

Let `V` be a smooth real line bundle over a smooth finite-dimensional manifold `M` without
boundary. The Cartan distribution of the first-jet bundle `J¹V`
(`TauCeti.FirstJetBundle.cartanDistribution`) is, near each first jet, the pullback of the kernel
of `dz - A dq` along the chart of the total space at that jet
(`TauCeti.FirstJetBundle.eventually_cartanDistribution_eq_comap_kerDistribution`). The charts
are local diffeomorphisms, and both local frames and the nondegeneracy of the Levi form transfer
along local diffeomorphisms, so the Cartan distribution is a contact structure
(`TauCeti.FirstJetBundle.isContactDistribution_cartanDistribution`).

Through the chart at a first jet `j`, the Levi form of the Cartan distribution `ξ` is the
exterior derivative `dq ∧ dA` of `dz - A dq`: the identification `T_j J¹V ⧸ ξ_j ≃ Vₓ` of the Cartan
form (`TauCeti.FirstJetBundle.cartanLineEquiv`) sends the Levi form of vectors read as
`(u, A u, B)` and `(u', A u', B')` to `B' u - B u'`
(`TauCeti.FirstJetBundle.cartanLineEquiv_distributionLeviForm`). Along the zero section, where
`ξ = TₓM ⊕ Hom(TₓM, Vₓ)`, this is the `Vₓ`-valued symplectic form
`((u, L), (u', L')) ↦ L' u - L u'` of the tautological pairing between `TₓM` and
`Hom(TₓM, Vₓ) = T*ₓM ⊗ Vₓ`
(`TauCeti.FirstJetBundle.cartanLineEquiv_distributionLeviForm_zeroSection`).
This is the linear model of a Legendrian `Λ` with contact line `V`: the zero section and the fibres
are isotropic, and the Levi form pairs them by evaluation.

No connection, trivialization or contact form is chosen. The Cartan form takes values in the
fibres of `V` and is onto (`TauCeti.FirstJetBundle.cartanForm_surjective`), so the contact line of
`J¹V` is the pullback of `V`, which may be a nontrivial line bundle. This is the twisted one-jet
model of a neighbourhood of a Legendrian submanifold whose contact line is nontrivial.

## Main definitions

* `TauCeti.firstJetContactForm`: the contact form `dz - A dq` on `E × (ℝ × (E →L[ℝ] ℝ))`.

## Main results

* `TauCeti.isContactForm_firstJetContactForm`: `dz - A dq` is a contact form.
* `TauCeti.FirstJetBundle.isContactDistribution_cartanDistribution`: the Cartan distribution of
  the first jets of a real line bundle is a contact structure.
* `TauCeti.FirstJetBundle.cartanLineEquiv_distributionLeviForm`: the Levi form of the Cartan
  distribution is `dq ∧ dA`.
* `TauCeti.FirstJetBundle.cartanLineEquiv_distributionLeviForm_zeroSection`: along the zero
  section the Levi form is the tautological pairing between `TₓM` and `Hom(TₓM, Vₓ)`.

## References

* D. J. Saunders, *The Geometry of Jet Bundles*, London Math. Soc. Lecture Note Series 142,
  Chapter 4 (first-order jet bundles and their contact structure).
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer (1989), Appendix 4 (the contact structure of the space of one-jets).
-/

public section

noncomputable section

open Bundle Set Filter Module
open scoped Manifold Topology ContDiff

namespace TauCeti

section Model

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The family of covectors `(u, w, B) ↦ w - A u` at the points `(q, z, A)`. -/
private def firstJetContactFormFun (p : E × (ℝ × (E →L[ℝ] ℝ))) :
    (E × (ℝ × (E →L[ℝ] ℝ))) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (E × (ℝ × (E →L[ℝ] ℝ))) ℝ (0 : Fin 1)
    (FirstJetBundle.coordCartanForm p.2.2)

private theorem firstJetContactFormFun_apply (p : E × (ℝ × (E →L[ℝ] ℝ)))
    (v : Fin 1 → E × (ℝ × (E →L[ℝ] ℝ))) :
    firstJetContactFormFun E p v = (v 0).2.1 - p.2.2 (v 0).1 := by
  simp [firstJetContactFormFun]

private theorem contDiff_firstJetContactFormFun :
    ContDiff ℝ ∞ (firstJetContactFormFun E) := by
  have h : firstJetContactFormFun E = fun p ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (E × (ℝ × (E →L[ℝ] ℝ))) ℝ (0 : Fin 1)
        ((ContinuousLinearMap.fst ℝ ℝ (E →L[ℝ] ℝ)).comp (ContinuousLinearMap.snd ℝ E _) -
          p.2.2.comp (ContinuousLinearMap.fst ℝ E (ℝ × (E →L[ℝ] ℝ)))) := by
    funext p
    rw [firstJetContactFormFun, FirstJetBundle.coordCartanForm_def]
  rw [h]
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × (ℝ × (E →L[ℝ] ℝ))) (F := ℝ)
    (0 : Fin 1)).contDiff.comp <| contDiff_const.sub <|
      ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := E →L[ℝ] ℝ)).comp
        (contDiff_snd (𝕜 := ℝ) (E := E) (F := ℝ × (E →L[ℝ] ℝ)))).clm_comp contDiff_const

/-- The **first-jet contact form** `dz - A dq` on `E × (ℝ × (E →L[ℝ] ℝ))`, with coordinates
`(q, z, A)`: the coordinate Cartan form of the first jets of real functions on `E`. It is the
model of the Cartan form of the first jets of a real line bundle in its charts. In linear
coordinates `qᵢ` on `E` and the dual coordinates `Aᵢ` of `A`, it reads `dz - Σᵢ Aᵢ dqᵢ`. -/
def firstJetContactForm : SmoothForm 𝓘(ℝ, E × (ℝ × (E →L[ℝ] ℝ))) (E × (ℝ × (E →L[ℝ] ℝ))) ℝ 1 :=
  ⟨firstJetContactFormFun E,
    (isSmoothForm_modelSpace_iff.mpr (contDiff_firstJetContactFormFun E)).mem_smoothBundleForms⟩

/-- The first-jet contact form evaluates a tangent vector `(u, w, B)` at `(q, z, A)` as
`w - A u`. -/
@[simp]
theorem firstJetContactForm_apply (p : E × (ℝ × (E →L[ℝ] ℝ)))
    (v : TangentSpace 𝓘(ℝ, E × (ℝ × (E →L[ℝ] ℝ))) p) :
    (firstJetContactForm E).val p ![v] = v.2.1 - p.2.2 v.1 :=
  firstJetContactFormFun_apply E p ![v]

private theorem firstJetContactForm_toRoughForm :
    (firstJetContactForm E).val = firstJetContactFormFun E :=
  (rfl)

/-- Evaluating the first-jet contact form on a fixed vector `v` gives a function with derivative
`δp ↦ -δA (v.1)`: only the derivative coordinate `A` of the base point varies. -/
private theorem hasFDerivAt_firstJetContactFormFun_apply (v : Fin 1 → E × (ℝ × (E →L[ℝ] ℝ)))
    (p : E × (ℝ × (E →L[ℝ] ℝ))) :
    HasFDerivAt (fun q ↦ firstJetContactFormFun E q v)
      (-((ContinuousLinearMap.apply ℝ ℝ (v 0).1).comp
        ((ContinuousLinearMap.snd ℝ ℝ (E →L[ℝ] ℝ)).comp
          (ContinuousLinearMap.snd ℝ E (ℝ × (E →L[ℝ] ℝ)))))) p := by
  have h : (fun q ↦ firstJetContactFormFun E q v) = fun q ↦ (v 0).2.1 -
      ((ContinuousLinearMap.apply ℝ ℝ (v 0).1).comp
        ((ContinuousLinearMap.snd ℝ ℝ (E →L[ℝ] ℝ)).comp
          (ContinuousLinearMap.snd ℝ E (ℝ × (E →L[ℝ] ℝ))))) q := by
    funext q
    simp [firstJetContactFormFun_apply]
  rw [h]
  exact ((hasFDerivAt_const _ p).sub (ContinuousLinearMap.hasFDerivAt _)).congr_fderiv
    (zero_sub _)

/-- The flat exterior derivative of the first-jet contact form. -/
private theorem extDeriv_firstJetContactFormFun_apply (p : E × (ℝ × (E →L[ℝ] ℝ)))
    (v : Fin 2 → E × (ℝ × (E →L[ℝ] ℝ))) :
    extDeriv (firstJetContactFormFun E) p v = (v 1).2.2 (v 0).1 - (v 0).2.2 (v 1).1 := by
  rw [extDeriv_apply ((contDiff_firstJetContactFormFun E).differentiable (by simp) p),
    Fin.sum_univ_two, (hasFDerivAt_firstJetContactFormFun_apply E _ p).fderiv,
    (hasFDerivAt_firstJetContactFormFun_apply E _ p).fderiv]
  simp [Fin.removeNth]
  ring

/-- The exterior derivative of the first-jet contact form is `dq ∧ dA`, paired by evaluation:
`d(dz - A dq)((u, w, B), (u', w', B')) = B' u - B u'`. -/
theorem mextDeriv_firstJetContactForm_apply (p : E × (ℝ × (E →L[ℝ] ℝ)))
    (v w : TangentSpace 𝓘(ℝ, E × (ℝ × (E →L[ℝ] ℝ))) p) :
    mextDeriv (firstJetContactForm E).val p ![v, w] = w.2.2 v.1 - v.2.2 w.1 :=
  (congrArg (fun A ↦ A ![v, w]) (mextDeriv_eq_extDeriv (firstJetContactForm E).val p)).trans
    (extDeriv_firstJetContactFormFun_apply E p ![v, w])

/-- A tangent vector `(u, w, B)` lies in the kernel of the first-jet contact form at `(q, z, A)`
exactly when `w = A u`. -/
theorem mem_kerDistribution_firstJetContactForm {p : E × (ℝ × (E →L[ℝ] ℝ))}
    {v : TangentSpace 𝓘(ℝ, E × (ℝ × (E →L[ℝ] ℝ))) p} :
    v ∈ (firstJetContactForm E).kerDistribution p ↔ v.2.1 = p.2.2 v.1 := by
  rw [SmoothForm.mem_kerDistribution, firstJetContactForm_apply, sub_eq_zero]

/-- The first-jet contact form `dz - A dq` on `E × (ℝ × (E →L[ℝ] ℝ))` is a contact form. No
finite-dimensionality is needed: the continuous dual of `E` separates its points. -/
theorem isContactForm_firstJetContactForm : (firstJetContactForm E).IsContactForm := by
  refine SmoothForm.isContactForm_iff.2 fun p ↦ ⟨?_, fun v hv hvw ↦ ?_⟩
  · -- The form takes the value `1` on `∂_z`. Here and below a model vector is named as a tangent
    -- vector through an equation `he`, not by a type ascription: rewriting with `he` then exposes
    -- the model vector to `rw` and `simp` across the `TangentSpace` type synonym.
    obtain ⟨e, he⟩ : ∃ e : TangentSpace 𝓘(ℝ, E × (ℝ × (E →L[ℝ] ℝ))) p,
        e = ((0, 1, 0) : E × (ℝ × (E →L[ℝ] ℝ))) := ⟨_, rfl⟩
    exact ⟨e, by rw [firstJetContactForm_apply, he]; simp⟩
  rw [firstJetContactForm_apply, sub_eq_zero] at hv
  -- Testing against the kernel vectors `(0, 0, B)` shows that the base component vanishes.
  have h₁ : v.1 = 0 := SeparatingDual.eq_zero_of_forall_dual_eq_zero fun B ↦ by
    obtain ⟨e, he⟩ : ∃ e : TangentSpace 𝓘(ℝ, E × (ℝ × (E →L[ℝ] ℝ))) p,
        e = ((0, 0, B) : E × (ℝ × (E →L[ℝ] ℝ))) := ⟨_, rfl⟩
    have h := hvw e (by rw [firstJetContactForm_apply, he]; simp)
    rw [mextDeriv_firstJetContactForm_apply, he] at h
    simpa using h
  -- Testing against the kernel vectors `(u, A u, 0)` shows that the derivative component
  -- vanishes.
  have h₂ : v.2.2 = 0 := ContinuousLinearMap.ext fun u ↦ by
    obtain ⟨e, he⟩ : ∃ e : TangentSpace 𝓘(ℝ, E × (ℝ × (E →L[ℝ] ℝ))) p,
        e = ((u, p.2.2 u, 0) : E × (ℝ × (E →L[ℝ] ℝ))) := ⟨_, rfl⟩
    have h := hvw e (by rw [firstJetContactForm_apply, he]; simp)
    rw [mextDeriv_firstJetContactForm_apply, he] at h
    simpa [h₁] using h
  rw [h₁, map_zero] at hv
  -- The zero tangent vector is by definition the zero of `E × (ℝ × (E →L[ℝ] ℝ))`.
  exact Prod.ext h₁ (Prod.ext hv h₂)

end Model

section LineBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]
  [ContMDiffVectorBundle ∞ ℝ V I]

namespace FirstJetBundle

/-- **The Cartan distribution of `J¹V` in a chart.** For a real line bundle `V`, near each first
jet `j₀` the Cartan distribution is the pullback, along the chart of the total space at `j₀`, of
the kernel of the first-jet contact form `dz - A dq`. -/
theorem eventually_cartanDistribution_eq_comap_kerDistribution
    (j₀ : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) :
    ∀ᶠ j in 𝓝 j₀, cartanDistribution I ℝ V j =
      ((firstJetContactForm E).kerDistribution
          (extChartAt (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j₀ j)).comap
        (mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) 𝓘(ℝ, E × (ℝ × (E →L[ℝ] ℝ)))
          (extChartAt (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j₀) j).toLinearMap := by
  filter_upwards [extChartAt_source_mem_nhds (I := I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j₀] with j hj
  have hj' : j.proj ∈ baseSet (H := H) ℝ V j₀.proj := by
    rw [← baseSet_trivializationAt (I := I) (F := ℝ) (V := V) j₀.proj]
    exact ((Bundle.mem_extChartAt_source_iff j₀ j).1 hj).1
  have hκ := mdifferentiableAt_extChartAt (I := I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) (x := j₀) (y := j)
    (by rwa [← extChartAt_source (I := I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ)))])
  ext v
  rw [cartanDistribution_eq_comap_mvfderiv_extChartAt hj' hκ]
  simp only [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    mem_kerDistribution_firstJetContactForm, mvfderiv_apply_eq_mfderiv_apply]
  exact LinearMap.mem_ker.trans ((Eq.congr_left (coordCartanForm_apply _ _)).trans sub_eq_zero)

variable [FiniteDimensional ℝ E] [I.Boundaryless]

omit [FiniteDimensional ℝ E] in
/-- The chart of the total space of `J¹V` at a first jet `j₀` is a smooth local diffeomorphism at
`j₀`. -/
private theorem isLocalDiffeomorphAt_extChartAt_self
    (j₀ : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) :
    IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) 𝓘(ℝ, E × (ℝ × (E →L[ℝ] ℝ))) ∞
      (extChartAt (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j₀) j₀ :=
  isLocalDiffeomorphAt_extChartAt (mem_extChartAt_source j₀) (by
    rw [(isOpen_extChartAt_target j₀).interior_eq]
    exact mem_extChartAt_target j₀)

/-- **The first jets of a real line bundle form a contact manifold.** For a smooth real line bundle
`V` over a smooth boundaryless finite-dimensional manifold, the Cartan distribution of `J¹V` is a
contact structure of every class `C^n`, `n ≤ ∞`: in the charts of `J¹V` it is the kernel of the
first-jet contact form `dz - A dq`. It is the kernel of no global contact form unless the contact
line, which is `V` pulled back to `J¹V`, is trivial. -/
theorem isContactDistribution_cartanDistribution {n : ℕ∞ω} [ENat.LEInfty n] :
    IsContactDistribution (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) n (cartanDistribution I ℝ V) := by
  suffices h : IsContactDistribution (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) ∞
      (cartanDistribution I ℝ V) from h.of_le ENat.LEInfty.out
  have hσ := isContactForm_firstJetContactForm E
  refine ⟨.of_mem_nhds fun j₀ ↦ ?_, fun j htop ↦ ?_, fun j ↦ ?_⟩
  · exact IsContMDiffDistribution.exists_isDistributionFrameOn_of_eventually_eq_comap
      (hσ.isContMDiffDistribution_kerDistribution (n := ∞))
      (isLocalDiffeomorphAt_extChartAt_self j₀) ENat.coe_top_add_one.le
      (eventually_cartanDistribution_eq_comap_kerDistribution j₀)
  · -- The vertical vector `∂_z` does not lie in the Cartan distribution. It is named as a tangent
    -- vector through an equation `he`, which exposes the model vector across the `TangentSpace`
    -- type synonym when rewriting.
    obtain ⟨e, he⟩ : ∃ e : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j,
        e = ((0, 1, 0) : E × (ℝ × (E →L[ℝ] ℝ))) := ⟨_, rfl⟩
    have h := mem_cartanDistribution_iff.1 (htop ▸ Submodule.mem_top (x := e))
    rw [he] at h
    simp at h
  · exact (bijective_distributionLeviForm_iff_of_isLocalDiffeomorphAt
      (hσ.isContMDiffDistribution_kerDistribution (n := 1)) le_rfl
      (isLocalDiffeomorphAt_extChartAt_self j) (by simp)
      (eventually_cartanDistribution_eq_comap_kerDistribution j)).1
      ((hσ.isContactDistribution_kerDistribution (n := 1)).bijective_distributionLeviForm _)

/-- **The Levi form of the Cartan distribution.** At a first jet `j` of a real line bundle `V`, read
two vectors `v` and `w` of the Cartan distribution in the chart at `j` as `(u, A u, B)` and
`(u', A u', B')`. The contact line identification `T_j J¹V ⧸ ξ_j ≃ V` of the Cartan form carries
their Levi form to `B' u - B u'`, read back in `V` through the trivialization at the base point:
the Levi form is `d(dz - A dq) = dq ∧ dA`. -/
theorem cartanLineEquiv_distributionLeviForm
    (j : TotalSpace (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V)) (v w : cartanDistribution I ℝ V j) :
    cartanLineEquiv I ℝ V j (distributionLeviForm (cartanDistribution I ℝ V) j v w) =
      (trivializationAt ℝ V j.proj).symmL ℝ j.proj
        ((w : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j).2.2
            (v : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j).1 -
          (v : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j).2.2
            (w : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j).1) := by
  -- The chart `κ` at `j` is a smooth local diffeomorphism with derivative the identity at `j`, and
  -- it carries the Cartan distribution to the kernel of `dz - A dq` near `j`.
  have hκ := isLocalDiffeomorphAt_extChartAt_self (V := V) j
  have hDκ := eventually_cartanDistribution_eq_comap_kerDistribution (I := I) (V := V) j
  set κ := extChartAt (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j
  set α := firstJetContactForm E
  have hσ := isContactForm_firstJetContactForm E
  have hd (z : TangentSpace (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) j) :
      mfderiv (I.prod 𝓘(ℝ, ℝ × (E →L[ℝ] ℝ))) 𝓘(ℝ, E × (ℝ × (E →L[ℝ] ℝ))) κ j z = z := by
    rw [mfderiv_extChartAt_self]
    rfl
  -- The derivative coordinate of `j` in its own chart is that of `j`.
  have hκj : (κ j).2.2 = j.snd.2 := by
    rw [extChartAt_totalSpace_apply, trivializationAt_apply_snd]
    exact congrArg Prod.snd (coordChange_self_apply (mem_baseSet_self (H := H) ℝ V j.proj)
      (j.snd : ℝ × (E →L[ℝ] ℝ)))
  have hL := distributionLeviForm_mfderivRestrictEquiv
    (hσ.isContMDiffDistribution_kerDistribution (n := 1)) le_rfl hκ (by simp) hDκ v w
  obtain ⟨y, hy⟩ :=
    Submodule.mkQ_surjective _ (distributionLeviForm (cartanDistribution I ℝ V) j v w)
  rw [← hy] at hL ⊢
  -- Apply the isomorphism `T ⧸ ker α ≃ ℝ` given by `α` at `κ j` to both sides.
  have h := congrArg ((α.kerDistribution (κ j)).liftQ (SmoothForm.degreeOneEquiv α (κ j) :
      TangentSpace 𝓘(ℝ, E × (ℝ × (E →L[ℝ] ℝ))) (κ j) →ₗ[ℝ] ℝ)
    (SmoothForm.kerDistribution_def α (κ j)).le) hL
  rw [SmoothForm.liftQ_distributionLeviForm_kerDistribution (hσ.apply_ne_zero _),
    mextDeriv_firstJetContactForm_apply, Submodule.mkQ_apply,
    IsLocalDiffeomorphAt.mfderivQuotientEquiv_mk, Submodule.liftQ_apply,
    SmoothForm.degreeOneEquiv_coe_apply, firstJetContactForm_apply] at h
  simp only [IsLocalDiffeomorphAt.coe_mfderivRestrictEquiv_apply, hd, hκj] at h
  rw [Submodule.mkQ_apply, cartanLineEquiv_mk, cartanForm_apply, h]

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

/-- **The Levi pairing along the zero section is the tautological pairing.** Along the zero
section of the first jets `J¹V` of a real line bundle `V`, the Cartan distribution at `0ₓ` is
`TₓM ⊕ Hom(TₓM, Vₓ)`: the tangent space of the zero section plus the jets `ofDeriv L` of
homomorphisms `L : TₓM → Vₓ`, through the splitting
`T_(0ₓ) J¹V ≃ TₓM × J¹V_x` (`TauCeti.Bundle.zeroSectionTangentEquiv`). Under the contact line
identification `T_(0ₓ) J¹V ⧸ ξ ≃ Vₓ`, the Levi form of the Cartan distribution is the
`Vₓ`-valued symplectic form `((u, L), (u', L')) ↦ L' u - L u'` of the tautological pairing
between `TₓM` and `Hom(TₓM, Vₓ)`. In particular the zero section and the fibres are isotropic. -/
theorem cartanLineEquiv_distributionLeviForm_zeroSection (x : M) (u u' : TangentSpace I x)
    (L L' : TangentSpace I x →L[ℝ] V x) :
    cartanLineEquiv I ℝ V (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) x)
        (distributionLeviForm (cartanDistribution I ℝ V)
          (zeroSection (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) x)
          ⟨_, zeroSectionTangentEquiv_symm_ofDeriv_mem_cartanDistribution x u L⟩
          ⟨_, zeroSectionTangentEquiv_symm_ofDeriv_mem_cartanDistribution x u' L'⟩) =
      L' u - L u' := by
  have hx := mem_baseSet_trivializationAt ℝ V x
  -- The trivialization of `J¹V` at `x` reads the jets over `x` as they are.
  have hjet (k : FirstJetBundle I ℝ V x) :
      (trivializationAt (ℝ × (E →L[ℝ] ℝ)) (FirstJetBundle I ℝ V) x).continuousLinearMapAt ℝ x k =
        k := by
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _
      (mem_baseSet_trivializationAt _ _ x), trivializationAt_apply_snd]
    exact coordChange_self_apply (mem_baseSet_self (H := H) ℝ V x) (k : ℝ × (E →L[ℝ] ℝ))
  rw [cartanLineEquiv_distributionLeviForm]
  simp only [TauCeti.Bundle.zeroSectionTangentEquiv_symm_apply, hjet, ofDeriv_snd,
    zeroSection_proj]
  have h := (trivializationAt ℝ V x).symmL_continuousLinearMapAt (R := ℝ) hx (L' u - L u')
  rw [map_sub] at h
  -- The goal is `h` up to `ContinuousLinearMap.comp_apply`, which does not rewrite the goal:
  -- there the composites are elements of the model fibre `E →L[ℝ] ℝ` applied to vectors of `E`,
  -- not maps on its type synonym `TangentSpace I x`, so the coercion instances differ
  -- syntactically.
  exact h

end FirstJetBundle

end LineBundle

end TauCeti
