/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback
public import TauCeti.Geometry.Symplectic.Polarization.Section
public import TauCeti.Geometry.Symplectic.Prequantization.Transport

/-!
# Pullback of polarized sections

Let `f : N → M` be a differentiable map, `P` a smooth distribution on `M` and `Q` a distribution on
`N` whose vectors `f` carries into `P`: `df_y (Q y) ⊆ P (f y)`. If `s` is a section of a bundle
with connection `∇` on `M`, covariantly constant along `P`, then its pullback `s ∘ f` is
covariantly constant along `Q` for the pulled-back connection, since
`(f^* ∇)_v (s ∘ f) = ∇_{df v} s` (`CovariantDerivative.IsPolarizedSection.pullback`). When `f`
carries every tangent vector into `P`, for instance when `f` parametrizes a leaf of `P`, the
pullback is parallel (`CovariantDerivative.IsPolarizedSection.pullback_eq_zero`).

On the exact prequantum line `d + iθ/ℏ` of `TauCeti.exactPrequantumConnection`, a smooth map
`f : N → M` preserves connections when the primitive of `N` is `f^* θ`. Such a map, carrying `Q`
into `P`, pulls polarized sections back to polarized sections
(`TauCeti.isPolarizedSection_exactPrequantumConnection_mpullback`). This is a complex linear map
between the spaces of polarized sections (`TauCeti.exactPrequantumPullback`), contravariant in `f`
(`TauCeti.exactPrequantumPullback_id`, `TauCeti.exactPrequantumPullback_comp`). A
connection-preserving diffeomorphism carrying `Q` onto `P` identifies the two spaces
(`TauCeti.exactPrequantumPullbackEquiv`).

Along a curve `γ` tangent to `P`, a polarized section of the exact line is parallel, so its values
along `γ` are related by the transport phase of `TauCeti.exactPrequantumTransport`
(`TauCeti.apply_eq_exactPrequantumTransport_mul_of_isPolarizedSection`). On a loop tangent to `P`
this is the **Bohr–Sommerfeld condition**: a polarized section which does not vanish at a point of
the loop forces the holonomy to be trivial, that is `∮_γ θ ∈ 2πℏℤ`
(`TauCeti.exactPrequantumTransport_eq_one_of_isPolarizedSection`,
`TauCeti.exists_pathIntegral_eq_of_isPolarizedSection`). Equivalently a polarized section vanishes
identically along every loop tangent to `P` with nontrivial holonomy
(`TauCeti.apply_eq_zero_of_isPolarizedSection_of_exactPrequantumTransport_ne_one`), the mechanism
by which leaves of a real polarization that are not Bohr–Sommerfeld carry no polarized section.

## References

* M. Schottenloher, *Lecture Notes on Geometric Quantization*, version 15.6, Definition 10.1,
  p. 141, and Definition 11.4 and Proposition 11.5, pp. 167–168.
* N. M. J. Woodhouse, *Geometric Quantization*, second edition, Oxford, 1992, Section 8.4.
-/

public section

open Bundle TauCeti
open scoped ContDiff Manifold Real

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [FiniteDimensional 𝕜 F₀]
  {B : M → Type*} [TopologicalSpace (TotalSpace F₀ B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module 𝕜 (B x)] [∀ x, TopologicalSpace (B x)]
  [∀ x, IsTopologicalAddGroup (B x)] [∀ x, ContinuousSMul 𝕜 (B x)]
  [FiberBundle F₀ B] [VectorBundle 𝕜 F₀ B] [ContMDiffVectorBundle 1 F₀ B I]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {cov : CovariantDerivative I F₀ B} {P : Π x : M, Submodule 𝕜 (TangentSpace I x)}
  {Q : Π y : N, Submodule 𝕜 (TangentSpace J y)} {s : Π x : M, B x} {f : C(N, M)} {k : ℕ}

/-- **Pullback of a polarized section.** Let `P` be a smooth distribution on `M` and let `f` be a
differentiable map carrying the distribution `Q` of `N` into `P`. The pullback of a section
polarized along `P` and differentiable at the points of the image of `f` is polarized along `Q` for
the pulled-back connection. -/
theorem IsPolarizedSection.pullback (hP : IsContMDiffDistribution I ∞ k P)
    (hs : cov.IsPolarizedSection P s)
    (hs' : ∀ y, MDifferentiableAt I (I.prod 𝓘(𝕜, F₀)) (T% s) (f y))
    (hf : ∀ y, MDifferentiableAt J I f y)
    (hfQ : ∀ y, ∀ v ∈ Q y, mfderiv J I f y v ∈ P (f y)) :
    (cov.pullback (J := J) f).IsPolarizedSection Q (fun y ↦ s (f y)) :=
  isPolarizedSection_of_forall_mem fun y v hv ↦ by
    rw [pullback_apply_comp cov f (hf y) (hs' y)]
    exact hs.apply_eq_zero_of_mem hP (hfQ y v hv)

omit [IsManifold J 1 N] in
/-- **A polarized section is parallel along integral maps.** If a differentiable map `f` carries
every tangent vector into the smooth distribution `P`, as the parametrization of a leaf of `P`
does, then the pullback of a section polarized along `P` and differentiable at the points of the
image of `f` is parallel for the pulled-back connection. -/
theorem IsPolarizedSection.pullback_eq_zero (hP : IsContMDiffDistribution I ∞ k P)
    (hs : cov.IsPolarizedSection P s)
    (hs' : ∀ y, MDifferentiableAt I (I.prod 𝓘(𝕜, F₀)) (T% s) (f y))
    (hf : ∀ y, MDifferentiableAt J I f y)
    (hfP : ∀ y v, mfderiv J I f y v ∈ P (f y)) :
    cov.pullback (J := J) f (fun y ↦ s (f y)) = 0 := by
  funext y
  ext v
  rw [pullback_apply_comp cov f (hf y) (hs' y)]
  exact hs.apply_eq_zero_of_mem hP (hfP y v)

end CovariantDerivative

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {ℏ : ℝ} {P : Π x : M, Submodule ℝ (TangentSpace I x)}
  {Q : Π y : N, Submodule ℝ (TangentSpace J y)} {k : ℕ} {s : M → ℂ}

/-! ### Pullback along connection-preserving maps of exact lines -/

section Pullback

/-- **Pullback of polarized sections of the exact line.** Let `P` be a smooth distribution on `M`
and `f : N → M` a smooth map carrying the distribution `Q` into `P`. For a section `s`
differentiable at the points of the image of `f` and polarized along `P` for `d + iθ/ℏ`, the
pullback `s ∘ f` is polarized along `Q` for `d + i(f^* θ)/ℏ`. -/
theorem isPolarizedSection_exactPrequantumConnection_mpullback [IsManifold I 1 M]
    [IsManifold J 1 N] {θ : SmoothForm I M ℝ 1} (hP : IsContMDiffDistribution I ∞ k P)
    {f : N → M} (hf : ContMDiff J I ∞ f)
    (hfQ : ∀ y, ∀ v ∈ Q y, mfderiv J I f y v ∈ P (f y))
    (hs : (exactPrequantumConnection θ ℏ).IsPolarizedSection P s)
    (hs' : ∀ y, MDifferentiableAt I 𝓘(ℝ, ℂ) s (f y)) :
    (exactPrequantumConnection (SmoothForm.mpullback f hf θ) ℏ).IsPolarizedSection Q (s ∘ f) :=
  CovariantDerivative.isPolarizedSection_of_forall_mem fun y v hv ↦ by
    rw [exactPrequantumConnection_mpullback_apply hf θ ℏ (hs' y)]
    exact hs.apply_eq_zero_of_mem hP (hfQ y v hv)

variable [IsManifold I ∞ M] [IsManifold J ∞ N] {θ : SmoothForm I M ℝ 1} {θ' : SmoothForm J N ℝ 1}

variable (P Q) in
/-- **The pullback of polarized sections** along a connection-preserving map of exact lines. Let
`P` be a smooth distribution on `M` and `f : N → M` a smooth map with `f^* θ = θ'` carrying the
distribution `Q` into `P`. Composition with `f` is a complex linear map from the differentiable
sections of `d + iθ/ℏ` polarized along `P` to the differentiable sections of `d + iθ'/ℏ`
polarized along `Q`. -/
noncomputable def exactPrequantumPullback (hP : IsContMDiffDistribution I ∞ k P) {f : N → M}
    (hf : ContMDiff J I ∞ f) (hθ : SmoothForm.mpullback f hf θ = θ')
    (hfQ : ∀ y, ∀ v ∈ Q y, mfderiv J I f y v ∈ P (f y)) :
    (exactPrequantumConnection θ ℏ).complexPolarizedSections P
        (fun c t ↦ exactPrequantumConnection_const_smul θ ℏ t c) →ₗ[ℂ]
      (exactPrequantumConnection θ' ℏ).complexPolarizedSections Q
        (fun c t ↦ exactPrequantumConnection_const_smul θ' ℏ t c) where
  toFun s :=
    have hs := (CovariantDerivative.mem_complexPolarizedSections_iff _).1 s.property
    ⟨s ∘ f, (CovariantDerivative.mem_complexPolarizedSections_iff _).2
      ⟨hs.1.comp (hf.mdifferentiable (by simp)), hθ ▸
        isPolarizedSection_exactPrequantumConnection_mpullback hP hf hfQ hs.2 fun y ↦ hs.1 (f y)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The pullback of a polarized section is its composition with the map. -/
@[simp]
theorem coe_exactPrequantumPullback (hP : IsContMDiffDistribution I ∞ k P) {f : N → M}
    (hf : ContMDiff J I ∞ f) (hθ : SmoothForm.mpullback f hf θ = θ')
    (hfQ : ∀ y, ∀ v ∈ Q y, mfderiv J I f y v ∈ P (f y))
    (s : (exactPrequantumConnection θ ℏ).complexPolarizedSections P
      (fun c t ↦ exactPrequantumConnection_const_smul θ ℏ t c)) :
    (exactPrequantumPullback P Q hP hf hθ hfQ s : N → ℂ) = s ∘ f :=
  (rfl)

/-- Pulling back along the identity is the identity. -/
theorem exactPrequantumPullback_id (hP : IsContMDiffDistribution I ∞ k P)
    (s : (exactPrequantumConnection θ ℏ).complexPolarizedSections P
      (fun c t ↦ exactPrequantumConnection_const_smul θ ℏ t c)) :
    exactPrequantumPullback P P hP contMDiff_id
      (by rw [SmoothForm.mpullback_id, LinearMap.id_apply])
      (fun y v hv ↦ by rwa [mfderiv_id, ContinuousLinearMap.id_apply]) s = s :=
  (rfl)

/-- **Pullback of polarized sections is contravariant.** Pulling back along `g ∘ f` is pulling back
along `g` and then along `f`. -/
theorem exactPrequantumPullback_comp
    {E'' H'' L : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace L] [ChartedSpace H'' L] [IsManifold K ∞ L]
    {θ'' : SmoothForm K L ℝ 1} {R : Π z : L, Submodule ℝ (TangentSpace K z)} {k' : ℕ}
    (hP : IsContMDiffDistribution I ∞ k P) (hQ : IsContMDiffDistribution J ∞ k' Q)
    {g : N → M} {f : L → N} (hg : ContMDiff J I ∞ g) (hf : ContMDiff K J ∞ f)
    (hθ : SmoothForm.mpullback g hg θ = θ') (hθ' : SmoothForm.mpullback f hf θ' = θ'')
    (hgQ : ∀ y, ∀ v ∈ Q y, mfderiv J I g y v ∈ P (g y))
    (hfR : ∀ z, ∀ v ∈ R z, mfderiv K J f z v ∈ Q (f z))
    (s : (exactPrequantumConnection θ ℏ).complexPolarizedSections P
      (fun c t ↦ exactPrequantumConnection_const_smul θ ℏ t c)) :
    exactPrequantumPullback P R hP (hg.comp hf)
        (by rw [← hθ', ← hθ, SmoothForm.mpullback_mpullback])
        (fun z v hv ↦ by
          rw [mfderiv_comp z (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
          exact hgQ _ _ (hfR z v hv)) s =
      exactPrequantumPullback Q R hQ hf hθ' hfR (exactPrequantumPullback P Q hP hg hθ hgQ s) :=
  (rfl)

/-- **Connection-preserving diffeomorphisms identify polarized sections.** Let `ψ : N ≃ M` be a
diffeomorphism with `ψ^* θ = θ'` which carries the smooth distribution `Q` into the smooth
distribution `P`, and whose inverse carries `P` into `Q`. Composition with `ψ` is a complex linear
isomorphism between the differentiable polarized sections of `d + iθ/ℏ` along `P` and those of
`d + iθ'/ℏ` along `Q`. -/
noncomputable def exactPrequantumPullbackEquiv {k' : ℕ} (hP : IsContMDiffDistribution I ∞ k P)
    (hQ : IsContMDiffDistribution J ∞ k' Q) (ψ : N ≃ₘ⟮J, I⟯ M)
    (hθ : SmoothForm.mpullback ψ ψ.contMDiff θ = θ')
    (hψQ : ∀ y, ∀ v ∈ Q y, mfderiv J I ψ y v ∈ P (ψ y))
    (hψP : ∀ x, ∀ v ∈ P x, mfderiv I J ψ.symm x v ∈ Q (ψ.symm x)) :
    (exactPrequantumConnection θ ℏ).complexPolarizedSections P
        (fun c t ↦ exactPrequantumConnection_const_smul θ ℏ t c) ≃ₗ[ℂ]
      (exactPrequantumConnection θ' ℏ).complexPolarizedSections Q
        (fun c t ↦ exactPrequantumConnection_const_smul θ' ℏ t c) :=
  LinearEquiv.ofLinearMap (exactPrequantumPullback P Q hP ψ.contMDiff hθ hψQ)
    (exactPrequantumPullback Q P hQ ψ.symm.contMDiff
      (SmoothForm.mpullback_symm_eq_of_mpullback_eq hθ) hψP)
    (LinearMap.ext fun t ↦ Subtype.ext <| funext fun y ↦ by simp)
    (LinearMap.ext fun s ↦ Subtype.ext <| funext fun x ↦ by simp)

/-- The isomorphism of polarized sections induced by a connection-preserving diffeomorphism is
composition with it. -/
@[simp]
theorem coe_exactPrequantumPullbackEquiv {k' : ℕ} (hP : IsContMDiffDistribution I ∞ k P)
    (hQ : IsContMDiffDistribution J ∞ k' Q) (ψ : N ≃ₘ⟮J, I⟯ M)
    (hθ : SmoothForm.mpullback ψ ψ.contMDiff θ = θ')
    (hψQ : ∀ y, ∀ v ∈ Q y, mfderiv J I ψ y v ∈ P (ψ y))
    (hψP : ∀ x, ∀ v ∈ P x, mfderiv I J ψ.symm x v ∈ Q (ψ.symm x))
    (s : (exactPrequantumConnection θ ℏ).complexPolarizedSections P
      (fun c t ↦ exactPrequantumConnection_const_smul θ ℏ t c)) :
    (exactPrequantumPullbackEquiv hP hQ ψ hθ hψQ hψP (ℏ := ℏ) s : N → ℂ) = s ∘ ψ :=
  (rfl)

/-- The inverse of the isomorphism of polarized sections induced by a connection-preserving
diffeomorphism is composition with the inverse diffeomorphism. -/
@[simp]
theorem coe_exactPrequantumPullbackEquiv_symm {k' : ℕ} (hP : IsContMDiffDistribution I ∞ k P)
    (hQ : IsContMDiffDistribution J ∞ k' Q) (ψ : N ≃ₘ⟮J, I⟯ M)
    (hθ : SmoothForm.mpullback ψ ψ.contMDiff θ = θ')
    (hψQ : ∀ y, ∀ v ∈ Q y, mfderiv J I ψ y v ∈ P (ψ y))
    (hψP : ∀ x, ∀ v ∈ P x, mfderiv I J ψ.symm x v ∈ Q (ψ.symm x))
    (t : (exactPrequantumConnection θ' ℏ).complexPolarizedSections Q
      (fun c t ↦ exactPrequantumConnection_const_smul θ' ℏ t c)) :
    ((exactPrequantumPullbackEquiv hP hQ ψ hθ hψQ hψP).symm t : M → ℂ) = t ∘ ψ.symm :=
  (rfl)

end Pullback

/-! ### Polarized sections along curves tangent to the polarization -/

section Transport

variable [IsManifold I 1 M] {θ : SmoothForm I M ℝ 1} {γ : ℝ → M}

/-- **A polarized section is parallel along curves tangent to the polarization.** Let `P` be a
smooth distribution and `γ` a smooth curve whose velocity lies in `P`. The values of a
section polarized along `P` for `d + iθ/ℏ` and differentiable along `γ`, at two times along `γ`,
differ by the transport phase `exp (-i ∫ θ / ℏ)` of `γ` between them. -/
theorem apply_eq_exactPrequantumTransport_mul_of_isPolarizedSection
    (hP : IsContMDiffDistribution I ∞ k P)
    (hs : (exactPrequantumConnection θ ℏ).IsPolarizedSection P s)
    (hs' : ∀ t, MDifferentiableAt I 𝓘(ℝ, ℂ) s (γ t)) (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (hγP : ∀ t, Manifold.curveVelocity I γ t ∈ P (γ t)) (a b : ℝ) :
    s (γ b) = exactPrequantumTransport θ ℏ γ a b * s (γ a) := by
  have hsγ : MDifferentiable 𝓘(ℝ) 𝓘(ℝ, ℂ) (s ∘ γ) := fun t ↦
    (hs' t).comp t (hγ.mdifferentiableAt (by simp))
  have h := (exactPrequantumConnection_parallel_iff θ ℏ hγ (s ∘ γ) a (s (γ a))).1
    ⟨rfl, hsγ.differentiable, fun t ↦ ?_⟩
  · exact congrFun h b
  · rw [exactPrequantumConnection_mpullback_apply hγ θ ℏ (hs' t)]
    have hv := hγP t
    rw [Manifold.curveVelocity_apply] at hv
    exact hs.apply_eq_zero_of_mem hP hv

/-- **The Bohr–Sommerfeld condition.** Let `γ` be a smooth loop tangent to the smooth distribution
`P`. If a section polarized along `P` for `d + iθ/ℏ` and differentiable along `γ` does not vanish
at a point of `γ`, then the holonomy of the loop is trivial. -/
theorem exactPrequantumTransport_eq_one_of_isPolarizedSection
    (hP : IsContMDiffDistribution I ∞ k P)
    (hs : (exactPrequantumConnection θ ℏ).IsPolarizedSection P s)
    (hs' : ∀ t, MDifferentiableAt I 𝓘(ℝ, ℂ) s (γ t)) (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (hγP : ∀ t, Manifold.curveVelocity I γ t ∈ P (γ t)) {a b : ℝ} (hab : γ a = γ b)
    (hsa : s (γ a) ≠ 0) :
    exactPrequantumTransport θ ℏ γ a b = 1 := by
  have h := apply_eq_exactPrequantumTransport_mul_of_isPolarizedSection hP hs hs' hγ hγP a b
  rw [← hab] at h
  exact Circle.coe_eq_one.1 ((mul_eq_right₀ hsa).1 h.symm)

/-- **The Bohr–Sommerfeld condition, as a period.** Let `ℏ ≠ 0` and let `γ` be a smooth loop
tangent to the smooth distribution `P`. If a section polarized along `P` for `d + iθ/ℏ` and
differentiable along `γ` does not vanish at a point of `γ`, then the period `∮_γ θ` lies in
`2πℏℤ`. -/
theorem exists_pathIntegral_eq_of_isPolarizedSection (hℏ : ℏ ≠ 0)
    (hP : IsContMDiffDistribution I ∞ k P)
    (hs : (exactPrequantumConnection θ ℏ).IsPolarizedSection P s)
    (hs' : ∀ t, MDifferentiableAt I 𝓘(ℝ, ℂ) s (γ t)) (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (hγP : ∀ t, Manifold.curveVelocity I γ t ∈ P (γ t)) {a b : ℝ} (hab : γ a = γ b)
    (hsa : s (γ a) ≠ 0) :
    ∃ n : ℤ, pathIntegral θ.val γ a b = n * (2 * π * ℏ) :=
  (exactPrequantumTransport_eq_one_iff θ ℏ hℏ γ a b).1 <|
    exactPrequantumTransport_eq_one_of_isPolarizedSection hP hs hs' hγ hγP hab hsa

/-- **Polarized sections vanish along loops with nontrivial holonomy.** Let `γ` be a smooth loop
tangent to the smooth distribution `P` whose holonomy is not trivial. A section polarized along `P`
for `d + iθ/ℏ` and differentiable along `γ` vanishes at every point of `γ`. -/
theorem apply_eq_zero_of_isPolarizedSection_of_exactPrequantumTransport_ne_one
    (hP : IsContMDiffDistribution I ∞ k P)
    (hs : (exactPrequantumConnection θ ℏ).IsPolarizedSection P s)
    (hs' : ∀ t, MDifferentiableAt I 𝓘(ℝ, ℂ) s (γ t)) (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (hγP : ∀ t, Manifold.curveVelocity I γ t ∈ P (γ t)) {a b : ℝ} (hab : γ a = γ b)
    (hhol : exactPrequantumTransport θ ℏ γ a b ≠ 1) (t : ℝ) :
    s (γ t) = 0 := by
  have hsa : s (γ a) = 0 := by_contra fun hsa ↦
    hhol (exactPrequantumTransport_eq_one_of_isPolarizedSection hP hs hs' hγ hγP hab hsa)
  rw [apply_eq_exactPrequantumTransport_mul_of_isPolarizedSection hP hs hs' hγ hγP a t, hsa,
    mul_zero]

end Transport

end TauCeti
