/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
public import TauCeti.RepresentationTheory.Smooth.Basic

/-!
# The class-integral pairing of smooth coinduced functions

Let `φ : H →* G` be a homomorphism into a topological group, `σ` a representation of `H` on a
module `W` over a commutative star ring `R` that is a `ℚ`-vector space, and `B` a sesquilinear form
on `W` invariant under `σ`. For `f, f'` in the representation `coind φ σ` coinduced along `φ`
(the functions with `f (φ h * g) = σ h (f g)`), the function `g ↦ B (f g) (f' g)` on `G` is left
invariant under `Γ = φ(H)`; when `f` and `f'` are smooth (have open stabilizers) it is right
invariant under an open subgroup. For a compact open subgroup `K` of `G` with `(Γ, K)` of finite
type (`TauCeti.HasFiniteType`), its class integral `I_{Γ,K}` (`TauCeti.classIntegral`) is
therefore defined, and

  `⟨f, f'⟩_B = I_{Γ,K}(g ↦ B (f g) (f' g))`

is a sesquilinear form on the smooth vectors of `coind φ σ`, invariant under right translation by
`G`, and hermitian when `B` is. As for every class integral, it stands for the integral of
`B (f g) (f' g)` over `Γ \ G` for the Haar measure giving `K` mass one.

For `G` the finite adelic points of a unitary group compact at infinity, `Γ` its rational points
and `σ` a representation of the rational points through their archimedean components, the smooth
coinduced functions are the algebraic modular forms and this is Gross's invariant pairing of
algebraic modular forms.

## Main definitions

* `Representation.coindPairing B S hS hK hB`: the pairing `⟨f, f'⟩_B` on a subrepresentation `S`
  of smooth vectors of `coind φ σ`, for `hK : TauCeti.HasFiniteType φ.range K` and `hB` the
  `σ`-invariance of `B`.

## Main results

* `Representation.coindPairing_apply`: `⟨f, f'⟩_B = I_{Γ,K}(g ↦ B (f g) (f' g))`.
* `Representation.isInvariantSesqForm_coindPairing`: the pairing is invariant under right
  translation by `G`.
* `Representation.isSymm_coindPairing`: the pairing is hermitian when `B` is.
* `Representation.coindPairing_eq_inv_relIndex_smul_doubleCosetClassSum`: the pairing at a
  finite-index level fixing both functions, as a weighted class sum.
* `Subrepresentation.map_coindPairing_self_pos`, `Subrepresentation.re_coindPairing_self_pos`: the
  pairing is positive definite when `B` is, after an additive map to an ordered `ℚ`-module.
* `Subrepresentation.coindPairing_self_eq_zero_iff`: `⟨f, f⟩_B = 0` only for `f = 0`.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61–93, §§2, 4.

## Attribution

The pairing follows `New.smoothPairing`, `New.smoothPairing_apply`,
`New.pairing_mem_smoothInvariants` and `New.smoothPairing_formTranslation` in
`src/Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), there stated for
algebraic modular forms on a definite unitary group; here it is stated for smooth vectors of any
coinduced representation. The positivity `re_coindPairing_self_pos` follows the positivity step of
`New.Space.exists_isUnitary_formTranslation` in
`src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean` of the same repository.
-/

public section

namespace Representation

open TauCeti

section Pointwise

variable {R H G W : Type*} [CommSemiring R] [StarRing R] [Group H] [Group G]
  [AddCommMonoid W] [Module R W] {φ : H →* G} {σ : Representation R H W}
  {B : W →ₗ⋆[R] W →ₗ[R] R}

/-- For a `σ`-invariant sesquilinear form `B` and coinduced functions `f, f'`, the function
`g ↦ B (f g) (f' g)` is left invariant under the image `φ(H)`. -/
theorem IsInvariantSesqForm.apply_coindV_mul (hB : IsInvariantSesqForm σ B) (f f' : coindV φ σ)
    {γ : G} (hγ : γ ∈ φ.range) (g : G) :
    B (f.val (γ * g)) (f'.val (γ * g)) = B (f.val g) (f'.val g) := by
  obtain ⟨h, rfl⟩ := hγ
  rw [f.property h g, f'.property h g, hB.apply]

/-- For smooth coinduced functions `f, f'`, the function `g ↦ B (f g) (f' g)` has an open
right-translation stabilizer. -/
theorem isOpen_rightTranslationStabilizer_apply_coindV [TopologicalSpace G]
    [SeparatelyContinuousMul G] {f f' : coindV φ σ}
    (hf : f ∈ (coind φ σ).smoothVectors) (hf' : f' ∈ (coind φ σ).smoothVectors) :
    IsOpen (rightTranslationStabilizer (fun g ↦ B (f.val g) (f'.val g)) : Set G) := by
  rw [mem_smoothVectors_iff, stabilizer_coind_eq] at hf hf'
  -- every element fixing both `f` and `f'` fixes the pointwise pairing
  refine Subgroup.isOpen_mono
    (H₁ := rightTranslationStabilizer f.val ⊓ rightTranslationStabilizer f'.val)
    (fun u hu ↦ mem_rightTranslationStabilizer.2 fun x ↦ ?_) (hf.inter hf')
  rw [mem_rightTranslationStabilizer.1 (Subgroup.mem_inf.1 hu).1 x,
    mem_rightTranslationStabilizer.1 (Subgroup.mem_inf.1 hu).2 x]

end Pointwise

section Pairing

variable {R H G W : Type*} [CommRing R] [StarRing R] [Module ℚ R] [Group H] [Group G]
  [AddCommMonoid W] [Module R W] {φ : H →* G} {σ : Representation R H W}
  {B : W →ₗ⋆[R] W →ₗ[R] R} [TopologicalSpace G] [SeparatelyContinuousMul G] {K : Subgroup G}

/-- Additivity of the class integral on two pointwise pairings of smooth coinduced functions, the
step shared by the additivity of `coindPairing` in each variable. -/
private theorem classIntegral_add_apply_coindV (hK : HasFiniteType φ.range K)
    (hB : IsInvariantSesqForm σ B) {f₁ f'₁ f₂ f'₂ : coindV φ σ}
    (h₁ : f₁ ∈ (coind φ σ).smoothVectors) (h'₁ : f'₁ ∈ (coind φ σ).smoothVectors)
    (h₂ : f₂ ∈ (coind φ σ).smoothVectors) (h'₂ : f'₂ ∈ (coind φ σ).smoothVectors) :
    classIntegral φ.range K (fun g ↦ B (f₁.val g) (f'₁.val g) + B (f₂.val g) (f'₂.val g)) =
      classIntegral φ.range K (fun g ↦ B (f₁.val g) (f'₁.val g)) +
        classIntegral φ.range K (fun g ↦ B (f₂.val g) (f'₂.val g)) :=
  classIntegral_add hK (fun _ hγ g ↦ hB.apply_coindV_mul _ _ hγ g)
    (fun _ hγ g ↦ hB.apply_coindV_mul _ _ hγ g)
    (isOpen_rightTranslationStabilizer_apply_coindV h₁ h'₁)
    (isOpen_rightTranslationStabilizer_apply_coindV h₂ h'₂)

/-- Multiplying a pointwise pairing of smooth coinduced functions by a scalar multiplies its class
integral, the step shared by the homogeneity of `coindPairing` in each variable. -/
private theorem classIntegral_mul_apply_coindV (hK : HasFiniteType φ.range K)
    (hB : IsInvariantSesqForm σ B) (c : R) {f f' : coindV φ σ}
    (hf : f ∈ (coind φ σ).smoothVectors) (hf' : f' ∈ (coind φ σ).smoothVectors) :
    classIntegral φ.range K (fun g ↦ c * B (f.val g) (f'.val g)) =
      c * classIntegral φ.range K (fun g ↦ B (f.val g) (f'.val g)) :=
  (map_classIntegral hK (AddMonoidHom.mulLeft c) (fun _ hγ g ↦ hB.apply_coindV_mul _ _ hγ g)
    (isOpen_rightTranslationStabilizer_apply_coindV hf hf')).symm

variable (S : Subrepresentation (coind φ σ)) (hS : S ≤ (coind φ σ).smoothVectors)

variable (B) in
/-- **The class-integral pairing** `⟨f, f'⟩_B = I_{Γ,K}(g ↦ B (f g) (f' g))` on a subrepresentation
`S` of smooth coinduced functions, for `Γ = φ(H)`, a subgroup `K` with `(Γ, K)` of finite type, and
a `σ`-invariant sesquilinear form `B` (`coindPairing_apply`). It is conjugate-linear in `f` and
linear in `f'`. For `S` all the smooth vectors, `hS` is `le_rfl`. -/
noncomputable def coindPairing (hK : HasFiniteType φ.range K) (hB : IsInvariantSesqForm σ B) :
    S.toSubmodule →ₗ⋆[R] S.toSubmodule →ₗ[R] R :=
  LinearMap.mk₂'ₛₗ (starRingEnd R) (RingHom.id R)
    (fun f f' ↦ classIntegral φ.range K fun g ↦
      B ((f : coindV φ σ).val g) ((f' : coindV φ σ).val g))
    (fun f₁ f₂ f' ↦ by
      simp only [Submodule.coe_add, Pi.add_apply, map_add, LinearMap.add_apply]
      exact classIntegral_add_apply_coindV hK hB (hS f₁.property) (hS f'.property)
        (hS f₂.property) (hS f'.property))
    (fun c f f' ↦ by
      simp only [SetLike.val_smul, Pi.smul_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
      exact classIntegral_mul_apply_coindV hK hB _ (hS f.property) (hS f'.property))
    (fun f f'₁ f'₂ ↦ by
      simp only [Submodule.coe_add, Pi.add_apply, map_add]
      exact classIntegral_add_apply_coindV hK hB (hS f.property) (hS f'₁.property)
        (hS f.property) (hS f'₂.property))
    (fun c f f' ↦ by
      simp only [SetLike.val_smul, Pi.smul_apply, map_smul, smul_eq_mul]
      exact classIntegral_mul_apply_coindV hK hB _ (hS f.property) (hS f'.property))

/-- `⟨f, f'⟩_B = I_{Γ,K}(g ↦ B (f g) (f' g))`. -/
@[simp]
theorem coindPairing_apply (hK : HasFiniteType φ.range K) (hB : IsInvariantSesqForm σ B)
    (f f' : S.toSubmodule) :
    coindPairing B S hS hK hB f f' =
      classIntegral φ.range K fun g ↦ B ((f : coindV φ σ).val g) ((f' : coindV φ σ).val g) :=
  (rfl)

/-- **The pairing is invariant under right translation**:
`⟨f(· u), f'(· u)⟩_B = ⟨f, f'⟩_B` for every `u ∈ G`. -/
theorem isInvariantSesqForm_coindPairing (hK : HasFiniteType φ.range K)
    (hB : IsInvariantSesqForm σ B) :
    IsInvariantSesqForm S.toRepresentation (coindPairing B S hS hK hB) :=
  isInvariantSesqForm_iff.2 fun u f f' ↦ by
    simp only [coindPairing_apply, Subrepresentation.coe_toRepresentation_apply,
      coe_coind_apply]
    exact classIntegral_comp_mul_right hK (fun _ hγ g ↦ hB.apply_coindV_mul _ _ hγ g)
      (isOpen_rightTranslationStabilizer_apply_coindV (hS f.property) (hS f'.property)) u

/-- **The pairing is hermitian when `B` is**: `star ⟨f, f'⟩_B = ⟨f', f⟩_B`. -/
theorem isSymm_coindPairing (hK : HasFiniteType φ.range K) (hB : IsInvariantSesqForm σ B)
    (hBs : B.IsSymm) : (coindPairing B S hS hK hB).IsSymm where
  eq f f' := by
    -- `star` is an additive map, so it commutes with the class integral.
    have h := map_classIntegral hK (starAddEquiv : R ≃+ R).toAddMonoidHom
      (fun _ hγ g ↦ hB.apply_coindV_mul _ _ hγ g)
      (isOpen_rightTranslationStabilizer_apply_coindV (hS f.property) (hS f'.property))
    rw [AddEquiv.coe_toAddMonoidHom, starAddEquiv_apply] at h
    rw [coindPairing_apply, coindPairing_apply, starRingEnd_apply, h]
    exact congrArg _ (funext fun g ↦ by
      rw [Function.comp_apply, starAddEquiv_apply, ← starRingEnd_apply, hBs.eq])

/-- **The pairing at a fixed level.** If `J ⊂ K` has finite index and fixes `f` and `f'` under right
translation, then `⟨f, f'⟩_B = [K : J]⁻¹ S_{Γ,J}(g ↦ B (f g) (f' g))`. -/
theorem coindPairing_eq_inv_relIndex_smul_doubleCosetClassSum (hK : HasFiniteType φ.range K)
    (hB : IsInvariantSesqForm σ B) {J : Subgroup G} (hJK : J ≤ K) [J.IsFiniteRelIndex K]
    {f f' : S.toSubmodule}
    (hf : ∀ j ∈ J, ∀ g, (f : coindV φ σ).val (g * j) = (f : coindV φ σ).val g)
    (hf' : ∀ j ∈ J, ∀ g, (f' : coindV φ σ).val (g * j) = (f' : coindV φ σ).val g) :
    coindPairing B S hS hK hB f f' = (J.relIndex K : ℚ)⁻¹ •
      doubleCosetClassSum φ.range J
        fun g ↦ B ((f : coindV φ σ).val g) ((f' : coindV φ σ).val g) := by
  rw [coindPairing_apply]
  exact classIntegral_eq_inv_relIndex_smul_doubleCosetClassSum
    (fun _ hγ g ↦ hB.apply_coindV_mul _ _ hγ g) hJK
    fun j hj ↦ mem_rightTranslationStabilizer.2 fun g ↦ by rw [hf j hj, hf' j hj]

end Pairing

section Positive

variable {R H G W A : Type*} [CommRing R] [StarRing R] [Module ℚ R] [Group H] [Group G]
  [AddCommMonoid W] [Module R W] {φ : H →* G} {σ : Representation R H W}
  {B : W →ₗ⋆[R] W →ₗ[R] R} [TopologicalSpace G] [SeparatelyContinuousMul G] {K : Subgroup G}
  [AddCommGroup A] [Module ℚ A] [PartialOrder A] [IsOrderedAddMonoid A] [PosSMulStrictMono ℚ A]
  (S : Subrepresentation (coind φ σ)) (hS : S ≤ (coind φ σ).smoothVectors)

/-- **The pairing is positive definite when `B` is**, after an additive map `p` to an ordered
`ℚ`-module: if `p (B w w) > 0` for every `w ≠ 0`, then `p ⟨f, f⟩_B > 0` for every `f ≠ 0`. -/
theorem _root_.Subrepresentation.map_coindPairing_self_pos (hK : HasFiniteType φ.range K)
    (hB : IsInvariantSesqForm σ B) (p : R →+ A) (hBpos : ∀ w, w ≠ 0 → 0 < p (B w w))
    {f : S.toSubmodule} (hf : f ≠ 0) : 0 < p (coindPairing B S hS hK hB f f) := by
  have hopen := isOpen_rightTranslationStabilizer_apply_coindV (B := B) (hS f.property)
    (hS f.property)
  -- `p` commutes with the class integral.
  rw [coindPairing_apply, map_classIntegral hK p (fun _ hγ g ↦ hB.apply_coindV_mul _ _ hγ g) hopen]
  have hf' : (f : coindV φ σ).val ≠ 0 := by simpa only [ne_eq, Submodule.coe_eq_zero] using hf
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 hf'
  have h_nonneg (w : W) : 0 ≤ p (B w w) := by
    obtain rfl | hw := eq_or_ne w 0
    · simp
    · exact (hBpos w hw).le
  refine classIntegral_pos hK (fun _ hγ g ↦ ?_)
    (Subgroup.isOpen_mono (rightTranslationStabilizer_le_comp _ _) hopen) (fun g ↦ h_nonneg _)
    (hBpos _ hg₀)
  simp only [Function.comp_apply, hB.apply_coindV_mul _ _ hγ g]

/-- **The diagonal vanishing test**: if `p (B w w) > 0` for every `w ≠ 0`, for an additive map `p`
to an ordered `ℚ`-module, then `⟨f, f⟩_B = 0` exactly when `f = 0`. -/
theorem _root_.Subrepresentation.coindPairing_self_eq_zero_iff (hK : HasFiniteType φ.range K)
    (hB : IsInvariantSesqForm σ B) (p : R →+ A) (hBpos : ∀ w, w ≠ 0 → 0 < p (B w w))
    {f : S.toSubmodule} : coindPairing B S hS hK hB f f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ by_contra fun hf ↦ ?_, fun h ↦ by simp [h]⟩
  have := Subrepresentation.map_coindPairing_self_pos S hS hK hB p hBpos hf
  rw [h, map_zero] at this
  exact this.ne rfl

/-- **The pairing is positive definite when `B` is**: if `re (B w w) > 0` for every `w ≠ 0`, then
`re ⟨f, f⟩_B > 0` for every `f ≠ 0`. -/
theorem _root_.Subrepresentation.re_coindPairing_self_pos {𝕜 : Type*} [RCLike 𝕜] [Module 𝕜 W]
    {σ : Representation 𝕜 H W} {B : W →ₗ⋆[𝕜] W →ₗ[𝕜] 𝕜} (S : Subrepresentation (coind φ σ))
    (hS : S ≤ (coind φ σ).smoothVectors) (hK : HasFiniteType φ.range K)
    (hB : IsInvariantSesqForm σ B) (hBpos : ∀ w, w ≠ 0 → 0 < RCLike.re (B w w))
    {f : S.toSubmodule} (hf : f ≠ 0) : 0 < RCLike.re (coindPairing B S hS hK hB f f) :=
  Subrepresentation.map_coindPairing_self_pos S hS hK hB (RCLike.re : 𝕜 →+ ℝ) hBpos hf

end Positive

end Representation
