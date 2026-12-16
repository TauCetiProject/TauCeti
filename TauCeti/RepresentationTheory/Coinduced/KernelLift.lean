/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.ClassSum
public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Kernels and their lifts between smooth coinduced representations

Let `φ : H →* G`, `φ' : H' →* G'` be homomorphisms into topological groups and `σ`, `σ'`
representations of `H`, `H'` on `W`, `W'`. A **kernel** (`Representation.CoindKernel`) is a smooth
representation `ω` of `G × G'` on data `S` with a linear map `toHom : S → Hom(W, W')` such that
`toHom (ω(φ γ, φ' δ) Φ) (σ γ w) = σ' δ (toHom Φ w)`. For `(φ(H), K)` of finite type, the **lift**

  `(lift Φ f)(h) = I_{φ(H), K}(g ↦ toHom (ω(g, h) Φ) (f g))`

(`TauCeti.classIntegral`) maps smooth vectors of `coind φ σ` to smooth vectors of `coind φ' σ'`,
bilinearly and equivariantly: `lift (ω(a, b) Φ) (a · f) = b · lift Φ f`.

For framed hermitian spaces `V`, `V'`, with `φ`, `φ'` the finite rational embeddings and `σ`, `σ'`
the coefficient representations, the smooth coinduced vectors are the algebraic modular forms
(`TauCeti.FramedHermitianSpace.algebraicModularForms_def`), and this is the lift of algebraic
modular forms by a kernel.

## Main definitions

* `Representation.CoindKernel φ φ' σ σ' S`: kernels with data in `S`.
* `Representation.CoindKernel.lift`: the lift, a bilinear map between smooth vectors.

## Main results

* `Representation.CoindKernel.integrand_mul_left`,
  `Representation.CoindKernel.isOpen_rightTranslationStabilizer_integrand`: the integrand is left
  invariant under `φ(H)` and has an open stabiliser.
* `Representation.CoindKernel.lift_apply_eq_inv_relIndex_smul`: the lift as a class sum.
* `Representation.CoindKernel.sum_lift_apply_eq_finsum`: a combination of lifts at a free level,
  for a combination whose summed integrand is right invariant under the level.
* `Representation.CoindKernel.lift_equivariant`: equivariance.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61–93, §§2, 4.

## Attribution

The kernel and its lift follow `New.Kernel`, `New.Kernel.integrand_mem_smoothInvariants`,
`New.Kernel.lift` and `New.Kernel.lift_equivariant` in
[grh-lean's theta kernel file at `72fead1`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/CompactLift/ThetaKernelDefs.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC), there for algebraic modular forms on standard definite
unitary groups; here for smooth vectors of any coinduced representations.
-/

public section
noncomputable section

open TauCeti

namespace Representation

variable {R H G H' G' W W' : Type*} [CommSemiring R] [Group H] [Group G] [Group H'] [Group G']
  [TopologicalSpace G] [TopologicalSpace G'] [AddCommMonoid W] [Module R W]

section Kernel

variable [AddCommMonoid W'] [Module R W'] (φ : H →* G) (φ' : H' →* G')
  (σ : Representation R H W) (σ' : Representation R H' W') (S : Type*) [AddCommMonoid S]
  [Module R S]

/-- A **kernel** from `coind φ σ` to `coind φ' σ'` with data in `S`: a smooth representation `ω`
of `G × G'` on `S` and a linear map `toHom` from `S` to `Hom(W, W')`, equivariant for `H × H'`. -/
@[ext]
structure CoindKernel where
  /-- The action of `G × G'` on the data. -/
  ω : Representation R (G × G') S
  /-- The linear map from data to linear maps `W → W'`. -/
  toHom : S →ₗ[R] W →ₗ[R] W'
  /-- Equivariance: `toHom (ω(φ γ, φ' δ) Φ) (σ γ w) = σ' δ (toHom Φ w)`. -/
  toHom_equivariant (γ : H) (δ : H') (Φ : S) (w : W) :
    toHom (ω (φ γ, φ' δ) Φ) (σ γ w) = σ' δ (toHom Φ w)
  /-- Every datum has an open stabiliser. -/
  isSmooth : ω.IsSmooth

namespace CoindKernel

variable {φ φ' σ σ' S} (k : CoindKernel φ φ' σ σ' S)

/-- Acting by `y` and then by `x` on a datum is acting by `x * y`. -/
theorem ω_ω (x y : G × G') (Φ : S) : k.ω x (k.ω y Φ) = k.ω (x * y) Φ := by
  rw [← mul_apply_eq_comp, ← map_mul]

/-- The equivariance of a kernel in the first variable. -/
theorem toHom_ω_left (γ : H) (Φ : S) (w : W) : k.toHom (k.ω (φ γ, 1) Φ) (σ γ w) = k.toHom Φ w := by
  simpa using k.toHom_equivariant γ 1 Φ w

/-- The equivariance of a kernel in the second variable. -/
theorem toHom_ω_right (δ : H') (Φ : S) (w : W) :
    k.toHom (k.ω (1, φ' δ) Φ) w = σ' δ (k.toHom Φ w) := by
  simpa using k.toHom_equivariant 1 δ Φ w

/-- **The integrand is left invariant** under `φ(H)`:
`toHom (ω(γ g, h) Φ) (f(γ g)) = toHom (ω(g, h) Φ) (f g)` for `f` coinduced and `γ ∈ φ(H)`. -/
theorem integrand_mul_left (Φ : S) (f : coindV φ σ) (h : G') {γ : G} (hγ : γ ∈ φ.range) (g : G) :
    k.toHom (k.ω (γ * g, h) Φ) (f.val (γ * g)) = k.toHom (k.ω (g, h) Φ) (f.val g) := by
  obtain ⟨γ, rfl⟩ := hγ
  rw [f.property γ g, ← k.toHom_ω_left γ (k.ω (g, h) Φ), ω_ω, Prod.mk_mul_mk, one_mul]

/-- **The integrand has an open stabiliser**: for a smooth `f`, the function
`g ↦ toHom (ω(g, h) Φ) (f g)` is fixed by right translation by an open subgroup of `G`. -/
theorem isOpen_rightTranslationStabilizer_integrand [SeparatelyContinuousMul G] (Φ : S)
    {f : coindV φ σ}
    (hf : f ∈ (coind φ σ).smoothVectors) (h : G') :
    IsOpen (rightTranslationStabilizer (fun g ↦ k.toHom (k.ω (g, h) Φ) (f.val g)) : Set G) := by
  rw [mem_smoothVectors_iff, stabilizer_coind_eq] at hf
  -- It contains the `a` fixing `f` with `(a, 1)` fixing `Φ`.
  refine Subgroup.isOpen_mono (H₁ := rightTranslationStabilizer f.val ⊓
      (k.ω.stabilizer Φ).comap (MonoidHom.inl G G')) (fun a ha ↦ ?_)
    (hf.inter ((k.isSmooth.isOpen_stabilizer Φ).preimage (Continuous.prodMk_left 1)))
  obtain ⟨haf, haΦ⟩ := Subgroup.mem_inf.1 ha
  refine mem_rightTranslationStabilizer.2 fun g ↦ ?_
  have h_ω : k.ω (g * a, h) Φ = k.ω (g, h) Φ := by
    simpa [ω_ω] using congrArg (k.ω (g, h)) (mem_stabilizer.1 (Subgroup.mem_comap.1 haΦ))
  rw [h_ω, mem_rightTranslationStabilizer.1 haf g]

end CoindKernel

end Kernel

namespace CoindKernel

variable [AddCommGroup W'] [Module ℚ W'] [Module R W'] [SeparatelyContinuousMul G] {S : Type*}
  [AddCommMonoid S] [Module R S] {φ : H →* G} {φ' : H' →* G'} {σ : Representation R H W}
  {σ' : Representation R H' W'}
  (k : CoindKernel φ φ' σ σ' S) {K : Subgroup G} (hK : HasFiniteType φ.range K)

include hK in
/-- Additive maps commute with the class integral of the integrand. -/
private theorem map_classIntegral_integrand {W'' : Type*} [AddCommGroup W''] [Module ℚ W'']
    (p : W' →+ W'') (Φ : S) (f : (coind φ σ).smoothVectors.toSubmodule) (h : G') :
    p (classIntegral φ.range K fun g ↦ k.toHom (k.ω (g, h) Φ) (f.val.val g)) =
      classIntegral φ.range K fun g ↦ p (k.toHom (k.ω (g, h) Φ) (f.val.val g)) :=
  map_classIntegral hK p (fun _ hγ g ↦ k.integrand_mul_left Φ f.val h hγ g)
    (k.isOpen_rightTranslationStabilizer_integrand Φ f.property h)

include hK in
/-- The class integral is additive on integrands. -/
private theorem classIntegral_integrand_add (Φ Φ' : S)
    (f f' : (coind φ σ).smoothVectors.toSubmodule) (h : G') :
    (classIntegral φ.range K fun g ↦
      k.toHom (k.ω (g, h) Φ) (f.val.val g) + k.toHom (k.ω (g, h) Φ') (f'.val.val g)) =
      (classIntegral φ.range K fun g ↦ k.toHom (k.ω (g, h) Φ) (f.val.val g)) +
        classIntegral φ.range K fun g ↦ k.toHom (k.ω (g, h) Φ') (f'.val.val g) :=
  classIntegral_add hK (fun _ hγ g ↦ k.integrand_mul_left Φ f.val h hγ g)
    (fun _ hγ g ↦ k.integrand_mul_left Φ' f'.val h hγ g)
    (k.isOpen_rightTranslationStabilizer_integrand Φ f.property h)
    (k.isOpen_rightTranslationStabilizer_integrand Φ' f'.property h)

variable [SeparatelyContinuousMul G']

include hK in
/-- The lift of `f` by `Φ` as a smooth vector of `coind φ' σ'`. -/
private def liftVec (Φ : S) (f : (coind φ σ).smoothVectors.toSubmodule) :
    (coind φ' σ').smoothVectors.toSubmodule := by
  refine ⟨⟨fun h ↦ classIntegral φ.range K fun g ↦ k.toHom (k.ω (g, h) Φ) (f.val.val g),
    mem_coindV.2 fun δ h ↦ ?_⟩, ?_⟩
  · -- `σ' δ` commutes with the integral, and `toHom_ω_right` moves it into `ω`.
    refine Eq.trans ?_ (map_classIntegral_integrand k hK (σ' δ).toAddMonoidHom Φ f h).symm
    refine congrArg _ (funext fun g ↦ ?_)
    rw [LinearMap.toAddMonoidHom_coe, ← k.toHom_ω_right, ω_ω, Prod.mk_mul_mk, one_mul]
  · -- It is fixed by the `b` with `(1, b)` fixing `Φ`.
    rw [Subrepresentation.mem_toSubmodule, mem_smoothVectors_iff, stabilizer_coind_eq]
    refine Subgroup.isOpen_mono (H₁ := (k.ω.stabilizer Φ).comap (MonoidHom.inr G G'))
      (fun b hb ↦ mem_rightTranslationStabilizer.2 fun h ↦
        congrArg (classIntegral φ.range K) (funext fun g ↦ ?_))
      ((k.isSmooth.isOpen_stabilizer Φ).preimage (Continuous.prodMk_right 1))
    simpa [ω_ω] using congrArg (fun Φ' ↦ k.toHom (k.ω (g, h) Φ') (f.val.val g))
      (mem_stabilizer.1 (Subgroup.mem_comap.1 hb))

/-- **The lift by a kernel**, `(lift Φ f)(h) = I_{φ(H), K}(g ↦ toHom (ω(g, h) Φ) (f g))`
(`lift_apply`), bilinear in the datum `Φ` and the smooth coinduced vector `f`. -/
def lift :
    S →ₗ[R] (coind φ σ).smoothVectors.toSubmodule →ₗ[R]
      (coind φ' σ').smoothVectors.toSubmodule := by
  refine LinearMap.mk₂ R (liftVec k hK) (fun Φ Φ' f ↦ ?_) (fun c Φ f ↦ ?_) (fun Φ f f' ↦ ?_)
    (fun c Φ f ↦ ?_) <;> refine Subtype.ext <| Subtype.ext <| funext fun h ↦ ?_
  · -- Additivity in `Φ`.
    simpa [liftVec] using classIntegral_integrand_add k hK Φ Φ' f f h
  · -- Homogeneity in `Φ`: `c • ·` commutes with the class integral.
    simpa [liftVec] using
      (map_classIntegral_integrand k hK (DistribSMul.toAddMonoidHom W' c) Φ f h).symm
  · -- Additivity in `f`.
    simpa [liftVec] using classIntegral_integrand_add k hK Φ Φ f f' h
  · -- Homogeneity in `f`.
    simpa [liftVec] using
      (map_classIntegral_integrand k hK (DistribSMul.toAddMonoidHom W' c) Φ f h).symm

/-- `(lift Φ f)(h) = I_{φ(H), K}(g ↦ toHom (ω(g, h) Φ) (f g))`. -/
@[simp]
theorem lift_apply (Φ : S) (f : (coind φ σ).smoothVectors.toSubmodule) (h : G') :
    (k.lift hK Φ f).val.val h =
      classIntegral φ.range K fun g ↦ k.toHom (k.ω (g, h) Φ) (f.val.val g) :=
  (rfl)

/-- At a finite-index level `J ⊆ K` fixing the integrand, the lift is `[K : J]⁻¹` times the
class sum at `J`, as in `Representation.levelFormsKernelLift_apply_eq_inv_relIndex_smul`. -/
theorem lift_apply_eq_inv_relIndex_smul (Φ : S) (f : (coind φ σ).smoothVectors.toSubmodule)
    (h : G') {J : Subgroup G} (hJK : J ≤ K) [J.IsFiniteRelIndex K]
    (hJ : J ≤ rightTranslationStabilizer fun g ↦ k.toHom (k.ω (g, h) Φ) (f.val.val g)) :
    (k.lift hK Φ f).val.val h = (J.relIndex K : ℚ)⁻¹ •
      doubleCosetClassSum φ.range J fun g ↦ k.toHom (k.ω (g, h) Φ) (f.val.val g) :=
  classIntegral_eq_inv_relIndex_smul_doubleCosetClassSum
    (fun _ hγ g ↦ k.integrand_mul_left Φ f.val h hγ g) hJK hJ

/-- **A combination of lifts at a free level.** Let the level `K` be free and let the summed
integrand `a ↦ ∑ x, L x (toHom (ω (a, h) (Φ x)) (v x a))` be right invariant under `K`. Then
`∑ x, L x ((lift (Φ x) (v x)) h)` is the plain sum of that integrand over representatives of the
classes `φ(H) \ G / K`, even when no single integrand is right invariant. -/
theorem sum_lift_apply_eq_finsum {M X : Type*} [AddCommGroup M] [Module ℚ M] [Module R M]
    (s : Finset X) (L : X → W' →ₗ[R] M) (Φ : X → S)
    (v : X → (coind φ σ).smoothVectors.toSubmodule) (h : G')
    (h_free : ∀ g, mackeySubgroup g K φ.range = ⊥)
    (hr : ∀ b ∈ K, ∀ a, ∑ x ∈ s, L x (k.toHom (k.ω (a * b, h) (Φ x)) ((v x).val.val (a * b))) =
      ∑ x ∈ s, L x (k.toHom (k.ω (a, h) (Φ x)) ((v x).val.val a))) :
    ∑ x ∈ s, L x ((k.lift hK (Φ x) (v x)).val.val h) =
      ∑ᶠ r : DoubleCoset.Quotient (φ.range : Set G) K,
        ∑ x ∈ s, L x (k.toHom (k.ω (r.out, h) (Φ x)) ((v x).val.val r.out)) := by
  have := hK.finite_doubleCoset
  have h_open (x : X) := k.isOpen_rightTranslationStabilizer_integrand (Φ x) (v x).property h
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (sum_classIntegral_eq_finsum h_free s
    (f := fun x a ↦ L x (k.toHom (k.ω (a, h) (Φ x)) ((v x).val.val a)))
    (fun x _ γ hγ a ↦ by simp only [k.integrand_mul_left (Φ x) (v x).val h hγ a])
    (fun x _ ↦ Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact
      (Subgroup.isOpen_mono (rightTranslationStabilizer_le_comp _ (L x)) (h_open x))
      hK.isCompact) hr (fun q ↦ q.out) DoubleCoset.out_eq')
  rw [lift_apply]
  exact map_classIntegral hK (L x).toAddMonoidHom
    (fun _ hγ a ↦ k.integrand_mul_left (Φ x) (v x).val h hγ a) (h_open x)

/-- **The lift is equivariant**: `lift (ω(a, b) Φ) (a · f) = b · lift Φ f`, by invariance of the
class integral under right translation by `a`. -/
theorem lift_equivariant (a : G) (b : G') (Φ : S) (f : (coind φ σ).smoothVectors.toSubmodule) :
    k.lift hK (k.ω (a, b) Φ) ((coind φ σ).smoothVectors.toRepresentation a f) =
      (coind φ' σ').smoothVectors.toRepresentation b (k.lift hK Φ f) := by
  refine Subtype.ext <| Subtype.ext <| funext fun h ↦ ?_
  simp only [lift_apply, Subrepresentation.coe_toRepresentation_apply, coe_coind_apply,
    ω_ω, Prod.mk_mul_mk]
  exact classIntegral_comp_mul_right hK (fun _ hγ g ↦ k.integrand_mul_left Φ f.val (h * b) hγ g)
    (k.isOpen_rightTranslationStabilizer_integrand Φ f.property (h * b)) a

end CoindKernel

end Representation
