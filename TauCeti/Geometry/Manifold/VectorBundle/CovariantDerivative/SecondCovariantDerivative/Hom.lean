/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Giada Franz, Otis Chodosh
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
public import TauCeti.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# The second covariant derivative as an induced Hom derivative

For a smooth section `σ`, the second covariant derivative `∇²σ` equals the covariant derivative
of `∇σ`, regarded as a section of `Hom(TM, V)` with the connection induced by `∇ᵀ` and `∇`. This
identification connects the tensor `∇²σ` with the product rule for a bundle map acting on a
field along a curve. The bundle `V` need not have finite rank or a norm.

The defining formula `∇²σ(u, Y) = ∇_u (∇_Y σ) - ∇_{∇ᵀ_u Y} σ` therefore holds at `x` for every
vector field `Y` that is differentiable at `x`, such as a member of a local frame
(`CovariantDerivative.secondCovariantDerivative_apply_of_mdifferentiableAt`).

Through this identification, the covariant derivative of `∇σ` is additive and homogeneous on
smooth sections (`CovariantDerivative.hom_covariantDerivative_add`,
`CovariantDerivative.hom_covariantDerivative_const_smul`), and its double commutator with
multiplication by smooth functions `f` and `g` is `(df ⊗ dg + dg ⊗ df) σ`
(`CovariantDerivative.hom_covariantDerivative_smul_smul_sub`).

Applied to the section `∇σ` of `Hom(TM, V)`, the identification gives `∇²(∇σ) = ∇³σ`, the
covariant derivative of `∇²σ` (`CovariantDerivative.secondCovariantDerivative_covariantDerivative`).

For a smooth homomorphism `A` from a finite-rank bundle `V'` to `V` and a smooth section `s` of
`V'`, the second covariant derivative of `A s` obeys the Leibniz rule
(`CovariantDerivative.secondCovariantDerivative_clm_apply`)

`∇²(A s)(u, v) = (∇²A)(u, v) s + (∇_v A)(∇_u s) + (∇_u A)(∇_v s) + A (∇²s(u, v))`,

where `∇²A` is the second covariant derivative for the induced connection on `Hom(V', V)`.

The evaluation formula for the induced Hom connection is
`CovariantDerivative.secondCovariantDerivative_hom_apply`. For a Codazzi tangent endomorphism,
the second covariant derivative is symmetric in its last two inputs
(`CovariantDerivative.secondCovariantDerivative_apply_comm_of_codazzi`).

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 4.
* The evaluation formula generalizes the endomorphism case in Giada Franz's formalization
  in ColdingMinicozziTheory at commit `2452523ae507`.
  https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/2452523ae507
* The Codazzi slot symmetry follows Otis Chodosh's Simons formalization in
  ColdingMinicozziTheory at commit `201b2155b739`.
  https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/201b2155b739
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  {σ : Π y : M, V y}

/-- The second covariant derivative of a smooth section is the covariant derivative of its first
covariant derivative, regarded as a section of `Hom(TM, V)` with the induced connection. -/
theorem secondCovariantDerivative_eq_hom_apply (hσ : CMDiff ∞ (T% σ))
    (x : M) (u v : TangentSpace I x) :
    cov.secondCovariantDerivative covT σ x u v = covT.hom cov (cov σ) x u v := by
  have hD := cov.contMDiff_covariantDerivative (n := ∞) (by simpa using hσ)
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  rw [secondCovariantDerivative_apply cov covT hσ x hY,
    hom_apply covT cov (hD.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)]

/-- The second covariant derivative of a smooth section, evaluated on a vector field `Y` that is
only assumed to be differentiable at the point: `∇²σ(u, Y) = ∇_u (∇_Y σ) - ∇_{∇ᵀ_u Y} σ`. For `Y`
smooth on all of `M` this is `CovariantDerivative.secondCovariantDerivative_apply`. -/
theorem secondCovariantDerivative_apply_of_mdifferentiableAt
    (hσ : CMDiff ∞ (T% σ)) {x : M} {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    cov.secondCovariantDerivative covT σ x u (Y x) =
      cov (fun y ↦ cov σ y (Y y)) x u - cov σ x (covT Y x u) := by
  rw [secondCovariantDerivative_eq_hom_apply cov covT hσ, hom_apply covT cov
    ((cov.contMDiff_covariantDerivative (n := ∞) (by simpa using hσ)).mdifferentiable (by simp) x)
    hY]

/-- The second covariant derivative of a smooth section, as a bilinear map, is the underlying
bilinear map of the induced Hom covariant derivative of its first covariant derivative. -/
theorem secondCovariantDerivative_eq_toLinearMap₁₂_hom (hσ : CMDiff ∞ (T% σ)) (x : M) :
    cov.secondCovariantDerivative covT σ x =
      ContinuousLinearMap.toLinearMap₁₂ (covT.hom cov (cov σ) x) :=
  LinearMap.ext₂ fun u v ↦ by
    rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
      secondCovariantDerivative_eq_hom_apply cov covT hσ x u v]

/-- The covariant derivative of `∇σ` for the induced connection on `Hom(TM, V)` is additive on
smooth sections. -/
theorem hom_covariantDerivative_add {τ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ))
    (hτ : CMDiff ∞ (T% τ)) (x : M) :
    covT.hom cov (cov (σ + τ)) x = covT.hom cov (cov σ) x + covT.hom cov (cov τ) x := by
  ext u v
  rw [add_apply, add_apply, ← secondCovariantDerivative_eq_hom_apply cov covT (hσ.add_section hτ),
    ← secondCovariantDerivative_eq_hom_apply cov covT hσ,
    ← secondCovariantDerivative_eq_hom_apply cov covT hτ,
    secondCovariantDerivative_add cov covT hσ hτ, LinearMap.add_apply, LinearMap.add_apply]

/-- The covariant derivative of `∇σ` for the induced connection on `Hom(TM, V)` commutes with
multiplication of a smooth section by a constant. -/
theorem hom_covariantDerivative_const_smul (c : ℝ) (hσ : CMDiff ∞ (T% σ)) (x : M) :
    covT.hom cov (cov (c • σ)) x = c • covT.hom cov (cov σ) x := by
  ext u v
  rw [smul_apply, smul_apply,
    ← secondCovariantDerivative_eq_hom_apply cov covT (hσ.const_smul_section (a := c)),
    ← secondCovariantDerivative_eq_hom_apply cov covT hσ,
    secondCovariantDerivative_const_smul, LinearMap.smul_apply, LinearMap.smul_apply]

/-- The double commutator of the covariant derivative of `∇σ`, for the induced connection on
`Hom(TM, V)`, with multiplication by smooth functions `f` and `g` is `(df ⊗ dg + dg ⊗ df) σ`. -/
theorem hom_covariantDerivative_smul_smul_sub {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hσ : CMDiff ∞ (T% σ)) (x : M) :
    covT.hom cov (cov (f • g • σ)) x - f x • covT.hom cov (cov (g • σ)) x -
        g x • covT.hom cov (cov (f • σ)) x + (f x * g x) • covT.hom cov (cov σ) x =
      (mvfderiv I f x).smulRight ((mvfderiv I g x).smulRight (σ x)) +
        (mvfderiv I g x).smulRight ((mvfderiv I f x).smulRight (σ x)) := by
  ext u v
  have h := secondCovariantDerivative_smul_smul_sub cov covT hf hg hσ x u v
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [← secondCovariantDerivative_eq_hom_apply cov covT (hf.smul_section (hg.smul_section hσ)),
    ← secondCovariantDerivative_eq_hom_apply cov covT (hg.smul_section hσ),
    ← secondCovariantDerivative_eq_hom_apply cov covT (hf.smul_section hσ),
    ← secondCovariantDerivative_eq_hom_apply cov covT hσ, h]
  module

section Third

variable [ContMDiffVectorBundle ∞ F V I] [ContMDiffCovariantDerivative covT ∞] {covT}

/-- The second covariant derivative of the section `∇σ` of `Hom(TM, V)` is the third covariant
derivative of `σ`: `∇²(∇σ)(u, w) = ∇³σ(u, w, ·)`, where `∇³σ` is the covariant derivative of the
section `∇²σ` of `Hom(TM, Hom(TM, V))`. -/
theorem secondCovariantDerivative_covariantDerivative (hσ : CMDiff ∞ (T% σ)) (x : M)
    (u w : TangentSpace I x) :
    (covT.hom cov).secondCovariantDerivative covT (cov σ) x u w =
      covT.hom (covT.hom cov) (covT.hom cov (cov σ)) x u w :=
  secondCovariantDerivative_eq_hom_apply (covT.hom cov) covT
    (cov.contMDiff_covariantDerivative (n := ∞) (by simpa using hσ)) x u w

/-- The second covariant derivative `∇²σ` of a smooth section, read as the covariant derivative of
`∇σ`, is a smooth section of `Hom(TM, Hom(TM, V))`. -/
theorem contMDiff_hom_covariantDerivative (hσ : CMDiff ∞ (T% σ)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] F)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x) x
        (covT.hom cov (cov σ) x)) :=
  contMDiff_hom covT cov (cov.contMDiff_covariantDerivative (n := ∞) (by simpa using hσ))

end Third

section Leibniz

variable
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)]
  [∀ x, TopologicalSpace (V' x)] [∀ x, IsTopologicalAddGroup (V' x)]
  [∀ x, ContinuousSMul ℝ (V' x)] [FiberBundle F' V'] [VectorBundle ℝ F' V']
  [ContMDiffVectorBundle ∞ F' V' I] [ContMDiffVectorBundle ∞ F V I]
  (cov' : _root_.CovariantDerivative I F' V') [ContMDiffCovariantDerivative cov' ∞]
  {A : Π x : M, V' x →L[ℝ] V x} {s : Π x : M, V' x}

/-- **Leibniz rule for the second covariant derivative of a homomorphism applied to a section.**
For a smooth homomorphism `A : V' → V` and a smooth section `s` of `V'`,
`∇²(A s)(u, v) = (∇²A)(u, v) s + (∇_v A)(∇_u s) + (∇_u A)(∇_v s) + A (∇²s(u, v))`, where `∇²A`
is the second covariant derivative for the induced connection on `Hom(V', V)`. -/
theorem secondCovariantDerivative_clm_apply
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F' →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F' →L[ℝ] F) (E := fun z ↦ V' z →L[ℝ] V z) y (A y)))
    (hs : CMDiff ∞ (T% s)) (x : M) (u v : TangentSpace I x) :
    cov.secondCovariantDerivative covT (fun y ↦ A y (s y)) x u v =
      (cov'.hom cov).secondCovariantDerivative covT A x u v (s x) +
        cov'.hom cov A x v (cov' s x u) + cov'.hom cov A x u (cov' s x v) +
          A x (cov'.secondCovariantDerivative covT s x u v) := by
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hAs : CMDiff ∞ (T% fun y ↦ A y (s y)) := hA.clm_bundle_apply hs
  -- The homomorphism `∇_Y A` and the section `∇_Y s` are smooth.
  have hB : ContMDiff I (I.prod 𝓘(ℝ, F' →L[ℝ] F)) ∞ (fun y ↦ TotalSpace.mk' (F' →L[ℝ] F)
      (E := fun z ↦ V' z →L[ℝ] V z) y (cov'.hom cov A y (Y y))) :=
    (contMDiff_hom cov' cov hA).clm_bundle_apply hY
  have hτ : CMDiff ∞ (T% fun y ↦ cov' s y (Y y)) := cov'.contMDiff_apply hY hs
  have hsum : (fun y ↦ cov (fun z ↦ A z (s z)) y (Y y)) =
      (fun y ↦ cov'.hom cov A y (Y y) (s y)) + fun y ↦ A y (cov' s y (Y y)) := by
    funext y
    exact covariantDerivative_clm_apply cov' cov (hA.mdifferentiable (by simp) y)
      (hs.mdifferentiable (by simp) y) (Y y)
  rw [secondCovariantDerivative_apply cov covT hAs x hY,
    secondCovariantDerivative_apply (cov'.hom cov) covT hA x hY,
    secondCovariantDerivative_apply cov' covT hs x hY, hsum,
    cov.isCovariantDerivativeOnUniv.add
      ((hB.clm_bundle_apply hs).mdifferentiable (by simp) x)
      ((hA.clm_bundle_apply hτ).mdifferentiable (by simp) x),
    add_apply, covariantDerivative_clm_apply cov' cov (hB.mdifferentiable (by simp) x)
      (hs.mdifferentiable (by simp) x),
    covariantDerivative_clm_apply cov' cov (hA.mdifferentiable (by simp) x)
      (hτ.mdifferentiable (by simp) x),
    covariantDerivative_clm_apply cov' cov (hA.mdifferentiable (by simp) x)
      (hs.mdifferentiable (by simp) x)]
  simp only [map_sub, sub_apply]
  abel

/-- The second covariant derivative of a homomorphism field evaluated on a smooth tangent
field and a section of the source bundle differentiable at the evaluation point. -/
theorem secondCovariantDerivative_hom_apply
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F' →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F' →L[ℝ] F) (E := fun z ↦ V' z →L[ℝ] V z) y (A y)))
    {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : CMDiff ∞ (T% Y)) (hs : MDiffAt (T% s) x) (u : TangentSpace I x) :
    ((cov'.hom cov).secondCovariantDerivative covT A x u (Y x)) (s x) =
      cov (fun y ↦ cov'.hom cov A y (Y y) (s y)) x u -
        cov'.hom cov A x (Y x) (cov' s x u) - cov'.hom cov A x (covT Y x u) (s x) := by
  have hB := ((cov'.hom cov).contMDiff_apply hY hA).mdifferentiable (by simp) x
  rw [secondCovariantDerivative_apply (cov'.hom cov) covT hA x hY, _root_.sub_apply,
    hom_apply cov' cov hB hs]

end Leibniz

/-- Differentiating the Codazzi identity for a tangent endomorphism field interchanges the last
two inputs of its second covariant derivative, without interchanging the two derivative slots.
The connection on the tangent bundle is arbitrary, but the same one must differentiate both the
derivative slot and the endomorphism. -/
theorem secondCovariantDerivative_apply_comm_of_codazzi
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {A : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (A y)))
    (hc : ∀ y u v, cov.hom cov A y u v = cov.hom cov A y v u)
    {x : M} (u v w : TangentSpace I x) :
    ((cov.hom cov).secondCovariantDerivative cov A x u v) w =
      ((cov.hom cov).secondCovariantDerivative cov A x u w) v := by
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have heq : (fun y ↦ cov.hom cov A y (V y) (W y)) =
      fun y ↦ cov.hom cov A y (W y) (V y) := funext fun y ↦ hc y _ _
  rw [cov.secondCovariantDerivative_hom_apply cov cov hA hV (hW.mdifferentiable (by simp) x),
    cov.secondCovariantDerivative_hom_apply cov cov hA hW (hV.mdifferentiable (by simp) x), heq,
    hc x (V x) (cov W x u), hc x (cov V x u) (W x)]
  abel

end CovariantDerivative
