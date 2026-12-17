/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.VectorField.Prod
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PoissonBracket
public import TauCeti.Geometry.Symplectic.Manifold.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Symplectic.Manifold.Opens

/-!
# Naturality, restrictions, and constant-form comparison for Hamiltonian vector fields

This file develops functoriality and comparison results for Hamiltonian vector fields and Poisson
brackets on symplectic manifolds:

* **Pullbacks and products.** If a smooth map `φ` carries a vector field `X` to a Hamiltonian
  vector field of `g`, then `X` is a Hamiltonian vector field of `g ∘ φ` for the pulled-back form
  (`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.mpullback`). On a product `M × M₂` with the
  product form, the product of Hamiltonian vector fields of `f` and `g` is a Hamiltonian vector
  field of `(x, y) ↦ f x + g y` (`TauCeti.SmoothTwoForm.IsHamiltonianVectorField.prod`).
* **Naturality under symplectic maps.** Pointwise, if a linear map `D : T_x M → T_y M₂` satisfies
  `σ₂_y(D u, D v) = σ_x(u, v)` and `dg_y ∘ D = df_x` where the flat maps are invertible, and
  `X_g(y)` lies in the range of `D`, then `D` carries `X_f(x)` to `X_g(y)`
  (`TauCeti.SmoothTwoForm.map_hamiltonianVectorField_of_eval₂_of_isInvertible`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.map_hamiltonianVectorField_of_eval₂`). Hence a smooth map
  `φ` pulling a nondegenerate form `σ₂` back to `σ` carries `X_{g ∘ φ}` to `X_g`, preserves
  Poisson brackets, and maps integral curves of `X_{g ∘ φ}` to integral curves of `X_g`, wherever
  `X_g` is tangent to `φ` (in particular wherever `dφ` is surjective).
* **Naturality in a symplectic chart.** Pointwise, a map `φ : M → V` into a vector space with a
  constant symplectic form `ω₀` that pulls `ω₀` back to a nondegenerate `σ` at `x` with surjective
  differential carries `X_{g ∘ φ}(x)` to `X_g(φ x)`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.mvfderiv_hamiltonianVectorField_comp`).
* **Restriction to open submanifolds.** Hamiltonian vector fields, Poisson brackets, and integral
  curves restrict cleanly to open submanifolds for any form
  (`TauCeti.SmoothTwoForm.hamiltonianVectorField_comp_subtype_val`,
  `TauCeti.SmoothTwoForm.poissonBracket_comp_subtype_val`,
  `IsMIntegralCurveOn.coe_of_hamiltonianVectorField_mpullback_subtype_val`).
* **Constant symplectic forms.** For a constant symplectic form on a finite-dimensional vector
  space, the manifold Hamiltonian vector field and Poisson bracket agree with those of the linear
  theory (`TauCeti.SymplecticForm.hamiltonianVectorField_constSmooth`,
  `TauCeti.SymplecticForm.poissonBracket_constSmooth`), and integral curves / complete flows on an
  open subset give solutions of Hamilton's equations in the linear theory
  (`TauCeti.SymplecticForm.hasDerivAt_coe_of_isMIntegralCurve`,
  `TauCeti.SymplecticForm.exists_forall_hasDerivAt_of_isCompleteVectorField`).

## Main declarations

* `TauCeti.SmoothTwoForm.IsHamiltonianVectorField.mpullback`,
  `TauCeti.SmoothTwoForm.IsHamiltonianVectorField.prod`: Hamiltonian vector fields under pullback
  along related fields and on products.
* `TauCeti.SmoothTwoForm.map_hamiltonianVectorField_of_eval₂_of_isInvertible`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.map_hamiltonianVectorField_of_eval₂`: pointwise linear
  naturality of Hamiltonian vectors.
* `TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_hamiltonianVectorField_comp`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.isMIntegralCurve_comp_hamiltonianVectorField`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.poissonBracket_comp` (and `_of_mem_range` variants):
  naturality under maps pulling one nondegenerate form back to another.
* `TauCeti.SmoothTwoForm.IsNondegenerate.mvfderiv_hamiltonianVectorField_comp`: pointwise
  naturality in a symplectic chart into a vector space.
* `TauCeti.SmoothTwoForm.hamiltonianVectorField_comp_subtype_val`,
  `TauCeti.SmoothTwoForm.poissonBracket_comp_subtype_val`,
  `IsMIntegralCurveOn.coe_of_hamiltonianVectorField_mpullback_subtype_val`: restriction to open
  submanifolds.
* `TauCeti.SymplecticForm.hamiltonianVectorField_constSmooth`,
  `TauCeti.SymplecticForm.poissonBracket_constSmooth`,
  `TauCeti.SymplecticForm.hasDerivAt_coe_of_isMIntegralCurve`,
  `TauCeti.SymplecticForm.exists_forall_hasDerivAt_of_isCompleteVectorField`: comparison with the
  vector-space theory for constant symplectic forms.

## References

* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 3.1 (Hamiltonian vector fields on symplectic manifolds).
* H. Hofer, E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994,
  Chapter 1.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {f : M → ℝ}

/-! ### Pullbacks and products -/

section PullbackProd

variable {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  {σ₂ : SmoothTwoForm I₂ M₂} {g : M₂ → ℝ} {X : (x : M) → TangentSpace I x}
  {Y : (y : M₂) → TangentSpace I₂ y}

/-- **Hamiltonian vector fields pull back along related fields.** Let `Y` be a Hamiltonian vector
field of `g` for `σ₂` and let a smooth map `φ` carry a vector field `X` to `Y`, that is
`dφ (X x) = Y (φ x)`. Then `X` is a Hamiltonian vector field of `g ∘ φ` for the pullback `φ^* σ₂`.
No nondegeneracy is needed. -/
theorem IsHamiltonianVectorField.mpullback (hY : σ₂.IsHamiltonianVectorField g Y) {φ : M → M₂}
    (hφ : ContMDiff I I₂ ∞ φ) (hg : ∀ x, MDifferentiableAt I₂ 𝓘(ℝ) g (φ x))
    (hXY : ∀ x, mfderiv I I₂ φ x (X x) = Y (φ x)) :
    IsHamiltonianVectorField (SmoothForm.mpullback φ hφ σ₂) (g ∘ φ) X :=
  isHamiltonianVectorField_iff.2 fun x v ↦ by
    rw [SmoothForm.eval₂_mpullback, hXY, isHamiltonianVectorField_iff.1 hY,
      mvfderiv_comp_apply x (hg x) ((hφ x).mdifferentiableAt (by simp))]

/-- **Hamiltonian vector fields of products.** If `X` is a Hamiltonian vector field of `f` for
`σ` on `M` and `Y` one of `g` for `σ₂` on `M₂`, then the product field `(X, Y)` is a Hamiltonian
vector field of `(x, y) ↦ f x + g y` for the product form `pr₁^* σ + pr₂^* σ₂` on `M × M₂`. -/
theorem IsHamiltonianVectorField.prod (hX : σ.IsHamiltonianVectorField f X)
    (hY : σ₂.IsHamiltonianVectorField g Y) (hf : MDifferentiable I 𝓘(ℝ) f)
    (hg : MDifferentiable I₂ 𝓘(ℝ) g) :
    (σ.prod σ₂).IsHamiltonianVectorField (fun p ↦ f p.1 + g p.2)
      (Manifold.prodVectorField X Y) :=
  isHamiltonianVectorField_iff.2 fun p v ↦ by
    have hf' : MDifferentiableAt (I.prod I₂) 𝓘(ℝ) (fun q : M × M₂ ↦ f q.1) p :=
      (hf p.1).comp p mdifferentiableAt_fst
    have hg' : MDifferentiableAt (I.prod I₂) 𝓘(ℝ) (fun q : M × M₂ ↦ g q.2) p :=
      (hg p.2).comp p mdifferentiableAt_snd
    rw [eval₂_prod, Manifold.tangentSpaceProdEquiv_prodVectorField,
      isHamiltonianVectorField_iff.1 hX, isHamiltonianVectorField_iff.1 hY,
      Manifold.tangentSpaceProdEquiv_apply, mvfderiv_fun_add hf' hg', add_apply, ← neg_add]
    exact congrArg Neg.neg (congrArg₂ (· + ·) (mvfderiv_comp_fst_apply f p v).symm
      (mvfderiv_comp_snd_apply g p v).symm)

end PullbackProd

/-! ### Naturality under symplectic maps -/

section Naturality

variable {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  {σ₂ : SmoothTwoForm I₂ M₂} {φ : M → M₂} {x : M}

/-- **Linear maps preserving forms carry Hamiltonian vectors.** Let `D` be a linear map from the
tangent space of `M` at `x` to the tangent space of `M₂` at `y` with
`σ₂_y(D u, D v) = σ_x(u, v)` and `dg_y ∘ D = df_x`, where the flat maps of `σ` at `x` and of `σ₂`
at `y` are invertible. If `X_g(y)` lies in the range of `D`, then `D` carries `X_f(x)` to
`X_g(y)`. -/
theorem map_hamiltonianVectorField_of_eval₂_of_isInvertible (hσ : (σ.flat x).IsInvertible)
    {y : M₂} (hσ₂ : (σ₂.flat y).IsInvertible) {D : TangentSpace I x →L[ℝ] TangentSpace I₂ y}
    {f : M → ℝ} {g : M₂ → ℝ} (hDg : σ₂.hamiltonianVectorField g y ∈ D.range)
    (hD : ∀ u v, SmoothBundleForm.eval₂ σ₂ y (D u) (D v) = SmoothBundleForm.eval₂ σ x u v)
    (hfg : ∀ u, mvfderiv I₂ g y (D u) = mvfderiv I f x u) :
    D (σ.hamiltonianVectorField f x) = σ₂.hamiltonianVectorField g y := by
  obtain ⟨v, hv⟩ := hDg
  rw [ContinuousLinearMap.coe_coe] at hv
  -- The tangent vector `v` lifting `X_g(y)` satisfies the Hamiltonian equation of `f`.
  have hvσ : σ.flat x v = -mvfderiv I f x := ContinuousLinearMap.ext fun w ↦ by
    rw [flat_apply, ← hD, hv, eval₂_hamiltonianVectorField_of_isInvertible hσ₂, hfg,
      neg_apply]
  rwa [← hσ.injective (hvσ.trans (flat_hamiltonianVectorField_of_isInvertible hσ _).symm)]

namespace IsNondegenerate

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂]

/-- **Linear maps preserving nondegenerate forms carry Hamiltonian vectors.** Let `D` be a
linear map from the tangent space of `M` at `x` to the tangent space of `M₂` at `y` with
`σ₂_y(D u, D v) = σ_x(u, v)` and `dg_y ∘ D = df_x`. If `X_g(y)` lies in the range of `D`, then
`D` carries `X_f(x)` to `X_g(y)`. -/
theorem map_hamiltonianVectorField_of_eval₂ (hσ : σ.IsNondegenerate) (hσ₂ : σ₂.IsNondegenerate)
    {y : M₂} {D : TangentSpace I x →L[ℝ] TangentSpace I₂ y} {f : M → ℝ} {g : M₂ → ℝ}
    (hDg : σ₂.hamiltonianVectorField g y ∈ D.range)
    (hD : ∀ u v, SmoothBundleForm.eval₂ σ₂ y (D u) (D v) = SmoothBundleForm.eval₂ σ x u v)
    (hfg : ∀ u, mvfderiv I₂ g y (D u) = mvfderiv I f x u) :
    D (σ.hamiltonianVectorField f x) = σ₂.hamiltonianVectorField g y :=
  map_hamiltonianVectorField_of_eval₂_of_isInvertible (hσ.isInvertible_flat x)
    (hσ₂.isInvertible_flat y) hDg hD hfg

variable (hσ : σ.IsNondegenerate) (hσ₂ : σ₂.IsNondegenerate) (hφ : ContMDiff I I₂ ∞ φ)
  (hφσ : SmoothForm.mpullback φ hφ σ₂ = σ)
include hσ hσ₂ hφσ

/-- **Hamiltonian vector fields tangent to a map are natural.** Let a smooth map `φ` pull a
nondegenerate form `σ₂` back to a nondegenerate form `σ`. If the Hamiltonian vector of `g` at `φ x`
is tangent to `φ`, that is in the range of the differential of `φ` at `x`, then this differential
carries the Hamiltonian vector of `g ∘ φ` at `x` to it. For the inclusion of a symplectic
submanifold, this computes the Hamiltonian vector fields of the restrictions of the ambient
functions whose Hamiltonian vector fields are tangent to the submanifold. -/
theorem mfderiv_hamiltonianVectorField_comp_of_mem_range {g : M₂ → ℝ}
    (hg : MDifferentiableAt I₂ 𝓘(ℝ) g (φ x))
    (hgx : σ₂.hamiltonianVectorField g (φ x) ∈ (mfderiv I I₂ φ x).range) :
    mfderiv I I₂ φ x (σ.hamiltonianVectorField (g ∘ φ) x) = σ₂.hamiltonianVectorField g (φ x) :=
  hσ.map_hamiltonianVectorField_of_eval₂ hσ₂ hgx
    (fun u v ↦ by rw [← hφσ, SmoothForm.eval₂_mpullback φ hφ])
    fun u ↦ (mvfderiv_comp_apply x hg ((hφ x).mdifferentiableAt (by simp)) u).symm

/-- **Hamiltonian vector fields are natural.** Let a smooth map `φ` pull a nondegenerate form `σ₂`
back to a nondegenerate form `σ`. At a point where the differential of `φ` is surjective, it carries
the Hamiltonian vector field of `g ∘ φ` to the Hamiltonian vector field of `g`. -/
theorem mfderiv_hamiltonianVectorField_comp (hx : Function.Surjective (mfderiv I I₂ φ x))
    {g : M₂ → ℝ} (hg : MDifferentiableAt I₂ 𝓘(ℝ) g (φ x)) :
    mfderiv I I₂ φ x (σ.hamiltonianVectorField (g ∘ φ) x) = σ₂.hamiltonianVectorField g (φ x) :=
  hσ.mfderiv_hamiltonianVectorField_comp_of_mem_range hσ₂ hφ hφσ hg (hx _)

/-- **Poisson brackets with a Hamiltonian tangent to a map are natural.** Let a smooth map `φ` pull
a nondegenerate form `σ₂` back to a nondegenerate form `σ`. If the Hamiltonian vector of `k` at
`φ x` is in the range of the differential of `φ` at `x`, then the Poisson bracket of `g ∘ φ` and
`k ∘ φ` at `x` is the Poisson bracket of `g` and `k` at `φ x`. No condition is imposed on `g`
beyond differentiability. -/
theorem poissonBracket_comp_of_mem_range {g k : M₂ → ℝ}
    (hg : MDifferentiableAt I₂ 𝓘(ℝ) g (φ x)) (hk : MDifferentiableAt I₂ 𝓘(ℝ) k (φ x))
    (hkx : σ₂.hamiltonianVectorField k (φ x) ∈ (mfderiv I I₂ φ x).range) :
    σ.poissonBracket (g ∘ φ) (k ∘ φ) x = σ₂.poissonBracket g k (φ x) := by
  rw [σ.poissonBracket_eq_neg_mvfderiv, σ₂.poissonBracket_eq_neg_mvfderiv,
    mvfderiv_comp_apply x hg ((hφ x).mdifferentiableAt (by simp)),
    hσ.mfderiv_hamiltonianVectorField_comp_of_mem_range hσ₂ hφ hφσ hk hkx]

/-- **Poisson brackets are natural.** Let a smooth map `φ` pull a nondegenerate form `σ₂` back to a
nondegenerate form `σ`. At a point where the differential of `φ` is surjective, the Poisson
bracket of `g ∘ φ` and `k ∘ φ` is the Poisson bracket of `g` and `k` at the image point. -/
theorem poissonBracket_comp (hx : Function.Surjective (mfderiv I I₂ φ x)) {g k : M₂ → ℝ}
    (hg : MDifferentiableAt I₂ 𝓘(ℝ) g (φ x)) (hk : MDifferentiableAt I₂ 𝓘(ℝ) k (φ x)) :
    σ.poissonBracket (g ∘ φ) (k ∘ φ) x = σ₂.poissonBracket g k (φ x) :=
  hσ.poissonBracket_comp_of_mem_range hσ₂ hφ hφσ hg hk (hx _)

/-- **Hamiltonian integral curves tangent to a map are natural.** Let a smooth map `φ` pull a
nondegenerate form `σ₂` back to a nondegenerate form `σ`. If `γ` is an integral curve of the
Hamiltonian vector field of `g ∘ φ`, and at every point `φ (γ t)` the function `g` is
differentiable with Hamiltonian vector in the range of the differential of `φ` at `γ t`, then
`φ ∘ γ` is an integral curve of the Hamiltonian vector field of `g`. -/
theorem isMIntegralCurve_comp_hamiltonianVectorField_of_mem_range {g : M₂ → ℝ} {γ : ℝ → M}
    (hgγ : ∀ t, σ₂.hamiltonianVectorField g (φ (γ t)) ∈ (mfderiv I I₂ φ (γ t)).range)
    (hg : ∀ t, MDifferentiableAt I₂ 𝓘(ℝ) g (φ (γ t)))
    (hγ : IsMIntegralCurve γ (σ.hamiltonianVectorField (g ∘ φ))) :
    IsMIntegralCurve (φ ∘ γ) (σ₂.hamiltonianVectorField g) := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn] at hγ ⊢
  exact hγ.map_of_mfderiv_eq (fun t _ ↦ (hφ (γ t)).mdifferentiableAt (by simp))
    fun t _ ↦ hσ.mfderiv_hamiltonianVectorField_comp_of_mem_range hσ₂ hφ hφσ (hg t) (hgγ t)

/-- **Hamiltonian integral curves are natural.** Let a smooth map `φ` pull a nondegenerate form
`σ₂` back to a nondegenerate form `σ`. If `γ` is an integral curve of the Hamiltonian vector field
of `g ∘ φ`, along which the differential of `φ` is surjective and `g` is differentiable at the
image points, then `φ ∘ γ` is an integral curve of the Hamiltonian vector field of `g`. -/
theorem isMIntegralCurve_comp_hamiltonianVectorField {g : M₂ → ℝ} {γ : ℝ → M}
    (hsurj : ∀ t, Function.Surjective (mfderiv I I₂ φ (γ t)))
    (hg : ∀ t, MDifferentiableAt I₂ 𝓘(ℝ) g (φ (γ t)))
    (hγ : IsMIntegralCurve γ (σ.hamiltonianVectorField (g ∘ φ))) :
    IsMIntegralCurve (φ ∘ γ) (σ₂.hamiltonianVectorField g) :=
  hσ.isMIntegralCurve_comp_hamiltonianVectorField_of_mem_range hσ₂ hφ hφσ (fun t ↦ hsurj t _) hg hγ

end IsNondegenerate

end Naturality

/-! ### Naturality in a symplectic chart -/

section Chart

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ω₀ : SymplecticForm V} {φ : M → V}
  {x : M}

namespace IsNondegenerate

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- **Hamiltonian vector fields in a symplectic chart.** Let `φ` be differentiable at `x`, with
surjective differential there, and pull the symplectic form `ω₀` back to the nondegenerate form
`σ` at `x`. For a function `g` differentiable at `φ x`, the differential of `φ` carries the
Hamiltonian vector field of `g ∘ φ` at `x` to the Hamiltonian vector field of `g` for `ω₀` at
`φ x`. This is a pointwise form of
`TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_hamiltonianVectorField_comp`, which asks for a
globally defined smooth map pulling one form back to the other. -/
theorem mvfderiv_hamiltonianVectorField_comp (hσ : σ.IsNondegenerate)
    (hφ : MDifferentiableAt I 𝓘(ℝ, V) φ x) (hsurj : Function.Surjective (mvfderiv I φ x))
    (hform : ∀ v w : TangentSpace I x, σ.eval₂ x v w = ω₀ (mvfderiv I φ x v) (mvfderiv I φ x w))
    {g : V → ℝ} (hg : DifferentiableAt ℝ g (φ x)) :
    mvfderiv I φ x (σ.hamiltonianVectorField (g ∘ φ) x) = ω₀.hamiltonianVectorField g (φ x) := by
  refine (ω₀.eq_hamiltonianVectorField_iff g (φ x) _).2 fun w ↦ ?_
  obtain ⟨v, rfl⟩ := hsurj w
  -- Both sides are `d(g ∘ φ)_x v`: the left one because `φ` pulls `ω₀` back to `σ`.
  rw [← hform, hσ.eval₂_hamiltonianVectorField, mvfderiv_comp_apply_of_differentiableAt hg hφ]

end IsNondegenerate

end Chart

/-! ### Restriction to open submanifolds -/

section Opens

/-- **Hamiltonian vector fields restrict to open submanifolds.** For an open set `U`, the
Hamiltonian vector field of the restriction of `f` to `U`, for the restriction of `σ` to `U`, is
the Hamiltonian vector field of `f`, read in the tangent space of `U`. No nondegeneracy or
differentiability is needed: both sides are computed from the same form and differential. -/
@[simp]
theorem hamiltonianVectorField_comp_subtype_val (σ : SmoothTwoForm I M)
    {U : TopologicalSpace.Opens M} (f : M → ℝ) (x : U) :
    SmoothTwoForm.hamiltonianVectorField
        (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ)
        (f ∘ Subtype.val) x =
      (Manifold.tangentSpaceOpenEquiv (I := I) x).symm (σ.hamiltonianVectorField f x) := by
  have hflat : SmoothTwoForm.flat
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ) x = σ.flat x := by
    ext v w
    rw [flat_apply, SmoothForm.eval₂_mpullback, Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe, Manifold.tangentSpaceOpenEquiv_apply,
      Manifold.tangentSpaceOpenEquiv_apply]
    exact (flat_apply σ x v w).symm
  rw [hamiltonianVectorField_def, hamiltonianVectorField_def, hflat,
    Manifold.mvfderiv_comp_subtype_val, Manifold.tangentSpaceOpenEquiv_symm_apply]
  -- The tangent spaces at `x` in `U` and at `(x : M)` in `M` are both the model space `E`.
  exact (rfl)

/-- **Poisson brackets restrict to open submanifolds.** For an open set `U`, the Poisson bracket
of the restrictions of `f` and `g` to `U`, for the restriction of `σ` to `U`, is the restriction of
their Poisson bracket. -/
@[simp]
theorem poissonBracket_comp_subtype_val (σ : SmoothTwoForm I M)
    {U : TopologicalSpace.Opens M} (f g : M → ℝ) (x : U) :
    SmoothTwoForm.poissonBracket
        (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ)
        (f ∘ Subtype.val) (g ∘ Subtype.val) x = σ.poissonBracket f g x := by
  rw [poissonBracket_def, poissonBracket_def, hamiltonianVectorField_comp_subtype_val,
    hamiltonianVectorField_comp_subtype_val, SmoothForm.eval₂_mpullback,
    Manifold.mfderiv_subtype_val]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

/-- **Integral curves of restricted Hamiltonian vector fields.** For an open set `U`, an integral
curve in `U` of the Hamiltonian vector field of the restriction of `f` to `U`, for the restriction
of `σ` to `U`, is, read in `M`, an integral curve of the Hamiltonian vector field of `f`. -/
theorem _root_.IsMIntegralCurveOn.coe_of_hamiltonianVectorField_mpullback_subtype_val
    {U : TopologicalSpace.Opens M} {γ : ℝ → U} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (SmoothTwoForm.hamiltonianVectorField
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ) (f ∘ Subtype.val)) s) :
    IsMIntegralCurveOn (fun t ↦ (γ t : M)) (σ.hamiltonianVectorField f) s :=
  hγ.map_of_mfderiv_eq (fun _ _ ↦ contMDiff_subtypeVal.mdifferentiableAt one_ne_zero) fun _ _ ↦ by
    rw [Manifold.mfderiv_subtype_val_apply, hamiltonianVectorField_comp_subtype_val,
      Manifold.tangentSpaceOpenEquiv_symm_apply]

end Opens

end SmoothTwoForm

/-! ### Constant symplectic forms on vector spaces -/

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- For a constant symplectic form on a vector space, the Hamiltonian vector field of the
manifold theory is that of the linear theory. -/
theorem hamiltonianVectorField_constSmooth (omegaForm : SymplecticForm V) (f : V → ℝ) :
    omegaForm.constSmooth.hamiltonianVectorField f = omegaForm.hamiltonianVectorField f := by
  refine ((isNondegenerate_constSmooth omegaForm).isHamiltonianVectorField_iff_eq.1
    (SmoothTwoForm.isHamiltonianVectorField_iff.2 fun x v ↦ ?_)).symm
  -- The tangent spaces of the model space are `V` itself, through the identity map
  -- `NormedSpace.fromTangentSpace`.
  refine (fromTangentSpace_constSmooth_apply omegaForm x _ v).trans ?_
  rw [TauCeti.mvfderiv_eq_fderiv_apply]
  exact omegaForm.apply_hamiltonianVectorField f x _

/-- For a constant symplectic form on a vector space, the Poisson bracket of the manifold theory
is that of the linear theory. -/
theorem poissonBracket_constSmooth (omegaForm : SymplecticForm V) (f g : V → ℝ) :
    omegaForm.constSmooth.poissonBracket f g = omegaForm.poissonBracket f g := by
  funext x
  rw [SmoothTwoForm.poissonBracket_def, hamiltonianVectorField_constSmooth,
    hamiltonianVectorField_constSmooth, poissonBracket_def]
  -- The tangent spaces of the model space are `V` itself, through the identity map
  -- `NormedSpace.fromTangentSpace`.
  exact fromTangentSpace_constSmooth_apply omegaForm x _ _

/-- **Integral curves on an open subset solve Hamilton's equations.** For a constant symplectic
form `ω` on `V` and an open set `U ⊆ V`, a global integral curve in `U` of the Hamiltonian vector
field of `f ∘ val` for the restriction of `ω` to `U` is, read in `V`, a solution of Hamilton's
equations `x' = X_f(x)` of the linear theory. -/
theorem hasDerivAt_coe_of_isMIntegralCurve (omegaForm : SymplecticForm V)
    {U : TopologicalSpace.Opens V} {f : V → ℝ} {γ : ℝ → U}
    (hγ : IsMIntegralCurve γ (SmoothTwoForm.hamiltonianVectorField
      (SmoothForm.mpullback (Subtype.val : U → V) contMDiff_subtypeVal omegaForm.constSmooth)
      (f ∘ Subtype.val))) (t : ℝ) :
    HasDerivAt (fun s ↦ (γ s : V)) (omegaForm.hamiltonianVectorField f (γ t)) t := by
  -- The inclusion of `U` carries the restricted Hamiltonian vector field to that of `f`.
  have h := (hγ.isMIntegralCurveOn Set.univ).coe_of_hamiltonianVectorField_mpullback_subtype_val
  have h' := (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.1 h t (Set.mem_univ t)).hasDerivAt
    Filter.univ_mem
  simpa [Function.comp_def, hamiltonianVectorField_constSmooth] using h'

/-- **Complete Hamiltonian flows on an open subset give global motions.** For a constant symplectic
form `ω` on `V`, an open set `U ⊆ V` and a function `f` that is `C²` on `U`, if the Hamiltonian
vector field of `f ∘ val` for the restriction of `ω` to `U` is complete, then through every
`x ∈ U` passes a solution `γ : ℝ → V` of Hamilton's equations `γ' = X_f(γ)` of the linear theory,
defined and staying in `U` at all times. -/
theorem exists_forall_hasDerivAt_of_isCompleteVectorField (omegaForm : SymplecticForm V)
    {U : TopologicalSpace.Opens V} {f : V → ℝ}
    (hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) 2 (f ∘ (Subtype.val : U → V)))
    (hcomplete : IsCompleteVectorField (SmoothTwoForm.hamiltonianVectorField
      (SmoothForm.mpullback (Subtype.val : U → V) contMDiff_subtypeVal omegaForm.constSmooth)
      (f ∘ Subtype.val))) {x : V} (hx : x ∈ U) :
    ∃ γ : ℝ → V, γ 0 = x ∧
      ∀ t, γ t ∈ U ∧ HasDerivAt γ (omegaForm.hamiltonianVectorField f (γ t)) t := by
  -- The restricted Hamiltonian vector field is `C¹`, so it has a global integral curve through `x`.
  obtain ⟨γ, hγ₀, hγ⟩ := hcomplete.exists_isMIntegralCurve
    (((isNondegenerate_constSmooth omegaForm).mpullback_subtype_val U
      ).contMDiff_hamiltonianVectorField (n := 1) (by simp) (by norm_num [hf])) ⟨x, hx⟩
  exact ⟨fun s ↦ γ s, by simp [hγ₀], fun t ↦
    ⟨(γ t).property, omegaForm.hasDerivAt_coe_of_isMIntegralCurve hγ t⟩⟩

end SymplecticForm

end TauCeti
