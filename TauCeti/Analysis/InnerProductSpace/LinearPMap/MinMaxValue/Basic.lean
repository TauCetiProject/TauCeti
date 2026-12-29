/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.InnerProductSpace.SesquilinearForm.MinMax
import TauCeti.Analysis.Normed.Operator.LinearPMap.GraphSpace

/-!
# The min-max values of a partial linear map

The **min-max values** of a partial linear map `A` on an inner product space `E` over `ℝ` or `ℂ` are
those of the form `⟪A x, y⟫` on its domain (`LinearPMap.minMaxValue`):

`μ_n(A) = ⨆ φ : Fin n → E, ⨅ ψ, re ⟪A ψ, ψ⟫`,

where `ψ` runs over the unit vectors of the domain orthogonal to `φ 0, …, φ (n - 1)`. For a
self-adjoint operator on a complex Hilbert space which is bounded below, the min-max values less
than the infimum of the essential spectrum enumerate the eigenvalues there, in increasing order and
with multiplicity. If there are only finitely many of these, the remaining min-max values are equal
to that infimum.

This file proves the properties which only use the quadratic form.

* The min-max values increase with `n` (`LinearPMap.monotone_minMaxValue`) and with the operator
  (`LinearPMap.minMaxValue_le_minMaxValue`), and are at least every lower bound of the operator
  (`LinearPMap.le_minMaxValue`).
* **The variational count.** For a symmetric `A` and a real `c`, `μ_n(A) < c` exactly when the
  domain has a subspace of dimension `n + 1` on whose nonzero vectors `re ⟪A x, x⟫ < c ‖x‖²`
  (`LinearPMap.IsFormalAdjoint.minMaxValue_lt_iff`).
* **Cores.** The min-max values of `A` can be computed on any core of `A`
  (`LinearPMap.HasCore.minMaxValue_domRestrict`), and `A` and its closure have the same ones
  (`LinearPMap.minMaxValue_closure`).

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Graduate Studies in Mathematics 99,
  AMS (2009), §4.3, Theorem 4.10 and Corollary 4.11.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  Academic Press (1978), §XIII.1.
-/

public section

open Module RCLike
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

namespace LinearPMap

/-! ### Definition, monotonicity and lower bounds -/

/-- The `n`-th **min-max value** of a partial linear map `A` on `E`: that of the form `⟪A x, y⟫` on
the domain of `A`. It is the supremum over all families `φ` of `n` vectors of `E` of the infimum of
`re ⟪A ψ, ψ⟫` over the unit vectors `ψ` of the domain orthogonal to `φ`
(`LinearPMap.minMaxValue_def`). -/
noncomputable def minMaxValue (A : E →ₗ.[𝕜] E) (n : ℕ) : EReal :=
  LinearMap.minMaxValue (((innerₛₗ 𝕜).comp A.toFun).compl₂ A.domain.subtype) n

variable {A A' : E →ₗ.[𝕜] E}

/-- The min-max values of a partial linear map are those of its form `⟪A x, y⟫`. -/
theorem minMaxValue_eq_minMaxValue_form (A : E →ₗ.[𝕜] E) (n : ℕ) :
    A.minMaxValue n =
      LinearMap.minMaxValue (((innerₛₗ 𝕜).comp A.toFun).compl₂ A.domain.subtype) n :=
  (rfl)

/-- The min-max value of a partial linear map as a supremum of infima. -/
theorem minMaxValue_def (A : E →ₗ.[𝕜] E) (n : ℕ) :
    A.minMaxValue n =
      ⨆ φ : Fin n → E, ⨅ (ψ : A.domain) (_ : ‖(ψ : E)‖ = 1) (_ : ∀ i, ⟪φ i, (ψ : E)⟫_𝕜 = 0),
        ((re ⟪A ψ, (ψ : E)⟫_𝕜 : ℝ) : EReal) :=
  LinearMap.minMaxValue_def _ n

/-- The min-max values increase with the index. -/
theorem monotone_minMaxValue (A : E →ₗ.[𝕜] E) : Monotone A.minMaxValue :=
  LinearMap.monotone_minMaxValue _

/-- **The min-max values increase with the operator.** If the domain of `A'` is contained in the
domain of `A` and `re ⟪A x, x⟫ ≤ re ⟪A' x, x⟫` there, then every min-max value of `A` is at most
that of `A'`. -/
theorem minMaxValue_le_minMaxValue (hD : A'.domain ≤ A.domain)
    (h : ∀ x : A'.domain, re ⟪A (Submodule.inclusion hD x), (x : E)⟫_𝕜 ≤ re ⟪A' x, (x : E)⟫_𝕜)
    (n : ℕ) : A.minMaxValue n ≤ A'.minMaxValue n :=
  LinearMap.minMaxValue_le_minMaxValue hD h n

/-- **The min-max values inherit lower bounds.** If `γ ‖x‖² ≤ re ⟪A x, x⟫` on the domain, then every
min-max value of `A` is at least `γ`. -/
theorem le_minMaxValue {γ : ℝ}
    (hγ : ∀ x : A.domain, γ * ‖(x : E)‖ ^ 2 ≤ re ⟪A x, (x : E)⟫_𝕜) (n : ℕ) :
    (γ : EReal) ≤ A.minMaxValue n :=
  LinearMap.le_minMaxValue hγ n

/-- **The variational count.** The `n`-th min-max value of a symmetric partial linear map `A` is
less than a real number `c` exactly when `re ⟪A x, x⟫ < c ‖x‖²` on the nonzero vectors of some
subspace of the domain of dimension `n + 1`. -/
theorem IsFormalAdjoint.minMaxValue_lt_iff (hA : A.IsFormalAdjoint A) {n : ℕ} {c : ℝ} :
    A.minMaxValue n < c ↔ ∃ L : Submodule 𝕜 A.domain, finrank 𝕜 L = n + 1 ∧
      ∀ x ∈ L, x ≠ 0 → re ⟪A x, (x : E)⟫_𝕜 < c * ‖(x : E)‖ ^ 2 :=
  -- The form of `A` is represented by the vector `A x` at every `x` of the domain.
  LinearMap.minMaxValue_lt_iff (fun x y ↦ (hA x y).trans (inner_conj_symm (x : E) (A y)).symm)
    fun x ↦ ⟨A x, fun _ ↦ rfl⟩

/-! ### Cores -/

/-- **The min-max values can be computed on a core.** If `S` is a core of a partial linear map `A`,
then the restriction of `A` to `S` has the same min-max values as `A`. -/
theorem HasCore.minMaxValue_domRestrict {S : Submodule 𝕜 E} (hS : A.HasCore S) (n : ℕ) :
    (A.domRestrict S).minMaxValue n = A.minMaxValue n := by
  have hle : (A.domRestrict S).domain ≤ A.domain := domRestrict_le.1
  -- The domain of the restriction is dense in the graph space of `A`.
  have hj : DenseRange fun x : (A.domRestrict S).domain ↦
      A.toGraphSpace (Submodule.inclusion hle x) := by
    refine Dense.mono ?_ hS.denseRange_toGraphSpace
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, x.property, hS.le_domain x.property⟩, rfl⟩
  exact LinearMap.minMaxValue_eq_of_denseRange hle
    (fun x ↦ congrArg (fun y ↦ re ⟪y, (x : E)⟫_𝕜) (apply_comp_inclusion domRestrict_le x))
    (j := A.toGraphSpace.toLinearMap) hj (p := A.graphFst) (fun x ↦ A.graphFst_toGraphSpace x)
    (Q := fun z ↦ re ⟪A.graphSnd z, A.graphFst z⟫_𝕜)
    (RCLike.continuous_re.comp (A.graphSnd.continuous.inner A.graphFst.continuous))
    (fun x ↦ congrArg₂ (fun y z ↦ re ⟪y, z⟫_𝕜) (A.graphSnd_toGraphSpace x)
      (A.graphFst_toGraphSpace x)) n

/-- A partial linear map and its closure have the same min-max values. -/
@[simp]
theorem minMaxValue_closure (A : E →ₗ.[𝕜] E) (n : ℕ) :
    A.closure.minMaxValue n = A.minMaxValue n := by
  refine le_antisymm (minMaxValue_le_minMaxValue A.le_closure.1
    (fun x ↦ by rw [apply_comp_inclusion A.le_closure x]) n) ?_
  -- The restriction of the closure to the core `A.domain` has the values of `A`.
  rw [← (closureHasCore A).minMaxValue_domRestrict n]
  refine minMaxValue_le_minMaxValue inf_le_left (fun x ↦ ?_) n
  rw [apply_comp_inclusion A.le_closure, apply_comp_inclusion domRestrict_le x]
  exact le_rfl

end LinearPMap
