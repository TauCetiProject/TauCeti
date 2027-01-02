/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
public import TauCeti.Analysis.Calculus.Superform.Basic
public import TauCeti.Analysis.Distribution.TestFunction.Bidegree
public import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.RightComm

/-!
# Supercurrents

Let `Ω` be an open subset of a real vector space `E` of dimension `r`. A *test superform* of degree
`m` on `Ω` is a smooth superform with compact support in `Ω`, that is a test function
`η ∈ 𝓓(Ω, (E × E) [⋀^Fin m]→L[ℝ] F)`. A *supercurrent* on `Ω` is a continuous linear functional
`T : 𝓓(Ω, (E × E) [⋀^Fin m]→L[ℝ] F) →L[ℝ] G` on test superforms. Its degree is `2r - m`, and it has
*bidegree `(p, q)`* if it vanishes on the test superforms of every bidegree other than
`(r - p, r - q)`. So for `p + a = r`, `q + b = r` and `a + b = m` the supercurrents of bidegree
`(p, q)` are the continuous linear functionals on the test superforms of bidegree `(a, b)`
(`TauCeti.supercurrentBidegreeEquiv`), which is the usual definition. If there are no such `a` and
`b`, only `0` has bidegree `(p, q)`. In the literature `F = G = ℝ`.

The operators `d'` and `d''` on supercurrents and the wedge product with a smooth superform `α` are
defined by duality,

`(dT)(η) = (-1) ^ (deg T + 1) T(dη)` and `(α ∧ T)(η) = (-1) ^ (deg α * deg T) T(α ∧ η)`.

With these signs they extend the operations on superforms. Since `deg T = 2r - m` has the parity of
`m`, the signs depend only on the degree `m` of the test superforms on which `T` acts, and not on
the dimension of `E`. As for superforms, the operators `d'` and `d''` are the cases of the two
projections `P : E × E → E` of an operator defined for every linear map `P : E × E → E`.

If `α` has degree `k` and `T` acts on test superforms of degree `m`, then `α ∧ T` acts on those of
degree `l` with `k + l = m`. The degree `l` is given together with a proof of this equation, so that
supercurrents whose degrees are equal only propositionally can be added and compared.

## Main definitions

* `ContinuousLinearMap.supercurrentDerivAlong`: the derivative of supercurrents along a linear map
  `E × E → E`, and its special cases `ContinuousLinearMap.supercurrentDerivFst` and
  `ContinuousLinearMap.supercurrentDerivSnd`, the operators `d'` and `d''`.
* `ContinuousLinearMap.supercurrentWedge`: the wedge product `α ∧ T` of a superform `α` that is
  smooth on `Ω` with a supercurrent `T` on `Ω`.
* `TauCeti.supercurrentBidegree`: the submodule of the supercurrents of bidegree `(p, q)`.
* `TauCeti.supercurrentBidegreeEquiv`: for `p + a = r`, `q + b = r` and `a + b = m`, the
  supercurrents of bidegree `(p, q)` on test superforms of degree `m` are the continuous linear
  functionals on the test superforms of bidegree `(a, b)`, as topological vector spaces.

## Main results

* `ContinuousLinearMap.supercurrentDerivAlong_comp_monoCLM`,
  `ContinuousLinearMap.supercurrentWedge_comp_monoCLM`,
  `TauCeti.comp_monoCLM_mem_supercurrentBidegree`: the derivatives, the product with a superform and
  the bidegree are compatible with the restriction to an open subset.
* `ContinuousLinearMap.supercurrentDerivFst_supercurrentDerivFst`,
  `ContinuousLinearMap.supercurrentDerivSnd_supercurrentDerivSnd`,
  `ContinuousLinearMap.supercurrentDerivFst_supercurrentDerivSnd`: `d'` and `d''` square to zero and
  anticommute.
* `ContinuousLinearMap.supercurrentDerivAlong_supercurrentWedge`: the Leibniz rule
  `d(α ∧ T) = dα ∧ T + (-1) ^ (deg α) α ∧ dT`.
* `ContinuousLinearMap.supercurrentWedge_supercurrentWedge`: `α ∧ (β ∧ T) = (α ∧ β) ∧ T`.
* `TauCeti.comp_mem_supercurrentBidegree`: precomposition with a map of test superforms that raises
  bidegrees by `(u, v)` raises the bidegrees of supercurrents by `(u, v)`.
* `ContinuousLinearMap.supercurrentDerivFst_mem_supercurrentBidegree`,
  `ContinuousLinearMap.supercurrentDerivSnd_mem_supercurrentBidegree`,
  `ContinuousLinearMap.supercurrentWedge_mem_supercurrentBidegree`: `d'` has bidegree `(1, 0)`,
  `d''` has bidegree `(0, 1)`, and bidegrees add under wedge products.

## References

* A. Lagerberg, *Super currents and tropical geometry*, Math. Z. 270 (2012), §1.
* W. Gubler, K. Künnemann, *A tropical approach to nonarchimedean Arakelov geometry*, Algebra
  Number Theory 11 (2017), Definition 3.2.
* A. Mihatsch, *δ-forms on Lubin–Tate space*, arXiv:2112.10018, Definition 2.29.
-/

public section

noncomputable section

open ContinuousAlternatingMap Module TestFunction TopologicalSpace
open scoped ContDiff Distributions

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousConstSMul ℝ G] {Ω Ω' : Opens E} {l m p q : ℕ}

/-! ### The derivatives -/

namespace ContinuousLinearMap

/-- **The derivative of a supercurrent** along a linear map `P : E × E → E`, for instance one of the
operators `d'` and `d''`. For a supercurrent `T` on test superforms of degree `l + 1` it is
`(D_P T)(η) = (-1) ^ l T(D_P η)`. The sign is `(-1) ^ (deg T + 1)`, since the degree of `T` has the
parity of `l + 1` (`ContinuousLinearMap.supercurrentDerivAlong_apply_of_add_eq`). -/
def supercurrentDerivAlong (P : E × E →L[ℝ] E) :
    (𝓓(Ω, (E × E) [⋀^Fin (l + 1)]→L[ℝ] F) →L[ℝ] G) →L[ℝ]
      𝓓(Ω, (E × E) [⋀^Fin l]→L[ℝ] F) →L[ℝ] G :=
  (-1 : ℝ) ^ l • (TestFunction.extDerivAlongCLM P).precomp G

/-- The derivative of a supercurrent along `P` is, up to sign, the composite with the derivative of
test superforms along `P`. -/
theorem supercurrentDerivAlong_def (P : E × E →L[ℝ] E)
    (T : 𝓓(Ω, (E × E) [⋀^Fin (l + 1)]→L[ℝ] F) →L[ℝ] G) :
    P.supercurrentDerivAlong T = (-1 : ℝ) ^ l • (T ∘L TestFunction.extDerivAlongCLM P) :=
  (rfl)

@[simp]
theorem supercurrentDerivAlong_apply (P : E × E →L[ℝ] E)
    (T : 𝓓(Ω, (E × E) [⋀^Fin (l + 1)]→L[ℝ] F) →L[ℝ] G) (η : 𝓓(Ω, (E × E) [⋀^Fin l]→L[ℝ] F)) :
    P.supercurrentDerivAlong T η = (-1 : ℝ) ^ l • T (TestFunction.extDerivAlongCLM P η) := by
  simp [supercurrentDerivAlong_def]

/-- **The sign of the derivative of a supercurrent.** If `T` acts on test superforms of degree
`l + 1` on a space of dimension `r`, then its degree is the number `k` with `k + (l + 1) = 2r`, and
`(D_P T)(η) = (-1) ^ (k + 1) T(D_P η)`. -/
theorem supercurrentDerivAlong_apply_of_add_eq (P : E × E →L[ℝ] E) {k : ℕ}
    (h : k + (l + 1) = 2 * finrank ℝ E) (T : 𝓓(Ω, (E × E) [⋀^Fin (l + 1)]→L[ℝ] F) →L[ℝ] G)
    (η : 𝓓(Ω, (E × E) [⋀^Fin l]→L[ℝ] F)) :
    P.supercurrentDerivAlong T η = (-1 : ℝ) ^ (k + 1) • T (TestFunction.extDerivAlongCLM P η) := by
  rw [supercurrentDerivAlong_apply, neg_one_pow_congr (show Even l ↔ Even (k + 1) by grind)]

/-- The derivative of supercurrents along a linear map squares to zero. -/
@[simp]
theorem supercurrentDerivAlong_supercurrentDerivAlong_self (P : E × E →L[ℝ] E)
    (T : 𝓓(Ω, (E × E) [⋀^Fin (l + 2)]→L[ℝ] F) →L[ℝ] G) :
    P.supercurrentDerivAlong (P.supercurrentDerivAlong T) = 0 := by
  ext η
  simp

/-- The derivative of supercurrents along a linear map squares to zero, as an identity of continuous
linear maps. -/
@[simp]
theorem supercurrentDerivAlong_comp_supercurrentDerivAlong_self (P : E × E →L[ℝ] E) :
    (P.supercurrentDerivAlong ∘L P.supercurrentDerivAlong :
      (𝓓(Ω, (E × E) [⋀^Fin (l + 2)]→L[ℝ] F) →L[ℝ] G) →L[ℝ]
        𝓓(Ω, (E × E) [⋀^Fin l]→L[ℝ] F) →L[ℝ] G) = 0 := by
  ext T : 1
  exact supercurrentDerivAlong_supercurrentDerivAlong_self P T

/-- The derivatives of supercurrents along two linear maps anticommute. -/
theorem supercurrentDerivAlong_anticomm (P Q : E × E →L[ℝ] E)
    (T : 𝓓(Ω, (E × E) [⋀^Fin (l + 2)]→L[ℝ] F) →L[ℝ] G) :
    P.supercurrentDerivAlong (Q.supercurrentDerivAlong T) =
      -Q.supercurrentDerivAlong (P.supercurrentDerivAlong T) := by
  ext η
  simp [TestFunction.extDerivAlongCLM_anticomm Q P η]

/-- The derivative of a supercurrent commutes with the restriction to an open subset. -/
theorem supercurrentDerivAlong_comp_monoCLM (P : E × E →L[ℝ] E)
    (T : 𝓓(Ω, (E × E) [⋀^Fin (l + 1)]→L[ℝ] F) →L[ℝ] G) :
    P.supercurrentDerivAlong
        (T ∘L (monoCLM ℝ : 𝓓(Ω', (E × E) [⋀^Fin (l + 1)]→L[ℝ] F) →L[ℝ] _)) =
      P.supercurrentDerivAlong T ∘L monoCLM ℝ := by
  ext η
  simp

/-- The operator `d'` on supercurrents, `(d'T)(η) = (-1) ^ (deg T + 1) T(d'η)`. -/
abbrev supercurrentDerivFst (T : 𝓓(Ω, (E × E) [⋀^Fin (l + 1)]→L[ℝ] F) →L[ℝ] G) :
    𝓓(Ω, (E × E) [⋀^Fin l]→L[ℝ] F) →L[ℝ] G :=
  (fst ℝ E E).supercurrentDerivAlong T

/-- The operator `d''` on supercurrents, `(d''T)(η) = (-1) ^ (deg T + 1) T(d''η)`. -/
abbrev supercurrentDerivSnd (T : 𝓓(Ω, (E × E) [⋀^Fin (l + 1)]→L[ℝ] F) →L[ℝ] G) :
    𝓓(Ω, (E × E) [⋀^Fin l]→L[ℝ] F) →L[ℝ] G :=
  (snd ℝ E E).supercurrentDerivAlong T

/-- `d' ∘ d' = 0` on supercurrents. -/
theorem supercurrentDerivFst_supercurrentDerivFst
    (T : 𝓓(Ω, (E × E) [⋀^Fin (l + 2)]→L[ℝ] F) →L[ℝ] G) :
    supercurrentDerivFst (supercurrentDerivFst T) = 0 :=
  supercurrentDerivAlong_supercurrentDerivAlong_self _ T

/-- `d'' ∘ d'' = 0` on supercurrents. -/
theorem supercurrentDerivSnd_supercurrentDerivSnd
    (T : 𝓓(Ω, (E × E) [⋀^Fin (l + 2)]→L[ℝ] F) →L[ℝ] G) :
    supercurrentDerivSnd (supercurrentDerivSnd T) = 0 :=
  supercurrentDerivAlong_supercurrentDerivAlong_self _ T

/-- `d' ∘ d'' = -d'' ∘ d'` on supercurrents. -/
theorem supercurrentDerivFst_supercurrentDerivSnd
    (T : 𝓓(Ω, (E × E) [⋀^Fin (l + 2)]→L[ℝ] F) →L[ℝ] G) :
    supercurrentDerivFst (supercurrentDerivSnd T) =
      -supercurrentDerivSnd (supercurrentDerivFst T) :=
  supercurrentDerivAlong_anticomm _ _ T

/-! ### The wedge product with a superform -/

section Wedge

variable {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  {k : ℕ} {α β : E → (E × E) [⋀^Fin k]→L[ℝ] F₁}

/-- **The wedge product `α ∧ T`** of a superform `α` of degree `k`, smooth on `Ω`, with a
supercurrent `T` on `Ω`, along a bilinear pairing `μ` of the coefficients. If `T` acts on test
superforms of degree `m`, then `α ∧ T` acts on those of degree `l` with `k + l = m` by
`(α ∧ T)(η) = (-1) ^ (k * m) T(α ∧ η)`. The sign is `(-1) ^ (deg α * deg T)`, since the degree of
`T` has the parity of `m`. -/
def supercurrentWedge (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (h : k + l = m) (hα : ContDiffOn ℝ ∞ α Ω) :
    (𝓓(Ω, (E × E) [⋀^Fin m]→L[ℝ] F₃) →L[ℝ] G) →L[ℝ]
      𝓓(Ω, (E × E) [⋀^Fin l]→L[ℝ] F₂) →L[ℝ] G :=
  (-1 : ℝ) ^ (k * m) • (pairedWedgeLeftCLM μ h hα).precomp G

/-- The product `α ∧ T` is, up to sign, the composite of `T` with the product `α ∧ ·` of test
superforms. -/
theorem supercurrentWedge_def (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (h : k + l = m)
    (hα : ContDiffOn ℝ ∞ α Ω) (T : 𝓓(Ω, (E × E) [⋀^Fin m]→L[ℝ] F₃) →L[ℝ] G) :
    supercurrentWedge μ h hα T = (-1 : ℝ) ^ (k * m) • (T ∘L pairedWedgeLeftCLM μ h hα) :=
  (rfl)

@[simp]
theorem supercurrentWedge_apply (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (h : k + l = m)
    (hα : ContDiffOn ℝ ∞ α Ω) (T : 𝓓(Ω, (E × E) [⋀^Fin m]→L[ℝ] F₃) →L[ℝ] G)
    (η : 𝓓(Ω, (E × E) [⋀^Fin l]→L[ℝ] F₂)) :
    supercurrentWedge μ h hα T η = (-1 : ℝ) ^ (k * m) • T (pairedWedgeLeftCLM μ h hα η) := by
  simp [supercurrentWedge_def]

/-- The product `α ∧ T` depends only on the values of `α` on `Ω`. -/
theorem supercurrentWedge_congr (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (h : k + l = m)
    (hα : ContDiffOn ℝ ∞ α Ω) (hβ : ContDiffOn ℝ ∞ β Ω) (hαβ : Set.EqOn α β Ω)
    (T : 𝓓(Ω, (E × E) [⋀^Fin m]→L[ℝ] F₃) →L[ℝ] G) :
    supercurrentWedge μ h hα T = supercurrentWedge μ h hβ T := by
  ext η
  simp [pairedWedgeLeftCLM_congr μ h hα hβ hαβ]

/-- The product `α ∧ T` is additive in `α`. -/
theorem supercurrentWedge_add (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (h : k + l = m)
    (hα : ContDiffOn ℝ ∞ α Ω) (hβ : ContDiffOn ℝ ∞ β Ω)
    (T : 𝓓(Ω, (E × E) [⋀^Fin m]→L[ℝ] F₃) →L[ℝ] G) :
    supercurrentWedge μ h (hα.add hβ) T =
      supercurrentWedge μ h hα T + supercurrentWedge μ h hβ T := by
  ext η
  simp [pairedWedgeLeftCLM_add μ h hα hβ]

/-- The product `α ∧ T` is homogeneous in `α`. -/
theorem supercurrentWedge_smul (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (h : k + l = m)
    (hα : ContDiffOn ℝ ∞ α Ω) (c : ℝ) (T : 𝓓(Ω, (E × E) [⋀^Fin m]→L[ℝ] F₃) →L[ℝ] G) :
    supercurrentWedge μ h (hα.const_smul c) T = c • supercurrentWedge μ h hα T := by
  ext η
  simp [pairedWedgeLeftCLM_smul μ h hα, smul_comm c]

/-- The product `α ∧ T` commutes with the restriction to an open subset. -/
theorem supercurrentWedge_comp_monoCLM (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (h : k + l = m)
    (hα : ContDiffOn ℝ ∞ α Ω) (hΩ : Ω' ≤ Ω) (T : 𝓓(Ω, (E × E) [⋀^Fin m]→L[ℝ] F₃) →L[ℝ] G) :
    supercurrentWedge μ h (hα.mono hΩ)
        (T ∘L (monoCLM ℝ : 𝓓(Ω', (E × E) [⋀^Fin m]→L[ℝ] F₃) →L[ℝ] _)) =
      supercurrentWedge μ h hα T ∘L monoCLM ℝ := by
  ext η
  simp [hΩ]

/-- **The Leibniz rule for supercurrents.** For a superform `α` of degree `k` and a supercurrent
`T`, `D(α ∧ T) = Dα ∧ T + (-1) ^ k α ∧ DT`, where `D` is the derivative along a linear map
`P : E × E → E`, for instance `d'` or `d''`. -/
theorem supercurrentDerivAlong_supercurrentWedge (P : E × E →L[ℝ] E)
    (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (h : k + l = m) (hα : ContDiffOn ℝ ∞ α Ω)
    (T : 𝓓(Ω, (E × E) [⋀^Fin (m + 1)]→L[ℝ] F₃) →L[ℝ] G) :
    P.supercurrentDerivAlong
        (supercurrentWedge μ (show k + (l + 1) = m + 1 by omega) hα T) =
      supercurrentWedge μ (show k + 1 + l = m + 1 by omega)
          (hα.extDerivAlong P Ω.isOpen (by simp)) T +
        (-1 : ℝ) ^ k • supercurrentWedge μ h hα (P.supercurrentDerivAlong T) := by
  ext η
  have hη : (monoCLM ℝ η : 𝓓(Ω, (E × E) [⋀^Fin l]→L[ℝ] F₂)) = η := by ext1 x; simp
  have h₁ : (-1 : ℝ) ^ ((k + 1) * (m + 1)) = -(-1) ^ (k + (k * m + m)) := by ring
  have h₂ : (-1 : ℝ) ^ (l + k * (m + 1)) = (-1) ^ (k + (k * m + (m + k))) :=
    neg_one_pow_congr (by subst h; grind)
  simp only [supercurrentDerivAlong_apply, supercurrentWedge_apply, _root_.add_apply,
    _root_.smul_apply, extDerivAlongCLM_pairedWedgeLeftCLM P μ h le_top hα, hη, _root_.map_add,
    _root_.map_smul, smul_add, smul_smul, ← pow_add, h₁, h₂, neg_smul, neg_add_cancel_left]

/-- **Associativity of the product of superforms with a supercurrent**:
`α ∧ (β ∧ T) = (α ∧ β) ∧ T`, for pairings of the coefficients whose composites agree. -/
theorem supercurrentWedge_supercurrentWedge {F₁₂ F₁₃ F' : Type*} [NormedAddCommGroup F₁₂]
    [NormedSpace ℝ F₁₂] [NormedAddCommGroup F₁₃] [NormedSpace ℝ F₁₃] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {j l' : ℕ} {γ : E → (E × E) [⋀^Fin j]→L[ℝ] F₂}
    (μ : F₁ →L[ℝ] F₃ →L[ℝ] F₁₃) (ν : F₂ →L[ℝ] F₁₃ →L[ℝ] F') (μ' : F₁ →L[ℝ] F₂ →L[ℝ] F₁₂)
    (ν' : F₁₂ →L[ℝ] F₃ →L[ℝ] F') (hμ : ∀ x y z, ν y (μ x z) = ν' (μ' x y) z)
    (h : k + l = l') (h' : j + l' = m) (hα : ContDiffOn ℝ ∞ α Ω) (hγ : ContDiffOn ℝ ∞ γ Ω)
    (T : 𝓓(Ω, (E × E) [⋀^Fin m]→L[ℝ] F') →L[ℝ] G) :
    supercurrentWedge μ h hα (supercurrentWedge ν h' hγ T) =
      supercurrentWedge ν' (show k + j + l = m by omega)
        (ContDiffOn.pairedWedge (contDiffOn_const (c := μ')) hα hγ) T := by
  subst h h'
  ext η
  have key : pairedWedgeLeftCLM ν rfl hγ (pairedWedgeLeftCLM μ rfl hα η) =
      (-1 : ℝ) ^ (k * j) • pairedWedgeLeftCLM ν' (by omega)
        (ContDiffOn.pairedWedge (contDiffOn_const (c := μ')) hα hγ) η := by
    ext x v
    simpa using pairedWedge_pairedWedge_eq_smul_pairedWedge_pairedWedge_swap μ' ν' μ ν
      μ'.continuous₂ ν'.continuous₂ μ.continuous₂ ν.continuous₂ hμ (α x) (γ x) (η x) v
  simp only [supercurrentWedge_apply, key, _root_.map_smul, smul_smul, ← pow_add]
  rw [neg_one_pow_congr (show Even _ ↔ Even ((k + j) * (j + (k + l))) by grind)]

end Wedge

end ContinuousLinearMap

namespace TauCeti

/-! ### The bidegree -/

section Bidegree

variable (Ω F G m) in
/-- **The supercurrents of bidegree `(p, q)`** among the supercurrents acting on test superforms of
degree `m`: those that vanish on the test superforms of bidegree `(a, b)` unless `p + a` and `q + b`
are both the dimension `r` of `E`. If `p + a = r`, `q + b = r` and `a + b = m`, they are the
continuous linear functionals on the test superforms of bidegree `(a, b)`
(`TauCeti.supercurrentBidegreeEquiv`). -/
def supercurrentBidegree (p q : ℕ) :
    Submodule ℝ (𝓓(Ω, (E × E) [⋀^Fin m]→L[ℝ] F) →L[ℝ] G) where
  carrier := {T | ∀ a b, ¬(p + a = finrank ℝ E ∧ q + b = finrank ℝ E) →
    ∀ η : 𝓓(Ω, (E × E) [⋀^Fin m]→L[ℝ] F), (∀ x, η x ∈ bidegree ℝ E E F (Fin m) a b) → T η = 0}
  add_mem' hS hT a b h η hη := by simp [hS a b h η hη, hT a b h η hη]
  zero_mem' := by simp
  smul_mem' c T hT a b h η hη := by simp [hT a b h η hη]

variable {T : 𝓓(Ω, (E × E) [⋀^Fin m]→L[ℝ] F) →L[ℝ] G}

theorem mem_supercurrentBidegree_iff : T ∈ supercurrentBidegree F G Ω m p q ↔
    ∀ a b, ¬(p + a = finrank ℝ E ∧ q + b = finrank ℝ E) → ∀ η : 𝓓(Ω, (E × E) [⋀^Fin m]→L[ℝ] F),
      (∀ x, η x ∈ bidegree ℝ E E F (Fin m) a b) → T η = 0 :=
  Iff.rfl

/-- **Duality of bidegrees.** If a continuous linear map `L` between spaces of test superforms maps
those of bidegree `(a, b)` to test superforms of bidegree `(a + u, b + v)`, for all `a` and `b`,
then precomposition with `L` maps the supercurrents of bidegree `(p, q)` to supercurrents of
bidegree `(p + u, q + v)`. -/
theorem comp_mem_supercurrentBidegree {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {u v : ℕ} {L : 𝓓(Ω', (E × E) [⋀^Fin l]→L[ℝ] F') →L[ℝ] 𝓓(Ω, (E × E) [⋀^Fin m]→L[ℝ] F)}
    (hL : ∀ a b η, (∀ x, η x ∈ bidegree ℝ E E F' (Fin l) a b) →
      ∀ x, L η x ∈ bidegree ℝ E E F (Fin m) (a + u) (b + v))
    (hT : T ∈ supercurrentBidegree F G Ω m p q) :
    T ∘L L ∈ supercurrentBidegree F' G Ω' l (p + u) (q + v) :=
  mem_supercurrentBidegree_iff.2 fun a b h η hη ↦
    mem_supercurrentBidegree_iff.1 hT (a + u) (b + v) (by omega) (L η) (hL a b η hη)

/-- The restriction of a supercurrent of bidegree `(p, q)` to an open subset has bidegree `(p, q)`.
For `Ω' ⊄ Ω` it is zero. -/
theorem comp_monoCLM_mem_supercurrentBidegree (hT : T ∈ supercurrentBidegree F G Ω m p q) :
    T ∘L (monoCLM ℝ : 𝓓(Ω', (E × E) [⋀^Fin m]→L[ℝ] F) →L[ℝ] _) ∈
      supercurrentBidegree F G Ω' m p q := by
  refine comp_mem_supercurrentBidegree (u := 0) (v := 0) (fun a b η hη x ↦ ?_) hT
  rw [monoCLM_apply]
  split_ifs
  · exact hη x
  · exact Submodule.zero_mem _

/-- For `p + a = r`, `q + b = r` and `a + b = m`, where `r` is the dimension of `E`, a supercurrent
on test superforms of degree `m` has bidegree `(p, q)` if and only if its value on a test superform
depends only on the component of bidegree `(a, b)` of the latter. -/
theorem mem_supercurrentBidegree_iff_forall_apply_eq {a b : ℕ} (hp : p + a = finrank ℝ E)
    (hq : q + b = finrank ℝ E) (hm : a + b = m) : T ∈ supercurrentBidegree F G Ω m p q ↔
      ∀ η, T (postcompCLM (bidegreeComponentCLM a) η) = T η := by
  rw [mem_supercurrentBidegree_iff]
  refine ⟨fun hT η ↦ ?_, fun hT a' b' h η hη ↦ ?_⟩
  · conv_rhs => rw [← sum_postcompCLM_bidegreeComponentCLM η, _root_.map_sum]
    symm
    refine Finset.sum_eq_single_of_mem a (by simp; omega) fun i hi hia ↦ ?_
    refine hT i (m - i) (by omega) _ fun x ↦ ?_
    simpa using bidegreeComponent_mem_bidegree (by simp at hi ⊢; omega) (η x)
  · by_cases hm' : a' + b' = m
    · have h0 : postcompCLM (bidegreeComponentCLM a) η = 0 := by
        ext1 x
        simpa using bidegreeComponent_of_mem_bidegree_of_ne (hη x) (p' := a) (by omega)
      rw [← hT, h0, _root_.map_zero]
    · have h0 : η = 0 := by
        ext1 x
        simpa [bidegree_eq_bot (R := ℝ) (E₁ := E) (E₂ := E) (F := F) (ι := Fin m)
          (p := a') (q := b') (by simpa using hm')] using hη x
      rw [h0, _root_.map_zero]

/-- If there are no `a` and `b` with `p + a = r`, `q + b = r` and `a + b = m`, where `r` is the
dimension of `E`, then only `0` has bidegree `(p, q)` among the supercurrents on test superforms of
degree `m`. This is the case if `p > r`, if `q > r` or if `p + q + m ≠ 2r`. -/
theorem supercurrentBidegree_eq_bot
    (h : ¬∃ a b, p + a = finrank ℝ E ∧ q + b = finrank ℝ E ∧ a + b = m) :
    supercurrentBidegree F G Ω m p q = (⊥ : Submodule ℝ _) := by
  refine (Submodule.eq_bot_iff _).2 fun T hT ↦ ContinuousLinearMap.ext fun η ↦ ?_
  rw [← sum_postcompCLM_bidegreeComponentCLM η, _root_.map_sum, _root_.zero_apply]
  refine Finset.sum_eq_zero fun i hi ↦
    mem_supercurrentBidegree_iff.1 hT i (m - i)
      (fun ⟨hp, hq⟩ ↦ h ⟨i, m - i, hp, hq, by simp at hi; omega⟩) _ fun x ↦ ?_
  simpa using bidegreeComponent_mem_bidegree (by simp at hi ⊢; omega) (η x)

variable (F G Ω) in
/-- **The supercurrents of bidegree `(p, q)` are the continuous linear functionals on the test
superforms of bidegree `(a, b)`**, as topological vector spaces, for `p + a = r`, `q + b = r` and
`a + b = m`, where `r` is the dimension of `E` and `m` the degree of the test superforms on which
the supercurrents act. The functional attached to a supercurrent is its restriction, and the
supercurrent attached to a functional is its composite with the projection to the component of
bidegree `(a, b)`. -/
def supercurrentBidegreeEquiv {a b : ℕ} (hp : p + a = finrank ℝ E) (hq : q + b = finrank ℝ E)
    (hm : a + b = m) :
    supercurrentBidegree F G Ω m p q ≃L[ℝ] (𝓓(Ω, bidegree ℝ E E F (Fin m) a b) →L[ℝ] G) where
  toFun T := T.val ∘L bidegreeInclusionCLM
  invFun S := ⟨S ∘L bidegreeProjectionCLM (by simpa using hm),
    (mem_supercurrentBidegree_iff_forall_apply_eq hp hq hm).2 fun η ↦ by
      simp [← bidegreeInclusionCLM_bidegreeProjectionCLM (hm.trans (Fintype.card_fin m).symm)]⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv T := by
    ext η
    simpa [← bidegreeInclusionCLM_bidegreeProjectionCLM (hm.trans (Fintype.card_fin m).symm)]
      using (mem_supercurrentBidegree_iff_forall_apply_eq hp hq hm).1 T.property η
  right_inv S := by
    ext η
    simp
  -- The implicit arguments are given because their unification is too slow.
  continuous_toFun := (ContinuousLinearMap.precomp G (bidegreeInclusionCLM (Ω := Ω) (n := ⊤)
    (E₁ := E) (E₂ := E) (F := F) (ι := Fin m) (a := a) (b := b))).continuous.comp
      continuous_subtypeVal
  continuous_invFun := (ContinuousLinearMap.precomp G
    (bidegreeProjectionCLM (Ω := Ω) (n := ⊤) (F := F) (by simpa using hm))).continuous.subtype_mk
      _

@[simp]
theorem supercurrentBidegreeEquiv_apply {a b : ℕ} (hp : p + a = finrank ℝ E)
    (hq : q + b = finrank ℝ E) (hm : a + b = m) (T : supercurrentBidegree F G Ω m p q) :
    supercurrentBidegreeEquiv F G Ω hp hq hm T = T.val ∘L bidegreeInclusionCLM :=
  (rfl)

@[simp]
theorem coe_supercurrentBidegreeEquiv_symm_apply {a b : ℕ} (hp : p + a = finrank ℝ E)
    (hq : q + b = finrank ℝ E) (hm : a + b = m)
    (S : 𝓓(Ω, bidegree ℝ E E F (Fin m) a b) →L[ℝ] G) :
    ((supercurrentBidegreeEquiv F G Ω hp hq hm).symm S).val =
      S ∘L bidegreeProjectionCLM (by simpa using hm) :=
  (rfl)

end Bidegree

end TauCeti

namespace ContinuousLinearMap

/-! ### The bidegree of derivatives and wedge products -/

open TauCeti

/-- If the derivative `D_P` along `P` raises the bidegree of superforms by `(u, v)`, then it raises
the bidegree of supercurrents by `(u, v)`. -/
private theorem supercurrentDerivAlong_mem_supercurrentBidegree {P : E × E →L[ℝ] E} {u v : ℕ}
    (hP : ∀ a b (η : E → (E × E) [⋀^Fin l]→L[ℝ] F), IsSuperformOn a b η Set.univ →
      IsSuperformOn (a + u) (b + v) (P.extDerivAlong η) Set.univ)
    {T : 𝓓(Ω, (E × E) [⋀^Fin (l + 1)]→L[ℝ] F) →L[ℝ] G}
    (hT : T ∈ supercurrentBidegree F G Ω (l + 1) p q) :
    P.supercurrentDerivAlong T ∈ supercurrentBidegree F G Ω l (p + u) (q + v) := by
  rw [supercurrentDerivAlong_def]
  refine Submodule.smul_mem _ _ (comp_mem_supercurrentBidegree (fun a b η hη x ↦ ?_) hT)
  simpa using (hP a b η ⟨η.contDiff.contDiffOn, fun x _ ↦ hη x⟩).mem_bidegree x (Set.mem_univ x)

/-- **`d'` maps supercurrents of bidegree `(p, q)` to supercurrents of bidegree `(p + 1, q)`.** -/
theorem supercurrentDerivFst_mem_supercurrentBidegree
    {T : 𝓓(Ω, (E × E) [⋀^Fin (l + 1)]→L[ℝ] F) →L[ℝ] G}
    (hT : T ∈ supercurrentBidegree F G Ω (l + 1) p q) :
    supercurrentDerivFst T ∈ supercurrentBidegree F G Ω l (p + 1) q :=
  supercurrentDerivAlong_mem_supercurrentBidegree (u := 1) (v := 0)
    (fun _ _ _ hη ↦ hη.extDerivFst isOpen_univ) hT

/-- **`d''` maps supercurrents of bidegree `(p, q)` to supercurrents of bidegree `(p, q + 1)`.** -/
theorem supercurrentDerivSnd_mem_supercurrentBidegree
    {T : 𝓓(Ω, (E × E) [⋀^Fin (l + 1)]→L[ℝ] F) →L[ℝ] G}
    (hT : T ∈ supercurrentBidegree F G Ω (l + 1) p q) :
    supercurrentDerivSnd T ∈ supercurrentBidegree F G Ω l p (q + 1) :=
  supercurrentDerivAlong_mem_supercurrentBidegree (u := 0) (v := 1)
    (fun _ _ _ hη ↦ hη.extDerivSnd isOpen_univ) hT

/-- **Bidegrees add under the wedge product of a superform with a supercurrent.** -/
theorem supercurrentWedge_mem_supercurrentBidegree {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃]
    [NormedSpace ℝ F₃] {k p' q' : ℕ} {α : E → (E × E) [⋀^Fin k]→L[ℝ] F₁}
    (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (h : k + l = m) (hα : IsSuperformOn p' q' α Ω)
    {T : 𝓓(Ω, (E × E) [⋀^Fin m]→L[ℝ] F₃) →L[ℝ] G} (hT : T ∈ supercurrentBidegree F₃ G Ω m p q) :
    supercurrentWedge μ h hα.contDiffOn T ∈
      supercurrentBidegree F₂ G Ω l (p' + p) (q' + q) := by
  subst h
  rw [supercurrentWedge_def, add_comm p', add_comm q']
  refine Submodule.smul_mem _ _ (comp_mem_supercurrentBidegree (fun a b η hη x ↦ ?_) hT)
  rw [add_comm a, add_comm b]
  by_cases hx : x ∈ (Ω : Set E)
  · rw [pairedWedgeLeftCLM_rfl_apply]
    exact pairedWedge_mem_bidegree μ μ.continuous₂ (hα.mem_bidegree x hx) (hη x)
  · rw [TestFunction.zero_on_compl _ hx]
    exact Submodule.zero_mem _

end ContinuousLinearMap
