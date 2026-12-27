/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Topology.UnitInterval
public import TauCeti.Topology.ContinuousMap.Star
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Star
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Path
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Path algebras, homotopies of `⋆`-homomorphisms, and contractible C⋆-algebras

For a topological `⋆`-algebra `B`, the path algebra `C(unitInterval, B)` carries pointwise
`⋆`-algebra operations (and, when `B` is a C⋆-algebra, a `NonUnitalCStarAlgebra` / `CStarAlgebra`
instance from `Mathlib.Analysis.CStarAlgebra.ContinuousMap`). A homotopy between two non-unital
`⋆`-homomorphisms `φ₀, φ₁ : A →⋆ₙₐ[𝕜] B` is a non-unital `⋆`-homomorphism
`Φ : A →⋆ₙₐ[𝕜] C(unitInterval, B)` whose endpoint evaluations at `0` and `1` agree with `φ₀` and
`φ₁` (Blackadar, *Operator Algebras*, II.5.5.10).

## Main declarations

* `NonUnitalStarAlgHom.Homotopy` and `NonUnitalStarAlgHom.Homotopic`: bundled homotopies and the
  homotopy equivalence relation on `A →⋆ₙₐ[𝕜] B`, with `refl`, `symm`, `trans`, `eval`, `compRight`,
  `compLeft`, and `prod`.
* `NonUnitalStarAlgHom.Homotopy.apply_eq_zero_iff_of_isIdempotentElem` and
  `NonUnitalStarAlgHom.Homotopy.eq_zero_of_isIdempotentElem`: homotopic `⋆`-homomorphisms into a
  non-unital normed ring vanish on the same idempotents, so a homotopy from `.id` to `0` forces
  every idempotent element to vanish.
* `NonUnitalStarAlgHom.Homotopy.ofCocompactMap`: a proper homotopy between proper maps `X → Y`
  gives a homotopy between the `⋆`-homomorphisms `C₀(Y, A) → C₀(X, A)` that they induce.
* `TauCeti.StarHomotopyEquiv`: extensional homotopy equivalences between C⋆-algebras (`refl`,
  `symm`, `trans`), together with `StarAlgEquiv.toStarHomotopyEquiv`.
* `TauCeti.IsContractibleCStarAlgebra`: contractibility of a C⋆-algebra (`id` homotopic to `0`),
  preserved under `StarHomotopyEquiv`, characterized on products (`prod_iff`), and refuted for
  nontrivial unital C⋆-algebras.

## References

* Bruce Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*, II.5.5.10.
-/

public section

open Set Topology unitInterval
open scoped ZeroAtInfty

namespace NonUnitalStarAlgHom

section Homotopy

variable {𝕜 A B : Type*} [Monoid 𝕜]
  [NonUnitalNonAssocSemiring A] [DistribMulAction 𝕜 A] [Star A]
  [TopologicalSpace B] [NonUnitalNonAssocSemiring B] [IsTopologicalSemiring B]
  [DistribMulAction 𝕜 B] [ContinuousConstSMul 𝕜 B] [Star B] [ContinuousStar B]

/-- A homotopy between two non-unital `⋆`-algebra homomorphisms `φ₀, φ₁ : A →⋆ₙₐ[𝕜] B` is a
non-unital `⋆`-algebra homomorphism `toHom : A →⋆ₙₐ[𝕜] C(unitInterval, B)` evaluating to `φ₀` at `0`
and to `φ₁` at `1`. -/
@[ext]
structure Homotopy (φ₀ φ₁ : A →⋆ₙₐ[𝕜] B) where
  /-- The underlying path-algebra `⋆`-homomorphism `A →⋆ₙₐ[𝕜] C(unitInterval, B)`. -/
  toHom : A →⋆ₙₐ[𝕜] C(I, B)
  /-- At `t = 0`, `toHom` agrees with `φ₀`. -/
  toHom_apply_zero : ∀ a, toHom a 0 = φ₀ a
  /-- At `t = 1`, `toHom` agrees with `φ₁`. -/
  toHom_apply_one : ∀ a, toHom a 1 = φ₁ a

/-- Two non-unital `⋆`-algebra homomorphisms are homotopic if there is a `Homotopy` between them. -/
abbrev Homotopic (φ₀ φ₁ : A →⋆ₙₐ[𝕜] B) : Prop := Nonempty (Homotopy φ₀ φ₁)

namespace Homotopy

variable {φ₀ φ₁ φ₂ : A →⋆ₙₐ[𝕜] B}

attribute [simp] toHom_apply_zero toHom_apply_one

/-- Evaluate a homotopy of `⋆`-homomorphisms at time `t : unitInterval`. -/
def eval (H : Homotopy φ₀ φ₁) (t : I) : A →⋆ₙₐ[𝕜] B :=
  (ContinuousMap.evalNonUnitalStarAlgHom 𝕜 B t).comp H.toHom

@[simp] theorem eval_apply (H : Homotopy φ₀ φ₁) (t : I) (a : A) : H.eval t a = H.toHom a t := by
  simp [eval]

@[simp] theorem eval_zero (H : Homotopy φ₀ φ₁) : H.eval 0 = φ₀ := by ext a; simp

@[simp] theorem eval_one (H : Homotopy φ₀ φ₁) : H.eval 1 = φ₁ := by ext a; simp

/-- Evaluating a homotopy at a fixed element `a : A` is continuous in the time parameter `t`. -/
@[continuity, fun_prop]
theorem continuous_eval_apply (H : Homotopy φ₀ φ₁) (a : A) :
    Continuous (fun t => H.eval t a) := by
  simpa only [eval_apply] using (H.toHom a).continuous

/-- Constant homotopy from `φ` to itself. -/
def refl (φ : A →⋆ₙₐ[𝕜] B) : Homotopy φ φ where
  toHom := (ContinuousMap.constNonUnitalStarAlgHom 𝕜 I B).comp φ
  toHom_apply_zero _ := by simp
  toHom_apply_one _ := by simp

@[simp]
theorem refl_toHom_apply (φ : A →⋆ₙₐ[𝕜] B) (a : A) (t : I) : (refl φ).toHom a t = φ a := by
  simp [refl]

@[simp]
theorem eval_refl (φ : A →⋆ₙₐ[𝕜] B) (t : I) : (refl φ).eval t = φ := by
  ext a; simp

/-- Reverse a homotopy using `unitInterval.symmHomeomorph` (`t ↦ 1 - t`). -/
def symm (H : Homotopy φ₀ φ₁) : Homotopy φ₁ φ₀ where
  toHom := (unitInterval.symmHomeomorph.compNonUnitalStarAlgEquiv' 𝕜 B).toNonUnitalStarAlgHom.comp
    H.toHom
  toHom_apply_zero a := by simp
  toHom_apply_one a := by simp

@[simp] theorem symm_toHom_apply (H : Homotopy φ₀ φ₁) (a : A) (t : I) :
    H.symm.toHom a t = H.toHom a (σ t) := by simp [symm]

@[simp] theorem eval_symm (H : Homotopy φ₀ φ₁) (t : I) :
    H.symm.eval t = H.eval (σ t) := by ext a; simp

@[simp] theorem symm_symm (H : Homotopy φ₀ φ₁) : H.symm.symm = H := by ext a t; simp

/-- The path from `φ₀ a` to `φ₁ a` traced out by a homotopy `H : Homotopy φ₀ φ₁` at `a : A`. -/
def toPath (H : Homotopy φ₀ φ₁) (a : A) : Path (φ₀ a) (φ₁ a) where
  toContinuousMap := H.toHom a
  source' := H.toHom_apply_zero a
  target' := H.toHom_apply_one a

@[simp]
theorem toPath_apply (H : Homotopy φ₀ φ₁) (a : A) (t : I) : H.toPath a t = H.toHom a t := (rfl)

/-- Concatenate two homotopies `H₀ : Homotopy φ₀ φ₁` and `H₁ : Homotopy φ₁ φ₂`. -/
noncomputable def trans (H₀ : Homotopy φ₀ φ₁) (H₁ : Homotopy φ₁ φ₂) : Homotopy φ₀ φ₂ where
  toHom := ContinuousMap.nonUnitalStarAlgHomOfPointwise
    (fun a => ((H₀.toPath a).trans (H₁.toPath a)).toContinuousMap) fun t => by
    by_cases ht : (t : ℝ) ≤ 2⁻¹
    · refine ⟨(ContinuousMap.evalNonUnitalStarAlgHom 𝕜 B
          ⟨2 * t, mul_nonneg zero_le_two (nonneg t), by linarith⟩).comp H₀.toHom, fun a => ?_⟩
      simp [Path.trans_apply, ht]
    · refine ⟨(ContinuousMap.evalNonUnitalStarAlgHom 𝕜 B
          ⟨2 * t - 1, by linarith, by linarith [le_one t]⟩).comp H₁.toHom, fun a => ?_⟩
      simp [Path.trans_apply, ht]
  toHom_apply_zero a := by simp
  toHom_apply_one a := by simp

/-- At `a : A`, the concatenated homotopy `H₀.trans H₁` traces out the concatenation of the paths
`H₀.toPath a` and `H₁.toPath a`. -/
theorem trans_toHom_apply_eq_extend (H₀ : Homotopy φ₀ φ₁) (H₁ : Homotopy φ₁ φ₂) (a : A) (t : I) :
    (H₀.trans H₁).toHom a t = ((H₀.toPath a).trans (H₁.toPath a)).extend t := by
  simp only [trans, ContinuousMap.nonUnitalStarAlgHomOfPointwise_apply, Path.coe_toContinuousMap,
    Path.extend_extends']

/-- Pointwise evaluation of a concatenated homotopy across the unit interval. -/
theorem trans_toHom_apply (H₀ : Homotopy φ₀ φ₁) (H₁ : Homotopy φ₁ φ₂) (a : A) (t : I) :
    (H₀.trans H₁).toHom a t =
      if h : (t : ℝ) ≤ 2⁻¹ then
        H₀.toHom a ⟨2 * t, mul_nonneg zero_le_two (nonneg t), by linarith⟩
      else
        H₁.toHom a ⟨2 * t - 1, by linarith, by linarith [le_one t]⟩ := by
  rw [trans_toHom_apply_eq_extend, Path.extend_extends', Path.trans_apply]
  simp only [one_div, toPath_apply]

/-- On the first half `t ≤ 2⁻¹`, `H₀.trans H₁` evaluates `H₀` at `2 * t` (stated with `2⁻¹` for
`simp` normal form). -/
@[simp]
theorem trans_toHom_apply_of_le_half (H₀ : Homotopy φ₀ φ₁) (H₁ : Homotopy φ₁ φ₂) (a : A) {t : I}
    (ht : (t : ℝ) ≤ 2⁻¹) :
    (H₀.trans H₁).toHom a t =
      H₀.toHom a ⟨2 * t, mul_nonneg zero_le_two (nonneg t), by linarith⟩ := by
  rw [trans_toHom_apply_eq_extend, Path.extend_trans_of_le_half _ _ (by linarith)]
  exact Path.extend_apply _ _

/-- On the first half `t ≤ 2⁻¹`, evaluating `H₀.trans H₁` at `t` gives `H₀.eval (2 * t)` (stated
with `2⁻¹` for `simp` normal form). -/
@[simp]
theorem eval_trans_of_le_half (H₀ : Homotopy φ₀ φ₁) (H₁ : Homotopy φ₁ φ₂) {t : I}
    (ht : (t : ℝ) ≤ 2⁻¹) :
    (H₀.trans H₁).eval t =
      H₀.eval ⟨2 * t, mul_nonneg zero_le_two (nonneg t), by linarith⟩ := by
  ext a; simp [ht]

/-- On the second half `2⁻¹ ≤ t`, `H₀.trans H₁` evaluates `H₁` at `2 * t - 1` (stated with `2⁻¹`
for `simp` normal form). -/
@[simp]
theorem trans_toHom_apply_of_half_le (H₀ : Homotopy φ₀ φ₁) (H₁ : Homotopy φ₁ φ₂) (a : A) {t : I}
    (ht : 2⁻¹ ≤ (t : ℝ)) :
    (H₀.trans H₁).toHom a t =
      H₁.toHom a ⟨2 * t - 1, by linarith, by linarith [le_one t]⟩ := by
  rw [trans_toHom_apply_eq_extend, Path.extend_trans_of_half_le _ _ (by linarith)]
  exact Path.extend_apply _ _

/-- On the second half `2⁻¹ ≤ t`, evaluating `H₀.trans H₁` at `t` gives `H₁.eval (2 * t - 1)`
(stated with `2⁻¹` for `simp` normal form). -/
@[simp]
theorem eval_trans_of_half_le (H₀ : Homotopy φ₀ φ₁) (H₁ : Homotopy φ₁ φ₂) {t : I}
    (ht : 2⁻¹ ≤ (t : ℝ)) :
    (H₀.trans H₁).eval t =
      H₁.eval ⟨2 * t - 1, by linarith, by linarith [le_one t]⟩ := by
  ext a; simp [ht]

/-- Precompose a homotopy `H : Homotopy φ₀ φ₁` on the right with `ψ : C →⋆ₙₐ[𝕜] A`. -/
def compRight {C : Type*} [NonUnitalNonAssocSemiring C] [DistribMulAction 𝕜 C] [Star C]
    (H : Homotopy φ₀ φ₁) (ψ : C →⋆ₙₐ[𝕜] A) : Homotopy (φ₀.comp ψ) (φ₁.comp ψ) where
  toHom := H.toHom.comp ψ
  toHom_apply_zero c := H.toHom_apply_zero (ψ c)
  toHom_apply_one c := H.toHom_apply_one (ψ c)

@[simp]
theorem compRight_toHom_apply {C : Type*} [NonUnitalNonAssocSemiring C] [DistribMulAction 𝕜 C]
    [Star C] (H : Homotopy φ₀ φ₁) (ψ : C →⋆ₙₐ[𝕜] A) (c : C) :
    (H.compRight ψ).toHom c = H.toHom (ψ c) := (rfl)

@[simp]
theorem eval_compRight {C : Type*} [NonUnitalNonAssocSemiring C] [DistribMulAction 𝕜 C] [Star C]
    (H : Homotopy φ₀ φ₁) (ψ : C →⋆ₙₐ[𝕜] A) (t : I) :
    (H.compRight ψ).eval t = (H.eval t).comp ψ := (rfl)

/-- Postcompose a homotopy `H : Homotopy φ₀ φ₁` on the left with a continuous `ψ : B →⋆ₙₐ[𝕜] C`. -/
def compLeft {C : Type*} [TopologicalSpace C] [NonUnitalNonAssocSemiring C]
    [IsTopologicalSemiring C] [DistribMulAction 𝕜 C] [ContinuousConstSMul 𝕜 C]
    [Star C] [ContinuousStar C]
    (H : Homotopy φ₀ φ₁) (ψ : B →⋆ₙₐ[𝕜] C) (hψ : Continuous ψ) :
    Homotopy (ψ.comp φ₀) (ψ.comp φ₁) where
  toHom := (ContinuousMap.compNonUnitalStarAlgHom I ψ hψ).comp H.toHom
  toHom_apply_zero _ := by simp
  toHom_apply_one _ := by simp

@[simp]
theorem compLeft_toHom_apply {C : Type*} [TopologicalSpace C] [NonUnitalNonAssocSemiring C]
    [IsTopologicalSemiring C] [DistribMulAction 𝕜 C] [ContinuousConstSMul 𝕜 C]
    [Star C] [ContinuousStar C]
    (H : Homotopy φ₀ φ₁) (ψ : B →⋆ₙₐ[𝕜] C) (hψ : Continuous ψ) (a : A) (t : I) :
    (H.compLeft ψ hψ).toHom a t = ψ (H.toHom a t) := by simp [compLeft]

@[simp] theorem eval_compLeft {C : Type*} [TopologicalSpace C] [NonUnitalNonAssocSemiring C]
    [IsTopologicalSemiring C] [DistribMulAction 𝕜 C] [ContinuousConstSMul 𝕜 C]
    [Star C] [ContinuousStar C]
    (H : Homotopy φ₀ φ₁) (ψ : B →⋆ₙₐ[𝕜] C) (hψ : Continuous ψ) (t : I) :
    (H.compLeft ψ hψ).eval t = ψ.comp (H.eval t) := by ext a; simp

/-- Pair two homotopies `H : Homotopy φ₀ φ₁` and `H' : Homotopy ψ₀ ψ₁` with a common domain into a
homotopy between the products `φ₀.prod ψ₀` and `φ₁.prod ψ₁`. -/
def prod {C : Type*} [TopologicalSpace C] [NonUnitalNonAssocSemiring C]
    [IsTopologicalSemiring C] [DistribMulAction 𝕜 C] [ContinuousConstSMul 𝕜 C]
    [Star C] [ContinuousStar C] {ψ₀ ψ₁ : A →⋆ₙₐ[𝕜] C}
    (H : Homotopy φ₀ φ₁) (H' : Homotopy ψ₀ ψ₁) : Homotopy (φ₀.prod ψ₀) (φ₁.prod ψ₁) where
  toHom := ContinuousMap.nonUnitalStarAlgHomOfPointwise
    (fun a => (H.toHom a).prodMk (H'.toHom a)) fun t =>
      ⟨(H.eval t).prod (H'.eval t), fun a => Prod.ext (H.eval_apply t a).symm
        (H'.eval_apply t a).symm⟩
  toHom_apply_zero a := by ext <;> simp
  toHom_apply_one a := by ext <;> simp

@[simp]
theorem prod_toHom_apply {C : Type*} [TopologicalSpace C] [NonUnitalNonAssocSemiring C]
    [IsTopologicalSemiring C] [DistribMulAction 𝕜 C] [ContinuousConstSMul 𝕜 C]
    [Star C] [ContinuousStar C] {ψ₀ ψ₁ : A →⋆ₙₐ[𝕜] C}
    (H : Homotopy φ₀ φ₁) (H' : Homotopy ψ₀ ψ₁) (a : A) (t : I) :
    (H.prod H').toHom a t = (H.toHom a t, H'.toHom a t) := by
    simp [prod]

@[simp]
theorem eval_prod {C : Type*} [TopologicalSpace C] [NonUnitalNonAssocSemiring C]
    [IsTopologicalSemiring C] [DistribMulAction 𝕜 C] [ContinuousConstSMul 𝕜 C]
    [Star C] [ContinuousStar C] {ψ₀ ψ₁ : A →⋆ₙₐ[𝕜] C}
    (H : Homotopy φ₀ φ₁) (H' : Homotopy ψ₀ ψ₁) (t : I) :
    (H.prod H').eval t = (H.eval t).prod (H'.eval t) := by ext a <;> simp

theorem homotopic (H : Homotopy φ₀ φ₁) : Homotopic φ₀ φ₁ := ⟨H⟩

end Homotopy

namespace Homotopic

@[refl]
theorem refl (φ : A →⋆ₙₐ[𝕜] B) : Homotopic φ φ := ⟨.refl φ⟩

@[symm]
theorem symm {φ₀ φ₁ : A →⋆ₙₐ[𝕜] B} : Homotopic φ₀ φ₁ → Homotopic φ₁ φ₀ := fun ⟨H⟩ => ⟨H.symm⟩

@[trans]
theorem trans {φ₀ φ₁ φ₂ : A →⋆ₙₐ[𝕜] B} :
    Homotopic φ₀ φ₁ → Homotopic φ₁ φ₂ → Homotopic φ₀ φ₂ := fun ⟨H₀⟩ ⟨H₁⟩ => ⟨H₀.trans H₁⟩

/-- Homotopy is an equivalence relation on non-unital `⋆`-algebra homomorphisms `A →⋆ₙₐ[𝕜] B`. -/
theorem equivalence : Equivalence (Homotopic (𝕜 := 𝕜) (A := A) (B := B)) := ⟨refl, symm, trans⟩

/-- Precomposition with any `ψ : C →⋆ₙₐ[𝕜] A` preserves homotopy (no continuity hypothesis on `ψ`
is needed). -/
theorem compRight {C : Type*} [NonUnitalNonAssocSemiring C] [DistribMulAction 𝕜 C] [Star C]
    {φ₀ φ₁ : A →⋆ₙₐ[𝕜] B} (h : Homotopic φ₀ φ₁) (ψ : C →⋆ₙₐ[𝕜] A) :
    Homotopic (φ₀.comp ψ) (φ₁.comp ψ) := let ⟨H⟩ := h; ⟨H.compRight ψ⟩

/-- Postcomposition preserves homotopy under the explicit continuity hypothesis `hψ : Continuous ψ`,
which is needed so that postcomposing a continuous path in `B` by `ψ` yields a continuous path in
`C`. -/
theorem compLeft {C : Type*} [TopologicalSpace C] [NonUnitalNonAssocSemiring C]
    [IsTopologicalSemiring C] [DistribMulAction 𝕜 C] [ContinuousConstSMul 𝕜 C]
    [Star C] [ContinuousStar C]
    {φ₀ φ₁ : A →⋆ₙₐ[𝕜] B} (h : Homotopic φ₀ φ₁) (ψ : B →⋆ₙₐ[𝕜] C) (hψ : Continuous ψ) :
    Homotopic (ψ.comp φ₀) (ψ.comp φ₁) := let ⟨H⟩ := h; ⟨H.compLeft ψ hψ⟩

/-- Composition of `⋆`-homomorphisms preserves homotopy under the explicit continuity hypothesis
`hψ₀ : Continuous ψ₀` on the outer map. -/
theorem comp {C : Type*} [TopologicalSpace C] [NonUnitalNonAssocSemiring C]
    [IsTopologicalSemiring C] [DistribMulAction 𝕜 C] [ContinuousConstSMul 𝕜 C]
    [Star C] [ContinuousStar C]
    {ψ₀ ψ₁ : B →⋆ₙₐ[𝕜] C} {φ₀ φ₁ : A →⋆ₙₐ[𝕜] B}
    (hψ : Homotopic ψ₀ ψ₁) (hφ : Homotopic φ₀ φ₁) (hψ₀ : Continuous ψ₀) :
    Homotopic (ψ₀.comp φ₀) (ψ₁.comp φ₁) := (hφ.compLeft ψ₀ hψ₀).trans (hψ.compRight φ₁)

/-- Pairing preserves homotopy: if `φ₀ ≃ φ₁` and `ψ₀ ≃ ψ₁`, then `φ₀.prod ψ₀ ≃ φ₁.prod ψ₁`. -/
theorem prod {C : Type*} [TopologicalSpace C] [NonUnitalNonAssocSemiring C]
    [IsTopologicalSemiring C] [DistribMulAction 𝕜 C] [ContinuousConstSMul 𝕜 C]
    [Star C] [ContinuousStar C] {φ₀ φ₁ : A →⋆ₙₐ[𝕜] B} {ψ₀ ψ₁ : A →⋆ₙₐ[𝕜] C}
    (hφ : Homotopic φ₀ φ₁) (hψ : Homotopic ψ₀ ψ₁) : Homotopic (φ₀.prod ψ₀) (φ₁.prod ψ₁) :=
  let ⟨H⟩ := hφ; let ⟨H'⟩ := hψ; ⟨H.prod H'⟩

end Homotopic

end Homotopy

section CocompactMap

variable {X Y 𝕜 A : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CommSemiring 𝕜]
  [NonUnitalNormedRing A] [StarRing A] [NormedStarGroup A] [Module 𝕜 A] [ContinuousConstSMul 𝕜 A]
  {g₀ g₁ : CocompactMap X Y}

/-- **Proper homotopies.** A cocompact map `g : [0, 1] × X → Y` with ends `g₀, g₁ : X → Y` gives a
homotopy from precomposition with `g₀` to precomposition with `g₁`, as `⋆`-homomorphisms
`C₀(Y, A) → C₀(X, A)`. -/
noncomputable def Homotopy.ofCocompactMap (g : CocompactMap (I × X) Y)
    (h₀ : ∀ x, g (0, x) = g₀ x) (h₁ : ∀ x, g (1, x) = g₁ x) :
    Homotopy (ZeroAtInftyContinuousMap.compNonUnitalStarAlgHom 𝕜 A g₀)
      (ZeroAtInftyContinuousMap.compNonUnitalStarAlgHom 𝕜 A g₁) where
  toHom := ((ContinuousMap.liftZeroAtInftyStarAlgEquiv 𝕜 I C₀(X, A)).symm.toNonUnitalStarAlgHom.comp
    (ZeroAtInftyContinuousMap.uncurryStarAlgEquiv 𝕜 I X A).symm.toNonUnitalStarAlgHom).comp
      (ZeroAtInftyContinuousMap.compNonUnitalStarAlgHom 𝕜 A g)
  toHom_apply_zero f := by ext x; simp [h₀]
  toHom_apply_one f := by ext x; simp [h₁]

/-- At time `t`, the homotopy given by a proper homotopy `g` is precomposition with `g(t, ·)`. -/
@[simp]
theorem Homotopy.ofCocompactMap_toHom_apply_apply (g : CocompactMap (I × X) Y)
    (h₀ : ∀ x, g (0, x) = g₀ x) (h₁ : ∀ x, g (1, x) = g₁ x) (f : C₀(Y, A)) (t : I) (x : X) :
    (Homotopy.ofCocompactMap (𝕜 := 𝕜) (A := A) g h₀ h₁).toHom f t x = f (g (t, x)) := by
  simp [ofCocompactMap]

end CocompactMap

section NormedIdempotent

/-- Homotopic `⋆`-homomorphisms into a non-unital normed ring vanish on the same idempotent
elements. -/
theorem Homotopy.apply_eq_zero_iff_of_isIdempotentElem {𝕜 A B : Type*} [Monoid 𝕜]
    [NonUnitalNonAssocSemiring A] [DistribMulAction 𝕜 A] [Star A]
    [NonUnitalNormedRing B] [DistribMulAction 𝕜 B] [ContinuousConstSMul 𝕜 B]
    [Star B] [ContinuousStar B]
    {φ₀ φ₁ : A →⋆ₙₐ[𝕜] B} (H : Homotopy φ₀ φ₁) {e : A} (he : IsIdempotentElem e) :
    φ₀ e = 0 ↔ φ₁ e = 0 := by
  suffices hfwd : ∀ {ψ₀ ψ₁ : A →⋆ₙₐ[𝕜] B}, Homotopy ψ₀ ψ₁ → ψ₀ e = 0 → ψ₁ e = 0 from
    ⟨hfwd H, hfwd H.symm⟩
  intro ψ₀ ψ₁ H' h0
  by_contra h1
  -- The norm of the path of idempotents `t ↦ H'.eval t e` never takes the value `2⁻¹`,
  -- but it is continuous and runs from `0` to a value at least `1`.
  have hone : 1 ≤ ‖H'.toHom e 1‖ := by
    simpa only [Homotopy.toHom_apply_one] using (he.map ψ₁).one_le_norm_iff.2 h1
  obtain ⟨t, ht : ‖H'.toHom e t‖ = 2⁻¹⟩ : (2⁻¹ : ℝ) ∈ Set.range fun t : I => ‖H'.toHom e t‖ :=
    intermediate_value_univ (0 : I) (1 : I) (H'.toHom e).continuous.norm
      ⟨by simp [h0], (by norm_num : (2⁻¹ : ℝ) ≤ 1).trans hone⟩
  have hne : H'.eval t e ≠ 0 := by
    rw [Homotopy.eval_apply, ← norm_ne_zero_iff, ht]
    norm_num
  have hle := (he.map (H'.eval t)).one_le_norm_iff.2 hne
  rw [Homotopy.eval_apply, ht] at hle
  norm_num at hle

/-- In any non-unital normed `⋆`-algebra, a homotopy from the identity homomorphism to `0` forces
every idempotent element to vanish. -/
theorem Homotopy.eq_zero_of_isIdempotentElem {𝕜 A : Type*} [Monoid 𝕜] [NonUnitalNormedRing A]
    [DistribMulAction 𝕜 A] [ContinuousConstSMul 𝕜 A] [StarAddMonoid A] [ContinuousStar A]
    (H : Homotopy (.id 𝕜 A) (0 : A →⋆ₙₐ[𝕜] A)) {e : A} (he : IsIdempotentElem e) : e = 0 :=
  (H.apply_eq_zero_iff_of_isIdempotentElem he).mpr (NonUnitalStarAlgHom.zero_apply e)

end NormedIdempotent

end NonUnitalStarAlgHom

namespace TauCeti

open scoped CStarAlgebra

/-- A homotopy equivalence between complex C⋆-algebras consists of `⋆`-homomorphisms
`toFun : A →⋆ₙₐ[ℂ] B` and `invFun : B →⋆ₙₐ[ℂ] A` such that both composites are homotopic to the
respective identity `⋆`-homomorphisms, modeled on `ContinuousMap.HomotopyEquiv`. -/
@[ext]
structure StarHomotopyEquiv (A B : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] where
  /-- Forward `⋆`-homomorphism `A →⋆ₙₐ[ℂ] B`. -/
  toFun : A →⋆ₙₐ[ℂ] B
  /-- Backward `⋆`-homomorphism `B →⋆ₙₐ[ℂ] A`. -/
  invFun : B →⋆ₙₐ[ℂ] A
  /-- `invFun.comp toFun` is homotopic to `.id ℂ A`. -/
  left_inv : (invFun.comp toFun).Homotopic (.id ℂ A)
  /-- `toFun.comp invFun` is homotopic to `.id ℂ B`. -/
  right_inv : (toFun.comp invFun).Homotopic (.id ℂ B)

namespace StarHomotopyEquiv

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-- Identity homotopy equivalence of a C⋆-algebra. -/
def refl (A : Type*) [NonUnitalCStarAlgebra A] : StarHomotopyEquiv A A where
  toFun := .id ℂ A
  invFun := .id ℂ A
  left_inv := .refl (.id ℂ A)
  right_inv := .refl (.id ℂ A)

/-- Symmetry of C⋆-homotopy equivalence. -/
def symm (e : StarHomotopyEquiv A B) : StarHomotopyEquiv B A where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

@[simp] theorem symm_symm (e : StarHomotopyEquiv A B) : e.symm.symm = e := (rfl)

/-- Transitivity of C⋆-homotopy equivalence. -/
def trans (e₁ : StarHomotopyEquiv A B) (e₂ : StarHomotopyEquiv B C) :
    StarHomotopyEquiv A C where
  toFun := e₂.toFun.comp e₁.toFun
  invFun := e₁.invFun.comp e₂.invFun
  left_inv := by
    simpa only [NonUnitalStarAlgHom.comp_assoc] using
      ((e₂.left_inv.compRight e₁.toFun).compLeft e₁.invFun
        (map_continuous e₁.invFun)).trans e₁.left_inv
  right_inv := by
    simpa only [NonUnitalStarAlgHom.comp_assoc] using
      ((e₁.right_inv.compRight e₂.invFun).compLeft e₂.toFun
        (map_continuous e₂.toFun)).trans e₂.right_inv

@[simp]
theorem refl_toFun (A : Type*) [NonUnitalCStarAlgebra A] : (refl A).toFun = .id ℂ A := (rfl)

@[simp]
theorem refl_invFun (A : Type*) [NonUnitalCStarAlgebra A] : (refl A).invFun = .id ℂ A := (rfl)

@[simp] theorem symm_toFun (e : StarHomotopyEquiv A B) : e.symm.toFun = e.invFun := (rfl)

@[simp] theorem symm_invFun (e : StarHomotopyEquiv A B) : e.symm.invFun = e.toFun := (rfl)

@[simp] theorem trans_toFun (e₁ : StarHomotopyEquiv A B) (e₂ : StarHomotopyEquiv B C) :
    (e₁.trans e₂).toFun = e₂.toFun.comp e₁.toFun := (rfl)

@[simp] theorem trans_invFun (e₁ : StarHomotopyEquiv A B) (e₂ : StarHomotopyEquiv B C) :
    (e₁.trans e₂).invFun = e₁.invFun.comp e₂.invFun := (rfl)

end StarHomotopyEquiv

end TauCeti

namespace StarAlgEquiv

open TauCeti

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Every `⋆`-algebra isomorphism `A ≃⋆ₐ[ℂ] B` induces a C⋆-homotopy equivalence. -/
def toStarHomotopyEquiv (e : A ≃⋆ₐ[ℂ] B) : StarHomotopyEquiv A B where
  toFun := e.toNonUnitalStarAlgHom
  invFun := e.symm.toNonUnitalStarAlgHom
  left_inv :=
    (NonUnitalStarAlgHom.ext e.symm_apply_apply :
      e.symm.toNonUnitalStarAlgHom.comp e.toNonUnitalStarAlgHom = .id ℂ A) ▸ .refl _
  right_inv :=
    (NonUnitalStarAlgHom.ext e.apply_symm_apply :
      e.toNonUnitalStarAlgHom.comp e.symm.toNonUnitalStarAlgHom = .id ℂ B) ▸ .refl _

@[simp] theorem toStarHomotopyEquiv_toFun (e : A ≃⋆ₐ[ℂ] B) :
    e.toStarHomotopyEquiv.toFun = e.toNonUnitalStarAlgHom := (rfl)

@[simp] theorem toStarHomotopyEquiv_invFun (e : A ≃⋆ₐ[ℂ] B) :
    e.toStarHomotopyEquiv.invFun = e.symm.toNonUnitalStarAlgHom := (rfl)

end StarAlgEquiv

namespace TauCeti

open scoped CStarAlgebra

/-- A C⋆-algebra `A` is contractible if its identity `⋆`-homomorphism is homotopic to `0`. -/
abbrev IsContractibleCStarAlgebra (A : Type*) [NonUnitalCStarAlgebra A] : Prop :=
  NonUnitalStarAlgHom.Homotopic (.id ℂ A) (0 : A →⋆ₙₐ[ℂ] A)

namespace IsContractibleCStarAlgebra

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- A contractible C⋆-algebra has no nonzero idempotents. -/
theorem eq_zero_of_isIdempotentElem (hA : IsContractibleCStarAlgebra A) {e : A}
    (he : IsIdempotentElem e) : e = 0 := let ⟨H⟩ := hA; H.eq_zero_of_isIdempotentElem he

/-- Every `⋆`-homomorphism that factors through a contractible C⋆-algebra is homotopic to `0`. -/
theorem homotopic_comp_zero {C D : Type*} [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D]
    (hA : IsContractibleCStarAlgebra A) (φ : C →⋆ₙₐ[ℂ] A) (ψ : A →⋆ₙₐ[ℂ] D) :
    (ψ.comp φ).Homotopic 0 := by
  convert (hA.compRight φ).compLeft ψ (map_continuous ψ) using 1 <;> ext <;> simp

/-- Contractibility is preserved along `StarHomotopyEquiv`. -/
theorem of_starHomotopyEquiv (e : StarHomotopyEquiv A B) (hA : IsContractibleCStarAlgebra A) :
    IsContractibleCStarAlgebra B :=
  e.right_inv.symm.trans (hA.homotopic_comp_zero e.invFun e.toFun)

/-- Contractibility of C⋆-algebras is invariant under `StarHomotopyEquiv`. -/
theorem iff_of_starHomotopyEquiv (e : StarHomotopyEquiv A B) :
    IsContractibleCStarAlgebra A ↔ IsContractibleCStarAlgebra B :=
  ⟨of_starHomotopyEquiv e, of_starHomotopyEquiv e.symm⟩

/-- Contractibility of C⋆-algebras is invariant under `⋆`-algebra isomorphism. -/
theorem iff_of_starAlgEquiv (e : A ≃⋆ₐ[ℂ] B) :
    IsContractibleCStarAlgebra A ↔ IsContractibleCStarAlgebra B :=
  iff_of_starHomotopyEquiv e.toStarHomotopyEquiv

/-- A product of two C⋆-algebras is contractible if and only if both factors are contractible. -/
theorem prod_iff (A B : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    IsContractibleCStarAlgebra (A × B) ↔
      IsContractibleCStarAlgebra A ∧ IsContractibleCStarAlgebra B := by
  constructor
  · intro h
    constructor
    · convert h.homotopic_comp_zero (.inl ℂ A B) (.fst ℂ A B) using 1
      ext; simp
    · convert h.homotopic_comp_zero (.inr ℂ A B) (.snd ℂ A B) using 1
      ext; simp
  · rintro ⟨hA, hB⟩
    convert (hA.compRight (.fst ℂ A B)).prod (hB.compRight (.snd ℂ A B)) using 1 <;>
      ext <;> simp

/-- No nontrivial unital C⋆-algebra is contractible. -/
theorem not_of_unital_of_nontrivial {A : Type*} [CStarAlgebra A] [Nontrivial A] :
    ¬IsContractibleCStarAlgebra A := fun hA =>
  one_ne_zero (hA.eq_zero_of_isIdempotentElem IsIdempotentElem.one)

end IsContractibleCStarAlgebra

end TauCeti
