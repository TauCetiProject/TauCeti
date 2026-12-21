/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LocalSection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic
public import TauCeti.RingTheory.Valuation.Pair
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Frame
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Topology
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Reduction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Semilocal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.ValuationPair
import TauCeti.Topology.Algebra.Support.LeftInverse
import TauCeti.Topology.LocallyConstant.CompactSupport.WeightedRestriction

/-!
# Same-section pairs

For representatives `r` of the left cosets of a subgroup of `GL b A` and a character `χ`, the
local section at an `m × b` matrix `X` is the linear functional
`Matrix.localSection r (fun g ↦ χ (det g)) X` of a complex datum on `m × b` matrices, which is the
weighted coset sum `Matrix.frameSection` when that sum is finite.

Write `n = b ⊕ a`. For `k ∈ GL n A`, let `x_k` be the last rows of `k⁻¹` and `y_k` the first
columns of `k`. A same-section pair (`TauCeti.sameSectionPairs`) is a pair `(Φ, Ψ)` of locally
constant, compactly supported functions, `Φ` on `a × n` matrices vanishing unless `xᵀ` has a left
inverse and `Ψ` on `n × b` matrices vanishing unless `y` has one, such that the local section of
`y ↦ Φ yᵀ` at `x_kᵀ` is `χ (det k)` times the local section of `Ψ` at `y_k` for every `k`.

## Main results

* `TauCeti.sameSectionPairs`: the same-section pairs form a complex vector space.
* `TauCeti.sameSectionPairs.translate_mem`: they are stable under the translation
  `(Φ, Ψ) ↦ (x ↦ χ (det g) Φ (x g), y ↦ Ψ (g⁻¹ y))` for `g ∈ GL n A`.
* `TauCeti.sameSectionPairs.exists_linear_factor`: over the integers `O` of `A`, as for a finite
  product of nonarchimedean local fields, a linear map `Λ` of `Φ` with
  `χ (det g) Λ (x ↦ Φ (g x)) = Λ Φ` for `g ∈ GL a A` is, on same-section pairs, a linear map of
  `Ψ`. This needs representatives whose inverses also represent every left coset once, as
  symmetric representatives do (`Subring.IsValuationPair.exists_isSymm_cosetRep_bijective_inv`).

## Formalization source

Ported from `leanprover-community/riemann-hypothesis` at `bc0e48a9c6`,
`src/New/Determinant/Exchange/MatchingPartners.lean` (`New.sameSectionPairs`,
`New.sameSectionPairs.translate_mem`, `New.sameSectionPairs.exists_linear_factor`), Apache 2.0,
which descends from `lsernau/grh-lean`. The representatives are explicit parameters here, as for
`Matrix.frameSection`, where the source fixes one choice of them.
-/

public section

open Matrix

namespace TauCeti

section SameSection

variable {A a b : Type*} [CommRing A] [TopologicalSpace A] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] {H : Subgroup (GL a A)} {K : Subgroup (GL b A)}

/-- The same-section pairs of a character `χ`, for representatives `r` of `GL a A ⧸ H` and `s` of
`GL b A ⧸ K`: pairs `(Φ, Ψ)` of locally constant, compactly supported functions, `Φ` on
`a × (b ⊕ a)` matrices vanishing unless `xᵀ` has a left inverse and `Ψ` on `(b ⊕ a) × b` matrices
vanishing unless `y` has a left inverse, such that for every `k ∈ GL (b ⊕ a) A` the local section
of `y ↦ Φ yᵀ` at the transposed last rows of `k⁻¹` is `χ (det k)` times the local section of `Ψ`
at the first columns of `k` (`TauCeti.mem_sameSectionPairs_iff`). -/
noncomputable def sameSectionPairs (χ : MulChar A ℂ) (r : GL a A ⧸ H → GL a A)
    (s : GL b A ⧸ K → GL b A) :
    Submodule ℂ ((Matrix a (b ⊕ a) A → ℂ) × (Matrix (b ⊕ a) b A → ℂ)) where
  carrier := {p | IsLocallyConstant p.1 ∧ HasCompactSupport p.1 ∧
    (∀ x, p.1 x ≠ 0 → xᵀ ∈ unimodularFrames A (b ⊕ a) a) ∧
    IsLocallyConstant p.2 ∧ HasCompactSupport p.2 ∧
    (∀ y, p.2 y ≠ 0 → y ∈ unimodularFrames A (b ⊕ a) b) ∧
    ∀ k : GL (b ⊕ a) A, localSection r (fun g ↦ χ g.val.det) k⁻¹.val.toRows₂ᵀ
      (LinearMap.funLeft ℂ ℂ transpose p.1) =
        χ k.val.det * localSection s (fun g ↦ χ g.val.det) k.val.toCols₁ p.2}
  add_mem' := by
    rintro ⟨Φ, Ψ⟩ ⟨Φ', Ψ'⟩ ⟨hΦl, hΦc, hΦs, hΨl, hΨc, hΨs, h⟩
      ⟨hΦl', hΦc', hΦs', hΨl', hΨc', hΨs', h'⟩
    refine ⟨hΦl.add hΦl', hΦc.add hΦc', fun x hx ↦ ?_, hΨl.add hΨl', hΨc.add hΨc', fun y hy ↦ ?_,
      fun k ↦ ?_⟩
    · by_cases h₀ : Φ x = 0
      · exact hΦs' x (by simpa [h₀] using hx)
      · exact hΦs x h₀
    · by_cases h₀ : Ψ y = 0
      · exact hΨs' y (by simpa [h₀] using hy)
      · exact hΨs y h₀
    · simp only [Prod.mk_add_mk, map_add, h k, h' k, mul_add]
  zero_mem' := by
    refine ⟨IsLocallyConstant.const 0, HasCompactSupport.zero, fun _ h ↦ (h rfl).elim,
      IsLocallyConstant.const 0, HasCompactSupport.zero, fun _ h ↦ (h rfl).elim, fun k ↦ ?_⟩
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero, mul_zero]
  smul_mem' := by
    rintro c ⟨Φ, Ψ⟩ ⟨hΦl, hΦc, hΦs, hΨl, hΨc, hΨs, h⟩
    -- `(c • ·) ∘ Φ` is `c • Φ`, and `(c • (Φ, Ψ)).1 x` is `c • Φ x`.
    refine ⟨hΦl.comp (c • ·), hΦc.mono (Function.support_const_smul_subset c Φ),
      fun x hx ↦ hΦs x (right_ne_zero_of_smul (by rwa [Prod.smul_fst, Pi.smul_apply] at hx)),
      hΨl.comp (c • ·), hΨc.mono (Function.support_const_smul_subset c Ψ),
      fun y hy ↦ hΨs y (right_ne_zero_of_smul (by rwa [Prod.smul_snd, Pi.smul_apply] at hy)),
      fun k ↦ ?_⟩
    simp only [Prod.smul_mk, map_smul, h k, smul_eq_mul, mul_left_comm c]

/-- Membership in the same-section pairs, spelled out. -/
theorem mem_sameSectionPairs_iff {χ : MulChar A ℂ} {r : GL a A ⧸ H → GL a A}
    {s : GL b A ⧸ K → GL b A} {Φ : Matrix a (b ⊕ a) A → ℂ} {Ψ : Matrix (b ⊕ a) b A → ℂ} :
    (Φ, Ψ) ∈ sameSectionPairs χ r s ↔
      IsLocallyConstant Φ ∧ HasCompactSupport Φ ∧
      (∀ x, Φ x ≠ 0 → xᵀ ∈ unimodularFrames A (b ⊕ a) a) ∧
      IsLocallyConstant Ψ ∧ HasCompactSupport Ψ ∧
      (∀ y, Ψ y ≠ 0 → y ∈ unimodularFrames A (b ⊕ a) b) ∧
      ∀ k : GL (b ⊕ a) A, localSection r (fun g ↦ χ g.val.det) k⁻¹.val.toRows₂ᵀ (fun Z ↦ Φ Zᵀ) =
        χ k.val.det * localSection s (fun g ↦ χ g.val.det) k.val.toCols₁ Ψ := by
  have hΦ : LinearMap.funLeft ℂ ℂ transpose Φ = fun Z : Matrix (b ⊕ a) a A ↦ Φ Zᵀ :=
    funext (LinearMap.funLeft_apply ℂ ℂ transpose Φ)
  rw [← hΦ]
  -- Membership unfolds to the defining conditions of the carrier.
  exact Iff.rfl

/-- Translation by `g ∈ GL (b ⊕ a) A` preserves the same-section pairs: with `(Φ, Ψ)` the pair
`(χ (det g) • (x ↦ Φ (x * g)), y ↦ Ψ (g⁻¹ * y))` is one. -/
theorem sameSectionPairs.translate_mem [IsTopologicalRing A] {χ : MulChar A ℂ}
    {r : GL a A ⧸ H → GL a A} {s : GL b A ⧸ K → GL b A} {Φ : Matrix a (b ⊕ a) A → ℂ}
    {Ψ : Matrix (b ⊕ a) b A → ℂ} (h : (Φ, Ψ) ∈ sameSectionPairs χ r s) (g : GL (b ⊕ a) A) :
    (χ g.val.det • fun x ↦ Φ (x * g.val), fun y ↦ Ψ (g⁻¹.val * y)) ∈
      sameSectionPairs χ r s := by
  obtain ⟨hΦl, hΦc, hΦs, hΨl, hΨc, hΨs, hmatch⟩ := mem_sameSectionPairs_iff.mp h
  -- Right multiplication by `g` and left multiplication by `g⁻¹` have continuous inverses.
  have hΦg : HasCompactSupport fun x ↦ Φ (x * g.val) :=
    hΦc.comp_of_leftInverse (continuous_id.matrix_mul continuous_const)
      (continuous_id.matrix_mul continuous_const) (f' := (· * g⁻¹.val))
      fun x ↦ by simp [Matrix.mul_assoc]
  have hΨg : HasCompactSupport fun y ↦ Ψ (g⁻¹.val * y) :=
    hΨc.comp_of_leftInverse (continuous_const.matrix_mul continuous_id)
      (continuous_const.matrix_mul continuous_id) (f' := (g.val * ·))
      fun y ↦ by simp [← Matrix.mul_assoc]
  -- A left inverse `L` of `(x g)ᵀ` gives the left inverse `L gᵀ` of `xᵀ`.
  have hΦgs (x : Matrix a (b ⊕ a) A) (hx : Φ (x * g.val) ≠ 0) :
      xᵀ ∈ unimodularFrames A (b ⊕ a) a := by
    obtain ⟨L, hL⟩ := mem_unimodularFrames_iff.mp (hΦs _ hx)
    refine mem_unimodularFrames_iff.mpr ⟨L * g.valᵀ, ?_⟩
    rwa [transpose_mul, ← Matrix.mul_assoc] at hL
  refine mem_sameSectionPairs_iff.mpr ⟨(hΦl.comp_continuous
    (continuous_id.matrix_mul continuous_const)).comp (χ g.val.det • ·),
    hΦg.mono (Function.support_const_smul_subset _ _),
    fun x hx ↦ hΦgs x (right_ne_zero_of_smul (by rwa [Pi.smul_apply] at hx)),
    hΨl.comp_continuous (continuous_const.matrix_mul continuous_id), hΨg, fun y hy ↦ ?_, fun k ↦ ?_⟩
  · -- `y = g (g⁻¹ y)`, and left multiplication by `g` preserves frames.
    simpa [← Matrix.mul_assoc] using mul_mem_unimodularFrames g (hΨs _ hy)
  · -- The identity at `k` is `χ (det g)` times the identity of `(Φ, Ψ)` at `g⁻¹ k`.
    have hrows : k⁻¹.val.toRows₂ * g.val = (g⁻¹ * k)⁻¹.val.toRows₂ := by
      rw [GeneralLinearGroup.toRows₂_coe_mul_inv_rev, inv_inv]
    have hcols : g⁻¹.val * k.val.toCols₁ = (g⁻¹ * k).val.toCols₁ := by
      rw [Units.val_mul, toCols₁_mul]
    have hdet : χ g.val.det * χ (g⁻¹ * k).val.det = χ k.val.det := by
      rw [← map_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel_left]
    calc localSection r (fun g ↦ χ g.val.det) k⁻¹.val.toRows₂ᵀ
          (fun Z ↦ (χ g.val.det • fun x ↦ Φ (x * g.val)) Zᵀ)
      _ = χ g.val.det * localSection r (fun g ↦ χ g.val.det) (g⁻¹ * k)⁻¹.val.toRows₂ᵀ
          (fun Z ↦ Φ Zᵀ) := by
        rw [← smul_eq_mul, ← map_smul]
        refine localSection_congr fun q ↦ ?_
        simp only [Pi.smul_apply, ← hrows, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = χ k.val.det * localSection s (fun g ↦ χ g.val.det) (g⁻¹ * k).val.toCols₁ Ψ := by
        rw [hmatch, ← mul_assoc, hdet]
      _ = χ k.val.det * localSection s (fun g ↦ χ g.val.det) k.val.toCols₁
          (fun y ↦ Ψ (g⁻¹.val * y)) := by
        congr 1
        refine localSection_congr fun q ↦ ?_
        rw [← hcols, Matrix.mul_assoc]

end SameSection

section LinearFactor

variable {A a b : Type*} [CommRing A] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

variable [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] {H : Subgroup (GL a A)}

/-- Left multiplication by `gᵀ`, for `g ∈ GL a A`, as a homeomorphism of the `a × (b ⊕ a)` matrices
`x` such that `xᵀ` has a left inverse. -/
private def transposeMulHomeomorph (g : GL a A) :
    {x : Matrix a (b ⊕ a) A | xᵀ ∈ unimodularFrames A (b ⊕ a) a} ≃ₜ
      {x : Matrix a (b ⊕ a) A | xᵀ ∈ unimodularFrames A (b ⊕ a) a} where
  toFun x := ⟨g.valᵀ * x.val, by
    simpa [transpose_mul] using mul_units_mem_unimodularFrames x.property g⟩
  invFun x := ⟨g⁻¹.valᵀ * x.val, by
    simpa [transpose_mul] using mul_units_mem_unimodularFrames x.property g⁻¹⟩
  left_inv x := Subtype.ext <| by simp [← Matrix.mul_assoc, ← transpose_mul]
  right_inv x := Subtype.ext <| by simp [← Matrix.mul_assoc, ← transpose_mul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [T2Space A] [DecidableEq b] in
/-- If every frame `Z` has a coset `q` with `Z * (r q)⁻¹` in the open set `P` of frames, the
`a × (b ⊕ a)` matrices `x` such that `xᵀ` has a left inverse form an open set, the union of the
open sets `{x | xᵀ * (r q)⁻¹ ∈ P}`. -/
private theorem isOpen_setOf_transpose_mem_unimodularFrames {r : GL a A ⧸ H → GL a A}
    {P : Set (Matrix (b ⊕ a) a A)} (hP : IsOpen P) (hPS : P ⊆ unimodularFrames A (b ⊕ a) a)
    (h_coset : ∀ Z ∈ unimodularFrames A (b ⊕ a) a, ∃ q, Z * (r q)⁻¹.val ∈ P) :
    IsOpen {x : Matrix a (b ⊕ a) A | xᵀ ∈ unimodularFrames A (b ⊕ a) a} := by
  have h : {x : Matrix a (b ⊕ a) A | xᵀ ∈ unimodularFrames A (b ⊕ a) a} =
      ⋃ q, {x | xᵀ * (r q)⁻¹.val ∈ P} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨h_coset _, fun ⟨q, hq⟩ ↦ ?_⟩
    simpa [Matrix.mul_assoc] using mul_units_mem_unimodularFrames (hPS hq) (r q)
  rw [h]
  exact isOpen_iUnion fun q ↦ hP.preimage (by fun_prop)

open LocallyConstant.compactlySupported in
omit [DecidableEq b] in
/-- Let `Λ` satisfy `χ (det g) • Λ (x ↦ Φ (g * x)) = Λ Φ` on locally constant, compactly supported
`Φ` vanishing unless `xᵀ` has a left inverse, and let these `x` form an open set `S`. Then `Λ` of
the extension by zero of test functions on `S` satisfies the same identity for translation by
`gᵀ`. -/
private theorem smul_apply_extendByZero_congrLeftₗ_transposeMulHomeomorph (χ : MulChar A ℂ)
    {M : Type*} [AddCommMonoid M] [Module ℂ M] (Λ : (Matrix a (b ⊕ a) A → ℂ) →ₗ[ℂ] M)
    (hΛ : ∀ (g : GL a A) (Φ : Matrix a (b ⊕ a) A → ℂ), IsLocallyConstant Φ →
      HasCompactSupport Φ → (∀ x, Φ x ≠ 0 → xᵀ ∈ unimodularFrames A (b ⊕ a) a) →
      χ g.val.det • Λ (fun x ↦ Φ (g.val * x)) = Λ Φ)
    (hS : IsOpen {x : Matrix a (b ⊕ a) A | xᵀ ∈ unimodularFrames A (b ⊕ a) a}) (g : GL a A)
    (f : LocallyConstant.compactlySupported ℂ
      {x : Matrix a (b ⊕ a) A | xᵀ ∈ unimodularFrames A (b ⊕ a) a} ℂ) :
    χ g.val.det • Λ (extendByZero ℂ ℂ hS (congrLeftₗ ℂ ℂ (transposeMulHomeomorph g).symm f)).val =
      Λ (extendByZero ℂ ℂ hS f).val := by
  let g' : GL a A := (GeneralLinearGroup.transposeMulEquiv _ g).unop
  have hg' : g'.val = g.valᵀ := GeneralLinearGroup.coe_unop_transposeMulEquiv _ g
  have hS_mul {x : Matrix a (b ⊕ a) A} : (g.valᵀ * x)ᵀ ∈ unimodularFrames A (b ⊕ a) a ↔
      xᵀ ∈ unimodularFrames A (b ⊕ a) a :=
    ⟨fun h ↦ by simpa [transpose_mul, Matrix.mul_assoc] using mul_units_mem_unimodularFrames h g⁻¹,
      fun h ↦ by simpa [transpose_mul] using mul_units_mem_unimodularFrames h g⟩
  -- Pulling back along the homeomorphism is translation by `g' = gᵀ` of the extension by zero.
  have h : ⇑(extendByZero ℂ ℂ hS (congrLeftₗ ℂ ℂ (transposeMulHomeomorph g).symm f)).val =
      fun x ↦ (extendByZero ℂ ℂ hS f).val (g'.val * x) := by
    funext x
    by_cases hx : xᵀ ∈ unimodularFrames A (b ⊕ a) a
    · rw [extendByZero_apply_coe hS _ ⟨x, hx⟩, hg', extendByZero_apply_coe hS _ ⟨_, hS_mul.mpr hx⟩]
      simp [transposeMulHomeomorph]
    · rw [extendByZero_apply_of_notMem hS _ hx,
        extendByZero_apply_of_notMem hS _ (by rwa [hg', Set.mem_ofPred_eq, hS_mul])]
  have hf := LocallyConstant.mem_compactlySupported.1 (extendByZero ℂ ℂ hS f).property
  rw [h]
  simpa [hg', det_transpose] using hΛ g' _ (LocallyConstant.isLocallyConstant _) hf
    fun x hx ↦ by_contra fun h ↦ hx (extendByZero_apply_of_notMem hS f h)

open LocallyConstant.compactlySupported in
omit [DecidableEq b] in
/-- Let `P` be a closed and open set of frames such that every frame `Z` has exactly one coset `q`
with `Z * (r q)⁻¹ ∈ P`, and let `Λ` satisfy `χ (det g) • Λ (x ↦ Φ (g * x)) = Λ Φ` on locally
constant, compactly supported `Φ` vanishing unless `xᵀ` has a left inverse. Then for such `Φ`, at
every `x` with `xᵀ ∈ P` only finitely many `Φ ((r q)ᵀ * x)` are nonzero, and `Λ Φ` is `Λ` of the
weighted sum `∑ᶠ q, χ (det (r q)) * Φ ((r q)ᵀ * x)` on `xᵀ ∈ P`, extended by zero. This is
`LocallyConstant.compactlySupported.comp_weightedSumRestrict_of_equivariant` on the open set `S`
of such `x`, partitioned by the translates of `{x | xᵀ ∈ P}` under left multiplication by
`(r q)ᵀ`. -/
private theorem apply_indicator_finsum_eq (χ : MulChar A ℂ) {r : GL a A ⧸ H → GL a A}
    {P : Set (Matrix (b ⊕ a) a A)} (hP : IsClopen P) (hPS : P ⊆ unimodularFrames A (b ⊕ a) a)
    (h_coset : ∀ Z ∈ unimodularFrames A (b ⊕ a) a, ∃! q, Z * (r q)⁻¹.val ∈ P)
    {M : Type*} [AddCommMonoid M] [Module ℂ M] (Λ : (Matrix a (b ⊕ a) A → ℂ) →ₗ[ℂ] M)
    (hΛ : ∀ (g : GL a A) (Φ : Matrix a (b ⊕ a) A → ℂ), IsLocallyConstant Φ →
      HasCompactSupport Φ → (∀ x, Φ x ≠ 0 → xᵀ ∈ unimodularFrames A (b ⊕ a) a) →
      χ g.val.det • Λ (fun x ↦ Φ (g.val * x)) = Λ Φ)
    {Φ : Matrix a (b ⊕ a) A → ℂ} (hΦl : IsLocallyConstant Φ) (hΦc : HasCompactSupport Φ)
    (hΦs : ∀ x, Φ x ≠ 0 → xᵀ ∈ unimodularFrames A (b ⊕ a) a) :
    (∀ x, xᵀ ∈ P → (Function.support fun q ↦ χ (r q).val.det * Φ ((r q).valᵀ * x)).Finite) ∧
      Λ ({x | xᵀ ∈ P}.indicator fun x ↦ ∑ᶠ q, χ (r q).val.det * Φ ((r q).valᵀ * x)) = Λ Φ := by
  classical
  let S : Set (Matrix a (b ⊕ a) A) := {x | xᵀ ∈ unimodularFrames A (b ⊕ a) a}
  have hS : IsOpen S := isOpen_setOf_transpose_mem_unimodularFrames hP.isOpen hPS
    fun Z hZ ↦ (h_coset Z hZ).exists
  let e (q) : S ≃ₜ S := transposeMulHomeomorph (r q)
  let U : Set S := {x | x.valᵀ ∈ P}
  have hU : IsClopen U := hP.preimage (by fun_prop)
  have hmem (q) (x : S) : x ∈ e q '' U ↔ x.valᵀ * (r q)⁻¹.val ∈ P := by
    rw [Homeomorph.image_eq_preimage_symm]
    simp [U, e, transposeMulHomeomorph, transpose_mul]
  have hdisj : Pairwise fun i j ↦ Disjoint (e i '' U) (e j '' U) := fun i j hij ↦
    Set.disjoint_left.mpr fun x hi hj ↦
      hij ((h_coset _ x.property).unique ((hmem i x).mp hi) ((hmem j x).mp hj))
  have hcover (x : S) : ∃ q, x ∈ e q '' U :=
    (h_coset _ x.property).exists.imp fun q ↦ (hmem q x).mpr
  -- `Λ` of the extension by zero of test functions on `S` is equivariant.
  let ΛS : LocallyConstant.compactlySupported ℂ S ℂ →ₗ[ℂ] M :=
    Λ ∘ₗ FunLike.coeLinearMap ℂ (LocallyConstant _ ℂ) ∘ₗ
      (LocallyConstant.compactlySupported ℂ _ ℂ).subtype ∘ₗ extendByZero ℂ ℂ hS
  have hfactor := comp_weightedSumRestrict_of_equivariant hU e hdisj hcover
    (fun q ↦ χ (r q).val.det) ΛS fun q f ↦
      smul_apply_extendByZero_congrLeftₗ_transposeMulHomeomorph χ Λ hΛ hS (r q) f
  -- `Φ` is the extension by zero of a test function `fΦ` on `S`.
  obtain ⟨fΦ, hfΦ⟩ := (exact_extendByZero_restrict (R := ℂ) (M := ℂ) hS
    ⟨⟨Φ, hΦl⟩, LocallyConstant.mem_compactlySupported.2 hΦc⟩).mp <|
      LocallyConstant.compactlySupported.ext fun x ↦ by
        simpa using not_imp_comm.mp (hΦs x) x.property
  have hfΦ' (x : S) : (fΦ : LocallyConstant S ℂ) x = Φ x := by
    simpa using DFunLike.congr_fun (congrArg Subtype.val hfΦ) (x : Matrix a (b ⊕ a) A)
  refine ⟨fun x hx ↦ (hasFiniteSupport_restrict_congrLeftₗ (R := ℂ) hU e hdisj hcover fΦ).subset
    fun q hq h0 ↦ right_ne_zero_of_mul hq ?_, ?_⟩
  · -- The `q`th slice of `fΦ` takes the value `Φ ((r q)ᵀ * x)` at `x`.
    simpa [e, transposeMulHomeomorph, hfΦ'] using
      DFunLike.congr_fun (congrArg Subtype.val h0) ⟨⟨x, hPS hx⟩, hx⟩
  have hind : ⇑(extendByZero ℂ ℂ hS (extendByZero ℂ ℂ hU.isOpen (weightedSumRestrict hU e hdisj
      hcover (fun q ↦ χ (r q).val.det) fΦ))).val =
      {x | xᵀ ∈ P}.indicator fun x ↦ ∑ᶠ q, χ (r q).val.det * Φ ((r q).valᵀ * x) := by
    funext x
    by_cases hx : x ∈ {x : Matrix a (b ⊕ a) A | xᵀ ∈ P}
    · rw [Set.indicator_of_mem hx, extendByZero_apply_coe hS _ ⟨x, hPS hx⟩,
        extendByZero_apply_coe hU.isOpen _ ⟨⟨x, hPS hx⟩, hx⟩, weightedSumRestrict_apply]
      simp [e, transposeMulHomeomorph, hfΦ']
    rw [Set.indicator_of_notMem hx]
    by_cases hxS : x ∈ S
    · -- `⟨x, hxS⟩ ∈ U` and `x ∈ {x | xᵀ ∈ P}` both unfold to `xᵀ ∈ P`.
      rw [extendByZero_apply_coe hS _ ⟨x, hxS⟩, extendByZero_apply_of_notMem hU.isOpen _ hx]
    · exact extendByZero_apply_of_notMem hS _ hxS
  simpa [ΛS, hind, hfΦ] using LinearMap.congr_fun hfactor fΦ

variable {K : Subgroup (GL b A)}

/-- Let `O` be an open and compact subring of `A` with open units, finitely many maximal ideals
and the valuation pair property, as for the integers of a finite product of nonarchimedean local
fields. Let the representatives `r` of `GL a A ⧸ GL a O` have inverses that again represent every
left coset exactly once. Let `Λ` be a linear map of functions on `a × (b ⊕ a)` matrices with
`χ (det g) • Λ (x ↦ Φ (g * x)) = Λ Φ` for every `g ∈ GL a A` and every locally constant `Φ` with
compact support in the `x` such that `xᵀ` has a left inverse. Then some linear map `T` of `Ψ`
satisfies `T Ψ = Λ Φ` for all same-section pairs `(Φ, Ψ)`. -/
theorem sameSectionPairs.exists_linear_factor {O : Subring A} [Finite (MaximalSpectrum O)]
    (hR : O.IsValuationPair) (hOo : IsOpen (O : Set A)) (hOc : IsCompact (O : Set A))
    (hU : IsOpen {u : O | IsUnit u}) (χ : MulChar A ℂ)
    {r : GL a A ⧸ (GeneralLinearGroup.map (n := a) O.subtype).range → GL a A}
    (hr_inv : Function.Bijective fun q ↦
      (QuotientGroup.mk (r q)⁻¹ : GL a A ⧸ (GeneralLinearGroup.map (n := a) O.subtype).range))
    (s : GL b A ⧸ K → GL b A) {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (Λ : (Matrix a (b ⊕ a) A → ℂ) →ₗ[ℂ] M)
    (hΛ : ∀ (g : GL a A) (Φ : Matrix a (b ⊕ a) A → ℂ), IsLocallyConstant Φ →
      HasCompactSupport Φ → (∀ x, Φ x ≠ 0 → xᵀ ∈ unimodularFrames A (b ⊕ a) a) →
      χ g.val.det • Λ (fun x ↦ Φ (g.val * x)) = Λ Φ) :
    ∃ T : (Matrix (b ⊕ a) b A → ℂ) →ₗ[ℂ] M, ∀ (Φ : Matrix a (b ⊕ a) A → ℂ)
      (Ψ : Matrix (b ⊕ a) b A → ℂ), (Φ, Ψ) ∈ sameSectionPairs χ r s → T Ψ = Λ Φ := by
  classical
  let P : Set (Matrix (b ⊕ a) a A) :=
    (fun U : Matrix (b ⊕ a) a O ↦ U.map O.subtype) '' unimodularFrames O (b ⊕ a) a
  have hP : IsClopen P := isClopen_image_map_unimodularFrames hOo hOc hU
  -- A row block `x` with primitive transpose is the last rows of the inverse of some `k x`.
  have h_rows (x : Matrix a (b ⊕ a) A) (hx : xᵀ ∈ P) : ∃ k : GL (b ⊕ a) A, k⁻¹.val.toRows₂ = x := by
    obtain ⟨U, hU, hUx⟩ := hx
    obtain ⟨k, hk⟩ := Uᵀ.exists_toRows₂_inv_eq_of_transpose_mem_unimodularFrames
      (by rwa [transpose_transpose])
    refine ⟨GeneralLinearGroup.map O.subtype k, ?_⟩
    rw [← transpose_transpose x, ← hUx, ← transpose_map, ← hk]
    ext i j
    simp [toRows₂, ← map_inv]
  choose! k hk using h_rows
  -- `T Ψ` is `Λ` of the function on primitive `xᵀ = (last rows of (k x)⁻¹)ᵀ` read off from `Ψ`.
  let recover : (Matrix (b ⊕ a) b A → ℂ) →ₗ[ℂ] Matrix a (b ⊕ a) A → ℂ := LinearMap.pi fun x ↦
    if xᵀ ∈ P then χ (k x).val.det • localSection s (fun g ↦ χ g.val.det) (k x).val.toCols₁ else 0
  refine ⟨Λ ∘ₗ recover, fun Φ Ψ h ↦ ?_⟩
  obtain ⟨hΦl, hΦc, hΦs, -, -, -, h_match⟩ := mem_sameSectionPairs_iff.mp h
  obtain ⟨h_fin, h_eq⟩ := apply_indicator_finsum_eq χ hP
    (fun _ ⟨_, hU, hUx⟩ ↦ hUx ▸ O.subtype.map_mem_unimodularFrames hU)
    (fun Z hZ ↦ existsUnique_mul_inv_mem_image_map_unimodularFrames hR hr_inv hZ) Λ hΛ hΦl hΦc hΦs
  -- On primitive `xᵀ` the recovered function is the local section of `Φ`, a finite sum.
  have h_recover : recover Ψ =
      {x | xᵀ ∈ P}.indicator fun x ↦ ∑ᶠ q, χ (r q).val.det * Φ ((r q).valᵀ * x) := by
    funext x
    by_cases hx : xᵀ ∈ P
    · calc recover Ψ x
        _ = χ (k x).val.det * localSection s (fun g ↦ χ g.val.det) (k x).val.toCols₁ Ψ := by
          simp [recover, hx]
        _ = localSection r (fun g ↦ χ g.val.det) xᵀ (fun Z ↦ Φ Zᵀ) := by rw [← h_match, hk x hx]
        _ = _ := by
          rw [Set.indicator_of_mem (s := {x : Matrix a (b ⊕ a) A | xᵀ ∈ P}) hx, localSection_apply]
          simpa only [transpose_mul, transpose_transpose] using finsumExtension_apply _ (h_fin x hx)
    · simp [recover, hx]
  rw [LinearMap.comp_apply, h_recover, h_eq]

end LinearFactor

end TauCeti
