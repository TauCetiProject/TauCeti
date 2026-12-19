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
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameSection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic
public import TauCeti.LinearAlgebra.Dual.FinsumExtension
public import TauCeti.RingTheory.Valuation.Pair
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Frame
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Topology
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Coset
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Semilocal
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Primitive

/-!
# Local sections over cosets and same-section pairs

Let `H` be a subgroup of `GL b A` with representatives `r` of the left cosets `GL b A ⧸ H`. The
local section at an `m × b` matrix `X` (`Matrix.localSection`) is the linear functional of a
complex datum `Ψ` that is the coset sum `∑ᶠ q, χ (det r_q) * Ψ (X r_q)` whenever only finitely
many summands are nonzero. It is defined on all data through a linear extension of finitely
supported sums (`TauCeti.finsumExtension`).

Write `n = b ⊕ a`. For `k ∈ GL n A`, let `x_k` be the last rows of `k⁻¹` and `y_k` the first
columns of `k`. A same-section pair (`Matrix.sameSectionPairs`) is a pair `(Φ, Ψ)` of locally
constant, compactly supported functions, `Φ` on `a × n` matrices vanishing unless `xᵀ` has a left
inverse and `Ψ` on `n × b` matrices vanishing unless `y` has one, such that the local section of
`y ↦ Φ yᵀ` at `x_kᵀ` is `χ (det k)` times the local section of `Ψ` at `y_k` for every `k`.

## Main results

* `Matrix.sameSectionPairs`: the same-section pairs form a complex vector space.
* `Matrix.sameSectionPairs.translate_mem`: they are stable under the translation
  `(Φ, Ψ) ↦ (x ↦ χ (det g) Φ (x g), y ↦ Ψ (g⁻¹ y))` for `g ∈ GL n A`.
* `Matrix.sameSectionPairs.exists_linear_factor`: over the integers `O` of `A`, as for a finite
  product of nonarchimedean local fields, a linear map `Λ` of `Φ` with
  `χ (det g) Λ (x ↦ Φ (g x)) = Λ Φ` for `g ∈ GL a A` is, on same-section pairs, a linear map of
  `Ψ`. This needs representatives whose inverses also represent every left coset once, as
  symmetric representatives do (`Subring.IsValuationPair.exists_isSymm_cosetRep_bijective_inv`).
* `Matrix.existsUnique_mul_inv_mem_image_map_unimodularFrames`: over a valuation pair `O ⊆ A`, with
  such representatives `r`, a matrix `Z` with a left inverse has exactly one coset `q` making
  `Z * (r q)⁻¹` primitive.

## Formalization source

Ported from `leanprover-community/riemann-hypothesis` at `bc0e48a9c6`,
`src/New/Determinant/Exchange/MatchingPartners.lean` (`New.localSection`, `New.sameSectionPairs`,
`New.sameSectionPairs.translate_mem`, `New.sameSectionPairs.exists_linear_factor`), Apache 2.0,
which descends from `lsernau/grh-lean`. The representatives are explicit parameters here, as for
`Matrix.frameSection`, where the source fixes one choice of them.
-/

public section

open Matrix

namespace Matrix

open TauCeti (unimodularFrames mem_unimodularFrames_iff finsumExtension finsumExtension_apply)

section LocalSection

variable {A m n : Type*} [CommRing A] [Fintype n] [DecidableEq n] {H : Subgroup (GL n A)}

/-- The local section at `X`, for representatives `r` of the left cosets of `H` and a character
`χ`: the linear functional of a datum `Ψ` given by `TauCeti.finsumExtension` of
`q ↦ χ (det (r q)) * Ψ (X * r q)`. With finitely many nonzero terms it is the weighted coset sum
`Matrix.frameSection` (`Matrix.localSection_eq_frameSection`). -/
noncomputable def localSection (r : GL n A ⧸ H → GL n A) (χ : MulChar A ℂ) (X : Matrix m n A) :
    (Matrix m n A → ℂ) →ₗ[ℂ] ℂ :=
  finsumExtension ℂ _ ∘ₗ LinearMap.pi fun q ↦ χ (r q).val.det • LinearMap.proj (X * (r q).val)

/-- The local section is the extension of the sum of the weighted values at `X * r q`. -/
theorem localSection_apply (r : GL n A ⧸ H → GL n A) (χ : MulChar A ℂ) (X : Matrix m n A)
    (Ψ : Matrix m n A → ℂ) :
    localSection r χ X Ψ = finsumExtension ℂ _ fun q ↦ χ (r q).val.det * Ψ (X * (r q).val) :=
  -- Both sides unfold to the same composite of linear maps.
  (rfl)

/-- With finitely many nonzero summands, the local section is the weighted coset sum. -/
theorem localSection_eq_frameSection (r : GL n A ⧸ H → GL n A) (χ : MulChar A ℂ)
    (X : Matrix m n A) (Ψ : Matrix m n A → ℂ)
    (h : (Function.support fun q ↦ χ (r q).val.det * Ψ (X * (r q).val)).Finite) :
    localSection r χ X Ψ = X.frameSection r (fun g ↦ χ g.val.det) Ψ := by
  rw [localSection_apply, finsumExtension_apply _ h, frameSection_def]

/-- Two local sections agree when their data agree at every translated frame. -/
theorem localSection_congr {r : GL n A ⧸ H → GL n A} {χ : MulChar A ℂ} {X X' : Matrix m n A}
    {Ψ Ψ' : Matrix m n A → ℂ} (h : ∀ q, Ψ (X * (r q).val) = Ψ' (X' * (r q).val)) :
    localSection r χ X Ψ = localSection r χ X' Ψ' := by
  simp only [localSection_apply, h]

end LocalSection

section SameSection

variable {A a b : Type*} [CommRing A] [TopologicalSpace A] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] {H : Subgroup (GL a A)} {K : Subgroup (GL b A)}

/-- The same-section pairs of a character `χ`, for representatives `r` of `GL a A ⧸ H` and `s` of
`GL b A ⧸ K`: pairs `(Φ, Ψ)` of locally constant, compactly supported functions, `Φ` on
`a × (b ⊕ a)` matrices vanishing unless `xᵀ` has a left inverse and `Ψ` on `(b ⊕ a) × b` matrices
vanishing unless `y` has a left inverse, such that for every `k ∈ GL (b ⊕ a) A` the local section
of `y ↦ Φ yᵀ` at the transposed last rows of `k⁻¹` is `χ (det k)` times the local section of `Ψ`
at the first columns of `k`. -/
noncomputable def sameSectionPairs (χ : MulChar A ℂ) (r : GL a A ⧸ H → GL a A)
    (s : GL b A ⧸ K → GL b A) :
    Submodule ℂ ((Matrix a (b ⊕ a) A → ℂ) × (Matrix (b ⊕ a) b A → ℂ)) where
  carrier := {p | IsLocallyConstant p.1 ∧ HasCompactSupport p.1 ∧
    (∀ x, p.1 x ≠ 0 → xᵀ ∈ unimodularFrames A (b ⊕ a) a) ∧
    IsLocallyConstant p.2 ∧ HasCompactSupport p.2 ∧
    (∀ y, p.2 y ≠ 0 → y ∈ unimodularFrames A (b ⊕ a) b) ∧
    ∀ k : GL (b ⊕ a) A, localSection r χ k⁻¹.val.toRows₂ᵀ (fun Z ↦ p.1 Zᵀ) =
      χ k.val.det * localSection s χ k.val.toCols₁ p.2}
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
    · have hsum : (fun Z : Matrix (b ⊕ a) a A ↦ (Φ + Φ') Zᵀ) =
          (fun Z ↦ Φ Zᵀ) + fun Z ↦ Φ' Zᵀ := by
        funext Z
        simp only [Pi.add_apply]
      simp only [Prod.mk_add_mk, hsum, map_add, h k, h' k, mul_add]
  zero_mem' := by
    refine ⟨IsLocallyConstant.const 0, HasCompactSupport.zero, fun _ h ↦ (h rfl).elim,
      IsLocallyConstant.const 0, HasCompactSupport.zero, fun _ h ↦ (h rfl).elim, fun k ↦ ?_⟩
    have h0 : (fun Z : Matrix (b ⊕ a) a A ↦ (0 : Matrix a (b ⊕ a) A → ℂ) Zᵀ) = 0 := rfl
    simp only [Prod.fst_zero, Prod.snd_zero, h0, map_zero, mul_zero]
  smul_mem' := by
    rintro c ⟨Φ, Ψ⟩ ⟨hΦl, hΦc, hΦs, hΨl, hΨc, hΨs, h⟩
    refine ⟨hΦl.comp (c • ·), hΦc.smul_left,
      fun x hx ↦ hΦs x fun h ↦ hx (by simp [show Φ x = 0 from h]), hΨl.comp (c • ·),
      hΨc.smul_left, fun y hy ↦ hΨs y fun h ↦ hy (by simp [show Ψ y = 0 from h]), fun k ↦ ?_⟩
    have hsmul : (fun Z : Matrix (b ⊕ a) a A ↦ (c • Φ) Zᵀ) = c • fun Z ↦ Φ Zᵀ := rfl
    simp only [Prod.smul_mk, hsmul, map_smul, h k, smul_eq_mul, mul_left_comm c]

/-- Membership in the same-section pairs, spelled out. -/
theorem mem_sameSectionPairs_iff {χ : MulChar A ℂ} {r : GL a A ⧸ H → GL a A}
    {s : GL b A ⧸ K → GL b A} {Φ : Matrix a (b ⊕ a) A → ℂ} {Ψ : Matrix (b ⊕ a) b A → ℂ} :
    (Φ, Ψ) ∈ sameSectionPairs χ r s ↔
      IsLocallyConstant Φ ∧ HasCompactSupport Φ ∧
      (∀ x, Φ x ≠ 0 → xᵀ ∈ unimodularFrames A (b ⊕ a) a) ∧
      IsLocallyConstant Ψ ∧ HasCompactSupport Ψ ∧
      (∀ y, Ψ y ≠ 0 → y ∈ unimodularFrames A (b ⊕ a) b) ∧
      ∀ k : GL (b ⊕ a) A, localSection r χ k⁻¹.val.toRows₂ᵀ (fun Z ↦ Φ Zᵀ) =
        χ k.val.det * localSection s χ k.val.toCols₁ Ψ :=
  Iff.rfl

/-- Translation by `g ∈ GL (b ⊕ a) A` preserves the same-section pairs: with `(Φ, Ψ)` the pair
`(x ↦ χ (det g) * Φ (x * g), y ↦ Ψ (g⁻¹ * y))` is one. -/
theorem sameSectionPairs.translate_mem [IsTopologicalRing A] {χ : MulChar A ℂ}
    {r : GL a A ⧸ H → GL a A} {s : GL b A ⧸ K → GL b A} {Φ : Matrix a (b ⊕ a) A → ℂ}
    {Ψ : Matrix (b ⊕ a) b A → ℂ} (h : (Φ, Ψ) ∈ sameSectionPairs χ r s) (g : GL (b ⊕ a) A) :
    (fun x ↦ χ g.val.det * Φ (x * g.val), fun y ↦ Ψ (g⁻¹.val * y)) ∈ sameSectionPairs χ r s := by
  obtain ⟨hΦl, hΦc, hΦs, hΨl, hΨc, hΨs, hmatch⟩ := h
  -- Right multiplication by `g` and left multiplication by `g⁻¹` are homeomorphisms.
  let eΦ : Matrix a (b ⊕ a) A ≃ₜ Matrix a (b ⊕ a) A :=
    { toFun := (· * g.val)
      invFun := (· * g⁻¹.val)
      left_inv := fun x ↦ by simp [Matrix.mul_assoc]
      right_inv := fun x ↦ by simp [Matrix.mul_assoc]
      continuous_toFun := continuous_id.matrix_mul continuous_const
      continuous_invFun := continuous_id.matrix_mul continuous_const }
  let eΨ : Matrix (b ⊕ a) b A ≃ₜ Matrix (b ⊕ a) b A :=
    { toFun := (g⁻¹.val * ·)
      invFun := (g.val * ·)
      left_inv := fun y ↦ by simp [← Matrix.mul_assoc]
      right_inv := fun y ↦ by simp [← Matrix.mul_assoc]
      continuous_toFun := continuous_const.matrix_mul continuous_id
      continuous_invFun := continuous_const.matrix_mul continuous_id }
  refine ⟨(hΦl.comp_continuous eΦ.continuous).comp (χ g.val.det * ·),
    (hΦc.comp_homeomorph eΦ).mul_left, fun x hx ↦ ?_, hΨl.comp_continuous eΨ.continuous,
    hΨc.comp_homeomorph eΨ, fun y hy ↦ ?_, fun k ↦ ?_⟩
  · -- A left inverse `L` of `(x g)ᵀ` gives the left inverse `L gᵀ` of `xᵀ`.
    obtain ⟨L, hL⟩ := mem_unimodularFrames_iff.mp (hΦs _ (right_ne_zero_of_mul hx))
    refine mem_unimodularFrames_iff.mpr ⟨L * g.valᵀ, ?_⟩
    rwa [transpose_mul, ← Matrix.mul_assoc] at hL
  · -- `y = g (g⁻¹ y)`, and left multiplication by `g` preserves frames.
    simpa [← Matrix.mul_assoc] using TauCeti.mul_mem_unimodularFrames g (hΨs _ hy)
  · -- The identity at `k` is `χ (det g)` times the identity of `(Φ, Ψ)` at `g⁻¹ k`.
    have hrows : k⁻¹.val.toRows₂ * g.val = (g⁻¹ * k)⁻¹.val.toRows₂ := by
      rw [GeneralLinearGroup.toRows₂_coe_mul_inv_rev, inv_inv]
    have hcols : g⁻¹.val * k.val.toCols₁ = (g⁻¹ * k).val.toCols₁ := by
      rw [Units.val_mul, toCols₁_mul]
    have hdet : χ g.val.det * χ (g⁻¹ * k).val.det = χ k.val.det := by
      rw [← map_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel_left]
    have hsmul : (fun Z : Matrix (b ⊕ a) a A ↦ χ g.val.det * Φ (Zᵀ * g.val)) =
        χ g.val.det • fun Z ↦ Φ (Zᵀ * g.val) := rfl
    calc localSection r χ k⁻¹.val.toRows₂ᵀ (fun Z ↦ χ g.val.det * Φ (Zᵀ * g.val))
      _ = χ g.val.det * localSection r χ (g⁻¹ * k)⁻¹.val.toRows₂ᵀ (fun Z ↦ Φ Zᵀ) := by
        rw [hsmul, map_smul, smul_eq_mul]
        congr 1
        refine localSection_congr fun q ↦ ?_
        simp only [← hrows, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = χ k.val.det * localSection s χ (g⁻¹ * k).val.toCols₁ Ψ := by
        rw [hmatch, ← mul_assoc, hdet]
      _ = χ k.val.det * localSection s χ k.val.toCols₁ (fun y ↦ Ψ (g⁻¹.val * y)) := by
        congr 1
        refine localSection_congr fun q ↦ ?_
        rw [← hcols, Matrix.mul_assoc]

end SameSection

section PrimitiveCoset

variable {A n p : Type*} [CommRing A] [Fintype n] [Fintype p] [DecidableEq p]

/-- Let `O ⊆ A` be a valuation pair and let the representatives `r` of `GL p A ⧸ GL p O` have
inverses that again represent every left coset exactly once. Then for every `n × p` matrix `Z`
with a left inverse over `A`, exactly one coset `q` makes `Z * (r q)⁻¹` primitive, the image of a
unimodular frame over `O`. -/
theorem existsUnique_mul_inv_mem_image_map_unimodularFrames {O : Subring A}
    (hR : O.IsValuationPair)
    {r : GL p A ⧸ (GeneralLinearGroup.map (n := p) O.subtype).range → GL p A}
    (hr_inv : Function.Bijective fun q ↦
      (QuotientGroup.mk (r q)⁻¹ : GL p A ⧸ (GeneralLinearGroup.map (n := p) O.subtype).range))
    {Z : Matrix n p A} (hZ : Z ∈ unimodularFrames A n p) :
    ∃! q, Z * (r q)⁻¹.val ∈ (fun U : Matrix n p O ↦ U.map O.subtype) '' unimodularFrames O n p := by
  obtain ⟨L, hL⟩ := mem_unimodularFrames_iff.mp hZ
  obtain ⟨u, -, Y, N, hNY, hu⟩ := hR.exists_blockTriangular_mul_eq_map (fun _ : p ↦ (0 : ℕ)) hL
  have hY : Y ∈ unimodularFrames O n p := mem_unimodularFrames_iff.mpr ⟨N, hNY⟩
  -- `Z g` is primitive exactly for `g` in the coset of `u`.
  have key (g : GL p A) : Z * g.val ∈ (fun U : Matrix n p O ↦ U.map O.subtype) ''
      unimodularFrames O n p ↔
        (g : GL p A ⧸ (GeneralLinearGroup.map (n := p) O.subtype).range) = u := by
    rw [← TauCeti.exists_mem_unimodularFrames_mul_eq_map_iff_mk_eq_mk O.subtype_injective hY hu]
    simp only [Set.mem_image]
    exact ⟨fun ⟨B, hB, h⟩ ↦ ⟨B, hB, h.symm⟩, fun ⟨B, hB, h⟩ ↦ ⟨B, hB, h.symm⟩⟩
  obtain ⟨q, hq⟩ := hr_inv.2 u
  exact ⟨q, (key _).mpr hq, fun q' hq' ↦ hr_inv.1 (((key _).mp hq').trans hq.symm)⟩

end PrimitiveCoset

section LinearFactor

variable {A a b : Type*} [CommRing A] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Over a subring `O` with finitely many maximal ideals, a row block `x` whose transpose is
primitive, the image of a unimodular frame over `O`, is the last rows of the inverse of an
invertible matrix. -/
theorem exists_toRows₂_inv_eq_of_transpose_mem_image_map_unimodularFrames {O : Subring A}
    [Finite (MaximalSpectrum O)] {x : Matrix a (b ⊕ a) A}
    (hx : xᵀ ∈ (fun U : Matrix (b ⊕ a) a O ↦ U.map O.subtype) '' unimodularFrames O (b ⊕ a) a) :
    ∃ k : GL (b ⊕ a) A, k⁻¹.val.toRows₂ = x := by
  obtain ⟨U, hU, hUx⟩ := hx
  -- `U` is the last columns of some `g ∈ GL (b ⊕ a) O`; take `k⁻¹ = gᵀ`.
  rw [← TauCeti.orbit_submatrix_one Sum.inr_injective] at hU
  obtain ⟨g, hg⟩ := hU
  let gT : GL (b ⊕ a) O := (GeneralLinearGroup.transposeMulEquiv _ g).unop
  refine ⟨(GeneralLinearGroup.map O.subtype gT)⁻¹, ?_⟩
  rw [inv_inv, ← transpose_transpose x, ← hUx, ← hg]
  ext i j
  simp [gT, GeneralLinearGroup.smul_def, Matrix.mul_apply, Matrix.one_apply]

variable [TopologicalSpace A] {H : Subgroup (GL a A)}

omit [DecidableEq b] in
/-- Let `P` be a closed and open set of `(b ⊕ a) × a` matrices such that every frame `Z` has
exactly one coset `q` with `Z * (r q)⁻¹ ∈ P`. A locally constant `Φ` with compact support in the
`x` such that `xᵀ` has a left inverse is the sum, over a finite set `t` of cosets, of its
restrictions to the clopen sets `{x | xᵀ * (r q)⁻¹ ∈ P}`; at every `x` with `xᵀ ∈ P` the local
section of `y ↦ Φ yᵀ` is the sum over `t` of `χ (det (r q)) * Φ ((r q)ᵀ * x)`. -/
private theorem exists_finset_sum_indicator [IsTopologicalRing A] (χ : MulChar A ℂ)
    {r : GL a A ⧸ H → GL a A} {P : Set (Matrix (b ⊕ a) a A)} (hP : IsClopen P)
    (h_coset : ∀ Z ∈ unimodularFrames A (b ⊕ a) a, ∃! q, Z * (r q)⁻¹.val ∈ P)
    {Φ : Matrix a (b ⊕ a) A → ℂ} (hΦl : IsLocallyConstant Φ) (hΦc : HasCompactSupport Φ)
    (hΦs : ∀ x, Φ x ≠ 0 → xᵀ ∈ unimodularFrames A (b ⊕ a) a) :
    ∃ t : Finset (GL a A ⧸ H),
      Φ = ∑ q ∈ t, {x | xᵀ * (r q)⁻¹.val ∈ P}.indicator Φ ∧
      ∀ x, xᵀ ∈ P → localSection r χ xᵀ (fun Z ↦ Φ Zᵀ) =
        ∑ q ∈ t, χ (r q).val.det * Φ ((r q).valᵀ * x) := by
  classical
  let U (q) : Set (Matrix a (b ⊕ a) A) := {x | xᵀ * (r q)⁻¹.val ∈ P}
  have h_unique {x : Matrix a (b ⊕ a) A} (hx : Φ x ≠ 0) {q q'} (hq : x ∈ U q) (hq' : x ∈ U q') :
      q = q' :=
    (h_coset _ (hΦs x hx)).unique hq hq'
  -- Finitely many of the open sets `U q` cover the compact support of `Φ`.
  have hsupp : IsCompact (Function.support Φ) :=
    hΦc.isCompact.of_isClosed_subset (hΦl.isOpen_fiber 0).isClosed_compl (subset_tsupport Φ)
  obtain ⟨t, ht⟩ := hsupp.elim_finite_subcover U (fun q ↦ (hP.preimage (by fun_prop)).isOpen)
    fun x hx ↦ Set.mem_iUnion.2 (h_coset _ (hΦs x hx)).exists
  have h_cover {x : Matrix a (b ⊕ a) A} (hx : Φ x ≠ 0) : ∃ q ∈ t, x ∈ U q := by
    simpa using ht hx
  refine ⟨t, ?_, fun x hx ↦ ?_⟩
  · funext x
    by_cases hx : Φ x = 0
    · simp [Set.indicator_apply, hx]
    obtain ⟨q, hq, hxq⟩ := h_cover hx
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem q hq fun q' _ hq' ↦
      Set.indicator_of_notMem (fun h ↦ hq' (h_unique hx h hxq)) _]
    exact (Set.indicator_of_mem hxq _).symm
  -- A nonzero term at `q` puts `(xᵀ r q)ᵀ` in `U q`, so `q` is its unique coset, which is in `t`.
  have hsub : (Function.support fun q ↦ χ (r q).val.det * Φ (xᵀ * (r q).val)ᵀ) ⊆ t := by
    intro q hq
    have hne : Φ (xᵀ * (r q).val)ᵀ ≠ 0 := right_ne_zero_of_mul hq
    obtain ⟨q', hq', hxq'⟩ := h_cover hne
    have hxq : (xᵀ * (r q).val)ᵀ ∈ U q := by
      simpa [U, Matrix.mul_assoc] using hx
    rwa [h_unique hne hxq hxq']
  rw [localSection_apply, finsumExtension_apply _ ((t.finite_toSet).subset hsub),
    finsum_eq_sum_of_support_subset _ hsub]
  simp [transpose_mul]

variable [IsTopologicalRing A] [T2Space A] {K : Subgroup (GL b A)}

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
  choose! k hk using fun x (hx : xᵀ ∈ P) ↦
    exists_toRows₂_inv_eq_of_transpose_mem_image_map_unimodularFrames hx
  -- `T Ψ` is `Λ` of the function on primitive `xᵀ = (last rows of (k x)⁻¹)ᵀ` read off from `Ψ`.
  let recover : (Matrix (b ⊕ a) b A → ℂ) →ₗ[ℂ] Matrix a (b ⊕ a) A → ℂ := LinearMap.pi fun x ↦
    if xᵀ ∈ P then χ (k x).val.det • localSection s χ (k x).val.toCols₁ else 0
  refine ⟨Λ ∘ₗ recover, fun Φ Ψ h ↦ ?_⟩
  obtain ⟨hΦl, hΦc, hΦs, -, -, -, h_match⟩ := h
  obtain ⟨t, h_pieces, h_section⟩ := exists_finset_sum_indicator χ hP
    (fun Z hZ ↦ existsUnique_mul_inv_mem_image_map_unimodularFrames hR hr_inv hZ) hΦl hΦc hΦs
  let piece (q) : Matrix a (b ⊕ a) A → ℂ := {x | xᵀ * (r q)⁻¹.val ∈ P}.indicator Φ
  -- The recovered function is the sum of the pieces moved to primitive `xᵀ`.
  have h_recover : recover Ψ = ∑ q ∈ t, χ (r q).val.det • fun x ↦ piece q ((r q).valᵀ * x) := by
    funext x
    have h_moved (q) : piece q ((r q).valᵀ * x) = if xᵀ ∈ P then Φ ((r q).valᵀ * x) else 0 := by
      simp [piece, Set.indicator_apply, transpose_mul, Matrix.mul_assoc]
    by_cases hx : xᵀ ∈ P
    · calc recover Ψ x
        _ = χ (k x).val.det * localSection s χ (k x).val.toCols₁ Ψ := by simp [recover, hx]
        _ = localSection r χ xᵀ (fun Z ↦ Φ Zᵀ) := by rw [← h_match, hk x hx]
        _ = _ := by simp [h_section x hx, h_moved, hx, Finset.sum_apply]
    · simp [recover, hx, h_moved, Finset.sum_apply]
  -- Each moved piece is a translate by `(r q)ᵀ`, so `hΛ` moves it back.
  have h_piece (q) : χ (r q).val.det • Λ (fun x ↦ piece q ((r q).valᵀ * x)) = Λ (piece q) := by
    let g : GL a A := (GeneralLinearGroup.transposeMulEquiv _ (r q)).unop
    have hg : g.val = (r q).valᵀ := GeneralLinearGroup.coe_unop_transposeMulEquiv _ (r q)
    -- The underlying function of `LocallyConstant.indicator` is `Set.indicator`.
    have hl : IsLocallyConstant (piece q) :=
      (LocallyConstant.indicator ⟨Φ, hΦl⟩ (hP.preimage (by fun_prop))).isLocallyConstant
    have hc : HasCompactSupport (piece q) := by
      refine hΦc.mono ?_
      rw [Set.support_indicator]
      exact Set.inter_subset_right
    simpa [hg, det_transpose] using hΛ g (piece q) hl hc
      fun x hx ↦ hΦs x fun h ↦ hx (Set.indicator_apply_eq_zero.mpr fun _ ↦ h)
  calc (Λ ∘ₗ recover) Ψ
    _ = ∑ q ∈ t, χ (r q).val.det • Λ (fun x ↦ piece q ((r q).valᵀ * x)) := by
      simp only [LinearMap.comp_apply, h_recover, map_sum, map_smul]
    _ = ∑ q ∈ t, Λ (piece q) := Finset.sum_congr rfl fun q _ ↦ h_piece q
    _ = Λ Φ := by rw [← map_sum, ← h_pieces]

end LinearFactor

end Matrix
