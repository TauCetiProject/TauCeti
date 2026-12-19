/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Levi
import TauCeti.LinearAlgebra.Matrix.CoordinateSubspace

/-!
# The zero term along a coordinate frame

Let `V = (J, x)` be a framed hermitian space of signs `s` on `n`, `p` a decidable predicate on `n`,
and `D` an isotropic splitting of `V` over `V₀ = (J₀, x₀)` whose isotropic frame `k` is the
inclusion of the coordinate vectors `{i // p i}`. An element `g ∈ G(s)` is read in rational
coordinates `x g x⁻¹` (`TauCeti.FramedHermitianSpace.rationalCoords`), at the infinite and at the
finite places. If these coordinates preserve the span of `k` and agree with `ι (x₀ g₀ x₀⁻¹)` on
the core modulo that span, then `g` maps the adelic frame `x⁻¹ k` to `x⁻¹ k a`, with `a` the block
of `x g x⁻¹` on `{i // p i}`, and acts on the core modulo `k` by `g₀`. The parabolic law of the
zero term then gives `ev_D(ω(g) f) = χ_𝔸(det a)⁻¹ · ω₀(g₀) ev_D(f)`, with `χ_𝔸 = υ |·|^{−1/2}`
the adelic character of the Weil data. For integer weights `wt` and the coordinates of positive
weight: if `x g x⁻¹` agrees in the columns of positive weight with a matrix `C` that is the
identity at the entries `(i, l)` with `wt i ≤ min 0 (wt l)`, then `det a = det C`.

## Main definitions

* `TauCeti.FramedHermitianSpace.rationalCoords`: the rational coordinates `x g x⁻¹` of `g`.

## Main results

* `TauCeti.FramedHermitianSpace.rationalCoords_one`,
  `TauCeti.FramedHermitianSpace.rationalCoords_mul`: `g ↦ x g x⁻¹` is multiplicative.
* `TauCeti.IsotropicSplitting.smul_kVec_of_k_eq_submatrix_one`,
  `TauCeti.IsotropicSplitting.smul_coreVec_of_k_eq_submatrix_one`: `g` maps the adelic frame
  `x⁻¹ k` to `x⁻¹ k a` and acts on the core modulo `k` by `g₀`.
* `TauCeti.IsotropicSplitting.zeroTerm_dataWeilRep_of_k_eq_submatrix_one`: the transformation
  law `ev_D(ω(g) f) = χ_𝔸(det a)⁻¹ · ω₀(g₀) ev_D(f)`.
* `TauCeti.IsotropicSplitting.zeroTerm_dataWeilRep_of_posWeight_of_eq_one_of_wt_le_min`: for the
  coordinates of positive weight, the same law with `det a` replaced by `det C`, for `C` as above.

## References

Ported from `New.Seesaw.zeroTerm_omega_of_inclMatrix`, `New.Seesaw.kAdelic_mul_submatrix` and
`New.Seesaw.actsOnFrame_submatrix_ratCoordMatrix` in `src/Lib/Weil/Periods/ConstantTerm.lean` of
the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). The source takes the coordinates of positive
weight, asks `det C` to be a norm-one idele `u` and writes the scalar as `υ(u)⁻¹`; here `det C` is
any idele `u` and the scalar is `χ_𝔸(u)⁻¹`, which is `υ(u)⁻¹` when `u` has norm one
(`TauCeti.WeilData.adelicChar_of_mem_normOneIdeles`). As in `TauCeti.IsotropicSplitting.zeroTerm`,
`θ` is any form invariant under the rational vectors of `V` and `θ₀` any theta functional of `V₀`.
-/

public section
noncomputable section

open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel WeilData GlobalNumberFields

namespace FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ}

/-- The **rational coordinates** `x g x⁻¹` of `g ∈ G(s)`, at the infinite and at the finite
places. -/
def rationalCoords (V : FramedHermitianSpace E s) (g : adelicUnitaryGroup E s) :
    Matrix n n (InfiniteAdeleRing E) × Matrix n n 𝔸ᶠ[E] :=
  ((V.frame.1 : Matrix n n _) * ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n _) *
      (V.frame.1 : Matrix n n _)⁻¹,
    (V.frame.2 : Matrix n n _) * ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n _) *
      (V.frame.2 : Matrix n n _)⁻¹)

/-- The rational coordinates of `g` at the infinite places are `x_∞ g_∞ x_∞⁻¹`. -/
@[simp]
theorem rationalCoords_fst (V : FramedHermitianSpace E s) (g : adelicUnitaryGroup E s) :
    (V.rationalCoords g).1 = (V.frame.1 : Matrix n n _) *
      ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 : Matrix n n _) *
        (V.frame.1 : Matrix n n _)⁻¹ :=
  -- This is the definition.
  (rfl)

/-- The rational coordinates of `g` at the finite places are `x_f g_f x_f⁻¹`. -/
@[simp]
theorem rationalCoords_snd (V : FramedHermitianSpace E s) (g : adelicUnitaryGroup E s) :
    (V.rationalCoords g).2 = (V.frame.2 : Matrix n n _) *
      ((g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 : Matrix n n _) *
        (V.frame.2 : Matrix n n _)⁻¹ :=
  -- This is the definition.
  (rfl)

/-- The rational coordinates of `1` are `1`. -/
@[simp]
theorem rationalCoords_one (V : FramedHermitianSpace E s) : V.rationalCoords 1 = 1 := by
  ext1 <;> simp [mul_nonsing_inv _ (isUnits_det_units _)]

/-- The rational coordinates are multiplicative: `x (g h) x⁻¹ = (x g x⁻¹) (x h x⁻¹)`. -/
@[simp]
theorem rationalCoords_mul (V : FramedHermitianSpace E s) (g h : adelicUnitaryGroup E s) :
    V.rationalCoords (g * h) = V.rationalCoords g * V.rationalCoords h := by
  ext1 <;> simp [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (isUnits_det_units _)]

end FramedHermitianSpace

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀} {p : n → Prop}
  [DecidablePred p] (D : IsotropicSplitting V.gram V₀.gram {i // p i})

/-- Let the frame `k` of `D` be the coordinate vectors `{i // p i}`. If the rational coordinates
`x g x⁻¹` of `g` preserve the span of these vectors, at the infinite and at the finite places, then
`g` maps `x⁻¹ k v` to `x⁻¹ k (a v)`, with `a` the block of `x g x⁻¹` on `{i // p i}`. -/
theorem smul_kVec_of_k_eq_submatrix_one
    (hD : D.k = (1 : Matrix n n E).submatrix id Subtype.val)
    {g : adelicUnitaryGroup E s}
    (h_tri : ∀ i l, ¬p i → p l →
      (V.rationalCoords g).1 i l = 0 ∧ (V.rationalCoords g).2 i l = 0)
    (v : ({i // p i} → InfiniteAdeleRing E) × ({i // p i} → 𝔸ᶠ[E])) :
    g • D.kVec v = D.kVec (Prod.adelicMulVec
      ((V.rationalCoords g).1.submatrix Subtype.val Subtype.val,
        (V.rationalCoords g).2.submatrix Subtype.val Subtype.val) v) := by
  -- In each component, `G (x⁻¹ K) = (x⁻¹ K) (x G x⁻¹)₊` (`mul_inv_mul_submatrix_one_subtype`).
  simp only [adelicUnitaryGroup.smul_eq_mulVec, kVec_apply, Prod.adelicMulVec_apply,
    FramedHermitianSpace.rationalCoords_fst, FramedHermitianSpace.rationalCoords_snd,
    infiniteSplitting_k, finiteSplitting_k, hD, ← submatrix_map,
    Matrix.map_one _ (map_zero _) (map_one _), mulVec_mulVec]
  rw [mul_inv_mul_submatrix_one_subtype _ _ fun i l hi hl ↦ (h_tri i l hi hl).1,
    mul_inv_mul_submatrix_one_subtype _ _ fun i l hi hl ↦ (h_tri i l hi hl).2]

/-- Let the frame `k` of `D` be the coordinate vectors `{i // p i}`. If the rows outside `p` of
`(x g x⁻¹) ι - ι (x₀ g₀ x₀⁻¹)` vanish, at the infinite and at the finite places, then `g` acts on
the core modulo `k` by `g₀`: `g (x⁻¹ ι x₀ w) = x⁻¹ ι x₀ (g₀ w) + x⁻¹ k b` for some `b`. -/
theorem smul_coreVec_of_k_eq_submatrix_one
    (hD : D.k = (1 : Matrix n n E).submatrix id Subtype.val)
    {g : adelicUnitaryGroup E s} {g₀ : adelicUnitaryGroup E s₀}
    (h_core : ∀ i j, ¬p i →
      ((V.rationalCoords g).1 * D.ι.map (algebraMap E (InfiniteAdeleRing E)) -
          D.ι.map (algebraMap E (InfiniteAdeleRing E)) * (V₀.rationalCoords g₀).1 :
          Matrix n n₀ (InfiniteAdeleRing E)) i j = 0 ∧
        ((V.rationalCoords g).2 * D.ι.map (algebraMap E 𝔸ᶠ[E]) -
          D.ι.map (algebraMap E 𝔸ᶠ[E]) * (V₀.rationalCoords g₀).2 : Matrix n n₀ 𝔸ᶠ[E]) i j = 0)
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    ∃ b, g • D.coreVec w = D.coreVec (g₀ • w) + D.kVec b := by
  -- In each component, `G (x⁻¹ ι x₀) = (x⁻¹ ι x₀) G₀ + (x⁻¹ K) (Δ₊ x₀)`
  -- (`mul_inv_mul_mul_eq_add_of_subtype`); `b` collects the last terms.
  refine ⟨Prod.adelicMulVec
    ((((V.rationalCoords g).1 * D.ι.map (algebraMap E (InfiniteAdeleRing E)) -
        D.ι.map (algebraMap E _) * (V₀.rationalCoords g₀).1).submatrix Subtype.val id *
          (V₀.frame.1 : Matrix n₀ n₀ _)),
      (((V.rationalCoords g).2 * D.ι.map (algebraMap E 𝔸ᶠ[E]) -
        D.ι.map (algebraMap E _) * (V₀.rationalCoords g₀).2).submatrix Subtype.val id *
          (V₀.frame.2 : Matrix n₀ n₀ _))) w, ?_⟩
  simp only [adelicUnitaryGroup.smul_eq_mulVec, coreVec_apply, kVec_apply, Prod.adelicMulVec_apply,
    FramedHermitianSpace.rationalCoords_fst, FramedHermitianSpace.rationalCoords_snd,
    infiniteSplitting_ι, finiteSplitting_ι, infiniteSplitting_k, finiteSplitting_k, hD,
    ← submatrix_map, Matrix.map_one _ (map_zero _) (map_one _), mulVec_mulVec]
  rw [mul_inv_mul_mul_eq_add_of_subtype _ _ _ _ _ fun i j hi ↦ (h_core i j hi).1,
    mul_inv_mul_mul_eq_add_of_subtype _ _ _ _ _ fun i j hi ↦ (h_core i j hi).2]
  simp only [add_mulVec, ← mulVec_mulVec, Prod.mk_add_mk]

variable {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure ((({i // p i} → InfiniteAdeleRing E) × ({i // p i} → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E {i // p i}).rationalVectors.range))
  [μ.IsAddRightInvariant]
  {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant V.rationalVectors θ)
  {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)

include hθ h₄ h₇ hθ₀ in
/-- **The zero term along a coordinate frame**: let the frame `k` of `D` be the coordinate vectors
`{i // p i}`, and let the rational coordinates `x g x⁻¹` of `g` preserve their span and agree with
`ι (x₀ g₀ x₀⁻¹)` on the core modulo that span, at the infinite and at the finite places. If the
invertible matrices `a` are the blocks of `x g x⁻¹` on `{i // p i}`, then
`ev_D(ω(g) f) = χ_𝔸(det a)⁻¹ · ω₀(g₀) ev_D(f)`, where `χ_𝔸 = υ |·|^{−1/2}` is the adelic
character of the Weil data. Here `θ` is invariant under the rational vectors of `V`, `θ₀` is a
theta functional of `V₀` for a finite right-invariant measure on the core quotient, `μ` is a
right-invariant measure on `𝔸^{p} / E^{p}`, for the coordinates `{i // p i}`, and `E` contains
primitive fourth and seventh roots of unity. -/
theorem zeroTerm_dataWeilRep_of_k_eq_submatrix_one
    (hD : D.k = (1 : Matrix n n E).submatrix id Subtype.val)
    {g : adelicUnitaryGroup E s} {g₀ : adelicUnitaryGroup E s₀}
    (h_tri : ∀ i l, ¬p i → p l →
      (V.rationalCoords g).1 i l = 0 ∧ (V.rationalCoords g).2 i l = 0)
    (h_core : ∀ i j, ¬p i →
      ((V.rationalCoords g).1 * D.ι.map (algebraMap E (InfiniteAdeleRing E)) -
          D.ι.map (algebraMap E (InfiniteAdeleRing E)) * (V₀.rationalCoords g₀).1 :
          Matrix n n₀ (InfiniteAdeleRing E)) i j = 0 ∧
        ((V.rationalCoords g).2 * D.ι.map (algebraMap E 𝔸ᶠ[E]) -
          D.ι.map (algebraMap E 𝔸ᶠ[E]) * (V₀.rationalCoords g₀).2 : Matrix n n₀ 𝔸ᶠ[E]) i j = 0)
    {a : GL {i // p i} (InfiniteAdeleRing E) × GL {i // p i} 𝔸ᶠ[E]}
    (ha : (a.1 : Matrix {i // p i} {i // p i} (InfiniteAdeleRing E)) =
        (V.rationalCoords g).1.submatrix Subtype.val Subtype.val ∧
      (a.2 : Matrix {i // p i} {i // p i} 𝔸ᶠ[E]) =
        (V.rationalCoords g).2.submatrix Subtype.val Subtype.val)
    (f : W.spaceOfData s) :
    D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ g f) =
      (W.adelicChar (IdeleGroup.ofInfiniteIdele (𝓞 E) E (GeneralLinearGroup.det a.1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E (GeneralLinearGroup.det a.2)) : ℂ)⁻¹ •
        W.dataWeilRep s₀ h₄ h₇ g₀ (D.zeroTerm W μ θ θ₀ f) :=
  D.zeroTerm_dataWeilRep_of_smul_kVec W μ hθ h₄ h₇ hθ₀
    (fun v ↦ by rw [ha.1, ha.2]; exact D.smul_kVec_of_k_eq_submatrix_one hD h_tri v)
    (D.smul_coreVec_of_k_eq_submatrix_one hD h_core) f

omit [DecidablePred p] [μ.IsAddRightInvariant] in
include hθ h₄ h₇ hθ₀ in
/-- **The zero term along the coordinates of positive weight**: let the frame `k` of `D` be the
coordinate vectors of positive weight `wt`. Let the rational coordinates
`x g x⁻¹` of `g` agree in the columns of positive weight with a matrix `C` that is the identity at
the entries `(i, l)` with `wt i ≤ min 0 (wt l)`, with `det C = u`, and let them agree with
`ι (x₀ g₀ x₀⁻¹)` on the core modulo the span of `k`, at the infinite and at the finite places. Then
`ev_D(ω(g) f) = χ_𝔸(u)⁻¹ · ω₀(g₀) ev_D(f)`, where `χ_𝔸 = υ |·|^{−1/2}` is the adelic character of
the Weil data; for a norm-one idele `u` this is `υ(u)⁻¹`
(`TauCeti.WeilData.adelicChar_of_mem_normOneIdeles`). Here `θ` is invariant under the rational
vectors of `V`, `θ₀` is a theta functional of `V₀` for a finite right-invariant measure on the core
quotient, `μ` is a right-invariant measure on the quotient of the adelic by the rational vectors
of positive weight, and `E` contains primitive fourth and seventh roots of unity. -/
theorem zeroTerm_dataWeilRep_of_posWeight_of_eq_one_of_wt_le_min {wt : n → ℤ}
    (D : IsotropicSplitting V.gram V₀.gram {i // 0 < wt i})
    (μ : Measure ((({i // 0 < wt i} → InfiniteAdeleRing E) × ({i // 0 < wt i} → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E {i // 0 < wt i}).rationalVectors.range))
    [μ.IsAddRightInvariant] (hD : D.k = (1 : Matrix n n E).submatrix id Subtype.val)
    {g : adelicUnitaryGroup E s} {g₀ : adelicUnitaryGroup E s₀}
    {C : Matrix n n (InfiniteAdeleRing E) × Matrix n n 𝔸ᶠ[E]}
    (hC : ∀ i l, 0 < wt l → (V.rationalCoords g).1 i l = C.1 i l ∧
      (V.rationalCoords g).2 i l = C.2 i l)
    (h_uni : ∀ i l, wt i ≤ 0 → wt i ≤ wt l →
      C.1 i l = (1 : Matrix n n _) i l ∧ C.2 i l = (1 : Matrix n n _) i l)
    {u : (InfiniteAdeleRing E)ˣ × (𝔸ᶠ[E])ˣ} (hu : C.1.det = u.1 ∧ C.2.det = u.2)
    (h_core : ∀ i j, wt i ≤ 0 →
      ((V.rationalCoords g).1 * D.ι.map (algebraMap E (InfiniteAdeleRing E)) -
          D.ι.map (algebraMap E (InfiniteAdeleRing E)) * (V₀.rationalCoords g₀).1 :
          Matrix n n₀ (InfiniteAdeleRing E)) i j = 0 ∧
        ((V.rationalCoords g).2 * D.ι.map (algebraMap E 𝔸ᶠ[E]) -
          D.ι.map (algebraMap E 𝔸ᶠ[E]) * (V₀.rationalCoords g₀).2 : Matrix n n₀ 𝔸ᶠ[E]) i j = 0)
    (f : W.spaceOfData s) :
    D.zeroTerm W μ θ θ₀ (W.dataWeilRep s h₄ h₇ g f) =
      (W.adelicChar (IdeleGroup.ofInfiniteIdele (𝓞 E) E u.1 *
        IdeleGroup.ofFiniteIdele (𝓞 E) E u.2) : ℂ)⁻¹ •
        W.dataWeilRep s₀ h₄ h₇ g₀ (D.zeroTerm W μ θ θ₀ f) := by
  -- The blocks of `x g x⁻¹` in positive weights have determinants `u`, so they are invertible.
  have h_det₁ := det_submatrix_posWeight_of_eq_one_of_wt_le_min (fun i l hl ↦ (hC i l hl).1)
    fun i l hi hil ↦ (h_uni i l hi hil).1
  have h_det₂ := det_submatrix_posWeight_of_eq_one_of_wt_le_min (fun i l hl ↦ (hC i l hl).2)
    fun i l hi hil ↦ (h_uni i l hi hil).2
  let a : GL {i // 0 < wt i} (InfiniteAdeleRing E) × GL {i // 0 < wt i} 𝔸ᶠ[E] :=
    (GeneralLinearGroup.mk'' _ (by rw [h_det₁, hu.1]; exact u.1.isUnit),
      GeneralLinearGroup.mk'' _ (by rw [h_det₂, hu.2]; exact u.2.isUnit))
  have h_a : GeneralLinearGroup.det a.1 = u.1 ∧ GeneralLinearGroup.det a.2 = u.2 :=
    ⟨Units.ext (h_det₁.trans hu.1), Units.ext (h_det₂.trans hu.2)⟩
  rw [← h_a.1, ← h_a.2]
  -- The matrices of `a` are by construction the blocks of `x g x⁻¹`, hence the `rfl`s.
  refine D.zeroTerm_dataWeilRep_of_k_eq_submatrix_one W μ hθ h₄ h₇ hθ₀ hD (fun i l hi hl ↦ ⟨?_, ?_⟩)
    (fun i j hi ↦ h_core i j (not_lt.1 hi)) ⟨rfl, rfl⟩ f
  · exact apply_eq_zero_of_posWeight_of_eq_one_of_wt_le_min (fun i l hl ↦ (hC i l hl).1)
      (fun i l hi hil ↦ (h_uni i l hi hil).1) (not_lt.1 hi) hl
  · exact apply_eq_zero_of_posWeight_of_eq_one_of_wt_le_min (fun i l hl ↦ (hC i l hl).2)
      (fun i l hi hil ↦ (h_uni i l hi hil).2) (not_lt.1 hi) hl

end IsotropicSplitting

end TauCeti
