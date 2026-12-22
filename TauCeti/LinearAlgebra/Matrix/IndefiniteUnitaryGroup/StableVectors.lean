/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Defs
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# Short and stable vectors for a set of close pairs

Let `⟨v, w⟩ = star v ⬝ᵥ J *ᵥ w` be the sesquilinear form of a matrix `J` on `ι → A`, let
`e₀, e₁, …` be a family of vectors (in the application, the basis vectors of an isotropic flag),
and let `C` be a set of pairs of vectors (the *close pairs*). The notions below compare two points
`g, g'` of `GL ι A`; the depth of `e_a` at `x` and `x y` is `1 / vol 𝔡_a(x, y)` for a Haar
measure at a place. For `l : ℕ`, a vector is *orthogonal below `l`* if it is orthogonal to the
`e_b`, `b < l`, and `Y^(l)` is the quotient of the vectors orthogonal below `l` by the span of
these `e_b` (as in `TauCeti.GramSize.InducedLengthLe`). Stability in `Y^(l)` asks `ω` itself to be
orthogonal below `l` and lets only the second vector `ω'` vary within the class of `ω`.

## Main definitions

* `TauCeti.IsShortFrom C g g' ω`: `ω` is *short from `g` and `g'`*, i.e. `(g⁻¹ ω, g'⁻¹ ω)` is a
  close pair.
* `TauCeti.IsStableBelow J e C l g g' ω`: `ω` is *stable in `Y^(l)` at `g` and `g'`*, i.e. it is
  orthogonal to the `e_b`, `b < l`, and `(g⁻¹ ω, g'⁻¹ ω')` is a close pair for some `ω'`
  congruent to `ω` modulo the span of these `e_b`.
* `TauCeti.stableProducts J e C a x y`: the set `𝔡_a(x, y)` of the products `⟨e_a, ω⟩` with `ω`
  stable in `Y^(a)` at `x` and `x y`.

## Main results

* `TauCeti.IsShortFrom.isStableBelow`: a short vector orthogonal below `l` is stable in `Y^(l)`.
* `TauCeti.IsShortFrom.mul_left`: `σ ω` is short from `σ g` and `σ g'` if `ω` is short from `g`
  and `g'`.
* `TauCeti.IsStableBelow.mono`, `TauCeti.stableProducts_mono`: monotonicity in the close pairs;
  `TauCeti.zero_mem_stableProducts`: `0 ∈ 𝔡_a(x, y)` when `(0, 0)` is a close pair.
* `TauCeti.IsStableBelow.inv_mulVec`, `TauCeti.stableProducts_mul_left`: an isometry `h` of the
  form with `h e_b - e_b ∈ ⟨e_c : c < b⟩` for `b ≤ a` (in particular one fixing `e₀, …, e_a`)
  moves the stable vectors at `h g, h g'` to those at `g, g'`, so that `𝔡_a(h x, y) = 𝔡_a(x, y)`.

## Provenance

The definitions follow the Lean project grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/New/Spanning/Frames/Levels.lean` (`New.Floors.PlaceData.IsShortFrom`,
`New.Floors.PlaceData.IsStable`, `New.Floors.PlaceData.stableProducts`). There they are fields of a
place datum; here the close pairs are an arbitrary set and the points need only be invertible.
The invariance under unitriangular isometries is adapted from
leanprover-community/riemann-hypothesis at commit bc0e48a9c6, file
`src/New/Spanning/Frames/Depth.lean` (`New.Floors.PlaceData.depthWeight_mul_left`).
-/

public section

open Matrix

namespace TauCeti

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [StarRing A]
  (J : Matrix ι ι A) (e : ℕ → ι → A) (C : Set ((ι → A) × (ι → A)))

/-- A vector `ω` is **short from `g` and `g'`** when `(g⁻¹ ω, g'⁻¹ ω)` is a close pair. -/
def IsShortFrom (g g' : GL ι A) (ω : ι → A) : Prop :=
  (((g⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ ω, ((g'⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ ω) ∈ C

/-- A vector `ω` is **stable in `Y^(l)` at `g` and `g'`** when it is orthogonal to the `e_b`,
`b < l`, and `(g⁻¹ ω, g'⁻¹ ω')` is a close pair for some `ω'` congruent to `ω` modulo the span of
these `e_b`. -/
def IsStableBelow (l : ℕ) (g g' : GL ι A) (ω : ι → A) : Prop :=
  (∀ b < l, star (e b) ⬝ᵥ J *ᵥ ω = 0) ∧
    ∃ ω', ω - ω' ∈ Submodule.span A (e '' Set.Iio l) ∧
      (((g⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ ω, ((g'⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ ω') ∈ C

/-- The set `𝔡_a(x, y)` of the products `⟨e_a, ω⟩` with `ω` stable in `Y^(a)` at `x` and
`x y`. -/
def stableProducts (a : ℕ) (x y : GL ι A) : Set A :=
  {c | ∃ ω, IsStableBelow J e C a x (x * y) ω ∧ star (e a) ⬝ᵥ J *ᵥ ω = c}

variable {J e C}

omit [StarRing A] in
theorem isShortFrom_iff {g g' : GL ι A} {ω : ι → A} :
    IsShortFrom C g g' ω ↔
      (((g⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ ω, ((g'⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ ω) ∈ C :=
  Iff.rfl

theorem isStableBelow_iff {l : ℕ} {g g' : GL ι A} {ω : ι → A} :
    IsStableBelow J e C l g g' ω ↔ (∀ b < l, star (e b) ⬝ᵥ J *ᵥ ω = 0) ∧
      ∃ ω', ω - ω' ∈ Submodule.span A (e '' Set.Iio l) ∧
        (((g⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ ω, ((g'⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ ω') ∈ C :=
  Iff.rfl

@[simp]
theorem mem_stableProducts_iff {a : ℕ} {x y : GL ι A} {c : A} :
    c ∈ stableProducts J e C a x y ↔
      ∃ ω, IsStableBelow J e C a x (x * y) ω ∧ star (e a) ⬝ᵥ J *ᵥ ω = c :=
  Iff.rfl

/-- A short vector that is orthogonal below `l` is stable in `Y^(l)`. -/
theorem IsShortFrom.isStableBelow {l : ℕ} {g g' : GL ι A} {ω : ι → A} (h : IsShortFrom C g g' ω)
    (hω : ∀ b < l, star (e b) ⬝ᵥ J *ᵥ ω = 0) : IsStableBelow J e C l g g' ω :=
  ⟨hω, ω, by simp, h⟩

omit [StarRing A] in
/-- If `ω` is short from `g` and `g'`, then `σ ω` is short from `σ g` and `σ g'`. -/
theorem IsShortFrom.mul_left {g g' : GL ι A} {ω : ι → A} (h : IsShortFrom C g g' ω)
    (σ : GL ι A) : IsShortFrom C (σ * g) (σ * g') ((σ : Matrix ι ι A) *ᵥ ω) := by
  -- `(σ k)⁻¹ σ ω = k⁻¹ ω`
  have key (k : GL ι A) : (((σ * k)⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ ((σ : Matrix ι ι A) *ᵥ ω) =
      ((k⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ ω := by
    rw [_root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec, GeneralLinearGroup.inv_mulVec_mulVec]
  rw [isShortFrom_iff, key, key]
  exact isShortFrom_iff.1 h

/-- Stability is monotone in the set of close pairs. -/
theorem IsStableBelow.mono {C' : Set ((ι → A) × (ι → A))} (hC : C ⊆ C') {l : ℕ}
    {g g' : GL ι A} {ω : ι → A} (h : IsStableBelow J e C l g g' ω) :
    IsStableBelow J e C' l g g' ω :=
  ⟨h.1, h.2.imp fun _ h' ↦ ⟨h'.1, hC h'.2⟩⟩

/-- `𝔡_a(x, y)` is monotone in the set of close pairs. -/
theorem stableProducts_mono {C' : Set ((ι → A) × (ι → A))} (hC : C ⊆ C') (a : ℕ)
    (x y : GL ι A) : stableProducts J e C a x y ⊆ stableProducts J e C' a x y :=
  fun _ ⟨ω, h, hc⟩ ↦ ⟨ω, h.mono hC, hc⟩

/-- `0 ∈ 𝔡_a(x, y)` when `(0, 0)` is a close pair. -/
theorem zero_mem_stableProducts (hC : ((0 : ι → A), (0 : ι → A)) ∈ C) (a : ℕ) (x y : GL ι A) :
    (0 : A) ∈ stableProducts J e C a x y :=
  ⟨0, ⟨fun _ _ ↦ by simp, 0, by simp, by simpa using hC⟩, by simp⟩

omit [StarRing A] in
/-- If `h e_b - e_b` lies in the span of the `e_c`, `c < b`, for every `b < l`, then `h⁻¹` maps the
span of the `e_b`, `b < l`, into itself. -/
theorem inv_mulVec_mem_span_of_forall_sub_mem_span {l : ℕ} {h : GL ι A}
    (hh : ∀ b < l, (h : Matrix ι ι A) *ᵥ e b - e b ∈ Submodule.span A (e '' Set.Iio b))
    {v : ι → A} (hv : v ∈ Submodule.span A (e '' Set.Iio l)) :
    ((h⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ v ∈ Submodule.span A (e '' Set.Iio l) := by
  induction l generalizing v with
  | zero =>
    obtain rfl : v = 0 := by simpa using hv
    simp
  | succ l ih =>
    suffices hle : Submodule.span A (e '' Set.Iio (l + 1)) ≤
        (Submodule.span A (e '' Set.Iio (l + 1))).comap
          ((h⁻¹ : GL ι A) : Matrix ι ι A).mulVecLin from hle hv
    rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    have hbl : b ≤ l := Nat.lt_succ_iff.1 hb
    -- `h⁻¹ e_b = e_b - h⁻¹ (h e_b - e_b)`, and `h e_b - e_b` lies in the span for `l`
    have h1 := ih (fun c hc ↦ hh c (hc.trans l.lt_succ_self))
      (Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hbl)) (hh b hb))
    rw [mulVec_sub, GeneralLinearGroup.inv_mulVec_mulVec] at h1
    have h2 := sub_mem (Submodule.subset_span (s := e '' Set.Iio (l + 1)) ⟨b, hb, rfl⟩)
      (Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio l.le_succ)) h1)
    rwa [sub_sub_cancel] at h2

/-- If an isometry `h` of the form satisfies `h e_b - e_b ∈ ⟨e_c : c < b⟩`, then `h⁻¹` does not
change the product with `e_b` of a vector orthogonal to the `e_c`, `c < b`. -/
theorem dotProduct_mulVec_inv_mulVec_of_sub_mem_span {b : ℕ} {h : GL ι A}
    (hh : h ∈ unitaryGroupOf J)
    (hb : (h : Matrix ι ι A) *ᵥ e b - e b ∈ Submodule.span A (e '' Set.Iio b)) {ω : ι → A}
    (hω : ∀ c < b, star (e c) ⬝ᵥ J *ᵥ ω = 0) :
    star (e b) ⬝ᵥ J *ᵥ (((h⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ ω) = star (e b) ⬝ᵥ J *ᵥ ω := by
  have key := mem_unitaryGroupOf_iff_forall_dotProduct.1 hh (e b)
    (((h⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ ω)
  rw [GeneralLinearGroup.mulVec_inv_mulVec] at key
  rw [← key]
  exact star_dotProduct_eq_of_sub_mem_span (by rintro _ ⟨c, hc, rfl⟩; exact hω c hc) hb

/-- An isometry `h` of the form that is unitriangular on the `e_b`, `b < l`, that is
`h e_b - e_b ∈ ⟨e_c : c < b⟩`, moves the vectors stable in `Y^(l)` at `h g` and `h g'` to vectors
stable at `g` and `g'`. -/
theorem IsStableBelow.inv_mulVec {l : ℕ} {h g g' : GL ι A} (hh : h ∈ unitaryGroupOf J)
    (htri : ∀ b < l, (h : Matrix ι ι A) *ᵥ e b - e b ∈ Submodule.span A (e '' Set.Iio b))
    {ω : ι → A} (hs : IsStableBelow J e C l (h * g) (h * g') ω) :
    IsStableBelow J e C l g g' (((h⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ ω) := by
  obtain ⟨hort, ω', hω', hC⟩ := hs
  refine ⟨fun b hb ↦ ?_, ((h⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ ω', ?_, ?_⟩
  · rw [dotProduct_mulVec_inv_mulVec_of_sub_mem_span hh (htri b hb)
      fun c hc ↦ hort c (hc.trans hb), hort b hb]
  · simpa only [mulVec_sub] using inv_mulVec_mem_span_of_forall_sub_mem_span htri hω'
  · simpa only [_root_.mul_inv_rev, Units.val_mul, mulVec_mulVec] using hC

/-- An isometry `h` of the form that is unitriangular on `e₀, …, e_a`, that is
`h e_b - e_b ∈ ⟨e_c : c < b⟩` for `b ≤ a`, does not change `𝔡_a`: `𝔡_a(h x, y) = 𝔡_a(x, y)`. In
particular this holds if `h` fixes `e₀, …, e_a`. -/
theorem stableProducts_mul_left {a : ℕ} {h : GL ι A} (hh : h ∈ unitaryGroupOf J)
    (htri : ∀ b ≤ a, (h : Matrix ι ι A) *ᵥ e b - e b ∈ Submodule.span A (e '' Set.Iio b))
    (x y : GL ι A) : stableProducts J e C a (h * x) y = stableProducts J e C a x y := by
  -- one inclusion, for every such isometry; the other one is this for `h⁻¹`
  have key {k : GL ι A} (hk : k ∈ unitaryGroupOf J)
      (hktri : ∀ b ≤ a, (k : Matrix ι ι A) *ᵥ e b - e b ∈ Submodule.span A (e '' Set.Iio b))
      (z : GL ι A) : stableProducts J e C a (k * z) y ⊆ stableProducts J e C a z y := by
    rintro c ⟨ω, hs, hc⟩
    rw [mul_assoc] at hs
    exact ⟨_, hs.inv_mulVec hk fun b hb ↦ hktri b hb.le,
      (dotProduct_mulVec_inv_mulVec_of_sub_mem_span hk (hktri a le_rfl) hs.1).trans hc⟩
  refine (key hh htri x).antisymm ?_
  have h2 := key (inv_mem hh) (fun b hb ↦ ?_) (h * x)
  · rwa [inv_mul_cancel_left] at h2
  · have h3 := inv_mulVec_mem_span_of_forall_sub_mem_span
      (fun c hc ↦ htri c (hc.le.trans hb)) (htri b hb)
    rw [mulVec_sub, GeneralLinearGroup.inv_mulVec_mulVec] at h3
    simpa only [neg_sub] using neg_mem h3

end TauCeti
