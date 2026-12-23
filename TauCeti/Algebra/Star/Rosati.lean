/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Basic.Real.Star
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Artinian.Algebra
import TauCeti.Algebra.Polynomial.Star
import TauCeti.Algebra.Star.SelfAdjoint.Minpoly
import TauCeti.FieldTheory.Minpoly.Dvd

/-!
# Rosati-positive elements and their square roots

Let `E` be a real algebra with an `ℝ`-linear involution `star`, and `t : E →ₗ[ℝ] ℝ` a linear
functional with `t (x * star x) > 0` for every `x ≠ 0`. This is the shape of `ℝ ⊗_ℚ End⁰(A)` for a
polarized abelian variety `A`, with the Rosati involution and the trace of the rational
representation, and of every real matrix algebra with its standard adjoint and trace.

An element `s` is *Rosati-positive* (`TauCeti.IsRosatiPositive t s`) when it is self-adjoint and
the quadratic form `x ↦ t (s * x * star x)` is positive definite. When `t` is moreover cyclic,
`t (x * y) = t (y * x)`, left multiplication by a self-adjoint `s` is self-adjoint for the
bilinear form `B x y = t (x * star y)`, which need not be symmetric; Rosati-positivity says that
`B (s * x) x > 0` for every `x ≠ 0`. Rosati-positive elements form a convex cone
(`TauCeti.IsRosatiPositive.add`, `TauCeti.IsRosatiPositive.smul`). For the sum of functionals on
the factors of a product, Rosati-positivity is checked factorwise
(`TauCeti.isRosatiPositive_prod_iff`, `TauCeti.isRosatiPositive_pi_iff`), and the sum of cyclic,
respectively positive, functionals on the factors of a finite product is again cyclic, respectively
positive (`TauCeti.sum_comp_proj_mul_comm`, `TauCeti.sum_comp_proj_mul_star_pos`).

The spectral theory needed here is algebraic, and is developed in
`TauCeti.Algebra.Star.SelfAdjoint.Minpoly`: a real polynomial vanishes at a self-adjoint element
`a` integral over `ℝ` exactly when it vanishes at the roots of the minimal polynomial of `a`.
Polynomials interpolating a function on these roots (`Lagrange.interpolate`) then act as a
functional calculus. For a cyclic trace, a self-adjoint `a` is Rosati-positive exactly when these
roots are positive (`TauCeti.isRosatiPositive_iff_isSelfAdjoint_and_forall_mem_roots_pos`).

## Main results

* `IsLeftRegular.isRosatiPositive_star_mul_self`: for a cyclic trace, `star f * f` is
  Rosati-positive for every left regular `f`, in particular for every unit.
* `TauCeti.IsRosatiPositive.isUnit`: a Rosati-positive element integral over `ℝ` is a unit; no
  invertibility hypothesis is needed.
* `TauCeti.IsRosatiPositive.exists_sqrt`: for a cyclic trace, a Rosati-positive `s` integral over
  `ℝ` has a square root `r` that is a Rosati-positive unit, with `r` and `r⁻¹` real polynomials in
  `s`; so both commute with every element commuting with `s`, and `r` is the only Rosati-positive
  square root.
* `TauCeti.IsRosatiPositive.eq_of_mul_self_eq_mul_self`: Rosati-positive square roots are unique.
* `StarAlgEquiv.isRosatiPositive_map_iff`: for cyclic positive functionals, Rosati-positivity of
  elements integral over `ℝ` is preserved and reflected by `⋆`-algebra equivalences, and does not
  depend on the functional.
* `TauCeti.IsRosatiPositive.exists_starAlgEquiv`: an algebra equivalence carrying an involution to
  the involution `y ↦ g * star y * g⁻¹` twisted by a Rosati-positive unit `g` becomes a
  `⋆`-algebra equivalence after conjugation by the square root of `g`.

## References

* J. Voight, *Quaternion Algebras*, GTM 288, Springer (2021), §8.4.
* J. S. Milne, *Abelian Varieties* (2008), §14, for the positivity of the Rosati involution.
-/

public section

open Polynomial

variable {E : Type*}

namespace TauCeti

/-- An element `s` of a real algebra with involution is **Rosati-positive** for a linear
functional `t` if it is self-adjoint and the quadratic form `x ↦ t (s * x * star x)` is positive
definite. For the trace of a polarized abelian variety's Rosati involution this is the positivity
of a symmetric element of `ℝ ⊗ End⁰(A)`; for the trace of a real matrix algebra with the transpose,
it is positive definiteness of a symmetric matrix. -/
structure IsRosatiPositive [NonUnitalNonAssocSemiring E] [Module ℝ E] [Star E] (t : E →ₗ[ℝ] ℝ)
    (s : E) : Prop where
  /-- A Rosati-positive element is self-adjoint. -/
  isSelfAdjoint : IsSelfAdjoint s
  /-- The quadratic form `x ↦ t (s * x * star x)` is positive definite. -/
  pos : ∀ x : E, x ≠ 0 → 0 < t (s * x * star x)


namespace IsRosatiPositive

variable [NonUnitalNonAssocSemiring E] [Module ℝ E] {t : E →ₗ[ℝ] ℝ}

/-- Rosati-positive elements are closed under addition. -/
theorem add [StarAddMonoid E] {s s' : E} (hs : IsRosatiPositive t s)
    (hs' : IsRosatiPositive t s') : IsRosatiPositive t (s + s') :=
  ⟨hs.isSelfAdjoint.add hs'.isSelfAdjoint, fun x hx ↦ by
    simpa only [add_mul, map_add] using add_pos (hs.pos x hx) (hs'.pos x hx)⟩

/-- Rosati-positive elements are closed under multiplication by positive reals. -/
theorem smul [Star E] [StarModule ℝ E] [IsScalarTower ℝ E E] {c : ℝ} (hc : 0 < c) {s : E}
    (hs : IsRosatiPositive t s) : IsRosatiPositive t (c • s) :=
  ⟨(IsSelfAdjoint.all c).smul hs.isSelfAdjoint, fun x hx ↦ by
    simpa only [smul_mul_assoc, map_smul, smul_eq_mul] using mul_pos hc (hs.pos x hx)⟩

/-- The quadratic form `x ↦ t (s * x * star x)` of a Rosati-positive element is nonnegative. -/
theorem nonneg [Star E] {s : E} (hs : IsRosatiPositive t s) (x : E) :
    0 ≤ t (s * x * star x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (hs.pos x hx).le

end IsRosatiPositive

/-- **Rosati-positivity in a product.** For the sum `t.coprod t₂` of functionals on the factors of
`E × B`, an element is Rosati-positive exactly when each of its components is. -/
@[simp]
theorem isRosatiPositive_prod_iff [NonUnitalNonAssocSemiring E] [Module ℝ E] [Star E]
    {B : Type*} [NonUnitalNonAssocSemiring B] [Module ℝ B] [Star B] {t : E →ₗ[ℝ] ℝ}
    {t₂ : B →ₗ[ℝ] ℝ} {s : E × B} :
    IsRosatiPositive (t.coprod t₂) s ↔ IsRosatiPositive t s.1 ∧ IsRosatiPositive t₂ s.2 := by
  refine ⟨fun h ↦ ⟨⟨congrArg Prod.fst h.isSelfAdjoint.star_eq, fun x hx ↦ ?_⟩,
      ⟨congrArg Prod.snd h.isSelfAdjoint.star_eq, fun x hx ↦ ?_⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨Prod.ext h₁.isSelfAdjoint.star_eq h₂.isSelfAdjoint.star_eq, fun x hx ↦ ?_⟩⟩
  · simpa using h.pos (x, 0) (by simpa using hx)
  · simpa using h.pos (0, x) (by simpa using hx)
  · simp only [LinearMap.coprod_apply, Prod.fst_mul, Prod.snd_mul, Prod.fst_star, Prod.snd_star]
    rcases eq_or_ne x.1 0 with h0 | h0
    · exact add_pos_of_nonneg_of_pos (h₁.nonneg _) (h₂.pos _ fun h' ↦ hx (Prod.ext h0 h'))
    · exact add_pos_of_pos_of_nonneg (h₁.pos _ h0) (h₂.nonneg _)

/-- **Rosati-positivity in a finite product.** For the sum `∑ i, t i ∘ₗ LinearMap.proj i` of
functionals on the factors of `∀ i, A i`, an element is Rosati-positive exactly when each of its
components is. -/
@[simp]
theorem isRosatiPositive_pi_iff {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, NonUnitalNonAssocSemiring (A i)] [∀ i, Module ℝ (A i)] [∀ i, Star (A i)]
    {t : ∀ i, A i →ₗ[ℝ] ℝ} {s : ∀ i, A i} :
    IsRosatiPositive (∑ i, t i ∘ₗ LinearMap.proj i) s ↔ ∀ i, IsRosatiPositive (t i) (s i) := by
  classical
  have key (x : ∀ i, A i) : (∑ i, t i ∘ₗ LinearMap.proj i) (s * x * star x) =
      ∑ i, t i (s i * x i * star (x i)) := by
    simp
  refine ⟨fun h i ↦ ⟨Pi.isSelfAdjoint.mp h.isSelfAdjoint i, fun x hx ↦ ?_⟩,
    fun h ↦ ⟨Pi.isSelfAdjoint.mpr fun i ↦ (h i).isSelfAdjoint, fun x hx ↦ ?_⟩⟩
  · have := h.pos (Pi.single i x) (by simpa using hx)
    rwa [key, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp),
      Pi.single_eq_same] at this
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [key]
    exact Finset.sum_pos' (fun j _ ↦ (h j).nonneg _) ⟨i, Finset.mem_univ _, (h i).pos _ hi⟩

/-- **Cyclicity in a finite product.** If every functional `t i` on the factor `A i` is cyclic, then
so is their sum `∑ i, t i ∘ₗ LinearMap.proj i` on `∀ i, A i`. -/
theorem sum_comp_proj_mul_comm {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, NonUnitalNonAssocSemiring (A i)] [∀ i, Module ℝ (A i)] {t : ∀ i, A i →ₗ[ℝ] ℝ}
    (hcyc : ∀ i (a b : A i), t i (a * b) = t i (b * a)) (x y : ∀ i, A i) :
    (∑ i, t i ∘ₗ LinearMap.proj i) (x * y) = (∑ i, t i ∘ₗ LinearMap.proj i) (y * x) := by
  simpa using Finset.sum_congr rfl fun i _ ↦ hcyc i (x i) (y i)

/-- **Positivity in a finite product.** If every functional `t i` on the factor `A i` satisfies
`0 < t i (a * star a)` for `a ≠ 0`, then so does their sum `∑ i, t i ∘ₗ LinearMap.proj i` on
`∀ i, A i`. -/
theorem sum_comp_proj_mul_star_pos {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, NonUnitalNonAssocSemiring (A i)] [∀ i, Module ℝ (A i)] [∀ i, Star (A i)]
    {t : ∀ i, A i →ₗ[ℝ] ℝ} (hpos : ∀ i (a : A i), a ≠ 0 → 0 < t i (a * star a))
    (x : ∀ i, A i) (hx : x ≠ 0) : 0 < (∑ i, t i ∘ₗ LinearMap.proj i) (x * star x) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hnonneg (j : ι) : 0 ≤ t j (x j * star (x j)) := by
    rcases eq_or_ne (x j) 0 with h | h
    · simp [h]
    · exact (hpos j _ h).le
  simpa using Finset.sum_pos' (fun j _ ↦ hnonneg j) ⟨i, Finset.mem_univ _, hpos i _ hi⟩

end TauCeti

variable [Ring E] [Algebra ℝ E] [StarRing E] {t : E →ₗ[ℝ] ℝ}

namespace TauCeti

namespace IsRosatiPositive

/-- For a positive functional, every root of the minimal polynomial of a Rosati-positive element is
positive. -/
theorem pos_of_mem_roots (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {s : E}
    (hs : IsRosatiPositive t s) {μ : ℝ} (hμ : μ ∈ (minpoly ℝ s).roots) : 0 < μ := by
  have hsi : IsIntegral ℝ s := by
    by_contra hsi
    exact ne_zero_of_mem_roots hμ (minpoly.eq_zero hsi)
  obtain ⟨h, hh⟩ := dvd_iff_isRoot.mpr (isRoot_of_mem_roots hμ)
  -- `b = h (s)` is a nonzero element with `s * b = μ • b`.
  have hb :=
    minpoly.aeval_ne_zero_of_minpoly_eq_mul hsi (monic_X_sub_C μ) (not_isUnit_X_sub_C μ) hh
  have hsb : s * aeval s h = μ • aeval s h := by
    simpa [sub_mul, sub_eq_zero, Algebra.smul_def] using (congrArg (aeval s) hh).symm
  have h1 := hs.pos _ hb
  rw [hsb, smul_mul_assoc, map_smul, smul_eq_mul] at h1
  exact pos_of_mul_pos_left h1 (hpos _ hb).le

/-- The unit is Rosati-positive exactly when the functional is positive on every `x * star x`
with `x ≠ 0`. -/
theorem _root_.TauCeti.isRosatiPositive_one_iff :
    IsRosatiPositive t (1 : E) ↔ ∀ x : E, x ≠ 0 → 0 < t (x * star x) := by
  refine ⟨fun h x hx ↦ by simpa using h.pos x hx, fun h ↦ ⟨.one E, fun x hx ↦ ?_⟩⟩
  simpa using h x hx

/-- A Rosati-positive element is not a zero divisor. -/
theorem mem_nonZeroDivisors {s : E} (hs : IsRosatiPositive t s) : s ∈ nonZeroDivisors E := by
  have hleft (x : E) (hx : s * x = 0) : x = 0 := by
    by_contra hx0
    simpa [hx] using hs.pos x hx0
  refine ⟨hleft, fun x hx ↦ star_eq_zero.mp (hleft _ ?_)⟩
  rw [← hs.isSelfAdjoint.star_eq, ← star_mul, hx, star_zero]

/-- A Rosati-positive element integral over `ℝ` is a unit. -/
theorem isUnit {s : E} (hs : IsRosatiPositive t s) (hsi : IsIntegral ℝ s) : IsUnit s :=
  IsArtinianRing.isUnit_of_isIntegral_of_nonZeroDivisor hsi hs.mem_nonZeroDivisors

end IsRosatiPositive

/-- For a cyclic positive functional, `star f * f` is Rosati-positive for every left regular `f`,
in particular for every unit `f`. -/
theorem _root_.IsLeftRegular.isRosatiPositive_star_mul_self
    (hcyc : ∀ x y : E, t (x * y) = t (y * x)) (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {f : E}
    (hf : IsLeftRegular f) : IsRosatiPositive t (star f * f) := by
  refine ⟨.star_mul_self f, fun x hx ↦ ?_⟩
  have hfx : f * x ≠ 0 := fun h ↦ hx (hf (h.trans (mul_zero f).symm))
  -- Cycling `star f` to the end turns the form into `t ((f * x) * star (f * x))`.
  have heq : t (star f * f * x * star x) = t ((f * x) * star (f * x)) := by
    rw [star_mul, mul_assoc, mul_assoc, hcyc]
    simp only [mul_assoc]
  exact heq ▸ hpos _ hfx

/-- For a cyclic positive functional, the square of a self-adjoint unit is Rosati-positive. -/
theorem _root_.IsSelfAdjoint.isRosatiPositive_mul_self (hcyc : ∀ x y : E, t (x * y) = t (y * x))
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {c : E} (hc : IsSelfAdjoint c)
    (hu : IsUnit c) : IsRosatiPositive t (c * c) := by
  simpa only [hc.star_eq] using hu.isRegular.left.isRosatiPositive_star_mul_self hcyc hpos

section Spectral

variable [StarModule ℝ E]

omit [StarRing E] [StarModule ℝ E] in
/-- A real polynomial interpolates any function on the roots of the minimal polynomial of `a`. -/
private theorem exists_eval_eq_of_mem_roots (a : E) (φ : ℝ → ℝ) :
    ∃ p : ℝ[X], ∀ μ ∈ (minpoly ℝ a).roots, p.eval μ = φ μ :=
  ⟨Lagrange.interpolate (minpoly ℝ a).roots.toFinset id φ, fun _ hμ ↦
    Lagrange.eval_interpolate_at_node φ (Set.injOn_id _) (Multiset.mem_toFinset.mpr hμ)⟩

/-- On a self-adjoint element with positive spectrum, a function `φ` nonvanishing on positive reals
is realized by a polynomial whose value is a unit with polynomial inverse. -/
private theorem exists_aeval_unit (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {a : E}
    (ha : IsSelfAdjoint a) (hai : IsIntegral ℝ a) (hroots : ∀ μ ∈ (minpoly ℝ a).roots, 0 < μ)
    (φ : ℝ → ℝ) (hφ : ∀ μ, 0 < μ → φ μ ≠ 0) :
    ∃ p q : ℝ[X], (∀ μ ∈ (minpoly ℝ a).roots, p.eval μ = φ μ) ∧
      aeval a p * aeval a q = 1 ∧ aeval a q * aeval a p = 1 := by
  obtain ⟨p, hp⟩ := exists_eval_eq_of_mem_roots a φ
  obtain ⟨q, hq⟩ := exists_eval_eq_of_mem_roots a fun μ ↦ (φ μ)⁻¹
  have hpq : aeval a (p * q) = aeval a (1 : ℝ[X]) := by
    refine (ha.aeval_eq_aeval_iff hpos hai).mpr fun μ hμ ↦ ?_
    rw [eval_mul, hp μ hμ, hq μ hμ, eval_one, mul_inv_cancel₀ (hφ μ (hroots μ hμ))]
  refine ⟨p, q, hp, ?_, ?_⟩
  · rw [← map_mul, hpq, map_one]
  · rw [← map_mul, mul_comm, hpq, map_one]

namespace IsRosatiPositive

/-- A Rosati-positive element is the value at its square of every real polynomial that agrees
with the square root at the roots of the minimal polynomial of that square. -/
private theorem aeval_mul_self_eq (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {r : E}
    (hr : IsRosatiPositive t r) (hi : IsIntegral ℝ (r * r)) {f : ℝ[X]}
    (hf : ∀ μ ∈ (minpoly ℝ (r * r)).roots, f.eval μ = √μ) : aeval (r * r) f = r := by
  have hri : IsIntegral ℝ r := .of_pow two_pos (by rwa [sq])
  have hX : aeval r (X * X : ℝ[X]) = r * r := by simp
  rw [← hX, ← aeval_comp]
  refine (hr.isSelfAdjoint.aeval_eq_self_iff hpos hri).mpr fun μ hμ ↦ ?_
  -- `μ * μ` is a root of the minimal polynomial of `r * r`.
  have hμμ : μ * μ ∈ (minpoly ℝ (r * r)).roots := by
    have hdvd : minpoly ℝ r ∣ (minpoly ℝ (r * r)).comp (X * X) :=
      minpoly.dvd ℝ r (by rw [aeval_comp, hX, minpoly.aeval])
    have := (isRoot_of_mem_roots hμ).dvd hdvd
    rw [IsRoot, eval_comp, eval_mul, eval_X] at this
    exact (mem_roots (minpoly.ne_zero hi)).mpr this
  rw [eval_comp, eval_mul, eval_X, hf _ hμμ, Real.sqrt_mul_self (hr.pos_of_mem_roots hpos hμ).le]

/-- **Uniqueness of Rosati-positive square roots.** Two Rosati-positive elements with the same
square, integral over `ℝ`, are equal. -/
theorem eq_of_mul_self_eq_mul_self (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {r r' : E}
    (hr : IsRosatiPositive t r) (hr' : IsRosatiPositive t r') (hi : IsIntegral ℝ (r * r))
    (h : r * r = r' * r') : r = r' := by
  obtain ⟨f, hf⟩ := exists_eval_eq_of_mem_roots (r * r) Real.sqrt
  calc r = aeval (r * r) f := (hr.aeval_mul_self_eq hpos hi hf).symm
    _ = aeval (r' * r') f := by rw [h]
    _ = r' := hr'.aeval_mul_self_eq hpos (h ▸ hi) (h ▸ hf)

end IsRosatiPositive

/-- For a cyclic positive functional, an element integral over `ℝ` is Rosati-positive exactly when
it is self-adjoint and every root of its minimal polynomial is positive. -/
theorem isRosatiPositive_iff_isSelfAdjoint_and_forall_mem_roots_pos
    (hcyc : ∀ x y : E, t (x * y) = t (y * x)) (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x))
    {a : E} (hai : IsIntegral ℝ a) :
    IsRosatiPositive t a ↔ IsSelfAdjoint a ∧ ∀ μ ∈ (minpoly ℝ a).roots, 0 < μ := by
  refine ⟨fun ha ↦ ⟨ha.isSelfAdjoint, fun μ ↦ ha.pos_of_mem_roots hpos⟩, fun ⟨ha, hroots⟩ ↦ ?_⟩
  obtain ⟨p, q, hp, h1, h2⟩ := exists_aeval_unit hpos ha hai hroots Real.sqrt
    fun μ hμ ↦ (Real.sqrt_pos.mpr hμ).ne'
  -- `a` is the square of the self-adjoint unit `√a`.
  have hsq : aeval a p * aeval a p = a := by
    rw [← map_mul]
    refine (ha.aeval_eq_self_iff hpos hai).mpr fun μ hμ ↦ ?_
    rw [eval_mul, hp μ hμ, Real.mul_self_sqrt (hroots μ hμ).le]
  exact hsq ▸ (ha.aeval p).isRosatiPositive_mul_self hcyc hpos ⟨⟨_, _, h1, h2⟩, rfl⟩

/-- **Rosati-positivity is intrinsic.** Let `t` and `t'` be cyclic positive functionals on real
algebras with involution `E` and `F`. A `⋆`-algebra equivalence `f : E ≃⋆ₐ[ℝ] F` preserves and
reflects Rosati-positivity of elements integral over `ℝ`. For `f` the identity, this says that
Rosati-positivity does not depend on the choice of cyclic positive functional. -/
theorem _root_.StarAlgEquiv.isRosatiPositive_map_iff {F : Type*} [Ring F] [Algebra ℝ F]
    [StarRing F] [StarModule ℝ F] (f : E ≃⋆ₐ[ℝ] F) {t' : F →ₗ[ℝ] ℝ}
    (hcyc : ∀ x y : E, t (x * y) = t (y * x)) (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x))
    (hcyc' : ∀ x y : F, t' (x * y) = t' (y * x)) (hpos' : ∀ x : F, x ≠ 0 → 0 < t' (x * star x))
    {a : E} (ha : IsIntegral ℝ a) :
    IsRosatiPositive t' (f a) ↔ IsRosatiPositive t a := by
  -- Both sides are self-adjointness together with positivity of the roots of the minimal
  -- polynomial, and `f` preserves and reflects both.
  have hsa : IsSelfAdjoint (f a) ↔ IsSelfAdjoint a := by
    simp only [isSelfAdjoint_iff, ← map_star, EquivLike.apply_eq_iff_eq]
  have hmin : minpoly ℝ (f a) = minpoly ℝ a := minpoly.algEquiv_eq f.toAlgEquiv a
  rw [isRosatiPositive_iff_isSelfAdjoint_and_forall_mem_roots_pos hcyc' hpos' (ha.map f),
    isRosatiPositive_iff_isSelfAdjoint_and_forall_mem_roots_pos hcyc hpos ha, hsa, hmin]

namespace IsRosatiPositive

/-- **Internal positive square roots.** For a cyclic positive functional on a real algebra with
involution, a Rosati-positive element `s` integral over `ℝ` has a square root `r` which is a
Rosati-positive unit. Both `r` and `r⁻¹` are real polynomials in `s`, so they commute with every
element commuting with `s`, and `r` is the only Rosati-positive square root of `s`. -/
theorem exists_sqrt (hcyc : ∀ x y : E, t (x * y) = t (y * x))
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) {s : E} (hs : IsRosatiPositive t s)
    (hsi : IsIntegral ℝ s) :
    ∃ r : Eˣ, IsRosatiPositive t r ∧ (r : E) * r = s ∧
      (r : E) ∈ Algebra.adjoin ℝ {s} ∧ ((r⁻¹ : Eˣ) : E) ∈ Algebra.adjoin ℝ {s} ∧
      (∀ x : E, Commute x s → Commute x r ∧ Commute x ((r⁻¹ : Eˣ) : E)) ∧
      ∀ r' : E, IsRosatiPositive t r' → r' * r' = s → r' = r := by
  have ha := hs.isSelfAdjoint
  -- The root is the square of the fourth root `c`, a self-adjoint unit polynomial in `s`.
  obtain ⟨p, q, hp, h1, h2⟩ := exists_aeval_unit hpos ha hsi (fun μ ↦ hs.pos_of_mem_roots hpos)
    (fun μ ↦ √√μ) fun μ hμ ↦ (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hμ)).ne'
  let c : Eˣ := ⟨aeval s p, aeval s q, h1, h2⟩
  have hr : IsRosatiPositive t ((c * c : Eˣ) : E) :=
    (ha.aeval p).isRosatiPositive_mul_self hcyc hpos c.isUnit
  have hrr : ((c * c : Eˣ) : E) * (c * c : Eˣ) = s := by
    simp only [Units.val_mul, c, ← map_mul]
    refine (ha.aeval_eq_self_iff hpos hsi).mpr fun μ hμ ↦ ?_
    simp only [eval_mul, hp μ hμ]
    rw [Real.mul_self_sqrt (Real.sqrt_nonneg μ),
      Real.mul_self_sqrt (hs.pos_of_mem_roots hpos hμ).le]
  have hmem : ((c * c : Eˣ) : E) ∈ Algebra.adjoin ℝ {s} := by
    simpa only [Units.val_mul, c, ← map_mul] using aeval_mem_adjoin_singleton ℝ s
  have hmem' : (((c * c)⁻¹ : Eˣ) : E) ∈ Algebra.adjoin ℝ {s} := by
    simpa only [mul_inv_rev, Units.val_mul, Units.inv_mk, c, ← map_mul] using
      aeval_mem_adjoin_singleton ℝ s
  refine ⟨c * c, hr, hrr, hmem, hmem', fun x hx ↦ ⟨?_, ?_⟩, fun r' hr' h ↦ ?_⟩
  · exact Algebra.commute_of_mem_adjoin_singleton_of_commute hmem hx
  · exact Algebra.commute_of_mem_adjoin_singleton_of_commute hmem' hx
  · exact eq_of_mul_self_eq_mul_self hpos hr' hr (h ▸ hsi) (h.trans hrr.symm)

/-- **Untwisting an involution.** For a cyclic positive functional `t` on a real algebra `E` with
involution, let `g` be a Rosati-positive unit of `E` integral over `ℝ`, and let `e : F ≃ₐ[ℝ] E`
carry the involution of `F` to the involution `y ↦ g * star y * g⁻¹` of `E`. Conjugating `e` by
the Rosati-positive square root `u` of `g` gives a `⋆`-algebra equivalence `F ≃⋆ₐ[ℝ] E`, sending
`x` to `u⁻¹ * e x * u`. -/
theorem exists_starAlgEquiv {F : Type*} [Semiring F] [Algebra ℝ F] [Star F]
    (hcyc : ∀ x y : E, t (x * y) = t (y * x)) (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x))
    {g : Eˣ} (hg : IsRosatiPositive t (g : E)) (hgi : IsIntegral ℝ (g : E)) (e : F ≃ₐ[ℝ] E)
    (he : ∀ x, e (star x) = g * star (e x) * ↑g⁻¹) :
    ∃ (f : F ≃⋆ₐ[ℝ] E) (u : Eˣ), IsRosatiPositive t (u : E) ∧ (u : E) * u = g ∧
      ∀ x, f x = ↑u⁻¹ * e x * u := by
  obtain ⟨u, hu, huu, -⟩ := hg.exists_sqrt hcyc hpos hgi
  have hg' : g = u * u := Units.ext huu.symm
  -- `u` is self-adjoint, hence so is its inverse.
  have hstar : star u = u := Units.ext hu.isSelfAdjoint.star_eq
  have hstar_inv : star (↑u⁻¹ : E) = ↑u⁻¹ := by rw [← Units.coe_star_inv, hstar]
  let c : E ≃ₐ[ℝ] E := MulSemiringAction.toAlgEquiv ℝ E (ConjAct.toConjAct u⁻¹)
  have hc (y : E) : c y = ↑u⁻¹ * y * u := by
    simp [c, ConjAct.units_smul_def]
  refine ⟨.ofAlgEquiv (e.trans c) fun x ↦ ?_, u, hu, huu, fun x ↦ hc (e x)⟩
  simp only [AlgEquiv.trans_apply, hc, he, hg', star_mul, hstar_inv, hu.isSelfAdjoint.star_eq,
    mul_inv_rev, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  simp [← mul_assoc]

end IsRosatiPositive

end Spectral

end TauCeti
