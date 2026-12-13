/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Polarization
import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Form

/-!
# Ridge functions with prescribed directions

For a set `Ω` of directions in a real inner product space `E`, `TauCeti.ridgeSpan Ω` is the linear
span of the ridge functions `x ↦ h ⟪a, x⟫` with `a ∈ Ω` and `h : ℝ → ℝ` continuous. It is monotone
in `Ω`, additive under unions, contains the constants exactly when `Ω` is nonempty, and depends only
on the set `L(Ω)` of real multiples of points of `Ω`.

When `E` carries an orthonormal basis `u` indexed by a finite type `ι`, a polynomial on `E` is a
polynomial `q : MvPolynomial ι ℝ` in the coordinates `⟪u i, x⟫`.
`TauCeti.NoHomogeneousVanishingOn u Ω` says that no nonzero homogeneous polynomial vanishes on
`Ω`. This condition does not depend on `u`, is monotone in `Ω`, depends only on `L(Ω)`, is
equivalent to no nonzero polynomial vanishing on `L(Ω)`, and holds for a union exactly when it
holds for one of the two sets.

The first two theorems of the theory follow by duality between homogeneous polynomials and powers
of linear forms (`TauCeti.MvPolynomial.sum_smul_X_pow_mem_span_iff`) and by the positive definite
form `TauCeti.polynomialForm`, for which powers of linear forms are reproducing kernels.

## Main definitions

* `TauCeti.ridgeSpan`: the ridge functions with directions in `Ω`.
* `TauCeti.NoHomogeneousVanishingOn`: no nonzero homogeneous polynomial vanishes on `Ω`.

## Main results

* `TauCeti.ridgeSpan_mono`, `TauCeti.ridgeSpan_union`, `TauCeti.const_mem_ridgeSpan_iff`,
  `TauCeti.ridgeSpan_smulCone`: the API of `ridgeSpan`.
* `TauCeti.noHomogeneousVanishingOn_iff_of_orthonormalBasis`,
  `TauCeti.NoHomogeneousVanishingOn.mono`, `TauCeti.NoHomogeneousVanishingOn.nonempty`,
  `TauCeti.noHomogeneousVanishingOn_smulCone`,
  `TauCeti.noHomogeneousVanishingOn_iff_forall_eq_zero`, `TauCeti.noHomogeneousVanishingOn_union`:
  the API of `NoHomogeneousVanishingOn`.
* `TauCeti.pow_inner_mem_span_pow_inner_iff`: `x ↦ ⟪c, x⟫ ^ m` lies in the span of the
  `x ↦ ⟪a, x⟫ ^ m`, `a ∈ Ω`, if and only if every homogeneous polynomial of degree `m` vanishing
  on `Ω` vanishes at `c`.
* `TauCeti.polynomial_mem_span_ridgePolynomial_iff`: the ridge polynomials of degree at most `m`
  with directions in `Ω` span the polynomials of total degree at most `m` if and only if no
  nonzero homogeneous polynomial of degree `m` vanishes on `Ω`.

## References

* A. Pinkus, *Ridge Functions*, Cambridge Tracts in Mathematics 205, Cambridge University Press,
  2015, Chapter 5 (Proposition 5.1, Corollaries 5.2 and 5.11, Proposition 5.19) and Chapter 6
  (Proposition 6.3).
-/

public section

open MvPolynomial Set
open scoped RealInnerProductSpace Polynomial

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Ridge functions with directions in a set -/

/-- The ridge functions with directions in `Ω`: the linear span of the functions
`x ↦ h ⟪a, x⟫` with `a ∈ Ω` and `h : ℝ → ℝ` continuous. For `Ω = Set.univ` this is the span of
all ridge functions. -/
def ridgeSpan (Ω : Set E) : Submodule ℝ (E → ℝ) :=
  Submodule.span ℝ {g | ∃ a ∈ Ω, ∃ h : ℝ → ℝ, Continuous h ∧ g = fun x => h ⟪a, x⟫}

/-- The defining formula of `TauCeti.ridgeSpan`. -/
theorem ridgeSpan_def (Ω : Set E) : ridgeSpan Ω =
    Submodule.span ℝ {g | ∃ a ∈ Ω, ∃ h : ℝ → ℝ, Continuous h ∧ g = fun x => h ⟪a, x⟫} :=
  (rfl)

/-- A ridge function with direction in `Ω` lies in `ridgeSpan Ω`. -/
theorem comp_inner_mem_ridgeSpan {Ω : Set E} {a : E} (ha : a ∈ Ω) {h : ℝ → ℝ}
    (hh : Continuous h) : (fun x => h ⟪a, x⟫) ∈ ridgeSpan Ω :=
  Submodule.subset_span ⟨a, ha, h, hh, rfl⟩

/-- `ridgeSpan` is monotone in the set of directions. -/
theorem ridgeSpan_mono : Monotone (ridgeSpan (E := E)) := fun _ _ hΩ ↦
  Submodule.span_mono fun _ ⟨a, ha, h, hh, hg⟩ ↦ ⟨a, hΩ ha, h, hh, hg⟩

/-- Without directions there are no ridge functions. -/
@[simp]
theorem ridgeSpan_empty : ridgeSpan (∅ : Set E) = ⊥ := by
  simp [ridgeSpan_def]

/-- The ridge functions with directions in a union are the sums of those with directions in each
part. -/
theorem ridgeSpan_union (Ω₁ Ω₂ : Set E) : ridgeSpan (Ω₁ ∪ Ω₂) = ridgeSpan Ω₁ ⊔ ridgeSpan Ω₂ := by
  simp only [ridgeSpan_def, ← Submodule.span_union]
  congr 1
  ext g
  simp only [mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha | ha, hg⟩
    exacts [Or.inl ⟨a, ha, hg⟩, Or.inr ⟨a, ha, hg⟩]
  · rintro (⟨a, ha, hg⟩ | ⟨a, ha, hg⟩)
    exacts [⟨a, Or.inl ha, hg⟩, ⟨a, Or.inr ha, hg⟩]

/-- `ridgeSpan Ω` contains the constant functions if and only if `Ω` is nonempty. -/
theorem const_mem_ridgeSpan_iff {Ω : Set E} :
    (∀ c : ℝ, (fun _ : E => c) ∈ ridgeSpan Ω) ↔ Ω.Nonempty := by
  refine ⟨fun h ↦ ?_, fun ⟨a, ha⟩ c ↦ comp_inner_mem_ridgeSpan ha (h := fun _ => c)
    continuous_const⟩
  rw [← ne_empty_iff_nonempty]
  rintro rfl
  have h1 := h 1
  rw [ridgeSpan_empty, Submodule.mem_bot] at h1
  exact one_ne_zero (congrFun h1 0)

/-- If every point of `Ω'` is a real multiple of a point of `Ω`, then the ridge functions with
directions in `Ω'` have directions in `Ω`: `h ⟪t • a, x⟫ = (s ↦ h (t * s)) ⟪a, x⟫`. -/
theorem ridgeSpan_le_of_forall_exists_smul {Ω Ω' : Set E}
    (h : ∀ b ∈ Ω', ∃ a ∈ Ω, ∃ t : ℝ, b = t • a) : ridgeSpan Ω' ≤ ridgeSpan Ω := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b, hb, g, hg, rfl⟩
  obtain ⟨a, ha, t, rfl⟩ := h b hb
  simpa only [SetLike.mem_coe, real_inner_smul_left, Function.comp_apply] using
    comp_inner_mem_ridgeSpan ha (hg.comp (by fun_prop : Continuous fun s : ℝ ↦ t * s))

/-- `ridgeSpan Ω` depends only on the set `L(Ω)` of real multiples of points of `Ω`. -/
theorem ridgeSpan_smulCone (Ω : Set E) :
    ridgeSpan {b | ∃ a ∈ Ω, ∃ t : ℝ, b = t • a} = ridgeSpan Ω :=
  le_antisymm (ridgeSpan_le_of_forall_exists_smul fun _ hb ↦ hb)
    (ridgeSpan_mono fun a ha ↦ ⟨a, ha, 1, (one_smul ℝ a).symm⟩)

/-! ### Polynomials in orthonormal coordinates -/

section Coordinates

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A polynomial in the coordinates `⟪u i, x⟫` of an orthonormal basis that vanishes at every
point of `E` is zero. -/
theorem eq_zero_of_forall_eval_inner_eq_zero (u : OrthonormalBasis ι ℝ E)
    {q : MvPolynomial ι ℝ} (h : ∀ x : E, eval (fun i => ⟪u i, x⟫) q = 0) : q = 0 := by
  refine MvPolynomial.funext fun w ↦ ?_
  have hw : (fun i => ⟪u i, u.repr.symm (WithLp.toLp 2 w)⟫) = w := by
    ext i
    simp [← u.repr_apply_apply]
  simpa [hw] using h (u.repr.symm (WithLp.toLp 2 w))

/-- In the coordinates of an orthonormal basis `u`, the linear form `∑ i, ⟪u i, a⟫ • X i` is
`x ↦ ⟪a, x⟫`. -/
theorem eval_inner_sum_smul_X (u : OrthonormalBasis ι ℝ E) (a x : E) :
    eval (fun i => ⟪u i, x⟫) (∑ i, ⟪u i, a⟫ • X i : MvPolynomial ι ℝ) = ⟪a, x⟫ := by
  simp only [map_sum, smul_eval, eval_X]
  rw [← u.sum_inner_mul_inner a x]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]

/-- Evaluation in the coordinates of an orthonormal basis is injective on polynomials, so a
polynomial function lies in the span of the polynomial functions of a set `S` of polynomials if and
only if the polynomial lies in the span of `S`. -/
theorem eval_inner_mem_span_image_iff (u : OrthonormalBasis ι ℝ E) (S : Set (MvPolynomial ι ℝ))
    (p : MvPolynomial ι ℝ) :
    (fun x => eval (fun i => ⟪u i, x⟫) p) ∈
        Submodule.span ℝ ((fun q x => eval (fun i => ⟪u i, x⟫) q) '' S) ↔
      p ∈ Submodule.span ℝ S := by
  let L : MvPolynomial ι ℝ →ₗ[ℝ] E → ℝ :=
    { toFun := fun q x => eval (fun i => ⟪u i, x⟫) q
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun q hq ↦
    eq_zero_of_forall_eval_inner_eq_zero u fun x ↦ congrFun hq x
  change L p ∈ Submodule.span ℝ (L '' S) ↔ _
  rw [Submodule.span_image]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ hL hqp ▸ hq, Submodule.mem_map_of_mem⟩

end Coordinates

/-! ### No homogeneous polynomial vanishes on a set -/

section NoHomogeneousVanishing

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- No nonzero homogeneous polynomial vanishes on `Ω`: a homogeneous polynomial `q` of any degree
in the coordinates `⟪u i, x⟫` of an orthonormal basis `u` that vanishes at every point of `Ω` is
zero. The condition does not depend on `u`
(`TauCeti.noHomogeneousVanishingOn_iff_of_orthonormalBasis`). -/
def NoHomogeneousVanishingOn (u : OrthonormalBasis ι ℝ E) (Ω : Set E) : Prop :=
  ∀ (m : ℕ) (q : MvPolynomial ι ℝ), q.IsHomogeneous m →
    (∀ a ∈ Ω, MvPolynomial.eval (fun i => ⟪u i, a⟫) q = 0) → q = 0

/-- The defining property of `TauCeti.NoHomogeneousVanishingOn`. -/
theorem noHomogeneousVanishingOn_iff {u : OrthonormalBasis ι ℝ E} {Ω : Set E} :
    NoHomogeneousVanishingOn u Ω ↔ ∀ (m : ℕ) (q : MvPolynomial ι ℝ), q.IsHomogeneous m →
      (∀ a ∈ Ω, eval (fun i => ⟪u i, a⟫) q = 0) → q = 0 :=
  (Iff.rfl)

namespace NoHomogeneousVanishingOn

variable {u : OrthonormalBasis ι ℝ E} {Ω Ω' : Set E}

/-- `NoHomogeneousVanishingOn` passes to supersets. -/
theorem mono (h : NoHomogeneousVanishingOn u Ω) (hΩ : Ω ⊆ Ω') : NoHomogeneousVanishingOn u Ω' :=
  fun m q hq hv ↦ h m q hq fun a ha ↦ hv a (hΩ ha)

/-- A set on which no nonzero homogeneous polynomial vanishes is nonempty: the constant `1`
vanishes on the empty set. -/
theorem nonempty (h : NoHomogeneousVanishingOn u Ω) : Ω.Nonempty := by
  rw [← ne_empty_iff_nonempty]
  rintro rfl
  exact one_ne_zero (h 0 1 (isHomogeneous_one ι ℝ) (by simp))

/-- `NoHomogeneousVanishingOn` does not depend on the orthonormal basis: the coordinates for `v`
are linear forms in the coordinates for `u`. -/
theorem of_orthonormalBasis (h : NoHomogeneousVanishingOn u Ω) (v : OrthonormalBasis κ ℝ E) :
    NoHomogeneousVanishingOn v Ω := by
  intro m q hq hv
  set g : κ → MvPolynomial ι ℝ := fun j ↦ ∑ i, ⟪u i, v j⟫ • X i
  have hg (x : E) : (fun j ↦ eval (fun i => ⟪u i, x⟫) (g j)) = fun j => ⟪v j, x⟫ :=
    funext fun j ↦ eval_inner_sum_smul_X u (v j) x
  have heval (x : E) : eval (fun i => ⟪u i, x⟫) (aeval g q) = eval (fun j => ⟪v j, x⟫) q := by
    rw [← hg x, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    exact comp_aeval_apply g (aeval fun i => ⟪u i, x⟫) q
  have hg1 (j : κ) : (g j).IsHomogeneous 1 := by
    simpa using (mem_homogeneousSubmodule 1 _).mp
      (sum_smul_X_pow_mem_homogeneousSubmodule (fun i ↦ ⟪u i, v j⟫) 1)
  have hq' : aeval g q = 0 :=
    h m _ (by simpa using hq.aeval g hg1) fun a ha ↦ by rw [heval]; exact hv a ha
  exact eq_zero_of_forall_eval_inner_eq_zero v fun x ↦ by rw [← heval, hq', map_zero]

end NoHomogeneousVanishingOn

/-- `NoHomogeneousVanishingOn` does not depend on the orthonormal basis. -/
theorem noHomogeneousVanishingOn_iff_of_orthonormalBasis (u : OrthonormalBasis ι ℝ E)
    (v : OrthonormalBasis κ ℝ E) {Ω : Set E} :
    NoHomogeneousVanishingOn u Ω ↔ NoHomogeneousVanishingOn v Ω :=
  ⟨(·.of_orthonormalBasis v), (·.of_orthonormalBasis u)⟩

variable {u : OrthonormalBasis ι ℝ E}

/-- `NoHomogeneousVanishingOn` depends only on the set `L(Ω)` of real multiples of points of `Ω`,
since `q (t • a) = t ^ m * q a` for `q` homogeneous of degree `m`. -/
theorem noHomogeneousVanishingOn_smulCone {Ω : Set E} :
    NoHomogeneousVanishingOn u {b | ∃ a ∈ Ω, ∃ t : ℝ, b = t • a} ↔
      NoHomogeneousVanishingOn u Ω := by
  refine ⟨fun h m q hq hv ↦ h m q hq ?_, fun h ↦ h.mono fun a ha ↦ ⟨a, ha, 1, (one_smul ℝ a).symm⟩⟩
  rintro _ ⟨a, ha, t, rfl⟩
  have hsmul : (fun i => ⟪u i, t • a⟫) = t • fun i => ⟪u i, a⟫ := by
    ext i
    simp [real_inner_smul_right]
  rw [hsmul, hq.eval_smul, hv a ha, mul_zero]

/-- `NoHomogeneousVanishingOn u Ω` holds if and only if no nonzero polynomial, homogeneous or not,
vanishes on the set `L(Ω)` of real multiples of points of `Ω`: a polynomial vanishes on `L(Ω)` if
and only if each of its homogeneous components does. -/
theorem noHomogeneousVanishingOn_iff_forall_eq_zero {Ω : Set E} :
    NoHomogeneousVanishingOn u Ω ↔ ∀ q : MvPolynomial ι ℝ,
      (∀ b ∈ {b | ∃ a ∈ Ω, ∃ t : ℝ, b = t • a}, eval (fun i => ⟪u i, b⟫) q = 0) → q = 0 := by
  have hsmul (t : ℝ) (a : E) : (fun i => ⟪u i, t • a⟫) = t • fun i => ⟪u i, a⟫ := by
    ext i
    simp [real_inner_smul_right]
  refine ⟨fun h q hq ↦ ?_, fun h m q hq hv ↦ h q ?_⟩
  · rw [← sum_homogeneousComponent q]
    refine Finset.sum_eq_zero fun j _ ↦ h j _ (homogeneousComponent_isHomogeneous j q) fun a ha ↦ ?_
    -- the restriction of `q` to the line through `a` vanishes, and its coefficients are the
    -- values of the homogeneous components of `q` at `a`
    have hline : aeval (fun i ↦ Polynomial.C ⟪u i, a⟫ * Polynomial.X) q = 0 :=
      Polynomial.funext fun t ↦ by
        rw [eval_aeval_C_mul_X, ← hsmul, Polynomial.eval_zero]
        exact hq _ ⟨a, ha, t, rfl⟩
    rw [← coeff_aeval_C_mul_X, hline, Polynomial.coeff_zero]
  · rintro _ ⟨a, ha, t, rfl⟩
    rw [hsmul, hq.eval_smul, hv a ha, mul_zero]

/-- `NoHomogeneousVanishingOn` holds for a union if and only if it holds for one of the two sets:
the product of nonzero homogeneous polynomials vanishing on each part is a nonzero homogeneous
polynomial vanishing on the union. -/
theorem noHomogeneousVanishingOn_union {Ω₁ Ω₂ : Set E} :
    NoHomogeneousVanishingOn u (Ω₁ ∪ Ω₂) ↔
      NoHomogeneousVanishingOn u Ω₁ ∨ NoHomogeneousVanishingOn u Ω₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (·.mono subset_union_left) (·.mono subset_union_right)⟩
  by_contra hn
  simp only [not_or, NoHomogeneousVanishingOn, not_forall] at hn
  obtain ⟨⟨m₁, q₁, hq₁, hv₁, hne₁⟩, ⟨m₂, q₂, hq₂, hv₂, hne₂⟩⟩ := hn
  refine mul_ne_zero hne₁ hne₂ (h (m₁ + m₂) (q₁ * q₂) (hq₁.mul hq₂) fun a ha ↦ ?_)
  rcases ha with ha | ha
  · rw [map_mul, hv₁ a ha, zero_mul]
  · rw [map_mul, hv₂ a ha, mul_zero]

end NoHomogeneousVanishing

/-! ### Powers of linear forms and ridge polynomials -/

section RidgePolynomials

variable {ι : Type*} [Fintype ι]

/-- **Powers of linear forms** (Pinkus, *Ridge Functions*, Corollary 5.2): `x ↦ ⟪c, x⟫ ^ m` lies
in the span of the functions `x ↦ ⟪a, x⟫ ^ m`, `a ∈ Ω`, if and only if every homogeneous
polynomial of degree `m` that vanishes on `Ω` vanishes at `c`. -/
theorem pow_inner_mem_span_pow_inner_iff (u : OrthonormalBasis ι ℝ E) (Ω : Set E) (m : ℕ)
    (c : E) :
    (fun x => ⟪c, x⟫ ^ m) ∈ Submodule.span ℝ ((fun a x => ⟪a, x⟫ ^ m) '' Ω) ↔
      ∀ q : MvPolynomial ι ℝ, q.IsHomogeneous m →
        (∀ a ∈ Ω, MvPolynomial.eval (fun i => ⟪u i, a⟫) q = 0) →
          MvPolynomial.eval (fun i => ⟪u i, c⟫) q = 0 := by
  have hℓ (a : E) : (fun x => eval (fun i => ⟪u i, x⟫)
      ((∑ i, (fun i => ⟪u i, a⟫) i • X i : MvPolynomial ι ℝ) ^ m)) = fun x => ⟪a, x⟫ ^ m :=
    funext fun x ↦ by rw [map_pow, eval_inner_sum_smul_X]
  have himage : (fun a x => ⟪a, x⟫ ^ m) '' Ω = (fun q x => eval (fun i => ⟪u i, x⟫) q) ''
      ((fun w : ι → ℝ ↦ (∑ i, w i • X i : MvPolynomial ι ℝ) ^ m) ''
        ((fun a i => ⟪u i, a⟫) '' Ω)) := by
    simp only [image_image]
    exact image_congr fun a _ ↦ (hℓ a).symm
  rw [himage, ← hℓ c, eval_inner_mem_span_image_iff, MvPolynomial.sum_smul_X_pow_mem_span_iff]
  simp only [forall_mem_image]

/-- **Ridge polynomials** in coordinates (Pinkus, *Ridge Functions*, Proposition 5.19): for at
least one variable, the polynomials `r (∑ i, w i • X i)` with `w ∈ S` and `r` of degree at most
`m` span the polynomials of total degree at most `m` if and only if no nonzero homogeneous
polynomial of degree `m` vanishes on `S`. -/
theorem MvPolynomial.forall_totalDegree_le_mem_span_aeval_iff [Nonempty ι] (S : Set (ι → ℝ))
    (m : ℕ) :
    (∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ m → p ∈ Submodule.span ℝ
        {g | ∃ w ∈ S, ∃ r : ℝ[X], r.natDegree ≤ m ∧
          g = Polynomial.aeval (∑ i, w i • X i : MvPolynomial ι ℝ) r}) ↔
      ∀ q : MvPolynomial ι ℝ, q.IsHomogeneous m → (∀ w ∈ S, eval w q = 0) → q = 0 := by
  classical
  constructor
  · intro hT q hq hS
    by_contra hq0
    -- the invariant form against `q` kills every ridge polynomial with direction in `S`
    have hpow (w : ι → ℝ) (hw : w ∈ S) (j : ℕ) :
        polynomialForm m q ((∑ i, w i • X i : MvPolynomial ι ℝ) ^ j) = 0 := by
      rw [← polynomialForm_homogeneousComponent_right,
        homogeneousComponent_of_mem (sum_smul_X_pow_mem_homogeneousSubmodule w j)]
      split_ifs with hj
      · subst hj
        have := (isSymm_polynomialForm (σ := ι) (𝕜 := ℝ) m).eq
          ((∑ i, w i • X i : MvPolynomial ι ℝ) ^ m) q
        simp_all [polynomialForm_sum_smul_X_pow, homogeneousComponent_eq_self hq]
      · exact map_zero _
    have hle : Submodule.span ℝ {g | ∃ w ∈ S, ∃ r : ℝ[X], r.natDegree ≤ m ∧
        g = Polynomial.aeval (∑ i, w i • X i : MvPolynomial ι ℝ) r} ≤
          LinearMap.ker (polynomialForm m q) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, hw, r, -, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Polynomial.aeval_eq_sum_range, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, hpow w hw j, smul_zero]
    exact (polynomialForm_self_pos hq hq0).ne' (hle (hT q hq.totalDegree_le))
  · intro hS p hp
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    rw [← sum_homogeneousComponent_of_totalDegree_le hp]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    -- no nonzero homogeneous polynomial of degree `j ≤ m` vanishes on `S`
    have hSj (q : MvPolynomial ι ℝ) (hq : q.IsHomogeneous j) (hq0 : ∀ w ∈ S, eval w q = 0) :
        q = 0 := by
      have hmul := hS (q * X i₀ ^ (m - j)) (by
        simpa [Nat.add_sub_cancel' hjm] using hq.mul (isHomogeneous_X_pow i₀ (m - j)))
        fun w hw ↦ by simp [hq0 w hw]
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero _ (X_ne_zero i₀))
    have hmem : homogeneousComponent j p ∈ Submodule.span ℝ
        ((fun x : ι → ℝ ↦ (∑ i, x i • X i : MvPolynomial ι ℝ) ^ j) '' univ) := by
      rw [MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule univ
        (fun q hq ↦ MvPolynomial.funext fun x ↦ by simpa using hq x trivial)]
      exact homogeneousComponent_mem j p
    refine Submodule.span_le.mpr ?_ hmem
    rintro _ ⟨c, -, rfl⟩
    refine Submodule.span_le.mpr ?_ ((MvPolynomial.sum_smul_X_pow_mem_span_iff S j c).mpr
      fun q hq hq0 ↦ by rw [hSj q hq hq0, map_zero])
    rintro _ ⟨w, hw, rfl⟩
    exact Submodule.subset_span ⟨w, hw, Polynomial.X ^ j, by simpa using hjm, by simp⟩

/-- **Ridge polynomials** (Pinkus, *Ridge Functions*, Proposition 5.19): on a nonzero `E`, every
polynomial of total degree at most `m` lies in the span of the functions `x ↦ r ⟪a, x⟫` with
`a ∈ Ω` and `r` a real polynomial of degree at most `m` if and only if no nonzero homogeneous
polynomial of degree `m` vanishes on `Ω`. -/
theorem polynomial_mem_span_ridgePolynomial_iff [Nontrivial E] (u : OrthonormalBasis ι ℝ E)
    (Ω : Set E) (m : ℕ) :
    (∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ m →
      (fun x => MvPolynomial.eval (fun i => ⟪u i, x⟫) p) ∈
        Submodule.span ℝ
          {g | ∃ a ∈ Ω, ∃ r : ℝ[X], r.natDegree ≤ m ∧ g = fun x => r.eval ⟪a, x⟫}) ↔
      ∀ q : MvPolynomial ι ℝ, q.IsHomogeneous m →
        (∀ a ∈ Ω, MvPolynomial.eval (fun i => ⟪u i, a⟫) q = 0) → q = 0 := by
  have : Nonempty ι := u.toBasis.index_nonempty
  have hr (a x : E) (r : ℝ[X]) : eval (fun i => ⟪u i, x⟫)
      (Polynomial.aeval (∑ i, ⟪u i, a⟫ • X i : MvPolynomial ι ℝ) r) = r.eval ⟪a, x⟫ := by
    rw [Polynomial.aeval_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eval, map_pow, eval_inner_sum_smul_X]
  have hset : {g | ∃ a ∈ Ω, ∃ r : ℝ[X], r.natDegree ≤ m ∧ g = fun x => r.eval ⟪a, x⟫} =
      (fun q x => eval (fun i => ⟪u i, x⟫) q) '' {g | ∃ w ∈ (fun a i => ⟪u i, a⟫) '' Ω,
        ∃ r : ℝ[X], r.natDegree ≤ m ∧
          g = Polynomial.aeval (∑ i, w i • X i : MvPolynomial ι ℝ) r} := by
    ext g
    constructor
    · rintro ⟨a, ha, r, hrm, rfl⟩
      exact ⟨_, ⟨_, ⟨a, ha, rfl⟩, r, hrm, rfl⟩, funext fun x ↦ hr a x r⟩
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, r, hrm, rfl⟩, rfl⟩
      exact ⟨a, ha, r, hrm, funext fun x ↦ hr a x r⟩
  simp_rw [hset, eval_inner_mem_span_image_iff]
  rw [MvPolynomial.forall_totalDegree_le_mem_span_aeval_iff]
  simp only [forall_mem_image]

end RidgePolynomials

end TauCeti
