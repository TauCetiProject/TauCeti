/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Analysis.NeuralNetwork.Shallow.Ridge.Basic
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Analysis.InnerProductSpace.Orthonormal.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Polarization

/-!
# Ridge functions with prescribed directions

For a set `Ω` of directions in a real inner product space `E`, `TauCeti.ridgeSpan Ω` is the linear
span of the ridge functions `x ↦ h ⟪a, x⟫` with `a ∈ Ω` and `h : ℝ → ℝ` continuous. It is monotone
in `Ω`, additive under unions, contains the constants exactly when `Ω` is nonempty, and depends only
on the set `L(Ω) = (Set.univ : Set ℝ) • Ω` of real multiples of points of `Ω`.

When `E` carries an orthonormal basis `u` indexed by a finite type `ι`, a polynomial on `E` is a
polynomial `q : MvPolynomial ι ℝ` in the coordinates `⟪u i, x⟫` (`OrthonormalBasis.evalInner`).
`TauCeti.NoHomogeneousVanishingOn u Ω` says that no nonzero homogeneous polynomial vanishes on
`Ω`. This condition does not depend on `u`, is monotone in `Ω`, holds for `Ω = E`, depends only
on `L(Ω)`, is equivalent to no nonzero polynomial vanishing on `L(Ω)`, and holds for a union
exactly when it holds for one of the two sets.

The first two theorems of the theory are the coordinate-free forms of the duality between
homogeneous polynomials and powers of linear forms
(`TauCeti.MvPolynomial.sum_smul_X_pow_mem_span_iff`,
`TauCeti.MvPolynomial.forall_totalDegree_le_mem_span_aeval_iff`): evaluation in the coordinates
of `u` is injective, and sends `∑ i, ⟪u i, a⟫ • X i` to `x ↦ ⟪a, x⟫`.

## Main definitions

* `TauCeti.ridgeSpan`: the ridge functions with directions in `Ω`.
* `TauCeti.NoHomogeneousVanishingOn`: no nonzero homogeneous polynomial vanishes on `Ω`.

## Main results

* `TauCeti.ridgeSpan_le_iff`, `TauCeti.ridgeSpan_mono`, `TauCeti.ridgeSpan_union`,
  `TauCeti.const_mem_ridgeSpan_iff`, `TauCeti.ridgeSpan_univ_smul`: the API of `ridgeSpan`.
* `TauCeti.denseOnCompacts_ridgeSpan_univ`: the ridge functions with arbitrary directions span a
  subspace that is dense on compact sets.
* `TauCeti.noHomogeneousVanishingOn_iff_of_orthonormalBasis`,
  `TauCeti.NoHomogeneousVanishingOn.mono`, `TauCeti.NoHomogeneousVanishingOn.nonempty`,
  `TauCeti.noHomogeneousVanishingOn_univ`, `TauCeti.noHomogeneousVanishingOn_univ_smul`,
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
open scoped RealInnerProductSpace Polynomial Pointwise

namespace TauCeti

/-! ### Ridge functions with directions in a set -/

section RidgeSpan

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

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

/-- A submodule contains `ridgeSpan Ω` if and only if it contains every ridge function with
direction in `Ω`. -/
theorem ridgeSpan_le_iff {Ω : Set E} {p : Submodule ℝ (E → ℝ)} :
    ridgeSpan Ω ≤ p ↔ ∀ a ∈ Ω, ∀ h : ℝ → ℝ, Continuous h → (fun x => h ⟪a, x⟫) ∈ p := by
  refine ⟨fun hp a ha h hh ↦ hp (comp_inner_mem_ridgeSpan ha hh), fun hp ↦ ?_⟩
  rw [ridgeSpan_def, Submodule.span_le]
  rintro _ ⟨a, ha, h, hh, rfl⟩
  exact hp a ha h hh

/-- With all directions allowed, `ridgeSpan` is the span of all ridge functions. -/
theorem ridgeSpan_univ : ridgeSpan (univ : Set E) =
    Submodule.span ℝ {g | ∃ (a : E) (h : ℝ → ℝ), Continuous h ∧ g = fun x => h ⟪a, x⟫} := by
  simp only [ridgeSpan_def, mem_univ, true_and]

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
  refine ridgeSpan_le_iff.mpr fun b hb g hg ↦ ?_
  obtain ⟨a, ha, t, rfl⟩ := h b hb
  simpa only [real_inner_smul_left, Function.comp_apply] using
    comp_inner_mem_ridgeSpan ha (hg.comp (by fun_prop : Continuous fun s : ℝ ↦ t * s))

/-- `ridgeSpan Ω` depends only on the set `L(Ω) = (Set.univ : Set ℝ) • Ω` of real multiples of
points of `Ω`. -/
theorem ridgeSpan_univ_smul (Ω : Set E) : ridgeSpan ((univ : Set ℝ) • Ω) = ridgeSpan Ω :=
  le_antisymm
    (ridgeSpan_le_of_forall_exists_smul fun _ hb ↦
      let ⟨t, _, a, ha, hb⟩ := mem_smul.mp hb
      ⟨a, ha, t, hb.symm⟩)
    (ridgeSpan_mono fun a ha ↦ by simpa using smul_mem_smul (mem_univ (1 : ℝ)) ha)

end RidgeSpan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The ridge functions with arbitrary directions span a subspace that is dense on compact sets
(`TauCeti.denseOnCompacts_span_ridge`). -/
theorem denseOnCompacts_ridgeSpan_univ :
    DenseOnCompacts (ridgeSpan (univ : Set E) : Set (E → ℝ)) := by
  rw [ridgeSpan_univ]
  exact denseOnCompacts_span_ridge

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
    funext fun j ↦ u.eval_inner_sum_smul_X (v j) x
  have heval (x : E) : eval (fun i => ⟪u i, x⟫) (aeval g q) = eval (fun j => ⟪v j, x⟫) q := by
    rw [← hg x, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    exact comp_aeval_apply g (aeval fun i => ⟪u i, x⟫) q
  have hg1 (j : κ) : (g j).IsHomogeneous 1 := by
    simpa using (mem_homogeneousSubmodule 1 _).mp
      (sum_smul_X_pow_mem_homogeneousSubmodule (fun i ↦ ⟪u i, v j⟫) 1)
  have hq' : aeval g q = 0 :=
    h m _ (by simpa using hq.aeval g hg1) fun a ha ↦ by rw [heval]; exact hv a ha
  exact v.eq_zero_of_forall_eval_inner_eq_zero fun x ↦ by rw [← heval, hq', map_zero]

end NoHomogeneousVanishingOn

/-- `NoHomogeneousVanishingOn` does not depend on the orthonormal basis. -/
theorem noHomogeneousVanishingOn_iff_of_orthonormalBasis (u : OrthonormalBasis ι ℝ E)
    (v : OrthonormalBasis κ ℝ E) {Ω : Set E} :
    NoHomogeneousVanishingOn u Ω ↔ NoHomogeneousVanishingOn v Ω :=
  ⟨(·.of_orthonormalBasis v), (·.of_orthonormalBasis u)⟩

variable {u : OrthonormalBasis ι ℝ E}

/-- No nonzero polynomial vanishes on all of `E`. -/
@[simp]
theorem noHomogeneousVanishingOn_univ : NoHomogeneousVanishingOn u univ :=
  fun _ _ _ hv ↦ u.eq_zero_of_forall_eval_inner_eq_zero fun x ↦ hv x (mem_univ x)

/-- The coordinates of `t • a` are `t` times those of `a`. -/
private theorem inner_smul_coords (u : OrthonormalBasis ι ℝ E) (t : ℝ) (a : E) :
    (fun i => ⟪u i, t • a⟫) = t • fun i => ⟪u i, a⟫ := by
  ext i
  simp [real_inner_smul_right]

/-- `NoHomogeneousVanishingOn` depends only on the set `L(Ω) = (Set.univ : Set ℝ) • Ω` of real
multiples of points of `Ω`, since `q (t • a) = t ^ m * q a` for `q` homogeneous of degree `m`. -/
theorem noHomogeneousVanishingOn_univ_smul {Ω : Set E} :
    NoHomogeneousVanishingOn u ((univ : Set ℝ) • Ω) ↔ NoHomogeneousVanishingOn u Ω := by
  refine ⟨fun h m q hq hv ↦ h m q hq ?_,
    fun h ↦ h.mono fun a ha ↦ by simpa using smul_mem_smul (mem_univ (1 : ℝ)) ha⟩
  rintro _ ⟨t, -, a, ha, rfl⟩
  rw [inner_smul_coords, hq.eval_smul, hv a ha, mul_zero]

/-- `NoHomogeneousVanishingOn u Ω` holds if and only if no nonzero polynomial, homogeneous or not,
vanishes on the set `L(Ω)` of real multiples of points of `Ω`: a polynomial vanishes on `L(Ω)` if
and only if each of its homogeneous components does. -/
theorem noHomogeneousVanishingOn_iff_forall_eq_zero {Ω : Set E} :
    NoHomogeneousVanishingOn u Ω ↔ ∀ q : MvPolynomial ι ℝ,
      (∀ b ∈ (univ : Set ℝ) • Ω, eval (fun i => ⟪u i, b⟫) q = 0) → q = 0 := by
  refine ⟨fun h q hq ↦ ?_, fun h ↦ noHomogeneousVanishingOn_univ_smul.mp fun _ q _ hv ↦ h q hv⟩
  · rw [← sum_homogeneousComponent q]
    refine Finset.sum_eq_zero fun j _ ↦ h j _ (homogeneousComponent_isHomogeneous j q) fun a ha ↦ ?_
    -- the restriction of `q` to the line through `a` vanishes, and its coefficients are the
    -- values of the homogeneous components of `q` at `a`
    have hline : aeval (fun i ↦ Polynomial.C ⟪u i, a⟫ * Polynomial.X) q = 0 :=
      Polynomial.funext fun t ↦ by
        rw [eval_aeval_C_mul_X, ← inner_smul_coords, Polynomial.eval_zero]
        exact hq _ (smul_mem_smul (mem_univ t) ha)
    rw [← coeff_aeval_C_mul_X, hline, Polynomial.coeff_zero]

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
  have hℓ (a : E) : u.evalInner ((∑ i, (fun i => ⟪u i, a⟫) i • X i : MvPolynomial ι ℝ) ^ m) =
      fun x => ⟪a, x⟫ ^ m :=
    funext fun x ↦ by simpa using u.eval_inner_aeval_sum_smul_X a x (Polynomial.X ^ m)
  have himage : (fun a x => ⟪a, x⟫ ^ m) '' Ω = u.evalInner ''
      ((fun w : ι → ℝ ↦ (∑ i, w i • X i : MvPolynomial ι ℝ) ^ m) ''
        ((fun a i => ⟪u i, a⟫) '' Ω)) := by
    simp only [image_image]
    exact image_congr fun a _ ↦ (hℓ a).symm
  rw [himage, ← hℓ c, Submodule.apply_mem_span_image_iff_mem_span u.evalInner_injective,
    MvPolynomial.sum_smul_X_pow_mem_span_iff]
  simp only [forall_mem_image]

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
  have hr (a : E) (r : ℝ[X]) : u.evalInner
      (Polynomial.aeval (∑ i, ⟪u i, a⟫ • X i : MvPolynomial ι ℝ) r) = fun x => r.eval ⟪a, x⟫ :=
    funext fun x ↦ by rw [u.evalInner_apply, u.eval_inner_aeval_sum_smul_X]
  have hset : {g | ∃ a ∈ Ω, ∃ r : ℝ[X], r.natDegree ≤ m ∧ g = fun x => r.eval ⟪a, x⟫} =
      u.evalInner '' {g | ∃ w ∈ (fun a i => ⟪u i, a⟫) '' Ω,
        ∃ r : ℝ[X], r.natDegree ≤ m ∧
          g = Polynomial.aeval (∑ i, w i • X i : MvPolynomial ι ℝ) r} := by
    ext g
    constructor
    · rintro ⟨a, ha, r, hrm, rfl⟩
      exact ⟨_, ⟨_, ⟨a, ha, rfl⟩, r, hrm, rfl⟩, hr a r⟩
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, r, hrm, rfl⟩, rfl⟩
      exact ⟨a, ha, r, hrm, hr a r⟩
  have hp (p : MvPolynomial ι ℝ) : (fun x => eval (fun i => ⟪u i, x⟫) p) = u.evalInner p :=
    funext fun x ↦ (u.evalInner_apply p x).symm
  simp_rw [hset, hp, Submodule.apply_mem_span_image_iff_mem_span u.evalInner_injective]
  rw [MvPolynomial.forall_totalDegree_le_mem_span_aeval_iff]
  simp only [forall_mem_image]

end RidgePolynomials

end TauCeti
