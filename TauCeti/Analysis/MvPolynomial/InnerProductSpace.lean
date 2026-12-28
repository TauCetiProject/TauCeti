/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Polarization

/-!
# Polynomial functions on a real inner product space

`TauCeti.polynomialsOfDegreeLE E t` is the span of the powers `x ↦ ⟪a, x⟫ ^ k`, with `a ∈ E`
and `k ≤ t`, in the real functions on a real inner product space `E`. When `E` is
finite-dimensional it is the space of all real polynomial functions of degree at most `t` on `E`
(`OrthonormalBasis.polynomialsOfDegreeLE_eq_map`). This is the space whose averages define
spherical designs.

In the coordinates of an orthonormal basis it is the space `TauCeti.polynomialsDegLE` of
functions given by multivariate polynomials of total degree at most `t`
(`OrthonormalBasis.polynomialsOfDegreeLE_eq_map`): a power of a linear form expands into monomials
of the same degree, and conversely, by polarization
(`TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule`), the powers of linear
forms span all homogeneous polynomials of their degree. The same duality decides which single
power `⟪c, ·⟫ ^ m` is a combination of the powers `⟪a, ·⟫ ^ m` with `a` in a prescribed set `Ω`
of directions (`OrthonormalBasis.pow_inner_mem_span_pow_inner_iff`): it is exactly when every
homogeneous polynomial of degree `m` in the coordinates that vanishes on `Ω` vanishes at `c`.
Polarization in two variables also shows, without any finiteness assumption on `E`, that the
product of members of these spans for `s` and `t` lies in the span for `s + t`
(`TauCeti.mul_mem_polynomialsOfDegreeLE`).

## Main definitions

* `TauCeti.polynomialsOfDegreeLE E t`: the span of the powers `⟪a, ·⟫ ^ k` with `k ≤ t`; for
  finite-dimensional `E`, the polynomial functions of degree at most `t` on `E`.

## Main results

* `TauCeti.polynomialsOfDegreeLE_le_iff`, `TauCeti.mem_polynomialsOfDegreeLE_iff`:
  universal-property and membership characterizations of `polynomialsOfDegreeLE E t`.
* `OrthonormalBasis.polynomialsOfDegreeLE_eq_map`: in the coordinates of an orthonormal basis
  indexed by `ι`, `polynomialsOfDegreeLE E t` is the image of `polynomialsDegLE ι t`.
* `OrthonormalBasis.polynomialsOfDegreeLE_le_iff_eval`: containment in a submodule can be
  checked on coordinate polynomials of total degree at most `t`.
* `TauCeti.polynomialsOfDegreeLE_euclideanSpace`: on `EuclideanSpace ℝ ι` the two spaces agree.
* `OrthonormalBasis.pow_inner_mem_span_pow_inner_iff`: the power `⟪c, ·⟫ ^ m` lies in the span of
  the powers `⟪a, ·⟫ ^ m` with `a ∈ Ω` exactly when every homogeneous polynomial of degree `m`
  in the coordinates of an orthonormal basis that vanishes on `Ω` vanishes at `c`.
* `TauCeti.eval_inner_mem_polynomialsOfDegreeLE`: a homogeneous polynomial of degree `d`
  evaluated at linear forms `⟪a i, ·⟫` has degree at most `d`.
* `TauCeti.mul_mem_polynomialsOfDegreeLE`, `Finset.prod_mem_polynomialsOfDegreeLE`: products add
  degrees.
* The instance `FiniteDimensional ℝ (polynomialsOfDegreeLE E t)` when `E` is finite-dimensional.
* `TauCeti.continuous_of_mem_polynomialsOfDegreeLE`: polynomial functions are continuous.

## References

* P. Delsarte, J. M. Goethals and J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6
  (1977), 363–388, §2 (polynomial functions on the sphere).
* Allan Pinkus, *Ridge Functions*, Cambridge Tracts in Mathematics 205, Cambridge University
  Press, 2015: Corollary 5.2, p. 38 (powers of linear forms with prescribed directions).
-/

public section

noncomputable section

open MvPolynomial
open scoped InnerProductSpace

namespace TauCeti

section Basic

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The span of the powers `⟪a, ·⟫ ^ k` with `k ≤ t` in the real functions on a real inner
product space `E`. When `E` is finite-dimensional, these are exactly the polynomial functions of
degree `≤ t` on `E` (`OrthonormalBasis.polynomialsOfDegreeLE_eq_map`). -/
def polynomialsOfDegreeLE (t : ℕ) : Submodule ℝ (E → ℝ) :=
  Submodule.span ℝ {f | ∃ (a : E) (k : ℕ), k ≤ t ∧ f = fun x ↦ ⟪a, x⟫_ℝ ^ k}

/-- `polynomialsOfDegreeLE E t` is spanned by the powers `⟪a, ·⟫ ^ k` with `k ≤ t`. -/
theorem polynomialsOfDegreeLE_def (t : ℕ) :
    polynomialsOfDegreeLE E t =
      Submodule.span ℝ {f | ∃ (a : E) (k : ℕ), k ≤ t ∧ f = fun x ↦ ⟪a, x⟫_ℝ ^ k} :=
  (rfl)

/-- A submodule contains `polynomialsOfDegreeLE E t` if and only if it contains every power
`⟪a, ·⟫ ^ k` with `k ≤ t`. -/
theorem polynomialsOfDegreeLE_le_iff {t : ℕ} {M : Submodule ℝ (E → ℝ)} :
    polynomialsOfDegreeLE E t ≤ M ↔ ∀ (a : E) (k : ℕ), k ≤ t → (fun x ↦ ⟪a, x⟫_ℝ ^ k) ∈ M := by
  rw [polynomialsOfDegreeLE_def, Submodule.span_le]
  exact ⟨fun h a k hk ↦ h ⟨a, k, hk, rfl⟩, by rintro h _ ⟨a, k, hk, rfl⟩; exact h a k hk⟩

/-- A function belongs to `polynomialsOfDegreeLE E t` if and only if it is a finite linear
combination of powers `⟪aᵢ, ·⟫ ^ kᵢ` with `kᵢ ≤ t`. -/
theorem mem_polynomialsOfDegreeLE_iff {t : ℕ} {f : E → ℝ} :
    f ∈ polynomialsOfDegreeLE E t ↔
      ∃ (m : ℕ) (c : Fin m → ℝ) (a : Fin m → E) (k : Fin m → ℕ),
        (∀ i, k i ≤ t) ∧ f = fun x ↦ ∑ i, c i * ⟪a i, x⟫_ℝ ^ k i := by
  constructor
  · intro hf
    rw [polynomialsOfDegreeLE_def, Submodule.mem_span_set'] at hf
    obtain ⟨m, c, g, rfl⟩ := hf
    choose a k hk hg using fun i ↦ (g i).property
    refine ⟨m, c, a, k, hk, ?_⟩
    ext x
    simp [hg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · rintro ⟨m, c, a, k, hk, rfl⟩
    have h : (fun x ↦ ∑ i : Fin m, c i * ⟪a i, x⟫_ℝ ^ k i) =
        ∑ i : Fin m, c i • (fun x ↦ ⟪a i, x⟫_ℝ ^ k i) := by
      ext x
      simp [Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a i, k i, hk i, rfl⟩)

variable {E}

/-- The power `⟪a, ·⟫ ^ k` is a polynomial function of degree at most `t` when `k ≤ t`. -/
theorem inner_pow_mem_polynomialsOfDegreeLE {t k : ℕ} (hk : k ≤ t) (a : E) :
    (fun x ↦ ⟪a, x⟫_ℝ ^ k) ∈ polynomialsOfDegreeLE E t :=
  Submodule.subset_span ⟨a, k, hk, rfl⟩

/-- Increasing the degree bound enlarges the space of polynomial functions. -/
theorem polynomialsOfDegreeLE_mono : Monotone (polynomialsOfDegreeLE E) := fun _ _ h ↦
  Submodule.span_mono fun _ ⟨a, k, hk, hf⟩ ↦ ⟨a, k, hk.trans h, hf⟩

/-- Constant functions are polynomial functions of every degree bound. -/
@[simp]
theorem const_mem_polynomialsOfDegreeLE (t : ℕ) (c : ℝ) :
    (fun _ : E ↦ c) ∈ polynomialsOfDegreeLE E t := by
  convert Submodule.smul_mem _ c (inner_pow_mem_polynomialsOfDegreeLE (Nat.zero_le t) (0 : E))
    using 1
  ext
  simp

/-- Polynomial functions are continuous. -/
theorem continuous_of_mem_polynomialsOfDegreeLE {t : ℕ} {f : E → ℝ}
    (hf : f ∈ polynomialsOfDegreeLE E t) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, k, -, rfl⟩ := hf
    fun_prop
  | zero => exact continuous_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.const_smul c

/-- A homogeneous polynomial `p` of degree `d`, evaluated at the linear forms `⟪a i, ·⟫`, is a
polynomial function of degree at most `d`. -/
theorem eval_inner_mem_polynomialsOfDegreeLE {σ : Type*} {d : ℕ}
    {p : MvPolynomial σ ℝ} (hp : p ∈ homogeneousSubmodule σ ℝ d) (a : σ → E) :
    (fun x ↦ eval (fun i ↦ ⟪a i, x⟫_ℝ) p) ∈ polynomialsOfDegreeLE E d := by
  obtain ⟨n, f, hf, q, rfl⟩ := MvPolynomial.exists_fin_rename p
  have hq : q ∈ homogeneousSubmodule (Fin n) ℝ d := by
    rw [mem_homogeneousSubmodule] at hp ⊢
    intro m hm
    have hdeg := hp (by rwa [MvPolynomial.coeff_rename_mapDomain f hf])
    simpa [Finsupp.weight_apply, Finsupp.sum_mapDomain_index] using hdeg
  -- by polarization on `Fin n`, `q` is a combination of powers `(∑ j, y j • X j) ^ d`
  rw [← TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule Set.univ
    (fun r hr ↦ MvPolynomial.funext fun x ↦ by simpa using hr x trivial)] at hq
  let φ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] (E → ℝ) :=
    LinearMap.pi fun x ↦ (aeval fun j ↦ ⟪a (f j), x⟫_ℝ).toLinearMap
  have h := Submodule.mem_map_of_mem (f := φ) hq
  rw [Submodule.map_span] at h
  convert Submodule.span_le.2 ?_ h using 1
  · ext x
    simpa [φ, Function.comp_def] using MvPolynomial.eval_rename f (fun i ↦ ⟪a i, x⟫_ℝ) q
  · rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩
    rw [SetLike.mem_coe]
    convert inner_pow_mem_polynomialsOfDegreeLE le_rfl (∑ j, y j • a (f j)) using 1
    ext x
    simp [φ, sum_inner, real_inner_smul_left]

/-- The product of polynomial functions of degrees at most `s` and `t` is a polynomial function of
degree at most `s + t`. -/
theorem mul_mem_polynomialsOfDegreeLE {s t : ℕ} {f g : E → ℝ}
    (hf : f ∈ polynomialsOfDegreeLE E s) (hg : g ∈ polynomialsOfDegreeLE E t) :
    f * g ∈ polynomialsOfDegreeLE E (s + t) := by
  have hle : polynomialsOfDegreeLE E s * polynomialsOfDegreeLE E t ≤
      polynomialsOfDegreeLE E (s + t) := by
    rw [polynomialsOfDegreeLE_def E s, polynomialsOfDegreeLE_def E t, Submodule.span_mul_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨a, j, hj, rfl⟩, _, ⟨c, k, hk, rfl⟩, rfl⟩
    -- the monomial `X₀ ^ j * X₁ ^ k`, evaluated at `⟪a, ·⟫` and `⟪c, ·⟫`
    have hX : (X 0 ^ j * X 1 ^ k : MvPolynomial (Fin 2) ℝ) ∈ homogeneousSubmodule _ ℝ (j + k) :=
      (mem_homogeneousSubmodule _ _).2 (by
        simpa using ((isHomogeneous_X ℝ (0 : Fin 2)).pow j).mul ((isHomogeneous_X ℝ 1).pow k))
    rw [SetLike.mem_coe]
    convert polynomialsOfDegreeLE_mono (add_le_add hj hk)
      (eval_inner_mem_polynomialsOfDegreeLE hX ![a, c]) using 1
    ext x
    simp
  exact hle (Submodule.mul_mem_mul hf hg)

/-- A finite product of polynomial functions of degrees at most `d i` is a polynomial function of
degree at most `∑ i ∈ s, d i`. -/
theorem _root_.Finset.prod_mem_polynomialsOfDegreeLE {α : Type*} (s : Finset α) {d : α → ℕ}
    {f : α → E → ℝ} (hf : ∀ i ∈ s, f i ∈ polynomialsOfDegreeLE E (d i)) :
    (∏ i ∈ s, f i) ∈ polynomialsOfDegreeLE E (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Pi.one_def]
    exact const_mem_polynomialsOfDegreeLE 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_polynomialsOfDegreeLE (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end Basic

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- In the coordinates of an orthonormal basis `b`, the polynomial functions of degree at most `t`
are the functions `x ↦ p (b.repr x)` with `p` a polynomial of total degree at most `t`. -/
theorem _root_.OrthonormalBasis.polynomialsOfDegreeLE_eq_map (b : OrthonormalBasis ι ℝ E) (t : ℕ) :
    polynomialsOfDegreeLE E t = (polynomialsDegLE ι t).map (LinearMap.funLeft ℝ ℝ b.repr) := by
  apply le_antisymm
  · -- a power of a linear form is a polynomial in the coordinates
    rw [polynomialsOfDegreeLE_def, Submodule.span_le]
    rintro _ ⟨a, k, hk, rfl⟩
    refine ⟨fun y ↦ ⟪b.repr a, y⟫_ℝ ^ k, ?_, ?_⟩
    · simpa using prod_inner_mem_polynomialsDegLE (Finset.range k) (fun _ ↦ b.repr a)
        (by simpa using hk)
    · ext x
      simp [LinearMap.funLeft_apply, b.repr.inner_map_map]
  · -- polarize each homogeneous component of a polynomial of total degree at most `t`
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (mem_polynomialsDegLE_iff ι).1 hg
    rw [← sum_homogeneousComponent p, map_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd ↦ ?_
    have hdt : d ≤ t := by
      have := Finset.mem_range.1 hd
      omega
    convert polynomialsOfDegreeLE_mono hdt
      (eval_inner_mem_polynomialsOfDegreeLE (homogeneousComponent_mem d p) b) using 1
    ext x
    simp [LinearMap.funLeft_apply, polynomialEvalₗ_apply, b.repr_apply_apply]

/-- Testing containment of the space of polynomials of degree at most `m` in a submodule
amounts to testing all coordinate polynomials of that degree bound in any orthonormal basis. -/
theorem _root_.OrthonormalBasis.polynomialsOfDegreeLE_le_iff_eval
    (u : OrthonormalBasis ι ℝ E) {m : ℕ}
    {M : Submodule ℝ (E → ℝ)} :
    polynomialsOfDegreeLE E m ≤ M ↔ ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ m →
      (fun x ↦ MvPolynomial.eval (fun i ↦ ⟪u i, x⟫_ℝ) p) ∈ M := by
  have heval (p : MvPolynomial ι ℝ) :
      LinearMap.funLeft ℝ ℝ u.repr (polynomialEvalₗ ι p) =
        fun x ↦ eval (fun i ↦ ⟪u i, x⟫_ℝ) p := by
    ext x
    simp [LinearMap.funLeft_apply, u.repr_apply_apply]
  rw [u.polynomialsOfDegreeLE_eq_map, polynomialsDegLE_def,
    Submodule.map_le_iff_le_comap, Submodule.map_le_iff_le_comap]
  simp only [IsMemLE.le_iff_mem_imp_mem, mem_restrictTotalDegree, Submodule.mem_comap, heval]

/-- **Powers of an inner product and vanishing homogeneous polynomials.** Let `u` be an orthonormal
basis of `E`, and read a polynomial `q` in the variables indexed by `ι` as the function
`x ↦ q (⟪u i, x⟫)ᵢ` on `E`. The power `x ↦ ⟪c, x⟫ ^ m` lies in the span of the powers
`x ↦ ⟪a, x⟫ ^ m` with `a ∈ Ω` if and only if every homogeneous polynomial of degree `m` that
vanishes on `Ω` vanishes at `c`. -/
theorem _root_.OrthonormalBasis.pow_inner_mem_span_pow_inner_iff (u : OrthonormalBasis ι ℝ E)
    (Ω : Set E) (c : E) (m : ℕ) :
    (fun x ↦ ⟪c, x⟫_ℝ ^ m) ∈ Submodule.span ℝ ((fun a x ↦ ⟪a, x⟫_ℝ ^ m) '' Ω) ↔
      ∀ q : MvPolynomial ι ℝ, q.IsHomogeneous m →
        (∀ a ∈ Ω, eval (fun i ↦ ⟪u i, a⟫_ℝ) q = 0) → eval (fun i ↦ ⟪u i, c⟫_ℝ) q = 0 := by
  -- evaluation in the coordinates of `u` is injective, and sends powers of linear forms to
  -- powers of inner products
  let ev : MvPolynomial ι ℝ →ₗ[ℝ] (E → ℝ) :=
    (LinearMap.funLeft ℝ ℝ u.repr).comp (polynomialEvalₗ ι)
  have hev : Function.Injective ev :=
    (LinearMap.funLeft_injective_of_surjective ℝ ℝ _ u.repr.surjective).comp
      (polynomialEvalₗ_injective ι)
  have hpow (a : E) :
      ev ((∑ i, ⟪u i, a⟫_ℝ • X i : MvPolynomial ι ℝ) ^ m) = fun x ↦ ⟪a, x⟫_ℝ ^ m := by
    ext x
    simp [ev, LinearMap.funLeft_apply, u.repr_apply_apply, ← u.sum_inner_mul_inner a x,
      real_inner_comm a]
  have himage : (fun a x ↦ ⟪a, x⟫_ℝ ^ m) '' Ω = ev ''
      ((fun y ↦ (∑ i, y i • X i : MvPolynomial ι ℝ) ^ m) '' ((fun a i ↦ ⟪u i, a⟫_ℝ) '' Ω)) := by
    simp only [Set.image_image, hpow]
  rw [← hpow c, himage, ← Submodule.map_span, ← SetLike.mem_coe, Submodule.map_coe,
    hev.mem_set_image, SetLike.mem_coe, TauCeti.MvPolynomial.sum_smul_X_pow_mem_span_iff]
  simp only [Set.forall_mem_image]

/-- On `EuclideanSpace ℝ ι`, the polynomial functions of degree at most `t` are those given by
polynomials of total degree at most `t` in the coordinates. -/
theorem polynomialsOfDegreeLE_euclideanSpace (t : ℕ) :
    polynomialsOfDegreeLE (EuclideanSpace ℝ ι) t = polynomialsDegLE ι t := by
  rw [(EuclideanSpace.basisFun ι ℝ).polynomialsOfDegreeLE_eq_map]
  convert Submodule.map_id _
  ext f x
  have hx : (EuclideanSpace.basisFun ι ℝ).repr x = x := by
    ext i
    simp
  simp [LinearMap.funLeft_apply, hx]

/-- On a finite-dimensional real inner product space, the polynomial functions of degree at most
`t` form a finite-dimensional space. -/
instance [FiniteDimensional ℝ E] (t : ℕ) : FiniteDimensional ℝ (polynomialsOfDegreeLE E t) := by
  rw [(stdOrthonormalBasis ℝ E).polynomialsOfDegreeLE_eq_map]
  infer_instance

end Coordinates

end TauCeti
