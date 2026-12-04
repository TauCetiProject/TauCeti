/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.EulerDerivation
public import TauCeti.Algebra.MvPolynomial.Laurent.NewtonPolytope
public import TauCeti.Analysis.Convex.Exposed
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Face polynomials, Newton nondegeneracy and convenience of a Laurent polynomial

Let `φ = ∑ a_m x^m` be a Laurent polynomial in the variables `K` with Newton polytope
`Δ(φ) = conv({0} ∪ supp φ)` (`TauCeti.LaurentRing.newtonPolytope`). For a subset `σ` of `K → ℝ`,
the **face polynomial** `φ_σ = ∑_{m ∈ σ} a_m x^m` (`TauCeti.LaurentRing.facePolynomial`) keeps the
monomials of `φ` whose exponent lies in `σ`.

`φ` is **Newton nondegenerate** (`TauCeti.LaurentRing.IsNewtonNondegenerate`) if for every nonempty
exposed face `σ` of `Δ(φ)` not containing the origin, the Euler derivatives
`θ_1 φ_σ, …, θ_n φ_σ` of the face polynomial, where `θ_j = x_j ∂/∂x_j`, have no common zero on the
torus. Points of the torus are families of units of the coefficient ring, so over an algebraically
closed field this is the nondegeneracy condition of Kouchnirenko and of Adolphson–Sperber; over
another ring one first extends scalars. The faces of a polytope are exactly its exposed faces.
Together with `dim Δ(φ) = n`, nondegeneracy is the hypothesis under which the twisted de Rham
complex of the torus with differential `d + dφ ∧` has cohomology only in the top degree, of
dimension `n! · vol Δ(φ)` (Adolphson–Sperber). Without full dimension this fails: `φ = 0` is
nondegenerate, and its twisted complex is the de Rham complex of the torus.

A nonempty exposed face `σ` of `Δ(φ)` not containing `0` is cut out by a continuous linear
functional `l` which equals some `c > 0` on `σ` and is at most `c` on `Δ(φ)`
(`IsExposed.eq_setOf_apply_eq_of_zero_notMem`). It contains an exponent of `φ`
(`TauCeti.LaurentRing.exists_mem_support_latticePoint_mem_of_isExposed`), so `φ_σ ≠ 0`. Euler's
identity `∑ⱼ l(eⱼ) θⱼ φ_σ = c φ_σ`
(`TauCeti.LaurentRing.sum_algebraMap_smul_eulerDerivation_of_forall_apply_eq`) shows that over a
real algebra a common zero of the `θⱼ φ_σ` is a zero of `φ_σ`, so that nondegeneracy agrees with
Yu's formulation, which also asks `φ_σ` to vanish
(`TauCeti.LaurentRing.isNewtonNondegenerate_iff_not_exists_aeval_facePolynomial_eq_zero`).

`φ` is **convenient** (`TauCeti.LaurentRing.IsConvenient`) if the origin is an interior point of
`Δ(φ)`. Then the cone over `Δ(φ)` is the whole space, and for finitely many variables `Δ(φ)` is full
dimensional.

## Main definitions

* `TauCeti.LaurentRing.facePolynomial φ σ`: the part of `φ` supported on exponents in `σ`.
* `TauCeti.LaurentRing.IsNewtonNondegenerate φ`: Newton nondegeneracy.
* `TauCeti.LaurentRing.IsConvenient φ`: the origin is an interior point of `Δ(φ)`.

## Main results

* `TauCeti.LaurentRing.isNewtonNondegenerate_iff_not_exists_aeval_facePolynomial_eq_zero`: over a
  real algebra, nondegeneracy in Yu's form.
* `TauCeti.LaurentRing.isNewtonNondegenerate_single_iff`: a monomial `r x^m` with `r ≠ 0` is
  nondegenerate exactly when `m = 0` or some `m_j r` is nonzero; so `x_i` is nondegenerate
  (`TauCeti.LaurentRing.isNewtonNondegenerate_X`), while `x^p` is degenerate in characteristic `p`.
* `TauCeti.LaurentRing.isNewtonNondegenerate_sum_X_add_inv` and
  `TauCeti.LaurentRing.isConvenient_sum_X_add_inv`: `∑ᵢ (x_i + x_i⁻¹)` is nondegenerate and
  convenient.
* `TauCeti.LaurentRing.not_isNewtonNondegenerate_X_add_X_sq`: over a nontrivial ring,
  `(x + y)²` is degenerate, its edge from `(2, 0)` to `(0, 2)` having the Euler derivatives
  `2x(x + y)` and `2y(x + y)`.
* `TauCeti.LaurentRing.IsConvenient.hull_newtonPolytope_eq_top` and
  `TauCeti.LaurentRing.IsConvenient.affineSpan_newtonPolytope_eq_top`: a convenient Laurent
  polynomial has the whole space as Newton cone and a full-dimensional Newton polytope.

## References

* A. G. Kouchnirenko, *Polyèdres de Newton et nombres de Milnor*, Invent. Math. 32 (1976), §1,
  Définition 1.19, for nondegeneracy and convenience.
* A. Adolphson and S. Sperber, *On twisted de Rham cohomology*, Nagoya Math. J. 146 (1997), §2,
  for nondegeneracy with respect to the Newton polytope at the origin.
* J.-D. Yu, *Irregular Hodge filtration on twisted de Rham cohomology*, Manuscripta Math. 144
  (2014), §4, Definition, for nondegeneracy phrased with the face polynomial itself.
-/

public section

open AddMonoidAlgebra

namespace TauCeti.LaurentRing

variable {R K : Type*}

/-! ### Face polynomials -/

section Semiring

variable [Semiring R]

/-- The **face polynomial** `φ_σ = ∑_{m ∈ σ} a_m x^m` of `φ = ∑ a_m x^m` along a subset `σ` of
`K → ℝ`: the part of `φ` supported on the exponents whose lattice point lies in `σ`. -/
noncomputable def facePolynomial (φ : LaurentRing R K) (σ : Set (K → ℝ)) : LaurentRing R K :=
  letI := Classical.decPred fun m : K →₀ ℤ ↦ latticePoint m ∈ σ
  .ofCoeff <| φ.coeff.filter fun m ↦ latticePoint m ∈ σ

variable {φ ψ : LaurentRing R K} {σ : Set (K → ℝ)} {m : K →₀ ℤ}

theorem coeff_facePolynomial [Decidable (latticePoint m ∈ σ)] :
    (facePolynomial φ σ).coeff m = if latticePoint m ∈ σ then φ.coeff m else 0 := by
  rw [facePolynomial, coeff_ofCoeff, Finsupp.filter_apply]
  congr

@[simp]
theorem coeff_facePolynomial_of_mem (h : latticePoint m ∈ σ) :
    (facePolynomial φ σ).coeff m = φ.coeff m := by
  classical
  simp [coeff_facePolynomial, h]

@[simp]
theorem coeff_facePolynomial_of_notMem (h : latticePoint m ∉ σ) :
    (facePolynomial φ σ).coeff m = 0 := by
  classical
  simp [coeff_facePolynomial, h]

/-- The exponents of `φ_σ` are the exponents of `φ` lying in `σ`. -/
theorem mem_support_facePolynomial_iff :
    m ∈ (facePolynomial φ σ).coeff.support ↔ m ∈ φ.coeff.support ∧ latticePoint m ∈ σ := by
  by_cases h : latticePoint m ∈ σ <;> simp [h]

theorem support_facePolynomial_subset :
    (facePolynomial φ σ).coeff.support ⊆ φ.coeff.support :=
  fun _ hm ↦ (mem_support_facePolynomial_iff.1 hm).1

/-- `φ_σ = φ` when every exponent of `φ` lies in `σ`. -/
theorem facePolynomial_eq_self (h : ∀ m ∈ φ.coeff.support, latticePoint m ∈ σ) :
    facePolynomial φ σ = φ := by
  ext m
  by_cases hm : latticePoint m ∈ σ
  · rw [coeff_facePolynomial_of_mem hm]
  · rw [coeff_facePolynomial_of_notMem hm, eq_comm, ← Finsupp.notMem_support_iff]
    exact fun h' ↦ hm (h m h')

/-- `φ_σ = 0` exactly when no exponent of `φ` lies in `σ`. -/
theorem facePolynomial_eq_zero_iff :
    facePolynomial φ σ = 0 ↔ ∀ m ∈ φ.coeff.support, latticePoint m ∉ σ := by
  refine ⟨fun h m hm hmσ ↦ ?_, fun h ↦ ?_⟩
  · simpa [h] using mem_support_facePolynomial_iff.2 ⟨hm, hmσ⟩
  · ext m
    by_cases hm : latticePoint m ∈ σ
    · rw [coeff_facePolynomial_of_mem hm, coeff_zero, Finsupp.zero_apply,
        ← Finsupp.notMem_support_iff]
      exact fun h' ↦ h m h' hm
    · rw [coeff_facePolynomial_of_notMem hm, coeff_zero, Finsupp.zero_apply]

@[simp]
theorem facePolynomial_univ : facePolynomial φ Set.univ = φ :=
  facePolynomial_eq_self fun _ _ ↦ trivial

@[simp]
theorem facePolynomial_empty : facePolynomial φ ∅ = 0 :=
  facePolynomial_eq_zero_iff.2 fun _ _ ↦ id

@[simp]
theorem facePolynomial_zero : facePolynomial (0 : LaurentRing R K) σ = 0 :=
  facePolynomial_eq_zero_iff.2 fun _ hm ↦ absurd hm (by simp)

@[simp]
theorem facePolynomial_add :
    facePolynomial (φ + ψ) σ = facePolynomial φ σ + facePolynomial ψ σ := by
  ext m
  by_cases hm : latticePoint m ∈ σ <;> simp [hm]

theorem facePolynomial_single [Decidable (latticePoint m ∈ σ)] (r : R) :
    facePolynomial (single m r) σ = if latticePoint m ∈ σ then single m r else 0 := by
  have h (m' : K →₀ ℤ) (hm' : m' ∈ (single m r).coeff.support) : m' = m := by
    rw [coeff_single] at hm'
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hm')
  split_ifs with hm
  · exact facePolynomial_eq_self fun m' hm' ↦ h m' hm' ▸ hm
  · exact facePolynomial_eq_zero_iff.2 fun m' hm' ↦ h m' hm' ▸ hm

end Semiring

section CommRing

variable [CommRing R] {φ : LaurentRing R K} {σ : Set (K → ℝ)}

/-- Taking the face polynomial commutes with the Euler derivations, which act diagonally on
monomials: `θ_i (φ_σ) = (θ_i φ)_σ`. -/
theorem eulerDerivation_facePolynomial (i : K) :
    eulerDerivation i (facePolynomial φ σ) = facePolynomial (eulerDerivation i φ) σ := by
  ext m
  by_cases hm : latticePoint m ∈ σ <;> simp [hm]

end CommRing

/-! ### Exposed faces of the Newton polytope -/

section Faces

variable [Semiring R] {φ : LaurentRing R K} {σ : Set (K → ℝ)}

/-- A nonempty exposed face of the Newton polytope not containing the origin contains an exponent
of `φ`. -/
theorem exists_mem_support_latticePoint_mem_of_isExposed
    (hσ : IsExposed ℝ (newtonPolytope φ) σ) (hne : σ.Nonempty) (h0 : (0 : K → ℝ) ∉ σ) :
    ∃ m ∈ φ.coeff.support, latticePoint m ∈ σ := by
  obtain ⟨l, c, hc, hle, rfl⟩ :=
    hσ.eq_setOf_apply_eq_of_zero_notMem hne (zero_mem_newtonPolytope φ) h0
  by_contra! h
  obtain ⟨x, hx, hxc⟩ := hne
  -- otherwise `l < c` on `0` and on every exponent, hence on their convex hull `Δ(φ)`
  refine (newtonPolytope_subset_of_convex (convex_halfSpace_lt l.toLinearMap.isLinear c)
    (by simpa using hc) (fun m hm ↦ lt_of_le_of_ne (hle _ (latticePoint_mem_newtonPolytope hm))
      fun h' ↦ h m hm ⟨latticePoint_mem_newtonPolytope hm, h'⟩) hx).ne hxc

/-- The face polynomial of a nonempty exposed face of the Newton polytope not containing the
origin is nonzero. -/
theorem facePolynomial_ne_zero_of_isExposed (hσ : IsExposed ℝ (newtonPolytope φ) σ)
    (hne : σ.Nonempty) (h0 : (0 : K → ℝ) ∉ σ) : facePolynomial φ σ ≠ 0 := by
  obtain ⟨m, hm, hmσ⟩ := exists_mem_support_latticePoint_mem_of_isExposed hσ hne h0
  exact fun h ↦ facePolynomial_eq_zero_iff.1 h m hm hmσ

end Faces

/-! ### Euler's identity -/

section Euler

variable [CommRing R] [Algebra ℝ R]

/-- **Euler's identity** for a Laurent polynomial homogeneous for a real weight: if the linear
functional `l` takes the value `c` at every exponent of `f`, then `∑ⱼ l(eⱼ) θⱼ f = c f`. -/
theorem sum_algebraMap_smul_eulerDerivation_of_forall_apply_eq [Fintype K] [DecidableEq K]
    (l : (K → ℝ) →ₗ[ℝ] ℝ) {c : ℝ} {f : LaurentRing R K}
    (h : ∀ m ∈ f.coeff.support, l (latticePoint m) = c) :
    ∑ j, algebraMap ℝ R (l (Pi.single j 1)) • eulerDerivation j f = algebraMap ℝ R c • f := by
  ext m
  simp only [coeff_sum, coeff_smul, Finset.sum_apply', Finsupp.smul_apply,
    coeff_eulerDerivation, smul_eq_mul]
  by_cases hm : m ∈ f.coeff.support
  · rw [← h m hm, LinearMap.pi_apply_eq_sum_univ, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (fun k ↦ if j = k then (1 : ℝ) else 0) = Pi.single j 1 := by
      ext k
      simp [Pi.single_apply, eq_comm]
    rw [hj, smul_eq_mul, map_mul, latticePoint_apply, map_intCast]
    ring
  · simp [Finsupp.notMem_support_iff.1 hm]

variable {φ : LaurentRing R K} {σ : Set (K → ℝ)}

/-- Over a real algebra, a common zero on the torus of the Euler derivatives `θⱼ φ_σ` of the face
polynomial of a nonempty exposed face `σ` of `Δ(φ)` not containing the origin is a zero of
`φ_σ`: by Euler's identity `c φ_σ = ∑ⱼ l(eⱼ) θⱼ φ_σ` for a functional `l` exposing `σ` at the
level `c > 0`. -/
theorem aeval_facePolynomial_eq_zero_of_forall [Finite K]
    (hσ : IsExposed ℝ (newtonPolytope φ) σ) (hne : σ.Nonempty) (h0 : (0 : K → ℝ) ∉ σ)
    {z : K → Rˣ} (hz : ∀ j, aeval z (eulerDerivation j (facePolynomial φ σ)) = 0) :
    aeval z (facePolynomial φ σ) = 0 := by
  classical
  have := Fintype.ofFinite K
  obtain ⟨l, c, hc, -, rfl⟩ :=
    hσ.eq_setOf_apply_eq_of_zero_notMem hne (zero_mem_newtonPolytope φ) h0
  have h := congr_arg (aeval z) (sum_algebraMap_smul_eulerDerivation_of_forall_apply_eq (R := R)
    l.toLinearMap (c := c) (f := facePolynomial φ {x | x ∈ newtonPolytope φ ∧ l x = c})
    fun m hm ↦ (mem_support_facePolynomial_iff.1 hm).2.2)
  simp only [map_sum, map_smul, hz, smul_eq_mul, mul_zero, Finset.sum_const_zero] at h
  exact ((hc.ne'.isUnit.map (algebraMap ℝ R)).mul_right_eq_zero).1 h.symm

end Euler

/-! ### Newton nondegeneracy -/

section Nondegenerate

variable [CommRing R]

/-- **Newton nondegeneracy** (Kouchnirenko, Adolphson–Sperber): for every nonempty exposed face
`σ` of the Newton polytope `Δ(φ)` not containing the origin, the Euler derivatives
`θ_1 φ_σ, …, θ_n φ_σ` of the face polynomial have no common zero on the torus, whose points are the
families of units of `R`. The whole polytope, exposed by the zero functional, contains the origin
and is excluded, and so is the empty face.

Only points with coordinates in `R` itself are tested, so this is the classical notion of
Kouchnirenko and Adolphson–Sperber only over an algebraically closed field such as `ℂ`; over
another ring, apply it after extending scalars. For example `(x² + y²)²` is nondegenerate over
`ℝ`, since on its edge `θ_x φ_σ = 4x²(x² + y²)` has no zero on the real torus, but over `ℂ` both
Euler derivatives vanish at `(1, i)`. -/
def IsNewtonNondegenerate (φ : LaurentRing R K) : Prop :=
  ∀ σ : Set (K → ℝ), IsExposed ℝ (newtonPolytope φ) σ → σ.Nonempty → (0 : K → ℝ) ∉ σ →
    ¬ ∃ z : K → Rˣ, ∀ j, aeval z (eulerDerivation j (facePolynomial φ σ)) = 0

variable {φ : LaurentRing R K}

/-- `φ` is nondegenerate when, for every face `σ` to be tested and every point `z` of the torus,
some Euler derivative `θⱼ φ_σ` does not vanish at `z`. -/
theorem isNewtonNondegenerate_iff :
    IsNewtonNondegenerate φ ↔ ∀ σ : Set (K → ℝ), IsExposed ℝ (newtonPolytope φ) σ →
      σ.Nonempty → (0 : K → ℝ) ∉ σ →
        ∀ z : K → Rˣ, ∃ j, aeval z (eulerDerivation j (facePolynomial φ σ)) ≠ 0 := by
  simp only [IsNewtonNondegenerate, not_exists, not_forall]

/-- **Yu's form of Newton nondegeneracy.** Over a real algebra and for finitely many variables,
`φ` is nondegenerate exactly when for every nonempty exposed face `σ` of `Δ(φ)` not containing the
origin, the face polynomial `φ_σ` and its Euler derivatives have no common zero on the torus. -/
theorem isNewtonNondegenerate_iff_not_exists_aeval_facePolynomial_eq_zero [Finite K]
    [Algebra ℝ R] :
    IsNewtonNondegenerate φ ↔ ∀ σ : Set (K → ℝ), IsExposed ℝ (newtonPolytope φ) σ →
      σ.Nonempty → (0 : K → ℝ) ∉ σ → ¬ ∃ z : K → Rˣ, aeval z (facePolynomial φ σ) = 0 ∧
        ∀ j, aeval z (eulerDerivation j (facePolynomial φ σ)) = 0 :=
  forall₄_congr fun _ hσ hne h0 ↦ not_congr <| exists_congr fun _ ↦
    ⟨fun hz ↦ ⟨aeval_facePolynomial_eq_zero_of_forall hσ hne h0 hz, hz⟩, And.right⟩

/-- A Laurent polynomial with no nonzero monomial is nondegenerate: its Newton polytope is the
origin, so it has no face to test. -/
theorem isNewtonNondegenerate_zero : IsNewtonNondegenerate (0 : LaurentRing R K) :=
  fun _ hσ hne h0 _ ↦ by
    simpa using exists_mem_support_latticePoint_mem_of_isExposed hσ hne h0

/-- **Nondegeneracy of a monomial.** The monomial `r x^m` with `r ≠ 0` is nondegenerate exactly
when `m = 0`, in which case its Newton polytope is the origin, or some `m_j r` is nonzero. For
instance `x^p` is degenerate over a ring of characteristic `p`. -/
theorem isNewtonNondegenerate_single_iff {m : K →₀ ℤ} {r : R} (hr : r ≠ 0) :
    IsNewtonNondegenerate (single m r : LaurentRing R K) ↔ m = 0 ∨ ∃ j, (m j : R) * r ≠ 0 := by
  classical
  -- every face to be tested contains the exponent `m`, so the face polynomial is `r x^m`
  have hface (σ : Set (K → ℝ)) (hσ : IsExposed ℝ (newtonPolytope (single m r)) σ)
      (hne : σ.Nonempty) (h0 : (0 : K → ℝ) ∉ σ) :
      latticePoint m ∈ σ ∧ facePolynomial (single m r) σ = single m r := by
    obtain ⟨m', hm', hm'σ⟩ := exists_mem_support_latticePoint_mem_of_isExposed hσ hne h0
    rw [coeff_single, Finsupp.support_single _ hr, Finset.mem_singleton] at hm'
    subst hm'
    exact ⟨hm'σ, by simp [facePolynomial_single, hm'σ]⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- the face `{m}` of the segment `[0, m]` is exposed; test it at the point `1`
    by_contra! hm
    obtain ⟨hm0, hmj⟩ := hm
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra! h'
      exact hm0 (Finsupp.ext h')
    refine h {latticePoint m} ?_ (Set.singleton_nonempty _)
      (by simpa [eq_comm (a := (0 : K → ℝ))] using hm0) ⟨1, fun i ↦ ?_⟩
    · rw [newtonPolytope_single hr]
      exact isExposed_segment_singleton_right (ContinuousLinearMap.proj j)
        (by simp only [map_zero, ContinuousLinearMap.proj_apply, latticePoint_apply]
            exact_mod_cast hj.symm)
    · simp [facePolynomial_single, hmj i]
  · intro σ hσ hne h0 ⟨z, hz⟩
    obtain ⟨hmσ, hf⟩ := hface σ hσ hne h0
    obtain rfl | ⟨j, hj⟩ := h
    · exact h0 (by simpa using hmσ)
    · exact hj (by simpa [hf] using hz j)

/-- A variable `x_i` is nondegenerate. -/
theorem isNewtonNondegenerate_X (i : K) : IsNewtonNondegenerate (X i : LaurentRing R K) := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (X i) 0]
    exact isNewtonNondegenerate_zero
  rw [X_def, isNewtonNondegenerate_single_iff one_ne_zero]
  exact Or.inr ⟨i, by simp⟩

/-- Every exponent of `∑ᵢ (x_i + x_i⁻¹)` is a unit vector `±eⱼ`. -/
private theorem exists_eq_of_mem_support_sum_X_add_inv [Fintype K] {m : K →₀ ℤ}
    (hm : m ∈ (∑ i, (X i + (((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K))).coeff.support) :
    ∃ j, m = Finsupp.single j 1 ∨ m = -Finsupp.single j 1 := by
  classical
  by_contra! h
  refine Finsupp.mem_support_iff.1 hm ?_
  simp only [coeff_sum, coeff_add, X_def, val_inv_unitX, coeff_single, Finset.sum_apply',
    Finsupp.add_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h₂ : Finsupp.single i (-1 : ℤ) ≠ m := by
    rw [Finsupp.single_neg]
    exact (h i).2.symm
  rw [Finsupp.single_apply, Finsupp.single_apply, ite_eq_right (h i).1.symm, ite_eq_right h₂,
    add_zero]

/-- The Euler derivative `θⱼ` of `∑ᵢ (x_i + x_i⁻¹)` is `x_j - x_j⁻¹`. -/
private theorem eulerDerivation_sum_X_add_inv [Fintype K] (j : K) :
    eulerDerivation j (∑ i, (X i + (((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K))) =
      single (Finsupp.single j 1) 1 + single (-Finsupp.single j 1) (-1) := by
  classical
  rw [map_sum, Finset.sum_eq_single j (fun i _ hi ↦ by simp [X_def, val_inv_unitX, hi])
    (by simp)]
  simp [X_def, val_inv_unitX]

/-- **`∑ᵢ (x_i + x_i⁻¹)` is Newton nondegenerate.** A face of the cross-polytope not containing
the origin contains a vertex `±eⱼ` but not its opposite, so the face polynomial of
`θⱼ(∑ᵢ (x_i + x_i⁻¹)) = x_j - x_j⁻¹` is a single monomial, which vanishes nowhere on the torus. -/
theorem isNewtonNondegenerate_sum_X_add_inv [Fintype K] :
    IsNewtonNondegenerate
      (∑ i, (X i + (((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K))) := by
  classical
  set φ : LaurentRing R K := ∑ i, (X i + (((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K))
    with hφ
  intro σ hσ hne h0 ⟨z, hz⟩
  obtain ⟨m, hm, hmσ⟩ := exists_mem_support_latticePoint_mem_of_isExposed hσ hne h0
  have : Nontrivial R := nontrivial_of_ne (φ.coeff m) 0 (Finsupp.mem_support_iff.1 hm)
  obtain ⟨j, hj⟩ := exists_eq_of_mem_support_sum_X_add_inv hm
  obtain ⟨l, c, hc, -, rfl⟩ :=
    hσ.eq_setOf_apply_eq_of_zero_notMem hne (zero_mem_newtonPolytope φ) h0
  -- the vertex `m = ±eⱼ` lies on the face, at level `c > 0`, so its opposite does not
  have hopp : latticePoint (-m) ∉ {x ∈ newtonPolytope φ | l x = c} := fun h' ↦ by
    have h₁ := hmσ.2
    have h₂ := h'.2
    rw [map_neg, map_neg] at h₂
    linarith
  have hθ := hz j
  rw [hφ, eulerDerivation_facePolynomial, eulerDerivation_sum_X_add_inv, facePolynomial_add,
    facePolynomial_single, facePolynomial_single] at hθ
  obtain rfl | rfl := hj
  · rw [ite_eq_left hmσ, ite_eq_right hopp, add_zero, aeval_single_eq_zero_iff,
      Algebra.algebraMap_self, RingHom.id_apply] at hθ
    exact one_ne_zero hθ
  · rw [neg_neg] at hopp
    rw [ite_eq_right hopp, ite_eq_left hmσ, zero_add, aeval_single_eq_zero_iff,
      Algebra.algebraMap_self, RingHom.id_apply, neg_eq_zero] at hθ
    exact one_ne_zero hθ

/-- Every exponent of `(x + y)²` has coordinate sum `2`. -/
private theorem latticePoint_add_of_mem_support_X_add_X_sq {m : Fin 2 →₀ ℤ}
    (hm : m ∈ ((X 0 + X 1) ^ 2 : LaurentRing R (Fin 2)).coeff.support) :
    latticePoint m 0 + latticePoint m 1 = 2 := by
  -- every exponent of `x + y` has coordinate sum `1`
  have h₁ : ∀ m ∈ (X 0 + X 1 : LaurentRing R (Fin 2)).coeff.support,
      latticePoint m 0 + latticePoint m 1 = 1 := by
    intro m hm
    rw [coeff_add, X_def, X_def, coeff_single, coeff_single] at hm
    rcases Finset.mem_union.1 (Finsupp.support_add hm) with h | h <;>
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
        simp
  rw [sq] at hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.1 (support_coeff_mul_subset _ _ hm)
  have := h₁ m₁ hm₁
  have := h₁ m₂ hm₂
  simp only [map_add, Pi.add_apply] at *
  linarith

/-- The exponent `(2, 0)` of `x²` occurs in `(x + y)²`. -/
private theorem single_mem_support_X_add_X_sq [Nontrivial R] :
    Finsupp.single 0 2 ∈ ((X 0 + X 1) ^ 2 : LaurentRing R (Fin 2)).coeff.support := by
  have h₁ : Finsupp.single (0 : Fin 2) (1 : ℤ) + Finsupp.single 1 1 ≠ Finsupp.single 0 2 :=
    fun h ↦ by simpa using DFunLike.congr_fun h 1
  have h₂ : Finsupp.single (1 : Fin 2) (1 : ℤ) + Finsupp.single 1 1 ≠ Finsupp.single 0 2 :=
    fun h ↦ by simpa using DFunLike.congr_fun h 1
  have h₃ : Finsupp.single (0 : Fin 2) (1 : ℤ) + Finsupp.single 0 1 = Finsupp.single 0 2 := by
    rw [← Finsupp.single_add]
    rfl
  simp [sq, add_mul, mul_add, X_def, single_mul_single, coeff_add, coeff_single, h₁, h₂, h₃,
    add_comm (Finsupp.single (1 : Fin 2) (1 : ℤ))]

/-- **`(x + y)²` is degenerate** over every nontrivial ring: on the edge of its Newton polytope
from `(2, 0)` to `(0, 2)`, exposed by `(a, b) ↦ a + b`, the face polynomial is `(x + y)²` itself,
and its Euler derivatives `2x(x + y)` and `2y(x + y)` vanish at `(1, -1)`. -/
theorem not_isNewtonNondegenerate_X_add_X_sq [Nontrivial R] :
    ¬ IsNewtonNondegenerate ((X 0 + X 1) ^ 2 : LaurentRing R (Fin 2)) := by
  set φ : LaurentRing R (Fin 2) := (X 0 + X 1) ^ 2 with hφ
  let l : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1
  have hsupp (m : Fin 2 →₀ ℤ) (hm : m ∈ φ.coeff.support) : l (latticePoint m) = 2 :=
    latticePoint_add_of_mem_support_X_add_X_sq hm
  have hle : ∀ x ∈ newtonPolytope φ, l x ≤ 2 :=
    newtonPolytope_subset_of_convex (convex_halfSpace_le l.toLinearMap.isLinear 2) (by simp)
      fun m hm ↦ (hsupp m hm).le
  set σ : Set (Fin 2 → ℝ) := {x ∈ newtonPolytope φ | l x = 2} with hσ
  -- every exponent of `φ` lies on the edge `σ`, so `φ_σ = φ`
  have hsub (m : Fin 2 →₀ ℤ) (hm : m ∈ φ.coeff.support) : latticePoint m ∈ σ := by
    rw [hσ]
    exact ⟨latticePoint_mem_newtonPolytope hm, hsupp m hm⟩
  intro hnd
  refine hnd σ (ContinuousAffineMap.isExposed_setOf_eq_of_le l.toContinuousAffineMap hle)
    ⟨_, hsub _ single_mem_support_X_add_X_sq⟩ (fun h ↦ by simpa using h.2)
    ⟨![1, -1], fun j ↦ ?_⟩
  rw [facePolynomial_eq_self hsub, hφ, Derivation.leibniz_pow]
  simp

end Nondegenerate

/-! ### Convenience -/

section Convenient

variable [Semiring R] {φ : LaurentRing R K}

/-- A Laurent polynomial is **convenient** if the origin is an interior point of its Newton
polytope `Δ(φ)`. -/
def IsConvenient (φ : LaurentRing R K) : Prop :=
  (0 : K → ℝ) ∈ interior (newtonPolytope φ)

theorem isConvenient_iff : IsConvenient φ ↔ (0 : K → ℝ) ∈ interior (newtonPolytope φ) :=
  Iff.rfl

/-- The cone over the Newton polytope of a convenient Laurent polynomial is the whole space, so
every exponent has a finite Newton height. -/
theorem IsConvenient.hull_newtonPolytope_eq_top (h : IsConvenient φ) :
    ConvexCone.hull ℝ (newtonPolytope φ) = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ (ConvexCone.mem_hull_of_convex (convex_newtonPolytope φ)).2
    (absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 h)).gauge_set_nonempty

/-- The Newton polytope of a convenient Laurent polynomial in finitely many variables is full
dimensional. -/
theorem IsConvenient.affineSpan_newtonPolytope_eq_top [Finite K] (h : IsConvenient φ) :
    affineSpan ℝ (newtonPolytope φ) = ⊤ := by
  have := Fintype.ofFinite K
  rw [isConvenient_iff, newtonPolytope_def] at h
  rw [newtonPolytope_def, affineSpan_convexHull]
  exact affineSpan_eq_top_of_nonempty_interior ⟨0, h⟩

/-- `∑ᵢ (x_i + x_i⁻¹)` is convenient: its Newton polytope is the cross-polytope. -/
theorem isConvenient_sum_X_add_inv [Fintype K] [Nontrivial R] :
    IsConvenient (∑ i, (X i + (((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K))) := by
  rw [isConvenient_iff, newtonPolytope_sum_X_add_inv]
  exact zero_mem_interior_l1Ball K

end Convenient

end TauCeti.LaurentRing
