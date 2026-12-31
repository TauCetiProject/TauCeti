/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Defs

/-!
# Twisting cocycles over a differential graded algebra

A **twisting cocycle** on a finite set `P` of generators graded by `ind : P → ℤ`, with values in a
differential graded algebra `(𝒜, d)`, is a matrix `m : P → P → A` of homogeneous elements which
satisfies the twisting equation

`d (m x y) = Σ_z (-1) ^ (ind x - ind z) • (m x z * m z y)`

and the one-sidedness condition `m x y = 0` whenever `ind x ≤ ind y`.  It is the Barraud–Cornea
structure that the compactified trajectory spaces of a Morse or Floer theory produce, by evaluating
their fundamental chains into chains on a loop space, and it is the only input of the twisted
complex `𝓕 ⊗ ⟨P⟩` of `TauCeti.Algebra.Homology.DG.Twisted.Complex`.

The source works with homological gradings, where `m x y` has degree `ind x - ind y - 1`.  Tau
Ceti's differential graded algebras are cohomologically graded, and the bridge `C^{-n} = C_n` puts
`m x y` in cohomological degree `ind y - ind x + 1`.  The twisting equation itself carries no
grading and is stated verbatim.

The one-sidedness condition is part of the data.  It does not follow from the degree and the
twisting equation over an arbitrary differential graded algebra: over `ℚ[ε]/(ε²)` with `ε` in
cohomological degree `1` and `d = 0`, one generator `x` with `m x x = ε` satisfies both.  It is
automatic over a cohomologically nonpositive algebra, since then the degree `ind y - ind x + 1` is
positive when `ind x ≤ ind y` (`TauCeti.TwistingCocycle.one_sided_of_nonpos`).  The cubical chains
on a loop space are cohomologically nonpositive, so for every geometric cocycle the condition is a
lemma.

## Main definitions

* `TauCeti.TwistingCocycle`: the structure, with fields `mem_graded`, `twisting` and `one_sided`.
* `TauCeti.TwistingCocycle.regrade`: the same matrix, with the grading of the generators moved by a
  constant.
* `TauCeti.TwistingCocycle.ofNonpos`: a twisting cocycle over a cohomologically nonpositive
  algebra, from the graded matrix and the twisting equation alone.
* `TauCeti.TwistingCocycle.ofMatrix`: the twisting cocycle of a square-zero matrix over the ground
  ring raising the degrees by one, with scalar entries.

## Main results

* `TauCeti.TwistingCocycle.one_sided_of_nonpos`: over a cohomologically nonpositive algebra, the
  degree condition alone forces one-sidedness.
* `TauCeti.TwistingCocycle.m_self`: the diagonal of a twisting cocycle vanishes.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 1.9.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 3.
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007).
-/

public section

namespace TauCeti

universe uR uA uP

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A] in
/-- A **twisting cocycle** with values in the differential graded algebra `(𝒜, d)`, on the finite
set `P` of generators graded by `ind`.  The entry `m x y` is the coefficient of `y` in the twisted
differential of `x`.  It is homogeneous of cohomological degree `ind y - ind x + 1`, the matrix
satisfies the twisting equation `d (m x y) = Σ_z (-1) ^ (ind x - ind z) • (m x z * m z y)`, and it
is strictly upper triangular for the order by `ind`: `m x y = 0` whenever `ind x ≤ ind y`. -/
structure TwistingCocycle (𝒜 : ℤ → Submodule R A) (d : A →ₗ[R] A) (P : Type uP) [Fintype P]
    (ind : P → ℤ) where
  /-- The coefficient of `y` in the twisted differential of `x`. -/
  m : P → P → A
  /-- Each entry is homogeneous, of cohomological degree `ind y - ind x + 1`. -/
  mem_graded : ∀ x y, m x y ∈ 𝒜 (ind y - ind x + 1)
  /-- The twisting equation, in the source's homological sign convention. -/
  twisting : ∀ x y, d (m x y) = ∑ z, (ind x - ind z).negOnePow • (m x z * m z y)
  /-- One-sidedness: the matrix is strictly upper triangular for the order by `ind`. -/
  one_sided : ∀ x y, ind x ≤ ind y → m x y = 0

namespace TwistingCocycle

section Semiring

variable {R : Type uR} {A : Type uA} [Semiring R] [AddCommMonoid A] [Module R A]
  {𝒜 : ℤ → Submodule R A} {P : Type uP} {ind : P → ℤ}

/-- Over a cohomologically nonpositive algebra, the degree condition alone forces one-sidedness:
an entry `m x y` with `ind x ≤ ind y` lives in a positive degree, where the algebra vanishes.  This
is the situation of the cubical chains on a loop space.  No differential and no twisting equation
is involved. -/
theorem one_sided_of_nonpos (m : P → P → A) (hm : ∀ x y, m x y ∈ 𝒜 (ind y - ind x + 1))
    (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) : ∀ x y, ind x ≤ ind y → m x y = 0 := by
  intro x y hxy
  have h := hm x y
  rw [h𝒜 _ (by omega)] at h
  exact (Submodule.mem_bot R).1 h

end Semiring

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} {d : A →ₗ[R] A} {P : Type uP} [Fintype P] {ind : P → ℤ}

@[ext]
theorem ext {m₁ m₂ : TwistingCocycle 𝒜 d P ind} (h : ∀ x y, m₁.m x y = m₂.m x y) : m₁ = m₂ := by
  cases m₁; cases m₂
  congr
  funext x y
  exact h x y

/-- The diagonal of a twisting cocycle vanishes. -/
@[simp]
theorem m_self (m : TwistingCocycle 𝒜 d P ind) (x : P) : m.m x x = 0 :=
  m.one_sided x x le_rfl

/-- Entries below or on the diagonal vanish. -/
theorem m_eq_zero_of_le (m : TwistingCocycle 𝒜 d P ind) {x y : P} (hxy : ind x ≤ ind y) :
    m.m x y = 0 :=
  m.one_sided x y hxy

/-- On at most one generator a twisting cocycle vanishes, by one-sidedness. -/
theorem m_eq_zero_of_subsingleton [Subsingleton P] (m : TwistingCocycle 𝒜 d P ind) (x y : P) :
    m.m x y = 0 :=
  m.one_sided x y (congrArg ind (Subsingleton.elim x y)).le

/-- The entries between generators whose indices differ by one have degree zero. -/
theorem m_mem_zero_of_eq_add_one (m : TwistingCocycle 𝒜 d P ind) {x y : P}
    (hxy : ind x = ind y + 1) : m.m x y ∈ 𝒜 0 := by
  have h := m.mem_graded x y
  have hdeg : ind y - ind x + 1 = 0 := by omega
  rwa [hdeg] at h

/-- The entries between generators whose indices differ by two have degree `-1`. -/
theorem m_mem_neg_one_of_eq_add_two (m : TwistingCocycle 𝒜 d P ind) {x y : P}
    (hxy : ind x = ind y + 2) : m.m x y ∈ 𝒜 (-1) := by
  have h := m.mem_graded x y
  have hdeg : ind y - ind x + 1 = -1 := by omega
  rwa [hdeg] at h

/-- A product of two consecutive entries vanishes unless the middle generator has strictly
intermediate index, by one-sidedness. -/
theorem m_mul_m_eq_zero_of_not_lt_lt (m : TwistingCocycle 𝒜 d P ind) {x y z : P}
    (h : ¬(ind z < ind y ∧ ind y < ind x)) : m.m x y * m.m y z = 0 := by
  rcases le_or_gt (ind x) (ind y) with hxy | hxy
  · rw [m.one_sided x y hxy, zero_mul]
  · rw [m.one_sided y z (by omega), mul_zero]

/-- The entries between generators whose indices differ by one are cycles: no generator has an
index strictly between theirs. -/
theorem d_m_eq_zero_of_eq_add_one (m : TwistingCocycle 𝒜 d P ind) {x y : P}
    (hxy : ind x = ind y + 1) : d (m.m x y) = 0 := by
  rw [m.twisting x y]
  exact Finset.sum_eq_zero fun z _ ↦ by
    rw [m.m_mul_m_eq_zero_of_not_lt_lt (by omega), smul_zero]

/-- **The twisting equation at index difference two**: between generators whose indices differ
by two, the sum of the products of the entries through the generators of the intermediate index
is minus the differential of the entry. -/
theorem sum_m_mul_m_of_eq_add_two (m : TwistingCocycle 𝒜 d P ind) {x z : P}
    (hxz : ind x = ind z + 2) : ∑ y, m.m x y * m.m y z = -d (m.m x z) := by
  rw [m.twisting x z, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : ind y = ind z + 1
  · have hdeg : ind x - ind y = 1 := by omega
    simp [hdeg]
  · rw [m.m_mul_m_eq_zero_of_not_lt_lt (by omega), smul_zero, neg_zero]

/-- The twisting equation at index difference two, as a sum over the generators of the
intermediate index only. -/
theorem sum_subtype_m_mul_m_of_eq_add_two (m : TwistingCocycle 𝒜 d P ind) {x z : P} (q : ℤ)
    (hx : ind x = q + 1 + 1) (hz : ind z = q) :
    ∑ y : {y : P // ind y = q + 1}, m.m x y * m.m y z = -d (m.m x z) := by
  rw [← m.sum_m_mul_m_of_eq_add_two (by omega),
    ← Finset.sum_subtype (Finset.univ.filter fun y ↦ ind y = q + 1) (by simp)
      fun y ↦ m.m x y * m.m y z]
  refine Finset.sum_filter_of_ne fun y _ hy ↦ ?_
  by_contra hne
  exact hy (m.m_mul_m_eq_zero_of_not_lt_lt (by omega))

/-- The zero matrix is a twisting cocycle: both sides of the twisting equation vanish. -/
instance : Zero (TwistingCocycle 𝒜 d P ind) where
  zero :=
    { m := fun _ _ ↦ 0
      mem_graded := fun _ _ ↦ Submodule.zero_mem _
      twisting := fun _ _ ↦ by simp
      one_sided := fun _ _ _ ↦ rfl }

@[simp]
theorem zero_m (x y : P) : (0 : TwistingCocycle 𝒜 d P ind).m x y = 0 :=
  rfl

/-- A twisting cocycle over a cohomologically nonpositive algebra, from the graded matrix and the
twisting equation alone: one-sidedness is supplied by `one_sided_of_nonpos`. -/
def ofNonpos (m : P → P → A) (hm : ∀ x y, m x y ∈ 𝒜 (ind y - ind x + 1))
    (ht : ∀ x y, d (m x y) = ∑ z, (ind x - ind z).negOnePow • (m x z * m z y))
    (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) : TwistingCocycle 𝒜 d P ind where
  m := m
  mem_graded := hm
  twisting := ht
  one_sided := one_sided_of_nonpos m hm h𝒜

@[simp]
theorem ofNonpos_m (m : P → P → A) (hm : ∀ x y, m x y ∈ 𝒜 (ind y - ind x + 1))
    (ht : ∀ x y, d (m x y) = ∑ z, (ind x - ind z).negOnePow • (m x z * m z y))
    (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) : (ofNonpos m hm ht h𝒜).m = m := by
  rw [ofNonpos]

/-- **Regrading the generators by a constant.** The degree conditions, the signs of the twisting
equation and one-sidedness involve the grading `ind` of the generators only through differences
`ind y - ind x`, so the matrix of a twisting cocycle for `ind` is a twisting cocycle for every
grading `ind'` with `ind' x = ind x + c`. Its twisted complex is the twisted complex of the
original cocycle shifted by `c` (`TauCeti.TwistingCocycle.twistedCochainComplexRegradeIso`). -/
def regrade (m : TwistingCocycle 𝒜 d P ind) {ind' : P → ℤ} (c : ℤ)
    (hc : ∀ x, ind' x = ind x + c) : TwistingCocycle 𝒜 d P ind' where
  m := m.m
  mem_graded x y := by
    convert m.mem_graded x y using 2
    rw [hc, hc]
    ring
  twisting x y := by
    simp only [m.twisting, hc, add_sub_add_right_eq_sub]
  one_sided x y hxy := m.one_sided x y (by rw [hc, hc] at hxy; omega)

@[simp]
theorem regrade_m (m : TwistingCocycle 𝒜 d P ind) {ind' : P → ℤ} (c : ℤ)
    (hc : ∀ x, ind' x = ind x + c) : (m.regrade c hc).m = m.m :=
  (rfl)

section OfMatrix

variable [GradedAlgebra 𝒜] (hd : d 1 = 0) (c : Matrix P P R)
  (hc : ∀ x y, c x y ≠ 0 → -ind y = -ind x + 1) (hcc : c * c = 0)

/-- **The twisting cocycle of a scalar matrix.** A square-zero matrix `c` over the ground ring which
raises the degrees `-ind` by one is a twisting cocycle with the entries `algebraMap R A (c x y)`,
scalars of degree zero: each nonzero term of the twisting equation has the sign `-1`, so the
equation is `0 = -(c * c) x y`. Of the differential only `d 1 = 0` is needed, which holds in every
differential graded algebra (`TauCeti.IsDGAlgebra.map_one_eq_zero`). This is the twisting cocycle of
a Floer or Morse differential with coefficients in the ground ring. -/
def ofMatrix : TwistingCocycle 𝒜 d P ind where
  m x y := algebraMap R A (c x y)
  mem_graded x y := by
    by_cases hxy : c x y = 0
    · rw [hxy, map_zero]
      exact zero_mem _
    · rw [show ind y - ind x + 1 = 0 by linarith [hc x y hxy]]
      exact SetLike.algebraMap_mem_graded 𝒜 _
  twisting x y := by
    -- The nonzero terms of the sum all have the sign `-1`.
    have hterm (z : P) : (ind x - ind z).negOnePow •
        (algebraMap R A (c x z) * algebraMap R A (c z y)) = -algebraMap R A (c x z * c z y) := by
      by_cases hxz : c x z = 0
      · simp [hxz]
      · rw [show ind x - ind z = 1 by linarith [hc x z hxz], Int.negOnePow_one, Units.neg_smul,
          one_smul, map_mul]
    simp_rw [hterm, Finset.sum_neg_distrib, ← map_sum]
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hd, smul_zero, ← Matrix.mul_apply, hcc,
      Matrix.zero_apply, map_zero, neg_zero]
  one_sided x y hxy := by
    by_cases hxy' : c x y = 0
    · rw [hxy', map_zero]
    · linarith [hc x y hxy']

/-- The entries of the twisting cocycle of a scalar matrix are its entries, as scalars. -/
@[simp]
theorem ofMatrix_m (x y : P) :
    (ofMatrix (𝒜 := 𝒜) hd c hc hcc).m x y = algebraMap R A (c x y) :=
  (rfl)

/-- The entries of the twisting cocycle of a scalar matrix act on every module by the entries of
the matrix. -/
theorem op_ofMatrix_m_smul {M : Type*} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
    [IsScalarTower R Aᵐᵒᵖ M] (x y : P) (α : M) :
    MulOpposite.op ((ofMatrix (𝒜 := 𝒜) hd c hc hcc).m x y) • α = c x y • α := by
  rw [ofMatrix_m, ← MulOpposite.algebraMap_apply, algebraMap_smul]

end OfMatrix

end TwistingCocycle

end TauCeti
