/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Cohomology of a differential of bidegree `(r, 1)`, and its products

Let `E^{s,n}`, `s ∈ ℤ`, `n ∈ ℕ`, be modules over a commutative ring `R`, with linear maps
`d : E^{s,n} → E^{s',n+1}` for `s' = s + r`, as on page `r` of a spectral sequence in filtration
degree `s` and total degree `n`. This file defines the `d`-cycles
(`TauCeti.BigradedDifferential.cycles`), the `d`-boundaries
(`TauCeti.BigradedDifferential.boundaries`) and the cohomology `ker d / im d`
(`TauCeti.BigradedDifferential.homology`) at each `(s, n)`. This differs from `LinearMap.cohomology`
of `TauCeti.Algebra.Homology.SquareZero.Graded`, whose pieces are submodules of one module graded
by a single degree: here each bidegree `(s, n)` carries its own module, such as a page of a
spectral sequence, which is a quotient of a different module in each bidegree.

Now let `E₁`, `E₂`, `E₀` carry such differentials `d₁`, `d₂`, `d₀`, and let
`m : E₁^{s,p} × E₂^{t,q} → E₀^{s+t,p+q}` be a family of bilinear maps obeying the Leibniz rule

`d₀ (m x y) = m (d₁ x) y + (-1)ᵖ m x (d₂ y)`   for `x` of total degree `p`.

Then the product of two cycles is a cycle, and the product of a boundary with a cycle, in either
order, is a boundary. So `m` descends to a product on cohomology
(`TauCeti.BigradedDifferential.homologyProduct`), computed on classes by the product of
representing cycles (`TauCeti.BigradedDifferential.homologyProduct_mk`). The products on the second
page and on the cohomology of every page of a multiplicatively filtered complex, in
`TauCeti.Algebra.Homology.SpectralSequence.Filtered.Multiplicative`, are instances.

## Main definitions

In the namespace `TauCeti.BigradedDifferential`:

* `cycles`, `boundaries`, `homology`: the cohomology `ker d / im d` at `(s, n)`.
* `cyclesProduct`: the product of cycles.
* `homologyProduct`: the product on cohomology.

## Main results

* `boundaries_le_cycles`: boundaries are cycles when `d ∘ d = 0`.
* `product_mem_cycles`, `product_mem_boundaries_left`, `product_mem_boundaries_right`: the
  Leibniz rule makes products of cycles cycles, and products of boundaries with cycles boundaries.
* `homologyProduct_mk`: the product on cohomology on classes of cycles.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Chapter 2: the spectral sequence
  of a filtered differential graded module, and its products for a filtered differential graded
  algebra.
-/

public section

noncomputable section

namespace TauCeti

namespace BigradedDifferential

variable {R : Type*} [CommRing R]

section Homology

variable {E : ℤ → ℕ → Type*} [∀ s n, AddCommGroup (E s n)] [∀ s n, Module R (E s n)] {r : ℤ}
  (d : ∀ s s' : ℤ, s + r = s' → ∀ n : ℕ, E s n →ₗ[R] E s' (n + 1))

/-- The `d`-cycles of `E^{s,n}`: the kernel of `d : E^{s,n} → E^{s+r,n+1}`. -/
def cycles (s : ℤ) (n : ℕ) : Submodule R (E s n) :=
  LinearMap.ker (d s (s + r) rfl n)

/-- The `d`-boundaries of `E^{s,n}`: the image of `d : E^{s-r,n-1} → E^{s,n}`, and `0` in total
degree `0`. -/
def boundaries (s : ℤ) : ∀ n : ℕ, Submodule R (E s n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (d (s - r) s (by omega) n)

theorem mem_cycles_iff {s : ℤ} {n : ℕ} (x : E s n) :
    x ∈ cycles d s n ↔ d s (s + r) rfl n x = 0 :=
  Iff.rfl

theorem mem_boundaries_succ_iff {s : ℤ} {n : ℕ} (x : E s (n + 1)) :
    x ∈ boundaries d s (n + 1) ↔ ∃ w, d (s - r) s (by omega) n w = x :=
  Iff.rfl

@[simp]
theorem boundaries_zero (s : ℤ) : boundaries d s 0 = ⊥ :=
  (rfl)

/-- Boundaries are cycles when the differentials compose to zero. -/
theorem boundaries_le_cycles
    (hd : ∀ (s s' s'' : ℤ) (hs : s + r = s') (hs' : s' + r = s'') (n : ℕ) (x : E s n),
      d s' s'' hs' (n + 1) (d s s' hs n x) = 0)
    (s : ℤ) (n : ℕ) : boundaries d s n ≤ cycles d s n := by
  cases n with
  | zero => exact bot_le
  | succ n =>
    rintro _ ⟨w, rfl⟩
    exact hd (s - r) s (s + r) (by omega) rfl n w

/-- The cohomology `ker d / im d` at `(s, n)`. -/
abbrev homology (s : ℤ) (n : ℕ) : Type _ :=
  cycles d s n ⧸ (boundaries d s n).comap (cycles d s n).subtype

end Homology

section Product

-- The index equations of the Leibniz rule `hm` are binders rather than proofs elaborated in its
-- statement, so that the definitions below, whose types contain `hm`, can be used in other modules.
variable {E₁ E₂ E₀ : ℤ → ℕ → Type*} [∀ s n, AddCommGroup (E₁ s n)] [∀ s n, Module R (E₁ s n)]
  [∀ s n, AddCommGroup (E₂ s n)] [∀ s n, Module R (E₂ s n)] [∀ s n, AddCommGroup (E₀ s n)]
  [∀ s n, Module R (E₀ s n)] {r : ℤ}
  {d₁ : ∀ s s' : ℤ, s + r = s' → ∀ n : ℕ, E₁ s n →ₗ[R] E₁ s' (n + 1)}
  {d₂ : ∀ s s' : ℤ, s + r = s' → ∀ n : ℕ, E₂ s n →ₗ[R] E₂ s' (n + 1)}
  {d₀ : ∀ s s' : ℤ, s + r = s' → ∀ n : ℕ, E₀ s n →ₗ[R] E₀ s' (n + 1)}
  (m : ∀ s t u : ℤ, s + t = u → ∀ p q n : ℕ, p + q = n → E₁ s p →ₗ[R] E₂ t q →ₗ[R] E₀ u n)
  (hm : ∀ {s s' t t' u u' : ℤ} (hs : s + r = s') (ht : t + r = t') (hu : s + t = u)
    (hu' : u + r = u') (hu₁ : s' + t = u') (hu₂ : s + t' = u') {p q n : ℕ} (h : p + q = n)
    (h₁ : p + 1 + q = n + 1) (h₂ : p + (q + 1) = n + 1) (x : E₁ s p) (y : E₂ t q),
    d₀ u u' hu' n (m s t u hu p q n h x y) =
      m s' t u' hu₁ (p + 1) q (n + 1) h₁ (d₁ s s' hs p x) y +
        (-1 : ℤ) ^ p • m s t' u' hu₂ p (q + 1) (n + 1) h₂ x (d₂ t t' ht q y))

include hm in
/-- The product of two cycles is a cycle. -/
theorem product_mem_cycles {s t u : ℤ} (hu : s + t = u) {p q n : ℕ} (h : p + q = n)
    {x : E₁ s p} {y : E₂ t q} (hx : x ∈ cycles d₁ s p) (hy : y ∈ cycles d₂ t q) :
    m s t u hu p q n h x y ∈ cycles d₀ u n := by
  rw [mem_cycles_iff] at hx hy ⊢
  rw [hm rfl rfl hu rfl (by omega) (by omega) h (by omega) (by omega), hx, hy]
  simp

include hm in
/-- The product of a boundary with a cycle is a boundary. -/
theorem product_mem_boundaries_left {s t u : ℤ} (hu : s + t = u) {p q n : ℕ} (h : p + q = n)
    {x : E₁ s p} {y : E₂ t q} (hx : x ∈ boundaries d₁ s p) (hy : y ∈ cycles d₂ t q) :
    m s t u hu p q n h x y ∈ boundaries d₀ u n := by
  cases p with
  | zero =>
    rw [boundaries_zero, Submodule.mem_bot] at hx
    simp [hx]
  | succ p =>
    obtain rfl : n = p + q + 1 := by omega
    obtain ⟨w, rfl⟩ := (mem_boundaries_succ_iff d₁ x).1 hx
    -- `d₀ (m w y) = m (d₁ w) y + (-1)ᵖ m w (d₂ y) = m (d₁ w) y`.
    refine (mem_boundaries_succ_iff d₀ _).2
      ⟨m (s - r) t (u - r) (by omega) p q (p + q) rfl w y, ?_⟩
    rw [hm (s' := s) (t' := t + r) (u' := u) (by omega) rfl (by omega) (by omega) (by omega)
      (by omega) rfl (by omega) (by omega), (mem_cycles_iff d₂ y).1 hy]
    simp

include hm in
/-- The product of a cycle with a boundary is a boundary. -/
theorem product_mem_boundaries_right {s t u : ℤ} (hu : s + t = u) {p q n : ℕ} (h : p + q = n)
    {x : E₁ s p} {y : E₂ t q} (hx : x ∈ cycles d₁ s p) (hy : y ∈ boundaries d₂ t q) :
    m s t u hu p q n h x y ∈ boundaries d₀ u n := by
  cases q with
  | zero =>
    rw [boundaries_zero, Submodule.mem_bot] at hy
    simp [hy]
  | succ q =>
    obtain rfl : n = p + q + 1 := by omega
    obtain ⟨w, rfl⟩ := (mem_boundaries_succ_iff d₂ y).1 hy
    -- `d₀ (m x w) = m (d₁ x) w + (-1)ᵖ m x (d₂ w) = (-1)ᵖ m x (d₂ w)`.
    refine (mem_boundaries_succ_iff d₀ _).2
      ⟨(-1 : ℤ) ^ p • m s (t - r) (u - r) (by omega) p q (p + q) rfl x w, ?_⟩
    rw [map_zsmul, hm (s' := s + r) (t' := t) (u' := u) rfl (by omega) (by omega) (by omega)
      (by omega) (by omega) rfl (by omega) (by omega), (mem_cycles_iff d₁ x).1 hx]
    simp [smul_smul, ← mul_pow]

/-- The product of cycles `ker d₁ × ker d₂ → ker d₀`. -/
def cyclesProduct (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n) :
    cycles d₁ s p →ₗ[R] cycles d₂ t q →ₗ[R] cycles d₀ u n :=
  LinearMap.mk₂ R
    (fun x y ↦ ⟨m s t u hu p q n h x y, product_mem_cycles m hm hu h x.property y.property⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))

@[simp]
theorem coe_cyclesProduct_apply (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n)
    (x : cycles d₁ s p) (y : cycles d₂ t q) :
    (cyclesProduct m hm s t u hu p q n h x y : E₀ u n) = m s t u hu p q n h x y :=
  (rfl)

/-- **The product on cohomology** `H^{s,p}(E₁) × H^{t,q}(E₂) → H^{u,n}(E₀)`, for `u = s + t` and
`n = p + q`, induced by a family of bilinear maps obeying the Leibniz rule. -/
def homologyProduct (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n) :
    homology d₁ s p →ₗ[R] homology d₂ t q →ₗ[R] homology d₀ u n :=
  LinearMap.liftQ₂ _ _ ((cyclesProduct m hm s t u hu p q n h).compr₂ (Submodule.mkQ _))
    (fun _ hx ↦ LinearMap.ext fun y ↦ (Submodule.Quotient.mk_eq_zero _).2
      (product_mem_boundaries_left m hm hu h hx y.property))
    (fun _ hy ↦ LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).2
      (product_mem_boundaries_right m hm hu h x.property hy))

/-- The product on cohomology on classes: the class of the product of representing cycles. -/
@[simp]
theorem homologyProduct_mk (s t u : ℤ) (hu : s + t = u) (p q n : ℕ) (h : p + q = n)
    (x : cycles d₁ s p) (y : cycles d₂ t q) :
    homologyProduct m hm s t u hu p q n h (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (cyclesProduct m hm s t u hu p q n h x y) :=
  (rfl)

end Product

end BigradedDifferential

end TauCeti
