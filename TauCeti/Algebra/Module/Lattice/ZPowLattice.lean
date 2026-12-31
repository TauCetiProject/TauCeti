/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.LinearAlgebra.Basis.RangeSpan

/-!
# Lattices spanned by rescaled basis vectors

Let `K` be a commutative algebra over a commutative ring `R`, for example the fraction field of a
domain `R`. Let `V` be a `K`-module with basis `b`, `π` a unit of `K` and `e` a family of integers.
The `R`-span of the rescaled vectors `π ^ eᵢ • bᵢ` is the lattice `⨁ᵢ R πᵉⁱ bᵢ`. Its membership
condition is coordinatewise, so when `π` is the image of an element of `R` these lattices are
ordered, intersected and summed coordinatewise in the exponents, and multiplying by `π ^ j` adds `j`
to every exponent.

Every free full lattice is of this form for `e = 0` (`Submodule.exists_basis_eq_span` and
`Module.Basis.zpowLattice_zero`), and two full lattices over a discrete valuation ring are
simultaneously of this form for exponents `0` and their elementary divisors
(`Submodule.exists_eq_zpowLattice`, in `TauCeti.Algebra.Module.Lattice.ElementaryDivisors`).
For `R = k⟦X⟧` and `π = X` these are the lattices `Module.Basis.laurentLattice`
(`Module.Basis.laurentLattice_eq_zpowLattice`). For the standard basis of `Kⁿ` they are the lattices
`TauCeti.diagonalLattice` of the cocharacters of the diagonal torus
(`TauCeti.diagonalLattice_eq_zpowLattice`).

## Main definitions

* `Module.Basis.zpowLattice R b π e`: the `R`-span of the vectors `π ^ eᵢ • bᵢ`.

## Main statements

* `Module.Basis.zpowLattice_extendOfIsFullLattice`: if `bᵢ` is a basis of a full lattice and
  `π ^ aᵢ • bᵢ` is a basis of `M`, then `M` is the lattice with exponents `a`.
* `Module.Basis.mem_zpowLattice`: `v` lies in it when its `i`-th coordinate is `π ^ eᵢ` times an
  element of `R`, for every `i`.
* `Module.Basis.zpowLattice_inf` and `Module.Basis.zpowLattice_sup`: intersections and sums take
  the maximum and minimum of the exponents.
* `Module.Basis.zpow_smul_zpowLattice`: multiplying by `π ^ j` adds `j` to every exponent.
-/

public section

open Module
open scoped Pointwise

namespace Module.Basis

variable {ι R K V : Type*} [CommRing R] [CommRing K] [AddCommGroup V] [Module R V] [Module K V]

variable (R) in
/-- The `R`-submodule `⨁ᵢ R πᵉⁱ bᵢ` spanned by the vectors `π ^ eᵢ • bᵢ`, for a basis `b` of a
module over `K`, a unit `π` of `K` and a family of integers `e`. It is a full lattice when `K` is a
field on which `R` acts faithfully and the basis is finite. -/
noncomputable def zpowLattice (b : Basis ι K V) (π : Kˣ) (e : ι → ℤ) : Submodule R V :=
  Submodule.span R (Set.range (b.unitsSMul fun i ↦ π ^ e i))

variable {b : Basis ι K V} {π : Kˣ}

variable (R) in
/-- `⨁ᵢ R πᵉⁱ bᵢ` is the `R`-span of the basis with vectors `π ^ eᵢ • bᵢ`. -/
theorem zpowLattice_def (b : Basis ι K V) (π : Kˣ) (e : ι → ℤ) :
    b.zpowLattice R π e = Submodule.span R (Set.range (b.unitsSMul fun i ↦ π ^ e i)) :=
  (rfl)

variable (R) in
/-- With all exponents zero, `⨁ᵢ R πᵉⁱ bᵢ` is the `R`-span of the basis. -/
theorem zpowLattice_zero (b : Basis ι K V) (π : Kˣ) :
    b.zpowLattice R π 0 = Submodule.span R (Set.range b) := by
  rw [zpowLattice]
  congr 2
  ext i
  simp [unitsSMul_apply]

/-- For a finite basis, `⨁ᵢ R πᵉⁱ bᵢ` is finitely generated. -/
theorem fg_zpowLattice [Finite ι] (b : Basis ι K V) (π : Kˣ) (e : ι → ℤ) :
    (b.zpowLattice R π e).FG :=
  Submodule.fg_span (Set.finite_range _)

variable [Algebra R K] [IsScalarTower R K V]

/-- Multiplying `⨁ᵢ R πᵉⁱ bᵢ` by `π ^ j` adds `j` to every exponent. -/
theorem zpow_smul_zpowLattice (j : ℤ) (e : ι → ℤ) :
    π ^ j • b.zpowLattice R π e = b.zpowLattice R π fun i ↦ e i + j := by
  rw [zpowLattice, zpowLattice]
  -- `rw [Submodule.smul_span]` fails to match the pointwise action of `Kˣ` syntactically, although
  -- its instance agrees with the one in the goal up to unfolding.
  refine (Submodule.smul_span (π ^ j) _).trans ?_
  rw [Set.smul_set_range]
  congr 2
  ext i
  rw [unitsSMul_apply, unitsSMul_apply, smul_smul, zpow_add, mul_comm]

/-- A vector lies in `⨁ᵢ R πᵉⁱ bᵢ` exactly when its `i`-th coordinate is `π ^ eᵢ` times an element
of `R`, for every `i`. -/
@[simp]
theorem mem_zpowLattice {e : ι → ℤ} {v : V} :
    v ∈ b.zpowLattice R π e ↔
      ∀ i, ((π ^ e i)⁻¹ : Kˣ) * b.repr v i ∈ Set.range (algebraMap R K) := by
  rw [zpowLattice, mem_span_range_iff_forall_repr_mem]
  simp only [repr_unitsSMul, Units.smul_def, smul_eq_mul]

/-- If `b` is a basis of a full lattice `L` and `M` has the basis `π ^ aᵢ • bᵢ`, then
`M = ⨁ᵢ R πᵃⁱ bᵢ` in the basis of `V` extending `b`. -/
theorem zpowLattice_extendOfIsFullLattice {L M : Submodule R V} [L.IsFullLattice K]
    (b : Basis ι R L) (c : Basis ι R M) {a : ι → ℤ} (h : ∀ i, (c i : V) = π ^ a i • (b i : V)) :
    (b.extendOfIsFullLattice K).zpowLattice R π a = M := by
  have hrange : Set.range ((b.extendOfIsFullLattice K).unitsSMul fun i ↦ π ^ a i) =
      Set.range (M.subtype ∘ c) :=
    congrArg Set.range <| funext fun i ↦ by simp [unitsSMul_apply, h]
  rw [zpowLattice, hrange, Set.range_comp, ← Submodule.map_span, c.span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-- When `π` is the image of an element of `R`, raising the exponents shrinks `⨁ᵢ R πᵉⁱ bᵢ`. -/
theorem zpowLattice_anti {t : R} (hπ : (π : K) = algebraMap R K t) {e f : ι → ℤ} (h : e ≤ f) :
    b.zpowLattice R π f ≤ b.zpowLattice R π e := by
  rw [zpowLattice, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, unitsSMul_apply]
  exact Submodule.zpow_smul_mem_of_le hπ (h i) (Submodule.subset_span ⟨i, unitsSMul_apply i⟩)

/-- When `π` is the image of an element of `R`, the intersection of two lattices `⨁ᵢ R πᵉⁱ bᵢ`
takes the larger exponent in each coordinate. -/
theorem zpowLattice_inf {t : R} (hπ : (π : K) = algebraMap R K t) (e f : ι → ℤ) :
    b.zpowLattice R π e ⊓ b.zpowLattice R π f = b.zpowLattice R π (e ⊔ f) := by
  refine le_antisymm (fun v hv ↦ mem_zpowLattice.2 fun i ↦ ?_)
    (le_inf (zpowLattice_anti hπ le_sup_left) (zpowLattice_anti hπ le_sup_right))
  rw [Pi.sup_apply]
  rcases le_total (e i) (f i) with h | h
  · simpa [max_eq_right h] using mem_zpowLattice.1 hv.2 i
  · simpa [max_eq_left h] using mem_zpowLattice.1 hv.1 i

/-- When `π` is the image of an element of `R`, the sum of two lattices `⨁ᵢ R πᵉⁱ bᵢ` takes the
smaller exponent in each coordinate. -/
theorem zpowLattice_sup {t : R} (hπ : (π : K) = algebraMap R K t) (e f : ι → ℤ) :
    b.zpowLattice R π e ⊔ b.zpowLattice R π f = b.zpowLattice R π (e ⊓ f) := by
  refine le_antisymm
    (sup_le (zpowLattice_anti hπ inf_le_left) (zpowLattice_anti hπ inf_le_right)) ?_
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  rcases le_total (e i) (f i) with h | h
  · exact Submodule.mem_sup_left
      (Submodule.subset_span ⟨i, by simp [unitsSMul_apply, min_eq_left h]⟩)
  · exact Submodule.mem_sup_right
      (Submodule.subset_span ⟨i, by simp [unitsSMul_apply, min_eq_right h]⟩)

/-- `⨁ᵢ R πᵉⁱ bᵢ` spans the ambient `K`-module. -/
@[simp]
theorem span_zpowLattice (b : Basis ι K V) (π : Kˣ) (e : ι → ℤ) :
    Submodule.span K (b.zpowLattice R π e : Set V) = ⊤ := by
  rw [zpowLattice, Submodule.span_span_of_tower, Basis.span_eq]

/-- Over a field, `⨁ᵢ R πᵉⁱ bᵢ` is a full lattice for a finite basis. -/
instance isFullLattice_zpowLattice {K V : Type*} [Field K] [AddCommGroup V] [Module R V]
    [Module K V] [Algebra R K] [IsScalarTower R K V] [FaithfulSMul R K] [Finite ι]
    (b : Basis ι K V) (π : Kˣ) (e : ι → ℤ) : (b.zpowLattice R π e).IsFullLattice K :=
  inferInstanceAs ((Submodule.span R _).IsFullLattice K)

end Module.Basis
