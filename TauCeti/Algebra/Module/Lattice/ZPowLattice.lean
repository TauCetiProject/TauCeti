/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.Submodule.Pointwise

/-!
# Lattices spanned by rescaled basis vectors

Let `R` be a subring of a field `K`, `V` a `K`-vector space with basis `b`, `π` a unit of `K` and
`e` a family of integers. The `R`-span of the rescaled vectors `π ^ eᵢ • bᵢ` is the lattice
`⨁ᵢ R πᵉⁱ bᵢ`. Its membership condition is coordinatewise, so when `π` is the image of an element of
`R` these lattices are ordered, intersected and summed coordinatewise in the exponents, and
multiplying by `π ^ j` adds `j` to every exponent.

Every full lattice over a principal ideal domain is of this form for `e = 0`, and two full lattices
over a discrete valuation ring are simultaneously of this form for exponents `0` and their
elementary divisors (`Submodule.exists_eq_zpowLattice`, in
`TauCeti.Algebra.Module.Lattice.ElementaryDivisors.InfSup`). For `R = k⟦X⟧` and `π = X` these are
the lattices `Module.Basis.laurentLattice`.

## Main definitions

* `Module.Basis.zpowLattice R b π e`: the `R`-span of the vectors `π ^ eᵢ • bᵢ`.

## Main statements

* `Module.Basis.mem_zpowLattice`: `v` lies in it when its `i`-th coordinate is `π ^ eᵢ` times an
  element of `R`, for every `i`.
* `Module.Basis.zpowLattice_inf` and `Module.Basis.zpowLattice_sup`: intersections and sums take
  the maximum and minimum of the exponents.
* `Module.Basis.zpow_smul_zpowLattice`: multiplying by `π ^ j` adds `j` to every exponent.
* `Submodule.IsFullLattice.exists_zpowLattice_zero_eq`: every full lattice over a principal ideal
  domain is spanned by a basis of `V`.
-/

public section

open Module
open scoped Pointwise

namespace Module.Basis

variable {ι R K V : Type*} [CommRing R] [Field K] [AddCommGroup V] [Module R V] [Module K V]

variable (R) in
/-- The `R`-submodule `⨁ᵢ R πᵉⁱ bᵢ` spanned by the vectors `π ^ eᵢ • bᵢ`, for a basis `b` of a
vector space over `K`, a unit `π` of `K` and a family of integers `e`. It is a full lattice when the
basis is finite and `R` acts faithfully on `K`. -/
noncomputable def zpowLattice (b : Basis ι K V) (π : Kˣ) (e : ι → ℤ) : Submodule R V :=
  Submodule.span R (Set.range (b.unitsSMul fun i ↦ π ^ e i))

variable {b : Basis ι K V} {π : Kˣ}

variable (R) in
/-- With all exponents zero, `⨁ᵢ R πᵉⁱ bᵢ` is the `R`-span of the basis. -/
theorem zpowLattice_zero (b : Basis ι K V) (π : Kˣ) :
    b.zpowLattice R π 0 = Submodule.span R (Set.range b) := by
  rw [zpowLattice]
  congr 2
  ext i
  simp [unitsSMul_apply]

variable [Algebra R K]

/-- When `π` is the image of `t ∈ R`, the lattice `⨁ᵢ R πᵉⁱ bᵢ` is the `R`-span of the vectors
`t ^ eᵢ • bᵢ`. -/
theorem zpowLattice_eq_span {t : R} (hπ : (π : K) = algebraMap R K t) (e : ι → ℤ) :
    b.zpowLattice R π e = Submodule.span R (Set.range fun i ↦ algebraMap R K t ^ e i • b i) := by
  rw [zpowLattice]
  congr 2
  ext i
  simp [unitsSMul_apply, Units.smul_def, hπ]

variable [IsScalarTower R K V]

/-- A vector lies in `⨁ᵢ R πᵉⁱ bᵢ` exactly when its `i`-th coordinate is `π ^ eᵢ` times an element
of `R`, for every `i`. -/
theorem mem_zpowLattice [IsDomain R] [IsTorsionFree R K] {e : ι → ℤ} {v : V} :
    v ∈ b.zpowLattice R π e ↔ ∀ i, ((π : K) ^ e i)⁻¹ * b.repr v i ∈ Set.range (algebraMap R K) := by
  rw [zpowLattice, mem_span_iff_repr_mem]
  simp [repr_unitsSMul, Units.smul_def]

/-- When `π` is the image of an element of `R`, raising the exponents shrinks `⨁ᵢ R πᵉⁱ bᵢ`. -/
theorem zpowLattice_anti {t : R} (hπ : (π : K) = algebraMap R K t) {e f : ι → ℤ} (h : e ≤ f) :
    b.zpowLattice R π f ≤ b.zpowLattice R π e := by
  rw [zpowLattice, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, unitsSMul_apply]
  exact Submodule.zpow_smul_mem_of_le hπ (h i) (Submodule.subset_span ⟨i, unitsSMul_apply i⟩)

/-- When `π` is the image of an element of `R`, the intersection of two lattices `⨁ᵢ R πᵉⁱ bᵢ`
takes the larger exponent in each coordinate. -/
theorem zpowLattice_inf [IsDomain R] [IsTorsionFree R K] {t : R} (hπ : (π : K) = algebraMap R K t)
    (e f : ι → ℤ) : b.zpowLattice R π e ⊓ b.zpowLattice R π f = b.zpowLattice R π (e ⊔ f) := by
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

/-- Multiplying `⨁ᵢ R πᵉⁱ bᵢ` by `π ^ j` adds `j` to every exponent. -/
theorem zpow_smul_zpowLattice [IsDomain R] [IsTorsionFree R K] (j : ℤ) (e : ι → ℤ) :
    π ^ j • b.zpowLattice R π e = b.zpowLattice R π fun i ↦ e i + j := by
  ext v
  refine Submodule.mem_pointwise_smul_iff_inv_smul_mem.trans ?_
  rw [mem_zpowLattice, mem_zpowLattice]
  refine forall_congr' fun i ↦ ?_
  rw [Units.smul_def, map_smul, _root_.smul_apply, smul_eq_mul, ← mul_assoc,
    Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, ← mul_inv, ← zpow_add₀ π.ne_zero]

/-- For a finite basis, `⨁ᵢ R πᵉⁱ bᵢ` is a full lattice. -/
instance isFullLattice_zpowLattice [FaithfulSMul R K] [Finite ι] (b : Basis ι K V) (π : Kˣ)
    (e : ι → ℤ) : (b.zpowLattice R π e).IsFullLattice K :=
  inferInstanceAs ((Submodule.span R _).IsFullLattice K)

end Module.Basis

namespace Submodule

variable {R K V : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- Every full lattice `L` over a principal ideal domain is the span of a basis `b` of `V`, that is,
`L = ⨁ᵢ R πᵉⁱ bᵢ` with `e = 0`, for every unit `π`. -/
theorem IsFullLattice.exists_zpowLattice_zero_eq (L : Submodule R V) [L.IsFullLattice K]
    (π : Kˣ) : ∃ b : Basis (Fin (finrank K V)) K V, b.zpowLattice R π 0 = L := by
  have := IsLattice.free K L
  have := IsLattice.finite K L
  let b := finBasisOfFinrankEq R L (IsFullLattice.finrank_eq K L)
  exact ⟨b.extendOfIsFullLattice K,
    (Basis.zpowLattice_zero R _ π).trans (Basis.span_range_extendOfIsFullLattice (K := K) b)⟩

end Submodule
