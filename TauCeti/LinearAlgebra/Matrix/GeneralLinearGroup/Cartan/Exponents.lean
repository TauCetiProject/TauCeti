/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Algebra.Group.Subgroup.BiInvariant
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Canonical Cartan exponents of `GLₙ` over a discretely valued field

Let `R` be a discrete valuation ring with fraction field `K`. By the Cartan decomposition
(`TauCeti.existsUnique_monotone_mem_doubleCoset_diagGL_zpow`), for any uniformizer `ϖ` of `R` with
image `π` in `Kˣ`, every `g ∈ GLₙ(K)` lies in a unique double coset
`GLₙ(R) · diag(π^(a₀), …, π^(aₙ₋₁)) · GLₙ(R)` with `a₀ ≤ a₁ ≤ ⋯ ≤ aₙ₋₁`.

Because any two uniformizers of `R` differ by a unit of `R`, this monotone exponent vector is
independent of the choice of uniformizer. It defines `Matrix.GeneralLinearGroup.cartanExponents g R`
(equivalently, the Smith exponents of `g` relative to the standard `R`-lattice).

## Main definitions

* `Matrix.GeneralLinearGroup.cartanExponents`: the canonical monotone tuple `Fin n → ℤ` of
  Cartan/Smith exponents of `g : GL (Fin n) K` over a discrete valuation ring `R` with fraction
  field `K`.

## Main results

* `Matrix.GeneralLinearGroup.monotone_cartanExponents`: the exponents are monotone.
* `Matrix.GeneralLinearGroup.mem_doubleCoset_diagGL_zpow_cartanExponents` and
  `Matrix.GeneralLinearGroup.cartanExponents_eq_iff`: characterization via the `GLₙ(R)` double
  coset of `diag(π^(g.cartanExponents R))` for any uniformizer `ϖ`.
* `Matrix.GeneralLinearGroup.cartanExponents_eq_cartanExponents_iff`: the exponents classify the
  double cosets of `GLₙ(R)`.
* `Matrix.GeneralLinearGroup.cartanExponents_eq_comp_sort_of_mem_doubleCoset`: the exponents of an
  element of the double coset of `diag(π^a)` are the entries of `a` in increasing order.
* `Matrix.GeneralLinearGroup.apply_eq_apply_diagGL_zpow_cartanExponents` and
  `Matrix.GeneralLinearGroup.eq_of_apply_diagGL_zpow_eq`: a function which is bi-invariant under
  `GLₙ(R)` is determined by its values at the matrices `diag(π^a)` with `a` monotone.
* `Matrix.GeneralLinearGroup.cartanExponents_mul_map_left`,
  `Matrix.GeneralLinearGroup.cartanExponents_mul_map_right`,
  `Matrix.GeneralLinearGroup.cartanExponents_one`,
  `Matrix.GeneralLinearGroup.cartanExponents_diagGL_zpow`, and
  `Matrix.GeneralLinearGroup.cartanExponents_scalar_zpow_mul`: invariance and normalization rules.
* `Matrix.GeneralLinearGroup.cartanExponents_eq_zero_iff` and
  `Matrix.GeneralLinearGroup.cartanExponents_nonneg_iff`: vanishing iff `g ∈ GLₙ(R)`, and
  nonnegativity iff `g` has all entries in `R`.
* `Matrix.GeneralLinearGroup.forall_cartanExponents_le_iff`: a denominator bound for the inverse.
* `Matrix.GeneralLinearGroup.cartanExponents_inv`: inversion negates and reverses the exponents.
* `Matrix.GeneralLinearGroup.exists_unit_det_eq_mul_zpow_sum_cartanExponents`: the determinant
  is a unit of `R` times `π^(∑ i, g.cartanExponents R i)`.
* `Matrix.GeneralLinearGroup.cartanExponents_eq_ite_of_nonneg_of_sum_eq_one`: a matrix
  with nonnegative exponents summing to `1` has exponents `(0, …, 0, 1)`.
-/

public section

open DoubleCoset TauCeti

namespace Matrix.GeneralLinearGroup

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} {π : Kˣ} {n : ℕ}

private theorem exists_cartanExponents (g : GL (Fin n) K) (R : Type*)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] :
    ∃ a : Fin n → ℤ, Monotone a ∧ ∀ {ϖ : R} {π : Kˣ}, Irreducible ϖ → algebraMap R K ϖ = π →
      g ∈ doubleCoset (GeneralLinearGroup.diagonal fun i ↦ π ^ a i)
        (map (n := Fin n) (algebraMap R K)).range
        (map (n := Fin n) (algebraMap R K)).range := by
  obtain ⟨ϖ₀, π₀, hϖ₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  obtain ⟨a, ha, hmem⟩ := exists_monotone_mem_doubleCoset_diagGL_zpow hϖ₀ hπ₀ g
  refine ⟨a, ha, fun {ϖ π} hϖ hπ ↦ ?_⟩
  rw [← doubleCoset_diagGL_zpow_eq_of_associated
    (IsDiscreteValuationRing.associated_of_irreducible R hϖ₀ hϖ) hπ₀ hπ]
  exact hmem

/-- The canonical monotone tuple of Cartan (Smith) exponents of `g : GL (Fin n) K` over a discrete
valuation ring `R` with fraction field `K`. It is independent of the choice of uniformizer. -/
noncomputable def cartanExponents (g : GL (Fin n) K) (R : Type*)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] :
    Fin n → ℤ :=
  (exists_cartanExponents g R).choose

/-- The Cartan exponents of `g` are monotone. -/
theorem monotone_cartanExponents (g : GL (Fin n) K) : Monotone (g.cartanExponents R) :=
  (exists_cartanExponents g R).choose_spec.1

/-- For any uniformizer `ϖ` of `R` with image `π` in `Kˣ`, `g` lies in the `GLₙ(R)` double coset
of `diag(π^(g.cartanExponents R))`. -/
theorem mem_doubleCoset_diagGL_zpow_cartanExponents (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (g : GL (Fin n) K) :
    g ∈ doubleCoset (GeneralLinearGroup.diagonal fun i ↦ π ^ g.cartanExponents R i)
      (map (n := Fin n) (algebraMap R K)).range
      (map (n := Fin n) (algebraMap R K)).range :=
  (exists_cartanExponents g R).choose_spec.2 hϖ hπ

/-- Characterization of `g.cartanExponents R` via monotonicity and double-coset membership for
any uniformizer `ϖ` of `R`. -/
theorem cartanExponents_eq_iff (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (g : GL (Fin n) K) (a : Fin n → ℤ) :
    g.cartanExponents R = a ↔
      Monotone a ∧ g ∈ doubleCoset (GeneralLinearGroup.diagonal fun i ↦ π ^ a i)
        (map (n := Fin n) (algebraMap R K)).range
        (map (n := Fin n) (algebraMap R K)).range :=
  ⟨fun h ↦ h ▸ ⟨monotone_cartanExponents g, mem_doubleCoset_diagGL_zpow_cartanExponents hϖ hπ g⟩,
    fun ⟨ha, hga⟩ ↦ eq_of_monotone_of_mem_doubleCoset_diagGL_zpow hϖ hπ
      (monotone_cartanExponents g) ha (mem_doubleCoset_diagGL_zpow_cartanExponents hϖ hπ g) hga⟩

/-- **The Cartan exponents classify the double cosets of `GLₙ(R)`**: two matrices have the same
Cartan exponents exactly when they lie in the same double coset. -/
theorem cartanExponents_eq_cartanExponents_iff (g h : GL (Fin n) K) :
    g.cartanExponents R = h.cartanExponents R ↔ g ∈ doubleCoset h
      (map (n := Fin n) (algebraMap R K)).range (map (n := Fin n) (algebraMap R K)).range := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  rw [cartanExponents_eq_iff hϖ hπ, and_iff_right (monotone_cartanExponents h),
    ← doubleCoset_eq_of_mem (mem_doubleCoset_diagGL_zpow_cartanExponents hϖ hπ h)]

/-- The Cartan exponents of an element of the double coset of `diag(π^a)` are the entries of `a` in
increasing order. -/
theorem cartanExponents_eq_comp_sort_of_mem_doubleCoset (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π)
    {g : GL (Fin n) K} {a : Fin n → ℤ}
    (hg : g ∈ doubleCoset (GeneralLinearGroup.diagonal fun i ↦ π ^ a i)
      (map (n := Fin n) (algebraMap R K)).range (map (n := Fin n) (algebraMap R K)).range) :
    g.cartanExponents R = a ∘ Tuple.sort a :=
  (cartanExponents_eq_iff hϖ hπ g _).mpr
    ⟨Tuple.monotone_sort a, (doubleCoset_diagGL_comp_perm (algebraMap R K) (fun i ↦ π ^ a i)
      (Tuple.sort a)).symm ▸ hg⟩

/-- A Cartan factorization using the canonical ordered exponents of `g`. -/
theorem exists_eq_map_mul_diagGL_zpow_cartanExponents_mul_map (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (g : GL (Fin n) K) :
    ∃ x y : GL (Fin n) R, g = map (algebraMap R K) x *
      GeneralLinearGroup.diagonal (fun i ↦ π ^ g.cartanExponents R i) * map (algebraMap R K) y := by
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hg⟩ := mem_doubleCoset.mp
    (mem_doubleCoset_diagGL_zpow_cartanExponents hϖ hπ g)
  exact ⟨x, y, hg⟩

/-- **Cartan decomposition**: a function on `GLₙ(K)` which is bi-invariant under the image of
`GLₙ(R)` takes the same value at `g` as at `diag(π^(g.cartanExponents R))`, for any uniformizer `ϖ`
of `R` with image `π` in `Kˣ`. -/
theorem apply_eq_apply_diagGL_zpow_cartanExponents (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {X : Type*} {f : GL (Fin n) K → X}
    (hf : (map (n := Fin n) (algebraMap R K)).range.BiInvariant f) (g : GL (Fin n) K) :
    f g = f (GeneralLinearGroup.diagonal fun i ↦ π ^ g.cartanExponents R i) := by
  obtain ⟨x, y, hg⟩ := g.exists_eq_map_mul_diagGL_zpow_cartanExponents_mul_map hϖ hπ
  conv_lhs => rw [hg, hf.mul_right _ ⟨y, rfl⟩, hf.mul_left _ ⟨x, rfl⟩]

/-- A function on `GLₙ(K)` which is bi-invariant under the image of `GLₙ(R)` is determined by its
values at the diagonal matrices `diag(π^a)` with `a` monotone, for any uniformizer `ϖ` of `R` with
image `π` in `Kˣ`. -/
theorem eq_of_apply_diagGL_zpow_eq (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {X : Type*} {f f' : GL (Fin n) K → X}
    (hf : (map (n := Fin n) (algebraMap R K)).range.BiInvariant f)
    (hf' : (map (n := Fin n) (algebraMap R K)).range.BiInvariant f')
    (h : ∀ a : Fin n → ℤ, Monotone a → f (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) =
      f' (GeneralLinearGroup.diagonal fun i ↦ π ^ a i)) : f = f' :=
  funext fun g ↦ by
    rw [apply_eq_apply_diagGL_zpow_cartanExponents hϖ hπ hf,
      apply_eq_apply_diagGL_zpow_cartanExponents hϖ hπ hf', h _ (monotone_cartanExponents g)]

private theorem cartanExponents_mul_map_left_right (u v : GL (Fin n) R) (g : GL (Fin n) K) :
    (map (algebraMap R K) u * g * map (algebraMap R K) v).cartanExponents R =
      g.cartanExponents R := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  exact (cartanExponents_eq_iff hϖ hπ _ _).mpr ⟨monotone_cartanExponents g,
    mul_mul_mem_doubleCoset ⟨u, rfl⟩ (mem_doubleCoset_diagGL_zpow_cartanExponents hϖ hπ g)
      ⟨v, rfl⟩⟩

/-- Left multiplication by an element of `GLₙ(R)` preserves the Cartan exponents. -/
@[simp] theorem cartanExponents_mul_map_left (u : GL (Fin n) R) (g : GL (Fin n) K) :
    (map (algebraMap R K) u * g).cartanExponents R = g.cartanExponents R := by
  simpa [map_one] using cartanExponents_mul_map_left_right u 1 g

/-- Right multiplication by an element of `GLₙ(R)` preserves the Cartan exponents. -/
@[simp] theorem cartanExponents_mul_map_right (g : GL (Fin n) K) (v : GL (Fin n) R) :
    (g * map (algebraMap R K) v).cartanExponents R = g.cartanExponents R := by
  simpa [map_one] using cartanExponents_mul_map_left_right 1 v g

/-- The Cartan exponents of a diagonal matrix `diag(π^a)` with monotone `a` are `a`. -/
theorem cartanExponents_diagGL_zpow (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {a : Fin n → ℤ} (ha : Monotone a) :
    (GeneralLinearGroup.diagonal fun i ↦ π ^ a i).cartanExponents R = a :=
  (cartanExponents_eq_iff hϖ hπ _ a).mpr ⟨ha, mem_doubleCoset_self _ _ _⟩

/-- Permuting the diagonal entries preserves all Cartan exponents. -/
@[simp] theorem cartanExponents_diagGL_comp_perm (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ) :
    (GeneralLinearGroup.diagonal (d ∘ σ)).cartanExponents R =
      (GeneralLinearGroup.diagonal d).cartanExponents R := by
  have h := permutationGL_mul_diagGL_mul_inv σ⁻¹ d
  rw [inv_inv, ← map_permutationGL (algebraMap R K), ← map_inv] at h
  rw [Function.comp_def, ← h, cartanExponents_mul_map_right, cartanExponents_mul_map_left]

/-- Sorting diagonal valuations gives the ordered Smith type, including multiplicities. -/
theorem cartanExponents_diagGL_zpow_sort (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (a : Fin n → ℤ) :
    (GeneralLinearGroup.diagonal fun i ↦ π ^ a i).cartanExponents R = a ∘ Tuple.sort a :=
  cartanExponents_eq_comp_sort_of_mem_doubleCoset hϖ hπ (mem_doubleCoset_self _ _ _)

/-- Integral unit factors do not affect the sorted exponents of a diagonal matrix. -/
theorem cartanExponents_diagGL_zpow_mul_unit (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (a : Fin n → ℤ) (u : Fin n → Rˣ) :
    (GeneralLinearGroup.diagonal fun i ↦
      π ^ a i * Units.map (algebraMap R K) (u i)).cartanExponents R =
      a ∘ Tuple.sort a := by
  refine Eq.trans ?_ (cartanExponents_diagGL_zpow_sort hϖ hπ a)
  symm
  rw [← cartanExponents_mul_map_right _ (GeneralLinearGroup.diagonal u), map_diagGL, ← map_mul]
  rfl

/-- The Cartan exponents of the identity matrix are all zero. -/
@[simp] theorem cartanExponents_one : (1 : GL (Fin n) K).cartanExponents R = 0 := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  simpa [map_one] using cartanExponents_diagGL_zpow (n := n) hϖ hπ (a := 0) monotone_const

/-- A map of DVRs sending a uniformizer to a unit times the `e`-th power of a
uniformizer multiplies all ordered Cartan exponents by `e`. -/
theorem cartanExponents_map_of_associated_pow {S L : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Field L] [Algebra S L] [IsFractionRing S L]
    (g : GL (Fin n) K)
    (φ : R →+* S) (f : K →+* L) (hf : f.comp (algebraMap R K) = (algebraMap S L).comp φ)
    (hϖ : Irreducible ϖ) {τ : S} (hτ : Irreducible τ) {e : ℕ} (hφ : Associated (φ ϖ) (τ ^ e)) :
    (map f g).cartanExponents S = fun i ↦ (e : ℤ) * g.cartanExponents R i := by
  let π := Units.mk0 (algebraMap R K ϖ) ((map_ne_zero_iff _
    (IsFractionRing.injective R K)).mpr hϖ.ne_zero)
  have hπ : algebraMap R K ϖ = π := rfl
  let ρ := Units.mk0 (algebraMap S L τ) ((map_ne_zero_iff _
    (IsFractionRing.injective S L)).mpr hτ.ne_zero)
  have hρ : algebraMap S L τ = ρ := rfl
  obtain ⟨u, hu⟩ := hφ.symm
  have he : Units.map (f : K →* L) π = ρ ^ e * Units.map (algebraMap S L) u := by
    apply Units.ext
    rw [Units.coe_map, MonoidHom.coe_ofClass, ← hπ, ← RingHom.comp_apply, hf,
      RingHom.comp_apply, ← hu, map_mul, map_pow, hρ, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.coe_map, MonoidHom.coe_ofClass]
  have hmap (x : GL (Fin n) R) :
      map f (map (algebraMap R K) x) = map (algebraMap S L) (map φ x) := by
    rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp, hf,
      GeneralLinearGroup.map_comp, GeneralLinearGroup.map_comp_apply]
  obtain ⟨x, y, hg⟩ := g.exists_eq_map_mul_diagGL_zpow_cartanExponents_mul_map hϖ hπ
  conv_lhs => rw [hg, map_mul, map_mul, hmap, hmap, map_diagGL]
  rw [cartanExponents_mul_map_right, cartanExponents_mul_map_left]
  let d := g.cartanExponents R
  have hd (i : Fin n) : Units.map (f : K →* L) (π ^ d i) =
      ρ ^ ((e : ℤ) * d i) * Units.map (algebraMap S L) (u ^ d i) := by
    rw [map_zpow, he, mul_zpow, _root_.zpow_mul, _root_.zpow_natCast, map_zpow]
  have hm : Monotone fun i ↦ (e : ℤ) * d i :=
    (g.monotone_cartanExponents (R := R)).const_mul (Int.natCast_nonneg e)
  rw [funext hd, cartanExponents_diagGL_zpow_mul_unit hτ hρ,
    Tuple.sort_eq_refl_iff_monotone.mpr hm]
  rfl

/-- Multiplying `g` by the scalar `π^m` shifts every Cartan exponent by `m`. -/
theorem cartanExponents_scalar_zpow_mul (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (m : ℤ) (g : GL (Fin n) K) (i : Fin n) :
    (scalar (Fin n) (π ^ m) * g).cartanExponents R i = g.cartanExponents R i + m := by
  have hvec : (scalar (Fin n) (π ^ m) * g).cartanExponents R =
      fun j ↦ g.cartanExponents R j + m := by
    refine (cartanExponents_eq_iff hϖ hπ _ _).mpr
      ⟨fun _ _ hj ↦ Int.add_le_add_right (monotone_cartanExponents g hj) m, ?_⟩
    rw [diagGL_zpow_add_const,
      mul_mem_doubleCoset_mul_iff_of_mem_center (TauCeti.scalar_mem_center (π ^ m))]
    exact mem_doubleCoset_diagGL_zpow_cartanExponents hϖ hπ g
  exact congrFun hvec i

/-- The Cartan exponents of `g` are all zero if and only if `g` lies in the image of `GLₙ(R)`. -/
theorem cartanExponents_eq_zero_iff (g : GL (Fin n) K) :
    g.cartanExponents R = 0 ↔ g ∈ (map (n := Fin n) (algebraMap R K)).range := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  rw [cartanExponents_eq_iff hϖ hπ]
  have h1 : (GeneralLinearGroup.diagonal fun _ : Fin n ↦ (1 : Kˣ)) = 1 := map_one _
  simp only [Pi.zero_apply, zpow_zero, h1, TauCeti.doubleCoset_one_self]
  exact ⟨And.right, fun hg ↦ ⟨monotone_const, hg⟩⟩

/-- A left factor with trivial Smith type preserves the exponents. -/
theorem cartanExponents_mul_of_cartanExponents_eq_zero_left {g : GL (Fin n) K}
    (hg : g.cartanExponents R = 0) (h : GL (Fin n) K) :
    (g * h).cartanExponents R = h.cartanExponents R := by
  obtain ⟨u, rfl⟩ := (cartanExponents_eq_zero_iff g).mp hg
  exact cartanExponents_mul_map_left u h

/-- A right factor with trivial Smith type preserves the exponents. -/
theorem cartanExponents_mul_of_cartanExponents_eq_zero_right (g : GL (Fin n) K)
    {h : GL (Fin n) K} (hh : h.cartanExponents R = 0) :
    (g * h).cartanExponents R = g.cartanExponents R := by
  obtain ⟨u, rfl⟩ := (cartanExponents_eq_zero_iff h).mp hh
  exact cartanExponents_mul_map_right g u

/-- The diagonal position of a single factor does not affect its Smith type. -/
theorem cartanExponents_diagGL_mulSingle_eq (i j : Fin n) (x : Kˣ) :
    (GeneralLinearGroup.diagonal (Pi.mulSingle i x)).cartanExponents R =
      (GeneralLinearGroup.diagonal (Pi.mulSingle j x)).cartanExponents R := by
  simpa only [Pi.mulSingle_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_right] using
    cartanExponents_diagGL_comp_perm (R := R) (Equiv.swap i j) (Pi.mulSingle j x)

/-- An integral automorphism has vanishing Cartan exponents. -/
@[simp]
theorem cartanExponents_map (u : GL (Fin n) R) :
    (map (algebraMap R K) u).cartanExponents R = 0 :=
  (cartanExponents_eq_zero_iff _).mpr ⟨u, rfl⟩

/-- The Cartan exponents of `g` are all nonnegative if and only if every entry of `g` lies in the
image of `R`. -/
theorem cartanExponents_nonneg_iff (g : GL (Fin n) K) :
    (∀ i, 0 ≤ g.cartanExponents R i) ↔
      ∀ i j, (g : Matrix (Fin n) (Fin n) K) i j ∈ Set.range (algebraMap R K) := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  set a := g.cartanExponents R with ha_def
  obtain ⟨x, y, hg⟩ := exists_eq_map_mul_diagGL_zpow_cartanExponents_mul_map hϖ hπ g
  rw [← ha_def] at hg
  refine ⟨fun hnn i j ↦ ?_,
    fun hent i ↦ nonneg_of_mem_range_of_eq_map_mul_diagGL_zpow_mul_map hent hϖ.not_isUnit hπ hg i⟩
  let D : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun k ↦ ϖ ^ (a k).toNat
  have hD : D.map (algebraMap R K) =
      ((GeneralLinearGroup.diagonal fun k ↦ π ^ a k : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K) := by
    have h := (coe_diagGL_zpow_natCast hπ (fun k ↦ (a k).toNat)).symm
    simpa only [Int.toNat_of_nonneg (hnn _)] using h
  refine ⟨((x : Matrix (Fin n) (Fin n) R) * D * (y : Matrix (Fin n) (Fin n) R)) i j, ?_⟩
  rw [← Matrix.map_apply (f := algebraMap R K), Matrix.map_mul, Matrix.map_mul, hD, hg]
  simp [val_map_apply]

/-- Inversion negates and reverses the Cartan exponents. -/
@[simp] theorem cartanExponents_inv (g : GL (Fin n) K) (i : Fin n) :
    g⁻¹.cartanExponents R i = -g.cartanExponents R (Fin.rev i) := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  let a := g.cartanExponents R
  let H := (map (n := Fin n) (algebraMap R K)).range
  have hmem := inv_mem_doubleCoset_inv_iff.mpr
    (mem_doubleCoset_diagGL_zpow_cartanExponents hϖ hπ g)
  have hdinv : (GeneralLinearGroup.diagonal fun j ↦ π ^ a j)⁻¹ =
      GeneralLinearGroup.diagonal fun j ↦ π ^ (-a j) := by
    rw [← map_inv]; congr 1; funext j; rw [Pi.inv_apply, _root_.zpow_neg]
  have htarget : g⁻¹ ∈
      doubleCoset (GeneralLinearGroup.diagonal fun j ↦ π ^ (-a j.rev)) H H := by
    have hperm := doubleCoset_diagGL_comp_perm (algebraMap R K) (fun j ↦ π ^ (-a j)) Fin.revPerm
    simp only [Fin.revPerm_apply] at hperm
    rw [hperm, ← hdinv]
    exact hmem
  have hvec : g⁻¹.cartanExponents R = fun j ↦ -a j.rev :=
    (cartanExponents_eq_iff hϖ hπ _ _).mpr
      ⟨fun _ _ hj ↦ neg_le_neg (monotone_cartanExponents g (Fin.rev_le_rev.mpr hj)), htarget⟩
  exact congrFun hvec i

/-- An upper bound for the Cartan exponents is a denominator bound for the inverse. -/
theorem forall_cartanExponents_le_iff (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (g : GL (Fin n) K) {m : ℤ} :
    (∀ i, g.cartanExponents R i ≤ m) ↔
      ∀ i j, (π : K) ^ m * (g⁻¹).val i j ∈ Set.range (algebraMap R K) := by
  have he := cartanExponents_nonneg_iff (R := R) (scalar (Fin n) (π ^ m) * g⁻¹)
  simp only [cartanExponents_scalar_zpow_mul hϖ hπ, cartanExponents_inv, Units.val_mul,
    coe_scalar, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, Matrix.smul_apply,
    smul_eq_mul, Units.val_zpow_eq_zpow_val] at he
  rw [← he]
  simp only [neg_add_eq_sub, sub_nonneg]
  exact Fin.rev_surjective.forall

/-- Inversion preserves trivial Cartan type. -/
@[simp] theorem cartanExponents_inv_eq_zero_iff (g : GL (Fin n) K) :
    g⁻¹.cartanExponents R = 0 ↔ g.cartanExponents R = 0 := by
  constructor
  · intro h
    funext i
    simpa using congrFun h i.rev
  · intro h
    ext i
    simp [h]

/-- The determinant of `g` is a unit of `R` times `π^(∑ i, g.cartanExponents R i)`. -/
theorem exists_unit_det_eq_mul_zpow_sum_cartanExponents (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (g : GL (Fin n) K) :
    ∃ u : Rˣ, (g : Matrix (Fin n) (Fin n) K).det =
      algebraMap R K u * (π : K) ^ (∑ i, g.cartanExponents R i) := by
  set a := g.cartanExponents R with ha_def
  obtain ⟨x, y, hg⟩ := exists_eq_map_mul_diagGL_zpow_cartanExponents_mul_map hϖ hπ g
  rw [← ha_def] at hg
  refine ⟨det x * det y, ?_⟩
  rw [← val_det_apply, hg, map_mul, map_mul, GeneralLinearGroup.map_det,
    GeneralLinearGroup.map_det, TauCeti.det_diagGL, Finset.prod_zpow_eq_zpow_sum]
  simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, Units.val_zpow_eq_zpow_val,
    map_mul]
  ring

/-- A matrix whose Cartan exponents are all nonnegative and sum to `1` has exponents
`(0, …, 0, 1)`. -/
theorem cartanExponents_eq_ite_of_nonneg_of_sum_eq_one {g : GL (Fin n) K}
    (hnonneg : ∀ i, 0 ≤ g.cartanExponents R i) (hsum : ∑ i, g.cartanExponents R i = 1) :
    g.cartanExponents R = fun i ↦ if i.val + 1 = n then 1 else 0 := by
  cases n with
  | zero => simp at hsum
  | succ m =>
    have hlt_zero : ∀ i : Fin (m + 1), i ≠ Fin.last m → g.cartanExponents R i = 0 := by
      intro i hi; by_contra hne
      have h1 : 1 ≤ g.cartanExponents R i := by have := hnonneg i; omega
      have hlast : 1 ≤ g.cartanExponents R (Fin.last m) :=
        h1.trans (monotone_cartanExponents g (Fin.le_last i))
      have hadd := Finset.add_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
        (Finset.mem_univ _) hi
      omega
    have hlast : g.cartanExponents R (Fin.last m) = 1 := by
      rw [← hsum, Finset.sum_eq_single (Fin.last m) (fun i _ hi ↦ hlt_zero i hi) (by simp)]
    funext i; by_cases hi : i = Fin.last m
    · subst hi; simp [hlast]
    · have hne : i.val ≠ m := fun h ↦ hi (Fin.ext h)
      simp [hlt_zero i hi, hne]

end Matrix.GeneralLinearGroup
