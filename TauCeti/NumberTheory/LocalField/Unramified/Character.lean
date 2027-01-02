/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.LocalField.Units.CompactElements
public import TauCeti.NumberTheory.LocalField.Unramified.Basic
import TauCeti.NumberTheory.LocalField.DiscreteValuation
import TauCeti.NumberTheory.LocalField.Henselian

/-!
# Unramified characters of a local field

Let `K` be a nonarchimedean local field with normalized valuation `v_K : Kˣ → ℤ`, and let `a` be
an element of a topological group `G`, typically the unit group `Λˣ` of a topological ring. The
*unramified character* attached to `a` is

```text
μ_a : Kˣ → G,    μ_a(x) = a ^ v_K(x).
```

It is continuous because `v_K` is locally constant, it is trivial on the units `U(K,0) = 𝒪[K]ˣ`
of the valuation ring, and it sends every uniformizer to `a`. Conversely a continuous character
of `Kˣ` that is trivial on `U(K,0)` is the unramified character of its value at any uniformizer.
Over `ℚ_p` these are the characters written `μ_λ` by Colmez; under local class field theory,
normalized by geometric Frobenius, they correspond to the unramified Galois characters sending a
geometric Frobenius to `λ`.

## Main definitions

* `TauCeti.unramifiedCharacter K a`: the continuous character `x ↦ a ^ v_K(x)` of `Kˣ`.
* `TauCeti.unramifiedTorusCharacter K a`: for a finite family `a`, the character
  `t ↦ ∏ j, a_j ^ v_K(t_j)` of the diagonal torus.

## Main results

* `TauCeti.unramifiedCharacter_apply_of_isUniformizer`: `μ_a` sends every uniformizer to `a`.
* `TauCeti.unramifiedCharacter_apply_of_valuation_eq_one`,
  `TauCeti.unitFiltration_zero_le_ker_unramifiedCharacter`: `μ_a` is trivial on `U(K,0)`.
* `TauCeti.unramifiedTorusCharacter_apply_of_valuation_eq_one`: the unramified characters of a
  diagonal torus are trivial on the diagonal matrices with entries in `𝒪[K]ˣ`, and by
  `TauCeti.exists_eq_unramifiedTorusCharacter_iff` these are all the characters with this property.
* `TauCeti.unramifiedCharacter_mul`, `TauCeti.unramifiedCharacter_inv`: `μ_{ab} = μ_a μ_b` and
  `μ_{a⁻¹} = (μ_a)⁻¹` for a commutative group `G`.
* `TauCeti.apply_eq_unramifiedCharacter_of_isUniformizer`: a homomorphism trivial on `U(K,0)` is
  the unramified character of its value at a uniformizer.
* `TauCeti.exists_eq_unramifiedCharacter_iff`: a continuous character is unramified exactly when
  it is trivial on `U(K,0)`.
* `TauCeti.unramifiedCharacter_mul_pow`: twisting by `μ_a` with `a ^ n = 1` does not change the
  `n`-th power of a character.
* `TauCeti.eq_or_eq_unramifiedCharacter_neg_one_mul`: two characters with the same square which
  agree on `U(K,0)` are equal or differ by the unramified quadratic character `μ_{-1}`.
* `TauCeti.mem_unramifiedCharacters_iff_exists_eq_unramifiedCharacter`: the characters `μ_a` are the
  homomorphisms that are trivial on the compact elements of `Kˣ`.
* `TauCeti.unramifiedCharacter_injective`: `a ↦ μ_a` is injective.
* `TauCeti.unramifiedCharacter_algebraMap`: in an extension `L/K` of nonarchimedean local fields
  with ramification index `e`, the character `μ_a` of `Lˣ` restricts to `μ_{a^e}` on `Kˣ`. It is
  trivial there if `a ^ e = 1`
  (`TauCeti.unramifiedCharacter_algebraMap_eq_one_of_pow_ramificationIndex_eq_one`).
* `TauCeti.isSmoothCharacter_unramifiedCharacter`: `μ_t` with values in a unit group `Aˣ` is a
  smooth character, whatever the topology on `Aˣ`.

## References

* P. Colmez, *Représentations de `GL₂(ℚ_p)` et `(φ, Γ)`-modules*, Astérisque 330 (2010),
  Introduction §1.
* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The **unramified character** `μ_a : Kˣ → G`, `x ↦ a ^ v_K(x)`, attached to an element `a` of
a topological group `G`. It is continuous because the normalized valuation is locally constant. -/
def unramifiedCharacter (a : G) : Kˣ →ₜ* G where
  toMonoidHom := (zpowersHom G a).comp (normalizedValuation K)
  continuous_toFun := (continuous_of_discreteTopology (f := ⇑(zpowersHom G a))).comp
    (continuous_normalizedValuation K)

variable {K}

/-- The unramified character `μ_a` sends `x` to `a ^ v_K(x)`. -/
@[simp]
theorem unramifiedCharacter_apply (a : G) (x : Kˣ) :
    unramifiedCharacter K a x = a ^ (normalizedValuation K x).toAdd :=
  zpowersHom_apply (α := G) a _

/-- The unramified character `μ_a` sends every uniformizer to `a`. -/
theorem unramifiedCharacter_apply_of_isUniformizer (a : G) {π : Kˣ} (hπ : IsUniformizer K π) :
    unramifiedCharacter K a π = a := by
  rw [unramifiedCharacter_apply, (isUniformizer_def π).1 hπ, toAdd_ofAdd, zpow_one]

/-- The unramified character is trivial on the units `U(K,0)` of the valuation ring. -/
theorem unramifiedCharacter_apply_of_valuation_eq_one (a : G) {u : Kˣ}
    (hu : valuation K (u : K) = 1) : unramifiedCharacter K a u = 1 := by
  rw [unramifiedCharacter_apply, (normalizedValuation_eq_one_iff u).2 hu, toAdd_one, zpow_zero]

variable (K) in
/-- The units `U(K,0)` of the valuation ring lie in the kernel of the unramified character. -/
theorem unitFiltration_zero_le_ker_unramifiedCharacter (a : G) :
    unitFiltration K 0 ≤ (unramifiedCharacter K a : Kˣ →* G).ker := fun u hu ↦
  unramifiedCharacter_apply_of_valuation_eq_one a ((mem_unitFiltration_zero u).1 hu)

variable (K) in
/-- The unramified character attached to `1` is trivial. -/
@[simp]
theorem unramifiedCharacter_one : unramifiedCharacter K (1 : G) = 1 := by
  ext x
  simp

/-- **Unramified characters multiply.** For a commutative group `G`, `μ_{ab} = μ_a μ_b`. -/
@[simp]
theorem unramifiedCharacter_mul {G : Type*} [CommGroup G] [TopologicalSpace G]
    [ContinuousMul G] (a b : G) :
    unramifiedCharacter K (a * b) = unramifiedCharacter K a * unramifiedCharacter K b := by
  ext x
  simp [mul_zpow]

/-- **Unramified characters invert.** For a commutative topological group `G`,
`μ_{a⁻¹} = (μ_a)⁻¹`. -/
@[simp]
theorem unramifiedCharacter_inv {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (a : G) :
    unramifiedCharacter K a⁻¹ = (unramifiedCharacter K a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← unramifiedCharacter_mul, inv_mul_cancel, unramifiedCharacter_one]

/-- **Characterization of unramified characters.** A homomorphism `δ : Kˣ → G` that is trivial
on the units `U(K,0)` of the valuation ring agrees with the unramified character of its value at
any uniformizer `π`: `δ(x) = δ(π) ^ v_K(x)`. -/
theorem apply_eq_unramifiedCharacter_of_isUniformizer {δ : Kˣ →* G}
    (hδ : ∀ u : Kˣ, valuation K (u : K) = 1 → δ u = 1) {π : Kˣ} (hπ : IsUniformizer K π)
    (x : Kˣ) : δ x = unramifiedCharacter K (δ π) x := by
  set n := (normalizedValuation K x).toAdd
  have hu : valuation K ((x * π ^ (-n) : Kˣ) : K) = 1 := (mem_unitFiltration_zero _).1
    (mul_zpow_neg_mem_unitFiltration_zero ((isUniformizer_def π).1 hπ) x)
  calc δ x = δ (π ^ n * (x * π ^ (-n))) := by simp [zpow_neg, mul_left_comm]
    _ = unramifiedCharacter K (δ π) x := by
        rw [map_mul, map_zpow, hδ _ hu, mul_one, unramifiedCharacter_apply]

/-- A continuous character of `Kˣ` is unramified, that is of the form `μ_a`, exactly when it is
trivial on the units `U(K,0)` of the valuation ring. -/
theorem exists_eq_unramifiedCharacter_iff {δ : Kˣ →ₜ* G} :
    (∃ a : G, δ = unramifiedCharacter K a) ↔ ∀ u : Kˣ, valuation K (u : K) = 1 → δ u = 1 := by
  refine ⟨?_, fun hδ ↦ ?_⟩
  · rintro ⟨a, rfl⟩ u hu
    exact unramifiedCharacter_apply_of_valuation_eq_one a hu
  · obtain ⟨π, hπ⟩ := exists_isUniformizer K
    exact ⟨δ π, ContinuousMonoidHom.ext <| apply_eq_unramifiedCharacter_of_isUniformizer
      (δ := δ.toMonoidHom) hδ hπ⟩

/-- If `a ^ n = 1`, then twisting a character by the unramified character `μ_a` does not change its
`n`-th power. -/
theorem unramifiedCharacter_mul_pow {G : Type*} [CommGroup G] [TopologicalSpace G]
    [ContinuousMul G] {a : G} {n : ℕ} (ha : a ^ n = 1) (χ : Kˣ →ₜ* G) :
    (unramifiedCharacter K a * χ) ^ n = χ ^ n := by
  ext x
  simp [mul_pow, ← zpow_natCast, zpow_comm a, (zpow_natCast a n).trans ha]

/-- Two characters of `Kˣ` with the same square which agree on the units `U(K,0)` of the valuation
ring are equal or differ by the unramified quadratic character `μ_{-1}`. -/
theorem eq_or_eq_unramifiedCharacter_neg_one_mul {R : Type*} [CommRing R] [NoZeroDivisors R]
    [TopologicalSpace Rˣ] [ContinuousMul Rˣ] {η χ : Kˣ →ₜ* Rˣ} (hη : η ^ 2 = χ ^ 2)
    (h : ∀ u : Kˣ, valuation K (u : K) = 1 → η u = χ u) :
    η = χ ∨ η = unramifiedCharacter K (-1 : Rˣ) * χ := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  -- The quotient `η / χ` is trivial on `U(K,0)`, so it is an unramified character `μ_a`.
  obtain ⟨a, ha⟩ : ∃ a, ∀ x, η x / χ x = unramifiedCharacter K a x :=
    ⟨_, apply_eq_unramifiedCharacter_of_isUniformizer
      (δ := (η : Kˣ →* Rˣ) / (χ : Kˣ →* Rˣ)) (fun u hu ↦ by simp [h u hu]) hπ⟩
  obtain rfl : η = unramifiedCharacter K a * χ :=
    ContinuousMonoidHom.ext fun x ↦ div_eq_iff_eq_mul.1 (ha x)
  have h1 : a ^ 2 = 1 := by
    simpa [mul_pow, (isUniformizer_def π).1 hπ] using DFunLike.congr_fun hη π
  have h2 : (a : R) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
  rcases sq_eq_one_iff.1 h2 with h2 | h2
  · obtain rfl : a = 1 := Units.ext h2
    exact .inl (by ext; simp)
  · obtain rfl : a = -1 := Units.ext h2
    exact .inr rfl

/-- The homomorphisms from `Kˣ` to a commutative group `G` which are trivial on the compact elements
of `Kˣ` are the unramified characters `μ_a`. -/
theorem mem_unramifiedCharacters_iff_exists_eq_unramifiedCharacter {G : Type*} [CommGroup G]
    [TopologicalSpace G] {δ : Kˣ →* G} :
    δ ∈ unramifiedCharacters Kˣ G ↔ ∃ a : G, δ = unramifiedCharacter K a := by
  rw [mem_unramifiedCharacters_iff, generatedByCompactSubgroups_units_eq_unitFiltration_zero]
  refine ⟨fun hδ ↦ ?_, ?_⟩
  · obtain ⟨π, hπ⟩ := exists_isUniformizer K
    exact ⟨δ π, MonoidHom.ext <| apply_eq_unramifiedCharacter_of_isUniformizer
      (fun u hu ↦ hδ u ((mem_unitFiltration_zero u).2 hu)) hπ⟩
  · rintro ⟨a, rfl⟩
    exact unitFiltration_zero_le_ker_unramifiedCharacter K a

variable (K) in
/-- An unramified character determines its value at a uniformizer, so `a ↦ μ_a` is injective. -/
theorem unramifiedCharacter_injective :
    Function.Injective (unramifiedCharacter K : G → Kˣ →ₜ* G) := by
  intro a b h
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  rw [← unramifiedCharacter_apply_of_isUniformizer a hπ,
    ← unramifiedCharacter_apply_of_isUniformizer b hπ, h]

variable (K) in
/-- The unramified character `μ_t` with values in a unit group `Aˣ` is smooth, whatever the topology
on `Aˣ`: its kernel contains the open subgroup `U(K,0)` of units of valuation one. -/
theorem isSmoothCharacter_unramifiedCharacter {A : Type*} [Monoid A] [TopologicalSpace Aˣ]
    (t : Aˣ) : IsSmoothCharacter (unramifiedCharacter K t : Kˣ →* Aˣ) :=
  isSmoothCharacter_iff.2 (Subgroup.isOpen_mono
    (unitFiltration_zero_le_ker_unramifiedCharacter K t) (isOpen_unitFiltration 0))

section Restriction

variable (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L]

/-- **Restriction of unramified characters.** In an extension `L/K` of nonarchimedean local fields
with ramification index `e`, the character `μ_a` of `Lˣ` restricts to `μ_{a^e}` on `Kˣ`. -/
theorem unramifiedCharacter_algebraMap (a : G) (x : Kˣ) :
    unramifiedCharacter L a (Units.map (algebraMap K L) x) =
      unramifiedCharacter K (a ^ ramificationIndex K L) x := by
  have := ValuativeExtension.of_isNonarchimedeanLocalField K L
  rw [unramifiedCharacter_apply, unramifiedCharacter_apply, toAdd_normalizedValuation_algebraMap,
    zpow_mul, zpow_natCast]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- If `a ^ e = 1` for the ramification index `e` of `L/K`, then `μ_a` is trivial on `Kˣ`. -/
theorem unramifiedCharacter_algebraMap_eq_one_of_pow_ramificationIndex_eq_one {a : G}
    (ha : a ^ ramificationIndex K L = 1) (x : Kˣ) :
    unramifiedCharacter L a (Units.map (algebraMap K L) x) = 1 := by
  obtain ⟨k, hk⟩ := x.ramificationIndex_dvd_toAdd_normalizedValuation_algebraMap (L := L)
  rw [unramifiedCharacter_apply, hk, zpow_mul, zpow_natCast, ha, one_zpow]

/-- For even ramification index the sign `(-1) ^ v_L` is trivial on `Kˣ`. -/
theorem unramifiedCharacter_neg_one_algebraMap_eq_one_of_even_ramificationIndex
    (he : Even (ramificationIndex K L)) (x : Kˣ) :
    unramifiedCharacter L (-1 : ℤˣ) (Units.map (algebraMap K L) x) = 1 :=
  unramifiedCharacter_algebraMap_eq_one_of_pow_ramificationIndex_eq_one L he.neg_one_pow x

/-- For a ramified quadratic extension the sign `(-1) ^ v_L` is trivial on `Kˣ`. -/
theorem unramifiedCharacter_neg_one_algebraMap_eq_one_of_not_isUnramified
    [Algebra.IsQuadraticExtension K L] (h : ¬IsUnramified K L) (x : Kˣ) :
    unramifiedCharacter L (-1 : ℤˣ) (Units.map (algebraMap K L) x) = 1 := by
  apply unramifiedCharacter_neg_one_algebraMap_eq_one_of_even_ramificationIndex
  have h₁ : ramificationIndex K L ≠ 1 := (isUnramified_iff_ramificationIndex_eq_one K L).not.mp h
  have h₂ : ramificationIndex K L ≤ 2 :=
    ramificationIndex_le_finrank.trans_eq (Algebra.IsQuadraticExtension.finrank_eq_two K L)
  exact Nat.even_iff.mpr (by omega)

end Restriction

section Torus

variable {ι : Type*} [Fintype ι] {G : Type*} [CommGroup G]

variable (K) in
/-- The **unramified character of a diagonal torus** attached to a finite family `a` of elements of
a commutative group: the character `t ↦ ∏ j, a j ^ v_K(t j)` of `ι → Kˣ`. No topology on the group
is needed. -/
def unramifiedTorusCharacter (a : ι → G) : (ι → Kˣ) →* G :=
  ∏ j, ((zpowersHom G (a j)).comp (normalizedValuation K)).comp (Pi.evalMonoidHom _ j)

/-- The unramified character of a diagonal torus sends `t` to the product of the
`a j ^ v_K(t j)`. -/
@[simp]
theorem unramifiedTorusCharacter_apply (a : ι → G) (t : ι → Kˣ) :
    unramifiedTorusCharacter K a t = ∏ j, a j ^ (normalizedValuation K (t j)).toAdd := by
  simp [unramifiedTorusCharacter, zpowersHom_apply]

/-- The unramified character of a diagonal torus is trivial on the diagonal matrices whose entries
are units of the valuation ring. -/
theorem unramifiedTorusCharacter_apply_of_valuation_eq_one (a : ι → G) {t : ι → Kˣ}
    (ht : ∀ j, valuation K (t j : K) = 1) : unramifiedTorusCharacter K a t = 1 := by
  rw [unramifiedTorusCharacter_apply]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [(normalizedValuation_eq_one_iff (t j)).2 (ht j), toAdd_one, zpow_zero]

/-- A character of a diagonal torus is unramified, that is of the form
`t ↦ ∏ j, a j ^ v_K(t j)`, exactly when it is trivial on the diagonal matrices whose entries are
units of the valuation ring. -/
theorem exists_eq_unramifiedTorusCharacter_iff {χ : (ι → Kˣ) →* G} :
    (∃ a : ι → G, χ = unramifiedTorusCharacter K a) ↔
      ∀ t : ι → Kˣ, (∀ j, valuation K (t j : K) = 1) → χ t = 1 := by
  classical
  refine ⟨fun ⟨a, ha⟩ t ht ↦ ha ▸ unramifiedTorusCharacter_apply_of_valuation_eq_one a ht,
    fun h ↦ ?_⟩
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  refine ⟨fun j ↦ χ (Pi.mulSingle j π), MonoidHom.functions_ext _ _ _ fun j x ↦ ?_⟩
  -- On each coordinate this is the description of the unramified characters of `Kˣ`, which are
  -- stated for a topological group `G`.
  let : TopologicalSpace G := ⊥
  have hj := apply_eq_unramifiedCharacter_of_isUniformizer
    (δ := χ.comp (MonoidHom.mulSingle (fun _ : ι ↦ Kˣ) j)) (fun u hu ↦ h _ fun i ↦ ?_) hπ x
  · rw [unramifiedTorusCharacter_apply, Finset.prod_eq_single j (by simp +contextual) (by simp)]
    simpa using hj
  · obtain rfl | hij := eq_or_ne i j
    · simpa using hu
    · simp [hij]

end Torus

end TauCeti
