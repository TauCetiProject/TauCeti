/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Data.Finset.Pi
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
import TauCeti.Data.Finset.Pi
import TauCeti.Data.Matrix.Basis

/-!
# Local algebras of a quantum spin system

A quantum spin system has a set `L` of sites, each carrying a copy of the matrix algebra
`M_d`. We label the basis states of a single site by a finite type `S` (for instance `Fin d`), so
a *configuration* of a finite region `Λ ⊆ L` is a function `Λ → S`. The *local algebra* of `Λ` is
`A_Λ = ⊗_{x ∈ Λ} M_d`; in the basis of configurations it is the matrix algebra
`Matrix (Λ → S) (Λ → S) R`. The inclusions need coefficients `R` forming a commutative semiring
with a star operation, while the partial trace needs only addition; the physical case is `R = ℂ`.

For `Λ ⊆ Λ'` a configuration of `Λ'` splits into its restriction to `Λ` and its values on the
sites of `Λ'` outside `Λ`, `QuantumSpin.configurationEquiv`. Under this splitting
`A_Λ' ≅ A_Λ ⊗ A_{Λ' \ Λ}`, and the *inclusion* `QuantumSpin.inclusion : A_Λ →⋆ₐ A_Λ'` is
`x ↦ x ⊗ 1`. Its matrix entries are `x (σ|_Λ) (τ|_Λ)` when `σ` and `τ` agree off `Λ`, and `0`
otherwise, `QuantumSpin.inclusion_apply`. The inclusions are unital ⋆-algebra homomorphisms,
injective when there is at least one basis state, and compatible:
`ι_{Λ' Λ''} ∘ ι_{Λ Λ'} = ι_{Λ Λ''}`. Observables localized in disjoint regions commute,
`QuantumSpin.commute_inclusion_inclusion`, and the trace of their product in the local algebra of
the union of the two regions is the product of their traces,
`QuantumSpin.trace_inclusion_mul_inclusion`. `QuantumSpin.inclusion_eq_sum_smul_single` expands an
included observable in the matrix-unit basis, `QuantumSpin.submatrix_inclusion_sdiff` identifies an
observable on the complement `Λ' \ Λ` with `1 ⊗ₖ x` under `configurationEquiv`,
`QuantumSpin.commute_inclusion_iff` states that `inclusion` reflects commutation, and
`QuantumSpin.sliceRight` extracts the right-factor matrix slices of an observable on a disjoint
union `Λ₁ ∪ Λ₂` (`QuantumSpin.inclusion_eq_sum_single_mul_sliceRight`,
`QuantumSpin.commute_sliceRight_of_commute_inclusion`).

The *partial trace* `QuantumSpin.partialTrace : A_Λ' → A_Λ` traces out the sites of `Λ' \ Λ`.
It preserves the trace, commutes with adjoints and preserves positive semidefiniteness, sends
`ι x` to a multiple of `x`, and is a bimodule map over `A_Λ`. Partial traces compose: tracing out
`Λ'' \ Λ'` and then `Λ' \ Λ` traces out `Λ'' \ Λ`. Over a semifield, the normalized
partial trace `QuantumSpin.expectation` divides by the number of configurations of `Λ' \ Λ`. It
composes in the same way, commutes with adjoints, preserves positive semidefiniteness, and is a
bimodule map, `E (ι a * X * ι b) = a * E X * b`. It rescales the trace so as to preserve the
normalized traces, and in characteristic zero it is unital and a left inverse of the inclusion,
`E 1 = 1` and `E (ι x) = x`. Composition with `E` is the operation that extends a state of `A_Λ`
to `A_Λ'` by the normalized trace on the sites of `Λ' \ Λ`, as needed for finite-volume states of
spin systems.

## References

Bratteli–Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, second edition,
Section 6.2.1, for the local algebras of quantum spin systems and their inclusions.
-/

public section

open Matrix
open scoped Kronecker

namespace TauCeti.QuantumSpin

variable {L S R : Type*} [DecidableEq L] {Λ Λ' Λ'' : Finset L}

section Configuration

/-- For regions `Λ ⊆ Λ'`, a configuration of `Λ'` is equivalently a configuration of `Λ` together
with a configuration of the sites of `Λ'` outside `Λ`. -/
def configurationEquiv (h : Λ ⊆ Λ') :
    (Λ' → S) ≃ (Λ → S) × ({i : Λ' // (i : L) ∉ Λ} → S) :=
  (Equiv.piEquivPiSubtypeProd (fun i : Λ' => (i : L) ∈ Λ) fun _ => S).trans <|
    (Equiv.arrowCongr (Equiv.subtypeSubtypeEquivSubtype fun hi => h hi) (.refl S)).prodCongr
      (.refl _)

@[simp]
theorem configurationEquiv_apply_fst (h : Λ ⊆ Λ') (σ : Λ' → S) :
    (configurationEquiv h σ).1 = Finset.restrict₂ (π := fun _ => S) h σ :=
  (rfl)

@[simp]
theorem configurationEquiv_apply_snd (h : Λ ⊆ Λ') (σ : Λ' → S) (i : {i : Λ' // (i : L) ∉ Λ}) :
    (configurationEquiv h σ).2 i = σ i :=
  (rfl)

theorem configurationEquiv_symm_apply_of_mem (h : Λ ⊆ Λ') (p : (Λ → S) × _) {i : Λ'}
    (hi : (i : L) ∈ Λ) : (configurationEquiv h).symm p i = p.1 ⟨i, hi⟩ := by
  have hsub : Equiv.subtypeSubtypeEquivSubtype (fun hj => h hj) ⟨i, hi⟩ = ⟨i, hi⟩ :=
    Subtype.ext (Equiv.subtypeSubtypeEquivSubtype_apply_coe _ _)
  simp [configurationEquiv, hi, hsub]

theorem configurationEquiv_symm_apply_of_notMem (h : Λ ⊆ Λ') (p : (Λ → S) × _) {i : Λ'}
    (hi : (i : L) ∉ Λ) : (configurationEquiv h).symm p i = p.2 ⟨i, hi⟩ := by
  simp [configurationEquiv, hi]

/-- Equivalence identifying the subtype of sites of `Λ'` outside `Λ` with `↥(Λ' \ Λ)`. -/
def sdiffEquiv (Λ Λ' : Finset L) : {i : Λ' // (i : L) ∉ Λ} ≃ ↥(Λ' \ Λ) :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ Λ') (· ∉ Λ)).trans
    (Equiv.subtypeEquivRight fun _ => Finset.mem_sdiff.symm)

/-- Applying `sdiffEquiv` preserves the underlying site. -/
@[simp]
theorem sdiffEquiv_apply (Λ Λ' : Finset L) (i : {i : Λ' // (i : L) ∉ Λ}) :
    sdiffEquiv Λ Λ' i = ⟨i.val.val, Finset.mem_sdiff.2 ⟨i.val.property, i.property⟩⟩ :=
  (rfl)

/-- For disjoint regions `Λ₁, Λ₂`, the `Λ₂`-matrix slice of an operator on `Λ₁ ∪ Λ₂` indexed
by configurations `σ₁, τ₁ : Λ₁ → S`. -/
def sliceRight {Λ₁ Λ₂ : Finset L} (hd : Disjoint Λ₁ Λ₂)
    (p : Matrix (↥(Λ₁ ∪ Λ₂) → S) (↥(Λ₁ ∪ Λ₂) → S) R)
    (σ₁ τ₁ : Λ₁ → S) : Matrix (Λ₂ → S) (Λ₂ → S) R :=
  fun σ₂ τ₂ => p (Equiv.piFinsetUnion (fun _ : L => S) hd (σ₁, σ₂))
                 (Equiv.piFinsetUnion (fun _ : L => S) hd (τ₁, τ₂))

/-- Entrywise formula for `sliceRight`. -/
theorem sliceRight_apply {Λ₁ Λ₂ : Finset L} (hd : Disjoint Λ₁ Λ₂)
    (p : Matrix (↥(Λ₁ ∪ Λ₂) → S) (↥(Λ₁ ∪ Λ₂) → S) R)
    (σ₁ τ₁ : Λ₁ → S) (σ₂ τ₂ : Λ₂ → S) :
    sliceRight hd p σ₁ τ₁ σ₂ τ₂ =
      p (Equiv.piFinsetUnion (fun _ : L => S) hd (σ₁, σ₂))
        (Equiv.piFinsetUnion (fun _ : L => S) hd (τ₁, τ₂)) :=
  (rfl)

/-- No site of `Λ` lies outside `Λ`. -/
private instance : IsEmpty {i : Λ // (i : L) ∉ Λ} := ⟨fun i => i.property i.val.property⟩

/-- For regions `Λ ⊆ Λ' ⊆ Λ''`, a configuration of the sites of `Λ''` outside `Λ` is a
configuration of the sites of `Λ'` outside `Λ` together with one of the sites of `Λ''` outside
`Λ'`. -/
private def complementEquiv (h₁ : Λ ⊆ Λ') (h₂ : Λ' ⊆ Λ'') :
    ({i : Λ' // (i : L) ∉ Λ} → S) × ({i : Λ'' // (i : L) ∉ Λ'} → S) ≃
      ({i : Λ'' // (i : L) ∉ Λ} → S) where
  toFun ζ i := if hi : (i : L) ∈ Λ' then ζ.1 ⟨⟨i, hi⟩, i.property⟩ else ζ.2 ⟨i, hi⟩
  invFun ζ := (fun i => ζ ⟨⟨i, h₂ i.val.property⟩, i.property⟩, fun i => ζ ⟨i, fun hi => i.property
      (h₁ hi)⟩)
  left_inv ζ := by
    ext i
    · simp [i.val.property]
    · simp [i.property]
  right_inv ζ := by
    ext i
    by_cases hi : (i : L) ∈ Λ' <;> simp [hi]

private theorem configurationEquiv_symm_symm (h₁ : Λ ⊆ Λ') (h₂ : Λ' ⊆ Λ'') (σ₀ : Λ → S)
    (ζ : ({i : Λ' // (i : L) ∉ Λ} → S) × ({i : Λ'' // (i : L) ∉ Λ'} → S)) :
    (configurationEquiv h₂).symm ((configurationEquiv h₁).symm (σ₀, ζ.1), ζ.2) =
      (configurationEquiv (h₁.trans h₂)).symm (σ₀, complementEquiv h₁ h₂ ζ) := by
  ext i
  by_cases hi : (i : L) ∈ Λ
  · simp [configurationEquiv_symm_apply_of_mem, hi, h₁ hi]
  by_cases hi' : (i : L) ∈ Λ'
  · simp [configurationEquiv_symm_apply_of_mem, configurationEquiv_symm_apply_of_notMem,
      complementEquiv, hi, hi']
  · simp [configurationEquiv_symm_apply_of_notMem, complementEquiv, hi, hi']

end Configuration

variable [Fintype S]

section Inclusion

variable [DecidableEq S] [CommSemiring R] [StarRing R]

/-- The **inclusion of local algebras** `A_Λ → A_Λ'` for regions `Λ ⊆ Λ'`: under the splitting
`configurationEquiv` of configurations of `Λ'`, it is `x ↦ x ⊗ 1`, acting as `x` on the sites of
`Λ` and as the identity on the sites of `Λ'` outside `Λ`. -/
def inclusion (h : Λ ⊆ Λ') : Matrix (Λ → S) (Λ → S) R →⋆ₐ[R] Matrix (Λ' → S) (Λ' → S) R where
  toFun x := (x ⊗ₖ (1 : Matrix ({i : Λ' // (i : L) ∉ Λ} → S) _ R)).submatrix
    (configurationEquiv h) (configurationEquiv h)
  map_one' := by simp
  map_mul' x y := by rw [submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]
  map_zero' := by simp
  map_add' x y := by
    ext
    simp [add_mul]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one, submatrix_smul,
      Pi.smul_apply, submatrix_one_equiv]
  map_star' x := by simp [star_eq_conjTranspose, conjTranspose_kronecker]

/-- The inclusion is `x ↦ x ⊗ 1` in the splitting of configurations of `Λ'`. -/
theorem submatrix_inclusion (h : Λ ⊆ Λ') (x : Matrix (Λ → S) (Λ → S) R) :
    (inclusion h x).submatrix (configurationEquiv h).symm (configurationEquiv h).symm =
      x ⊗ₖ (1 : Matrix ({i : Λ' // (i : L) ∉ Λ} → S) _ R) := by
  ext
  simp [inclusion]

/-- The matrix entries of the inclusion: `ι x σ τ` is `x (σ|_Λ) (τ|_Λ)` when the configurations
`σ` and `τ` of `Λ'` agree off `Λ`, and `0` otherwise. -/
theorem inclusion_apply (h : Λ ⊆ Λ') (x : Matrix (Λ → S) (Λ → S) R) (σ τ : Λ' → S) :
    inclusion h x σ τ =
      if ∀ i : Λ', (i : L) ∉ Λ → σ i = τ i then
        x (Finset.restrict₂ (π := fun _ => S) h σ) (Finset.restrict₂ (π := fun _ => S) h τ)
      else 0 := by
  have hagree : (configurationEquiv h σ).2 = (configurationEquiv h τ).2 ↔
      ∀ i : Λ', (i : L) ∉ Λ → σ i = τ i := by
    simp [funext_iff]
  simp [inclusion, Matrix.one_apply, hagree]

/-- Reindexing an observable localized on the complement `Λ' \ Λ` along `configurationEquiv h`
gives `1 ⊗ₖ x`. -/
theorem submatrix_inclusion_sdiff (h : Λ ⊆ Λ')
    (x : Matrix ({i : Λ' // (i : L) ∉ Λ} → S) ({i : Λ' // (i : L) ∉ Λ} → S) R) :
    (inclusion (Finset.sdiff_subset : Λ' \ Λ ⊆ Λ')
      (x.submatrix (fun f => f ∘ sdiffEquiv Λ Λ') (fun f => f ∘ sdiffEquiv Λ Λ'))).submatrix
        (configurationEquiv h).symm (configurationEquiv h).symm =
      (1 : Matrix (Λ → S) (Λ → S) R) ⊗ₖ x := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  have hagree : (∀ i : Λ', (i : L) ∉ Λ' \ Λ →
      (configurationEquiv h).symm (a₁, b₁) i = (configurationEquiv h).symm (a₂, b₂) i) ↔
      a₁ = a₂ := by
    constructor
    · intro H; funext i
      have hi := H ⟨i.val, h i.property⟩ (by simp [i.property])
      rwa [configurationEquiv_symm_apply_of_mem h (a₁, b₁) i.property,
        configurationEquiv_symm_apply_of_mem h (a₂, b₂) i.property] at hi
    · rintro rfl i hi
      have hiΛ : (i : L) ∈ Λ := by
        by_contra hnot
        exact hi (Finset.mem_sdiff.2 ⟨i.property, hnot⟩)
      simp [configurationEquiv_symm_apply_of_mem h _ hiΛ]
  have hres (a : Λ → S) (b : {i : Λ' // (i : L) ∉ Λ} → S) :
      Finset.restrict₂ (π := fun _ => S) (Finset.sdiff_subset : Λ' \ Λ ⊆ Λ')
        ((configurationEquiv h).symm (a, b)) ∘ sdiffEquiv Λ Λ' = b := by
    funext i
    simp only [Function.comp_apply, Finset.restrict₂, sdiffEquiv_apply]
    exact configurationEquiv_symm_apply_of_notMem h (a, b) i.property
  simp only [submatrix_apply, inclusion_apply, hagree, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, hres]

@[simp]
theorem inclusion_self : inclusion (subset_refl Λ) = StarAlgHom.id R (Matrix (Λ → S) _ R) := by
  ext x σ τ
  simp [inclusion_apply]

@[simp]
theorem inclusion_inclusion (h₁ : Λ ⊆ Λ') (h₂ : Λ' ⊆ Λ'') (x : Matrix (Λ → S) (Λ → S) R) :
    inclusion h₂ (inclusion h₁ x) = inclusion (h₁.trans h₂) x := by
  ext σ τ
  have hagree : ((∀ i : Λ'', (i : L) ∉ Λ' → σ i = τ i) ∧
      ∀ i : Λ', (i : L) ∉ Λ → Finset.restrict₂ (π := fun _ => S) h₂ σ i =
        Finset.restrict₂ (π := fun _ => S) h₂ τ i) ↔
      ∀ i : Λ'', (i : L) ∉ Λ → σ i = τ i := by
    refine ⟨fun ⟨h', h''⟩ i hi => ?_, fun H => ⟨fun i hi => H i fun hΛ => hi (h₁ hΛ),
      fun i hi => H _ hi⟩⟩
    by_cases hi' : (i : L) ∈ Λ'
    · exact h'' ⟨i, hi'⟩ hi
    · exact h' i hi'
  simp only [inclusion_apply]
  rw [← ite_and]
  exact if_congr hagree rfl rfl

theorem inclusion_comp_inclusion (h₁ : Λ ⊆ Λ') (h₂ : Λ' ⊆ Λ'') :
    (inclusion h₂).comp (inclusion h₁) = (inclusion (h₁.trans h₂) : Matrix (Λ → S) _ R →⋆ₐ[R] _) :=
  StarAlgHom.ext (inclusion_inclusion h₁ h₂)

/-- When there is at least one basis state, the inclusion of local algebras is injective. -/
theorem inclusion_injective [Nonempty S] (h : Λ ⊆ Λ') :
    Function.Injective (inclusion h : Matrix (Λ → S) _ R → Matrix (Λ' → S) _ R) := by
  intro x y hxy
  have := congrArg (·.submatrix (configurationEquiv h).symm (configurationEquiv h).symm) hxy
  simp only [submatrix_inclusion] at this
  ext σ₀ τ₀
  let ζ : {i : Λ' // (i : L) ∉ Λ} → S := fun _ => Classical.arbitrary S
  simpa using congrFun (congrFun this (σ₀, ζ)) (τ₀, ζ)

/-- Two local observables commute if and only if their inclusions into a larger region commute,
even when `S` is empty. -/
@[simp]
theorem commute_inclusion_iff (h : Λ ⊆ Λ') {x y : Matrix (Λ → S) (Λ → S) R} :
    Commute (inclusion h x) (inclusion h y) ↔ Commute x y := by
  refine ⟨fun hcomm => ?_, fun hxy => hxy.map (inclusion h)⟩
  by_cases hne : Nonempty S
  · exact inclusion_injective h (by rw [map_mul, map_mul, hcomm.eq])
  · by_cases hΛ : Λ.Nonempty
    · obtain ⟨b, hb⟩ := hΛ
      have : IsEmpty (Λ → S) := ⟨fun σ => hne ⟨σ ⟨b, hb⟩⟩⟩
      exact Subsingleton.elim (x * y) (y * x)
    · have : IsEmpty Λ := ⟨fun i => hΛ ⟨i.val, i.property⟩⟩
      have : Unique (Λ → S) := Pi.uniqueOfIsEmpty _
      ext σ τ
      simp [Matrix.mul_apply, Subsingleton.elim _ σ, mul_comm]

/-- Expanding `inclusion h x` in the matrix-unit basis `Matrix.single σ τ 1`. -/
theorem inclusion_eq_sum_smul_single (h : Λ ⊆ Λ') (x : Matrix (Λ → S) (Λ → S) R) :
    inclusion h x = ∑ σ, ∑ τ, x σ τ • inclusion h (Matrix.single σ τ (1 : R)) := by
  simpa only [AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom] using
    (inclusion h).toAlgHom.toLinearMap.apply_eq_sum_sum_smul_single x

/-- The product of observables localized in disjoint regions `Λ₁, Λ₂ ⊆ Λ`: its `(σ, τ)` entry is
`x (σ|_Λ₁) (τ|_Λ₁) * y (σ|_Λ₂) (τ|_Λ₂)` when `σ` and `τ` agree off `Λ₁ ∪ Λ₂`, and `0` otherwise. -/
theorem inclusion_mul_inclusion_apply {Λ₁ Λ₂ : Finset L} (h₁ : Λ₁ ⊆ Λ) (h₂ : Λ₂ ⊆ Λ)
    (hd : Disjoint Λ₁ Λ₂) (x : Matrix (Λ₁ → S) (Λ₁ → S) R) (y : Matrix (Λ₂ → S) (Λ₂ → S) R)
    (σ τ : Λ → S) :
    (inclusion h₁ x * inclusion h₂ y) σ τ =
      if ∀ i : Λ, (i : L) ∉ Λ₁ → (i : L) ∉ Λ₂ → σ i = τ i then
        x (Finset.restrict₂ (π := fun _ => S) h₁ σ) (Finset.restrict₂ (π := fun _ => S) h₁ τ) *
          y (Finset.restrict₂ (π := fun _ => S) h₂ σ) (Finset.restrict₂ (π := fun _ => S) h₂ τ)
      else 0 := by
  -- The only intermediate configuration contributing to the matrix product follows `τ` on `Λ₁`
  -- and `σ` elsewhere.
  let ρ : Λ → S := fun i => if (i : L) ∈ Λ₁ then τ i else σ i
  have hρ₁ : Finset.restrict₂ (π := fun _ => S) h₁ ρ =
      Finset.restrict₂ (π := fun _ => S) h₁ τ := by
    ext i
    simp [ρ, i.property]
  have hρ₂ : Finset.restrict₂ (π := fun _ => S) h₂ ρ =
      Finset.restrict₂ (π := fun _ => S) h₂ σ := by
    ext i
    simp [ρ, Finset.disjoint_right.1 hd i.property]
  have hσρ : ∀ i : Λ, (i : L) ∉ Λ₁ → σ i = ρ i := fun i hi => by simp [ρ, hi]
  have hρτ : (∀ i : Λ, (i : L) ∉ Λ₂ → ρ i = τ i) ↔
      ∀ i : Λ, (i : L) ∉ Λ₁ → (i : L) ∉ Λ₂ → σ i = τ i := by
    refine ⟨fun H i hi₁ hi₂ => by simpa [ρ, hi₁] using H i hi₂, fun H i hi₂ => ?_⟩
    by_cases hi₁ : (i : L) ∈ Λ₁
    · simp [ρ, hi₁]
    · simpa [ρ, hi₁] using H i hi₁ hi₂
  rw [Matrix.mul_apply, Finset.sum_eq_single ρ]
  · simp only [inclusion_apply, hρ₁, hρ₂, eq_true hσρ, ↓reduceIte, mul_ite, mul_zero]
    exact if_congr hρτ rfl rfl
  · intro ρ' _ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    simp only [inclusion_apply]
    by_cases hi₁ : (i : L) ∈ Λ₁
    · have : ¬∀ j : Λ, (j : L) ∉ Λ₂ → ρ' j = τ j := fun h' =>
        hi (by simpa [ρ, hi₁] using h' i (Finset.disjoint_left.1 hd hi₁))
      simp only [this, ↓reduceIte, mul_zero]
    · have : ¬∀ j : Λ, (j : L) ∉ Λ₁ → σ j = ρ' j := fun h' =>
        hi (by simpa [ρ, hi₁] using (h' i hi₁).symm)
      simp only [this, ↓reduceIte, zero_mul]
  · simp

/-- Every matrix unit on `Λ₁ ∪ Λ₂` (for disjoint `Λ₁, Λ₂ ⊆ Λ`) factors as a product of an
operator supported on `Λ₁` and an operator supported on `Λ₂`. -/
theorem inclusion_union_single {Λ₁ Λ₂ : Finset L} (h₁ : Λ₁ ⊆ Λ) (h₂ : Λ₂ ⊆ Λ) (hd : Disjoint Λ₁ Λ₂)
    (σ τ : ↥(Λ₁ ∪ Λ₂) → S) :
    inclusion (Finset.union_subset h₁ h₂) (Matrix.single σ τ (1 : R)) =
      inclusion h₁ (Matrix.single (Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left σ)
        (Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left τ) (1 : R)) *
      inclusion h₂ (Matrix.single (Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right σ)
        (Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right τ) (1 : R)) := by
  ext ρ η
  rw [inclusion_apply, inclusion_mul_inclusion_apply h₁ h₂ hd]
  have hoff : (∀ i : ↥Λ, (i : L) ∉ Λ₁ ∪ Λ₂ → ρ i = η i) ↔
      ∀ i : ↥Λ, (i : L) ∉ Λ₁ → (i : L) ∉ Λ₂ → ρ i = η i := by
    simp only [Finset.mem_union, not_or, and_imp]
  have hres (ξ : ↥Λ → S) (ζ : ↥(Λ₁ ∪ Λ₂) → S) :
      ζ = Finset.restrict₂ (π := fun _ => S) (Finset.union_subset h₁ h₂) ξ ↔
        Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left ζ =
          Finset.restrict₂ (π := fun _ => S) h₁ ξ ∧
        Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right ζ =
          Finset.restrict₂ (π := fun _ => S) h₂ ξ :=
    ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun h =>
      Finset.restrict₂_union_ext (π := fun _ => S) (s := Λ₁) (t := Λ₂) h.1 h.2⟩
  refine if_congr hoff ?_ rfl
  simp only [Matrix.single_apply, mul_ite, mul_one, mul_zero, hres]
  by_cases ha : Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left σ =
      Finset.restrict₂ (π := fun _ => S) h₁ ρ <;>
    by_cases hb : Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right σ =
      Finset.restrict₂ (π := fun _ => S) h₂ ρ <;>
    by_cases hc : Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left τ =
      Finset.restrict₂ (π := fun _ => S) h₁ η <;>
    by_cases he : Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right τ =
      Finset.restrict₂ (π := fun _ => S) h₂ η <;>
    simp [ha, hb, hc, he]

/-- Observables localized in disjoint regions commute. -/
theorem commute_inclusion_inclusion {Λ₁ Λ₂ : Finset L} (h₁ : Λ₁ ⊆ Λ) (h₂ : Λ₂ ⊆ Λ)
    (hd : Disjoint Λ₁ Λ₂) (x : Matrix (Λ₁ → S) (Λ₁ → S) R) (y : Matrix (Λ₂ → S) (Λ₂ → S) R) :
    Commute (inclusion h₁ x) (inclusion h₂ y) := by
  ext σ τ
  rw [inclusion_mul_inclusion_apply h₁ h₂ hd, inclusion_mul_inclusion_apply h₂ h₁ hd.symm,
    mul_comm (x _ _)]
  exact if_congr ⟨fun H i hi₂ hi₁ => H i hi₁ hi₂, fun H i hi₁ hi₂ => H i hi₂ hi₁⟩ rfl rfl

/-- Multiplying two products of operators localized on disjoint regions `Λ₁` and `Λ₂` multiplies
the `Λ₁`-factors and `Λ₂`-factors separately. -/
theorem inclusion_mul_inclusion_mul_inclusion_mul_inclusion {Λ₁ Λ₂ : Finset L}
    (h₁ : Λ₁ ⊆ Λ) (h₂ : Λ₂ ⊆ Λ) (hd : Disjoint Λ₁ Λ₂)
    (x x' : Matrix (Λ₁ → S) (Λ₁ → S) R) (y y' : Matrix (Λ₂ → S) (Λ₂ → S) R) :
    (inclusion h₁ x * inclusion h₂ y) * (inclusion h₁ x' * inclusion h₂ y') =
      inclusion h₁ (x * x') * inclusion h₂ (y * y') := by
  calc (inclusion h₁ x * inclusion h₂ y) * (inclusion h₁ x' * inclusion h₂ y')
      = inclusion h₁ x * (inclusion h₂ y * inclusion h₁ x') * inclusion h₂ y' := by
          simp only [Matrix.mul_assoc]
    _ = inclusion h₁ x * (inclusion h₁ x' * inclusion h₂ y) * inclusion h₂ y' := by
          rw [(commute_inclusion_inclusion h₂ h₁ hd.symm y x').eq]
    _ = inclusion h₁ (x * x') * inclusion h₂ (y * y') := by
          simp only [Matrix.mul_assoc, map_mul]

/-- Decomposing an operator localized on a disjoint union `Λ₁ ∪ Λ₂` into `Λ₁`-matrix units times
`Λ₂`-slices. -/
theorem inclusion_eq_sum_single_mul_sliceRight {Λ₁ Λ₂ : Finset L} (h₁ : Λ₁ ⊆ Λ) (h₂ : Λ₂ ⊆ Λ)
    (hd : Disjoint Λ₁ Λ₂) (p : Matrix (↥(Λ₁ ∪ Λ₂) → S) (↥(Λ₁ ∪ Λ₂) → S) R) :
    inclusion (Finset.union_subset h₁ h₂) p =
      ∑ σ₁, ∑ τ₁, inclusion h₁ (Matrix.single σ₁ τ₁ (1 : R)) *
        inclusion h₂ (sliceRight hd p σ₁ τ₁) := by
  let e := Equiv.piFinsetUnion (fun _ : L => S) hd
  rw [inclusion_eq_sum_smul_single, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ₁ _ => ?_
  calc ∑ σ₂, ∑ τ, p (e (σ₁, σ₂)) τ •
        inclusion (Finset.union_subset h₁ h₂) (Matrix.single (e (σ₁, σ₂)) τ 1)
      = ∑ σ₂, ∑ τ₁, ∑ τ₂, p (e (σ₁, σ₂)) (e (τ₁, τ₂)) •
          (inclusion h₁ (Matrix.single σ₁ τ₁ 1) * inclusion h₂ (Matrix.single σ₂ τ₂ 1)) := by
          refine Finset.sum_congr rfl fun σ₂ _ => ?_
          rw [← e.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ => ?_
          rw [inclusion_union_single h₁ h₂ hd]
          simp [e, Equiv.restrict₂_piFinsetUnion_left, Equiv.restrict₂_piFinsetUnion_right]
    _ = ∑ τ₁, inclusion h₁ (Matrix.single σ₁ τ₁ 1) * inclusion h₂ (sliceRight hd p σ₁ τ₁) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ₁ _ => ?_
          rw [inclusion_eq_sum_smul_single h₂ (sliceRight hd p σ₁ τ₁), Matrix.mul_sum]
          refine Finset.sum_congr rfl fun σ₂ _ => ?_
          rw [Matrix.mul_sum]
          exact Finset.sum_congr rfl fun τ₂ _ => by rw [Matrix.mul_smul, sliceRight_apply]

/-- If `q` commutes with every observable supported on `Λ₁` and with the embedding of `p`, then it
commutes with the embedding of every `Λ₂`-slice of `p`. -/
theorem commute_sliceRight_of_commute_inclusion {Λ₁ Λ₂ : Finset L} (h₁ : Λ₁ ⊆ Λ) (h₂ : Λ₂ ⊆ Λ)
    (hd : Disjoint Λ₁ Λ₂) (p : Matrix (↥(Λ₁ ∪ Λ₂) → S) (↥(Λ₁ ∪ Λ₂) → S) R)
    {q : Matrix (Λ → S) (Λ → S) R}
    (hq_comm : ∀ x : Matrix (Λ₁ → S) (Λ₁ → S) R, Commute (inclusion h₁ x) q)
    (hcomm : Commute (inclusion (Finset.union_subset h₁ h₂) p) q)
    (σ₁ τ₁ : Λ₁ → S) :
    Commute (inclusion h₂ (sliceRight hd p σ₁ τ₁)) q := by
  have hsingle (a b : Λ₁ → S) :
      inclusion h₁ (Matrix.single a σ₁ (1 : R)) * inclusion (Finset.union_subset h₁ h₂) p *
        inclusion h₁ (Matrix.single τ₁ b (1 : R)) =
      inclusion h₁ (Matrix.single a b (1 : R)) * inclusion h₂ (sliceRight hd p σ₁ τ₁) := by
    rw [inclusion_eq_sum_single_mul_sliceRight h₁ h₂ hd p]
    simp only [Matrix.mul_sum, Finset.sum_mul]
    have hterm (σ' τ' : Λ₁ → S) :
        inclusion h₁ (Matrix.single a σ₁ (1 : R)) *
          (inclusion h₁ (Matrix.single σ' τ' (1 : R)) * inclusion h₂ (sliceRight hd p σ' τ')) *
          inclusion h₁ (Matrix.single τ₁ b (1 : R)) =
        inclusion h₁ (Matrix.single a σ₁ (1 : R) * Matrix.single σ' τ' (1 : R) *
          Matrix.single τ₁ b (1 : R)) * inclusion h₂ (sliceRight hd p σ' τ') := by
      have := inclusion_mul_inclusion_mul_inclusion_mul_inclusion h₁ h₂ hd
        (Matrix.single a σ₁ 1 * Matrix.single σ' τ' 1) (Matrix.single τ₁ b 1)
        (sliceRight hd p σ' τ') 1
      simpa only [map_mul, map_one, Matrix.mul_one, Matrix.mul_assoc] using this
    simp_rw [hterm]
    rw [Finset.sum_eq_single σ₁]
    · rw [Finset.sum_eq_single τ₁]
      · simp [Matrix.single_mul_single_same]
      · intro τ' _ hτ'
        rw [Matrix.single_mul_single_same, one_mul,
          Matrix.single_mul_single_of_ne (1 : R) a τ' τ₁ hτ' 1, map_zero, Matrix.zero_mul]
      · simp
    · intro σ' _ hσ'
      refine Finset.sum_eq_zero fun τ' _ => ?_
      simp [Matrix.single_mul_single_of_ne (1 : R) a σ₁ σ' hσ'.symm 1]
    · simp
  have hL : inclusion h₂ (sliceRight hd p σ₁ τ₁) =
      ∑ a : Λ₁ → S, inclusion h₁ (Matrix.single a σ₁ 1) * inclusion (Finset.union_subset h₁ h₂) p *
        inclusion h₁ (Matrix.single τ₁ a 1) := by
    simp_rw [hsingle, ← Finset.sum_mul, ← map_sum, Matrix.sum_single_one, map_one, Matrix.one_mul]
  rw [hL]
  exact Commute.sum_left _ _ _ fun a _ => ((hq_comm _).mul_left hcomm).mul_left (hq_comm _)

/-- The trace of the product of observables `x` and `y` localized in disjoint regions `Λ₁` and
`Λ₂`, taken in the local algebra of `Λ₁ ∪ Λ₂`, is the product of their traces:
`Tr (x ⊗ y) = Tr x * Tr y`. -/
theorem trace_inclusion_mul_inclusion {Λ₁ Λ₂ : Finset L} (hd : Disjoint Λ₁ Λ₂)
    (x : Matrix (Λ₁ → S) (Λ₁ → S) R) (y : Matrix (Λ₂ → S) (Λ₂ → S) R) :
    (inclusion Finset.subset_union_left x * inclusion Finset.subset_union_right y).trace =
      x.trace * y.trace := by
  -- a configuration of `Λ₁ ∪ Λ₂` is a pair of configurations of `Λ₁` and of `Λ₂`
  rw [trace, trace, trace, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← (Equiv.piFinsetUnion (fun _ : L => S) hd).sum_comp]
  refine Fintype.sum_congr _ _ fun p => ?_
  rw [diag_apply, inclusion_mul_inclusion_apply _ _ hd, ite_eq_left fun _ _ _ => rfl]
  rw [Equiv.restrict₂_piFinsetUnion_left, Equiv.restrict₂_piFinsetUnion_right, diag_apply,
    diag_apply]

end Inclusion

section PartialTrace

variable [AddCommMonoid R]

/-- The **partial trace** `A_Λ' → A_Λ` over the sites of `Λ'` outside `Λ`, for regions `Λ ⊆ Λ'`:
`Matrix.partialTraceRight` in the splitting `configurationEquiv` of configurations of `Λ'`. -/
def partialTrace (h : Λ ⊆ Λ') (X : Matrix (Λ' → S) (Λ' → S) R) : Matrix (Λ → S) (Λ → S) R :=
  partialTraceRight (X.submatrix (configurationEquiv h).symm (configurationEquiv h).symm)

/-- The entries of the partial trace sum over the configurations of the sites of `Λ'` outside
`Λ`. -/
theorem partialTrace_apply (h : Λ ⊆ Λ') (X : Matrix (Λ' → S) (Λ' → S) R) (σ₀ τ₀ : Λ → S) :
    partialTrace h X σ₀ τ₀ =
      ∑ ζ, X ((configurationEquiv h).symm (σ₀, ζ)) ((configurationEquiv h).symm (τ₀, ζ)) := by
  simp [partialTrace]

@[simp]
theorem partialTrace_zero (h : Λ ⊆ Λ') :
    partialTrace h (0 : Matrix (Λ' → S) (Λ' → S) R) = 0 := by
  simp [partialTrace]

@[simp]
theorem partialTrace_add (h : Λ ⊆ Λ') (X Y : Matrix (Λ' → S) (Λ' → S) R) :
    partialTrace h (X + Y) = partialTrace h X + partialTrace h Y := by
  simp only [partialTrace, submatrix_add, Pi.add_apply, partialTraceRight_add]

@[simp]
theorem partialTrace_smul {α : Type*} [DistribSMul α R] (h : Λ ⊆ Λ') (c : α)
    (X : Matrix (Λ' → S) (Λ' → S) R) :
    partialTrace h (c • X) = c • partialTrace h X := by
  simp only [partialTrace, submatrix_smul, Pi.smul_apply, partialTraceRight_smul]

/-- The partial trace preserves the trace. -/
@[simp]
theorem trace_partialTrace (h : Λ ⊆ Λ') (X : Matrix (Λ' → S) (Λ' → S) R) :
    trace (partialTrace h X) = trace X := by
  rw [partialTrace, trace_partialTraceRight]
  exact Equiv.sum_comp (configurationEquiv h).symm fun ρ => X ρ ρ

/-- The partial trace commutes with conjugate transposition. -/
@[simp]
theorem partialTrace_conjTranspose [StarAddMonoid R] (h : Λ ⊆ Λ')
    (X : Matrix (Λ' → S) (Λ' → S) R) :
    partialTrace h Xᴴ = (partialTrace h X)ᴴ := by
  rw [partialTrace, partialTrace, ← conjTranspose_submatrix, partialTraceRight_conjTranspose]

/-- The partial trace of a positive semidefinite matrix is positive semidefinite. -/
theorem _root_.Matrix.PosSemidef.quantumSpinPartialTrace {R : Type*} [Ring R] [PartialOrder R]
    [StarRing R] [AddLeftMono R] (h : Λ ⊆ Λ') {X : Matrix (Λ' → S) (Λ' → S) R} (hX : X.PosSemidef) :
    (partialTrace h X).PosSemidef :=
  (hX.submatrix _).partialTraceRight

/-- Tracing out no sites is the identity. -/
@[simp]
theorem partialTrace_self (X : Matrix (Λ → S) (Λ → S) R) : partialTrace (subset_refl Λ) X = X := by
  have hσ (σ : Λ → S) ζ : (configurationEquiv (subset_refl Λ)).symm (σ, ζ) = σ :=
    funext fun i => configurationEquiv_symm_apply_of_mem _ _ i.property
  ext σ τ
  simp [partialTrace_apply, hσ]

/-- Partial traces compose: tracing out the sites of `Λ''` outside `Λ'` and then those of `Λ'`
outside `Λ` traces out the sites of `Λ''` outside `Λ`. -/
@[simp]
theorem partialTrace_partialTrace (h₁ : Λ ⊆ Λ') (h₂ : Λ' ⊆ Λ'') (X : Matrix (Λ'' → S) (Λ'' → S) R) :
    partialTrace h₁ (partialTrace h₂ X) = partialTrace (h₁.trans h₂) X := by
  ext σ₀ τ₀
  simp only [partialTrace_apply]
  rw [← Fintype.sum_prod_type', ← (complementEquiv h₁ h₂).sum_comp]
  simp only [configurationEquiv_symm_symm]

end PartialTrace

/-- Tracing out the sites of `Λ'` outside `Λ` from the identity gives the number of
configurations of those sites. -/
@[simp]
theorem partialTrace_one [NonAssocSemiring R] [DecidableEq S] (h : Λ ⊆ Λ') :
    partialTrace h (1 : Matrix (Λ' → S) (Λ' → S) R) =
      (Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) : R) • 1 := by
  rw [partialTrace, submatrix_one_equiv, partialTraceRight_one]

section PartialTraceInclusion

variable [CommSemiring R] [DecidableEq S] [StarRing R]

/-- Tracing out the sites of `Λ'` outside `Λ` from `ι x = x ⊗ 1` multiplies `x` by the number of
configurations of those sites. -/
@[simp]
theorem partialTrace_inclusion (h : Λ ⊆ Λ') (x : Matrix (Λ → S) (Λ → S) R) :
    partialTrace h (inclusion h x) =
      (Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) : R) • x := by
  simp [partialTrace, submatrix_inclusion]

/-- Tracing out the sites of `Λ''` outside `Λ'` from an observable localized in a smaller region
`Λ ⊆ Λ'` multiplies it by the number of configurations of those sites. -/
@[simp]
theorem partialTrace_inclusion_of_subset (h₁ : Λ ⊆ Λ') (h₂ : Λ' ⊆ Λ'') (h : Λ ⊆ Λ'')
    (x : Matrix (Λ → S) (Λ → S) R) :
    partialTrace h₂ (inclusion h x) =
      (Fintype.card ({i : Λ'' // (i : L) ∉ Λ'} → S) : R) • inclusion h₁ x := by
  rw [← inclusion_inclusion h₁ h₂, partialTrace_inclusion]

/-- The partial trace is left linear over the local algebra of the smaller region:
`Tr (ι a * X) = a * Tr X`. -/
theorem partialTrace_inclusion_mul (h : Λ ⊆ Λ') (a : Matrix (Λ → S) (Λ → S) R)
    (X : Matrix (Λ' → S) (Λ' → S) R) :
    partialTrace h (inclusion h a * X) = a * partialTrace h X := by
  simp only [partialTrace, ← submatrix_mul_equiv _ _ _ (configurationEquiv h).symm,
    submatrix_inclusion, partialTraceRight_kronecker_one_mul]

/-- The partial trace is right linear over the local algebra of the smaller region:
`Tr (X * ι b) = Tr X * b`. -/
theorem partialTrace_mul_inclusion (h : Λ ⊆ Λ') (b : Matrix (Λ → S) (Λ → S) R)
    (X : Matrix (Λ' → S) (Λ' → S) R) :
    partialTrace h (X * inclusion h b) = partialTrace h X * b := by
  simp only [partialTrace, ← submatrix_mul_equiv _ _ _ (configurationEquiv h).symm,
    submatrix_inclusion, partialTraceRight_mul_kronecker_one]

/-- The partial trace is a bimodule map over the local algebra of the smaller region:
`Tr (ι a * X * ι b) = a * Tr X * b`. -/
theorem partialTrace_inclusion_mul_mul_inclusion (h : Λ ⊆ Λ') (a b : Matrix (Λ → S) (Λ → S) R)
    (X : Matrix (Λ' → S) (Λ' → S) R) :
    partialTrace h (inclusion h a * X * inclusion h b) = a * partialTrace h X * b := by
  rw [partialTrace_mul_inclusion, partialTrace_inclusion_mul]

end PartialTraceInclusion

section Expectation

variable [Semifield R]

/-- The **normalized partial trace** `A_Λ' → A_Λ` for regions `Λ ⊆ Λ'`: the partial trace over the
sites of `Λ'` outside `Λ`, divided by the number of configurations of those sites. -/
def expectation (h : Λ ⊆ Λ') : Matrix (Λ' → S) (Λ' → S) R →ₗ[R] Matrix (Λ → S) (Λ → S) R where
  toFun X := (Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) : R)⁻¹ • partialTrace h X
  map_add' X Y := by simp
  map_smul' c X := by simp [smul_comm c]

theorem expectation_apply (h : Λ ⊆ Λ') (X : Matrix (Λ' → S) (Λ' → S) R) :
    expectation h X = (Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) : R)⁻¹ • partialTrace h X :=
  (rfl)

/-- The normalized partial trace rescales the trace by the number of configurations of the sites
of `Λ'` outside `Λ`, so it preserves the normalized traces `Tr / card (Λ → S)` and
`Tr / card (Λ' → S)`. -/
theorem trace_expectation (h : Λ ⊆ Λ') (X : Matrix (Λ' → S) (Λ' → S) R) :
    trace (expectation h X) = (Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) : R)⁻¹ * trace X := by
  rw [expectation_apply, trace_smul, trace_partialTrace, smul_eq_mul]

/-- The normalized partial trace over no sites is the identity. -/
@[simp]
theorem expectation_self (X : Matrix (Λ → S) (Λ → S) R) : expectation (subset_refl Λ) X = X := by
  simp [expectation_apply]

/-- Normalized partial traces compose. -/
@[simp]
theorem expectation_expectation (h₁ : Λ ⊆ Λ') (h₂ : Λ' ⊆ Λ'')
    (X : Matrix (Λ'' → S) (Λ'' → S) R) :
    expectation h₁ (expectation h₂ X) = expectation (h₁.trans h₂) X := by
  have hcard : (Fintype.card ({i : Λ'' // (i : L) ∉ Λ} → S) : R) =
      Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) *
        Fintype.card ({i : Λ'' // (i : L) ∉ Λ'} → S) := by
    rw [← Fintype.card_congr (complementEquiv h₁ h₂), Fintype.card_prod, Nat.cast_mul]
  simp only [expectation_apply]
  rw [partialTrace_smul, partialTrace_partialTrace, smul_smul, hcard, mul_inv]

/-- Normalized partial traces compose, as linear maps. -/
theorem expectation_comp_expectation (h₁ : Λ ⊆ Λ') (h₂ : Λ' ⊆ Λ'') :
    (expectation h₁).comp (expectation h₂) =
      (expectation (h₁.trans h₂) : Matrix (Λ'' → S) _ R →ₗ[R] _) :=
  LinearMap.ext (expectation_expectation h₁ h₂)

/-- The normalized partial trace commutes with conjugate transposition. -/
@[simp]
theorem expectation_conjTranspose [StarRing R] (h : Λ ⊆ Λ') (X : Matrix (Λ' → S) (Λ' → S) R) :
    expectation h Xᴴ = (expectation h X)ᴴ := by
  simp [expectation_apply]

/-- The normalized partial trace of a positive semidefinite matrix is positive semidefinite. -/
theorem _root_.Matrix.PosSemidef.quantumSpinExpectation {R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [IsOrderedRing R] (h : Λ ⊆ Λ') {X : Matrix (Λ' → S) (Λ' → S) R}
    (hX : X.PosSemidef) : (expectation h X).PosSemidef := by
  set c : R := (Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) : R)
  -- `c⁻¹` is nonnegative as the conjugate `star c⁻¹ * c * c⁻¹` of the nonnegative `c`.
  have hc : 0 ≤ c⁻¹ := by
    obtain hc | hc := eq_or_ne c 0
    · simp [hc]
    · have hcc : c⁻¹ = star c⁻¹ * c * c⁻¹ := by
        rw [star_inv₀, star_natCast, inv_mul_cancel₀ hc, one_mul]
      exact hcc ▸ star_left_conjugate_nonneg (Nat.cast_nonneg _) _
  exact (hX.quantumSpinPartialTrace h).smul hc

/-- The normalized partial trace is unital: `E 1 = 1`. -/
@[simp]
theorem expectation_one [CharZero R] [Nonempty S] [DecidableEq S] (h : Λ ⊆ Λ') :
    expectation h (1 : Matrix (Λ' → S) (Λ' → S) R) = 1 := by
  rw [expectation_apply, partialTrace_one, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

variable [DecidableEq S] [StarRing R]

/-- The normalized partial trace is a left inverse of the inclusion: `E (ι x) = x`. -/
@[simp]
theorem expectation_inclusion [CharZero R] [Nonempty S] (h : Λ ⊆ Λ')
    (x : Matrix (Λ → S) (Λ → S) R) :
    expectation h (inclusion h x) = x := by
  rw [expectation_apply, partialTrace_inclusion, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

/-- The normalized partial trace onto an intermediate region `Λ ⊆ Λ' ⊆ Λ''` fixes observables
localized in `Λ`: `E_{Λ''→Λ'} (ι_{Λ→Λ''} x) = ι_{Λ→Λ'} x`. -/
@[simp]
theorem expectation_inclusion_of_subset [CharZero R] [Nonempty S] (h₁ : Λ ⊆ Λ') (h₂ : Λ' ⊆ Λ'')
    (h : Λ ⊆ Λ'') (x : Matrix (Λ → S) (Λ → S) R) :
    expectation h₂ (inclusion h x) = inclusion h₁ x := by
  rw [← inclusion_inclusion h₁ h₂, expectation_inclusion]

/-- The normalized partial trace is left linear over the local algebra of the smaller region:
`E (ι a * X) = a * E X`. -/
theorem expectation_inclusion_mul (h : Λ ⊆ Λ') (a : Matrix (Λ → S) (Λ → S) R)
    (X : Matrix (Λ' → S) (Λ' → S) R) :
    expectation h (inclusion h a * X) = a * expectation h X := by
  rw [expectation_apply, expectation_apply, partialTrace_inclusion_mul, mul_smul_comm]

/-- The normalized partial trace is right linear over the local algebra of the smaller region:
`E (X * ι b) = E X * b`. -/
theorem expectation_mul_inclusion (h : Λ ⊆ Λ') (b : Matrix (Λ → S) (Λ → S) R)
    (X : Matrix (Λ' → S) (Λ' → S) R) :
    expectation h (X * inclusion h b) = expectation h X * b := by
  rw [expectation_apply, expectation_apply, partialTrace_mul_inclusion, smul_mul_assoc]

/-- The normalized partial trace is a bimodule map over the local algebra of the smaller region:
`E (ι a * X * ι b) = a * E X * b`. -/
theorem expectation_inclusion_mul_mul_inclusion (h : Λ ⊆ Λ') (a b : Matrix (Λ → S) (Λ → S) R)
    (X : Matrix (Λ' → S) (Λ' → S) R) :
    expectation h (inclusion h a * X * inclusion h b) = a * expectation h X * b := by
  rw [expectation_mul_inclusion, expectation_inclusion_mul]

end Expectation

end TauCeti.QuantumSpin
