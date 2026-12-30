/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Equiv
public import TauCeti.Algebra.Bialgebra.PSH.CanonicalSequence
import TauCeti.Algebra.Bialgebra.PSH.Weight
import TauCeti.Algebra.Bialgebra.Primitive
import TauCeti.LinearAlgebra.BilinearForm.BasisToDual

/-!
# Isomorphisms of PSH-algebras

An isomorphism of PSH-algebras is an isomorphism of the underlying bialgebras that carries the
distinguished basis of the source onto that of the target and preserves degrees. Such an isomorphism
respects everything that is defined from the basis: the orthonormal form, the adjoint operators
`x*`, the primitive basis elements and the canonical sequences over them.

Being an isometry is close to sufficient. The basis elements are, up to sign, the vectors of norm
one, so a bialgebra isomorphism that is an isometry permutes them up to signs. The signs are all
positive as soon as they are so on primitive basis elements, because every basis element occurs in a
product of those. This is `TauCeti.PSHEquiv.ofInner`.

## Main declarations

* `TauCeti.PSHEquiv P P'`: the isomorphisms from the PSH-algebra `P` to the PSH-algebra `P'`, with
  `TauCeti.PSHEquiv.refl`, `TauCeti.PSHEquiv.symm`, `TauCeti.PSHEquiv.trans`, and the group
  structure on the automorphisms `PSHEquiv P P`.
* `TauCeti.PSHEquiv.inner_map_map`: isomorphisms are isometries.
* `TauCeti.PSHEquiv.map_adjoint`: `e (x* y) = (e x)* (e y)`.
* `TauCeti.PSHEquiv.isCanonicalSequence_comp_iff`: isomorphisms preserve canonical sequences.
* `TauCeti.PSHEquiv.ofInner`: an isometric bialgebra isomorphism that sends primitive basis elements
  to basis elements of the same degree is an isomorphism of PSH-algebras.

## References

* A. V. Zelevinsky, *Representations of Finite Classical Groups: A Hopf Algebra Approach*,
  Lecture Notes in Mathematics 869, Springer, 1981.
* D. Grinberg and V. Reiner, *Hopf Algebras in Combinatorics*, arXiv:1409.8356, §3.
-/

public section

namespace TauCeti

variable {H H' H'' Ω Ω' Ω'' : Type*}

/-- An isomorphism of PSH-algebras: an isomorphism of bialgebras that maps the distinguished basis
of the source bijectively onto that of the target and preserves the degrees of basis elements. -/
structure PSHEquiv [Semiring H] [Bialgebra ℤ H] [Semiring H'] [Bialgebra ℤ H']
    (P : PSHAlgebra H Ω) (P' : PSHAlgebra H' Ω') extends H ≃ₐc[ℤ] H' where
  /-- The bijection between the index sets of the distinguished bases. -/
  basisEquiv : Ω ≃ Ω'
  /-- Basis elements are mapped to basis elements. Use `PSHEquiv.map_basis` instead. -/
  map_basis' (α : Ω) : toBialgEquiv (P.basis α) = P'.basis (basisEquiv α)
  /-- Degrees are preserved. -/
  deg_basisEquiv (α : Ω) : P'.deg (basisEquiv α) = P.deg α

namespace PSHEquiv

section Semiring

variable [Semiring H] [Bialgebra ℤ H] [Semiring H'] [Bialgebra ℤ H'] [Semiring H'']
  [Bialgebra ℤ H''] {P : PSHAlgebra H Ω} {P' : PSHAlgebra H' Ω'} {P'' : PSHAlgebra H'' Ω''}

attribute [simp] deg_basisEquiv

/-- An isomorphism of PSH-algebras is determined by the underlying bialgebra isomorphism. -/
theorem toBialgEquiv_injective :
    Function.Injective (toBialgEquiv : PSHEquiv P P' → H ≃ₐc[ℤ] H') := by
  rintro ⟨f, σ, hσ, _⟩ ⟨_, τ, hτ, _⟩ rfl
  obtain rfl : σ = τ := Equiv.ext fun α => P'.basis.injective ((hσ α).symm.trans (hτ α))
  rfl

instance : EquivLike (PSHEquiv P P') H H' where
  coe e := e.toBialgEquiv
  inv e := e.toBialgEquiv.symm
  left_inv e := e.toBialgEquiv.symm_apply_apply
  right_inv e := e.toBialgEquiv.apply_symm_apply
  coe_injective' _ _ h _ := toBialgEquiv_injective (DFunLike.coe_injective h)

instance : BialgEquivClass (PSHEquiv P P') ℤ H H' where
  map_add e := map_add e.toBialgEquiv
  map_smulₛₗ e := map_smul e.toBialgEquiv
  counit_comp e := CoalgHomClass.counit_comp e.toBialgEquiv
  map_comp_comul e := CoalgHomClass.map_comp_comul e.toBialgEquiv
  map_mul e := map_mul e.toBialgEquiv

@[simp]
theorem coe_toBialgEquiv (e : PSHEquiv P P') : ⇑e.toBialgEquiv = e := rfl

@[ext]
theorem ext {e₁ e₂ : PSHEquiv P P'} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext _ _ h

@[simp]
theorem map_basis (e : PSHEquiv P P') (α : Ω) : e (P.basis α) = P'.basis (e.basisEquiv α) :=
  e.map_basis' α

/-- An isomorphism of PSH-algebras is determined by its action on basis elements. -/
theorem basisEquiv_injective :
    Function.Injective (basisEquiv : PSHEquiv P P' → Ω ≃ Ω') := fun e₁ e₂ h => by
  have key : (e₁.toBialgEquiv : H →ₗ[ℤ] H') = e₂.toBialgEquiv :=
    P.basis.ext fun α => by simp [h]
  exact ext fun x => by simpa using LinearMap.congr_fun key x

/-! ### Identity, inverse and composition -/

/-- The identity isomorphism of a PSH-algebra. -/
@[refl]
def refl (P : PSHAlgebra H Ω) : PSHEquiv P P where
  toBialgEquiv := .refl ℤ H
  basisEquiv := .refl Ω
  map_basis' _ := rfl
  deg_basisEquiv _ := rfl

@[simp]
theorem refl_apply (x : H) : refl P x = x := (rfl)

@[simp]
theorem basisEquiv_refl : (refl P).basisEquiv = .refl Ω := (rfl)

/-- The inverse of an isomorphism of PSH-algebras. -/
@[symm]
def symm (e : PSHEquiv P P') : PSHEquiv P' P where
  toBialgEquiv := e.toBialgEquiv.symm
  basisEquiv := e.basisEquiv.symm
  map_basis' α := by
    apply EquivLike.injective e.toBialgEquiv
    simp
  deg_basisEquiv α := by rw [← e.deg_basisEquiv, Equiv.apply_symm_apply]

@[simp]
theorem basisEquiv_symm (e : PSHEquiv P P') : e.symm.basisEquiv = e.basisEquiv.symm := (rfl)

@[simp]
theorem apply_symm_apply (e : PSHEquiv P P') (x : H') : e (e.symm x) = x :=
  e.toBialgEquiv.apply_symm_apply x

@[simp]
theorem symm_apply_apply (e : PSHEquiv P P') (x : H) : e.symm (e x) = x :=
  e.toBialgEquiv.symm_apply_apply x

/-- The composition of two isomorphisms of PSH-algebras. -/
@[trans]
def trans (e : PSHEquiv P P') (e' : PSHEquiv P' P'') : PSHEquiv P P'' where
  toBialgEquiv := e.toBialgEquiv.trans e'.toBialgEquiv
  basisEquiv := e.basisEquiv.trans e'.basisEquiv
  map_basis' α := by simp
  deg_basisEquiv α := by simp

@[simp]
theorem trans_apply (e : PSHEquiv P P') (e' : PSHEquiv P' P'') (x : H) :
    e.trans e' x = e' (e x) := (rfl)

@[simp]
theorem basisEquiv_trans (e : PSHEquiv P P') (e' : PSHEquiv P' P'') :
    (e.trans e').basisEquiv = e.basisEquiv.trans e'.basisEquiv := (rfl)

@[simp]
theorem symm_symm (e : PSHEquiv P P') : e.symm.symm = e := (rfl)

@[simp]
theorem refl_trans (e : PSHEquiv P P') : (refl P).trans e = e := (rfl)

@[simp]
theorem trans_refl (e : PSHEquiv P P') : e.trans (refl P') = e := (rfl)

@[simp]
theorem self_trans_symm (e : PSHEquiv P P') : e.trans e.symm = refl P := by
  ext; simp

@[simp]
theorem symm_trans_self (e : PSHEquiv P P') : e.symm.trans e = refl P' := by
  ext; simp

/-- The automorphisms of a PSH-algebra form a group under composition: `(e * e') x = e (e' x)`. -/
instance : Group (PSHEquiv P P) where
  one := refl P
  mul e e' := e'.trans e
  inv := symm
  mul_assoc _ _ _ := by rfl
  one_mul _ := by rfl
  mul_one _ := by rfl
  inv_mul_cancel e := by exact e.self_trans_symm

theorem one_def : (1 : PSHEquiv P P) = refl P := (rfl)

theorem mul_def (e e' : PSHEquiv P P) : e * e' = e'.trans e := (rfl)

theorem inv_def (e : PSHEquiv P P) : e⁻¹ = e.symm := (rfl)

@[simp]
theorem one_apply (x : H) : (1 : PSHEquiv P P) x = x := (rfl)

@[simp]
theorem mul_apply (e e' : PSHEquiv P P) (x : H) : (e * e') x = e (e' x) := (rfl)

@[simp]
theorem coe_inv (e : PSHEquiv P P) : ⇑e⁻¹ = ⇑e.symm := (rfl)

@[simp]
theorem basisEquiv_one : (1 : PSHEquiv P P).basisEquiv = 1 := (rfl)

@[simp]
theorem basisEquiv_mul (e e' : PSHEquiv P P) :
    (e * e').basisEquiv = e.basisEquiv * e'.basisEquiv := (rfl)

@[simp]
theorem basisEquiv_inv (e : PSHEquiv P P) : e⁻¹.basisEquiv = e.basisEquiv⁻¹ := (rfl)

/-! ### Structure preserved by isomorphisms -/

/-- Isomorphisms of PSH-algebras are isometries for the orthonormal forms. -/
@[simp]
theorem inner_map_map (e : PSHEquiv P P') (x y : H) : P'.inner (e x) (e y) = P.inner x y := by
  classical
  have h := LinearMap.congr_fun₂ (P.basis.toDual_comp_of_basis P'.basis
    (e.toBialgEquiv : H ≃ₗ[ℤ] H') e.basisEquiv e.map_basis) x y
  simpa [Module.Basis.toDual_apply_eq_finsuppSum, ← PSHAlgebra.inner_apply] using h

/-- An isomorphism of PSH-algebras intertwines the adjoint operators: `e (x* y) = (e x)* (e y)`. -/
@[simp]
theorem map_adjoint (e : PSHEquiv P P') (x y : H) :
    e (P.adjoint x y) = P'.adjoint (e x) (e y) := by
  refine P'.ext_inner_right fun z => ?_
  obtain ⟨z, rfl⟩ := EquivLike.surjective e z
  rw [inner_map_map, PSHAlgebra.inner_adjoint, PSHAlgebra.inner_adjoint, ← map_mul, inner_map_map]

@[simp]
theorem basisEquiv_apply_one (e : PSHEquiv P P') : e.basisEquiv P.one = P'.one :=
  P'.eq_one_of_deg_eq_zero (by simp)

/-- Isomorphisms of PSH-algebras preserve and reflect primitivity of basis elements. This is the
simp-normal form of `PSHEquiv.basisEquiv_mem_primitives_iff`. -/
@[simp]
theorem isPrimitiveElem_basis_basisEquiv_iff (e : PSHEquiv P P') {ρ : Ω} :
    Bialgebra.IsPrimitiveElem ℤ (P'.basis (e.basisEquiv ρ)) ↔
      Bialgebra.IsPrimitiveElem ℤ (P.basis ρ) := by
  rw [← map_basis, Bialgebra.isPrimitiveElem_map_equiv]

/-- Isomorphisms of PSH-algebras preserve primitive basis elements. -/
theorem basisEquiv_mem_primitives_iff (e : PSHEquiv P P') {ρ : Ω} :
    e.basisEquiv ρ ∈ P'.primitives ↔ ρ ∈ P.primitives := by
  simp

/-- Isomorphisms of PSH-algebras preserve canonical sequences. -/
@[simp]
theorem isCanonicalSequence_comp_iff (e : PSHEquiv P P') {ρ : Ω} {x : ℕ → Ω} :
    P'.IsCanonicalSequence (e.basisEquiv ρ) (e.basisEquiv ∘ x) ↔ P.IsCanonicalSequence ρ x := by
  constructor <;> intro hx <;> refine ⟨?_, fun n => ?_⟩
  · exact e.basisEquiv.injective (hx.apply_zero.trans e.basisEquiv_apply_one.symm)
  · apply EquivLike.injective e
    simpa using hx.adjoint_succ n
  · simp [hx.apply_zero]
  · simp [← map_basis, ← map_adjoint, hx.adjoint_succ]

end Semiring

/-! ### Isometric bialgebra isomorphisms -/

section CommSemiring

variable [CommSemiring H] [Bialgebra ℤ H] [CommSemiring H'] [Bialgebra ℤ H']
  {P : PSHAlgebra H Ω} {P' : PSHAlgebra H' Ω'}

/-- An isometric bialgebra isomorphism that sends primitive basis elements to basis elements of the
same degree does so for all basis elements. -/
private theorem exists_eq_basis_of_inner (f : H ≃ₐc[ℤ] H')
    (hf : ∀ x y, P'.inner (f x) (f y) = P.inner x y)
    (hprim : ∀ ρ ∈ P.primitives, ∃ ρ', f (P.basis ρ) = P'.basis ρ' ∧ P'.deg ρ' = P.deg ρ) (α : Ω) :
    ∃ β, f (P.basis α) = P'.basis β ∧ P'.deg β = P.deg α := by
  choose φ hφ hφdeg using fun ρ : P.primitives => hprim ρ ρ.property
  let ψ (ρ : P.primitives) : P'.primitives := ⟨φ ρ, by
    rw [PSHAlgebra.mem_primitives, ← hφ, Bialgebra.isPrimitiveElem_map_equiv]
    exact P.isPrimitiveElem_basis ρ⟩
  have hmon (M : Multiset P.primitives) :
      f (P.primitiveMonomial M) = P'.primitiveMonomial (M.map ψ) := by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons ρ M ih => simp [ih, ψ, hφ]
  -- `f α` has norm one, so it is `β` or `-β` for a basis element `β`.
  obtain ⟨β, hβ⟩ := P'.inner_self_eq_one_iff.1 ((hf (P.basis α) (P.basis α)).trans (by simp))
  -- Pair with the image of a product of primitive basis elements in which `α` occurs.
  have hpair : 0 < P'.inner (f (P.basis α))
      (P'.primitiveMonomial ((P.weight α).map ψ)) := by
    rw [← hmon, hf, PSHAlgebra.inner_basis_left]
    exact (P.repr_primitiveMonomial_nonneg _ α).lt_of_ne'
      (P.repr_primitiveMonomial_weight_ne_zero α)
  rcases hβ with hβ | hβ
  · refine ⟨β, hβ, ?_⟩
    have hw : P'.weight β = (P.weight α).map ψ :=
      P'.repr_primitiveMonomial_ne_zero_iff.1 (by simpa [hβ] using hpair.ne')
    rw [← P'.sum_map_deg_weight β, hw, Multiset.map_map, ← P.sum_map_deg_weight α]
    simp [ψ, hφdeg]
  · have hnonneg := P'.repr_primitiveMonomial_nonneg ((P.weight α).map ψ) β
    have hneg : P'.inner (f (P.basis α)) (P'.primitiveMonomial ((P.weight α).map ψ)) =
        -P'.basis.repr (P'.primitiveMonomial ((P.weight α).map ψ)) β := by simp [hβ]
    omega

/-- The basis elements to which an isometric bialgebra isomorphism sends basis elements, as in
`exists_eq_basis_of_inner`, form the whole basis of the target. -/
private theorem exists_basisEquiv_of_inner (f : H ≃ₐc[ℤ] H')
    (hf : ∀ x y, P'.inner (f x) (f y) = P.inner x y)
    (hprim : ∀ ρ ∈ P.primitives, ∃ ρ', f (P.basis ρ) = P'.basis ρ' ∧ P'.deg ρ' = P.deg ρ) :
    ∃ σ : Ω ≃ Ω', ∀ α, f (P.basis α) = P'.basis (σ α) ∧ P'.deg (σ α) = P.deg α := by
  choose g hg hdeg using exists_eq_basis_of_inner f hf hprim
  refine ⟨.ofBijective g ⟨fun α β h => P.basis.injective (EquivLike.injective f ?_), fun β => ?_⟩,
    fun α => ⟨hg α, hdeg α⟩⟩
  · rw [hg, hg, h]
  · -- A basis element outside the image would be orthogonal to the image of `f`.
    by_contra! hβ
    obtain ⟨x, hx⟩ := EquivLike.surjective f (P'.basis β)
    have hx0 : x = 0 := P.basis.ext_elem fun α => by
      rw [← PSHAlgebra.inner_basis_right, ← hf]
      simp [hx, hg, hβ]
    exact P'.basis.ne_zero β (by rw [← hx, hx0, map_zero])

/-- **Isometric bialgebra isomorphisms**: a bialgebra isomorphism between PSH-algebras that is an
isometry and sends every primitive basis element to a basis element of the same degree is an
isomorphism of PSH-algebras. -/
noncomputable def ofInner (f : H ≃ₐc[ℤ] H') (hf : ∀ x y, P'.inner (f x) (f y) = P.inner x y)
    (hprim : ∀ ρ ∈ P.primitives, ∃ ρ', f (P.basis ρ) = P'.basis ρ' ∧ P'.deg ρ' = P.deg ρ) :
    PSHEquiv P P' where
  toBialgEquiv := f
  basisEquiv := (exists_basisEquiv_of_inner f hf hprim).choose
  map_basis' α := ((exists_basisEquiv_of_inner f hf hprim).choose_spec α).1
  deg_basisEquiv α := ((exists_basisEquiv_of_inner f hf hprim).choose_spec α).2

@[simp]
theorem ofInner_apply (f : H ≃ₐc[ℤ] H') (hf : ∀ x y, P'.inner (f x) (f y) = P.inner x y)
    (hprim : ∀ ρ ∈ P.primitives, ∃ ρ', f (P.basis ρ) = P'.basis ρ' ∧ P'.deg ρ' = P.deg ρ) (x : H) :
    ofInner f hf hprim x = f x := (rfl)

end CommSemiring

end PSHEquiv

end TauCeti
