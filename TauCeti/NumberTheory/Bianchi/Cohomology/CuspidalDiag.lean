/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Component
public import TauCeti.NumberTheory.Bianchi.Cohomology.Cuspidal

/-!
# Cuspidal characters under the diagonal component conjugation

Conjugation by `diag(1, x)` carries a Bianchi component group `Γ₀(𝔫, 𝔞)` onto
`Γ₀(𝔫, x𝔞)` (`TauCeti.Gamma0Component.map_conj_diagGL`). This file transports cuspidal additive
characters along that conjugation: a character of `Γ₀(𝔫, 𝔞)` is cuspidal exactly when its
transport to `Γ₀(𝔫, x𝔞)` is cuspidal, and the cuspidal character modules are `R`-linearly
equivalent.

## Main results

* `TauCeti.Gamma0Component.cuspidalHomConjDiag`: the `R`-linear equivalence between the cuspidal
  characters of `Γ₀(𝔫, 𝔞)` and those of `Γ₀(𝔫, x𝔞)`.
* `TauCeti.Gamma0Component.cuspidalHomConjDiag_apply`: the equivalence acts by transporting
  characters along `e : Γ₀(𝔫, 𝔞) ≃* Γ₀(𝔫, x𝔞)`.
-/

public section

noncomputable section

open groupCohomology MulAction
open FractionalIdeal
open scoped Pointwise nonZeroDivisors

namespace TauCeti

universe u v w z

namespace Gamma0Component

variable {A K : Type u} [CommRing A] [Field K] [Algebra A K] [IsDomain A] [IsFractionRing A K]

/-- The multiplicative equivalence `Γ₀(𝔫, 𝔞) ≃* Γ₀(𝔫, x𝔞)` induced by conjugation by
`diag(1, x)`. -/
private noncomputable def conjDiagEquiv (𝔫 : Ideal A) (𝔞 : FractionalIdeal A⁰ K) (x : Kˣ) :
    Gamma0Component 𝔫 𝔞 ≃* Gamma0Component 𝔫 (spanSingleton A⁰ (x : K) * 𝔞) where
  toFun h :=
    ⟨MulAut.conj (Matrix.GeneralLinearGroup.diagonal ![1, x]) (h : GL (Fin 2) K), by
      have hmem : MulAut.conj (Matrix.GeneralLinearGroup.diagonal ![1, x]) (h : GL (Fin 2) K) ∈
          (Gamma0Component 𝔫 𝔞).map
            (MulAut.conj (Matrix.GeneralLinearGroup.diagonal ![1, x])).toMonoidHom :=
        ⟨h, h.property, rfl⟩
      rwa [map_conj_diagGL (𝔫 := 𝔫) (𝔞 := 𝔞) x] at hmem⟩
  invFun h' :=
    ⟨MulAut.conj (Matrix.GeneralLinearGroup.diagonal ![1, x])⁻¹ (h' : GL (Fin 2) K), by
      have hmem : (h' : GL (Fin 2) K) ∈
          (Gamma0Component 𝔫 𝔞).map
            (MulAut.conj (Matrix.GeneralLinearGroup.diagonal ![1, x])).toMonoidHom := by
        rw [map_conj_diagGL (𝔫 := 𝔫) (𝔞 := 𝔞) x]
        exact h'.property
      obtain ⟨h, hh, hconj⟩ := Subgroup.mem_map.mp hmem
      have hinv : MulAut.conj (Matrix.GeneralLinearGroup.diagonal ![1, x])⁻¹
          ((MulEquiv.toMonoidHom
            (MulAut.conj (Matrix.GeneralLinearGroup.diagonal ![1, x]))) h) = h := by
        rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MulAut.conj_apply]
        group
      rw [← hconj, hinv]
      exact hh⟩
  map_mul' h₁ h₂ := by
    ext
    simp
  left_inv h := by
    apply Subtype.ext
    simp [MulAut.conj_apply]
    group
  right_inv h' := by
    apply Subtype.ext
    simp [MulAut.conj_apply]
    group

private lemma conjDiagEquiv_apply_coe (𝔫 : Ideal A) (𝔞 : FractionalIdeal A⁰ K) (x : Kˣ)
    (h : Gamma0Component 𝔫 𝔞) :
    (conjDiagEquiv 𝔫 𝔞 x h : GL (Fin 2) K) =
      MulAut.conj (Matrix.GeneralLinearGroup.diagonal ![1, x]) (h : GL (Fin 2) K) :=
  rfl

/-- Transport a character of `Γ₀(𝔫, 𝔞)` to `Γ₀(𝔫, x𝔞)` along `conjDiagEquiv`. -/
noncomputable def diagChar (𝔫 : Ideal A) (𝔞 : FractionalIdeal A⁰ K) (x : Kˣ)
    (R : Type w) (M : Type z) [Semiring R] [AddCommMonoid M] [Module R M]
    (φ : Additive (Gamma0Component 𝔫 𝔞) →+ M) :
    Additive (Gamma0Component 𝔫 (spanSingleton A⁰ (x : K) * 𝔞)) →+ M :=
  let e := conjDiagEquiv 𝔫 𝔞 x
  φ.comp
    { toFun := fun h' => Additive.ofMul (e.symm (Additive.toMul h'))
      map_zero' := by simp
      map_add' := by
        intro h₁ h₂
        change Additive.ofMul (e.symm (Additive.toMul h₁ * Additive.toMul h₂)) =
          Additive.ofMul (e.symm (Additive.toMul h₁)) + Additive.ofMul (e.symm (Additive.toMul h₂))
        rw [map_mul]
        rfl }

/-- The inverse transport of characters along `conjDiagEquiv`. -/
private noncomputable def diagCharInv (𝔫 : Ideal A) (𝔞 : FractionalIdeal A⁰ K) (x : Kˣ)
    (R : Type w) (M : Type z) [Semiring R] [AddCommMonoid M] [Module R M]
    (ψ : Additive (Gamma0Component 𝔫 (spanSingleton A⁰ (x : K) * 𝔞)) →+ M) :
    Additive (Gamma0Component 𝔫 𝔞) →+ M :=
  let e := conjDiagEquiv 𝔫 𝔞 x
  ψ.comp
    { toFun := fun h => Additive.ofMul (e (Additive.toMul h))
      map_zero' := by simp
      map_add' := by
        intro h₁ h₂
        change Additive.ofMul (e (Additive.toMul h₁ * Additive.toMul h₂)) =
          Additive.ofMul (e (Additive.toMul h₁)) + Additive.ofMul (e (Additive.toMul h₂))
        rw [map_mul]
        rfl }

private lemma diagChar_apply (𝔫 : Ideal A) (𝔞 : FractionalIdeal A⁰ K) (x : Kˣ)
    (R : Type w) (M : Type z) [Semiring R] [AddCommMonoid M] [Module R M]
    (φ : Additive (Gamma0Component 𝔫 𝔞) →+ M)
    (h' : Gamma0Component 𝔫 (spanSingleton A⁰ (x : K) * 𝔞)) :
    diagChar 𝔫 𝔞 x R M φ (Additive.ofMul h') =
      φ (Additive.ofMul ((conjDiagEquiv 𝔫 𝔞 x).symm h')) := by
  simp [diagChar]

private lemma diagCharInv_apply (𝔫 : Ideal A) (𝔞 : FractionalIdeal A⁰ K) (x : Kˣ)
    (R : Type w) (M : Type z) [Semiring R] [AddCommMonoid M] [Module R M]
    (ψ : Additive (Gamma0Component 𝔫 (spanSingleton A⁰ (x : K) * 𝔞)) →+ M)
    (h : Gamma0Component 𝔫 𝔞) :
    diagCharInv 𝔫 𝔞 x R M ψ (Additive.ofMul h) =
      ψ (Additive.ofMul (conjDiagEquiv 𝔫 𝔞 x h)) := by
  simp [diagCharInv]

private lemma diagCharInv_diagChar (𝔫 : Ideal A) (𝔞 : FractionalIdeal A⁰ K) (x : Kˣ)
    (R : Type w) (M : Type z) [Semiring R] [AddCommMonoid M] [Module R M]
    (φ : Additive (Gamma0Component 𝔫 𝔞) →+ M) :
    diagCharInv 𝔫 𝔞 x R M (diagChar 𝔫 𝔞 x R M φ) = φ := by
  ext h
  simp [diagCharInv, diagChar]

private lemma diagChar_diagCharInv (𝔫 : Ideal A) (𝔞 : FractionalIdeal A⁰ K) (x : Kˣ)
    (R : Type w) (M : Type z) [Semiring R] [AddCommMonoid M] [Module R M]
    (ψ : Additive (Gamma0Component 𝔫 (spanSingleton A⁰ (x : K) * 𝔞)) →+ M) :
    diagChar 𝔫 𝔞 x R M (diagCharInv 𝔫 𝔞 x R M ψ) = ψ := by
  ext h'
  simp [diagCharInv, diagChar]

/-- A character of `Γ₀(𝔫, 𝔞)` is cuspidal exactly when its `diag(1, x)` transport to
`Γ₀(𝔫, x𝔞)` is cuspidal. -/
private theorem mem_cuspidalHom_diag_iff (𝔫 : Ideal A) (𝔞 : FractionalIdeal A⁰ K) (x : Kˣ)
    (R : Type w) (M : Type z) [Semiring R] [AddCommMonoid M] [Module R M]
    (φ : Additive (Gamma0Component 𝔫 𝔞) →+ M) :
    diagChar 𝔫 𝔞 x R M φ ∈
        Bianchi.cuspidalHom K (Gamma0Component 𝔫 (spanSingleton A⁰ (x : K) * 𝔞)) R M ↔
      φ ∈ Bianchi.cuspidalHom K (Gamma0Component 𝔫 𝔞) R M := by
  set d : GL (Fin 2) K := Matrix.GeneralLinearGroup.diagonal ![1, x]
  set e := conjDiagEquiv 𝔫 𝔞 x
  constructor
  · intro hφ
    rw [Bianchi.mem_cuspidalHom_iff] at hφ
    rw [Bianchi.mem_cuspidalHom_iff]
    intro c γ hγ
    have hγ' : (γ : GL (Fin 2) K) • c = c := by
      rw [mem_stabilizer_iff] at hγ
      exact hγ
    have hmem : (e γ : GL (Fin 2) K) • (d • c) = d • c := by
      rw [conjDiagEquiv_apply_coe]
      change ((MulAut.conj d) (γ : GL (Fin 2) K)) • (d • c) = d • c
      rw [MulAut.conj_apply, mul_smul, mul_smul, inv_smul_smul, hγ']
    have hzero := hφ (d • c) (e γ) (by
      rw [mem_stabilizer_iff]
      exact hmem)
    rw [diagChar_apply] at hzero
    simpa [e] using hzero
  · intro hφ
    rw [Bianchi.mem_cuspidalHom_iff] at hφ
    rw [Bianchi.mem_cuspidalHom_iff]
    intro c h' hh'
    have hh : (h' : GL (Fin 2) K) • c = c := by
      rw [mem_stabilizer_iff] at hh'
      exact hh'
    set γ : Gamma0Component 𝔫 𝔞 := e.symm h'
    have he : (h' : GL (Fin 2) K) = MulAut.conj d (γ : GL (Fin 2) K) := by
      have := conjDiagEquiv_apply_coe 𝔫 𝔞 x (e.symm h')
      simpa [γ, e, d] using this
    have hfix : (γ : GL (Fin 2) K) • (d⁻¹ • c) = d⁻¹ • c := by
      have hconj : d • ((γ : GL (Fin 2) K) • (d⁻¹ • c)) = c := by
        have hh'' : ((MulAut.conj d) (γ : GL (Fin 2) K)) • c = c := by
          simpa [he] using hh
        simpa [MulAut.conj_apply, mul_smul] using hh''
      have := congrArg (fun z => d⁻¹ • z) hconj
      simpa [mul_smul, inv_smul_smul] using this
    have hzero := hφ (d⁻¹ • c) γ (by
      rw [mem_stabilizer_iff]
      exact hfix)
    rw [diagChar_apply]
    simpa [γ] using hzero

/-- **Cuspidal characters under the diagonal component conjugation.** Conjugation by `diag(1, x)`
gives an `R`-linear equivalence between the cuspidal characters of `Γ₀(𝔫, 𝔞)` and those of
`Γ₀(𝔫, x𝔞)`. -/
noncomputable def cuspidalHomConjDiag (𝔫 : Ideal A) (𝔞 : FractionalIdeal A⁰ K) (x : Kˣ)
    (R : Type w) (M : Type z) [Semiring R] [AddCommMonoid M] [Module R M] :
    Bianchi.cuspidalHom K (Gamma0Component 𝔫 𝔞) R M ≃ₗ[R]
      Bianchi.cuspidalHom K (Gamma0Component 𝔫 (spanSingleton A⁰ (x : K) * 𝔞)) R M :=
  let f : Bianchi.cuspidalHom K (Gamma0Component 𝔫 𝔞) R M →ₗ[R]
      Bianchi.cuspidalHom K (Gamma0Component 𝔫 (spanSingleton A⁰ (x : K) * 𝔞)) R M :=
    { toFun := fun φ =>
        ⟨diagChar 𝔫 𝔞 x R M φ.val,
          (mem_cuspidalHom_diag_iff 𝔫 𝔞 x R M φ.val).2 φ.property⟩
      map_add' := by
        intro φ ψ
        ext h
        simp [diagChar]
      map_smul' := by
        intro r φ
        ext h
        simp [diagChar] }
  let gInv : Bianchi.cuspidalHom K (Gamma0Component 𝔫 (spanSingleton A⁰ (x : K) * 𝔞)) R M →ₗ[R]
      Bianchi.cuspidalHom K (Gamma0Component 𝔫 𝔞) R M :=
    { toFun := fun ψ =>
        ⟨diagCharInv 𝔫 𝔞 x R M ψ.val, by
          have hmem : diagChar 𝔫 𝔞 x R M (diagCharInv 𝔫 𝔞 x R M ψ.val) = ψ.val :=
            diagChar_diagCharInv 𝔫 𝔞 x R M ψ.val
          exact (mem_cuspidalHom_diag_iff 𝔫 𝔞 x R M (diagCharInv 𝔫 𝔞 x R M ψ.val)).1 (by
            rw [hmem]
            exact ψ.property)⟩
      map_add' := by
        intro φ ψ
        ext h
        simp [diagCharInv]
      map_smul' := by
        intro r φ
        ext h
        simp [diagCharInv] }
  LinearEquiv.ofLinearMap f gInv
    (by
      ext ψ h
      change diagChar 𝔫 𝔞 x R M (diagCharInv 𝔫 𝔞 x R M ψ.val) (Additive.ofMul h) =
        ψ.val (Additive.ofMul h)
      rw [diagChar_diagCharInv])
    (by
      ext φ h
      change diagCharInv 𝔫 𝔞 x R M (diagChar 𝔫 𝔞 x R M φ.val) (Additive.ofMul h) =
        φ.val (Additive.ofMul h)
      rw [diagCharInv_diagChar])

/-- The equivalence acts by transporting characters along `conjDiagEquiv`. -/
@[simp]
theorem cuspidalHomConjDiag_apply (𝔫 : Ideal A) (𝔞 : FractionalIdeal A⁰ K) (x : Kˣ)
    (R : Type w) (M : Type z) [Semiring R] [AddCommMonoid M] [Module R M]
    (φ : Bianchi.cuspidalHom K (Gamma0Component 𝔫 𝔞) R M) :
    (cuspidalHomConjDiag 𝔫 𝔞 x R M φ).val = diagChar 𝔫 𝔞 x R M φ.val :=
  by simp [cuspidalHomConjDiag]

/-- **Cuspidal cohomology under the diagonal component conjugation.** For trivial coefficients
`A`, conjugation by `diag(1, x)` gives a `k`-linear equivalence between the cuspidal cohomology of
`Γ₀(𝔫, 𝔞)` and that of `Γ₀(𝔫, x𝔞)`. -/
noncomputable def cuspidalH1ConjDiag (x : Kˣ) (k : Type u) [CommRing k]
    (V : Rep k (Gamma0Component 𝔫 𝔞)) [V.IsTrivial] :
    Bianchi.cuspidalH1 K V ≃ₗ[k]
      Bianchi.cuspidalH1 K
        (Rep.trivial k (Gamma0Component 𝔫 (spanSingleton A⁰ (x : K) * 𝔞)) V) :=
  (Bianchi.cuspidalH1Equiv K V).trans <|
    (cuspidalHomConjDiag 𝔫 𝔞 x k V).trans <|
      (Bianchi.cuspidalH1Equiv K
        (Rep.trivial k (Gamma0Component 𝔫 (spanSingleton A⁰ (x : K) * 𝔞)) V)).symm

end Gamma0Component

end TauCeti

end

end
