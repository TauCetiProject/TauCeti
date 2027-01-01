/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import TauCeti.NumberTheory.Bianchi.Cohomology.Cuspidal

/-!
# Conjugation invariance of cuspidal characters

For a subgroup `Γ ≤ GL₂(K)`, an additive character `φ : Γ → A` is cuspidal when it vanishes on
the stabilizer of every cusp in `ℙ¹(K)`. Conjugating `Γ` by `g ∈ GL₂(K)` transports cuspidal
characters linearly: `φ ↦ (h ↦ φ (g⁻¹ h g))` gives an equivalence between the cuspidal characters
of `Γ` and those of `g Γ g⁻¹`, because `g` permutes `ℙ¹(K)` and preserves cusp stabilizers.

## Main results

* `TauCeti.Bianchi.conjChar`: the transported additive character.
* `TauCeti.Bianchi.mem_cuspidalHom_conj_iff`: a character is cuspidal after conjugation exactly
  when it is cuspidal before conjugation.
* `TauCeti.Bianchi.cuspidalHomConj`: the resulting `R`-linear equivalence of cuspidal character
  modules.
-/

public section

noncomputable section

open groupCohomology MulAction
open scoped Pointwise

namespace TauCeti.Bianchi

universe u v w

variable (K : Type u) [Field K]
variable (Γ : Subgroup (GL (Fin 2) K)) (R : Type v) (A : Type w) [Semiring R]
  [AddCommMonoid A] [Module R A]

/-- Transport an additive character of `Γ` to `g Γ g⁻¹` by precomposition with the conjugation
equivalence. -/
noncomputable def conjChar (K : Type u) [Field K] (Γ : Subgroup (GL (Fin 2) K))
    (R : Type v) (A : Type w) [Semiring R] [AddCommMonoid A] [Module R A]
    (g : GL (Fin 2) K) (φ : Additive Γ →+ A) :
    Additive ((MulAut.conj g • Γ : Subgroup (GL (Fin 2) K))) →+ A :=
  let e := Subgroup.equivSMul (MulAut.conj g) Γ
  φ.comp
    { toFun := fun h => Additive.ofMul (e.symm (Additive.toMul h))
      map_zero' := by simp
      map_add' := by
        intro h₁ h₂
        change Additive.ofMul (e.symm (Additive.toMul h₁ * Additive.toMul h₂)) =
          Additive.ofMul (e.symm (Additive.toMul h₁)) + Additive.ofMul (e.symm (Additive.toMul h₂))
        rw [map_mul]
        rfl }

/-- `conjChar g φ` evaluated at `ofMul h` is `φ` evaluated at the inverse conjugation of `h`. -/
@[simp]
theorem conjChar_apply (g : GL (Fin 2) K) (φ : Additive Γ →+ A)
    (h : (MulAut.conj g • Γ : Subgroup (GL (Fin 2) K))) :
    conjChar K Γ R A g φ (Additive.ofMul h) =
      φ (Additive.ofMul ((Subgroup.equivSMul (MulAut.conj g) Γ).symm h)) :=
  by simp [conjChar]

/-- The inverse transport of characters along the conjugation equivalence. -/
private noncomputable def conjCharInv (K : Type u) [Field K]
    (Γ : Subgroup (GL (Fin 2) K)) (R : Type v) (A : Type w) [Semiring R]
    [AddCommMonoid A] [Module R A] (g : GL (Fin 2) K)
    (ψ : Additive ((MulAut.conj g • Γ : Subgroup (GL (Fin 2) K))) →+ A) :
    Additive Γ →+ A :=
  let e := Subgroup.equivSMul (MulAut.conj g) Γ
  ψ.comp
    { toFun := fun x => Additive.ofMul (e (Additive.toMul x))
      map_zero' := by simp
      map_add' := by
        intro x y
        change Additive.ofMul (e (Additive.toMul x * Additive.toMul y)) =
          Additive.ofMul (e (Additive.toMul x)) + Additive.ofMul (e (Additive.toMul y))
        rw [map_mul]
        rfl }

private lemma conjCharInv_conjChar (K : Type u) [Field K]
    (Γ : Subgroup (GL (Fin 2) K)) (R : Type v) (A : Type w) [Semiring R]
    [AddCommMonoid A] [Module R A] (g : GL (Fin 2) K) (φ : Additive Γ →+ A) :
    conjCharInv K Γ R A g (conjChar K Γ R A g φ) = φ := by
  ext x
  simp [conjCharInv, conjChar]

private lemma conjChar_conjCharInv (K : Type u) [Field K]
    (Γ : Subgroup (GL (Fin 2) K)) (R : Type v) (A : Type w) [Semiring R]
    [AddCommMonoid A] [Module R A] (g : GL (Fin 2) K)
    (ψ : Additive ((MulAut.conj g • Γ : Subgroup (GL (Fin 2) K))) →+ A) :
    conjChar K Γ R A g (conjCharInv K Γ R A g ψ) = ψ := by
  ext h
  simp [conjCharInv, conjChar]

/-- **Conjugation preserves cuspidal characters.** A character of `Γ` is cuspidal exactly when
its conjugation transport to `g Γ g⁻¹` is cuspidal. -/
theorem mem_cuspidalHom_conj_iff (g : GL (Fin 2) K) (φ : Additive Γ →+ A) :
    conjChar K Γ R A g φ ∈
        cuspidalHom K (MulAut.conj g • Γ) R A ↔
      φ ∈ cuspidalHom K Γ R A := by
  set e := Subgroup.equivSMul (MulAut.conj g) Γ
  constructor
  · intro hφ
    rw [mem_cuspidalHom_iff] at hφ
    rw [mem_cuspidalHom_iff]
    intro c γ hγ
    have hγ' : (γ : GL (Fin 2) K) • c = c := by
      rw [mem_stabilizer_iff] at hγ
      exact hγ
    have hmem : (e γ : GL (Fin 2) K) • (g • c) = g • c := by
      rw [Subgroup.equivSMul_apply_coe, MulAut.smul_def, MulAut.conj_apply]
      rw [mul_smul, mul_smul, inv_smul_smul, hγ']
    have hzero := hφ (g • c) (e γ) (by
      rw [mem_stabilizer_iff]
      exact hmem)
    rw [conjChar_apply, e.symm_apply_apply] at hzero
    exact hzero
  · intro hφ
    rw [mem_cuspidalHom_iff] at hφ
    rw [mem_cuspidalHom_iff]
    intro c h hh
    rw [conjChar_apply]
    set γ : Γ := e.symm h
    have hfix : (γ : GL (Fin 2) K) • (g⁻¹ • c) = g⁻¹ • c := by
      have hh' : (h : GL (Fin 2) K) • c = c := by
        rw [mem_stabilizer_iff] at hh
        exact hh
      have he : (h : GL (Fin 2) K) = MulAut.conj g (γ : GL (Fin 2) K) := by
        have h1 : (e γ : GL (Fin 2) K) = (h : GL (Fin 2) K) := by
          rw [show e γ = h from e.apply_symm_apply h]
        have h2 : (e γ : GL (Fin 2) K) = MulAut.conj g (γ : GL (Fin 2) K) := by
          simp [e, Subgroup.equivSMul_apply_coe, MulAut.smul_def]
        exact h1.symm.trans h2
      have hconj : g • ((γ : GL (Fin 2) K) • (g⁻¹ • c)) = c := by
        have hh'' : ((MulAut.conj g) (γ : GL (Fin 2) K)) • c = c := by
          simpa [he] using hh'
        simpa [MulAut.conj_apply, mul_smul] using hh''
      have := congrArg (fun z => g⁻¹ • z) hconj
      simpa [mul_smul, inv_smul_smul] using this
    have hzero := hφ (g⁻¹ • c) γ (by
      rw [mem_stabilizer_iff]
      exact hfix)
    simpa [γ] using hzero

/-- **Conjugation gives a linear equivalence of cuspidal character modules.** -/
noncomputable def cuspidalHomConj (K : Type u) [Field K]
    (Γ : Subgroup (GL (Fin 2) K)) (R : Type v) (A : Type w) [Semiring R]
    [AddCommMonoid A] [Module R A] (g : GL (Fin 2) K) :
    cuspidalHom K Γ R A ≃ₗ[R] cuspidalHom K (MulAut.conj g • Γ) R A :=
  let f : cuspidalHom K Γ R A →ₗ[R] cuspidalHom K (MulAut.conj g • Γ) R A :=
    { toFun := fun φ =>
        ⟨conjChar K Γ R A g φ.val, (mem_cuspidalHom_conj_iff K Γ R A g φ.val).2 φ.property⟩
      map_add' := by
        intro φ ψ
        ext h
        simp [conjChar]
      map_smul' := by
        intro r φ
        ext h
        simp [conjChar] }
  let gInv : cuspidalHom K (MulAut.conj g • Γ) R A →ₗ[R] cuspidalHom K Γ R A :=
    { toFun := fun ψ =>
        ⟨conjCharInv K Γ R A g ψ.val, by
          have hmem : conjChar K Γ R A g (conjCharInv K Γ R A g ψ.val) = ψ.val :=
            conjChar_conjCharInv K Γ R A g ψ.val
          exact (mem_cuspidalHom_conj_iff K Γ R A g (conjCharInv K Γ R A g ψ.val)).1 (by
            rw [hmem]
            exact ψ.property)⟩
      map_add' := by
        intro φ ψ
        ext h
        simp [conjCharInv]
      map_smul' := by
        intro r φ
        ext h
        simp [conjCharInv] }
  LinearEquiv.ofLinearMap f gInv
    (by
      ext ψ
      simp [f, gInv, conjChar_conjCharInv K Γ R A])
    (by
      ext φ
      simp [f, gInv, conjCharInv_conjChar K Γ R A])

/-- The linear equivalence `cuspidalHomConj` acts on a character by `conjChar`. -/
@[simp]
theorem cuspidalHomConj_apply (g : GL (Fin 2) K) (φ : cuspidalHom K Γ R A) :
    (cuspidalHomConj K Γ R A g φ).val = conjChar K Γ R A g φ.val :=
  by simp [cuspidalHomConj]

/-- Conjugation preserves the `R`-rank of the cuspidal character module. -/
theorem finrank_cuspidalHom_conj (g : GL (Fin 2) K) :
    Module.finrank R (cuspidalHom K (MulAut.conj g • Γ) R A) =
      Module.finrank R (cuspidalHom K Γ R A) :=
  (cuspidalHomConj K Γ R A g).finrank_eq.symm

end TauCeti.Bianchi

end

end
