/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.LinearAlgebra.LinearPMap.DomainPow
public import TauCeti.LinearAlgebra.LinearPMap.Conj

/-!
# Conjugation of natural iterated domains

Linear conjugation transports finite and infinite natural iterated domains.
The infinite equality is derived from the finite equalities and intersection
transport through an injective linear map. Membership is expressed through
the inverse equivalence. Arbitrary-function transport and invariant-domain
criteria are in `TauCeti.LinearAlgebra.LinearPMap.DomainPow`.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Sections 1.1 and 1.2.
-/

public section

namespace LinearPMap

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]

/-- Linear conjugation transports each finite natural iterated domain exactly. -/
theorem domainPow_conj (A : E →ₗ.[R] E) (e : E ≃ₗ[R] F) (n : ℕ) :
    (A.conj e).domainPow n = (A.domainPow n).map e.toLinearMap := by
  apply le_antisymm
  · intro y hy
    have hback : e.symm y ∈ ((A.conj e).conj e.symm).domainPow n :=
      map_mem_domainPow_of_intertwines (A.conj e) _ e.symm
        (fun x hx => map_mem_conj_domain (e := e.symm) ⟨x, hx⟩)
        (fun x hx => conj_apply_map (e := e.symm) ⟨x, hx⟩) hy
    have hx : e.symm y ∈ A.domainPow n := by
      simpa only [conj_conj_symm] using hback
    exact ⟨e.symm y, hx, e.apply_symm_apply y⟩
  · rintro y ⟨x, hx, rfl⟩
    exact map_mem_domainPow_of_intertwines A _ e
      (fun x hx => map_mem_conj_domain (e := e) ⟨x, hx⟩)
      (fun x hx => conj_apply_map (e := e) ⟨x, hx⟩) hx

/-- Linear conjugation transports the infinite natural domain exactly. -/
theorem iInf_domainPow_conj (A : E →ₗ.[R] E) (e : E ≃ₗ[R] F) :
    (⨅ n : ℕ, (A.conj e).domainPow n) =
      (⨅ n : ℕ, A.domainPow n).map e.toLinearMap := by
  simp_rw [domainPow_conj]
  exact (Submodule.map_iInf e.toLinearMap e.injective).symm

variable {A : E →ₗ.[R] E} {e : E ≃ₗ[R] F}

/-- Membership in a conjugate's finite iterated domain is membership of its inverse image. -/
@[simp] theorem mem_domainPow_conj_iff {n : ℕ} {x : F} :
    x ∈ (A.conj e).domainPow n ↔ e.symm x ∈ A.domainPow n := by
  rw [domainPow_conj, Submodule.mem_map_equiv]

/-- Membership in a conjugate's infinite natural domain is membership of its inverse image. -/
@[simp↓] theorem mem_iInf_domainPow_conj_iff {x : F} :
    x ∈ (⨅ n : ℕ, (A.conj e).domainPow n) ↔
      e.symm x ∈ (⨅ n : ℕ, A.domainPow n) := by
  simp only [Submodule.mem_iInf, mem_domainPow_conj_iff]

end LinearPMap
