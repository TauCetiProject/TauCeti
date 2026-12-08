/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.LinearAlgebra.LinearPMap.DomainPow
public import TauCeti.LinearAlgebra.LinearPMap.Conj

/-!
# Intertwining and conjugation of natural iterated domains

A map preserving the original domains and intertwining the original actions
preserves every natural iterated domain and their intersection. The map need
not be linear or continuous. The infinite natural domain is invariant under
the original action, and linear conjugation transports both finite and
infinite domains exactly. The original partial maps and domains are retained.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Sections 1.1 and 1.2.
-/

public section

namespace LinearPMap

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]

/-- A domain-preserving intertwiner maps every natural iterated domain into the target domain. -/
theorem map_mem_domainPow_of_intertwines (A : E →ₗ.[R] E) (B : F →ₗ.[R] F) (T : E → F)
    (hD : ∀ x (_hx : x ∈ A.domain), T x ∈ B.domain)
    (hT : ∀ x (hx : x ∈ A.domain), B ⟨T x, hD x hx⟩ = T (A ⟨x, hx⟩))
    {n : ℕ} {x : E} (hx : x ∈ A.domainPow n) : T x ∈ B.domainPow n := by
  induction n generalizing x with
  | zero => rw [domainPow_zero]; exact Submodule.mem_top
  | succ n ih =>
    obtain ⟨hxd, hAx⟩ := mem_domainPow_succ.mp hx
    refine mem_domainPow_succ.mpr ⟨hD x hxd, ?_⟩
    rw [hT x hxd]
    exact ih hAx

/-- A domain-preserving intertwiner maps the intersection of all natural iterated domains. -/
theorem map_mem_iInf_domainPow_of_intertwines (A : E →ₗ.[R] E) (B : F →ₗ.[R] F) (T : E → F)
    (hD : ∀ x (_hx : x ∈ A.domain), T x ∈ B.domain)
    (hT : ∀ x (hx : x ∈ A.domain), B ⟨T x, hD x hx⟩ = T (A ⟨x, hx⟩))
    {x : E} (hx : x ∈ ⨅ n : ℕ, A.domainPow n) : T x ∈ ⨅ n : ℕ, B.domainPow n :=
  (Submodule.mem_iInf _).mpr fun n =>
    map_mem_domainPow_of_intertwines A B T hD hT ((Submodule.mem_iInf _).mp hx n)

/-- The original action preserves the intersection of all natural iterated domains. -/
theorem apply_mem_iInf_domainPow (A : E →ₗ.[R] E) {x : E}
    (hx : x ∈ ⨅ n : ℕ, A.domainPow n) :
    A ⟨x, by simpa only [domainPow_one] using (iInf_le (fun n : ℕ => A.domainPow n) 1 hx)⟩ ∈
      ⨅ n : ℕ, A.domainPow n := by
  refine (Submodule.mem_iInf _).mpr fun n => ?_
  exact (mem_domainPow_succ.mp ((Submodule.mem_iInf _).mp hx (n + 1))).choose_spec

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
  apply le_antisymm
  · intro y hy
    have hback : e.symm y ∈ ⨅ n : ℕ, ((A.conj e).conj e.symm).domainPow n :=
      map_mem_iInf_domainPow_of_intertwines (A.conj e) _ e.symm
        (fun x hx => map_mem_conj_domain (e := e.symm) ⟨x, hx⟩)
        (fun x hx => conj_apply_map (e := e.symm) ⟨x, hx⟩) hy
    have hx : e.symm y ∈ ⨅ n : ℕ, A.domainPow n := by
      simpa only [conj_conj_symm] using hback
    exact ⟨e.symm y, hx, e.apply_symm_apply y⟩
  · rintro y ⟨x, hx, rfl⟩
    exact map_mem_iInf_domainPow_of_intertwines A _ e
      (fun x hx => map_mem_conj_domain (e := e) ⟨x, hx⟩)
      (fun x hx => conj_apply_map (e := e) ⟨x, hx⟩) hx

end LinearPMap
