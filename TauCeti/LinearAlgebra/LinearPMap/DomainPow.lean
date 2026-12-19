/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.LinearPMap.Restrict

/-!
# Domains of the iterates of a partially defined linear map

A partially defined linear map `A : E →ₗ.[R] E` cannot in general be composed with itself:
`LinearPMap.comp` asks for `A x ∈ D(A)` at every `x ∈ D(A)`, which is exactly what fails for an
unbounded operator. What always makes sense is the *domain* of the `n`-th iterate,

`D(A⁰) = E`,  `D(Aⁿ⁺¹) = {x ∈ D(A) | A x ∈ D(Aⁿ)}`,

the largest submodule on which `A` may be applied `n` times in succession. This file defines it
and develops its elementary structure: it shrinks as `n` grows, `D(A¹)` is `D(A)`, and `A` maps
`D(Aⁿ⁺¹)` into `D(Aⁿ)`.

The intended consumer is the theory of strongly continuous semigroups, where `D(Aⁿ)` for the
infinitesimal generator `A` is the space of vectors whose orbit is `n` times continuously
differentiable, and where the density of every `D(Aⁿ)` is the standard regularisation statement.

## Main declarations

* `LinearPMap.domainPow`: the submodule `D(Aⁿ)`, written `A.domainPow n`.
* `LinearPMap.mem_domainPow_succ`: the recursive membership criterion defining it.
* `LinearPMap.domainPow_antitone`: `D(Aⁿ)` decreases with `n`.
* `LinearPMap.apply_mem_domainPow`: `A` maps `D(Aⁿ⁺¹)` into `D(Aⁿ)`.
* `LinearPMap.map_mem_domainPow_of_intertwines`: transport along arbitrary intertwiners.
* `LinearPMap.isInvariant_iInf_domainPow`: invariance of the intersection of all iterated domains.
-/

public section

namespace LinearPMap

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- The domain `D(Aⁿ)` of the `n`-th iterate of a partially defined linear map `A`: the
submodule of vectors to which `A` may be applied `n` times in succession. -/
def domainPow (A : E →ₗ.[R] E) : ℕ → Submodule R E
  | 0 => ⊤
  | n + 1 => Submodule.map A.domain.subtype ((domainPow A n).comap A.toFun)

@[simp]
theorem domainPow_zero (A : E →ₗ.[R] E) : domainPow A 0 = ⊤ := (rfl)

theorem domainPow_succ (A : E →ₗ.[R] E) (n : ℕ) :
    domainPow A (n + 1) = Submodule.map A.domain.subtype ((domainPow A n).comap A.toFun) :=
  (rfl)

/-- Membership in `D(Aⁿ⁺¹)`: a vector of `D(A)` whose image under `A` lies in `D(Aⁿ)`. -/
@[simp]
theorem mem_domainPow_succ {A : E →ₗ.[R] E} {n : ℕ} {x : E} :
    x ∈ domainPow A (n + 1) ↔ ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ ∈ domainPow A n := by
  rw [domainPow_succ]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, hy⟩
  · rintro ⟨hx, hAx⟩
    exact ⟨⟨x, hx⟩, hAx, rfl⟩

@[simp]
theorem domainPow_one (A : E →ₗ.[R] E) : domainPow A 1 = A.domain := by
  ext x
  simp [mem_domainPow_succ]

theorem domainPow_succ_le (A : E →ₗ.[R] E) (n : ℕ) : domainPow A (n + 1) ≤ domainPow A n := by
  induction n with
  | zero => rw [domainPow_zero]; exact le_top
  | succ n ih =>
      intro x hx
      obtain ⟨hxd, hAx⟩ := mem_domainPow_succ.mp hx
      exact mem_domainPow_succ.mpr ⟨hxd, ih hAx⟩

/-- The iterated domains `D(Aⁿ)` decrease as the iteration count increases. -/
theorem domainPow_antitone (A : E →ₗ.[R] E) : Antitone (domainPow A) :=
  antitone_nat_of_succ_le (domainPow_succ_le A)

theorem domainPow_succ_le_domain (A : E →ₗ.[R] E) (n : ℕ) : domainPow A (n + 1) ≤ A.domain := by
  rw [← domainPow_one A]
  exact domainPow_antitone A (Nat.succ_le_succ (Nat.zero_le n))

/-- `A` maps `D(Aⁿ⁺¹)` into `D(Aⁿ)`. -/
theorem apply_mem_domainPow {A : E →ₗ.[R] E} {n : ℕ} {x : E} (hx : x ∈ domainPow A (n + 1)) :
    A ⟨x, domainPow_succ_le_domain A n hx⟩ ∈ domainPow A n :=
  (mem_domainPow_succ.mp hx).choose_spec

variable {S F : Type*} [Ring S] [AddCommGroup F] [Module S F]

/-- A domain-preserving intertwiner maps each natural iterated domain
into the corresponding target iterated domain. -/
theorem map_mem_domainPow_of_intertwines (A : E →ₗ.[R] E) (B : F →ₗ.[S] F) (T : E → F)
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
theorem map_mem_iInf_domainPow_of_intertwines (A : E →ₗ.[R] E) (B : F →ₗ.[S] F) (T : E → F)
    (hD : ∀ x (_hx : x ∈ A.domain), T x ∈ B.domain)
    (hT : ∀ x (hx : x ∈ A.domain), B ⟨T x, hD x hx⟩ = T (A ⟨x, hx⟩))
    {x : E} (hx : x ∈ ⨅ n : ℕ, A.domainPow n) : T x ∈ ⨅ n : ℕ, B.domainPow n :=
  (Submodule.mem_iInf _).mpr fun n =>
    map_mem_domainPow_of_intertwines A B T hD hT ((Submodule.mem_iInf _).mp hx n)

/-- The intersection of all natural iterated domains is invariant under `A`. -/
theorem isInvariant_iInf_domainPow (A : E →ₗ.[R] E) :
    A.IsInvariant (⨅ n : ℕ, A.domainPow n) := by
  rw [isInvariant_iff]
  intro x hx
  exact (Submodule.mem_iInf _).mpr fun n =>
    apply_mem_domainPow (A := A) ((Submodule.mem_iInf _).mp hx (n + 1))

/-- A submodule contained in `D(A)` and invariant under `A` lies in every iterated domain. -/
theorem le_domainPow_of_isInvariant {A : E →ₗ.[R] E} {U : Submodule R E} (hUD : U ≤ A.domain)
    (hU : A.IsInvariant U) (n : ℕ) : U ≤ A.domainPow n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    intro x hx
    exact mem_domainPow_succ.mpr ⟨hUD hx, ih (isInvariant_iff.mp hU ⟨x, hUD hx⟩ hx)⟩

/-- A submodule contained in `D(A)` and invariant under `A` lies in `⋂ₙ D(Aⁿ)`. -/
theorem le_iInf_domainPow_of_isInvariant {A : E →ₗ.[R] E} {U : Submodule R E}
    (hUD : U ≤ A.domain) (hU : A.IsInvariant U) : U ≤ ⨅ n : ℕ, A.domainPow n :=
  le_iInf fun n ↦ le_domainPow_of_isInvariant hUD hU n

end LinearPMap

end
