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

The iterate action `Aⁿ : D(Aⁿ) →ₗ E` records the actual value on its natural domain.
Its two recursion identities and domain-extension criterion relate successive iterates.

## Main declarations

* `LinearPMap.domainPow`: the submodule `D(Aⁿ)`, written `A.domainPow n`.
* `LinearPMap.domainPowAction`: the iterate action on its natural domain.
* `LinearPMap.domainPowAction_succ_eq_apply`: `Aⁿ⁺¹ x = A (Aⁿ x)`.
* `LinearPMap.domainPowAction_mem_domain_iff`: the next iterate's admission criterion.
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

<<<<<<< 5d765cbcf944d5c0281663ce9d2d841a58d28e94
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

/-- The intersection of all natural iterated domains is invariant under the original action. -/
theorem isInvariant_iInf_domainPow (A : E →ₗ.[R] E) :
    A.IsInvariant (⨅ n : ℕ, A.domainPow n) := by
  rw [isInvariant_iff]
  intro x hx
  exact (Submodule.mem_iInf _).mpr fun n =>
    apply_mem_domainPow (A := A) ((Submodule.mem_iInf _).mp hx (n + 1))
=======
/-- The original `n` successive actions on the existing natural domain `D(Aⁿ)`. -/
@[expose] def domainPowAction (A : E →ₗ.[R] E) : (n : ℕ) → A.domainPow n →ₗ[R] E
  | 0 => (A.domainPow 0).subtype
  | n + 1 => (A.domainPowAction n).comp <|
      (A.toFun.comp (Submodule.inclusion (A.domainPow_succ_le_domain n))).codRestrict
        (A.domainPow n) (fun x => apply_mem_domainPow x.property)

@[simp]
theorem domainPowAction_zero (A : E →ₗ.[R] E) (x : A.domainPow 0) :
    A.domainPowAction 0 x = (x : E) := rfl

/-- The iterate identity `Aⁿ⁺¹ x = Aⁿ (A x)` holds on `D(Aⁿ⁺¹)`. -/
theorem domainPowAction_succ (A : E →ₗ.[R] E) (n : ℕ) (x : A.domainPow (n + 1)) :
    A.domainPowAction (n + 1) x = A.domainPowAction n
      ⟨A ⟨x, A.domainPow_succ_le_domain n x.property⟩,
        apply_mem_domainPow x.property⟩ := rfl

/-- A natural iterate can be extended exactly when its last value is in the original domain. -/
theorem domainPowAction_mem_domain_iff (A : E →ₗ.[R] E) (n : ℕ) (x : A.domainPow n) :
    A.domainPowAction n x ∈ A.domain ↔ (x : E) ∈ A.domainPow (n + 1) := by
  induction n with
  | zero =>
    change (x : E) ∈ A.domain ↔ (x : E) ∈ A.domainPow 1
    rw [domainPow_one]
  | succ n ih =>
    rw [domainPowAction_succ, ih]
    exact ⟨fun h => mem_domainPow_succ.mpr
      ⟨A.domainPow_succ_le_domain n x.property, h⟩,
      fun h => apply_mem_domainPow h⟩

/-- The iterate identity `Aⁿ⁺¹ x = A (Aⁿ x)` holds on `D(Aⁿ⁺¹)`. -/
theorem domainPowAction_succ_eq_apply (A : E →ₗ.[R] E) (n : ℕ)
    (x : A.domainPow (n + 1)) :
    A.domainPowAction (n + 1) x = A
      ⟨A.domainPowAction n ⟨x, A.domainPow_succ_le n x.property⟩,
        (A.domainPowAction_mem_domain_iff n _).mpr x.property⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [domainPowAction_succ] using ih
      ⟨A ⟨x, A.domainPow_succ_le_domain (n + 1) x.property⟩,
        apply_mem_domainPow x.property⟩
>>>>>>> e68c06dde8af91e1e9f2f273c87fd010e1f127f9

end LinearPMap

end
