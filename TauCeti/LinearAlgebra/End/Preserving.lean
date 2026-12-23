/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.LinearAlgebra.End.Basic
public import TauCeti.LinearAlgebra.End.Restrict

/-!
# Endomorphisms preserving a submodule over a base ring

For a scalar tower `R → S → M` and an `R`-submodule `p : Submodule R M`, the `S`-linear
endomorphisms of `M` mapping `p` into itself form an `R`-subalgebra
`Submodule.endPreserving S p : Subalgebra R (Module.End S M)`. Restricting scalars to `R` and
applying `AlgHom.restrictEnd` yields the canonical restriction homomorphism
`Submodule.endPreservingRestrictHom S p : p.endPreserving S →ₐ[R] Module.End R p`.

Pulling `p.endPreserving S` back along an `R`-algebra action `φ : A →ₐ[R] Module.End S M` gives
`(p.endPreserving S).comap φ`, the subalgebra of elements preserving `p` (such as an integral Hecke
algebra acting on modular forms), with induced restriction homomorphism
`AlgHom.restrictEndComap φ p : (p.endPreserving S).comap φ →ₐ[R] Module.End R p`.

## Main definitions and results

* `Submodule.endPreserving`, `Submodule.mem_endPreserving`, `Submodule.aeval_mem_endPreserving`,
  `Submodule.iInf_endPreserving_le`, `Submodule.iInf_endPreserving_le_endPreserving_iSup`: the
  `R`-subalgebra of `S`-linear endomorphisms preserving `p`, its stability under `R`-polynomial
  evaluation, and preservation of infima and suprema.
* `Submodule.endPreservingRestrictHom`, `Submodule.coe_endPreservingRestrictHom_apply`:
  restriction from `p.endPreserving S` to `Module.End R p`.
* `Submodule.endTrivialOnSubquotient`, `Submodule.mem_endTrivialOnSubquotient`,
  `Submodule.apply_mem_of_mem_endTrivialOnSubquotient`,
  `Submodule.endTrivialOnSubquotient_le_endPreserving`,
  `Submodule.mul_mul_mem_endTrivialOnSubquotient`: for `q ≤ p`, the submonoid of `S`-linear
  endomorphisms that preserve `p` and act as the identity on `p / q`, and its stability under
  `f ↦ g * f * g'`, where `g * g' = 1`, `g` preserves `q` and `g'` preserves `p`.
* `AlgHom.restrictEndComap`, `AlgHom.coe_restrictEndComap_apply`: restriction of
  `φ : A →ₐ[R] Module.End S M` on `(p.endPreserving S).comap φ` to `Module.End R p`.
* `Subalgebra.restrictEndPreserving`, `Subalgebra.mem_restrictEndPreserving`: `R`-subalgebra of
  `Λ`-preserving `S`-linear endomorphisms of a submodule `M` that agree on `M` with some element
  of `A : Subalgebra R (Module.End S V)`.

## Attribution

Adapted and generalized from `New.Patching.endPreserving` in `src/Lib/GaloisRep/Main/AllRanks.lean`
and `New.Patching.BaseLevel.integralEnd`, `New.Patching.BaseLevel.heckeAlgebra`,
`New.Patching.BaseLevel.heckeAction`, and `New.Patching.BaseLevel.localOperators` in
`src/Lib/GaloisRep/TaylorWiles.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
(commits `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe` and `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Submodule

variable {R M : Type*} [CommSemiring R] (S : Type*) [Semiring S] [AddCommMonoid M]
  [Module S M] [Module R M] [SMul R S] [SMulCommClass S R M] [IsScalarTower R S M]

/-- The `R`-subalgebra of `S`-linear endomorphisms of `M` that preserve the `R`-submodule `p`. -/
def endPreserving (p : Submodule R M) : Subalgebra R (Module.End S M) where
  carrier := {f : Module.End S M | ∀ x ∈ p, f x ∈ p}
  mul_mem' hf hg x hx := hf _ (hg x hx)
  one_mem' _ hx := hx
  add_mem' hf hg x hx := p.add_mem (hf x hx) (hg x hx)
  zero_mem' _ _ := p.zero_mem
  algebraMap_mem' r _ hx := p.smul_mem r hx

@[simp]
theorem mem_endPreserving {p : Submodule R M} {f : Module.End S M} :
    f ∈ p.endPreserving S ↔ ∀ x ∈ p, f x ∈ p :=
  Iff.rfl

/-- If an `S`-linear endomorphism `f` preserves an `R`-submodule `p`, then so does any
`R`-polynomial `Polynomial.aeval f P` in `f`. -/
theorem aeval_mem_endPreserving {p : Submodule R M} {f : Module.End S M}
    (hf : f ∈ p.endPreserving S) (P : Polynomial R) :
    Polynomial.aeval f P ∈ p.endPreserving S := by
  simpa [Polynomial.aeval_subalgebra_coe] using
    (Polynomial.aeval (⟨f, hf⟩ : p.endPreserving S) P).property

/-- Any endomorphism preserving every submodule in an indexed family preserves their infimum. -/
theorem iInf_endPreserving_le {ι : Type*} (p : ι → Submodule R M) :
    (⨅ i, (p i).endPreserving S) ≤ (⨅ i, p i).endPreserving S :=
  fun _ hf x hx ↦ (mem_iInf _).mpr fun i ↦
    iInf_le (fun j ↦ (p j).endPreserving S) i hf x ((mem_iInf _).mp hx i)

/-- Any endomorphism preserving every submodule in an indexed family preserves their supremum. -/
theorem iInf_endPreserving_le_endPreserving_iSup {ι : Type*} (p : ι → Submodule R M) :
    (⨅ i, (p i).endPreserving S) ≤ (⨆ i, p i).endPreserving S := by
  intro f hf
  have h : ⨆ i, p i ≤ (⨆ i, p i).comap (f.restrictScalars R) := iSup_le fun i x hx ↦
    mem_iSup_of_mem i (iInf_le (fun j ↦ (p j).endPreserving S) i hf x hx)
  exact fun x hx ↦ mem_comap.mp (h hx)

/-- Restriction of each `p`-preserving `S`-linear endomorphism to an `R`-linear endomorphism
of `p`. -/
def endPreservingRestrictHom (p : Submodule R M) : p.endPreserving S →ₐ[R] Module.End R p :=
  AlgHom.restrictEnd
    { (Module.End.restrictScalarsRingHom R S M).comp (p.endPreserving S).val.toRingHom with
      commutes' := fun _ ↦ by ext; simp }
    p fun f _ hx ↦ by simpa using f.prop _ hx

@[simp]
theorem coe_endPreservingRestrictHom_apply (p : Submodule R M) (f : p.endPreserving S) (x : p) :
    (endPreservingRestrictHom S p f x : M) = f.val x := by
  simp [endPreservingRestrictHom]

section TrivialOnSubquotient

variable {R M : Type*} [Semiring R] (S : Type*) [Semiring S] [AddCommGroup M] [Module R M]
  [Module S M] {p q : Submodule R M}

/-- For nested submodules `q ≤ p`, the submonoid of `S`-linear endomorphisms `f` of `M` with
`f x - x ∈ q` for all `x ∈ p`. These are the endomorphisms that preserve `p` and act as the
identity on the subquotient `p / q`. -/
def endTrivialOnSubquotient (h : q ≤ p) : Submonoid (Module.End S M) where
  carrier := {f | ∀ x ∈ p, f x - x ∈ q}
  one_mem' x _ := by simp
  mul_mem' {f g} hf hg x hx := by
    have hgx : g x ∈ p := by simpa only [sub_add_cancel] using p.add_mem (h (hg x hx)) hx
    simpa only [mul_apply_eq_comp, sub_add_sub_cancel] using q.add_mem (hf (g x) hgx) (hg x hx)

@[simp]
theorem mem_endTrivialOnSubquotient {h : q ≤ p} {f : Module.End S M} :
    f ∈ endTrivialOnSubquotient S h ↔ ∀ x ∈ p, f x - x ∈ q :=
  Iff.rfl

variable {S} in
/-- An endomorphism acting as the identity on `p / q` maps `p` into itself. -/
theorem apply_mem_of_mem_endTrivialOnSubquotient {h : q ≤ p} {f : Module.End S M}
    (hf : f ∈ endTrivialOnSubquotient S h) {x : M} (hx : x ∈ p) : f x ∈ p := by
  simpa only [sub_add_cancel] using p.add_mem (h (hf x hx)) hx

/-- Conjugating by an endomorphism that preserves `q` and whose right inverse preserves `p` keeps
an endomorphism trivial on `p / q`. -/
theorem mul_mul_mem_endTrivialOnSubquotient {h : q ≤ p} {f g g' : Module.End S M}
    (hf : f ∈ endTrivialOnSubquotient S h) (hg : ∀ x ∈ q, g x ∈ q) (hg' : ∀ x ∈ p, g' x ∈ p)
    (hgg' : g * g' = 1) : g * f * g' ∈ endTrivialOnSubquotient S h := by
  intro x hx
  -- With `y = g' x` the difference `g (f y) - x` is `g (f y - y)`.
  have hx' : g (g' x) = x := by rw [← mul_apply_eq_comp, hgg', one_apply_eq_self]
  simpa only [map_sub, hx', mul_apply_eq_comp] using hg _ (hf _ (hg' x hx))

end TrivialOnSubquotient

/-- The endomorphisms acting as the identity on `p / q` lie in the subalgebra of those preserving
`p`. -/
theorem endTrivialOnSubquotient_le_endPreserving {R M : Type*} [CommSemiring R] (S : Type*)
    [Semiring S] [AddCommGroup M] [Module S M] [Module R M] [SMul R S] [SMulCommClass S R M]
    [IsScalarTower R S M] {p q : Submodule R M} (h : q ≤ p) :
    endTrivialOnSubquotient S h ≤ (p.endPreserving S).toSubmonoid :=
  fun _ hf _ hx ↦ apply_mem_of_mem_endTrivialOnSubquotient hf hx

end Submodule

namespace AlgHom

section Comap

variable {R S A M : Type*} [CommSemiring R] [Semiring S] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module S M] [Module R M] [SMul R S] [SMulCommClass S R M]
  [IsScalarTower R S M]

/-- Restriction of `φ : A →ₐ[R] Module.End S M` on `(p.endPreserving S).comap φ` to `p`. -/
def restrictEndComap (φ : A →ₐ[R] Module.End S M) (p : Submodule R M) :
    (p.endPreserving S).comap φ →ₐ[R] Module.End R p :=
  (Submodule.endPreservingRestrictHom S p).comp
    ((φ.comp ((p.endPreserving S).comap φ).val).codRestrict (p.endPreserving S) fun a ↦
      by simpa only [AlgHom.comp_apply, Subalgebra.val_apply, ← Subalgebra.mem_comap] using a.prop)

@[simp]
theorem coe_restrictEndComap_apply (φ : A →ₐ[R] Module.End S M) (p : Submodule R M)
    (a : (p.endPreserving S).comap φ) (x : p) :
    (φ.restrictEndComap p a x : M) = φ a.val x := by
  simp [restrictEndComap]

end Comap

end AlgHom

namespace Subalgebra

section RestrictEndPreserving

variable {R S V : Type*} [CommSemiring R] [Semiring S] [AddCommMonoid V]
  [Module S V] [Module R V] [SMul R S] [SMulCommClass S R V] [IsScalarTower R S V]

/-- The `R`-subalgebra of `Λ`-preserving `S`-linear endomorphisms of `M` that agree on `M` with
some operator in `A`. -/
def restrictEndPreserving (A : Subalgebra R (Module.End S V)) (M : Submodule S V)
    (Λ : Submodule R V) :
    Subalgebra R ((Λ.comap (M.subtype.restrictScalars R)).endPreserving S) where
  carrier := {a | ∃ b ∈ A, ∀ y : M, (a.val y : V) = b y}
  mul_mem' := by
    rintro a₁ a₂ ⟨b₁, hb₁, h₁⟩ ⟨b₂, hb₂, h₂⟩
    exact ⟨b₁ * b₂, A.mul_mem hb₁ hb₂, fun y ↦ by simp [h₁, h₂]⟩
  add_mem' := by
    rintro a₁ a₂ ⟨b₁, hb₁, h₁⟩ ⟨b₂, hb₂, h₂⟩
    exact ⟨b₁ + b₂, A.add_mem hb₁ hb₂, fun y ↦ by simp [LinearMap.add_apply, h₁, h₂]⟩
  algebraMap_mem' r :=
    ⟨algebraMap R (Module.End S V) r, A.algebraMap_mem r, fun y ↦ by
      simp [Module.algebraMap_end_apply]⟩

@[simp]
theorem mem_restrictEndPreserving {A : Subalgebra R (Module.End S V)} {M : Submodule S V}
    {Λ : Submodule R V}
    {a : (Λ.comap (M.subtype.restrictScalars R)).endPreserving S} :
    a ∈ A.restrictEndPreserving M Λ ↔ ∃ b ∈ A, ∀ y : M, (a.val y : V) = b y :=
  Iff.rfl

end RestrictEndPreserving

end Subalgebra
