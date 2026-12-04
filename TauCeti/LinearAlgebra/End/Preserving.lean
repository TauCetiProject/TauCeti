/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Topology.Algebra.Module.Basic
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
algebra acting on modular forms). When `p` is cut out by closed conditions `ev i x ∈ C i` in
topological spaces `E i` with continuous orbit maps `a ↦ ev i (φ a x)`, this pullback subalgebra is
closed in `A` (`AlgHom.isClosed_comap_endPreserving_of_eval`), requiring no topology on `M`.

## Main definitions and results

* `Submodule.endPreserving`, `Submodule.mem_endPreserving`, `Submodule.iInf_endPreserving_le`:
  the `R`-subalgebra of `S`-linear endomorphisms preserving `p` and its infimum monotonicity.
* `Submodule.endPreservingRestrictHom`, `Submodule.coe_endPreservingRestrictHom_apply`:
  restriction from `p.endPreserving S` to `Module.End R p`.
* `AlgHom.restrictEndComap`, `AlgHom.coe_restrictEndComap_apply`: restriction of
  `φ : A →ₐ[R] Module.End S M` on `(p.endPreserving S).comap φ` to `Module.End R p`.
* `AlgHom.isClosed_comap_endPreserving_of_eval`, `AlgHom.isClosed_comap_endPreserving`, and
  `AlgHom.isClosed_comap_endPreserving_of_eval_sum`: topological closedness of
  `(p.endPreserving S).comap φ`.

## Attribution

Adapted and generalized from `New.Patching.endPreserving` in `src/Lib/GaloisRep/Main/AllRanks.lean`
and `New.Patching.BaseLevel.integralEnd`, `New.Patching.BaseLevel.heckeAlgebra`,
`New.Patching.BaseLevel.heckeAction`, and `New.Patching.BaseLevel.isClosed_heckeAlgebra` in
`src/Lib/GaloisRep/TaylorWiles.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
(commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC).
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

/-- Any endomorphism preserving every submodule in an indexed family preserves their infimum. -/
theorem iInf_endPreserving_le {ι : Type*} (p : ι → Submodule R M) :
    (⨅ i, (p i).endPreserving S) ≤ (⨅ i, p i).endPreserving S :=
  fun _ hf x hx ↦ (mem_iInf _).mpr fun i ↦
    iInf_le (fun j ↦ (p j).endPreserving S) i hf x ((mem_iInf _).mp hx i)

/-- Restriction of each `p`-preserving `S`-linear endomorphism to an `R`-linear endomorphism
of `p`. -/
def endPreservingRestrictHom (p : Submodule R M) : p.endPreserving S →ₐ[R] Module.End R p :=
  AlgHom.restrictEnd
    { toFun := fun f : p.endPreserving S ↦ f.val.restrictScalars R
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp
      commutes' := fun _ ↦ by ext; simp }
    p fun f _ hx ↦ f.prop _ hx

@[simp]
theorem coe_endPreservingRestrictHom_apply (p : Submodule R M) (f : p.endPreserving S) (x : p) :
    (endPreservingRestrictHom S p f x : M) = f.val x := by
  rw [endPreservingRestrictHom]
  exact (AlgHom.coe_restrictEnd_apply _ p _ f x).trans (LinearMap.restrictScalars_apply R f.val x)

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
  rw [restrictEndComap, AlgHom.comp_apply, Submodule.coe_endPreservingRestrictHom_apply,
    AlgHom.coe_codRestrict, AlgHom.comp_apply, Subalgebra.val_apply]

end Comap
section Topology

variable {R S A M : Type*} [CommSemiring R] [Semiring S] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module S M] [Module R M] [SMul R S] [SMulCommClass S R M]
  [IsScalarTower R S M] [TopologicalSpace A]

/-- If `p : Submodule R M` is cut out by closed conditions `ev i x ∈ C i` and each orbit map
`a ↦ ev i (φ a x)` is continuous for `x ∈ p`, then `(p.endPreserving S).comap φ` is closed
in `A`. -/
theorem isClosed_comap_endPreserving_of_eval {ι : Type*} {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] (φ : A →ₐ[R] Module.End S M) (p : Submodule R M)
    (ev : ∀ i, M → E i) (C : ∀ i, Set (E i))
    (hp : ∀ x : M, x ∈ p ↔ ∀ i, ev i x ∈ C i) (hC : ∀ i, IsClosed (C i))
    (hcont : ∀ x ∈ p, ∀ i, Continuous fun a : A ↦ ev i (φ a x)) :
    IsClosed (((p.endPreserving S).comap φ) : Set A) := by
  have hset : (((p.endPreserving S).comap φ) : Set A) =
      ⋂ (x : p) (i : ι), (fun a : A ↦ ev i (φ a x)) ⁻¹' C i := by
    ext a
    simp only [SetLike.mem_coe, Subalgebra.mem_comap, Submodule.mem_endPreserving, hp,
      Set.mem_iInter, Set.mem_preimage, Subtype.forall]
  rw [hset]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun i ↦ (hC i).preimage (hcont x x.prop i)

/-- If `p : Submodule R M` is closed in `M` and `a ↦ φ a x` is continuous for every `x ∈ p`, then
`(p.endPreserving S).comap φ` is closed in `A`. -/
theorem isClosed_comap_endPreserving [TopologicalSpace M] (φ : A →ₐ[R] Module.End S M)
    (p : Submodule R M) (hp : IsClosed (p : Set M))
    (hcont : ∀ x ∈ p, Continuous fun a : A ↦ φ a x) :
    IsClosed (((p.endPreserving S).comap φ) : Set A) :=
  isClosed_comap_endPreserving_of_eval φ p (fun _ : Unit ↦ id) (fun _ ↦ (p : Set M))
    (fun _ ↦ by simp) (fun _ ↦ hp) (fun x hx _ ↦ hcont x hx)

end Topology
section EvalSum

variable {R S M : Type*} [CommSemiring R] [Semiring S] [AddCommMonoid M]
  [Module S M] [Module R M] [SMul R S] [SMulCommClass S R M] [IsScalarTower R S M]

/-- If `φ : (X → K) →ₐ[R] Module.End S M` evaluates under each `ev i` as a finite `K`-linear
combination `∑ j ∈ s, t j • c j` and `p` is cut out by closed conditions `ev i x ∈ C i`, then
`(p.endPreserving S).comap φ` is closed in `X → K`. -/
theorem isClosed_comap_endPreserving_of_eval_sum {X K ι : Type*} {E : ι → Type*}
    [Semiring K] [Algebra R K] [TopologicalSpace K]
    [∀ i, AddCommMonoid (E i)] [∀ i, Module K (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, ContinuousAdd (E i)] [∀ i, ContinuousSMul K (E i)]
    (φ : (X → K) →ₐ[R] Module.End S M) (p : Submodule R M)
    (ev : ∀ i, M → E i) (C : ∀ i, Set (E i))
    (hp : ∀ x : M, x ∈ p ↔ ∀ i, ev i x ∈ C i) (hC : ∀ i, IsClosed (C i))
    (heval : ∀ x ∈ p, ∀ i, ∃ (s : Finset X) (c : X → E i),
      ∀ t : X → K, ev i (φ t x) = ∑ j ∈ s, t j • c j) :
    IsClosed (((p.endPreserving S).comap φ) : Set (X → K)) := by
  refine isClosed_comap_endPreserving_of_eval φ p ev C hp hC fun x hx i ↦ ?_
  obtain ⟨s, c, hs⟩ := heval x hx i
  rw [funext hs]
  exact continuous_finsetSum s fun j _ ↦ (continuous_apply j).smul continuous_const

end EvalSum
end AlgHom
