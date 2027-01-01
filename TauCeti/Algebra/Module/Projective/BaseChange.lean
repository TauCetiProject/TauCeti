/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.IsTensorProduct

/-!
# Projective modules over a base-changed algebra

Let `S` be a commutative `R`-algebra, let `φ : A → B` exhibit the `S`-algebra `B` as the base change
`S ⊗[R] A` of an `R`-algebra `A`, which need not be commutative, and let `f : M → N` exhibit the
`B`-module `N` as the base change `S ⊗[R] M` of an `A`-module `M`, compatibly with `φ`. If `M` is
projective over `A`, then `N` is projective over `B`. For bases instead of projectivity this is
`IsBaseChange.basisOfAlgHom`.

## Main results

* `IsBaseChange.projective_of_algHom`: `N` is projective over `B` if `M` is projective over `A`.
* `IsBaseChange.projective_and_finite_of_equiv`: if `M` is also finitely generated over `A`, then
  `N` is finitely generated and projective over `B`. Here `N` is given by an identification
  `S ⊗[R] M ≃ N`.
-/

public section

namespace IsBaseChange

variable {R S A B M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A]
  [Algebra R A] [Semiring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B] [AddCommMonoid M]
  [Module A M] [Module R M] [IsScalarTower R A M] [AddCommMonoid N] [Module B N] [Module S N]
  [IsScalarTower S B N] [Module R N] [IsScalarTower R S N] {φ : A →ₐ[R] B} {f : M →ₗ[R] N}

/-- **Base change of a projective module over an algebra**: if `φ : A → B` exhibits `B` as
`S ⊗[R] A` and `f : M → N` exhibits `N` as `S ⊗[R] M`, compatibly with `φ`, and `M` is projective
over `A`, then `N` is projective over `B`. -/
theorem projective_of_algHom (hφ : IsBaseChange S φ.toLinearMap) (hf : IsBaseChange S f)
    (h : ∀ a m, f (a • m) = φ a • f m) [Module.Projective A M] : Module.Projective B N := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective A M›
  -- The base change to `S` of the section `s` of `(M →₀ A) → M`.
  let t : N →ₗ[S] M →₀ B :=
    hf.lift (Finsupp.mapRange.linearMap φ.toLinearMap ∘ₗ s.restrictScalars R)
  have ht (m : M) : t (f m) = (s m).mapRange φ (map_zero φ) := hf.lift_eq _ m
  -- It is `B`-linear, since `B` is generated over `S` by the image of `φ`.
  have hsmul (b : B) (n : N) : t (b • n) = b • t n := by
    refine hφ.inductionOn b (fun a ↦ ?_) (fun c b hb ↦ ?_) fun b c hb hc ↦ ?_
    · refine hf.inductionOn n (fun m ↦ ?_) (fun c n hn ↦ ?_) fun n m hn hm ↦ ?_
      · rw [AlgHom.toLinearMap_apply, ← h, ht, ht, map_smul]
        ext
        simp
      · rw [smul_comm, map_smul, hn, map_smul, smul_comm]
      · rw [smul_add, map_add, hn, hm, map_add, smul_add]
    · rw [smul_assoc, map_smul, hb, smul_assoc]
    · rw [add_smul, map_add, hb, hc, add_smul]
  refine .of_split { t with map_smul' := hsmul } (Finsupp.linearCombination B f) ?_
  refine LinearMap.restrictScalars_injective S (hf.algHom_ext _ _ fun m ↦ ?_)
  have hm : Finsupp.linearCombination A id (s m) = m := LinearMap.congr_fun hs m
  suffices Finsupp.linearCombination B f (t (f m)) = f m by simpa using this
  rw [ht, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
  conv_rhs => rw [← hm]
  simp [Finsupp.linearCombination_apply, map_finsuppSum, h]

open TensorProduct in
omit [Module R N] [IsScalarTower R S N] in
/-- **Base change of finitely generated projective modules**: if `φ : A → B` exhibits `B` as
`S ⊗[R] A`, the `B`-module `N` is identified with `S ⊗[R] M` compatibly with `φ`, and `M` is
finitely generated and projective over `A`, then `N` is finitely generated and projective over `B`.
No flatness is needed, and `A`, `B` need not be commutative. -/
theorem projective_and_finite_of_equiv [Module.Projective A M] [Module.Finite A M]
    (hφ : IsBaseChange S φ.toLinearMap) {e : S ⊗[R] M ≃ₗ[S] N}
    (he : ∀ (a : A) (x : M), e (1 ⊗ₜ (a • x)) = φ a • e (1 ⊗ₜ x)) :
    Module.Projective B N ∧ Module.Finite B N := by
  let _ : Module R N := .compHom N (algebraMap R S)
  have : IsScalarTower R S N := .of_algebraMap_smul fun _ _ ↦ rfl
  let f : M →ₗ[R] N := e.toLinearMap.restrictScalars R ∘ₗ TensorProduct.mk R S M 1
  have hf : IsBaseChange S f := .of_equiv e fun _ ↦ rfl
  refine ⟨hφ.projective_of_algHom hf he, ?_⟩
  -- The images under `f` of generators of `M` over `A` generate `N` over `B`.
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M)
  classical
  refine ⟨s.image f, eq_top_iff.2 fun n _ ↦ hf.inductionOn n (fun m ↦ ?_) (fun c n hn ↦ ?_)
    fun _ _ ↦ add_mem⟩
  · induction (hs ▸ Submodule.mem_top : m ∈ Submodule.span A (s : Set M))
      using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (by simpa using ⟨x, hx, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => exact (he a x).symm ▸ Submodule.smul_mem _ (φ a) hx
  · rw [← algebraMap_smul B c n]
    exact Submodule.smul_mem _ _ hn

end IsBaseChange
