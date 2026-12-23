/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.TateModule.Snake
import TauCeti.GroupTheory.Index.Exact
import TauCeti.RingTheory.AdicCompletion.FiniteGroup
import TauCeti.Topology.Compactness.InverseSystem

/-!
# The cokernel of the Tate map of a surjection with divisible source

Let `0 → M₁ → M₂ → M₃ → 0` be a short exact sequence of abelian groups and `p` a natural number.
Tate modules are left exact (`TauCeti.TateModule.exact_map`), and the connecting maps of the snake
lemma assemble into a map `δ : T_p M₃ → M̂₁` to the `p`-adic completion of `M₁`
(`TauCeti.tateModuleδ`). This file shows that when multiplication by `p` is surjective on `M₂`
and the torsion levels are finite, the sequence

`0 → T_p M₁ → T_p M₂ → T_p M₃ → M̂₁ → 0`

is exact. So the cokernel of `T_p M₂ → T_p M₃` is the `p`-adic completion of `M₁`, and when `p`
is prime and `M₁` is finite it has `p ^ v_p(#M₁)` elements: the cokernel only sees the
`p`-primary part of `M₁`.

This is the situation of an isogeny `β : A ⟶ B` of abelian varieties over a field and a prime `ℓ`
different from the characteristic. On the `ℓ`-power torsion points over a separable closure, `β`
is surjective with finite kernel and the source is `ℓ`-divisible, so the index of `T_ℓ β` is the
order of the `ℓ`-primary part of the kernel. That is how the `ℓ`-adic absolute values of the
degree of `β` and of the determinant of `T_ℓ β` are compared.

The inputs are the level statements of the snake lemma (`TauCeti.surjective_tateModuleLevelδ`,
`TauCeti.exact_levelMap_tateModuleLevelδ`, read off from `TauCeti.surjective_torsionByδ` and
`TauCeti.exact_torsionByMap_torsionByδ`) and König's lemma for towers of finite sets, in the
form `TauCeti.exists_forall_map_succ_eq_and_forall_eq_of_forall_mem_range`, which lifts
compatible families along a levelwise map of towers. The size of the completion of a finite group
is `TauCeti.natCard_adicCompletion_span_singleton`.

## Main statements

* `TauCeti.surjective_tateModuleLevelδ`: when multiplication by `p` is surjective on `M₂`, each
  level map `M₃[pⁿ] → M₁ ⧸ (p)ⁿM₁` is surjective.
* `TauCeti.exact_levelMap_tateModuleLevelδ`: the kernel of the level map is the image of
  `M₂[pⁿ]`.
* `TauCeti.exact_map_tateModuleδ`: if the levels `M₂[pⁿ]` are finite, the kernel of
  `δ : T_p M₃ → M̂₁` is the image of `T_p M₂`.
* `TauCeti.surjective_tateModuleδ`: if multiplication by `p` is surjective on `M₂` and the levels
  `M₃[pⁿ]` are finite, `δ` is surjective.
* `TauCeti.tateModuleCokernelEquiv`: the cokernel of `T_p M₂ → T_p M₃` is the `p`-adic
  completion of `M₁`.
* `TauCeti.natCard_tateModule_quotient_range_map`: for prime `p` and finite `M₁`, the cokernel
  of `T_p M₂ → T_p M₃` has `p ^ v_p(#M₁)` elements.

## References

* J. S. Milne, *Abelian Varieties*, version 2.00 (2008), proof of Proposition 10.20.
-/

public noncomputable section

open Function Submodule

open scoped Pointwise

namespace TauCeti

section Level

variable (p : ℕ) {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  {f : M₁ →ₗ[ℤ] M₂} {g : M₂ →ₗ[ℤ] M₃} (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)

/-- When multiplication by `p` is surjective on `M₂`, each level map `M₃[pⁿ] → M₁ ⧸ (p)ⁿM₁` is
surjective. -/
theorem surjective_tateModuleLevelδ (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x) (n : ℕ) :
    Surjective (tateModuleLevelδ p hfg hf hg n) := by
  have hn : Surjective fun x : M₂ ↦ ((p ^ n : ℕ) : ℤ) • x := by
    rw [Nat.cast_pow, ← smul_iterate]
    exact hp.iterate n
  -- the level map is `torsionByδ`, which is surjective, followed by an isomorphism
  rw [coe_tateModuleLevelδ]
  exact (LinearEquiv.surjective _).comp (surjective_torsionByδ hfg hf hg hn)

/-- **Exactness at `M₃[pⁿ]`.** The kernel of the level map `M₃[pⁿ] → M₁ ⧸ (p)ⁿM₁` is the image
of `M₂[pⁿ]`: this is `TauCeti.exact_torsionByMap_torsionByδ`. -/
theorem exact_levelMap_tateModuleLevelδ (n : ℕ) :
    Exact (TateModule.levelMap (p := p) g.toAddMonoidHom n) (tateModuleLevelδ p hfg hf hg n) := by
  -- the level map is `torsionByδ` followed by an isomorphism, and `levelMap` is `torsionByMap`
  rw [coe_tateModuleLevelδ]
  refine Exact.comp_injective _ (fun x ↦ ?_) (LinearEquiv.injective _) (map_zero _)
  refine (exact_torsionByMap_torsionByδ hfg hf hg x).trans (exists_congr fun y ↦ ?_)
  simp only [Subtype.ext_iff, TateModule.levelMap_apply, coe_torsionByMap_apply,
    LinearMap.toAddMonoidHom_coe]

/-- The map from the Tate module of `M₃` to the completion of `M₁` vanishes on the image of the
Tate module of `M₂`. -/
@[simp]
theorem tateModuleδ_map_eq_zero (x : TateModule p M₂) :
    tateModuleδ p hfg hf hg (TateModule.map g.toAddMonoidHom x) = 0 :=
  AdicCompletion.ext fun n ↦ by
    rw [tateModuleδ_apply_val, TateModule.proj_map, AdicCompletion.val_zero_apply]
    exact (exact_levelMap_tateModuleLevelδ p hfg hf hg n _).2 ⟨_, rfl⟩

/-- **Exactness at `T_p M₃`.** If the levels `M₂[pⁿ]` are finite, the kernel of `T_p M₃ → M̂₁` is
the image of `T_p M₂`. -/
theorem exact_map_tateModuleδ [∀ n, Finite (TateModuleLevel p M₂ n)] :
    Exact (TateModule.map (p := p) g.toAddMonoidHom) (tateModuleδ p hfg hf hg) := by
  intro y
  refine ⟨fun hy ↦ ?_, ?_⟩
  · -- Finite-level preimages exist by exactness at each level, and König's lemma for the finite
    -- discrete levels of `M₂` makes them compatible.
    let _ : ∀ n, TopologicalSpace (TateModuleLevel p M₂ n) := fun _ ↦ ⊥
    let _ : ∀ n, TopologicalSpace (TateModuleLevel p M₃ n) := fun _ ↦ ⊥
    have : ∀ n, DiscreteTopology (TateModuleLevel p M₂ n) := fun _ ↦ ⟨rfl⟩
    have : ∀ n, DiscreteTopology (TateModuleLevel p M₃ n) := fun _ ↦ ⟨rfl⟩
    obtain ⟨x, hx, hxy⟩ := exists_forall_map_succ_eq_and_forall_eq_of_forall_mem_range
      (fun n ↦ tateModuleTransition p M₂ n) (fun n ↦ tateModuleTransition p M₃ n)
      (fun n ↦ TateModule.levelMap g.toAddMonoidHom n) (fun _ ↦ continuous_of_discreteTopology)
      (fun _ ↦ continuous_of_discreteTopology)
      (fun n ↦ TateModule.levelMap_tateModuleTransition _ n) (fun n ↦ TateModule.proj n y)
      (fun n ↦ TateModule.proj_succ y n) fun n ↦
        (exact_levelMap_tateModuleLevelδ p hfg hf hg n _).1 <| by
          simpa using congrArg (fun c : AdicCompletion _ M₁ ↦ c.val n) hy
    exact ⟨TateModule.mk x hx, TateModule.ext fun n ↦ by
      rw [TateModule.proj_map, TateModule.proj_mk]; exact hxy n⟩
  · rintro ⟨x, rfl⟩
    exact tateModuleδ_map_eq_zero p hfg hf hg x

/-- **Surjectivity onto the completion.** If multiplication by `p` is surjective on `M₂` and the
levels `M₃[pⁿ]` are finite, every element of the `p`-adic completion of `M₁` comes from the Tate
module of `M₃`. -/
theorem surjective_tateModuleδ [∀ n, Finite (TateModuleLevel p M₃ n)]
    (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x) : Surjective (tateModuleδ p hfg hf hg) := by
  intro c
  -- the finite discrete levels of `M₃` map levelwise onto those of the completion
  let _ : ∀ n, TopologicalSpace (TateModuleLevel p M₃ n) := fun _ ↦ ⊥
  let _ : ∀ n : ℕ, TopologicalSpace (M₁ ⧸ (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ M₁)) :=
    fun _ ↦ ⊥
  have : ∀ n, DiscreteTopology (TateModuleLevel p M₃ n) := fun _ ↦ ⟨rfl⟩
  have : ∀ n : ℕ, DiscreteTopology (M₁ ⧸ (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ M₁)) :=
    fun _ ↦ ⟨rfl⟩
  obtain ⟨x, hx, hxc⟩ := exists_forall_map_succ_eq_and_forall_eq_of_forall_mem_range
    (fun n ↦ tateModuleTransition p M₃ n)
    (fun n ↦ factorPow (Ideal.span {(p : ℤ)}) M₁ n.le_succ)
    (fun n ↦ tateModuleLevelδ p hfg hf hg n) (fun _ ↦ continuous_of_discreteTopology)
    (fun _ ↦ continuous_of_discreteTopology) (fun n ↦ tateModuleLevelδ_transition p hfg hf hg n)
    c.val (fun n ↦ c.property n.le_succ) (surjective_tateModuleLevelδ p hfg hf hg hp · _)
  exact ⟨TateModule.mk x hx, AdicCompletion.ext fun n ↦ by
    rw [tateModuleδ_apply_val, TateModule.proj_mk]; exact hxc n⟩

/-- **The cokernel of a Tate map.** If multiplication by `p` is surjective on `M₂` and the levels
of `M₂` and `M₃` are finite, the cokernel of `T_p M₂ → T_p M₃` is the `p`-adic completion of
`M₁`. This is `Function.Exact.linearEquivOfSurjective` applied to `TauCeti.exact_map_tateModuleδ`
and `TauCeti.surjective_tateModuleδ`. -/
def tateModuleCokernelEquiv [∀ n, Finite (TateModuleLevel p M₂ n)]
    [∀ n, Finite (TateModuleLevel p M₃ n)] (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x) :
    (TateModule p M₃ ⧸ (TateModule.map (p := p) g.toAddMonoidHom).range.toIntSubmodule) ≃ₗ[ℤ]
      AdicCompletion (Ideal.span {(p : ℤ)}) M₁ :=
  (exact_map_tateModuleδ p hfg hf hg).linearEquivOfSurjective
    (f := (TateModule.map (p := p) g.toAddMonoidHom).toIntLinearMap)
    (g := (tateModuleδ p hfg hf hg).toIntLinearMap) (surjective_tateModuleδ p hfg hf hg hp)

/-- The cokernel equivalence sends the class of a Tate-module point to its image in the
completion. -/
@[simp]
theorem tateModuleCokernelEquiv_mk [∀ n, Finite (TateModuleLevel p M₂ n)]
    [∀ n, Finite (TateModuleLevel p M₃ n)] (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x)
    (y : TateModule p M₃) :
    tateModuleCokernelEquiv p hfg hf hg hp (Submodule.Quotient.mk y) =
      tateModuleδ p hfg hf hg y := by
  rfl

end Level

section Card

variable (p : ℕ) {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  {f : M₁ →ₗ[ℤ] M₂} {g : M₂ →ₗ[ℤ] M₃} (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)

include hfg hf hg in
/-- **The index of a Tate map.** If `M₁` is finite, multiplication by the prime `p` is surjective on
`M₂` and the levels `M₂[pⁿ]` are finite, the cokernel of `T_p M₂ → T_p M₃` has `p ^ v_p(#M₁)`
elements. -/
theorem natCard_tateModule_quotient_range_map [Finite M₁] [∀ n, Finite (TateModuleLevel p M₂ n)]
    (hp' : p.Prime) (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x) :
    Nat.card (TateModule p M₃ ⧸ (TateModule.map (p := p) g.toAddMonoidHom).range.toIntSubmodule) =
      p ^ (Nat.card M₁).factorization p := by
  have (n : ℕ) : Finite (TateModuleLevel p M₃ n) := by
    have : Finite (M₁ ⧸ (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ M₁)) :=
      Finite.of_surjective _ (Submodule.mkQ_surjective _)
    exact (exact_levelMap_tateModuleLevelδ p hfg hf hg n).finite
  rw [Nat.card_congr (tateModuleCokernelEquiv p hfg hf hg hp).toEquiv,
    natCard_adicCompletion_span_singleton M₁ hp']

end Card

end TauCeti
