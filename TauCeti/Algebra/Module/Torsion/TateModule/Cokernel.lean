/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.TateModule.Snake
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.RingTheory.AdicCompletion.FiniteGroup
import TauCeti.Topology.Compactness.InverseSystem

/-!
# The cokernel of the Tate map of a surjection with divisible source

Let `0 → M₁ → M₂ → M₃ → 0` be a short exact sequence of abelian groups and `p` a natural number.
Tate modules are left exact (`TauCeti.TateModule.exact_map`), and the connecting maps of the snake
lemma assemble into a map `δ : T_p M₃ → M̂₁` to the `p`-adic completion of `M₁`
(`TauCeti.tateModuleδ`). This file shows that when multiplication by `p` is surjective on `M₂`
and the torsion levels `M₁[pⁿ]` are finite, the sequence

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
`TauCeti.exact_torsionByMap_torsionByδ`) and the surjectivity of `δ`
(`TauCeti.surjective_tateModuleδ`), which needs no finiteness: divisibility of `M₂` lets a
preimage at one level be corrected to a preimage at the next. Exactness at `T_p M₃` uses König's
lemma, in the form
`TauCeti.exists_forall_map_succ_eq_and_forall_eq_of_forall_mem_range_of_finite_preimage`, which
lifts compatible families along a levelwise map of towers with finite fibres; the fibres of
`M₂[pⁿ] → M₃[pⁿ]` are cosets of the image of `M₁[pⁿ]` (`TauCeti.TateModule.exact_levelMap`).
The size of the completion of a finite group is `TauCeti.natCard_adicCompletion_span_singleton`.

## Main statements

* `TauCeti.exact_map_tateModuleδ`: if the levels `M₁[pⁿ]` are finite, the kernel of
  `δ : T_p M₃ → M̂₁` is the image of `T_p M₂`.
* `TauCeti.tateModuleCokernelEquiv`: the cokernel of `T_p M₂ → T_p M₃` is the `p`-adic
  completion of `M₁`.
* `TauCeti.TateModule.index_range_map`: for prime `p` and finite `M₁`, the image of
  `T_p M₂ → T_p M₃` has index `p ^ v_p(#M₁)`.

## References

* J. S. Milne, *Abelian Varieties*, version 2.00 (2008), proof of Proposition 10.20.
-/

public noncomputable section

open Function

namespace TauCeti

section Level

variable (p : ℕ) {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  {f : M₁ →ₗ[ℤ] M₂} {g : M₂ →ₗ[ℤ] M₃} (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)

/-- The map from the Tate module of `M₃` to the completion of `M₁` vanishes on the image of the
Tate module of `M₂`. -/
@[simp]
theorem tateModuleδ_map_eq_zero (x : TateModule p M₂) :
    tateModuleδ p hfg hf hg (TateModule.map g.toAddMonoidHom x) = 0 :=
  AdicCompletion.ext fun n ↦ by
    rw [tateModuleδ_apply_val, TateModule.proj_map, AdicCompletion.val_zero_apply]
    exact (exact_levelMap_tateModuleLevelδ p hfg hf hg n _).2 ⟨_, rfl⟩

/-- **Exactness at `T_p M₃`.** If the levels `M₁[pⁿ]` are finite, the kernel of `T_p M₃ → M̂₁` is
the image of `T_p M₂`. -/
theorem exact_map_tateModuleδ [∀ n, Finite (TateModuleLevel p M₁ n)] :
    Exact (TateModule.map (p := p) g.toAddMonoidHom) (tateModuleδ p hfg hf hg) := by
  intro y
  refine ⟨fun hy ↦ ?_, ?_⟩
  · -- Finite-level preimages exist by exactness at each level. They form cosets of the finite
    -- groups `f(M₁[pⁿ])`, so König's lemma makes them compatible.
    have hmem (n : ℕ) : TateModule.proj n y ∈ Set.range (TateModule.levelMap g.toAddMonoidHom n) :=
      (exact_levelMap_tateModuleLevelδ p hfg hf hg n _).1 <| by
        simpa using congrArg (fun c : AdicCompletion _ M₁ ↦ c.val n) hy
    obtain ⟨x, hx, hxy⟩ :=
      exists_forall_map_succ_eq_and_forall_eq_of_forall_mem_range_of_finite_preimage
        (fun n ↦ tateModuleTransition p M₂ n) (fun n ↦ tateModuleTransition p M₃ n)
        (fun n ↦ TateModule.levelMap g.toAddMonoidHom n)
        (fun n ↦ TateModule.levelMap_tateModuleTransition _ n) (fun n ↦ TateModule.proj n y)
        (fun n ↦ TateModule.proj_succ y n) hmem fun n ↦ by
          obtain ⟨x₀, hx₀⟩ := hmem n
          refine ((Set.finite_range (TateModule.levelMap (p := p) f.toAddMonoidHom n)).image
            (x₀ + ·)).subset fun x hx ↦ ?_
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
          obtain ⟨z, hz⟩ := (TateModule.exact_levelMap (f := f.toAddMonoidHom)
            (g := g.toAddMonoidHom) hfg hf n (x - x₀)).1 <| by
            rw [map_sub, hx, hx₀, sub_self]
          exact ⟨_, ⟨z, rfl⟩, by simp only [hz, add_sub_cancel]⟩
    exact ⟨TateModule.mk x hx, TateModule.ext fun n ↦ by
      rw [TateModule.proj_map, TateModule.proj_mk]; exact hxy n⟩
  · rintro ⟨x, rfl⟩
    exact tateModuleδ_map_eq_zero p hfg hf hg x

/-- **The cokernel of a Tate map.** If multiplication by `p` is surjective on `M₂` and the levels
`M₁[pⁿ]` are finite, the cokernel of `T_p M₂ → T_p M₃` is the `p`-adic completion of `M₁`: by
`TauCeti.exact_map_tateModuleδ` the image of `T_p M₂` is the kernel of the surjection
`TauCeti.surjective_tateModuleδ`. -/
def tateModuleCokernelEquiv [∀ n, Finite (TateModuleLevel p M₁ n)]
    (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x) :
    TateModule p M₃ ⧸ (TateModule.map (p := p) g.toAddMonoidHom).range ≃+
      AdicCompletion (Ideal.span {(p : ℤ)}) M₁ :=
  (QuotientAddGroup.quotientAddEquivOfEq (AddSubgroup.ext fun y ↦ by
      rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
      exact (exact_map_tateModuleδ p hfg hf hg y).symm)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (surjective_tateModuleδ p hfg hf hg hp))

/-- The cokernel equivalence sends the class of a Tate-module point to its image in the
completion. -/
@[simp]
theorem tateModuleCokernelEquiv_mk [∀ n, Finite (TateModuleLevel p M₁ n)]
    (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x) (y : TateModule p M₃) :
    tateModuleCokernelEquiv p hfg hf hg hp y = tateModuleδ p hfg hf hg y := by
  rw [tateModuleCokernelEquiv, AddEquiv.trans_apply, QuotientAddGroup.quotientAddEquivOfEq_mk,
    TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_apply_mk]

include hfg hf hg in
/-- **The index of a Tate map.** If `M₁` is finite and multiplication by the prime `p` is surjective
on `M₂`, the image of `T_p M₂ → T_p M₃` has index `p ^ v_p(#M₁)`. -/
theorem TateModule.index_range_map [Finite M₁] (hp' : p.Prime)
    (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x) :
    (TateModule.map (p := p) g.toAddMonoidHom).range.index = p ^ (Nat.card M₁).factorization p := by
  rw [AddSubgroup.index, Nat.card_congr (tateModuleCokernelEquiv p hfg hf hg hp).toEquiv,
    natCard_adicCompletion_span_singleton M₁ hp']

end Level

end TauCeti
