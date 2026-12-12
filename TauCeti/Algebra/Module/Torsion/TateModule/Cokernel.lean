/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.TateModule.Snake
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.RingTheory.AdicCompletion.Nilpotent

/-!
# The cokernel of the Tate map of a surjection with divisible source

Let `0 → M₁ → M₂ → M₃ → 0` be a short exact sequence of abelian groups and `p` a natural number.
Tate modules are left exact (`TauCeti.TateModule.exact_map`), and the connecting maps of the snake
lemma assemble into a map `δ : T_p M₃ → M̂₁` to the `p`-adic completion of `M₁`
(`TauCeti.tateModuleδ`). This file shows that when multiplication by `p` is surjective on `M₂`
and the torsion levels are finite, the sequence

`0 → T_p M₁ → T_p M₂ → T_p M₃ → M̂₁ → 0`

is exact. So the cokernel of `T_p M₂ → T_p M₃` is the `p`-adic completion of `M₁`, and when `M₁`
is finite it has `p ^ v_p(#M₁)` elements: the cokernel only sees the `p`-primary part of `M₁`.

This is the situation of an isogeny `β : A ⟶ B` of abelian varieties over a field and a prime `ℓ`
different from the characteristic. On the `ℓ`-power torsion points over a separable closure, `β`
is surjective with finite kernel and the source is `ℓ`-divisible, so the index of `T_ℓ β` is the
order of the `ℓ`-primary part of the kernel. That is how the `ℓ`-adic absolute values of the
degree of `β` and of the determinant of `T_ℓ β` are compared.

The two new inputs are the level statements of the snake lemma for the surjective case
(`TauCeti.surjective_tateModuleLevelδ`, `TauCeti.exact_levelMap_tateModuleLevelδ`) and
compactness of Tate modules with finite levels (`TauCeti.TateModule.exists_forall_proj_mem`),
which turns compatible systems of nonempty finite-level conditions into a Tate-module point. The
completion of a finite group is computed at a level where the subgroups `pⁿM₁` have stabilised:
there the completion is `M₁ ⧸ pⁿM₁`, which has as many elements as the kernel `M₁[pⁿ]` of
multiplication by `pⁿ`, the `p`-primary component of `M₁`.

## Main statements

* `TauCeti.surjective_tateModuleLevelδ`: when multiplication by `p` is surjective on `M₂`, each
  level map `M₃[pⁿ] → M₁ ⧸ (p)ⁿM₁` is surjective.
* `TauCeti.exact_levelMap_tateModuleLevelδ`: the kernel of the level map is the image of
  `M₂[pⁿ]`.
* `TauCeti.exact_map_tateModuleδ`: if moreover the levels `M₂[pⁿ]` are finite, the kernel of
  `δ : T_p M₃ → M̂₁` is the image of `T_p M₂`.
* `TauCeti.surjective_tateModuleδ`: if multiplication by `p` is surjective on `M₂` and the levels
  `M₃[pⁿ]` are finite, `δ` is surjective.
* `TauCeti.tateModuleCokernelEquiv`: the cokernel of `T_p M₂ → T_p M₃` is the `p`-adic
  completion of `M₁`.
* `TauCeti.natCard_adicCompletion_span_singleton`: the `p`-adic completion of a finite abelian
  group `M` has `p ^ v_p(#M)` elements.
* `TauCeti.natCard_tateModule_quotient_range_map`: for finite `M₁`, the cokernel of
  `T_p M₂ → T_p M₃` has `p ^ v_p(#M₁)` elements.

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
surjective: for `z ∈ M₁`, write `f z = pⁿ y`; then `g y` is a `pⁿ`-torsion point mapping to the
class of `z`. -/
theorem surjective_tateModuleLevelδ (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x) (n : ℕ) :
    Surjective (tateModuleLevelδ p hfg hf hg n) := by
  have hn : Surjective fun x : M₂ ↦ ((p ^ n : ℕ) : ℤ) • x := by
    rw [Nat.cast_pow, ← smul_iterate]
    exact hp.iterate n
  intro q
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨y, hy : ((p ^ n : ℕ) : ℤ) • y = f z⟩ := hn (f z)
  refine ⟨⟨g y, ?_⟩, tateModuleLevelδ_eq p hfg hf hg _ rfl hy.symm⟩
  exact (mem_torsionBy_iff _ _).2 (by rw [← map_zsmul, hy, hfg.apply_apply_eq_zero])

/-- **Exactness at `M₃[pⁿ]`.** The kernel of the level map `M₃[pⁿ] → M₁ ⧸ (p)ⁿM₁` is the image
of `M₂[pⁿ]`. -/
theorem exact_levelMap_tateModuleLevelδ (n : ℕ) :
    Exact (TateModule.levelMap (p := p) g.toAddMonoidHom n) (tateModuleLevelδ p hfg hf hg n) := by
  intro x
  refine ⟨fun hx ↦ ?_, ?_⟩
  · -- lift `x` to `y`, write `pⁿ y = f z`; the class of `z` vanishes, so `z = pⁿ z'`, and
    -- `y - f z'` is a `pⁿ`-torsion lift of `x`
    obtain ⟨y, hy⟩ := hg x
    obtain ⟨z, hz⟩ := (hfg _).1 <| by
      rw [map_zsmul, hy]
      exact (mem_torsionBy_iff _ _).1 x.property
    rw [tateModuleLevelδ_eq p hfg hf hg x hy hz, Submodule.Quotient.mk_eq_zero,
      Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, ← Nat.cast_pow,
      Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨z', -, hz'⟩ := hx
    refine ⟨⟨y - f z', ?_⟩, Subtype.ext ?_⟩
    · exact (mem_torsionBy_iff _ _).2 (by rw [zsmul_sub, ← map_zsmul, hz', hz, sub_self])
    · simp [hy, hfg.apply_apply_eq_zero]
  · rintro ⟨w, rfl⟩
    rw [tateModuleLevelδ_eq p hfg hf hg _ (y := w)
      (by rw [TateModule.levelMap_apply, LinearMap.toAddMonoidHom_coe]) (z := 0)
      (by rw [map_zero, (mem_torsionBy_iff _ _).1 w.property]),
      Submodule.Quotient.mk_zero]

/-- The map from the Tate module of `M₃` to the completion of `M₁` vanishes on the image of the
Tate module of `M₂`. -/
@[simp]
theorem tateModuleδ_map (x : TateModule p M₂) :
    tateModuleδ p hfg hf hg (TateModule.map g.toAddMonoidHom x) = 0 :=
  AdicCompletion.ext fun n ↦ by
    rw [tateModuleδ_apply_val, TateModule.proj_map, AdicCompletion.val_zero_apply]
    exact (exact_levelMap_tateModuleLevelδ p hfg hf hg n _).2 ⟨_, rfl⟩

/-- **Exactness at `T_p M₃`.** If multiplication by `p` is surjective on `M₂` and the levels
`M₂[pⁿ]` are finite, the kernel of `T_p M₃ → M̂₁` is the image of `T_p M₂`. Finite-level
preimages exist by exactness at each level; compactness of `T_p M₂` makes them compatible. -/
theorem exact_map_tateModuleδ [∀ n, Finite (TateModuleLevel p M₂ n)]
    (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x) :
    Exact (TateModule.map (p := p) g.toAddMonoidHom) (tateModuleδ p hfg hf hg) := by
  intro y
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have hlevel (n : ℕ) :
        TateModule.proj n y ∈ Set.range (TateModule.levelMap g.toAddMonoidHom n) :=
      (exact_levelMap_tateModuleLevelδ p hfg hf hg n _).1 <| by
        simpa using congrArg (fun c : AdicCompletion _ M₁ ↦ c.val n) hy
    have htrans := TateModule.tateModuleTransition_surjective_of_surjective
      (by simpa only [natCast_zsmul] using hp)
    obtain ⟨x, hx⟩ := TateModule.exists_forall_proj_mem
      (fun n ↦ {w | TateModule.levelMap g.toAddMonoidHom n w = TateModule.proj n y})
      (fun n w hw ↦ by
        rw [Set.mem_ofPred_eq] at hw ⊢
        refine Subtype.ext ?_
        rw [← TateModule.proj_succ, TateModule.levelMap_apply, tateModuleTransition_apply,
          tateModuleTransition_apply, map_nsmul, ← TateModule.levelMap_apply, hw])
      fun n ↦ by
        obtain ⟨w, hw⟩ := hlevel n
        obtain ⟨x, rfl⟩ := TateModule.proj_surjective htrans n w
        exact ⟨x, hw⟩
    exact ⟨x, TateModule.ext fun n ↦ by rw [TateModule.proj_map]; exact hx n⟩
  · rintro ⟨x, rfl⟩
    exact tateModuleδ_map p hfg hf hg x

/-- **Surjectivity onto the completion.** If multiplication by `p` is surjective on `M₂` and the
levels `M₃[pⁿ]` are finite, every element of the `p`-adic completion of `M₁` comes from the Tate
module of `M₃`. -/
theorem surjective_tateModuleδ [∀ n, Finite (TateModuleLevel p M₃ n)]
    (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x) : Surjective (tateModuleδ p hfg hf hg) := by
  intro c
  -- `M₃` is a quotient of `M₂`, so multiplication by `p` is surjective on it too.
  have hp₃ : Surjective fun x : M₃ ↦ p • x := fun z ↦ by
    obtain ⟨y, rfl⟩ := hg z
    obtain ⟨w, hw⟩ := hp y
    refine ⟨g w, ?_⟩
    dsimp only
    rw [← map_nsmul, ← natCast_zsmul]
    exact congrArg g hw
  obtain ⟨x, hx⟩ := TateModule.exists_forall_proj_mem
    (fun n ↦ {w | tateModuleLevelδ p hfg hf hg n w = c.val n})
    (fun n w hw ↦ by
      rw [Set.mem_ofPred_eq] at hw ⊢
      rw [tateModuleLevelδ_transition, hw]
      exact c.property n.le_succ)
    fun n ↦ by
      obtain ⟨w, hw⟩ := surjective_tateModuleLevelδ p hfg hf hg hp n (c.val n)
      obtain ⟨x, rfl⟩ := TateModule.proj_surjective
        (TateModule.tateModuleTransition_surjective_of_surjective hp₃) n w
      exact ⟨x, hw⟩
  exact ⟨x, AdicCompletion.ext fun n ↦ by rw [tateModuleδ_apply_val]; exact hx n⟩

/-- **The cokernel of a Tate map.** If multiplication by `p` is surjective on `M₂` and the levels
of `M₂` and `M₃` are finite, the cokernel of `T_p M₂ → T_p M₃` is the `p`-adic completion of
`M₁`. -/
def tateModuleCokernelEquiv [∀ n, Finite (TateModuleLevel p M₂ n)]
    [∀ n, Finite (TateModuleLevel p M₃ n)] (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x) :
    TateModule p M₃ ⧸ (TateModule.map (p := p) g.toAddMonoidHom).range ≃+
      AdicCompletion (Ideal.span {(p : ℤ)}) M₁ :=
  (QuotientAddGroup.quotientAddEquivOfEq (AddSubgroup.ext fun y ↦
      (AddMonoidHom.mem_ker.trans (exact_map_tateModuleδ p hfg hf hg hp y)).symm)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (surjective_tateModuleδ p hfg hf hg hp))

/-- The cokernel equivalence sends the class of a Tate-module point to its image in the
completion. -/
@[simp]
theorem tateModuleCokernelEquiv_mk [∀ n, Finite (TateModuleLevel p M₂ n)]
    [∀ n, Finite (TateModuleLevel p M₃ n)] (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x)
    (y : TateModule p M₃) :
    tateModuleCokernelEquiv p hfg hf hg hp y = tateModuleδ p hfg hf hg y := by
  rw [tateModuleCokernelEquiv, AddEquiv.trans_apply, QuotientAddGroup.quotientAddEquivOfEq_mk]
  exact QuotientAddGroup.kerLift_mk _ _

end Level

section Finite

/-- **The `p`-adic completion of a finite abelian group** has `p ^ v_p(#M)` elements: it is the
quotient `M ⧸ pⁿM` for `n ≥ #M`, which has as many elements as the `p`-primary component
`M[pⁿ]`. -/
theorem natCard_adicCompletion_span_singleton (M : Type*) [AddCommGroup M] [Finite M] {p : ℕ}
    (hp : p.Prime) :
    Nat.card (AdicCompletion (Ideal.span {(p : ℤ)}) M) = p ^ (Nat.card M).factorization p := by
  set N := Nat.card M
  set φ : ℕ → M →+ M := fun n ↦ zsmulAddGroupHom ((p : ℤ) ^ n)
  -- `(p)ⁿ M` is the range of multiplication by `pⁿ`
  have hJ (n : ℕ) :
      (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ M).toAddSubgroup = (φ n).range := by
    ext x
    rw [Submodule.mem_toAddSubgroup, Ideal.span_singleton_pow,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp [φ]
  -- beyond `#M`, the kernel of multiplication by `pⁿ` is the `p`-primary component
  have hker {n : ℕ} (hn : N ≤ n) : Nat.card (φ n).ker = p ^ N.factorization p := by
    rw [← TauCeti.AddCommGroup.natCard_primaryComponent M hp]
    congr 2
    ext x
    simp only [AddMonoidHom.mem_ker, φ, zsmulAddGroupHom_apply, AddCommGroup.mem_primaryComponent]
    refine ⟨fun h ↦ ⟨n, by rwa [← Nat.cast_pow, natCast_zsmul] at h⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 (addOrderOf_dvd_of_nsmul_eq_zero hk)
    have hin : i ≤ n := ((Nat.lt_pow_self hp.one_lt).le.trans (hi ▸ addOrderOf_le_card)).trans hn
    rw [← Nat.cast_pow, natCast_zsmul, ← Nat.sub_add_cancel hin, pow_add, mul_nsmul, ← hi,
      smul_comm, addOrderOf_nsmul_eq_zero, smul_zero]
  -- so from `#M` on, `(p)ⁿ M` has index `#(φ n).ker`, independent of `n`
  have hindex {n : ℕ} (hn : N ≤ n) :
      (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ M).toAddSubgroup.index =
        p ^ N.factorization p := by
    rw [hJ, AddSubgroup.index_range, hker hn]
  -- the subgroups `(p)ⁿ M` are constant from `#M` on, since they all have the same index
  have hstab (m : ℕ) (hm : N ≤ m) : (Ideal.span {(p : ℤ)} ^ m • ⊤ : Submodule ℤ M) =
      Ideal.span {(p : ℤ)} ^ N • ⊤ := by
    refine Submodule.toAddSubgroup_injective <| AddSubgroup.eq_of_le_of_card_ge
      (pow_smul_top_le _ M hm) (le_of_eq ?_)
    have h₁ := AddSubgroup.card_mul_index
      (Ideal.span {(p : ℤ)} ^ N • ⊤ : Submodule ℤ M).toAddSubgroup
    have h₂ := AddSubgroup.card_mul_index
      (Ideal.span {(p : ℤ)} ^ m • ⊤ : Submodule ℤ M).toAddSubgroup
    rw [hindex le_rfl] at h₁
    rw [hindex hm] at h₂
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (h₁.trans h₂.symm)
  -- so the completion is the quotient at level `#M`; the quotient module and the quotient group
  -- by `(p)ᴺ M` have the same underlying type, which is what the closing `rfl` uses
  rw [Nat.card_congr (LinearEquiv.ofBijective _
    (AdicCompletion.eval_bijective_of_pow_smul_eq hstab)).toEquiv, ← hindex le_rfl,
    AddSubgroup.index_eq_card]
  rfl

end Finite

section Card

variable (p : ℕ) {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  {f : M₁ →ₗ[ℤ] M₂} {g : M₂ →ₗ[ℤ] M₃} (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)

include hfg hf hg in
/-- **The index of a Tate map.** If `M₁` is finite, multiplication by the prime `p` is surjective on
`M₂` and the levels `M₂[pⁿ]` are finite, the cokernel of `T_p M₂ → T_p M₃` has `p ^ v_p(#M₁)`
elements. -/
theorem natCard_tateModule_quotient_range_map [Finite M₁] [∀ n, Finite (TateModuleLevel p M₂ n)]
    (hp' : p.Prime) (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x) :
    Nat.card (TateModule p M₃ ⧸ (TateModule.map (p := p) g.toAddMonoidHom).range) =
      p ^ (Nat.card M₁).factorization p := by
  have (n : ℕ) : Finite (TateModuleLevel p M₃ n) := by
    let := Fintype.ofFinite (TateModuleLevel p M₂ n)
    have : Finite (M₁ ⧸ (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ M₁)) :=
      Finite.of_surjective _ (Submodule.mkQ_surjective _)
    let := Fintype.ofFinite (M₁ ⧸ (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ M₁))
    exact (AddGroup.fintypeOfKerLeRange (TateModule.levelMap (p := p) g.toAddMonoidHom n)
      (tateModuleLevelδ p hfg hf hg n)
      fun x hx ↦ (exact_levelMap_tateModuleLevelδ p hfg hf hg n x).1 hx).finite
  rw [Nat.card_congr (tateModuleCokernelEquiv p hfg hf hg hp).toEquiv,
    natCard_adicCompletion_span_singleton M₁ hp']

end Card

end TauCeti
