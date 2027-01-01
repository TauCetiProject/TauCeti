/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.BoundedPow
public import TauCeti.Algebra.Module.Torsion.TateModule.Snake
public import TauCeti.NumberTheory.Padics.TensorPrimaryComponent
public import TauCeti.RingTheory.AdicCompletion.PrimaryComponent
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.NumberTheory.Padics.Module

/-!
# The cokernel of the Tate map of a surjection with divisible source

Let `0 → M₁ → M₂ → M₃ → 0` be a short exact sequence of abelian groups and `p` a natural number.
Tate modules are left exact (`TauCeti.TateModule.exact_map`), and the connecting maps of the snake
lemma assemble into a map `δ : T_p M₃ → M̂₁` to the `p`-adic completion of `M₁`
(`TauCeti.tateModuleδ`). This file shows that when multiplication by `p` is surjective on `M₂`
and the torsion levels `M₁[pⁿ]` are finite, or the `p`-power torsion of `M₁` is bounded, the
sequence

`0 → T_p M₁ → T_p M₂ → T_p M₃ → M̂₁ → 0`

is exact. So the cokernel of `T_p M₂ → T_p M₃` is the `p`-adic completion of `M₁`. When `p` is prime
and `M₁` has finite exponent, this completion is the `p`-primary component `M₁[p^∞]`, and the
cokernel is isomorphic to `M₁[p^∞]` as a module over `ℤ_[p]`. For finite `M₁` it has
`p ^ v_p(#M₁)` elements.

This is the situation of an isogeny `β : A ⟶ B` of abelian varieties over a field and a prime `ℓ`
different from the characteristic. On the `ℓ`-power torsion points over a separable closure, `β`
is surjective with finite kernel and the source is `ℓ`-divisible, so the index of `T_ℓ β` is the
order of the `ℓ`-primary part of the kernel. That is how the `ℓ`-adic absolute values of the
degree of `β` and of the determinant of `T_ℓ β` are compared.

The inputs are exactness at each level (`TauCeti.exact_levelMap_tateModuleLevelδ`, read off from
`TauCeti.exact_torsionByMap_torsionByδ`) and the surjectivity of `δ`
(`TauCeti.surjective_tateModuleδ`), which needs no finiteness: divisibility of `M₂` lets the
representatives be divided by `p` one level at a time. Exactness at `T_p M₃` follows from
exactness at each level by `TauCeti.TateModule.mem_range_map_iff`, which needs the kernels of the
maps `M₂[pⁿ] → M₃[pⁿ]` to be finite: they are the images of the levels `M₁[pⁿ]`
(`TauCeti.TateModule.exact_levelMap`).
The size of the completion of a finite group is `TauCeti.natCard_adicCompletion_span_singleton`, and
the completion of a group of finite exponent is identified with its `p`-primary component by
`TauCeti.AddCommGroup.primaryComponentEquivAdicCompletion`.

## Main statements

* `TauCeti.exact_map_tateModuleδ`: if the levels `M₁[pⁿ]` are finite, the kernel of
  `δ : T_p M₃ → M̂₁` is the image of `T_p M₂`.
* `TauCeti.tateModuleCokernelEquiv`: the cokernel of `T_p M₂ → T_p M₃` is the `p`-adic
  completion of `M₁`.
* `TauCeti.TateModule.index_range_map`: for prime `p` and finite `M₁`, the image of
  `T_p M₂ → T_p M₃` has index `p ^ v_p(#M₁)`.
* `TauCeti.exact_map_tateModuleδ_of_hasBoundedPowTorsion`: the same exactness when the `p`-power
  torsion of `M₁` is bounded.
* `TauCeti.tateModulePrimaryδ`: for prime `p` and `M₁` of finite exponent, the connecting map as a
  `ℤ_[p]`-linear map `T_p M₃ → M₁[p^∞]`. Its value is characterized by
  `TauCeti.tateModulePrimaryδ_eq_iff`, and it is natural in the short exact sequence
  (`TauCeti.tateModulePrimaryδ_mapLinearMap`).
* `TauCeti.tateModuleCokernelEquivPrimaryComponent`: the cokernel of `T_p M₂ → T_p M₃` is
  `M₁[p^∞]`, as a module over `ℤ_[p]`.

## References

* J. S. Milne, *Abelian Varieties*, version 2.00 (2008), proof of Proposition 10.20.
-/

public noncomputable section

open Function Submodule

namespace TauCeti

section Level

variable (p : ℕ) {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  {f : M₁ →ₗ[ℤ] M₂} {g : M₂ →ₗ[ℤ] M₃} (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)

/-- **Exactness at `T_p M₃`.** If the levels `M₁[pⁿ]` are finite, the kernel of `T_p M₃ → M̂₁` is
the image of `T_p M₂`. -/
theorem exact_map_tateModuleδ [∀ n, Finite (TateModuleLevel p M₁ n)] :
    Exact (TateModule.map (p := p) g.toAddMonoidHom) (tateModuleδ p hfg hf hg) := by
  have (n : ℕ) : Finite (TateModule.levelMap (p := p) g.toAddMonoidHom n).ker := by
    rw [(TateModule.exact_levelMap (f := f.toAddMonoidHom) (g := g.toAddMonoidHom) hfg hf
      n).addMonoidHom_ker_eq]
    exact (Set.finite_range _).to_subtype
  intro y
  rw [← AddMonoidHom.coe_range, SetLike.mem_coe, TateModule.mem_range_map_iff,
    AdicCompletion.ext_iff]
  refine forall_congr' fun n ↦ ?_
  rw [tateModuleδ_apply_val, AdicCompletion.val_zero_apply]
  exact exact_levelMap_tateModuleLevelδ p hfg hf hg n _

/-- **Exactness at `T_p M₃` for bounded torsion.** If the `p`-power torsion of `M₁` is bounded, for
instance if `M₁` has finite exponent, the kernel of `T_p M₃ → M̂₁` is the image of `T_p M₂`. Here
the levels `M₁[pⁿ]` may be infinite, unlike in `TauCeti.exact_map_tateModuleδ`. -/
theorem exact_map_tateModuleδ_of_hasBoundedPowTorsion (hb : Module.HasBoundedPowTorsion M₁ p) :
    Exact (TateModule.map (p := p) g.toAddMonoidHom) (tateModuleδ p hfg hf hg) := by
  refine fun x ↦ ⟨fun h ↦ ?_, ?_⟩
  · -- choose `y n ∈ M₂[pⁿ]` above the `n`-th level of `x`; if `p ^ N` kills the `p`-power torsion
    -- of `M₁`, then the lifts `p ^ N • y (N + n)` of the levels of `x` are compatible
    have h' (n : ℕ) : ∃ y, g y = TateModule.proj n x ∧ f 0 = ((p ^ n : ℕ) : ℤ) • y := by
      rw [← tateModuleLevelδ_eq_mk_iff p hfg hf hg, ← tateModuleδ_apply_val, h,
        AdicCompletion.val_zero_apply, Submodule.Quotient.mk_zero]
    choose y hy hy0 using h'
    obtain ⟨N, hN⟩ := Module.hasBoundedPowTorsion_iff.mp hb
    simp only [natCast_zsmul, map_zero, eq_comm (a := (0 : M₂))] at hy0
    have hcomp (m : ℕ) : p • p ^ N • y (m + 1) = p ^ N • y m := by
      obtain ⟨z, hz⟩ := (hfg (p • y (m + 1) - y m)).1 <| by
        rw [map_sub, map_nsmul, hy, hy, ← tateModuleTransition_apply, TateModule.proj_succ,
          sub_self]
      have hzp : p ^ (m + 1) • z = 0 := hf <| by
        simp only [map_nsmul, hz, map_zero]
        linear_combination (norm := module) p • hy0 (m + 1) - p • hy0 m
      have hNz : p ^ N • (p • y (m + 1) - y m) = 0 := by
        rw [← hz, ← map_nsmul, hN z _ hzp, map_zero]
      linear_combination (norm := module) hNz
    refine ⟨TateModule.mk (fun n ↦ ⟨p ^ N • y (N + n), AddSubgroup.torsionBy.nsmul_iff.mpr ?_⟩)
      fun n ↦ Subtype.ext ?_, TateModule.ext fun n ↦ Subtype.ext ?_⟩
    · rw [smul_smul, ← pow_add, Nat.add_comm, hy0]
    · simpa only [tateModuleTransition_apply, Nat.add_assoc] using hcomp (N + n)
    · simp only [TateModule.proj_map, TateModule.levelMap_apply, TateModule.proj_mk,
        LinearMap.toAddMonoidHom_coe, map_nsmul, hy, Nat.add_comm N,
        ← TateModule.coe_proj_eq_pow_nsmul]
  · rintro ⟨y, rfl⟩
    exact tateModuleδ_map_eq_zero p hfg hf hg y

/-- **The cokernel of a Tate map.** If multiplication by `p` is surjective on `M₂` and the levels
`M₁[pⁿ]` are finite, the cokernel of `T_p M₂ → T_p M₃` is the `p`-adic completion of `M₁`: by
`TauCeti.exact_map_tateModuleδ` the image of `T_p M₂` is the kernel of the surjection
`TauCeti.surjective_tateModuleδ`. -/
def tateModuleCokernelEquiv [∀ n, Finite (TateModuleLevel p M₁ n)]
    (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x) :
    TateModule p M₃ ⧸ (TateModule.map (p := p) g.toAddMonoidHom).range ≃+
      AdicCompletion (Ideal.span {(p : ℤ)}) M₁ :=
  (QuotientAddGroup.quotientAddEquivOfEq
      (exact_map_tateModuleδ p hfg hf hg).addMonoidHom_ker_eq.symm).trans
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

section PrimaryComponent

variable (p : ℕ) [Fact p.Prime] {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
  [AddCommGroup M₃] [NeZero (AddMonoid.exponent M₁)] {f : M₁ →ₗ[ℤ] M₂} {g : M₂ →ₗ[ℤ] M₃}
  (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)

/-- **The connecting map to the primary component.** When `M₁` has finite exponent, its `p`-adic
completion is its `p`-primary component `M₁[p^∞]`, and the map `T_p M₃ → M̂₁` becomes a
`ℤ_[p]`-linear map `T_p M₃ → M₁[p^∞]`. -/
def tateModulePrimaryδ : TateModule p M₃ →ₗ[ℤ_[p]] AddCommGroup.primaryComponent M₁ p where
  toFun x := (AddCommGroup.primaryComponentEquivAdicCompletion p M₁
    (AddMonoid.exponent_ne_zero.mp (NeZero.ne _))).symm (tateModuleδ p hfg hf hg x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' c x := by
    simpa only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, RingHom.id_apply] using
      PadicInt.map_smul_of_isHausdorff ((AddCommGroup.primaryComponentEquivAdicCompletion p M₁
        (AddMonoid.exponent_ne_zero.mp (NeZero.ne _))).symm.toAddMonoidHom.comp
          (tateModuleδ p hfg hf hg)) c x

/-- The connecting map to the primary component is the map `T_p M₃ → M̂₁` followed by the inverse
of the equivalence `M₁[p^∞] ≃ M̂₁`. -/
theorem tateModulePrimaryδ_apply (x : TateModule p M₃) :
    tateModulePrimaryδ p hfg hf hg x = (AddCommGroup.primaryComponentEquivAdicCompletion p M₁
      (AddMonoid.exponent_ne_zero.mp (NeZero.ne _))).symm (tateModuleδ p hfg hf hg x) :=
  (rfl)

/-- The connecting map to the primary component, followed by the canonical map to the completion,
is the map `T_p M₃ → M̂₁`. -/
@[simp]
theorem of_tateModulePrimaryδ (x : TateModule p M₃) :
    AdicCompletion.of (Ideal.span {(p : ℤ)}) M₁ (tateModulePrimaryδ p hfg hf hg x) =
      tateModuleδ p hfg hf hg x := by
  rw [tateModulePrimaryδ_apply,
    AddCommGroup.of_coe_primaryComponentEquivAdicCompletion_symm_apply]

/-- **The value of the connecting map.** An element `z` of the `p`-primary component of `M₁` is the
image of `x ∈ T_p M₃` exactly when each level `xₙ` has a preimage `y` in `M₂` with `pⁿ y = f z`. -/
theorem tateModulePrimaryδ_eq_iff {x : TateModule p M₃} {z : AddCommGroup.primaryComponent M₁ p} :
    tateModulePrimaryδ p hfg hf hg x = z ↔
      ∀ n, ∃ y, g y = TateModule.proj n x ∧ f z = ((p ^ n : ℕ) : ℤ) • y := by
  simp only [tateModulePrimaryδ_apply, AddEquiv.symm_apply_eq,
    AddCommGroup.primaryComponentEquivAdicCompletion_apply, AdicCompletion.ext_iff,
    tateModuleδ_apply_val, AdicCompletion.of_apply, Submodule.mkQ_apply,
    tateModuleLevelδ_eq_mk_iff]

/-- The connecting map to the primary component vanishes on the image of the Tate module of
`M₂`. -/
@[simp]
theorem tateModulePrimaryδ_map_eq_zero (x : TateModule p M₂) :
    tateModulePrimaryδ p hfg hf hg (TateModule.map g.toAddMonoidHom x) = 0 := by
  rw [tateModulePrimaryδ_apply, tateModuleδ_map_eq_zero, map_zero]

/-- If multiplication by `p` is surjective on `M₂`, the connecting map to the primary component is
surjective. -/
theorem surjective_tateModulePrimaryδ (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x) :
    Surjective (tateModulePrimaryδ p hfg hf hg) := fun z ↦ by
  obtain ⟨x, hx⟩ := surjective_tateModuleδ p hfg hf hg hp
    (AddCommGroup.primaryComponentEquivAdicCompletion p M₁
      (AddMonoid.exponent_ne_zero.mp (NeZero.ne _)) z)
  exact ⟨x, by rw [tateModulePrimaryδ_apply, hx, AddEquiv.symm_apply_apply]⟩

/-- **Exactness at `T_p M₃` for `M₁` of finite exponent.** The kernel of the connecting map to the
primary component is the image of `T_p M₂`. -/
theorem ker_tateModulePrimaryδ :
    LinearMap.ker (tateModulePrimaryδ p hfg hf hg) =
      LinearMap.range (TateModule.mapLinearMap (p := p) g.toAddMonoidHom) := by
  ext x
  rw [LinearMap.mem_ker, tateModulePrimaryδ_apply, EmbeddingLike.map_eq_zero_iff,
    exact_map_tateModuleδ_of_hasBoundedPowTorsion p hfg hf hg
      ((AddMonoid.exponent_ne_zero.mp (NeZero.ne _)).hasBoundedPowTorsion p)]
  simp only [Set.mem_range, LinearMap.mem_range, TateModule.mapLinearMap_apply]

/-- **The cokernel of a Tate map is a primary component.** Let `0 → M₁ → M₂ → M₃ → 0` be exact,
with `M₁` of finite exponent and multiplication by `p` surjective on `M₂`. Then the cokernel of
`T_p M₂ → T_p M₃` is the `p`-primary component of `M₁`, as a module over `ℤ_[p]`. -/
def tateModuleCokernelEquivPrimaryComponent
    (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x) :
    (TateModule p M₃ ⧸ LinearMap.range (TateModule.mapLinearMap (p := p) g.toAddMonoidHom))
      ≃ₗ[ℤ_[p]] AddCommGroup.primaryComponent M₁ p :=
  (Submodule.quotEquivOfEq _ _ (ker_tateModulePrimaryδ p hfg hf hg).symm).trans
    ((tateModulePrimaryδ p hfg hf hg).quotKerEquivOfSurjective
      (surjective_tateModulePrimaryδ p hfg hf hg hp))

/-- The equivalence is induced by the connecting map to the primary component. -/
@[simp]
theorem tateModuleCokernelEquivPrimaryComponent_mk
    (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x) (x : TateModule p M₃) :
    tateModuleCokernelEquivPrimaryComponent p hfg hf hg hp (Submodule.Quotient.mk x) =
      tateModulePrimaryδ p hfg hf hg x := by
  rw [tateModuleCokernelEquivPrimaryComponent, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

variable {N₁ N₂ N₃ : Type*} [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃]
  [NeZero (AddMonoid.exponent N₁)] {f' : N₁ →ₗ[ℤ] N₂} {g' : N₂ →ₗ[ℤ] N₃} {α : M₁ →ₗ[ℤ] N₁}
  {β : M₂ →ₗ[ℤ] N₂} {γ : M₃ →+ N₃}

/-- **Naturality of the connecting map to the primary component** in the short exact sequence. -/
theorem tateModulePrimaryδ_mapLinearMap (hfg' : Exact f' g') (hf' : Injective f')
    (hg' : Surjective g') (hαβ : ∀ z, β (f z) = f' (α z)) (hβγ : ∀ y, γ (g y) = g' (β y))
    (x : TateModule p M₃) :
    tateModulePrimaryδ p hfg' hf' hg' (TateModule.mapLinearMap γ x) =
      α.toAddMonoidHom.primaryComponentLinearMap p (tateModulePrimaryδ p hfg hf hg x) := by
  simp [tateModulePrimaryδ_apply, AddEquiv.symm_apply_eq, TateModule.mapLinearMap_apply,
    tateModuleδ_map p hfg hf hg hfg' hf' hg' hαβ hβγ, ← AdicCompletion.map_of]

end PrimaryComponent

end TauCeti
