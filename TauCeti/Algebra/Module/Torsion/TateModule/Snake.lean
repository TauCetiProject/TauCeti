/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import TauCeti.Algebra.Module.Torsion.TateModule.Adic
public import TauCeti.NumberTheory.Padics.PadicInt.AdicCompletion

/-!
# The Tate module of the cokernel of a short exact sequence

Let `0 → M₁ → M₂ → M₃ → 0` be a short exact sequence of abelian groups. The connecting maps
`M₃[pⁿ] → M₁ ⧸ pⁿM₁` of the snake lemma (`TauCeti.torsionByδ`) are compatible with the transition
maps: multiplication by `p` on `M₃[pⁿ⁺¹] → M₃[pⁿ]` corresponds to reduction
`M₁ ⧸ pⁿ⁺¹M₁ → M₁ ⧸ pⁿM₁` (`TauCeti.tateModuleLevelδ_transition`). Passing to the inverse limit
gives a map from the `p`-adic Tate module `TauCeti.TateModule p M₃` to the `p`-adic completion of
`M₁`. If multiplication by `p` is bijective on `M₂`, every level map is bijective, and the Tate
module of `M₃` is the `p`-adic completion of `M₁` (`TauCeti.tateModuleδEquiv`), and for finitely
generated `M₁` it is `ℤ^_p ⊗ M₁`, `ℤ^_p` the `p`-adic completion of `ℤ`
(`TauCeti.tateModuleδEquivTensor`). For a lattice `M₁` in a real vector space `M₂` this computes
the Tate module of the torus `M₃`.

The maps to the completion are those of the `ϖ`-adic Tate module for `ϖ = p` in `ℤ`
(`TauCeti.adicTateModuleδ`, `TauCeti.adicTateModuleδEquiv`), transported along
`TauCeti.adicTateModule.addEquivTateModule`.

Both identifications are additive equivalences, with targets Mathlib's `AdicCompletion` for the
ideal `(p)` of `ℤ`. For prime `p` the map to the completion is semilinear along
`ℤ_[p] ≃ ℤ^_p` (`TauCeti.tateModuleδ_smul`), and for finitely generated `M₁` the Tate module of
`M₃` is `ℤ_[p] ⊗ M₁` as a `ℤ_[p]`-module (`TauCeti.tateModuleδPadicEquiv`). All these maps are
natural in the short exact sequence (`TauCeti.tateModuleLevelδ_levelMap`,
`TauCeti.tateModuleδ_map`, `TauCeti.tateModuleδPadicEquiv_mapLinearMap`).

## Main definitions

* `TauCeti.tateModuleLevelδ`: the connecting map `M₃[pⁿ] → M₁ ⧸ (p)ⁿM₁`.
* `TauCeti.tateModuleδ`: the map `T_p M₃ → lim M₁ ⧸ pⁿM₁` assembled from the level maps.
* `TauCeti.tateModuleδEquiv`: `T_p M₃ ≃ lim M₁ ⧸ pⁿM₁`, the `p`-adic completion, when
  multiplication by `p` is bijective on `M₂`.
* `TauCeti.tateModuleδEquivTensor`: `T_p M₃ ≃ ℤ^_p ⊗ M₁` for finitely generated `M₁`, when
  multiplication by `p` is bijective on `M₂`.
* `TauCeti.tateModuleδPadicEquiv`: `T_p M₃ ≃ₗ[ℤ_[p]] ℤ_[p] ⊗ M₁` for prime `p` and finitely
  generated `M₁`, when multiplication by `p` is bijective on `M₂`.

## Main statements

* `TauCeti.tateModuleLevelδ_eq`: if `g y = x` and `f z = pⁿ y`, the class of `x` goes to the class
  of `z`. Conversely, `x` goes to the class of `z` only if there is such a `y`
  (`TauCeti.tateModuleLevelδ_eq_mk_iff`).
* `TauCeti.tateModuleLevelδ_transition`: multiplication by `p` on torsion corresponds to reduction.
* `TauCeti.exact_levelMap_tateModuleLevelδ`: the kernel of the level map `M₃[pⁿ] → M₁ ⧸ (p)ⁿM₁`
  is the image of `M₂[pⁿ]`.
* `TauCeti.tateModuleδ_map_eq_zero`: the map to the completion vanishes on the image of `T_p M₂`.
* `TauCeti.exact_map_tateModuleδ_of_hasBoundedPowTorsion`: if the `p`-power torsion of `M₁` is
  bounded, the kernel of the map to the completion is the image of `T_p M₂`.
* `TauCeti.surjective_tateModuleLevelδ`, `TauCeti.surjective_tateModuleδ`: when multiplication
  by `p` is surjective on `M₂`, each level map and the map to the completion are surjective.
* `TauCeti.bijective_tateModuleLevelδ`: each level map is bijective when multiplication by `p` is
  bijective on `M₂`.
* `TauCeti.tateModuleδ_smul`: for prime `p`, the map to the completion sends `a • x` to
  `a • δ x`, with `a ∈ ℤ_[p]` acting on the completion through `ℤ_[p] ≃ ℤ^_p`.
* `TauCeti.coe_proj_tateModuleδPadicEquiv_symm_one_tmul`: `1 ⊗ z` comes from the compatible
  family of the points `g yₙ` with `pⁿ yₙ = f z`.
* `TauCeti.tateModuleδPadicEquiv_mapLinearMap`: a morphism of short exact sequences acts on
  `ℤ_[p] ⊗ M₁` by the base change of its first component.
-/

public noncomputable section

open Function Submodule

open scoped Pointwise TensorProduct

namespace TauCeti

section Level

variable (p : ℕ) {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  {f : M₁ →ₗ[ℤ] M₂} {g : M₂ →ₗ[ℤ] M₃} (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)

/-- `M₃[pⁿ]`, as a level of the `p`-adic Tate module and as the torsion submodule for the power
`(p : ℤ) ^ n` in `ℤ`. -/
private def levelEquivTorsionBy (M₃ : Type*) [AddCommGroup M₃] (n : ℕ) :
    TateModuleLevel p M₃ n ≃+ torsionBy ℤ M₃ ((p : ℤ) ^ n) :=
  (LinearEquiv.ofEq (torsionBy ℤ M₃ ((p ^ n : ℕ) : ℤ)) _ (by rw [Nat.cast_pow])).toAddEquiv

private theorem coe_levelEquivTorsionBy {n : ℕ} (x : TateModuleLevel p M₃ n) :
    (levelEquivTorsionBy p M₃ n x : M₃) = x :=
  (rfl)

/-- The connecting map `M₃[pⁿ] → M₁ ⧸ (p)ⁿM₁` of a short exact sequence `0 → M₁ → M₂ → M₃ → 0`,
with the target written as the `n`-th level of the `p`-adic completion of `M₁`: the map
`TauCeti.adicTateModuleLevelδ` for `p ∈ ℤ`. -/
def tateModuleLevelδ (n : ℕ) :
    TateModuleLevel p M₃ n →+ M₁ ⧸ (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ M₁) :=
  (adicTateModuleLevelδ (p : ℤ) hfg hf hg n).toAddMonoidHom.comp
    (levelEquivTorsionBy p M₃ n).toAddMonoidHom

private theorem tateModuleLevelδ_apply {n : ℕ} (x : TateModuleLevel p M₃ n) :
    tateModuleLevelδ p hfg hf hg n x =
      adicTateModuleLevelδ (p : ℤ) hfg hf hg n (levelEquivTorsionBy p M₃ n x) :=
  (rfl)

/-- The level map sends `g y` with `pⁿ y = f z` to the class of `z`. -/
theorem tateModuleLevelδ_eq {n : ℕ} (x : TateModuleLevel p M₃ n) {y : M₂} (hy : g y = x)
    {z : M₁} (hz : f z = ((p ^ n : ℕ) : ℤ) • y) :
    tateModuleLevelδ p hfg hf hg n x = Submodule.Quotient.mk z := by
  rw [tateModuleLevelδ_apply, adicTateModuleLevelδ_eq (p : ℤ) hfg hf hg _
    (by rw [hy, coe_levelEquivTorsionBy]) (by rw [hz, Nat.cast_pow])]

/-- **The value of the level map.** The level map sends `x ∈ M₃[pⁿ]` to the class of `z ∈ M₁`
exactly when `x` has a preimage `y` in `M₂` with `pⁿ y = f z`. -/
theorem tateModuleLevelδ_eq_mk_iff {n : ℕ} {x : TateModuleLevel p M₃ n} {z : M₁} :
    tateModuleLevelδ p hfg hf hg n x = Submodule.Quotient.mk z ↔
      ∃ y, g y = x ∧ f z = ((p ^ n : ℕ) : ℤ) • y := by
  simp only [tateModuleLevelδ_apply, adicTateModuleLevelδ_eq_mk_iff, coe_levelEquivTorsionBy,
    Nat.cast_pow]

/-- **Compatibility with the transition maps.** Multiplication by `p` on `M₃[pⁿ⁺¹] → M₃[pⁿ]`
corresponds to reduction `M₁ ⧸ (p)ⁿ⁺¹M₁ → M₁ ⧸ (p)ⁿM₁`. -/
theorem tateModuleLevelδ_transition (n : ℕ) (x : TateModuleLevel p M₃ (n + 1)) :
    tateModuleLevelδ p hfg hf hg n (tateModuleTransition p M₃ n x) =
      factorPow (Ideal.span {(p : ℤ)}) M₁ n.le_succ (tateModuleLevelδ p hfg hf hg (n + 1) x) := by
  rw [tateModuleLevelδ_apply, tateModuleLevelδ_apply]
  refine adicTateModuleLevelδ_eq_factorPow_of_eq_smul (p : ℤ) hfg hf hg _ _ ?_
  rw [coe_levelEquivTorsionBy, coe_levelEquivTorsionBy, tateModuleTransition_apply, natCast_zsmul]

/-- **Exactness at `M₃[pⁿ]`.** The kernel of the level map `M₃[pⁿ] → M₁ ⧸ (p)ⁿM₁` is the image
of `M₂[pⁿ]`. -/
theorem exact_levelMap_tateModuleLevelδ (n : ℕ) :
    Exact (TateModule.levelMap (p := p) g.toAddMonoidHom n) (tateModuleLevelδ p hfg hf hg n) := by
  intro x
  rw [tateModuleLevelδ_apply, exact_torsionByMap_adicTateModuleLevelδ (p : ℤ) hfg hf hg n,
    Set.mem_range, (levelEquivTorsionBy p M₂ n).surjective.exists]
  refine exists_congr fun y ↦ ?_
  rw [Subtype.ext_iff, Subtype.ext_iff, coe_torsionByMap_apply, coe_levelEquivTorsionBy,
    coe_levelEquivTorsionBy, TateModule.levelMap_apply, LinearMap.toAddMonoidHom_coe]

/-- When multiplication by `p` is surjective on `M₂`, each level map `M₃[pⁿ] → M₁ ⧸ (p)ⁿM₁` is
surjective. -/
theorem surjective_tateModuleLevelδ (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x) (n : ℕ) :
    Surjective (tateModuleLevelδ p hfg hf hg n) :=
  (surjective_adicTateModuleLevelδ (p : ℤ) hfg hf hg hp n).comp
    (levelEquivTorsionBy p M₃ n).surjective

/-- When multiplication by `p` is bijective on `M₂`, each level map `M₃[pⁿ] → M₁ ⧸ (p)ⁿM₁` is
bijective. -/
theorem bijective_tateModuleLevelδ (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x) (n : ℕ) :
    Bijective (tateModuleLevelδ p hfg hf hg n) :=
  (bijective_adicTateModuleLevelδ (p : ℤ) hfg hf hg hp n).comp
    (levelEquivTorsionBy p M₃ n).bijective

/-- The `p`-adic Tate module as the `ϖ`-adic Tate module for `ϖ = p` in `ℤ`. -/
private def equivAdicTateModule (M₃ : Type*) [AddCommGroup M₃] :
    TateModule p M₃ ≃+ adicTateModule (p : ℤ) M₃ :=
  (adicTateModule.addEquivTateModule (u := 1) (e := 1)
    (by rw [Units.val_one, one_mul, pow_one]) one_pos).symm

private theorem proj_equivAdicTateModule (x : TateModule p M₃) (n : ℕ) :
    adicTateModule.proj n (equivAdicTateModule p M₃ x) =
      levelEquivTorsionBy p M₃ n (TateModule.proj n x) :=
  Subtype.ext <| by
    rw [adicTateModule.coe_proj, equivAdicTateModule,
      adicTateModule.coe_limπ_addEquivTateModule_symm, coe_levelEquivTorsionBy]
    simp

/-- The map from the `p`-adic Tate module of `M₃` to the `p`-adic completion of `M₁`, assembled
from the level maps: the map `TauCeti.adicTateModuleδ` for `p ∈ ℤ`. -/
def tateModuleδ : TateModule p M₃ →+ AdicCompletion (Ideal.span {(p : ℤ)}) M₁ :=
  (adicTateModuleδ (p : ℤ) hfg hf hg).toAddMonoidHom.comp
    (equivAdicTateModule p M₃).toAddMonoidHom

private theorem tateModuleδ_apply (x : TateModule p M₃) :
    tateModuleδ p hfg hf hg x = adicTateModuleδ (p : ℤ) hfg hf hg (equivAdicTateModule p M₃ x) :=
  (rfl)

/-- The `n`-th component of the image of a Tate-module point is the image of its `n`-th level. -/
@[simp]
theorem tateModuleδ_apply_val (x : TateModule p M₃) (n : ℕ) :
    (tateModuleδ p hfg hf hg x).val n = tateModuleLevelδ p hfg hf hg n (TateModule.proj n x) := by
  rw [tateModuleLevelδ_apply, ← proj_equivAdicTateModule]
  exact adicTateModuleδ_apply_val (p : ℤ) hfg hf hg _ n

/-- The map from the Tate module of `M₃` to the completion of `M₁` vanishes on the image of the
Tate module of `M₂`. -/
@[simp]
theorem tateModuleδ_map_eq_zero (x : TateModule p M₂) :
    tateModuleδ p hfg hf hg (TateModule.map g.toAddMonoidHom x) = 0 :=
  AdicCompletion.ext fun n ↦ by
    rw [tateModuleδ_apply_val, TateModule.proj_map, AdicCompletion.val_zero_apply]
    exact (exact_levelMap_tateModuleLevelδ p hfg hf hg n _).2 ⟨_, rfl⟩

/-- **Exactness at `T_p M₃` for bounded torsion.** If the `p`-power torsion of `M₁` is bounded, for
instance if `M₁` has finite exponent, the kernel of `T_p M₃ → M̂₁` is the image of `T_p M₂`. Here
the levels `M₁[pⁿ]` may be infinite; for finite levels see `TauCeti.exact_map_tateModuleδ`. This is
`TauCeti.adicTateModuleδ_eq_zero_iff_of_hasBoundedPowTorsion` for `p ∈ ℤ`. -/
theorem exact_map_tateModuleδ_of_hasBoundedPowTorsion (hb : Module.HasBoundedPowTorsion M₁ p) :
    Exact (TateModule.map (p := p) g.toAddMonoidHom) (tateModuleδ p hfg hf hg) := by
  intro x
  rw [tateModuleδ_apply, adicTateModuleδ_eq_zero_iff_of_hasBoundedPowTorsion (p : ℤ) hfg hf hg
      (Module.hasBoundedPowTorsion_natCast_iff.mpr hb), Set.mem_range,
    (equivAdicTateModule p M₂).surjective.exists]
  refine exists_congr fun y ↦ ?_
  simp only [proj_equivAdicTateModule, coe_levelEquivTorsionBy, TateModule.ext_iff,
    Subtype.ext_iff, TateModule.proj_map, TateModule.levelMap_apply, LinearMap.toAddMonoidHom_coe]

/-- **Surjectivity onto the completion.** If multiplication by `p` is surjective on `M₂`, every
element of the `p`-adic completion of `M₁` comes from the Tate module of `M₃`. -/
theorem surjective_tateModuleδ (hp : Surjective fun x : M₂ ↦ (p : ℤ) • x) :
    Surjective (tateModuleδ p hfg hf hg) :=
  (surjective_adicTateModuleδ (p : ℤ) hfg hf hg hp).comp (equivAdicTateModule p M₃).surjective

/-- When multiplication by `p` is bijective on `M₂`, the map from the Tate module of `M₃` to the
`p`-adic completion of `M₁` is bijective. -/
theorem bijective_tateModuleδ (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x) :
    Bijective (tateModuleδ p hfg hf hg) :=
  (bijective_adicTateModuleδ (p : ℤ) hfg hf hg hp).comp (equivAdicTateModule p M₃).bijective

/-- **The Tate module of a cokernel.** When multiplication by `p` is bijective on `M₂`, the
`p`-adic Tate module of `M₃` is the `p`-adic completion `lim M₁ ⧸ pⁿM₁` of `M₁`: a compatible
family of torsion points `g yₙ` with `pⁿ yₙ = f zₙ` goes to the family of classes of the `zₙ`. -/
def tateModuleδEquiv (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x) :
    TateModule p M₃ ≃+ AdicCompletion (Ideal.span {(p : ℤ)}) M₁ :=
  (equivAdicTateModule p M₃).trans (adicTateModuleδEquiv (p : ℤ) hfg hf hg hp).toAddEquiv

/-- The equivalence is the map assembled from the level maps. -/
@[simp]
theorem tateModuleδEquiv_apply (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x) (x : TateModule p M₃) :
    tateModuleδEquiv p hfg hf hg hp x = tateModuleδ p hfg hf hg x :=
  adicTateModuleδEquiv_apply (p : ℤ) hfg hf hg hp _

/-- The inverse equivalence sends a compatible family of classes to the Tate-module point whose
`n`-th level is sent to the `n`-th class. -/
@[simp]
theorem tateModuleLevelδ_proj_tateModuleδEquiv_symm (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x)
    (c : AdicCompletion (Ideal.span {(p : ℤ)}) M₁) (n : ℕ) :
    tateModuleLevelδ p hfg hf hg n (TateModule.proj n ((tateModuleδEquiv p hfg hf hg hp).symm c)) =
      c.val n := by
  rw [tateModuleLevelδ_apply, ← proj_equivAdicTateModule, tateModuleδEquiv,
    AddEquiv.symm_trans_apply, AddEquiv.apply_symm_apply]
  exact adicTateModuleLevelδ_proj_adicTateModuleδEquiv_symm (p : ℤ) hfg hf hg hp c n

/-- The `n`-th level of the inverse image of `c` is the torsion point that the level map sends to
the `n`-th class of `c`. -/
theorem proj_tateModuleδEquiv_symm_eq_of_tateModuleLevelδ_eq
    (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x) (c : AdicCompletion (Ideal.span {(p : ℤ)}) M₁)
    {n : ℕ} {y : TateModuleLevel p M₃ n} (hy : tateModuleLevelδ p hfg hf hg n y = c.val n) :
    TateModule.proj n ((tateModuleδEquiv p hfg hf hg hp).symm c) = y :=
  (bijective_tateModuleLevelδ p hfg hf hg hp n).1 <| by
    rw [tateModuleLevelδ_proj_tateModuleδEquiv_symm, hy]

end Level

section Finite

variable (p : ℕ) {M₁ : Type} {M₂ M₃ : Type*} [AddCommGroup M₁] [Module.Finite ℤ M₁]
  [AddCommGroup M₂] [AddCommGroup M₃] {f : M₁ →ₗ[ℤ] M₂} {g : M₂ →ₗ[ℤ] M₃} (hfg : Exact f g)
  (hf : Injective f) (hg : Surjective g)

/-- **The Tate module of a cokernel as `ℤ^_p ⊗ M₁`.** For finitely generated `M₁`, when
multiplication by `p` is bijective on `M₂`, the `p`-adic Tate module of `M₃` is `ℤ^_p ⊗ M₁`, with
`ℤ^_p` the `p`-adic completion of `ℤ`, through Mathlib's
`AdicCompletion.ofTensorProductEquivOfFiniteNoetherian`. -/
def tateModuleδEquivTensor (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x) :
    TateModule p M₃ ≃+ AdicCompletion (Ideal.span {(p : ℤ)}) ℤ ⊗[ℤ] M₁ :=
  (tateModuleδEquiv p hfg hf hg hp).trans
    (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian (Ideal.span {(p : ℤ)})
      M₁).toAddEquiv.symm

/-- Mathlib's `AdicCompletion.ofTensorProduct` turns the tensor form back into the `p`-adic
completion form of the equivalence. -/
@[simp]
theorem ofTensorProduct_tateModuleδEquivTensor (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x)
    (x : TateModule p M₃) :
    AdicCompletion.ofTensorProduct (Ideal.span {(p : ℤ)}) M₁
        (tateModuleδEquivTensor p hfg hf hg hp x) =
      tateModuleδEquiv p hfg hf hg hp x :=
  (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian (Ideal.span {(p : ℤ)})
    M₁).apply_symm_apply _

end Finite

section Padic

variable (p : ℕ) [Fact p.Prime] {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
  [AddCommGroup M₃] {f : M₁ →ₗ[ℤ] M₂} {g : M₂ →ₗ[ℤ] M₃} (hfg : Exact f g) (hf : Injective f)
  (hg : Surjective g)

/-- **The map to the completion is `ℤ_[p]`-semilinear.** It sends `a • x` to `a • δ x`, where
`a ∈ ℤ_[p]` acts on the `p`-adic completion of `M₁` through `ℤ_[p] ≃ ℤ^_p`
(`PadicInt.adicCompletionRingEquiv`). -/
@[simp]
theorem tateModuleδ_smul (a : ℤ_[p]) (x : TateModule p M₃) :
    tateModuleδ p hfg hf hg (a • x) =
      PadicInt.adicCompletionRingEquiv p a • tateModuleδ p hfg hf hg x := by
  refine AdicCompletion.ext fun n ↦ ?_
  simp only [tateModuleδ_apply_val, TateModule.proj_smul, AdicCompletion.smul_eval,
    AdicCompletion.val_smul_eq_evalₐ_smul, PadicInt.evalₐ_adicCompletionRingEquiv]
  generalize PadicInt.toZModPow n a = c
  rw [← ZMod.intCast_zmod_cast c, map_intCast, Int.cast_smul_eq_zsmul, map_zsmul]
  -- the integer `c.cast` acts on `M₁ ⧸ (p)ⁿM₁` through its residue in `ℤ ⧸ (p)ⁿ`
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _
    (tateModuleLevelδ p hfg hf hg n (TateModule.proj n x))
  rw [← hz, ← map_intCast (Ideal.Quotient.mk (Ideal.span {(p : ℤ)} ^ n))]
  exact AdicCompletion.mk_smul_mk _ _ _

end Padic

section PadicFinite

variable (p : ℕ) [Fact p.Prime] {M₁ : Type} {M₂ M₃ : Type*} [AddCommGroup M₁]
  [Module.Finite ℤ M₁] [AddCommGroup M₂] [AddCommGroup M₃] {f : M₁ →ₗ[ℤ] M₂} {g : M₂ →ₗ[ℤ] M₃}
  (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)

/-- **The Tate module of a cokernel as `ℤ_[p] ⊗ M₁`, `ℤ_[p]`-linearly.** For prime `p` and
finitely generated `M₁`, when multiplication by `p` is bijective on `M₂`, the `p`-adic Tate module
of `M₃` is `ℤ_[p] ⊗ M₁` as a `ℤ_[p]`-module: `TauCeti.tateModuleδEquiv` followed by the inverse of
`PadicInt.tensorAdicCompletionEquiv`. -/
def tateModuleδPadicEquiv (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x) :
    TateModule p M₃ ≃ₗ[ℤ_[p]] ℤ_[p] ⊗[ℤ] M₁ :=
  ((tateModuleδEquiv p hfg hf hg hp).trans
      (PadicInt.tensorAdicCompletionEquiv p M₁).toAddEquiv.symm).toLinearEquiv
    fun a x ↦ (PadicInt.tensorAdicCompletionEquiv p M₁).injective <| by
      simp

/-- `PadicInt.tensorAdicCompletionEquiv` turns the tensor form back into the `p`-adic completion
form of the equivalence. -/
@[simp]
theorem tensorAdicCompletionEquiv_tateModuleδPadicEquiv (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x)
    (x : TateModule p M₃) :
    PadicInt.tensorAdicCompletionEquiv p M₁ (tateModuleδPadicEquiv p hfg hf hg hp x) =
      tateModuleδEquiv p hfg hf hg hp x :=
  (PadicInt.tensorAdicCompletionEquiv p M₁).apply_symm_apply _

/-- The inverse equivalence is `PadicInt.tensorAdicCompletionEquiv` followed by the inverse of
`TauCeti.tateModuleδEquiv`. -/
theorem tateModuleδPadicEquiv_symm_apply (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x)
    (t : ℤ_[p] ⊗[ℤ] M₁) :
    (tateModuleδPadicEquiv p hfg hf hg hp).symm t =
      (tateModuleδEquiv p hfg hf hg hp).symm (PadicInt.tensorAdicCompletionEquiv p M₁ t) := by
  rw [LinearEquiv.symm_apply_eq]
  apply (PadicInt.tensorAdicCompletionEquiv p M₁).injective
  simp

/-- **The Tate-module point of `1 ⊗ z`**: its `n`-th level is `g y`, for any `y` with
`pⁿ y = f z`. -/
theorem coe_proj_tateModuleδPadicEquiv_symm_one_tmul (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x)
    (z : M₁) {n : ℕ} {y : M₂} (hy : f z = ((p ^ n : ℕ) : ℤ) • y) :
    (TateModule.proj n ((tateModuleδPadicEquiv p hfg hf hg hp).symm (1 ⊗ₜ z)) : M₃) = g y := by
  have hmem : g y ∈ AddSubgroup.torsionBy M₃ ((p ^ n : ℕ) : ℤ) :=
    (mem_torsionBy_iff _ _).2 <| by rw [← map_smul, ← hy, hfg.apply_apply_eq_zero]
  rw [tateModuleδPadicEquiv_symm_apply,
    proj_tateModuleδEquiv_symm_eq_of_tateModuleLevelδ_eq p hfg hf hg hp _ (y := ⟨g y, hmem⟩)]
  rw [tateModuleLevelδ_eq p hfg hf hg _ rfl hy, PadicInt.tensorAdicCompletionEquiv_tmul, map_one,
    one_smul, AdicCompletion.of_apply, Submodule.mkQ_apply]

end PadicFinite

section Naturality

variable {M₁ M₂ M₃ N₁ N₂ N₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃] {f : M₁ →ₗ[ℤ] M₂} {g : M₂ →ₗ[ℤ] M₃}
  {f' : N₁ →ₗ[ℤ] N₂} {g' : N₂ →ₗ[ℤ] N₃} {α : M₁ →ₗ[ℤ] N₁} {β : M₂ →ₗ[ℤ] N₂} {γ : M₃ →+ N₃}

/-- **Naturality of the level maps.** For a morphism `(α, β, γ)` of short exact sequences, the
map `M₃[pⁿ] → N₃[pⁿ]` induced by `γ` corresponds to the map `M₁ ⧸ (p)ⁿM₁ → N₁ ⧸ (p)ⁿN₁` induced by
`α`. -/
theorem tateModuleLevelδ_levelMap (p : ℕ) (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)
    (hfg' : Exact f' g') (hf' : Injective f') (hg' : Surjective g') (hαβ : ∀ z, β (f z) = f' (α z))
    (hβγ : ∀ y, γ (g y) = g' (β y)) (n : ℕ) (x : TateModuleLevel p M₃ n) :
    tateModuleLevelδ p hfg' hf' hg' n (TateModule.levelMap γ n x) =
      α.reduceModIdeal (Ideal.span {(p : ℤ)} ^ n) (tateModuleLevelδ p hfg hf hg n x) := by
  obtain ⟨y, hy⟩ := hg x
  obtain ⟨z, hz⟩ := (hfg (((p ^ n : ℕ) : ℤ) • y)).1 <| by
    rw [map_smul, hy]
    exact (mem_torsionBy_iff _ _).1 x.property
  rw [tateModuleLevelδ_eq p hfg hf hg x hy hz,
    tateModuleLevelδ_eq p hfg' hf' hg' _ (y := β y) (z := α z)
      (by rw [TateModule.levelMap_apply, ← hy, hβγ]) (by rw [← hαβ, hz, map_smul]),
    LinearMap.reduceModIdeal_apply]

/-- **Naturality of the map to the completion** in the short exact sequence. -/
theorem tateModuleδ_map (p : ℕ) (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)
    (hfg' : Exact f' g') (hf' : Injective f') (hg' : Surjective g') (hαβ : ∀ z, β (f z) = f' (α z))
    (hβγ : ∀ y, γ (g y) = g' (β y)) (x : TateModule p M₃) :
    tateModuleδ p hfg' hf' hg' (TateModule.map γ x) =
      AdicCompletion.map _ α (tateModuleδ p hfg hf hg x) :=
  AdicCompletion.ext fun n ↦ by
    rw [tateModuleδ_apply_val, AdicCompletion.map_val_apply, tateModuleδ_apply_val,
      TateModule.proj_map, tateModuleLevelδ_levelMap p hfg hf hg hfg' hf' hg' hαβ hβγ]

end Naturality

section NaturalityPadic

variable (p : ℕ) [Fact p.Prime] {M₁ N₁ : Type} {M₂ M₃ N₂ N₃ : Type*} [AddCommGroup M₁]
  [Module.Finite ℤ M₁] [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup N₁] [Module.Finite ℤ N₁]
  [AddCommGroup N₂] [AddCommGroup N₃] {f : M₁ →ₗ[ℤ] M₂} {g : M₂ →ₗ[ℤ] M₃} {f' : N₁ →ₗ[ℤ] N₂}
  {g' : N₂ →ₗ[ℤ] N₃} {α : M₁ →ₗ[ℤ] N₁} {β : M₂ →ₗ[ℤ] N₂} {γ : M₃ →+ N₃}

/-- **Naturality of `T_p M₃ ≃ ℤ_[p] ⊗ M₁`.** For a morphism `(α, β, γ)` of short exact sequences,
the map of Tate modules induced by `γ` corresponds to the base change of `α`. -/
theorem tateModuleδPadicEquiv_mapLinearMap (hfg : Exact f g) (hf : Injective f)
    (hg : Surjective g) (hfg' : Exact f' g') (hf' : Injective f') (hg' : Surjective g')
    (hp : Bijective fun x : M₂ ↦ (p : ℤ) • x) (hp' : Bijective fun x : N₂ ↦ (p : ℤ) • x)
    (hαβ : ∀ z, β (f z) = f' (α z)) (hβγ : ∀ y, γ (g y) = g' (β y)) (x : TateModule p M₃) :
    tateModuleδPadicEquiv p hfg' hf' hg' hp' (TateModule.mapLinearMap γ x) =
      α.baseChange ℤ_[p] (tateModuleδPadicEquiv p hfg hf hg hp x) := by
  apply (PadicInt.tensorAdicCompletionEquiv p N₁).injective
  rw [PadicInt.tensorAdicCompletionEquiv_baseChange,
    tensorAdicCompletionEquiv_tateModuleδPadicEquiv,
    tensorAdicCompletionEquiv_tateModuleδPadicEquiv, tateModuleδEquiv_apply,
    tateModuleδEquiv_apply, TateModule.mapLinearMap_apply,
    tateModuleδ_map p hfg hf hg hfg' hf' hg' hαβ hβγ]

end NaturalityPadic

end TauCeti
