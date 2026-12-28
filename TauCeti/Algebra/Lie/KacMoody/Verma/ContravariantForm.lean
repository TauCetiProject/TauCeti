/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.ContravariantDual
public import TauCeti.Algebra.Lie.KacMoody.Irreducible
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# The contravariant form on a Kac–Moody Verma module

Let `R` be a realization of an integer matrix over a field `K` of characteristic zero, let
`𝔤 = TauCeti.KacMoody.PresentedLieAlgebra R`, and let `ω` be its Chevalley involution, which
negates the Cartan elements and sends `eᵢ` to `-fᵢ`. A bilinear form `B` on a `𝔤`-module is
**contravariant** if `B ⁅x, m⁆ n = -B m ⁅ω x, n⁆`: Cartan elements are self-adjoint, and `eᵢ` and
`fᵢ` are adjoint to each other.

The Verma module `M(λ)` carries a contravariant form `TauCeti.KacMoody.contravariantForm R λ`,
with value `1` on the canonical generator `v_λ` when `v_λ ≠ 0`. Every contravariant form on `M(λ)`
is a scalar multiple of it, so it is the only one with that normalization. It is symmetric,
distinct weight spaces are orthogonal for it, and its kernel is the maximal submodule of `M(λ)`.
It therefore descends to a nondegenerate contravariant form
`TauCeti.KacMoody.irreducibleContravariantForm R λ` on the quotient `L(λ)`.

The form is obtained from the universal property of `M(λ)`. In the contravariant dual of `M(λ)`,
the functional that takes the value `1` at `v_λ` and vanishes on the other weight spaces has
weight `λ`. Every raising generator kills it, because `λ + αᵢ` is not a weight of `M(λ)`. So a
homomorphism from `M(λ)` to its contravariant dual sends `v_λ` to this functional, and the form is
`B m n = (image of m) n`.

No hypothesis on the matrix is needed. When `v_λ = 0` the module `M(λ)` is zero, and so is the
form.

## Main definitions

* `TauCeti.KacMoody.contravariantForm`: the contravariant form on `M(λ)`.
* `TauCeti.KacMoody.irreducibleContravariantForm`: the form it induces on `L(λ)`.

## Main results

* `TauCeti.KacMoody.contravariantForm_lie`: the form is contravariant.
* `TauCeti.KacMoody.contravariantForm_smul`: the form is contravariant for the enveloping algebra,
  the adjoint of `u` being its image under the Chevalley anti-involution.
* `TauCeti.KacMoody.contravariantForm_vermaGenerator_vermaGenerator`: `B v_λ v_λ = 1` when
  `v_λ ≠ 0`.
* `TauCeti.KacMoody.eq_smul_contravariantForm`: every contravariant form `B` on `M(λ)` is
  `B v_λ v_λ` times the contravariant form.
* `TauCeti.KacMoody.contravariantForm_isSymm`: the form is symmetric.
* `TauCeti.KacMoody.contravariantForm_eq_zero_of_mem_weightSpace`: weight spaces of distinct
  weights are orthogonal.
* `TauCeti.KacMoody.ker_contravariantForm`: the kernel of the form is the maximal submodule.
* `TauCeti.KacMoody.contravariantForm_lie_negativeGenerator_vermaGenerator`:
  `B (fᵢ v_λ) (fᵢ v_λ) = λ(hᵢ) B v_λ v_λ`.
* `TauCeti.KacMoody.irreducibleContravariantForm_nondegenerate`: the induced form on `L(λ)` is
  nondegenerate.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §9.4.
-/

public section

open LieAlgebra LieModule

namespace TauCeti.KacMoody

open TauCeti.UniversalEnvelopingAlgebra ContravariantDual

variable {I K H : Type*} [Field K] [CharZero K] [AddCommGroup H] [Module K H] {A : Matrix I I ℤ}
  (R : CartanRealization (A.map (Int.cast : ℤ → K)) H) (lam : Module.Dual K H)

/-! ## Functionals of highest weight -/

/-- Every raising generator kills a vector of weight `lam` in the contravariant dual of
`M(lam)`. -/
private theorem lie_positiveGenerator_eq_zero_of_mem_weightSpace
    {f : ContravariantDual R (VermaModule R lam)}
    (hf : f ∈ weightSpace R (ContravariantDual R (VermaModule R lam)) lam) (i : I) :
    ⁅positiveGenerator R i, f⁆ = 0 := by
  refine congrArg Subtype.val (weightSpaceToDual_injective R _
    (iSup_weightSpace_vermaModule_eq_top R lam) _
    (a₁ := ⟨_, lie_positiveGenerator_mem_weightSpace hf i⟩) (a₂ := 0) (LinearMap.ext fun m => ?_))
  have hm : m = 0 := Subtype.ext
    ((Submodule.eq_bot_iff _).mp (weightSpace_vermaModule_add_root_eq_bot R lam i) m m.property)
  rw [hm, map_zero, map_zero]

/-- A vector of weight `lam` in the contravariant dual of `M(lam)` is determined by its value at
the canonical generator. -/
private theorem eq_of_mem_weightSpace_of_apply_vermaGenerator_eq
    {f g : ContravariantDual R (VermaModule R lam)}
    (hf : f ∈ weightSpace R (ContravariantDual R (VermaModule R lam)) lam)
    (hg : g ∈ weightSpace R (ContravariantDual R (VermaModule R lam)) lam)
    (h : toDual R _ f (vermaGenerator R lam) = toDual R _ g (vermaGenerator R lam)) : f = g := by
  refine congrArg Subtype.val (weightSpaceToDual_injective R _
    (iSup_weightSpace_vermaModule_eq_top R lam) lam (a₁ := ⟨f, hf⟩) (a₂ := ⟨g, hg⟩)
    (LinearMap.ext fun m => ?_))
  have hm : (m : VermaModule R lam) ∈ K ∙ vermaGenerator R lam := by
    rw [← weightSpace_vermaModule_self_eq_span_singleton]
    exact m.property
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  rw [weightSpaceToDual_apply, weightSpaceToDual_apply, ← hc, map_smul, map_smul, h]

/-- A homomorphism from `M(lam)` to its contravariant dual whose value at the canonical generator
takes the value `1` there, when the generator is nonzero. -/
private theorem exists_lieModuleHom_contravariantDual :
    ∃ Φ : VermaModule R lam →ₗ⁅K,PresentedLieAlgebra R⁆ ContravariantDual R (VermaModule R lam),
      vermaGenerator R lam ≠ 0 →
        toDual R _ (Φ (vermaGenerator R lam)) (vermaGenerator R lam) = 1 := by
  by_cases hv : vermaGenerator R lam = 0
  · exact ⟨0, fun h => absurd hv h⟩
  have hmem := vermaGenerator_mem_weightSpace R lam
  -- A functional on the weight space of `lam` with value `1` at the generator, extended by zero
  -- on the other weight spaces.
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K
    (x := (⟨vermaGenerator R lam, hmem⟩ : weightSpace R (VermaModule R lam) lam))
    fun h => hv (congrArg Subtype.val h)
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_lieModuleHom_apply_vermaGenerator R lam
    ((weightSpaceEquiv R _ (iSup_weightSpace_vermaModule_eq_top R lam) lam).symm φ).property
    (lie_positiveGenerator_eq_zero_of_mem_weightSpace R lam (Subtype.property _))
  refine ⟨Φ, fun _ => ?_⟩
  rw [hΦ, toDual_weightSpaceEquiv_symm_apply, internalProjection_apply_of_mem _ _ hmem, hφ]

/-- The homomorphism from `M(lam)` to its contravariant dual underlying the contravariant form. -/
private noncomputable def contravariantHom :
    VermaModule R lam →ₗ⁅K,PresentedLieAlgebra R⁆ ContravariantDual R (VermaModule R lam) :=
  (exists_lieModuleHom_contravariantDual R lam).choose

/-! ## The contravariant form on `M(λ)` -/

/-- **The contravariant form** on the Verma module `M(lam)`: the bilinear form `B` with
`B ⁅x, m⁆ n = -B m ⁅ω x, n⁆` for the Chevalley involution `ω`, normalized by `B v_lam v_lam = 1`
when the canonical generator `v_lam` is nonzero. When `v_lam = 0` the module and the form are
zero. Every contravariant form on `M(lam)` is a multiple of it
(`TauCeti.KacMoody.eq_smul_contravariantForm`). -/
noncomputable def contravariantForm : LinearMap.BilinForm K (VermaModule R lam) :=
  (toDual R (VermaModule R lam)).toLinearMap ∘ₗ
    (contravariantHom R lam : VermaModule R lam →ₗ[K] ContravariantDual R (VermaModule R lam))

private theorem toDual_contravariantHom (m n : VermaModule R lam) :
    toDual R _ (contravariantHom R lam m) n = contravariantForm R lam m n :=
  (rfl)

/-- **The form on `M(lam)` is contravariant**: the adjoint of `x` is `-ω x`, for the Chevalley
involution `ω`. -/
theorem contravariantForm_lie (x : PresentedLieAlgebra R) (m n : VermaModule R lam) :
    contravariantForm R lam ⁅x, m⁆ n =
      -contravariantForm R lam m ⁅chevalleyInvolution R x, n⁆ := by
  rw [← toDual_contravariantHom, LieModuleHom.map_lie, toDual_lie, toDual_contravariantHom]

/-- Cartan elements are self-adjoint for the contravariant form. -/
theorem contravariantForm_lie_cartanElement (h : H) (m n : VermaModule R lam) :
    contravariantForm R lam ⁅cartanElement R h, m⁆ n =
      contravariantForm R lam m ⁅cartanElement R h, n⁆ :=
  apply_lie_cartanElement_of_contravariant (contravariantForm_lie R lam) h m n

/-- The adjoint of the raising generator `eᵢ` for the contravariant form is the lowering generator
`fᵢ`. -/
theorem contravariantForm_lie_positiveGenerator (i : I) (m n : VermaModule R lam) :
    contravariantForm R lam ⁅positiveGenerator R i, m⁆ n =
      contravariantForm R lam m ⁅negativeGenerator R i, n⁆ :=
  apply_lie_positiveGenerator_of_contravariant (contravariantForm_lie R lam) i m n

/-- The adjoint of the lowering generator `fᵢ` for the contravariant form is the raising generator
`eᵢ`. -/
theorem contravariantForm_lie_negativeGenerator (i : I) (m n : VermaModule R lam) :
    contravariantForm R lam ⁅negativeGenerator R i, m⁆ n =
      contravariantForm R lam m ⁅positiveGenerator R i, n⁆ :=
  apply_lie_negativeGenerator_of_contravariant (contravariantForm_lie R lam) i m n

/-- **The form on `M(lam)` is `U(𝔤)`-contravariant**: the adjoint of an element `u` of the
enveloping algebra is its image under the Chevalley anti-involution. -/
theorem contravariantForm_smul (u : _root_.UniversalEnvelopingAlgebra K (PresentedLieAlgebra R))
    (m n : VermaModule R lam) :
    contravariantForm R lam (u • m) n =
      contravariantForm R lam m (chevalleyAntiInvolution R u • n) := by
  rw [← representation_cyclicModule_apply, ← representation_cyclicModule_apply]
  exact apply_representation_of_contravariant (contravariantForm_lie R lam) u m n

/-- **The contravariant form is normalized**: it takes the value `1` on the canonical generator,
when the generator is nonzero. -/
@[simp]
theorem contravariantForm_vermaGenerator_vermaGenerator (h : vermaGenerator R lam ≠ 0) :
    contravariantForm R lam (vermaGenerator R lam) (vermaGenerator R lam) = 1 :=
  (exists_lieModuleHom_contravariantDual R lam).choose_spec h

variable {R lam} in
/-- **Weight spaces of distinct weights are orthogonal** for the contravariant form. -/
theorem contravariantForm_eq_zero_of_mem_weightSpace {μ ν : Module.Dual K H}
    {m n : VermaModule R lam} (hm : m ∈ weightSpace R (VermaModule R lam) μ)
    (hn : n ∈ weightSpace R (VermaModule R lam) ν) (hne : μ ≠ ν) :
    contravariantForm R lam m n = 0 :=
  apply_eq_zero_of_mem_weightSpace_of_ne (contravariantForm_lie_cartanElement R lam) hm hn hne

/-! ## Uniqueness and symmetry -/

/-- Two contravariant forms on `M(lam)` with the same value at the canonical generator are
equal. -/
private theorem eq_of_contravariant_of_apply_vermaGenerator_eq
    {B B' : LinearMap.BilinForm K (VermaModule R lam)}
    (hB : ∀ x m n, B ⁅x, m⁆ n = -B m ⁅chevalleyInvolution R x, n⁆)
    (hB' : ∀ x m n, B' ⁅x, m⁆ n = -B' m ⁅chevalleyInvolution R x, n⁆)
    (h : B (vermaGenerator R lam) (vermaGenerator R lam) =
      B' (vermaGenerator R lam) (vermaGenerator R lam)) : B = B' := by
  -- The two forms agree on the generator in the first variable, by comparing weight functionals.
  have hbase : B (vermaGenerator R lam) = B' (vermaGenerator R lam) :=
    (toDual R (VermaModule R lam)).symm.injective
      (eq_of_mem_weightSpace_of_apply_vermaGenerator_eq R lam
        (symm_apply_mem_weightSpace (apply_lie_cartanElement_of_contravariant hB)
          (vermaGenerator_mem_weightSpace R lam))
        (symm_apply_mem_weightSpace (apply_lie_cartanElement_of_contravariant hB')
          (vermaGenerator_mem_weightSpace R lam))
        (by rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, h]))
  -- The generator generates `M(lam)`, and contravariance moves the action to the second variable.
  refine LinearMap.ext fun m => ?_
  have hm : m ∈ LieSubmodule.lieSpan K (PresentedLieAlgebra R) {vermaGenerator R lam} := by
    rw [lieSpan_cyclicGenerator_eq_top]
    exact LieSubmodule.mem_top m
  induction hm using LieSubmodule.lieSpan_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx, hbase]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, map_smul, hx]
  | lie x y _ hy =>
    refine LinearMap.ext fun n => ?_
    rw [hB, hB', hy]

/-- **Uniqueness of the contravariant form.** Every contravariant form `B` on the Verma module
`M(lam)` is the multiple of `TauCeti.KacMoody.contravariantForm` by its value `B v_lam v_lam` at
the canonical generator. -/
theorem eq_smul_contravariantForm {B : LinearMap.BilinForm K (VermaModule R lam)}
    (hB : ∀ x m n, B ⁅x, m⁆ n = -B m ⁅chevalleyInvolution R x, n⁆) :
    B = B (vermaGenerator R lam) (vermaGenerator R lam) • contravariantForm R lam := by
  refine eq_of_contravariant_of_apply_vermaGenerator_eq R lam hB (fun x m n => ?_) ?_
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      contravariantForm_lie, smul_neg]
  · by_cases hv : vermaGenerator R lam = 0
    · simp [hv]
    · rw [LinearMap.smul_apply, LinearMap.smul_apply,
        contravariantForm_vermaGenerator_vermaGenerator R lam hv, smul_eq_mul, mul_one]

/-- **The contravariant form on `M(lam)` is symmetric.** -/
theorem contravariantForm_isSymm : (contravariantForm R lam).IsSymm := by
  -- The flipped form is contravariant, because the Chevalley involution is an involution.
  have hflip (x : PresentedLieAlgebra R) (m n : VermaModule R lam) :
      (contravariantForm R lam).flip ⁅x, m⁆ n =
        -(contravariantForm R lam).flip m ⁅chevalleyInvolution R x, n⁆ := by
    rw [LinearMap.BilinForm.flip_apply, LinearMap.BilinForm.flip_apply,
      contravariantForm_lie R lam (chevalleyInvolution R x),
      chevalleyInvolution_chevalleyInvolution, neg_neg]
  -- So the form and its flip are the same multiple of the form.
  have h₁ := eq_smul_contravariantForm R lam hflip
  have h₂ := eq_smul_contravariantForm R lam (contravariantForm_lie R lam)
  rw [LinearMap.BilinForm.flip_apply] at h₁
  refine ⟨fun m n => ?_⟩
  rw [← LinearMap.BilinForm.flip_apply _ m n]
  exact (LinearMap.congr_fun₂ h₂ m n).trans (LinearMap.congr_fun₂ h₁ m n).symm

/-- **The value of the contravariant form on `fᵢ v_lam`** is `lam(hᵢ)` times its value on the
canonical generator `v_lam`. -/
theorem contravariantForm_lie_negativeGenerator_vermaGenerator (i : I) :
    contravariantForm R lam ⁅negativeGenerator R i, vermaGenerator R lam⁆
        ⁅negativeGenerator R i, vermaGenerator R lam⁆ =
      lam (R.coroot i) *
        contravariantForm R lam (vermaGenerator R lam) (vermaGenerator R lam) := by
  rw [contravariantForm_lie_negativeGenerator, leibniz_lie,
    lie_positiveGenerator_vermaGenerator, lie_zero, add_zero,
    lie_positiveGenerator_negativeGenerator_self, lie_cartanElement_vermaGenerator, map_smul,
    smul_eq_mul]

/-! ## The kernel -/

/-- The maximal submodule of `M(lam)` is orthogonal to `M(lam)` for the contravariant form. -/
private theorem contravariantForm_apply_eq_zero_of_mem_maximalSubmodule
    (m : VermaModule R lam) {x : VermaModule R lam} (hx : x ∈ maximalSubmodule R lam) :
    contravariantForm R lam m x = 0 := by
  have hm : m ∈ LieSubmodule.lieSpan K (PresentedLieAlgebra R) {vermaGenerator R lam} := by
    rw [lieSpan_cyclicGenerator_eq_top]
    exact LieSubmodule.mem_top m
  induction hm using LieSubmodule.lieSpan_induction generalizing x with
  | mem y hy =>
    -- The maximal submodule lies in the sum of the weight spaces other than that of `lam`, to
    -- which the generator is orthogonal.
    rw [Set.mem_singleton_iff.mp hy]
    have hle : ⨆ (μ) (_ : μ ≠ lam), weightSpace R (VermaModule R lam) μ ≤
        LinearMap.ker (contravariantForm R lam (vermaGenerator R lam)) :=
      iSup₂_le fun μ hμ n hn => contravariantForm_eq_zero_of_mem_weightSpace
        (vermaGenerator_mem_weightSpace R lam) hn hμ.symm
    exact hle (toSubmodule_maximalSubmodule_le R lam hx)
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add y z _ _ hy hz => rw [map_add, LinearMap.add_apply, hy hx, hz hx, add_zero]
  | smul a y _ hy => rw [map_smul, LinearMap.smul_apply, hy hx, smul_zero]
  | lie y z _ hz =>
    rw [contravariantForm_lie, hz ((maximalSubmodule R lam).lie_mem hx), neg_zero]

/-- **The kernel of the contravariant form is the maximal submodule** of the Verma module
`M(lam)`. -/
theorem ker_contravariantForm :
    LinearMap.ker (contravariantForm R lam) =
      (maximalSubmodule R lam : Submodule K (VermaModule R lam)) := by
  refine le_antisymm (fun x hx => ?_) fun x hx => LinearMap.ext fun n => ?_
  · by_cases hv : vermaGenerator R lam = 0
    · -- The module is zero.
      have : Subsingleton (VermaModule R lam) :=
        (subsingleton_cyclicModule_iff _).mpr ((cyclicGenerator_eq_zero_iff _).mp hv)
      rw [Subsingleton.elim x 0]
      exact zero_mem _
    · -- The kernel is a proper submodule, since it misses the generator.
      have hker : (contravariantHom R lam).ker ≠ ⊤ := fun h => by
        have h0 : contravariantHom R lam (vermaGenerator R lam) = 0 :=
          (contravariantHom R lam).mem_ker.mp (h ▸ LieSubmodule.mem_top _)
        have h1 := contravariantForm_vermaGenerator_vermaGenerator R lam hv
        rw [← toDual_contravariantHom, h0, map_zero, LinearMap.zero_apply] at h1
        exact zero_ne_one h1
      refine le_maximalSubmodule hker ((contravariantHom R lam).mem_ker.mpr ?_)
      exact (toDual R (VermaModule R lam)).injective (hx.trans (map_zero _).symm)
  · rw [(contravariantForm_isSymm R lam).eq, LinearMap.zero_apply]
    exact contravariantForm_apply_eq_zero_of_mem_maximalSubmodule R lam n hx

/-! ## The induced form on `L(λ)` -/

/-- **The contravariant form on `L(lam)`**: the form induced by the contravariant form of the Verma
module `M(lam)` on its quotient by the maximal submodule, which is the kernel of that form. -/
noncomputable def irreducibleContravariantForm : LinearMap.BilinForm K (IrreducibleModule R lam) :=
  -- `L(lam)` is by definition the quotient of `M(lam)` by the submodule underlying the maximal
  -- Lie submodule.
  (contravariantForm_isSymm R lam).isRefl.liftQ₂ (contravariantForm R lam)
    (maximalSubmodule R lam : Submodule K (VermaModule R lam)) (ker_contravariantForm R lam).ge

/-- The contravariant form on `L(lam)` is computed on representatives in `M(lam)`. -/
@[simp]
theorem irreducibleContravariantForm_mk_mk (m n : VermaModule R lam) :
    irreducibleContravariantForm R lam (LieSubmodule.Quotient.mk m) (LieSubmodule.Quotient.mk n) =
      contravariantForm R lam m n := by
  rw [irreducibleContravariantForm]
  -- `LieSubmodule.Quotient.mk` abbreviates the quotient map of the underlying submodule.
  exact LinearMap.liftQ₂_mk _ _ m n

/-- **The form on `L(lam)` is contravariant**: the adjoint of `x` is `-ω x`, for the Chevalley
involution `ω`. -/
theorem irreducibleContravariantForm_lie (x : PresentedLieAlgebra R)
    (m n : IrreducibleModule R lam) :
    irreducibleContravariantForm R lam ⁅x, m⁆ n =
      -irreducibleContravariantForm R lam m ⁅chevalleyInvolution R x, n⁆ := by
  obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ m
  obtain ⟨n, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ n
  rw [← LieModuleHom.map_lie, ← LieModuleHom.map_lie]
  simp only [LieSubmodule.Quotient.mk'_apply, irreducibleContravariantForm_mk_mk]
  exact contravariantForm_lie R lam x m n

/-- Cartan elements are self-adjoint for the contravariant form on `L(lam)`. -/
theorem irreducibleContravariantForm_lie_cartanElement (h : H) (m n : IrreducibleModule R lam) :
    irreducibleContravariantForm R lam ⁅cartanElement R h, m⁆ n =
      irreducibleContravariantForm R lam m ⁅cartanElement R h, n⁆ :=
  apply_lie_cartanElement_of_contravariant (irreducibleContravariantForm_lie R lam) h m n

/-- The adjoint of the raising generator `eᵢ` for the contravariant form on `L(lam)` is the
lowering generator `fᵢ`. -/
theorem irreducibleContravariantForm_lie_positiveGenerator (i : I)
    (m n : IrreducibleModule R lam) :
    irreducibleContravariantForm R lam ⁅positiveGenerator R i, m⁆ n =
      irreducibleContravariantForm R lam m ⁅negativeGenerator R i, n⁆ :=
  apply_lie_positiveGenerator_of_contravariant (irreducibleContravariantForm_lie R lam) i m n

/-- The adjoint of the lowering generator `fᵢ` for the contravariant form on `L(lam)` is the
raising generator `eᵢ`. -/
theorem irreducibleContravariantForm_lie_negativeGenerator (i : I)
    (m n : IrreducibleModule R lam) :
    irreducibleContravariantForm R lam ⁅negativeGenerator R i, m⁆ n =
      irreducibleContravariantForm R lam m ⁅positiveGenerator R i, n⁆ :=
  apply_lie_negativeGenerator_of_contravariant (irreducibleContravariantForm_lie R lam) i m n

/-- **The form on `L(lam)` is `U(𝔤)`-contravariant**: the adjoint of an element `u` of the
enveloping algebra is its image under the Chevalley anti-involution. Here `U(𝔤)` acts on `L(lam)`
through `TauCeti.UniversalEnvelopingAlgebra.representation`. -/
theorem irreducibleContravariantForm_representation
    (u : _root_.UniversalEnvelopingAlgebra K (PresentedLieAlgebra R))
    (m n : IrreducibleModule R lam) :
    irreducibleContravariantForm R lam
        (representation K (PresentedLieAlgebra R) (IrreducibleModule R lam) u m) n =
      irreducibleContravariantForm R lam m
        (representation K (PresentedLieAlgebra R) (IrreducibleModule R lam)
          (chevalleyAntiInvolution R u) n) :=
  apply_representation_of_contravariant (irreducibleContravariantForm_lie R lam) u m n

/-- The contravariant form on `L(lam)` takes the value `1` on the canonical generator, when the
canonical generator of `M(lam)` is nonzero. -/
@[simp]
theorem irreducibleContravariantForm_irreducibleGenerator_irreducibleGenerator
    (h : vermaGenerator R lam ≠ 0) :
    irreducibleContravariantForm R lam (irreducibleGenerator R lam) (irreducibleGenerator R lam) =
      1 := by
  rw [← mk_vermaGenerator, irreducibleContravariantForm_mk_mk,
    contravariantForm_vermaGenerator_vermaGenerator R lam h]

/-- **The contravariant form on `L(lam)` is symmetric.** -/
theorem irreducibleContravariantForm_isSymm : (irreducibleContravariantForm R lam).IsSymm := by
  refine ⟨fun m n => ?_⟩
  obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ m
  obtain ⟨n, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ n
  rw [LieSubmodule.Quotient.mk'_apply, LieSubmodule.Quotient.mk'_apply,
    irreducibleContravariantForm_mk_mk, irreducibleContravariantForm_mk_mk,
    (contravariantForm_isSymm R lam).eq]

variable {R lam} in
/-- **Weight spaces of distinct weights are orthogonal** for the contravariant form on
`L(lam)`. -/
theorem irreducibleContravariantForm_eq_zero_of_mem_weightSpace {μ ν : Module.Dual K H}
    {m n : IrreducibleModule R lam} (hm : m ∈ weightSpace R (IrreducibleModule R lam) μ)
    (hn : n ∈ weightSpace R (IrreducibleModule R lam) ν) (hne : μ ≠ ν) :
    irreducibleContravariantForm R lam m n = 0 :=
  apply_eq_zero_of_mem_weightSpace_of_ne (irreducibleContravariantForm_lie_cartanElement R lam)
    hm hn hne

/-- **The contravariant form on `L(lam)` is nondegenerate.** -/
theorem irreducibleContravariantForm_nondegenerate :
    (irreducibleContravariantForm R lam).Nondegenerate := by
  refine (irreducibleContravariantForm_isSymm R lam).isRefl.nondegenerate_iff_separatingLeft.mpr
    fun m hm => ?_
  obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ m
  rw [LieSubmodule.Quotient.mk'_apply, LieSubmodule.Quotient.mk_eq_zero',
    ← LieSubmodule.mem_toSubmodule, ← ker_contravariantForm]
  exact LinearMap.ext fun n => hm (LieSubmodule.Quotient.mk n)

end TauCeti.KacMoody
