/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AdjointLift.Completion
public import TauCeti.Algebra.Lie.Current.LevelDeformation.Action

/-!
# The loop group acts on the deformation in the level

Let `G` be an affine group over a commutative ring `R` with coordinate Hopf algebra `H` and finite
projective cotangent space, let `𝔤` be its Lie algebra, and let `Φ` be an invariant symmetric form
on `𝔤`. The loops `g ∈ G(R⸨t⸩)` whose adjoint action preserves `Φ`
(`TauCeti.CurrentAlgebra.loopFormStabilizer`) act on the residue central extension
`ĝ = 𝔤⸨t⸩ ⊕ R K` by `g · (u + z K) = Ad g u + (z - Res Φ(dlog g, Ad g u)) K`
(`TauCeti.CurrentAlgebra.loopLift`), fixing `K`, and so on `U(ĝ)`
(`TauCeti.CurrentAlgebra.loopUniversalEnvelopingAut`). This file extends the action to the
deformation `A_ℏ = lim_n U(ĝ) / (J_n + ℏⁿ U(ĝ))` of the completed enveloping algebra `Û_a` in the
level (`TauCeti.CurrentAlgebra.LevelDeformation`), where `ℏ = ι K - a`, and describes its
first-order term.

* **Generators.** The loop `g` sends the generator `ι(u)` of a current `u` to
  `ι(Ad g u) - (a + ℏ) Res Φ(dlog g, Ad g u)`
  (`TauCeti.CurrentAlgebra.loopLevelDeformationAut_toLevelDeformation_ι_ofProd`), and it fixes `ℏ`.
  So the Maurer–Cartan term of the action involves the deformed central value `a + ℏ`.
  A continuous algebra endomorphism with these values is the action of `g`
  (`TauCeti.CurrentAlgebra.eq_loopLevelDeformationAut`).
* **Order estimate.** For every `N` there is `M` such that `g` carries `J_M + ℏʳ U(ĝ)` into
  `J_N + ℏʳ U(ĝ)` for all `r` at once
  (`TauCeti.CurrentAlgebra.exists_forall_loopUniversalEnvelopingAut_mem_sup_span_pow`). Hence `g`
  acts on `A_ℏ` by a homeomorphism.
* **Specialization.** The map `A_ℏ → Û_a` at `ℏ = 0` intertwines this action with the action
  `TauCeti.CurrentAlgebra.loopCompletedEnvelopingAut` on `Û_a`.
* **The divided loop change.** Over a field, let `x` in `A_ℏ` be a lift of an element of `Û_a` which
  `g` fixes. Then `(g x - x) / ℏ mod ℏ` is a well-defined element of `Û_a`
  (`TauCeti.CurrentAlgebra.levelDividedDifference`). For a lift of a central element fixed by a
  monoid `Γ` acting through loops, these elements are the inner corrections which compare the
  derivation `[x, -] / ℏ mod ℏ` of `Û_a` with its conjugates under `Γ`
  (`TauCeti.CurrentAlgebra.isInnerCorrection_loopLevelDeformationAut`). They need not vanish: if
  `Ad g u = u` and `a = 0`, the generator `ι(u)` of `Û_0` is fixed by `g`
  (`TauCeti.CurrentAlgebra.toLevelDeformation_ι_ofProd_mem_equalizer_loopLevelDeformationAut`) and
  its divided change is the scalar `-Res Φ(dlog g, u)`
  (`TauCeti.CurrentAlgebra.levelDividedDifference_loopLevelDeformationAut_ι_ofProd`).

## Main definitions

* `TauCeti.CurrentAlgebra.loopLevelDeformationAut`: the action of loops on `A_ℏ`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, pp. 29–30, for the action of the loop group on the affine Kac–Moody algebra, and §8.1.4
  for the deformation of the completed enveloping algebra in the level.
* E. Frenkel, D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4, for the derivations of
  the completed enveloping algebra at the critical level obtained by deforming the level.
-/

public section

noncomputable section

open scoped LaurentSeries
open TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι_apply)

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- `R`-algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

section Ring

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

-- The local notation `𝔤` does not elaborate in a `variable` binder, so the type is spelled out.
variable {Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}
  (hΦ : Φ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R H))) (hΦs : Φ.IsSymm) (a : R)

local notation "c" => twoCocycleOfBilinear R 𝔤 Φ hΦ hΦs
local notation "E" => ofTwoCocycle c
local notation "UE" => UniversalEnvelopingAlgebra R E
local notation "ιE" => UniversalEnvelopingAlgebra.ι R (L := E)
local notation "ℏ" => ιE (centralElement c) - algebraMap R UE a

/-! ### The order estimate -/

/-- **The order estimate for loops, uniformly in the powers of `ℏ`.** For every loop `g` and every
`N` there is `M` such that `g` carries `J_M + ℏʳ U(ĝ)` into `J_N + ℏʳ U(ĝ)` for every `r`. -/
theorem exists_forall_loopUniversalEnvelopingAut_mem_sup_span_pow (g : loopFormStabilizer R H Φ)
    (N : ℤ) : ∃ M : ℤ, ∀ r : ℕ,
      ∀ x ∈ extensionOrderLeftIdeal Φ hΦ hΦs M ⊔ Submodule.span UE {ℏ ^ r},
        loopUniversalEnvelopingAut hΦ hΦs g x ∈
          extensionOrderLeftIdeal Φ hΦ hΦs N ⊔ Submodule.span UE {ℏ ^ r} := by
  obtain ⟨M, hM⟩ := exists_forall_loopUniversalEnvelopingAut_ι_ofProd_mem hΦ hΦs g N
  exact ⟨M, fun r x hx ↦ ModuleTower.sup_span_pow_le_comap
    (σ := ((loopUniversalEnvelopingAut hΦ hΦs g : UE →ₐ[R] UE) : UE →+* UE))
    (extensionOrderLeftIdeal_le_iff.2 hM)
    (by simp only [map_sub, RingHom.coe_coe, AlgEquiv.coe_toAlgHom,
      loopUniversalEnvelopingAut_ι_centralElement, AlgEquiv.commutes]) r hx⟩

/-- The order estimate for loops on `U(ĝ)`, for natural orders. -/
private theorem exists_nat_forall_loopUniversalEnvelopingAut_ι_ofProd_mem
    (g : loopFormStabilizer R H Φ) (n : ℕ) : ∃ m : ℕ, ∀ u ∈ orderSubmodule R 𝔤 m,
      loopUniversalEnvelopingAut hΦ hΦs g (ιE (ofProd c (u, 0))) ∈
        extensionOrderLeftIdeal Φ hΦ hΦs n := by
  obtain ⟨M, hM⟩ := exists_forall_loopUniversalEnvelopingAut_ι_ofProd_mem hΦ hΦs g n
  exact ⟨M.toNat, fun u hu ↦ hM u (orderSubmodule_antitone R 𝔤 (Int.self_le_toNat M) hu)⟩

/-! ### The action on the deformation -/

/-- **The loop group acts on the deformation in the level.** A loop `g` preserving `Φ` acts on
`A_ℏ = lim_n U(ĝ) / (J_n + ℏⁿ U(ĝ))` by the continuous extension of its action on `U(ĝ)`. -/
def loopLevelDeformationAut : loopFormStabilizer R H Φ →*
    (LevelDeformation Φ hΦ hΦs a ≃ₐ[R] LevelDeformation Φ hΦ hΦs a) :=
  levelDeformationAutHom a (loopUniversalEnvelopingAut hΦ hΦs)
    (loopUniversalEnvelopingAut_ι_centralElement hΦ hΦs)
    (exists_nat_forall_loopUniversalEnvelopingAut_ι_ofProd_mem hΦ hΦs)

/-- The action of a loop on the deformation extends its action on `U(ĝ)`, along the canonical map
`U(ĝ) → A_ℏ` in the simp normal form `TauCeti.ModuleTower.toLimQuotients`. -/
@[simp]
theorem loopLevelDeformationAut_toLimQuotients (g : loopFormStabilizer R H Φ) (x : UE) :
    loopLevelDeformationAut hΦ hΦs a g (ModuleTower.toLimQuotients _
        (ModuleTower.supPow_antitone (ℏ) (extensionOrderLeftIdeal_natCast_antitone Φ hΦ hΦs)) x) =
      ModuleTower.toLimQuotients _
        (ModuleTower.supPow_antitone (ℏ) (extensionOrderLeftIdeal_natCast_antitone Φ hΦ hΦs))
        (loopUniversalEnvelopingAut hΦ hΦs g x) :=
  levelDeformationAutHom_toLimQuotients _ _ _ _ g x

/-- The action of a loop on the deformation extends its action on `U(ĝ)`, along the canonical
algebra map `TauCeti.CurrentAlgebra.toLevelDeformation`. -/
theorem loopLevelDeformationAut_toLevelDeformation (g : loopFormStabilizer R H Φ) (x : UE) :
    loopLevelDeformationAut hΦ hΦs a g (toLevelDeformation Φ hΦ hΦs a x) =
      toLevelDeformation Φ hΦ hΦs a (loopUniversalEnvelopingAut hΦ hΦs g x) :=
  levelDeformationAutHom_toLevelDeformation _ _ _ _ g x

/-- The action of loops fixes the deformation parameter. -/
@[simp]
theorem loopLevelDeformationAut_levelParameter (g : loopFormStabilizer R H Φ) :
    loopLevelDeformationAut hΦ hΦs a g (levelParameter Φ hΦ hΦs a) = levelParameter Φ hΦ hΦs a :=
  levelDeformationAutHom_levelParameter _ _ _ _ g

/-- **The action on the currents in the deformation**:
`g · ι(u) = ι(Ad g u) - (a + ℏ) Res Φ(dlog g, Ad g u)`. -/
theorem loopLevelDeformationAut_toLevelDeformation_ι_ofProd (g : loopFormStabilizer R H Φ)
    (u : currentAlgebra R 𝔤) :
    loopLevelDeformationAut hΦ hΦs a g (toLevelDeformation Φ hΦ hΦs a (ιE (ofProd c (u, 0)))) =
      toLevelDeformation Φ hΦ hΦs a (ιE (ofProd c (loopAdjoint R H g u, 0))) -
        residueProductPairing R 𝔤 Φ (loopLogDeriv R H g) (loopAdjoint R H g u) •
          (algebraMap R _ a + levelParameter Φ hΦ hΦs a) := by
  rw [loopLevelDeformationAut_toLevelDeformation, loopUniversalEnvelopingAut_ι_ofProd, map_sub,
    map_smul, toLevelDeformation_ι_centralElement]

/-- **The specialization at `ℏ = 0` is equivariant** for the actions of loops on `A_ℏ` and on the
completed enveloping algebra `Û_a`. -/
@[simp]
theorem levelSpecialization_loopLevelDeformationAut (g : loopFormStabilizer R H Φ)
    (x : LevelDeformation Φ hΦ hΦs a) :
    levelSpecialization Φ hΦ hΦs a (loopLevelDeformationAut hΦ hΦs a g x) =
      loopCompletedEnvelopingAut hΦ hΦs a g (levelSpecialization Φ hΦ hΦs a x) := by
  refine levelSpecialization_levelDeformationAutHom
    (φ := (loopCompletedEnvelopingAut hΦ hΦs a g).toAlgHom)
    (continuous_loopCompletedEnvelopingAut g) (fun y ↦ ?_) x
  rw [mk_loopUniversalEnvelopingAut, AlgEquiv.toAlgHom_apply,
    loopCompletedEnvelopingAut_toCompletedEnveloping]

variable {hΦ hΦs a}

/-- Each loop acts continuously on the deformation. -/
theorem continuous_loopLevelDeformationAut (g : loopFormStabilizer R H Φ) :
    Continuous (loopLevelDeformationAut hΦ hΦs a g) :=
  continuous_levelDeformationAutHom _ _ _ _ g

/-- The inverse of the action of `g` on the deformation is the action of `g⁻¹`. -/
theorem loopLevelDeformationAut_symm (g : loopFormStabilizer R H Φ) :
    (loopLevelDeformationAut hΦ hΦs a g).symm = loopLevelDeformationAut hΦ hΦs a g⁻¹ := by
  rw [map_inv, AlgEquiv.aut_inv]

/-- The inverse of the action of a loop on the deformation is continuous. -/
theorem continuous_loopLevelDeformationAut_symm (g : loopFormStabilizer R H Φ) :
    Continuous (loopLevelDeformationAut hΦ hΦs a g).symm :=
  continuous_levelDeformationAutHom_symm _ _ _ _ g

/-- **Uniqueness of the action.** A continuous algebra endomorphism of the deformation which fixes
`ℏ` and sends the image of every current `u` to `ι(Ad g u) - (a + ℏ) Res Φ(dlog g, Ad g u)` is the
action of `g`. -/
theorem eq_loopLevelDeformationAut {g : loopFormStabilizer R H Φ}
    {φ : LevelDeformation Φ hΦ hΦs a →ₐ[R] LevelDeformation Φ hΦ hΦs a} (hφ : Continuous φ)
    (hℏ : φ (levelParameter Φ hΦ hΦs a) = levelParameter Φ hΦ hΦs a)
    (h : ∀ u : currentAlgebra R 𝔤, φ (toLevelDeformation Φ hΦ hΦs a (ιE (ofProd c (u, 0)))) =
      toLevelDeformation Φ hΦ hΦs a (ιE (ofProd c (loopAdjoint R H g u, 0))) -
        residueProductPairing R 𝔤 Φ (loopLogDeriv R H g) (loopAdjoint R H g u) •
          (algebraMap R _ a + levelParameter Φ hΦ hΦs a)) :
    φ = (loopLevelDeformationAut hΦ hΦs a g : _ →ₐ[R] _) :=
  eq_levelDeformationAutHom hφ hℏ fun u ↦ by
    rw [h, ← loopLevelDeformationAut_toLevelDeformation_ι_ofProd,
      loopLevelDeformationAut_toLevelDeformation]

/-- A loop `g` does not move `x` modulo `ℏ` exactly when it fixes the specialization of `x` in
`Û_a`. Over a field this is the condition for the divided change of `x` under `g` to be defined. -/
theorem mem_equalizer_loopLevelDeformationAut_iff {g : loopFormStabilizer R H Φ}
    {x : LevelDeformation Φ hΦ hΦs a} :
    x ∈ AlgHom.equalizer ((levelSpecialization Φ hΦ hΦs a).comp
        (loopLevelDeformationAut hΦ hΦs a g).toAlgHom) (levelSpecialization Φ hΦ hΦs a) ↔
      loopCompletedEnvelopingAut hΦ hΦs a g (levelSpecialization Φ hΦ hΦs a x) =
        levelSpecialization Φ hΦ hΦs a x := by
  rw [AlgHom.mem_equalizer, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    levelSpecialization_loopLevelDeformationAut]

/-- If `Ad g u = u` and `a Res Φ(dlog g, u) = 0`, the loop `g` fixes the generator `ι(u)` of `Û_a`,
so it does not move the lift `ι(u)` in `A_ℏ` modulo `ℏ`. -/
theorem toLevelDeformation_ι_ofProd_mem_equalizer_loopLevelDeformationAut
    {g : loopFormStabilizer R H Φ} {u : currentAlgebra R 𝔤} (hu : loopAdjoint R H g u = u)
    (ha : a * residueProductPairing R 𝔤 Φ (loopLogDeriv R H g) u = 0) :
    toLevelDeformation Φ hΦ hΦs a (ιE (ofProd c (u, 0))) ∈
      AlgHom.equalizer ((levelSpecialization Φ hΦ hΦs a).comp
        (loopLevelDeformationAut hΦ hΦs a g).toAlgHom) (levelSpecialization Φ hΦ hΦs a) := by
  have hfix : loopEnvelopingAut hΦ hΦs a g (CentralQuotient.mk (centralElement c) a
      (ιE (ofProd c (u, 0)))) = CentralQuotient.mk (centralElement c) a (ιE (ofProd c (u, 0))) := by
    rw [← CentralQuotient.ι_apply, ← envelopingι_apply, loopEnvelopingAut_envelopingι, hu, ha,
      map_zero, sub_zero]
  rw [mem_equalizer_loopLevelDeformationAut_iff, levelSpecialization_toLevelDeformation,
    loopCompletedEnvelopingAut_toCompletedEnveloping, hfix]

end Ring

/-! ### The divided loop change, over a field -/

section Field

variable {K H : Type*} [Field K] [CommRing H] [HopfAlgebra K H]
  [Module.Finite K (Bialgebra.CotangentSpace K H)]

local notation "𝔤" => Module.Dual K (Bialgebra.CotangentSpace K H)

variable {Φ : LinearMap.BilinForm K (Module.Dual K (Bialgebra.CotangentSpace K H))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K H))} {hΦs : Φ.IsSymm} {a : K}

local notation "c" => twoCocycleOfBilinear K 𝔤 Φ hΦ hΦs
local notation "ιE" => UniversalEnvelopingAlgebra.ι K (L := ofTwoCocycle c)

/-- **The divided loop change of a current.** If `Ad g u = u` and `a Res Φ(dlog g, u) = 0`, so that
`g` fixes the generator `ι(u)` of `Û_a`, the divided change of its lift `ι(u)` in `A_ℏ` is the
scalar `-Res Φ(dlog g, u)`. This applies for instance to every current of a commutative group at the
central value `a = 0`. -/
theorem levelDividedDifference_loopLevelDeformationAut_ι_ofProd {g : loopFormStabilizer K H Φ}
    {u : currentAlgebra K 𝔤} (hu : loopAdjoint K H g u = u)
    (ha : a * residueProductPairing K 𝔤 Φ (loopLogDeriv K H g) u = 0) :
    levelDividedDifference (loopLevelDeformationAut hΦ hΦs a g).toAlgHom
        ⟨_, toLevelDeformation_ι_ofProd_mem_equalizer_loopLevelDeformationAut hu ha⟩ =
      algebraMap K _ (-residueProductPairing K 𝔤 Φ (loopLogDeriv K H g) u) := by
  have hsmul : residueProductPairing K 𝔤 Φ (loopLogDeriv K H g) u •
      algebraMap K (LevelDeformation Φ hΦ hΦs a) a = 0 := by
    rw [Algebra.smul_def, ← map_mul, mul_comm, ha, map_zero]
  refine (AlgHom.dividedDifference_eq_of_mul_eq _ _ _ _ ?_).trans (AlgHom.commutes _ _)
  rw [AlgEquiv.toAlgHom_apply, loopLevelDeformationAut_toLevelDeformation_ι_ofProd, hu,
    sub_sub_cancel_left, smul_add, hsmul, zero_add, ← Algebra.commutes, ← Algebra.smul_def,
    neg_smul]

/-- **The divided loop changes correct the divided commutator.** Let a monoid `Γ` act through
loops preserving `Φ`, let `x` in `A_ℏ` be a lift of an element of `Û_a` which `Γ` fixes, and let
`δ` be the derivation `y mod ℏ ↦ [x, y] / ℏ mod ℏ` of `Û_a`. Then `g ∘ δ ∘ g⁻¹ = δ + ad (b g)` for
`g` in `Γ`, where `b g = (g x - x) / ℏ mod ℏ`, and `b (g h) = b g + g (b h)`. -/
theorem isInnerCorrection_loopLevelDeformationAut {Γ : Type*} [Monoid Γ]
    (f : Γ →* loopFormStabilizer K H Φ) {x : LevelDeformation Φ hΦ hΦs a}
    (hx : ∀ g, loopCompletedEnvelopingAut hΦ hΦs a (f g) (levelSpecialization Φ hΦ hΦs a x) =
      levelSpecialization Φ hΦ hΦs a x)
    {δ : derivationLieAlgebra K (CompletedEnveloping Φ hΦ hΦs a)}
    (hδ : ∀ y, ∃ q, levelParameter Φ hΦ hΦs a * q = x * y - y * x ∧
      (δ : Module.End K _) (levelSpecialization Φ hΦ hΦs a y) =
        levelSpecialization Φ hΦ hΦs a q) :
    derivationLieAlgebra.IsInnerCorrection ((MulSemiringAction.toRingAut
        (CompletedEnveloping Φ hΦ hΦs a ≃ₐ[K] CompletedEnveloping Φ hΦ hΦs a) _).comp
          ((loopCompletedEnvelopingAut hΦ hΦs a).comp f)) δ
      fun g ↦ levelDividedDifference (loopLevelDeformationAut hΦ hΦs a (f g)).toAlgHom
        ⟨x, mem_equalizer_loopLevelDeformationAut_iff.2 (hx g)⟩ :=
  isInnerCorrection_levelDividedDifference (ρ := (loopLevelDeformationAut hΦ hΦs a).comp f)
    (fun g ↦ loopLevelDeformationAut_levelParameter hΦ hΦs a (f g))
    (fun g ↦ levelSpecialization_loopLevelDeformationAut hΦ hΦs a (f g))
    (fun g ↦ mem_equalizer_loopLevelDeformationAut_iff.2 (hx g)) hδ

end Field

end TauCeti.CurrentAlgebra
