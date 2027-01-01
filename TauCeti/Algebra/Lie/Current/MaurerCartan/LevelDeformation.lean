/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.LevelDeformation.Action
public import TauCeti.Algebra.Lie.Current.MaurerCartan.Action

/-!
# Maurer–Cartan actions on the deformation in the level

Let `Φ` be an invariant symmetric bilinear form on a Lie algebra `L` over a commutative ring `R`,
and let `ĝ = L((t)) ⊕ R K` be the residue central extension of the formal currents. A
Maurer–Cartan action `(φ, θ)` of a group `Γ` (`TauCeti.CurrentAlgebra.MaurerCartanAction`) acts on
`U(ĝ)` by `g · ι(u) = ι(φ g u) - B(θ g, φ g u) ι(K)`, where
`B(f ⊗ x, h ⊗ y) = Res(f h dt) Φ(x, y)`
(`TauCeti.CurrentAlgebra.MaurerCartanAction.universalEnvelopingAut`). This file extends the action
to the deformation `A_ℏ = lim_n U(ĝ) / (J_n + ℏⁿ U(ĝ))` of the completed enveloping algebra `Û_a` in
the level (`TauCeti.CurrentAlgebra.LevelDeformation`), where `ℏ = ι K - a`, and describes its
first-order term.

The example is the loop group: the loops `g ∈ G(R⸨t⸩)` of an affine group which preserve `Φ`, with
`φ = Ad` and `θ = dlog` (`TauCeti.CurrentAlgebra.loopMaurerCartanAction`).

* **Generators.** The element `g` sends the generator `ι(u)` of a current `u` to
  `ι(φ g u) - (a + ℏ) B(θ g, φ g u)`
  (`TauCeti.CurrentAlgebra.MaurerCartanAction.levelDeformationAut_toLevelDeformation_ι_ofProd`),
  and it fixes `ℏ`. So the Maurer–Cartan term of the action involves the deformed central value
  `a + ℏ`. A continuous algebra endomorphism which fixes `ℏ` and has these values is the action of
  `g` (`TauCeti.CurrentAlgebra.MaurerCartanAction.eq_levelDeformationAut`).
* **Order estimate.** For every `N` there is `M` such that `g` carries `J_M + ℏʳ U(ĝ)` into
  `J_N + ℏʳ U(ĝ)` for all `r` at once, by
  `TauCeti.CurrentAlgebra.MaurerCartanAction.exists_forall_universalEnvelopingAut_mem_sup_span_pow`.
  Hence `g` acts on `A_ℏ` by a homeomorphism.
* **Specialization.** The map `A_ℏ → Û_a` at `ℏ = 0` intertwines this action with the action
  `TauCeti.CurrentAlgebra.MaurerCartanAction.completedEnvelopingAut` on `Û_a`.
* **The divided change.** Suppose that `L` and the modules of currents of order at least `n` are
  free, for instance over a field. Let `x` in `A_ℏ` be a lift of an element of `Û_a` which
  `g` fixes. Then `(g x - x) / ℏ mod ℏ` is a well-defined element of `Û_a`
  (`TauCeti.CurrentAlgebra.levelDividedDifference`). For a lift of a central element fixed by a
  monoid acting through `Γ`, these elements are the inner corrections which compare the derivation
  `[x, -] / ℏ mod ℏ` of `Û_a` with its conjugates under the monoid
  (`TauCeti.CurrentAlgebra.MaurerCartanAction.isInnerCorrection_levelDeformationAut`). They need not
  vanish: if `φ g u = u` and `a = 0`, the generator `ι(u)` of `Û_0` is fixed by `g` and its divided
  change is the scalar `-B(θ g, u)`
  (`TauCeti.CurrentAlgebra.MaurerCartanAction.levelDividedDifference_levelDeformationAut_ι_ofProd`).

## Main definitions

* `TauCeti.CurrentAlgebra.MaurerCartanAction.levelDeformationAut`: the action on `A_ℏ`.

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

open TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι_apply)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra.MaurerCartanAction

section Ring

variable {R L Γ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Group Γ]
  {Φ : LinearMap.BilinForm R L} (ρ : MaurerCartanAction Γ Φ)
  (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)

local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "E" => ofTwoCocycle c
local notation "UE" => UniversalEnvelopingAlgebra R E
local notation "ιE" => UniversalEnvelopingAlgebra.ι R (L := E)
local notation "ℏ" => ιE (centralElement c) - algebraMap R UE a

/-! ### The order estimate -/

/-- **The order estimate, uniformly in the powers of `ℏ`.** For every `g` and every `N` there is `M`
such that `g` carries `J_M + ℏʳ U(ĝ)` into `J_N + ℏʳ U(ĝ)` for every `r`. -/
theorem exists_forall_universalEnvelopingAut_mem_sup_span_pow (g : Γ) (N : ℤ) :
    ∃ M : ℤ, ∀ r : ℕ,
      ∀ x ∈ extensionOrderLeftIdeal Φ hΦ hΦs M ⊔ Submodule.span UE {ℏ ^ r},
        ρ.universalEnvelopingAut hΦ hΦs g x ∈
          extensionOrderLeftIdeal Φ hΦ hΦs N ⊔ Submodule.span UE {ℏ ^ r} := by
  obtain ⟨M, hM⟩ := ρ.exists_forall_universalEnvelopingAut_ι_ofProd_mem hΦ hΦs g N
  exact ⟨M, fun r x hx ↦ ModuleTower.sup_span_pow_le_comap
    (σ := ((ρ.universalEnvelopingAut hΦ hΦs g : UE →ₐ[R] UE) : UE →+* UE))
    (extensionOrderLeftIdeal_le_iff.2 hM)
    (by simp only [map_sub, RingHom.coe_coe, AlgEquiv.coe_toAlgHom,
      universalEnvelopingAut_ι_centralElement, AlgEquiv.commutes]) r hx⟩

/-- The order estimate on `U(ĝ)`, for natural orders. -/
private theorem exists_nat_forall_universalEnvelopingAut_ι_ofProd_mem (g : Γ) (n : ℕ) :
    ∃ m : ℕ, ∀ u ∈ orderSubmodule R L m,
      ρ.universalEnvelopingAut hΦ hΦs g (ιE (ofProd c (u, 0))) ∈
        extensionOrderLeftIdeal Φ hΦ hΦs n := by
  obtain ⟨M, hM⟩ := ρ.exists_forall_universalEnvelopingAut_ι_ofProd_mem hΦ hΦs g n
  exact ⟨M.toNat, fun u hu ↦ hM u (orderSubmodule_antitone R L (Int.self_le_toNat M) hu)⟩

/-! ### The action on the deformation -/

/-- **The induced action on the deformation in the level**
`A_ℏ = lim_n U(ĝ) / (J_n + ℏⁿ U(ĝ))`, by the continuous extensions of the automorphisms of
`U(ĝ)`. -/
def levelDeformationAut :
    Γ →* (LevelDeformation Φ hΦ hΦs a ≃ₐ[R] LevelDeformation Φ hΦ hΦs a) :=
  levelDeformationAutHom a (ρ.universalEnvelopingAut hΦ hΦs)
    (ρ.universalEnvelopingAut_ι_centralElement hΦ hΦs)
    (ρ.exists_nat_forall_universalEnvelopingAut_ι_ofProd_mem hΦ hΦs)

/-- The action on the deformation extends the action on `U(ĝ)`, along the canonical map
`U(ĝ) → A_ℏ` in the simp normal form `TauCeti.ModuleTower.toLimQuotients`. -/
@[simp]
theorem levelDeformationAut_toLimQuotients (g : Γ) (x : UE) :
    ρ.levelDeformationAut hΦ hΦs a g (ModuleTower.toLimQuotients _
        (ModuleTower.supPow_antitone (ℏ) (extensionOrderLeftIdeal_natCast_antitone Φ hΦ hΦs)) x) =
      ModuleTower.toLimQuotients _
        (ModuleTower.supPow_antitone (ℏ) (extensionOrderLeftIdeal_natCast_antitone Φ hΦ hΦs))
        (ρ.universalEnvelopingAut hΦ hΦs g x) :=
  levelDeformationAutHom_toLimQuotients _ _ _ _ g x

/-- The action on the deformation extends the action on `U(ĝ)`, along the canonical algebra map
`TauCeti.CurrentAlgebra.toLevelDeformation`. -/
theorem levelDeformationAut_toLevelDeformation (g : Γ) (x : UE) :
    ρ.levelDeformationAut hΦ hΦs a g (toLevelDeformation Φ hΦ hΦs a x) =
      toLevelDeformation Φ hΦ hΦs a (ρ.universalEnvelopingAut hΦ hΦs g x) :=
  levelDeformationAutHom_toLevelDeformation _ _ _ _ g x

variable {ρ hΦ hΦs a} in
/-- **The coordinates of the action on the deformation.** If `g` carries the left ideal
`J_m + ℏᵐ U(ĝ)` into `J_n + ℏⁿ U(ĝ)`, and `b ∈ U(ĝ)` represents the coordinate of `x` of index `m`,
the coordinate of `g x` of index `n` is the class of `g b`. For every `n` there is such an `m`, by
`TauCeti.CurrentAlgebra.MaurerCartanAction.exists_forall_universalEnvelopingAut_mem_sup_span_pow`.
-/
theorem limπ_levelDeformationAut {g : Γ} {x : LevelDeformation Φ hΦ hΦs a} {n m : ℕ}
    (hm : ModuleTower.supPow (fun k : ℕ ↦ extensionOrderLeftIdeal Φ hΦ hΦs k) (ℏ) m ≤
      (ModuleTower.supPow (fun k : ℕ ↦ extensionOrderLeftIdeal Φ hΦ hΦs k) (ℏ) n).comap
        ((ρ.universalEnvelopingAut hΦ hΦs g : UE →ₐ[R] UE) : UE →+* UE).toSemilinearMap)
    {b : UE} (hb : ModuleTower.quotientsπ _ (ModuleTower.supPow_antitone (ℏ)
      (extensionOrderLeftIdeal_natCast_antitone Φ hΦ hΦs)) m b =
        (levelDeformationTower Φ hΦ hΦs a).limπ m x) :
    (levelDeformationTower Φ hΦ hΦs a).limπ n (ρ.levelDeformationAut hΦ hΦs a g x) =
      ModuleTower.quotientsπ _ (ModuleTower.supPow_antitone (ℏ)
        (extensionOrderLeftIdeal_natCast_antitone Φ hΦ hΦs)) n
          (ρ.universalEnvelopingAut hΦ hΦs g b) :=
  limπ_levelDeformationAutHom hm hb

/-- The action fixes the deformation parameter. -/
@[simp]
theorem levelDeformationAut_levelParameter (g : Γ) :
    ρ.levelDeformationAut hΦ hΦs a g (levelParameter Φ hΦ hΦs a) = levelParameter Φ hΦ hΦs a :=
  levelDeformationAutHom_levelParameter _ _ _ _ g

/-- **The action on the currents in the deformation**:
`g · ι(u) = ι(φ g u) - (a + ℏ) B(θ g, φ g u)`. -/
theorem levelDeformationAut_toLevelDeformation_ι_ofProd (g : Γ) (u : currentAlgebra R L) :
    ρ.levelDeformationAut hΦ hΦs a g (toLevelDeformation Φ hΦ hΦs a (ιE (ofProd c (u, 0)))) =
      toLevelDeformation Φ hΦ hΦs a (ιE (ofProd c (ρ.toMonoidHom g u, 0))) -
        residueProductPairing R L Φ (ρ.logDeriv g) (ρ.toMonoidHom g u) •
          (algebraMap R _ a + levelParameter Φ hΦ hΦs a) := by
  rw [levelDeformationAut_toLevelDeformation, universalEnvelopingAut_ι_ofProd, map_sub,
    map_smul, toLevelDeformation_ι_centralElement]

/-- **The specialization at `ℏ = 0` is equivariant** for the actions on `A_ℏ` and on the completed
enveloping algebra `Û_a`. -/
@[simp]
theorem levelSpecialization_levelDeformationAut (g : Γ) (x : LevelDeformation Φ hΦ hΦs a) :
    levelSpecialization Φ hΦ hΦs a (ρ.levelDeformationAut hΦ hΦs a g x) =
      ρ.completedEnvelopingAut hΦ hΦs a g (levelSpecialization Φ hΦ hΦs a x) := by
  refine levelSpecialization_levelDeformationAutHom
    (φ := (ρ.completedEnvelopingAut hΦ hΦs a g).toAlgHom)
    (ρ.continuous_completedEnvelopingAut hΦ hΦs a g) (fun y ↦ ?_) x
  rw [mk_universalEnvelopingAut, AlgEquiv.toAlgHom_apply,
    completedEnvelopingAut_toCompletedEnveloping]

/-- Each element of the group acts continuously on the deformation. -/
theorem continuous_levelDeformationAut (g : Γ) :
    Continuous (ρ.levelDeformationAut hΦ hΦs a g) :=
  continuous_levelDeformationAutHom _ _ _ _ g

/-- The inverse of the action of `g` on the deformation is the action of `g⁻¹`. -/
theorem levelDeformationAut_symm (g : Γ) :
    (ρ.levelDeformationAut hΦ hΦs a g).symm = ρ.levelDeformationAut hΦ hΦs a g⁻¹ := by
  rw [map_inv, AlgEquiv.aut_inv]

/-- The inverse of the action of each element of the group on the deformation is continuous. -/
theorem continuous_levelDeformationAut_symm (g : Γ) :
    Continuous (ρ.levelDeformationAut hΦ hΦs a g).symm :=
  continuous_levelDeformationAutHom_symm _ _ _ _ g

variable {ρ hΦ hΦs a}

/-- **Uniqueness of the action.** A continuous algebra endomorphism of the deformation which fixes
`ℏ` and sends the image of every current `u` to `ι(φ g u) - (a + ℏ) B(θ g, φ g u)` is the action
of `g`. -/
theorem eq_levelDeformationAut {g : Γ}
    {φ : LevelDeformation Φ hΦ hΦs a →ₐ[R] LevelDeformation Φ hΦ hΦs a} (hφ : Continuous φ)
    (hℏ : φ (levelParameter Φ hΦ hΦs a) = levelParameter Φ hΦ hΦs a)
    (h : ∀ u : currentAlgebra R L, φ (toLevelDeformation Φ hΦ hΦs a (ιE (ofProd c (u, 0)))) =
      toLevelDeformation Φ hΦ hΦs a (ιE (ofProd c (ρ.toMonoidHom g u, 0))) -
        residueProductPairing R L Φ (ρ.logDeriv g) (ρ.toMonoidHom g u) •
          (algebraMap R _ a + levelParameter Φ hΦ hΦs a)) :
    φ = (ρ.levelDeformationAut hΦ hΦs a g : _ →ₐ[R] _) :=
  eq_levelDeformationAutHom hφ hℏ fun u ↦ by
    rw [h, ← levelDeformationAut_toLevelDeformation_ι_ofProd,
      levelDeformationAut_toLevelDeformation]

/-- An element `g` does not move `x` modulo `ℏ` exactly when it fixes the specialization of `x`
in `Û_a`. If `L` and the modules of currents of order at least `n` are free, this is the condition
for the divided change of `x` under `g` to be defined. -/
theorem mem_equalizer_levelDeformationAut_iff {g : Γ} {x : LevelDeformation Φ hΦ hΦs a} :
    x ∈ AlgHom.equalizer ((levelSpecialization Φ hΦ hΦs a).comp
        (ρ.levelDeformationAut hΦ hΦs a g).toAlgHom) (levelSpecialization Φ hΦ hΦs a) ↔
      ρ.completedEnvelopingAut hΦ hΦs a g (levelSpecialization Φ hΦ hΦs a x) =
        levelSpecialization Φ hΦ hΦs a x := by
  rw [AlgHom.mem_equalizer, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    levelSpecialization_levelDeformationAut]

/-- If `φ g u = u` and `a B(θ g, u) = 0`, then `g` fixes the generator `ι(u)` of `Û_a`,
so it does not move the lift `ι(u)` in `A_ℏ` modulo `ℏ`. -/
theorem toLevelDeformation_ι_ofProd_mem_equalizer_levelDeformationAut {g : Γ}
    {u : currentAlgebra R L} (hu : ρ.toMonoidHom g u = u)
    (ha : a * residueProductPairing R L Φ (ρ.logDeriv g) u = 0) :
    toLevelDeformation Φ hΦ hΦs a (ιE (ofProd c (u, 0))) ∈
      AlgHom.equalizer ((levelSpecialization Φ hΦ hΦs a).comp
        (ρ.levelDeformationAut hΦ hΦs a g).toAlgHom) (levelSpecialization Φ hΦ hΦs a) := by
  have hfix : ρ.envelopingAut hΦ hΦs a g (CentralQuotient.mk (centralElement c) a
      (ιE (ofProd c (u, 0)))) = CentralQuotient.mk (centralElement c) a (ιE (ofProd c (u, 0))) := by
    rw [← CentralQuotient.ι_apply, ← envelopingι_apply, envelopingAut_envelopingι, hu, ha,
      map_zero, sub_zero]
  rw [mem_equalizer_levelDeformationAut_iff, levelSpecialization_toLevelDeformation,
    completedEnvelopingAut_toCompletedEnveloping, hfix]

end Ring

/-! ### The divided change under the action -/

section Free

-- Over a field the two freeness conditions are found by instance search.
variable {R L Γ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Module.Free R L]
  [∀ n : ℕ, Module.Free R (orderSubmodule R L n)] [Group Γ]
  {Φ : LinearMap.BilinForm R L} {ρ : MaurerCartanAction Γ Φ}
  {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : R}

local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "ιE" => UniversalEnvelopingAlgebra.ι R (L := ofTwoCocycle c)

/-- **The divided change of a current.** If `φ g u = u` and `a B(θ g, u) = 0`, so that `g` fixes the
generator `ι(u)` of `Û_a`, the divided change of its lift `ι(u)` in `A_ℏ` is the scalar
`-B(θ g, u)`. For the action of loops this applies for instance to every current of a commutative
group at the central value `a = 0`. -/
theorem levelDividedDifference_levelDeformationAut_ι_ofProd {g : Γ}
    {u : currentAlgebra R L} (hu : ρ.toMonoidHom g u = u)
    (ha : a * residueProductPairing R L Φ (ρ.logDeriv g) u = 0) :
    levelDividedDifference (ρ.levelDeformationAut hΦ hΦs a g).toAlgHom
        ⟨_, toLevelDeformation_ι_ofProd_mem_equalizer_levelDeformationAut hu ha⟩ =
      algebraMap R _ (-residueProductPairing R L Φ (ρ.logDeriv g) u) := by
  have hsmul : residueProductPairing R L Φ (ρ.logDeriv g) u •
      algebraMap R (LevelDeformation Φ hΦ hΦs a) a = 0 := by
    rw [Algebra.smul_def, ← map_mul, mul_comm, ha, map_zero]
  refine (AlgHom.dividedDifference_eq_of_mul_eq _ _ _ _ ?_).trans (AlgHom.commutes _ _)
  rw [AlgEquiv.toAlgHom_apply, levelDeformationAut_toLevelDeformation_ι_ofProd, hu,
    sub_sub_cancel_left, smul_add, hsmul, zero_add, ← Algebra.commutes, ← Algebra.smul_def,
    neg_smul]

/-- **The divided changes correct the divided commutator.** Let a monoid `M` act through `Γ`, let
`x` in `A_ℏ` be a lift of an element of `Û_a` which `M` fixes, and let `δ` be the derivation
`y mod ℏ ↦ [x, y] / ℏ mod ℏ` of `Û_a`. Then `g ∘ δ ∘ g⁻¹ = δ + ad (b g)` for `g` in `M`, where
`b g = (g x - x) / ℏ mod ℏ`, and `b (g h) = b g + g (b h)`. -/
theorem isInnerCorrection_levelDeformationAut {M : Type*} [Monoid M]
    (f : M →* Γ) {x : LevelDeformation Φ hΦ hΦs a}
    (hx : ∀ g, ρ.completedEnvelopingAut hΦ hΦs a (f g) (levelSpecialization Φ hΦ hΦs a x) =
      levelSpecialization Φ hΦ hΦs a x)
    {δ : derivationLieAlgebra R (CompletedEnveloping Φ hΦ hΦs a)}
    (hδ : ∀ y, ∃ q, levelParameter Φ hΦ hΦs a * q = x * y - y * x ∧
      (δ : Module.End R _) (levelSpecialization Φ hΦ hΦs a y) =
        levelSpecialization Φ hΦ hΦs a q) :
    derivationLieAlgebra.IsInnerCorrection ((MulSemiringAction.toRingAut
        (CompletedEnveloping Φ hΦ hΦs a ≃ₐ[R] CompletedEnveloping Φ hΦ hΦs a) _).comp
          ((ρ.completedEnvelopingAut hΦ hΦs a).comp f)) δ
      fun g ↦ levelDividedDifference (ρ.levelDeformationAut hΦ hΦs a (f g)).toAlgHom
        ⟨x, mem_equalizer_levelDeformationAut_iff.2 (hx g)⟩ :=
  isInnerCorrection_levelDividedDifference (ρ := (ρ.levelDeformationAut hΦ hΦs a).comp f)
    (fun g ↦ ρ.levelDeformationAut_levelParameter hΦ hΦs a (f g))
    (fun g ↦ ρ.levelSpecialization_levelDeformationAut hΦ hΦs a (f g))
    (fun g ↦ mem_equalizer_levelDeformationAut_iff.2 (hx g)) hδ

end Free

end TauCeti.CurrentAlgebra.MaurerCartanAction
