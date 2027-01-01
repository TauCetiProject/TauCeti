/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.SmoothEquivalence.CentralCharacter.Basic
public import TauCeti.Algebra.Lie.Current.ExtendedAffine.Center
public import TauCeti.Algebra.Lie.Current.ExtendedAffine.Verma
public import TauCeti.Algebra.Lie.Current.Sugawara.Degree
public import TauCeti.Algebra.Lie.HighestWeight.Casimir
import TauCeti.Algebra.Lie.Current.ExtendedAffine.Verma.Induced
import TauCeti.Algebra.Lie.HighestWeight.Module
import TauCeti.Algebra.Lie.Submodule.Atom
import TauCeti.Algebra.Lie.Weights.Eigenvector

/-!
# The central character of an extended Verma module

Let `L` be a split semisimple Lie algebra over a field `K` of characteristic zero, with a splitting
Cartan subalgebra `H`, a base of its root system and the corresponding Borel subalgebra. Let
`M(λ, δ)` be the extended Verma module of highest weight `λ ∈ H^*` at the central value `a`, induced
from the character of the Borel subalgebra which extends `λ`. It is a smooth module over
`U' = U(ĝ') / (ι K - a)`, so the completed enveloping algebra `Û'` acts on it. This file proves that
the center of `Û'` acts by scalars and computes one of them.

The argument is the one for finite-dimensional semisimple Lie algebras. A central element `z`
commutes with `d` and with `H ⊗ 1`, so `z v` has the eigenvalues `δ` and `λ` of the generator `v`.
The `δ`-eigenspace of `d` is spanned by the products of constant currents applied to `v`, so it is a
highest weight module for the finite-dimensional algebra `L ⊗ 1`, and the `λ`-weight space of such a
module is the line `K v` (`TauCeti.CurrentAlgebra.mem_span_extendedVermaGenerator`). Hence `z v` is
a multiple of `v`. As `v` is nonzero and generates `M(λ, δ)`, the multiple is determined by `z`, and
`z` acts by it on the whole module. This gives an algebra morphism `Z(Û') → K`, the **central
character** of `M(λ, δ)` (`TauCeti.CurrentAlgebra.extendedVermaCentralCharacter`).

Suppose that `Φ = k • κ_L` and `1 - 2 a k ≠ 0`, that is, the level is not critical. The Sugawara
degree element `D_κ = -L₀` then implements the degree derivation, so `D' = d - D_κ` is a central
element of `Û'`. On `v`, which is killed by the currents of positive order, the normally ordered sum
`S₀ = (1 - 2 a k) L₀` reduces to the Casimir element of `L ⊗ 1`. Hence `D'` acts on `M(λ, δ)` by

`δ + (⟨λ + ρ, λ + ρ⟩ - ⟨ρ, ρ⟩) / (1 - 2 a k)`

(`TauCeti.CurrentAlgebra.extendedVermaCentralCharacter_shiftedDegreeElement`), where `⟨ , ⟩` is the
form on `H^*` dual to the Killing form. Multiplied by `1 - 2 a k`, this is the eigenvalue of the
Casimir operator of `ĝ'` on `M(λ, δ)`.

## Main definitions

* `TauCeti.CurrentAlgebra.extendedVermaCentralCharacter`: the algebra morphism `Z(Û') → K`.

## Main results

* `TauCeti.CurrentAlgebra.mem_span_extendedVermaGenerator`: the vectors of `M(λ, δ)` with the
  eigenvalues of the generator under `d` and `H ⊗ 1` are its multiples.
* `TauCeti.CurrentAlgebra.limSmul_extendedVermaModule_of_mem_center`: the center acts on `M(λ, δ)`
  through the central character.
* `TauCeti.CurrentAlgebra.smoothCentralCharacterModules_extendedVermaModule`: so `M(λ, δ)` is an
  object of the category of smooth modules with this central character.
* `TauCeti.CurrentAlgebra.limSmul_completedToExtended_sugawaraMode_zero`: `S₀` acts on the generator
  by the Casimir scalar, at every level.
* `TauCeti.CurrentAlgebra.extendedVermaCentralCharacter_shiftedDegreeElement`: the value of the
  central character at `D'`.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, 3rd ed., Cambridge University Press, 1990,
  §2.6 and §12.8, for the Casimir operator of a Kac--Moody algebra and its relation to `L₀`.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press, 2007,
  §4.3.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §23.2, for the
  central characters of the Verma modules of `L`.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open HahnSeries LieAlgebra LieModule TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι)

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

/-! ### The constant currents -/

section ConstantCurrents

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)

local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "UK'" =>
  CentralQuotient R (toExtendedResidueExtension Φ hΦ hΦs (centralElement c)) a

/-- The Lie algebra morphism `x ↦ x ⊗ 1` from `L` to `U'`: the residue cocycle vanishes on constant
currents. -/
private def constantCurrent : L →ₗ⁅R⁆ UK' where
  toLinearMap := (toExtendedEnveloping Φ hΦ hΦs a).toLinearMap ∘ₗ envelopingι c a ∘ₗ
    TensorProduct.mk R R⸨X⸩ L 1
  map_lie' {x y} := by
    have h := congrArg (toExtendedEnveloping Φ hΦ hΦs a)
      (envelopingι_mul_sub_mul_residuePairing Φ hΦ hΦs a (1 ⊗ₜ x) (1 ⊗ₜ y))
    have h0 : residuePairing R L Φ (1 ⊗ₜ x) (1 ⊗ₜ y) = 0 := by
      simp [residuePairing_tmul, ← single_zero_one]
    rw [h0, mul_zero, map_zero, add_zero, map_sub, map_mul, map_mul,
      LieAlgebra.ExtendScalars.bracket_tmul, one_mul] at h
    exact h.symm

private theorem constantCurrent_apply (x : L) : constantCurrent Φ hΦ hΦs a x =
    toExtendedEnveloping Φ hΦ hΦs a (envelopingι c a (1 ⊗ₜ x)) :=
  (rfl)

variable (N : Type*) [AddCommGroup N] [Module R N]
  [Module (CentralQuotient R (toExtendedResidueExtension Φ hΦ hΦs
    (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs))) a) N]
  [IsScalarTower R (CentralQuotient R (toExtendedResidueExtension Φ hΦ hΦs
    (centralElement (twoCocycleOfBilinear R L Φ hΦ hΦs))) a) N]

/-- The `L`-module structure of a `U'`-module through the constant currents. -/
@[instance_reducible]
private def constantLieRingModule : LieRingModule L N :=
  LieRingModule.compLieHom N ((AlgHom.toLieHom (Algebra.lsmul R R N)).comp
    (constantCurrent Φ hΦ hΦs a))

private theorem constantLie_def (x : L) (n : N) :
    letI := constantLieRingModule Φ hΦ hΦs a N
    ⁅x, n⁆ = toExtendedEnveloping Φ hΦ hΦs a (envelopingι c a (1 ⊗ₜ x)) • n :=
  rfl

private theorem constantLieModule :
    letI := constantLieRingModule Φ hΦ hΦs a N
    LieModule R L N :=
  LieModule.compLieHom N ((AlgHom.toLieHom (Algebra.lsmul R R N)).comp
    (constantCurrent Φ hΦ hΦs a))

end ConstantCurrents

section Borel

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)
  (b : (IsKilling.rootSystem H).Base) (lam : Module.Dual K H) (δ : K)

local notation "c" => twoCocycleOfBilinear K L Φ hΦ hΦs
local notation "UK'" =>
  CentralQuotient K (toExtendedResidueExtension Φ hΦ hΦs (centralElement c)) a
local notation "M" => ExtendedVermaModule Φ hΦ hΦs a (borelCharacter H b lam) δ
local notation "v" => extendedVermaGenerator Φ hΦ hΦs a (borelCharacter H b lam) δ
local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "Û'" => ExtendedCompletedEnveloping Φ hΦ hΦs a
local notation "dU" => CentralQuotient.ι (toExtendedResidueExtension Φ hΦ hΦs (centralElement c)) a
  (degreeElement Φ hΦ hΦs)

/-- For the constant currents, the generator of `M(λ, δ)` is a highest weight vector of weight
`λ`. -/
private theorem isHighestWeightVector_extendedVermaGenerator :
    letI := constantLieRingModule Φ hΦ hΦs a M
    IsHighestWeightVector b lam v := by
  let := constantLieRingModule Φ hΦ hΦs a M
  refine isHighestWeightVector_iff.2 ⟨extendedVermaGenerator_ne_zero, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [constantLie_def, toExtendedEnveloping_envelopingι_one_tmul_smul_extendedVermaGenerator
      ⟨(x : L), le_borelSubalgebra H b x.property⟩, borelCharacter_apply_of_mem_cartan _ _ _
        x.property]
  · rw [constantLie_def, toExtendedEnveloping_envelopingι_one_tmul_smul_extendedVermaGenerator
      ⟨x, positiveNilradical_le_borelSubalgebra H b hx⟩,
      borelCharacter_apply_of_mem_positiveNilradical _ _ _ hx, zero_smul]

/-- **The top weight space of `M(λ, δ)` is a line.** A vector on which `d` acts by `δ` and the
constant currents `h ⊗ 1` with `h ∈ H` act by `λ` is a multiple of the generator. -/
theorem mem_span_extendedVermaGenerator {w : M} (hd : dU • w = δ • w)
    (hw : ∀ x : H, toExtendedEnveloping Φ hΦ hΦs a (envelopingι c a (1 ⊗ₜ (x : L))) • w =
      lam x • w) : w ∈ Submodule.span K {v} := by
  let := constantLieRingModule Φ hΦ hΦs a M
  have := constantLieModule Φ hΦ hΦs a M
  have hv := isHighestWeightVector_extendedVermaGenerator Φ hΦ hΦs a b lam δ
  -- The top `d`-eigenspace lies in the `L`-submodule generated by `v`, a highest weight module.
  have hwN : w ∈ LieSubmodule.lieSpan K L ({v} : Set M) := by
    have htop : w ∈ (Algebra.lsmul K K M dU).eigenspace δ :=
      Module.End.mem_eigenspace_iff.2 hd
    rw [eigenspace_extendedVermaModule_self_eq_span] at htop
    refine Submodule.span_le (p := (LieSubmodule.lieSpan K L ({v} : Set M)).toSubmodule).2 ?_ htop
    rintro _ ⟨l, rfl⟩
    induction l with
    | nil => simpa using LieSubmodule.subset_lieSpan (R := K) (L := L) (Set.mem_singleton v)
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, mul_smul, ← constantLie_def]
      exact LieSubmodule.lie_mem _ ih
  have hgen := isHighestWeightVector_generator hv
  have hmem : (⟨w, hwN⟩ : LieSubmodule.lieSpan K L ({v} : Set M)) ∈
      genWeightSpace (LieSubmodule.lieSpan K L ({v} : Set M)) (lam : H → K) :=
    mem_genWeightSpace_of_forall_lie_eq_smul fun x ↦ Subtype.ext (hw x)
  rw [← LieSubmodule.mem_toSubmodule,
    genWeightSpace_eq_span_singleton_of_isHighestWeightVector_of_lieSpan_eq_top hgen
      (lieSpan_singleton_eq_top_of_lieSpan_eq rfl), Submodule.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  exact Submodule.mem_span_singleton.2 ⟨r, congrArg Subtype.val hr⟩

/-! ### The central character -/

local notation "hM" => smoothModules_natCast_extendedVermaModule Φ hΦ hΦs a
  (borelCharacter H b lam) δ

/-- A central element of `Û'` maps the generator of `M(λ, δ)` to a multiple of it. -/
private theorem exists_limSmul_extendedVermaGenerator_eq (z : Subalgebra.center K Û') :
    ∃ r : K, r • v = ModuleTower.limSmul hM (z : Û') v := by
  have hz (u : UK') : u • ModuleTower.limSmul hM (z : Û') v =
      ModuleTower.limSmul hM (z : Û') (u • v) :=
    (ExtendedCompletedEnveloping.limSmul_smul_of_mem_center hM z.property u v).symm
  have hr (r : K) : ModuleTower.limSmul hM (z : Û') (r • v) =
      r • ModuleTower.limSmul hM (z : Û') v := by
    rw [← algebraMap_smul UK' r v, ← hz, algebraMap_smul]
  refine Submodule.mem_span_singleton.1
    (mem_span_extendedVermaGenerator Φ hΦ hΦs a b lam δ ?_ fun x ↦ ?_)
  · rw [hz, ι_degreeElement_smul_extendedVermaGenerator, hr]
  · rw [hz, toExtendedEnveloping_envelopingι_one_tmul_smul_extendedVermaGenerator
      ⟨(x : L), le_borelSubalgebra H b x.property⟩, borelCharacter_apply_of_mem_cartan _ _ _
        x.property, hr]

/-- **The central character of `M(λ, δ)`**: the algebra morphism from the center of `Û'` to `K`
giving the scalar by which a central element acts on the extended Verma module. -/
def extendedVermaCentralCharacter : Subalgebra.center K Û' →ₐ[K] K :=
  have hinj : Function.Injective fun r : K ↦ r • v :=
    smul_left_injective K extendedVermaGenerator_ne_zero
  have hχ (z : Subalgebra.center K Û') :=
    (exists_limSmul_extendedVermaGenerator_eq Φ hΦ hΦs a b lam δ z).choose_spec
  have hsmul (z : Subalgebra.center K Û') (r : K) : ModuleTower.limSmul hM (z : Û') (r • v) =
      r • ModuleTower.limSmul hM (z : Û') v := by
    rw [← algebraMap_smul UK' r v, ExtendedCompletedEnveloping.limSmul_smul_of_mem_center hM
      z.property, algebraMap_smul]
  AlgHom.ofLinearMap
    { toFun z := (exists_limSmul_extendedVermaGenerator_eq Φ hΦ hΦs a b lam δ z).choose
      map_add' z w := hinj <| by
        beta_reduce
        rw [add_smul, hχ, hχ, hχ]
        exact ModuleTower.add_limSmul hM _ _ v
      map_smul' r z := hinj <| by
        beta_reduce
        rw [RingHom.id_apply, smul_assoc, hχ, hχ]
        exact ModuleTower.smul_limSmul hM r _ v }
    (hinj <| by
      refine (hχ 1).trans ?_
      have h := ExtendedCompletedEnveloping.algebraMap_limSmul hM 1 v
      simpa using h)
    (fun z w ↦ hinj <| by
      refine (hχ (z * w)).trans ?_
      refine (ExtendedCompletedEnveloping.mul_limSmul hM z w v).trans ?_
      rw [← hχ w, hsmul, ← hχ z, smul_smul, mul_comm]
      rfl)

/-- **The center of `Û'` acts on `M(λ, δ)` through the central character.** -/
@[simp]
theorem limSmul_extendedVermaModule_of_mem_center (z : Subalgebra.center K Û') (w : M) :
    ModuleTower.limSmul hM (z : Û') w =
      extendedVermaCentralCharacter Φ hΦ hΦs a b lam δ z • w := by
  obtain ⟨u, rfl⟩ := exists_smul_extendedVermaGenerator_eq w
  rw [ExtendedCompletedEnveloping.limSmul_smul_of_mem_center hM z.property, smul_comm]
  exact congrArg (u • ·)
    (exists_limSmul_extendedVermaGenerator_eq Φ hΦ hΦs a b lam δ z).choose_spec.symm

/-- **`M(λ, δ)` has a central character**: it is an object of the category of smooth `U'`-modules on
which the center of `Û'` acts through `extendedVermaCentralCharacter`. -/
theorem smoothCentralCharacterModules_extendedVermaModule :
    ModuleTower.smoothCentralCharacterModules
      (exists_forall_mul_mem_extendedOrderLeftIdeal_natCast Φ hΦ hΦs a)
      (extendedVermaCentralCharacter Φ hΦ hΦs a b lam δ) (ModuleCat.of UK' M) :=
  (ModuleTower.smoothCentralCharacterModules_iff _ _).2 ⟨hM, fun z w ↦
    (limSmul_extendedVermaModule_of_mem_center Φ hΦ hΦs a b lam δ z w).trans
      (algebraMap_smul UK' _ w).symm⟩

/-- The central character takes the value `r` at `z` as soon as `z` maps the generator `v` to
`r v`. -/
theorem extendedVermaCentralCharacter_eq_of_limSmul_eq {z : Subalgebra.center K Û'} {r : K}
    (h : ModuleTower.limSmul hM (z : Û') v = r • v) :
    extendedVermaCentralCharacter Φ hΦ hΦs a b lam δ z = r :=
  smul_left_injective K extendedVermaGenerator_ne_zero <|
    (limSmul_extendedVermaModule_of_mem_center Φ hΦ hΦs a b lam δ z v).symm.trans h

/-! ### The value on the shifted degree element -/

/-- **The Segal--Sugawara mode `S₀` acts on the generator of `M(λ, δ)` by the Casimir scalar**
`⟨λ + ρ, λ + ρ⟩ - ⟨ρ, ρ⟩`, for every invariant form `Φ` and every central value. -/
theorem limSmul_completedToExtended_sugawaraMode_zero :
    ModuleTower.limSmul hM (completedToExtended Φ hΦ hΦs a (sugawaraMode Φ hΦ hΦs a 0)) v =
      casimirScalar b lam • v := by
  classical
  let := constantLieRingModule Φ hΦ hΦs a M
  have := constantLieModule Φ hΦ hΦs a M
  have hv := isHighestWeightVector_extendedVermaGenerator Φ hΦ hΦs a b lam δ
  set bs := Module.finBasis K L
  -- Restrict `M(λ, δ)` to `U`, where the action of `S₀` is a finite sum.
  have hM' : smoothModules (fun n : ℕ ↦ orderLeftIdeal Φ hΦ hΦs a n)
      ((ModuleCat.restrictScalars (toExtendedEnveloping Φ hΦ hΦs a).toRingHom).obj
        (ModuleCat.of UK' M)) :=
    smoothModules_restrictScalars (toExtendedEnveloping Φ hΦ hΦs a).toRingHom
      (fun n ↦ ⟨n, fun _ hx ↦ toExtendedEnveloping_mem_extendedOrderLeftIdeal hx⟩) hM
  have hres (u : CentralQuotient K (centralElement c) a) :=
    @ModuleCat.restrictScalars.smul_def _ _ _ _ (toExtendedEnveloping Φ hΦ hΦs a).toRingHom
      (ModuleCat.of UK' M) u v
  refine (ModuleTower.limSmul_restrictScalars hM (continuous_completedToExtended Φ hΦ hΦs a)
    (completedToExtended_toLimQuotients Φ hΦ hΦs a) hM' _ v).symm.trans ?_
  refine (limSmul_sugawaraMode hM' bs 0 (N := 1) fun x hx ↦ ?_).trans ?_
  · refine (hres _).trans ?_
    exact smul_extendedVermaGenerator_eq_zero_iff.2
      (extendedOrderLeftIdeal_le_extendedVermaLeftIdeal
        (toExtendedEnveloping_mem_extendedOrderLeftIdeal (by simpa using hx)))
  -- The summands `yᵢ xᵢ` of the normal ordering add up to the Casimir element `∑ xᵢ yᵢ`.
  have hsum : ∑ i, ⁅bs i, ⁅killingDualBasis bs i, v⁆⁆ =
      ∑ i, ⁅killingDualBasis bs i, ⁅bs i, v⁆⁆ := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp only [← lie_lie]
    rw [← sum_lie, sum_lie_killingDualBasis_eq_zero, zero_lie]
  rw [← casimir_smul_of_isHighestWeightVector hv, casimirElement_eq_sum bs, map_sum,
    LinearMap.sum_apply]
  simp only [map_mul, mul_apply_eq_comp, UniversalEnvelopingAlgebra.representation_ι,
    LieModule.toEnd_apply_apply]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show Finset.Ico (min ((0 : ℤ) + 1 - (1 : ℕ)) 0) (1 : ℕ) = {0} by decide,
    Finset.sum_singleton, normalOrderedSummand_of_le le_rfl, sub_zero, single_zero_one]
  refine (hres _).trans ?_
  rw [constantLie_def, constantLie_def, smul_smul]
  exact congrArg (· • v) (map_mul (toExtendedEnveloping Φ hΦ hΦs a) _ _)

/-- **The central character at the shifted degree element.** If `Φ = k • κ_L` and
`1 - 2 a k ≠ 0`, so that the level is not critical, the central element `D' = d - D_κ` of `Û'`, for
the Sugawara degree element `D_κ = -L₀`, acts on `M(λ, δ)` by
`δ + (⟨λ + ρ, λ + ρ⟩ - ⟨ρ, ρ⟩) / (1 - 2 a k)`. -/
theorem extendedVermaCentralCharacter_shiftedDegreeElement {k : K} (h : Φ = k • killingForm K L)
    (hk : 1 - 2 * a * k ≠ 0) :
    extendedVermaCentralCharacter Φ hΦ hΦs a b lam δ
        ⟨shiftedDegreeElement Φ hΦ hΦs a (sugawaraDegree Φ hΦ hΦs a k),
          shiftedDegreeElement_mem_center (sugawaraDegree_mul_sub_mul h hk)⟩ =
      δ + (1 - 2 * a * k)⁻¹ * casimirScalar b lam := by
  refine extendedVermaCentralCharacter_eq_of_limSmul_eq Φ hΦ hΦs a b lam δ ?_
  have h0 : shiftedDegreeElement Φ hΦ hΦs a (sugawaraDegree Φ hΦ hΦs a k) =
      completedDegreeElement Φ hΦ hΦs a +
        (1 - 2 * a * k)⁻¹ • completedToExtended Φ hΦ hΦs a (sugawaraMode Φ hΦ hΦs a 0) := by
    rw [shiftedDegreeElement_def, sugawaraDegree_def, sugawaraVirasoro_def, map_neg, map_smul,
      sub_neg_eq_add]
  refine (congrArg (ModuleTower.limSmul hM · v) h0).trans ?_
  refine (ModuleTower.add_limSmul hM _ _ v).trans ?_
  rw [add_smul, mul_smul, completedDegreeElement_def]
  refine congrArg₂ (· + ·) ((limSmul_toExtendedCompletedEnveloping hM _ v).trans
    ι_degreeElement_smul_extendedVermaGenerator) ?_
  refine (ModuleTower.smul_limSmul hM _ _ v).trans ?_
  rw [limSmul_completedToExtended_sugawaraMode_zero]

end Borel

end TauCeti.CurrentAlgebra
