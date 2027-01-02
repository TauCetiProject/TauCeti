/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.ExtendedAffine.Center
public import TauCeti.Algebra.Lie.Current.MaurerCartan.VectorField

/-!
# Maurer–Cartan actions on the extended affine algebra

Let `Φ` be an invariant symmetric bilinear form on a Lie algebra `L` over a commutative ring `R`,
let `ĝ = L((t)) ⊕ R K` be the residue central extension of the currents, and let `ĝ' = ĝ ⋊ R d` be
the extended affine algebra, with `d = t d/dt`. Let `(φ, θ)` be a Maurer–Cartan action of a group
`Γ` (`TauCeti.CurrentAlgebra.MaurerCartanAction`), for instance `φ = Ad` and `θ = dlog` for a group
of loops. It acts on `ĝ` by `g · (u + b K) = φ g u + (b - B(θ g, φ g u)) K`, where
`B(f ⊗ x, h ⊗ y) = Res(f h dt) Φ(x, y)`. This file extends the action to `ĝ'`, to the enveloping
algebra `U' = U(ĝ') / (ι K - a)` and to its completion `Û' = lim_n U' / I'_n`.

Suppose that every `φ g` commutes with multiplication by `t`, as `Ad` does. Then `φ g` commutes
with `t d/dt` only up to the inner derivation of `t θ g`, so `g` cannot fix `d` in general. For
every scalar `b g` the action of `g` on `ĝ` extends to `ĝ'` by `g · d = d - t θ g + b g K`. These
extensions are an action of the group if `b (g g') = b g + b g' + B(θ g, φ g (t θ g'))`. Let `r`
be a scalar with `2 r Φ = Φ`, for instance `r = 1 / 2` if `2` is invertible. Then
`b g = r B(θ g, t θ g)` has this property, and

`g · d = d - t θ g + r B(θ g, t θ g) K`

defines an action of `Γ` on `ĝ'`.

For an element with `θ g = t⁻¹ ⊗ z`, such as the loop `t^λ` of a cocharacter `λ` with `z = dλ(1)`,
and for `y ∈ L` fixed by `φ g`, this gives

`g · y = y - Φ(z, y) K`, `g · d = d - z + r Φ(z, z) K`.

For `r = 1 / 2` these are the formulas of [Kac, §6.5] for the translation by `β = -z` with respect
to the form `(x | y) = -Φ(x, y)`, namely `y ↦ y - (β | y) K` and `d ↦ d + β - (β | β) K / 2`.

## Main definitions

In the namespace `TauCeti.CurrentAlgebra.MaurerCartanAction`:

* `extendedLift`: the action on the extended affine algebra `ĝ'`.
* `extendedEnvelopingAut`: the action on `U' = U(ĝ') / (ι K - a)`.
* `extendedCompletedEnvelopingAut`: the action on the completion `Û'`.

## Main results

In the namespace `TauCeti.CurrentAlgebra.MaurerCartanAction`:

* `extendedLift_degreeElement_eq`: the formula for `g · d`.
* `extendedLift_ofProd_of_eq_single_tmul` and `extendedLift_degreeElement_of_logDeriv_eq`: the
  translation formulas.
* `extendedCompletedEnvelopingAut_completedToExtended` and
  `extendedCompletedEnvelopingAut_completedDegreeElement`: the action on `Û'` extends the action on
  `Û`, and moves the image of `d` by the correction `vectorFieldCorrection` of `t d/dt`.
* `limπ_extendedCompletedEnvelopingAut`: the coordinates of the action on `Û'` in the quotients
  `U' / I'_n`.
* `eq_extendedCompletedEnvelopingAut`: the action on `Û'` is determined by these values and
  continuity.
* `extendedLift_comp`, `extendedEnvelopingAut_comp` and `extendedCompletedEnvelopingAut_comp`: the
  actions restrict along a homomorphism of groups.
* `extendedCompletedEnvelopingAut_shiftedDegreeElement_of_mem_commutator`: if `D ∈ Û` satisfies
  `⁅D, x⁆ = t d/dt x` and `Γ` fixes the center of `Û`, then the commutator subgroup of `Γ` fixes the
  central element `d - D` of `Û'`.

## References

* V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., §6.5, for the translations in the affine
  Weyl group and their action on `𝔥 ⊕ ℂ K ⊕ ℂ d`.
* A. Pressley and G. Segal, *Loop Groups*, §4.9, for the action of the loop group on the affine
  algebra with the degree derivation adjoined.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, for the action of the loop group on the affine Kac–Moody algebra.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open HahnSeries LieAlgebra LieModule.Cohomology TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement ofProd_eq_add_smul_centralElement)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra.MaurerCartanAction

variable {R L Γ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Group Γ]
  {Φ : LinearMap.BilinForm R L} (ρ : MaurerCartanAction Γ Φ)
  (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) {r : R} (hr : (2 * r) • Φ = Φ)
  (ht : ∀ g u, ρ.toMonoidHom g ((single 1 1 : R⸨X⸩) • u) =
    (single 1 1 : R⸨X⸩) • ρ.toMonoidHom g u)

local notation "C" => currentAlgebra R L
local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "E'" => extendedResidueExtension Φ hΦ hΦs
local notation "j" => toExtendedResidueExtension Φ hΦ hΦs
local notation "d" => degreeElement Φ hΦ hΦs

/-! ### The action on the extended affine algebra -/

/-- **The action of a Maurer–Cartan action on the extended affine algebra** `ĝ ⋊ R d`. It extends
the action `TauCeti.CurrentAlgebra.MaurerCartanAction.lift` on `ĝ`, and
`g · d = d - t θ g + r B(θ g, t θ g) K`, where `2 r Φ = Φ`. -/
def extendedLift : Γ →* (E' ≃ₗ⁅R⁆ E') :=
  extendedResidueExtensionAutHom Φ hΦ hΦs (ρ.lift hΦ hΦs)
    (ρ.extensionVectorFieldCorrection hΦ hΦs r (single 1 1))
    (fun g _ ↦ extensionVectorFieldCorrection_mul hr (ht g _))
    (fun g x ↦ lift_vectorFieldExtensionDerivation (ht g) r x)

/-- The action on the extended affine algebra extends the action on `ĝ`. -/
@[simp]
theorem extendedLift_toExtendedResidueExtension (g : Γ) (x : ofTwoCocycle c) :
    ρ.extendedLift hΦ hΦs hr ht g (j x) = j (ρ.lift hΦ hΦs g x) :=
  extendedResidueExtensionAutHom_toExtendedResidueExtension _ _ g x

/-- The action moves the degree element `d` by the correction of the vector field `t d/dt`. -/
@[simp]
theorem extendedLift_degreeElement (g : Γ) :
    ρ.extendedLift hΦ hΦs hr ht g d =
      j (ρ.extensionVectorFieldCorrection hΦ hΦs r (single 1 1) g) + d :=
  extendedResidueExtensionAutHom_degreeElement _ _ g

/-- **The action on the degree element**: `g · d = d - t θ g + r B(θ g, t θ g) K`. -/
theorem extendedLift_degreeElement_eq (g : Γ) :
    ρ.extendedLift hΦ hΦs hr ht g d =
      d - j (ofProd c ((single 1 1 : R⸨X⸩) • ρ.logDeriv g, 0)) +
        (r * residueProductPairing R L Φ (ρ.logDeriv g)
          ((single 1 1 : R⸨X⸩) • ρ.logDeriv g)) • j (centralElement c) := by
  have hneg (u : C) : ofProd c (-u, 0) = -ofProd c (u, 0) := by
    simpa [coe_ofProdLinearEquiv] using map_neg (ofProdLinearEquiv c) (u, 0)
  rw [extendedLift_degreeElement, extensionVectorFieldCorrection_def,
    ofProd_eq_add_smul_centralElement, map_add, map_smul, LinearEquiv.apply_symm_apply, hneg,
    map_neg]
  abel

/-- The action on the extended affine algebra fixes `K`. -/
theorem extendedLift_centralElement (g : Γ) :
    ρ.extendedLift hΦ hΦs hr ht g (j (centralElement c)) = j (centralElement c) := by
  rw [extendedLift_toExtendedResidueExtension, lift_centralElement]

/-! ### Translations -/

section Translation

variable {z : L} {g : Γ}

/-- **A translation on modes.** Let `θ g = t⁻¹ ⊗ z`, and suppose that `φ g` sends the current `u` to
the mode `s tᵐ ⊗ y`. Then `g` sends `u` to `s tᵐ ⊗ y`, minus `s Φ(z, y) K` if `m = 0`. -/
theorem extendedLift_ofProd_of_eq_single_tmul (hg : ρ.logDeriv g = single (-1) 1 ⊗ₜ z)
    {u : C} {y : L} {m : ℤ} {s : R} (hu : ρ.toMonoidHom g u = (single m s : R⸨X⸩) ⊗ₜ y) :
    ρ.extendedLift hΦ hΦs hr ht g (j (ofProd c (u, 0))) =
      j (ofProd c (single m s ⊗ₜ y, 0)) -
        (if m = 0 then s * Φ z y else 0) • j (centralElement c) := by
  rw [extendedLift_toExtendedResidueExtension, lift_apply,
    maurerCartanLiftEquiv_ofProd_of_eq_single_tmul hΦ hΦs _ hg hu, map_sub, map_smul]

/-- **A translation on the degree element.** If `θ g = t⁻¹ ⊗ z`, then
`g · d = d - z + r Φ(z, z) K`. -/
theorem extendedLift_degreeElement_of_logDeriv_eq (hg : ρ.logDeriv g = single (-1) 1 ⊗ₜ z) :
    ρ.extendedLift hΦ hΦs hr ht g d =
      d - j (ofProd c ((1 : R⸨X⸩) ⊗ₜ z, 0)) + (r * Φ z z) • j (centralElement c) := by
  rw [extendedLift_degreeElement_eq, hg]
  simp [residueProductPairing_tmul, LaurentSeries.residueProductPairing_apply,
    TensorProduct.smul_tmul']

end Translation

/-! ### The action on the level enveloping algebra -/

variable (a : R)

local notation "UK" => CentralQuotient R (centralElement c) a
local notation "UK'" => CentralQuotient R (j (centralElement c)) a
local notation "k" => toExtendedEnveloping Φ hΦ hΦs a

/-- **The action on the level enveloping algebra of the extended affine algebra**
`U(ĝ') / (ι K - a)`, by the algebra automorphisms induced by the action on `ĝ'`, which fixes
`K`. -/
def extendedEnvelopingAut : Γ →* (UK' ≃ₐ[R] UK') :=
  CentralQuotient.autHom (ρ.extendedLift hΦ hΦs hr ht)
    (ρ.extendedLift_centralElement hΦ hΦs hr ht)

/-- The action on the canonical image of the extended affine algebra. -/
@[simp]
theorem extendedEnvelopingAut_ι (g : Γ) (x : E') :
    ρ.extendedEnvelopingAut hΦ hΦs hr ht a g (CentralQuotient.ι _ a x) =
      CentralQuotient.ι _ a (ρ.extendedLift hΦ hΦs hr ht g x) :=
  CentralQuotient.autHom_ι _ _ g x

/-- **The map `U → U'` is equivariant.** -/
@[simp]
theorem extendedEnvelopingAut_toExtendedEnveloping (g : Γ) (x : UK) :
    ρ.extendedEnvelopingAut hΦ hΦs hr ht a g (k x) = k (ρ.envelopingAut hΦ hΦs a g x) := by
  have h : (ρ.extendedEnvelopingAut hΦ hΦs hr ht a g).toAlgHom.comp k =
      (k).comp (ρ.envelopingAut hΦ hΦs a g).toAlgHom :=
    CentralQuotient.algHom_ext fun x ↦ by simp
  simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] using AlgHom.congr_fun h x

/-- **The order estimate.** For every `g` and every `N` there is `M` with `g · I'_M ⊆ I'_N`, for the
left ideals of `U'` generated by the currents of high order. -/
theorem exists_extendedOrderLeftIdeal_le_comap (g : Γ) (N : ℤ) :
    ∃ M : ℤ, extendedOrderLeftIdeal Φ hΦ hΦs a M ≤
      (extendedOrderLeftIdeal Φ hΦ hΦs a N).comap
        ((ρ.extendedEnvelopingAut hΦ hΦs hr ht a g : UK' →ₐ[R] UK') : UK' →+* UK').toSemilinearMap
    := by
  obtain ⟨M, hM⟩ := ρ.exists_forall_envelopingAut_envelopingι_mem hΦ hΦs a g N
  refine ⟨M, extendedOrderLeftIdeal_le_iff.2 fun u hu ↦ ?_⟩
  simpa using toExtendedEnveloping_mem_extendedOrderLeftIdeal (hM u hu)

/-- The order estimate, for natural orders. -/
theorem exists_nat_extendedOrderLeftIdeal_le_comap (g : Γ) (n : ℕ) :
    ∃ m : ℕ, extendedOrderLeftIdeal Φ hΦ hΦs a m ≤
      (extendedOrderLeftIdeal Φ hΦ hΦs a n).comap
        ((ρ.extendedEnvelopingAut hΦ hΦs hr ht a g : UK' →ₐ[R] UK') : UK' →+* UK').toSemilinearMap
    := by
  obtain ⟨M, hM⟩ := ρ.exists_extendedOrderLeftIdeal_le_comap hΦ hΦs hr ht a g n
  exact ⟨M.toNat, (extendedOrderLeftIdeal_antitone Φ hΦ hΦs a (Int.self_le_toNat M)).trans hM⟩

/-! ### The action on the completion -/

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "Û'" => ExtendedCompletedEnveloping Φ hΦ hΦs a
local notation "eAnti" => extendedOrderLeftIdeal_natCast_antitone Φ hΦ hΦs a
local notation "i" => completedToExtended Φ hΦ hΦs a
local notation "d̂" => completedDegreeElement Φ hΦ hΦs a

/-- **The action on the completed extended enveloping algebra** `Û' = lim_n U' / I'_n`, by the
continuous extensions of the automorphisms of `U'`. -/
def extendedCompletedEnvelopingAut : Γ →* (Û' ≃ₐ[R] Û') :=
  ModuleTower.limQuotientsAutHom
    (exists_forall_mul_mem_extendedOrderLeftIdeal_natCast Φ hΦ hΦs a)
    (ρ.extendedEnvelopingAut hΦ hΦs hr ht a)
    (ρ.exists_nat_extendedOrderLeftIdeal_le_comap hΦ hΦs hr ht a)

/-- The action on the completion is the extension `TauCeti.ModuleTower.limQuotientsAutHom` of the
action on `U'`. -/
theorem extendedCompletedEnvelopingAut_def :
    ρ.extendedCompletedEnvelopingAut hΦ hΦs hr ht a = ModuleTower.limQuotientsAutHom
      (exists_forall_mul_mem_extendedOrderLeftIdeal_natCast Φ hΦ hΦs a)
      (ρ.extendedEnvelopingAut hΦ hΦs hr ht a)
      (ρ.exists_nat_extendedOrderLeftIdeal_le_comap hΦ hΦs hr ht a) :=
  (rfl)

/-- The action on the completion extends the action on `U'`. -/
@[simp]
theorem extendedCompletedEnvelopingAut_toLimQuotients (g : Γ) (x : UK') :
    ρ.extendedCompletedEnvelopingAut hΦ hΦs hr ht a g (ModuleTower.toLimQuotients _ eAnti x) =
      ModuleTower.toLimQuotients _ eAnti (ρ.extendedEnvelopingAut hΦ hΦs hr ht a g x) :=
  ModuleTower.limQuotientsAutHom_toLimQuotients _ _ _ g x

/-- The action on the completion extends the action on `U'`, along the canonical algebra map
`TauCeti.CurrentAlgebra.toExtendedCompletedEnveloping`. -/
theorem extendedCompletedEnvelopingAut_toExtendedCompletedEnveloping (g : Γ) (x : UK') :
    ρ.extendedCompletedEnvelopingAut hΦ hΦs hr ht a g
        (toExtendedCompletedEnveloping Φ hΦ hΦs a x) =
      toExtendedCompletedEnveloping Φ hΦ hΦs a (ρ.extendedEnvelopingAut hΦ hΦs hr ht a g x) := by
  simp only [coe_toExtendedCompletedEnveloping, extendedCompletedEnvelopingAut_toLimQuotients]

/-- Each element of the group acts continuously on the completion. -/
theorem continuous_extendedCompletedEnvelopingAut (g : Γ) :
    Continuous (ρ.extendedCompletedEnvelopingAut hΦ hΦs hr ht a g) :=
  ModuleTower.continuous_limQuotientsAutHom _ _ _ g

/-- The algebra morphism underlying the action of `g` on the completion is the extension
`TauCeti.CurrentAlgebra.extendedCompletedEnvelopingMap` of its action on `U'`. -/
theorem extendedCompletedEnvelopingAut_toAlgHom (g : Γ) :
    (ρ.extendedCompletedEnvelopingAut hΦ hΦs hr ht a g : Û' →ₐ[R] Û') =
      extendedCompletedEnvelopingMap (ρ.extendedEnvelopingAut hΦ hΦs hr ht a g : UK' →ₐ[R] UK')
        (ρ.exists_nat_extendedOrderLeftIdeal_le_comap hΦ hΦs hr ht a g) :=
  eq_extendedCompletedEnvelopingMap _ _
    (ρ.continuous_extendedCompletedEnvelopingAut hΦ hΦs hr ht a g) fun x ↦
      ρ.extendedCompletedEnvelopingAut_toExtendedCompletedEnveloping hΦ hΦs hr ht a g x

/-- An element `g` acts on the completion by the isomorphism
`TauCeti.CurrentAlgebra.extendedCompletedEnvelopingEquiv` which extends its action on `U'`. By
`TauCeti.CurrentAlgebra.MaurerCartanAction.exists_nat_extendedOrderLeftIdeal_le_comap` for `g⁻¹` the
inverse satisfies the order estimate. -/
theorem extendedCompletedEnvelopingAut_apply (g : Γ)
    (hg : ∀ n : ℕ, ∃ m : ℕ, extendedOrderLeftIdeal Φ hΦ hΦs a m ≤
      (extendedOrderLeftIdeal Φ hΦ hΦs a n).comap
        (ρ.extendedEnvelopingAut hΦ hΦs hr ht a g).symm.toAlgHom.toRingHom.toSemilinearMap) :
    ρ.extendedCompletedEnvelopingAut hΦ hΦs hr ht a g =
      extendedCompletedEnvelopingEquiv (ρ.extendedEnvelopingAut hΦ hΦs hr ht a g)
        (ρ.exists_nat_extendedOrderLeftIdeal_le_comap hΦ hΦs hr ht a g) hg :=
  AlgEquiv.coe_toAlgHom_injective <|
    ((eq_extendedCompletedEnvelopingMap _ _
      (continuous_extendedCompletedEnvelopingEquiv _ _ hg) fun x ↦ by
        simpa only [coe_toExtendedCompletedEnveloping, AlgEquiv.toAlgHom_apply] using
          extendedCompletedEnvelopingEquiv_toLimQuotients _ _ hg x).trans
      (ρ.extendedCompletedEnvelopingAut_toAlgHom hΦ hΦs hr ht a g).symm).symm

/-- The inverse of the action of `g` on the completion is the action of `g⁻¹`. -/
theorem extendedCompletedEnvelopingAut_symm (g : Γ) :
    (ρ.extendedCompletedEnvelopingAut hΦ hΦs hr ht a g).symm =
      ρ.extendedCompletedEnvelopingAut hΦ hΦs hr ht a g⁻¹ := by
  rw [map_inv, AlgEquiv.aut_inv]

/-- The inverse of the action of each element of the group on the completion is continuous. -/
theorem continuous_extendedCompletedEnvelopingAut_symm (g : Γ) :
    Continuous (ρ.extendedCompletedEnvelopingAut hΦ hΦs hr ht a g).symm :=
  ModuleTower.continuous_limQuotientsAutHom_symm _ _ _ g

/-- The coordinates of the action of `g`: if `g` carries `I'_m` into `I'_n`, the `n`-th coordinate
of `g · x` is the class of `g · y` for any representative `y` of the `m`-th coordinate of `x`. By
`TauCeti.CurrentAlgebra.MaurerCartanAction.exists_nat_extendedOrderLeftIdeal_le_comap` there is such
an `m` for every `n`. -/
theorem limπ_extendedCompletedEnvelopingAut (g : Γ) {n m : ℕ}
    (hm : extendedOrderLeftIdeal Φ hΦ hΦs a m ≤
      (extendedOrderLeftIdeal Φ hΦ hΦs a n).comap
        ((ρ.extendedEnvelopingAut hΦ hΦs hr ht a g : UK' →ₐ[R] UK') : UK' →+* UK').toSemilinearMap)
    {x : Û'} {y : UK'}
    (hy : ModuleTower.quotientsπ _ eAnti m y =
      (extendedOrderQuotientTower Φ hΦ hΦs a).limπ m x) :
    (extendedOrderQuotientTower Φ hΦ hΦs a).limπ n
        (ρ.extendedCompletedEnvelopingAut hΦ hΦs hr ht a g x) =
      ModuleTower.quotientsπ _ eAnti n (ρ.extendedEnvelopingAut hΦ hΦs hr ht a g y) := by
  rw [extendedCompletedEnvelopingAut_def]
  exact ModuleTower.limπ_limQuotientsAutHom _ _ _ g hm hy

/-- **The embedding `Û → Û'` is equivariant.** -/
@[simp]
theorem extendedCompletedEnvelopingAut_completedToExtended (g : Γ) (x : Û) :
    ρ.extendedCompletedEnvelopingAut hΦ hΦs hr ht a g (i x) =
      i (ρ.completedEnvelopingAut hΦ hΦs a g x) := by
  have hi := continuous_completedToExtended Φ hΦ hΦs a
  have h := algHom_ext_toLimQuotients
    (φ := (ρ.extendedCompletedEnvelopingAut hΦ hΦs hr ht a g).toAlgHom.comp i)
    (ψ := (i).comp (ρ.completedEnvelopingAut hΦ hΦs a g).toAlgHom)
    ((ρ.continuous_extendedCompletedEnvelopingAut hΦ hΦs hr ht a g).comp hi)
    (hi.comp (ρ.continuous_completedEnvelopingAut hΦ hΦs a g)) fun x ↦ by simp
  simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] using AlgHom.congr_fun h x

/-- **The action on the degree element of the completion**: `g · d = d + b g`, for the correction
`b g = a r B(θ g, t θ g) - ι(t θ g)` of the vector field `t d/dt`. -/
@[simp]
theorem extendedCompletedEnvelopingAut_completedDegreeElement (g : Γ) :
    ρ.extendedCompletedEnvelopingAut hΦ hΦs hr ht a g d̂ =
      i (ρ.vectorFieldCorrection hΦ hΦs a (a * r) (single 1 1) g) + d̂ := by
  rw [← toCompletedEnveloping_ι_extensionVectorFieldCorrection,
    completedToExtended_toCompletedEnveloping, toExtendedEnveloping_ι, completedDegreeElement_def,
    extendedCompletedEnvelopingAut_toExtendedCompletedEnveloping, extendedEnvelopingAut_ι,
    extendedLift_degreeElement, map_add, map_add]

/-- **Uniqueness of the action.** A continuous algebra endomorphism of `Û'` which restricts to the
action of `g` on `Û` and sends `d` to `d + b g` is the action of `g`. -/
theorem eq_extendedCompletedEnvelopingAut {g : Γ} {φ : Û' →ₐ[R] Û'} (hφ : Continuous φ)
    (hi : ∀ x, φ (i x) = i (ρ.completedEnvelopingAut hΦ hΦs a g x))
    (hd : φ d̂ = i (ρ.vectorFieldCorrection hΦ hΦs a (a * r) (single 1 1) g) + d̂) :
    φ = (ρ.extendedCompletedEnvelopingAut hΦ hΦs hr ht a g : Û' →ₐ[R] Û') := by
  refine congrArg ContinuousAlgHom.toAlgHom <| ContinuousAlgHom.ext_on (f := ⟨φ, hφ⟩)
    (g := ⟨(ρ.extendedCompletedEnvelopingAut hΦ hΦs hr ht a g : Û' →ₐ[R] Û'),
      ρ.continuous_extendedCompletedEnvelopingAut hΦ hΦs hr ht a g⟩)
    (Subalgebra.dense_iff_topologicalClosure_eq_top.2
      (topologicalClosure_adjoin_insert_completedDegreeElement_range_completedToExtended
        Φ hΦ hΦs a)) ?_
  rintro _ (rfl | ⟨x, rfl⟩)
  · exact hd.trans
      (ρ.extendedCompletedEnvelopingAut_completedDegreeElement hΦ hΦs hr ht a g).symm
  · exact (hi x).trans
      (ρ.extendedCompletedEnvelopingAut_completedToExtended hΦ hΦs hr ht a g x).symm

/-! ### Restriction of the actions along a homomorphism of groups -/

section Comp

variable {Γ' : Type*} [Group Γ'] (f : Γ' →* Γ)

include ht in
/-- The automorphisms of the restricted action commute with multiplication by `t`. -/
theorem comp_toMonoidHom_single_smul (g : Γ') (u : currentAlgebra R L) :
    (ρ.comp f).toMonoidHom g ((single 1 1 : R⸨X⸩) • u) =
      (single 1 1 : R⸨X⸩) • (ρ.comp f).toMonoidHom g u := by
  simpa only [comp_toMonoidHom, MonoidHom.comp_apply] using ht (f g) u

/-- The action on the extended affine algebra restricts along a homomorphism of groups. -/
theorem extendedLift_comp :
    (ρ.comp f).extendedLift hΦ hΦs hr (ρ.comp_toMonoidHom_single_smul ht f) =
      (ρ.extendedLift hΦ hΦs hr ht).comp f :=
  MonoidHom.ext fun g ↦ LieEquiv.ext fun y ↦ by
    obtain ⟨x, s, rfl⟩ := exists_eq_add_smul_degreeElement Φ hΦ hΦs y
    simp [extensionVectorFieldCorrection_def]

/-- The action on `U(ĝ') / (ι K - a)` restricts along a homomorphism of groups. -/
theorem extendedEnvelopingAut_comp :
    (ρ.comp f).extendedEnvelopingAut hΦ hΦs hr (ρ.comp_toMonoidHom_single_smul ht f) a =
      (ρ.extendedEnvelopingAut hΦ hΦs hr ht a).comp f :=
  MonoidHom.ext fun _ ↦ AlgEquiv.coe_toAlgHom_injective <| CentralQuotient.algHom_ext fun _ ↦ by
    simp [ρ.extendedLift_comp hΦ hΦs hr ht f]

/-- The action on the completion `Û'` restricts along a homomorphism of groups. -/
theorem extendedCompletedEnvelopingAut_comp :
    (ρ.comp f).extendedCompletedEnvelopingAut hΦ hΦs hr (ρ.comp_toMonoidHom_single_smul ht f) a =
      (ρ.extendedCompletedEnvelopingAut hΦ hΦs hr ht a).comp f :=
  MonoidHom.ext fun g ↦ AlgEquiv.coe_toAlgHom_injective <|
    ((ρ.comp f).eq_extendedCompletedEnvelopingAut hΦ hΦs hr _ a (g := g)
      (ρ.continuous_extendedCompletedEnvelopingAut hΦ hΦs hr ht a (f g)) (fun x ↦ by simp)
      (by simp [vectorFieldCorrection_def])).symm

end Comp

/-! ### The action on the shifted degree element -/

/-- The action on the shifted degree element `D' = d - D` of `D ∈ Û`:
`g · D' = D' + (b g - (g · D - D))`. -/
theorem extendedCompletedEnvelopingAut_shiftedDegreeElement (g : Γ) (D : Û) :
    ρ.extendedCompletedEnvelopingAut hΦ hΦs hr ht a g (shiftedDegreeElement Φ hΦ hΦs a D) =
      shiftedDegreeElement Φ hΦ hΦs a D +
        i (ρ.vectorFieldCorrection hΦ hΦs a (a * r) (single 1 1) g -
          (ρ.completedEnvelopingAut hΦ hΦs a g D - D)) := by
  simp only [shiftedDegreeElement_def, map_sub, extendedCompletedEnvelopingAut_completedToExtended,
    extendedCompletedEnvelopingAut_completedDegreeElement]
  abel

/-- **Invariance of the shifted degree element.** Let `D ∈ Û` satisfy `D x - x D = t d/dt x` for all
`x ∈ Û`, so that `D' = d - D` is central in `Û'`. If `Γ` fixes the center of `Û`, then the
commutator subgroup of `Γ` fixes `D'`. -/
theorem extendedCompletedEnvelopingAut_shiftedDegreeElement_of_mem_commutator {D : Û}
    (hD : ∀ x : Û, D * x - x * D =
      (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (single 1 1) : Module.End R Û) x)
    (hfix : ∀ g, ∀ z ∈ Subalgebra.center R Û, ρ.completedEnvelopingAut hΦ hΦs a g z = z) {g : Γ}
    (hg : g ∈ commutator Γ) :
    ρ.extendedCompletedEnvelopingAut hΦ hΦs hr ht a g (shiftedDegreeElement Φ hΦ hΦs a D) =
      shiftedDegreeElement Φ hΦ hΦs a D := by
  have hr' : (2 * (a * r)) • Φ = a • Φ := by rw [mul_left_comm, mul_smul, hr]
  have hδ : innerDerivation R D =
      vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (single 1 1) :=
    Subtype.ext <| LinearMap.ext fun x ↦ by simpa [Ring.lie_def] using hD x
  -- The corrections of `t d/dt = ad D` by `b g` and by `g · D - D` agree on commutators.
  have h₁ := isInnerCorrection_vectorFieldCompletedEnvelopingDerivation (ρ := ρ) (hΦ := hΦ)
    (hΦs := hΦs) hr' (MonoidHom.id Γ) ht
  have h₂ := derivationLieAlgebra.isInnerCorrection_innerDerivation (R := R)
    ((MulSemiringAction.toRingAut (Û ≃ₐ[R] Û) _).comp
      ((ρ.completedEnvelopingAut hΦ hΦs a).comp (MonoidHom.id Γ))) D
  rw [hδ] at h₂
  have h := h₁.apply_eq_of_mem_commutator h₂ (fun g z hz ↦ by simpa using hfix g z hz) hg
  rw [MonoidHom.id_apply] at h
  rw [extendedCompletedEnvelopingAut_shiftedDegreeElement, h]
  simp

end TauCeti.CurrentAlgebra.MaurerCartanAction
