/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.RingTheory.Invariant.Basic

/-!
# Inertia groups of the absolute Galois group and finite subextensions

Let `F` be a number field, `G_F` its absolute Galois group and `O` the integral closure of `𝓞 F` in
`F^alg`. For an intermediate field `E` of `F^alg / F`, the inclusion `E → F^alg` restricts to an
`𝓞 F`-algebra map `𝓞 E → O` (`TauCeti.GaloisRep.ringOfIntegersToIntegralClosure`). For `E` normal
over `F` it intertwines the action of the restriction of `σ ∈ G_F` to `E` on `𝓞 E` with the action
of `σ` on `O`.

For a finite normal subextension `E`, the inertia group `I_Q ≤ G_F` at a prime `Q` of `O` therefore
restricts into the inertia group of `Q ∩ 𝓞 E` in `Gal(E/F)`. When the place `v` of `F` below `Q` is
unramified in `E` this inertia group is trivial (Tau Ceti's `isUnramifiedAt_iff_inertia_eq_bot`),
so `I_Q` fixes `E` pointwise. Consequently an arithmetic Frobenius lift at `Q` restricts to an
arithmetic Frobenius at `Q ∩ 𝓞 E`, and above such a place all Frobenius lifts at `Q` have the same
restriction to `E`.

## Main definitions

* `TauCeti.GaloisRep.ringOfIntegersToIntegralClosure E`: the inclusion `𝓞 E → O`, as a map of
  `𝓞 F`-algebras.

## Main results

* `TauCeti.GaloisRep.ringOfIntegersToIntegralClosure_smul`: the inclusion intertwines the actions of
  `G_F` on `𝓞 E` (through restriction to `E`) and on `O`.
* `TauCeti.GaloisRep.restrictNormalHom_smul_comap`: the restriction of `σ ∈ G_F` to a normal
  subextension `E` carries `Q ∩ 𝓞 E` to `σ Q ∩ 𝓞 E`.
* `TauCeti.GaloisRep.primesOver_eq_singleton_of_prime_finrank`: in a normal subextension of prime
  degree, `Q ∩ 𝓞 L` is the only prime above its contraction when some element of `D_Q` restricts
  nontrivially to `L`.
* `TauCeti.GaloisRep.inertiaGroup_le_fixingSubgroup`: `I_Q` fixes every finite normal
  subextension in which the place below `Q` is unramified.
* `TauCeti.GaloisRep.eventually_inertiaGroup_le_of_isOpen`,
  `TauCeti.GaloisRep.eventually_map_inertiaSubgroup_le_of_isOpen`: for an open subgroup `U` of
  `G_F`, the inertia groups of the primes of `O`, and of the valuation subrings of `F^alg`, above
  all but finitely many places lie in `U`.
* `TauCeti.GaloisRep.IsArithFrobAtIntegralPrime.restrictNormalHom`: the restriction of a Frobenius
  lift at `Q` to a normal subextension `E` is an arithmetic Frobenius at `Q ∩ 𝓞 E`.
* `TauCeti.GaloisRep.restrictNormalHom_eq_of_isArithFrobAtIntegralPrime`: above a place
  unramified in a finite normal subextension `E`, all Frobenius lifts at a prime restrict to the
  same element of `Gal(E/F)`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, file
  `src/Lib/ClassField/Places/ValuationSubrings.lean` (declaration `New.finite_ramified`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. `eventually_inertiaGroup_le_of_isOpen` and
  `eventually_map_inertiaSubgroup_le_of_isOpen` state its result for Tau Ceti's inertia groups;
  their proofs were written independently on Tau Ceti's API.
-/

public section

noncomputable section

open NumberField IsDedekindDomain

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F]

/-- The inclusion of `𝓞 E` into the integral closure of `𝓞 F` in `F^alg`, for an intermediate field
`E` of `F^alg / F`, as a map of `𝓞 F`-algebras. -/
def ringOfIntegersToIntegralClosure (E : IntermediateField F (AlgebraicClosure F)) :
    𝓞 E →ₐ[𝓞 F] integralClosure (𝓞 F) (AlgebraicClosure F) :=
  ((E.val.restrictScalars (𝓞 F)).comp (IsScalarTower.toAlgHom (𝓞 F) (𝓞 E) E)).codRestrict
    (integralClosure (𝓞 F) (AlgebraicClosure F)) fun y ↦
      ((y.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ E (AlgebraicClosure F))).tower_top :
        IsIntegral (𝓞 F) _)

@[simp]
theorem coe_ringOfIntegersToIntegralClosure (E : IntermediateField F (AlgebraicClosure F))
    (y : 𝓞 E) :
    (ringOfIntegersToIntegralClosure E y : AlgebraicClosure F) = ((y : E) : AlgebraicClosure F) :=
  (rfl)

/-- The inclusion `𝓞 E → O` is injective. -/
theorem ringOfIntegersToIntegralClosure_injective (E : IntermediateField F (AlgebraicClosure F)) :
    Function.Injective (ringOfIntegersToIntegralClosure E) := fun x y h ↦ by
  have h' := congrArg (fun z : integralClosure (𝓞 F) (AlgebraicClosure F) ↦
    (z : AlgebraicClosure F)) h
  simp only [coe_ringOfIntegersToIntegralClosure] at h'
  exact RingOfIntegers.ext (Subtype.val_injective h')

/-- For `E` normal over `F`, the inclusion `𝓞 E → O` intertwines the action on `𝓞 E` of the
restriction of `σ ∈ G_F` to `E` (`AlgEquiv.restrictNormalHom`) with the action of `σ` on `O`. -/
@[simp]
theorem ringOfIntegersToIntegralClosure_smul (E : IntermediateField F (AlgebraicClosure F))
    [Normal F E] (σ : Field.absoluteGaloisGroup F) (y : 𝓞 E) :
    ringOfIntegersToIntegralClosure E (AlgEquiv.restrictNormalHom E σ • y) =
      σ • ringOfIntegersToIntegralClosure E y :=
  Subtype.ext <| by
    rw [coe_smul_integralClosure, coe_ringOfIntegersToIntegralClosure,
      coe_ringOfIntegersToIntegralClosure, RingOfIntegers.coe_eq_algebraMap, algebraMap.smul',
      AlgEquiv.smul_def]
    -- `G_F` is defined as `Gal(F^alg/F)`, so `σ` is an argument of `restrictNormalHom_apply`
    exact AlgEquiv.restrictNormalHom_apply E σ _

open scoped Pointwise in
/-- **Restriction is equivariant on contracted ideals.** For `σ ∈ G_F` and an ideal `Q` of `O`, the
restriction of `σ` to a normal subextension `E` of `F^alg / F` carries `Q ∩ 𝓞 E` to
`σ Q ∩ 𝓞 E`. -/
theorem restrictNormalHom_smul_comap (E : IntermediateField F (AlgebraicClosure F)) [Normal F E]
    (Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))) (σ : Field.absoluteGaloisGroup F) :
    AlgEquiv.restrictNormalHom E σ • Q.comap (ringOfIntegersToIntegralClosure E :
        𝓞 E →+* integralClosure (𝓞 F) (AlgebraicClosure F)) =
      (σ • Q).comap (ringOfIntegersToIntegralClosure E :
        𝓞 E →+* integralClosure (𝓞 F) (AlgebraicClosure F)) := by
  ext y
  have hsmul : ringOfIntegersToIntegralClosure E ((AlgEquiv.restrictNormalHom E σ)⁻¹ • y) =
      σ⁻¹ • ringOfIntegersToIntegralClosure E y := by
    rw [← ringOfIntegersToIntegralClosure_smul]
    -- `G_F` is defined as `Gal(F^alg/F)`, so `σ` is an argument of `restrictNormalHom E`
    exact congrArg (fun τ ↦ ringOfIntegersToIntegralClosure E (τ • y))
      (map_inv (AlgEquiv.restrictNormalHom E) _).symm
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap, Ideal.mem_comap,
    RingHom.coe_coe, hsmul, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem]

/-- **Restriction of a Frobenius lift.** If `σ ∈ G_F` is an arithmetic Frobenius at an ideal `Q`
of `O`, its restriction to a normal subextension `E` of `F^alg / F` is an arithmetic Frobenius
at `Q ∩ 𝓞 E`. -/
theorem IsArithFrobAtIntegralPrime.restrictNormalHom (E : IntermediateField F (AlgebraicClosure F))
    [Normal F E] {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))}
    (hσ : IsArithFrobAtIntegralPrime σ Q) :
    IsArithFrobAt (𝓞 F) (AlgEquiv.restrictNormalHom E σ)
      (Q.comap (ringOfIntegersToIntegralClosure E :
        𝓞 E →+* integralClosure (𝓞 F) (AlgebraicClosure F))) := by
  have : Q.LiesOver (Q.under (𝓞 F)) := ⟨rfl⟩
  intro y
  rw [← Ideal.over_def (Q.comap (ringOfIntegersToIntegralClosure E :
      𝓞 E →+* integralClosure (𝓞 F) (AlgebraicClosure F))) (Q.under (𝓞 F)),
    Ideal.mem_comap, RingHom.coe_coe, MulSemiringAction.toAlgHom_apply, map_sub, map_pow,
    ringOfIntegersToIntegralClosure_smul]
  exact hσ _

variable [NumberField F]

open scoped Pointwise in
/-- **One prime in prime degree.** Let `L` be a normal subextension of `F^alg / F` of prime degree
and `Q` a prime of `O` above an ideal `p` of `𝓞 F`. If some `σ` in the decomposition group of `Q`
restricts to a nontrivial automorphism of `L`, then `Q ∩ 𝓞 L` is the only prime of `𝓞 L` above
`p`. -/
theorem primesOver_eq_singleton_of_prime_finrank (L : IntermediateField F (AlgebraicClosure F))
    [NumberField L] [Normal F L] (hL : (Module.finrank F L).Prime)
    {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))} [Q.IsPrime] (p : Ideal (𝓞 F))
    [Q.LiesOver p] {σ : Field.absoluteGaloisGroup F} (hσ : σ ∈ decompositionGroup F Q)
    (hσL : AlgEquiv.restrictNormalHom L σ ≠ 1) :
    p.primesOver (𝓞 L) =
      {Q.comap (ringOfIntegersToIntegralClosure L :
        𝓞 L →+* integralClosure (𝓞 F) (AlgebraicClosure F))} := by
  have : IsGalois F L := {}
  let ι := ringOfIntegersToIntegralClosure L
  have : (Q.comap (ι : 𝓞 L →+* integralClosure (𝓞 F) (AlgebraicClosure F))).IsPrime :=
    ‹Q.IsPrime›.comap _
  have : (Q.comap (ι : 𝓞 L →+* integralClosure (𝓞 F) (AlgebraicClosure F))).LiesOver p :=
    Ideal.comap_liesOver Q p ι
  refine (Q.comap (ι : 𝓞 L →+* integralClosure (𝓞 F) (AlgebraicClosure F))
    ).primesOver_eq_singleton_of_smul_eq_of_prime_card (by rwa [IsGalois.card_aut_eq_finrank]) hσL
    ?_ p
  rw [restrictNormalHom_smul_comap, MulAction.mem_stabilizer_iff.mp hσ]

/-- **Inertia fixes unramified subextensions.** Let `E` be a finite normal subextension of
`F^alg / F` and `Q` a prime of the integral closure `O` of `𝓞 F` in `F^alg` lying over a finite
place `v` of `F` that is unramified in `E`. Then `I_Q` fixes `E` pointwise: an element of `I_Q`
restricts to an element of the inertia group of `Q ∩ 𝓞 E` in `Gal(E/F)`, which is trivial. -/
theorem inertiaGroup_le_fixingSubgroup (E : IntermediateField F (AlgebraicClosure F))
    [NumberField E] [Normal F E]
    {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))} [Q.IsPrime]
    {v : HeightOneSpectrum (𝓞 F)} (hQv : Q.under (𝓞 F) = v.asIdeal)
    (hv : v ∉ Chebotarev.ramifiedPrimes F E) :
    inertiaGroup F Q ≤ E.fixingSubgroup := by
  have : IsGalois F E := {}
  intro σ hσ
  rw [Ideal.mem_inertia] at hσ
  set ι := ringOfIntegersToIntegralClosure E
  let P : Ideal (𝓞 E) := Q.comap (ι : 𝓞 E →+* integralClosure (𝓞 F) (AlgebraicClosure F))
  have : P.IsPrime := ‹Q.IsPrime›.comap _
  have : Q.LiesOver v.asIdeal := ⟨hQv.symm⟩
  have : P.LiesOver v.asIdeal := Ideal.comap_liesOver Q v.asIdeal ι
  -- the restriction `τ` of `σ` to `E` lies in the inertia group of `P` in `Gal(E/F)`
  set τ : E ≃ₐ[F] E := AlgEquiv.restrictNormalHom E σ with hτ
  have hτP : τ ∈ P.inertia (E ≃ₐ[F] E) := by
    rw [Ideal.mem_inertia]
    intro y
    rw [Ideal.mem_comap, RingHom.coe_coe, map_sub, ringOfIntegersToIntegralClosure_smul]
    exact hσ (ι y)
  -- which is trivial since `v` is unramified in `E`
  have hur : Algebra.IsUnramifiedAt (𝓞 F) P := by
    rw [Chebotarev.mem_ramifiedPrimes_iff, not_not] at hv
    exact hv P
  rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot P] at hur
  rw [hur, Subgroup.mem_bot] at hτP
  refine (IntermediateField.mem_fixingSubgroup_iff E σ).2 fun x hx ↦ ?_
  rw [← AlgEquiv.restrictNormalHom_apply E σ ⟨x, hx⟩, ← hτ, hτP, AlgEquiv.one_apply]

/-- **Inertia groups lie in an open subgroup above almost all places.** For an open subgroup `U`
of `G_F`, for all but finitely many finite places `v` of `F`, the inertia group `I_Q` of every
prime `Q` of `O` above `v` lies in `U`. -/
theorem eventually_inertiaGroup_le_of_isOpen {U : Subgroup (Field.absoluteGaloisGroup F)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup F))) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F)), Q.IsPrime →
        Q.under (𝓞 F) = v.asIdeal → inertiaGroup F Q ≤ U := by
  obtain ⟨E, _, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal F (AlgebraicClosure F)
    (U : Set (Field.absoluteGaloisGroup F))).1 (hU.mem_nhds U.one_mem)
  have : NumberField E := NumberField.of_module_finite F E
  -- `U` contains the fixing subgroup of `E`, which `I_Q` fixes when `v` is unramified in `E`.
  filter_upwards [(Chebotarev.ramifiedPrimes F E).finite_toSet.compl_mem_cofinite]
    with v hv Q _ hQv
  exact (inertiaGroup_le_fixingSubgroup E hQv hv).trans hE

/-- **Inertia groups of places lie in an open subgroup above almost all places.** For an open
subgroup `U` of `G_F`, for all but finitely many finite places `v` of `F`, the inertia group
`I_A ≤ G_F` of every valuation subring `A` of `F^alg` centred at `v` lies in `U`. -/
theorem eventually_map_inertiaSubgroup_le_of_isOpen {U : Subgroup (Field.absoluteGaloisGroup F)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup F))) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ A : ValuationSubring (AlgebraicClosure F), A.IsCenteredAt v.asIdeal →
        (A.inertiaSubgroup F).map (A.decompositionSubgroup F).subtype ≤ U := by
  filter_upwards [eventually_inertiaGroup_le_of_isOpen hU] with v hv A hA
  -- `I_A` is the inertia group of the centre of `A` on `O`, a prime above `v`.
  have hQ := A.isCenteredAt_centerIdeal (B := integralClosure (𝓞 F) (AlgebraicClosure F))
    fun b ↦ (A.valuation_le_one_iff _).mpr (algebraMap_mem_valuationSubring F A b)
  have := hQ.isPrime
  rw [hQ.map_inertiaSubgroup_eq]
  exact hv _ this (hQ.under.unique hA)


/-- **Frobenius lifts above an unramified place restrict uniformly.** Let `E` be a finite normal
subextension of `F^alg / F` and `Q` an ideal of `O` above a place `v` unramified in `E`. Two
arithmetic Frobenius lifts at `Q` differ by an element of the inertia group `I_Q`, which lies in
the inertia group of a maximal ideal containing `Q` and therefore fixes `E`; so they have the same
restriction to `E`. -/
theorem restrictNormalHom_eq_of_isArithFrobAtIntegralPrime
    (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [Normal F E]
    {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))}
    {v : HeightOneSpectrum (𝓞 F)} (hQv : Q.under (𝓞 F) = v.asIdeal)
    (hv : v ∉ Chebotarev.ramifiedPrimes F E) {σ σ' : Field.absoluteGaloisGroup F}
    (hσ : IsArithFrobAtIntegralPrime σ Q) (hσ' : IsArithFrobAtIntegralPrime σ' Q) :
    AlgEquiv.restrictNormalHom E σ = AlgEquiv.restrictNormalHom E σ' := by
  -- a maximal ideal `M ⊇ Q` still lies over `v`, and `I_Q ≤ I_M`
  obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q fun h ↦
    v.isPrime.ne_top (by rw [← hQv, h, Ideal.under, Ideal.comap_top])
  have hMv : M.under (𝓞 F) = v.asIdeal :=
    (v.isMaximal.eq_of_le (Ideal.comap_ne_top _ hM.ne_top) (hQv ▸ Ideal.comap_mono hQM)).symm
  have := hM.isPrime
  have h : σ * σ'⁻¹ ∈ (AlgEquiv.restrictNormalHom E).ker := E.restrictNormalHom_ker ▸
    inertiaGroup_le_fixingSubgroup E hMv hv
      (AddSubgroup.inertia_mono (G := Field.absoluteGaloisGroup F) (fun _ hx ↦ hQM hx)
        (hσ.mul_inv_mem_inertia hσ'))
  exact (MonoidHom.eq_iff _).2 ((MonoidHom.normal_ker _).mem_comm h)

end TauCeti.GaloisRep
