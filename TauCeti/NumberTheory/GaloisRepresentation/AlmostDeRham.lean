/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Operator
public import TauCeti.NumberTheory.Padics.Complex.LogCyclotomic.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Basic
public import TauCeti.RingTheory.Perfectoid.BPdR
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Invariants

/-!
# Almost de Rham periods and their monodromy

Let `K` be a finite extension of `ℚ_p` and `V` a `ℚ_p`-representation of
`G_K = Gal(PadicAlgCl p / K)`. Its almost de Rham periods are

`D_pdR(V) = (B_pdR ⊗[ℚ_p] V)^{G_K}`,

the period invariants of Fontaine's ring `B_pdR = B_dR[log t]`. The derivation `ν` of `B_pdR`, with
`ν(log t) = -1`, commutes with `G_K`, so `ν ⊗ id` induces an operator on `D_pdR(V)`, its
*monodromy*. Over any ring `E` of `G_K`-invariant scalars of `B_dR`, such as `ℚ_p` or `K`, it is
`E`-linear.

The monodromy is the extra structure that `D_pdR` carries compared with the de Rham periods
`D_dR(V) = (B_dR ⊗[ℚ_p] V)^{G_K}`: since `B_dR` is the kernel of `ν` on `B_pdR`, the kernel of the
monodromy is the image of `D_dR(V)`. For finite-dimensional `V` the monodromy is nilpotent, and
`V` is de Rham exactly when it is almost de Rham and its monodromy vanishes. The extension of `ℚ_p`
by `ℚ_p` given by `log χ` is almost de Rham but not de Rham, so the monodromy can be nonzero.

## Main definitions

* `Representation.pdRMonodromy`: the monodromy operator on `D_pdR(V)`.
* `Representation.deRhamToPdR`: the inclusion `D_dR(V) → D_pdR(V)`.

## Main results

* `Representation.deRhamToPdR_injective`, `Representation.ker_pdRMonodromy`: `D_dR(V)` is a
  subspace of `D_pdR(V)`, and it is the kernel of the monodromy.
* `Representation.isNilpotent_pdRMonodromy`: for finite-dimensional `V` the monodromy is
  nilpotent.
* `Representation.periodComparison_bDeRham_surjective_iff`: `V` is de Rham if and only if it is
  almost de Rham and its monodromy vanishes.
* `TauCeti.periodComparison_bPdR_surjective_characterExtension_padicAlgClLogCyclotomicCharacter`,
  `TauCeti.pdRMonodromy_characterExtension_padicAlgClLogCyclotomicCharacter_ne_zero` and
  `not_periodComparison_bDeRham_surjective_characterExtension_padicAlgClLogCyclotomicCharacter`:
  the extension of `ℚ_p` by `ℚ_p` given by `log χ`, with `χ` the cyclotomic character, is almost
  de Rham with nonzero monodromy, so it is not de Rham.

## References

* J.-M. Fontaine, *Arithmétique des représentations galoisiennes p-adiques*, Astérisque 295
  (2004), 1–115, §4.3.
* C. Breuil, E. Hellmann and B. Schraen, *A local model for the trianguline variety and
  applications*, Publ. Math. IHÉS 130 (2019), 299–412, §3.1.
-/

public noncomputable section

open TauCeti TensorProduct Module

namespace Representation

variable {p : ℕ} [Fact p.Prime]

local notation "BdR" => BDeRham 𝓞_ℂ_[p] p

variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
  [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
  {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  (ρ : Representation ℚ_[p] (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) V)
  (E : Type*) [CommSemiring E] [Algebra E (BDeRham 𝓞_ℂ_[p] p)]
  [SMulCommClass (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) E (BDeRham 𝓞_ℂ_[p] p)]

/-- **The monodromy of almost de Rham periods.** The `E`-linear operator on
`D_pdR(V) = (B_pdR ⊗[ℚ_p] V)^{G_K}` induced by the derivation `ν` of `B_pdR`. -/
def pdRMonodromy : Module.End E (ρ.periodInvariants (BPdR p) E) :=
  ρ.periodInvariantsRTensor ((BPdR.monodromy p : BPdR p →ₗ[BdR] BPdR p).restrictScalars ℚ_[p])
    BPdR.monodromy_smul (BPdR.monodromy p).map_smul_of_tower

/-- The monodromy of `D_pdR(V)` is `ν ⊗ id`. -/
@[simp]
theorem coe_pdRMonodromy_apply (x : ρ.periodInvariants (BPdR p) E) :
    (ρ.pdRMonodromy E x : BPdR p ⊗[ℚ_[p]] V) =
      ((BPdR.monodromy p : BPdR p →ₗ[BdR] BPdR p).restrictScalars ℚ_[p]).rTensor V x :=
  ρ.coe_periodInvariantsRTensor_apply _ _ _ x

/-- The iterates of the monodromy of `D_pdR(V)` are the iterates of `ν ⊗ id`. -/
theorem coe_pdRMonodromy_pow_apply (n : ℕ) (x : ρ.periodInvariants (BPdR p) E) :
    ((ρ.pdRMonodromy E ^ n) x : BPdR p ⊗[ℚ_[p]] V) =
      (((BPdR.monodromy p : BPdR p →ₗ[BdR] BPdR p).restrictScalars ℚ_[p]).rTensor V ^ n) x :=
  ρ.coe_periodInvariantsRTensor_pow_apply _ _ _ n x

/-- **The inclusion of de Rham periods into almost de Rham periods**
`D_dR(V) → D_pdR(V)`, induced by `B_dR ⊆ B_pdR`. -/
def deRhamToPdR : ρ.periodInvariants BdR E →ₗ[E] ρ.periodInvariants (BPdR p) E :=
  periodInvariantsMap ρ (IsScalarTower.toAlgHom ℚ_[p] BdR (BPdR p))
    (fun g b ↦ BPdR.smul_algebraMap g b) (RingHom.id E)
    (fun e ↦ (IsScalarTower.algebraMap_apply E BdR (BPdR p) e).symm)

/-- The inclusion `D_dR(V) → D_pdR(V)` is induced by `B_dR → B_pdR`. -/
@[simp]
theorem coe_deRhamToPdR_apply (x : ρ.periodInvariants BdR E) :
    (ρ.deRhamToPdR E x : BPdR p ⊗[ℚ_[p]] V) =
      (IsScalarTower.toAlgHom ℚ_[p] BdR (BPdR p)).toLinearMap.rTensor V x :=
  coe_periodInvariantsMap ρ _ _ _ _ x

/-- The inclusion `D_dR(V) → D_pdR(V)` is injective. -/
theorem deRhamToPdR_injective : Function.Injective (ρ.deRhamToPdR E) :=
  periodInvariantsMap_injective ρ _ _ _ _ (FaithfulSMul.algebraMap_injective BdR (BPdR p))

/-- **The kernel of the monodromy** of `D_pdR(V)` is the image of `D_dR(V)`. -/
theorem ker_pdRMonodromy :
    LinearMap.ker (ρ.pdRMonodromy E) = LinearMap.range (ρ.deRhamToPdR E) :=
  ρ.ker_periodInvariantsRTensor _ _ _ _ _ _ (FaithfulSMul.algebraMap_injective BdR (BPdR p))
    fun x ↦ by simpa [eq_comm] using BPdR.monodromy_eq_zero_iff (x := x)

/-- The monodromy of `D_pdR(V)` vanishes if and only if every almost de Rham period is a de Rham
period. -/
theorem pdRMonodromy_eq_zero_iff :
    ρ.pdRMonodromy E = 0 ↔ Function.Surjective (ρ.deRhamToPdR E) := by
  rw [← LinearMap.range_eq_top, ← ker_pdRMonodromy, LinearMap.ker_eq_top]

/-- If a power of the monodromy vanishes over one ring of scalars, it vanishes over any other: both
say that the same power of `ν ⊗ id` kills every almost de Rham period. -/
private theorem pdRMonodromy_pow_eq_zero_of_scalars (E' : Type*) [CommSemiring E']
    [Algebra E' BdR] [SMulCommClass (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) E' BdR] {n : ℕ}
    (h : ρ.pdRMonodromy E ^ n = 0) : ρ.pdRMonodromy E' ^ n = 0 := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  have hx : (x : BPdR p ⊗[ℚ_[p]] V) ∈ ρ.periodInvariants (BPdR p) E :=
    ρ.mem_periodInvariants_iff.mpr (ρ.mem_periodInvariants_iff.mp x.prop)
  have := congrArg Subtype.val (LinearMap.congr_fun h ⟨x, hx⟩)
  rw [coe_pdRMonodromy_pow_apply] at this
  rw [coe_pdRMonodromy_pow_apply, this, LinearMap.zero_apply, LinearMap.zero_apply,
    Submodule.coe_zero, Submodule.coe_zero]

section FiniteDimensional

variable [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V]

/-- `K` acting on `B_dR` through its embedding in `B_dR⁺`. -/
private abbrev algebraBDeRham : Algebra K BdR :=
  ((algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) BdR).comp
    ((PadicAlgCl.toBDeRhamPlus p).comp (algebraMap K (PadicAlgCl p)))).toAlgebra

/-- **The monodromy is nilpotent**: for a finite-dimensional representation `V` of `G_K`, with
`K / ℚ_p` finite, some power of the monodromy of `D_pdR(V)` vanishes. -/
theorem isNilpotent_pdRMonodromy : IsNilpotent (ρ.pdRMonodromy E) := by
  let := algebraBDeRham (p := p) (K := K)
  have := PadicComplexInt.smulCommClass_bDeRham_of_algebraMap_eq (p := p) (K := K) fun _ ↦ rfl
  have := ρ.finiteDimensional_periodInvariants (BPdR.isRegularPeriodRing (K := K) fun _ ↦ rfl)
  obtain ⟨n, hn⟩ : IsNilpotent (ρ.pdRMonodromy K) :=
    ρ.isNilpotent_periodInvariantsRTensor _ _ _ fun b ↦ by
      obtain ⟨n, hn⟩ := BPdR.exists_iterate_monodromy_eq_zero b
      exact ⟨n, by rwa [pow_apply_eq_iterate, LinearMap.coe_restrictScalars, Derivation.coeFn_coe]⟩
  exact ⟨n, ρ.pdRMonodromy_pow_eq_zero_of_scalars K E hn⟩

/-- The de Rham criterion over `K` acting on `B_dR` through its embedding in `B_dR⁺`, where `B_dR`
and `B_pdR` are regular period rings with field of invariants `K`. -/
private theorem periodComparison_bDeRham_surjective_iff_of_algebraMap_eq [Algebra K BdR]
    [SMulCommClass (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) K BdR]
    (hK : ∀ a : K, algebraMap K BdR a = algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) BdR
      (PadicAlgCl.toBDeRhamPlus p (algebraMap K (PadicAlgCl p) a))) :
    Function.Surjective (ρ.periodComparison BdR K) ↔
      Function.Surjective (ρ.periodComparison (BPdR p) K) ∧ ρ.pdRMonodromy K = 0 := by
  have hreg := PadicComplexInt.isRegularPeriodRing_bDeRham hK
  have hreg' := BPdR.isRegularPeriodRing hK
  have := ρ.finiteDimensional_periodInvariants hreg
  have := ρ.finiteDimensional_periodInvariants hreg'
  rw [pdRMonodromy_eq_zero_iff]
  constructor
  · intro hs
    have hcomp : (ρ.deRhamToPdR K).comp (_root_.TensorProduct.lid K _).toLinearMap =
        periodInvariantsMapBaseChange ρ (IsScalarTower.toAlgHom ℚ_[p] BdR (BPdR p))
          (fun g b ↦ BPdR.smul_algebraMap g b) K K
          (fun e ↦ (IsScalarTower.algebraMap_apply K BdR (BPdR p) e).symm) :=
      TensorProduct.ext' fun e x ↦ by
        refine Eq.trans ?_ (periodInvariantsMapBaseChange_tmul ρ _ _ _ e x).symm
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
          map_smul]
        rfl
    have hsurj := periodInvariantsMapBaseChange_surjective ρ
      (IsScalarTower.toAlgHom ℚ_[p] BdR (BPdR p)) (fun g b ↦ BPdR.smul_algebraMap g b)
      (fun e ↦ (IsScalarTower.algebraMap_apply K BdR (BPdR p) e).symm) hreg' hs
    rw [← hcomp, LinearMap.coe_comp] at hsurj
    exact ⟨periodComparison_surjective_of_algHom ρ (IsScalarTower.toAlgHom ℚ_[p] BdR (BPdR p))
      (fun g b ↦ BPdR.smul_algebraMap g b) K K hs, hsurj.of_comp⟩
  · rintro ⟨hs, hf⟩
    have hdim := (ρ.periodComparison_bijective_iff hreg').mp
      ⟨ρ.periodComparison_injective hreg', hs⟩
    have heq := (LinearEquiv.ofBijective _ ⟨ρ.deRhamToPdR_injective K, hf⟩).finrank_eq
    exact ((ρ.periodComparison_bijective_iff hreg).mpr (by omega)).surjective

/-- **De Rham means almost de Rham with vanishing monodromy.** For a finite-dimensional
representation `V` of `G_K`, with `K / ℚ_p` finite, `V` is de Rham (the comparison map
`B_dR ⊗ D_dR(V) → B_dR ⊗[ℚ_p] V` is surjective) if and only if `V` is almost de Rham (the comparison
map `B_pdR ⊗ D_pdR(V) → B_pdR ⊗[ℚ_p] V` is surjective) and the monodromy of `D_pdR(V)` vanishes. -/
theorem periodComparison_bDeRham_surjective_iff :
    Function.Surjective (ρ.periodComparison BdR E) ↔
      Function.Surjective (ρ.periodComparison (BPdR p) E) ∧ ρ.pdRMonodromy E = 0 := by
  let := algebraBDeRham (p := p) (K := K)
  have := PadicComplexInt.smulCommClass_bDeRham_of_algebraMap_eq (p := p) (K := K) fun _ ↦ rfl
  have hdR := periodComparison_surjective_iff_of_algHom ρ (AlgHom.id ℚ_[p] BdR) (fun _ _ ↦ rfl) E K
    (AlgHom.id ℚ_[p] BdR) fun _ _ ↦ rfl
  have hpdR := periodComparison_surjective_iff_of_algHom ρ (AlgHom.id ℚ_[p] (BPdR p))
    (fun _ _ ↦ rfl) E K (AlgHom.id ℚ_[p] (BPdR p)) fun _ _ ↦ rfl
  rw [hdR, hpdR]
  exact (ρ.periodComparison_bDeRham_surjective_iff_of_algebraMap_eq fun _ ↦ rfl).trans
    (and_congr_right' <| by
      simpa only [pow_one] using ⟨ρ.pdRMonodromy_pow_eq_zero_of_scalars K E (n := 1),
        ρ.pdRMonodromy_pow_eq_zero_of_scalars E K (n := 1)⟩)

end FiniteDimensional

end Representation

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
  (E : Type*) [CommSemiring E] [Algebra E (BDeRham 𝓞_ℂ_[p] p)]
  [SMulCommClass (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) E (BDeRham 𝓞_ℂ_[p] p)]

/-- The `log χ` extension: `ℚ_p²` with `σ` acting by `[[1, log χ(σ)], [0, 1]]`. -/
local notation "ρχ" => ContinuousRep.toRepresentation
  (ContinuousRep.characterExtension (padicAlgClLogCyclotomicCharacter p K))

/-- The vector `1 ⊗ (1, 0)` is an almost de Rham period of the `log χ` extension. -/
private theorem one_tmul_mem_periodInvariants_characterExtension :
    (1 : BPdR p) ⊗ₜ[ℚ_[p]] ((1, 0) : ℚ_[p] × ℚ_[p]) ∈
      (ρχ).periodInvariants (BPdR p) E :=
  (ρχ).mem_periodInvariants_iff.mpr fun σ ↦ by
    simp [Representation.periodAction_tmul, MulSemiringAction.smul_one]

/-- The vector `1 ⊗ (0, 1) - log t ⊗ (1, 0)` is an almost de Rham period of the `log χ`
extension. -/
private theorem sub_mem_periodInvariants_characterExtension :
    (1 : BPdR p) ⊗ₜ[ℚ_[p]] ((0, 1) : ℚ_[p] × ℚ_[p]) - BPdR.logT p ⊗ₜ[ℚ_[p]] (1, 0) ∈
      (ρχ).periodInvariants (BPdR p) E :=
  (ρχ).mem_periodInvariants_iff.mpr fun σ ↦ by
    set c := padicUnitLog p (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv)
    have h : ((c, 1) : ℚ_[p] × ℚ_[p]) = (0, 1) + c • (1, 0) := by simp
    simp only [map_sub, Representation.periodAction_tmul, MulSemiringAction.smul_one,
      BPdR.smul_logT, ContinuousRep.coe_toRepresentation, ContinuousRep.characterExtension_apply,
      padicAlgClLogCyclotomicCharacter_apply, mul_one, zero_add, mul_zero, add_zero]
    rw [h, tmul_add, add_tmul, Algebra.algebraMap_eq_smul_one, smul_tmul]
    abel

/-- **The `log χ` extension is almost de Rham**: for the representation of `G_K` on `ℚ_p²` by
`σ ↦ [[1, log χ(σ)], [0, 1]]`, the comparison map `B_pdR ⊗ D_pdR(V) → B_pdR ⊗[ℚ_p] V` is
surjective. Its almost de Rham periods `1 ⊗ (1, 0)` and `1 ⊗ (0, 1) - log t ⊗ (1, 0)` form a basis
of `B_pdR ⊗[ℚ_p] V`. -/
theorem periodComparison_bPdR_surjective_characterExtension_padicAlgClLogCyclotomicCharacter :
    Function.Surjective
      ((ρχ).periodComparison (BPdR p) E) := by
  refine LinearMap.surjective_of_one_tmul_mem_range _ fun v ↦ ?_
  rw [Representation.range_periodComparison]
  set S := Submodule.span (BPdR p)
    ((ρχ).periodInvariants (BPdR p) E : Set (BPdR p ⊗[ℚ_[p]] (ℚ_[p] × ℚ_[p])))
  have hu : (1 : BPdR p) ⊗ₜ[ℚ_[p]] ((1, 0) : ℚ_[p] × ℚ_[p]) ∈ S :=
    Submodule.subset_span (one_tmul_mem_periodInvariants_characterExtension p K E)
  have hv : (1 : BPdR p) ⊗ₜ[ℚ_[p]] ((0, 1) : ℚ_[p] × ℚ_[p]) ∈ S := by
    have hw := Submodule.subset_span (R := BPdR p)
      (sub_mem_periodInvariants_characterExtension p K E)
    have h := S.add_mem hw (S.smul_mem (BPdR.logT p) hu)
    rwa [smul_tmul', smul_eq_mul, mul_one, sub_add_cancel] at h
  have h : v = v.1 • ((1, 0) : ℚ_[p] × ℚ_[p]) + v.2 • (0, 1) := by ext <;> simp
  rw [h, tmul_add, tmul_smul, tmul_smul]
  exact S.add_mem (S.smul_of_tower_mem _ hu) (S.smul_of_tower_mem _ hv)

/-- **The monodromy of the `log χ` extension is nonzero**: `ν` sends the almost de Rham period
`1 ⊗ (0, 1) - log t ⊗ (1, 0)` to `1 ⊗ (1, 0)`. -/
theorem pdRMonodromy_characterExtension_padicAlgClLogCyclotomicCharacter_ne_zero :
    (ρχ).pdRMonodromy E ≠ 0 := by
  intro h
  have := congrArg Subtype.val
    (LinearMap.congr_fun h ⟨_, sub_mem_periodInvariants_characterExtension p K E⟩)
  rw [Representation.coe_pdRMonodromy_apply, LinearMap.zero_apply, Submodule.coe_zero] at this
  simp [map_sub, BPdR.monodromy_logT, neg_tmul] at this

/-- **The `log χ` extension is not de Rham** for `K / ℚ_p` finite: the comparison map
`B_dR ⊗ D_dR(V) → B_dR ⊗[ℚ_p] V` is not surjective, although the representation is almost de Rham.
-/
theorem not_periodComparison_bDeRham_surjective_characterExtension_padicAlgClLogCyclotomicCharacter
    [FiniteDimensional ℚ_[p] K] :
    ¬Function.Surjective
      ((ρχ).periodComparison (BDeRham 𝓞_ℂ_[p] p) E) := fun h ↦
  pdRMonodromy_characterExtension_padicAlgClLogCyclotomicCharacter_ne_zero p K E
    ((Representation.periodComparison_bDeRham_surjective_iff _ E).mp h).2

end TauCeti
