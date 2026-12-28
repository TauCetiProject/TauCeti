/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.HeightOneSpectrum.PrimesDividing
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegersExtension
import TauCeti.NumberTheory.Padics.FractionField
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal

/-!
# The completed integers at a prime above a rational prime

For a number field `K` and a prime `w` over `p`, the ring of integers of `K_w` is a finite
free topological algebra over `ℤ_[p]`. Its rank is the local degree and the ideal generated
by `p` is the ramification-index power of its maximal ideal. This gives the scalar action
and the conversion of congruence depths for the local factors of `ℤ_[p] ⊗[ℤ] 𝓞 K`.

Open the `AdicCompletionExtension` scope to use the instances. They transport the completed
base along Mathlib's `PadicInt.adicCompletionIntegersEquiv` and use the extension of completed
integers `IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersExtension`.
At the unique place of `ℚ` above `p`, the scalar map agrees with the completion equivalence.
This rational comparison adapts the Tau Ceti contributors' work in
[Tau Ceti #65190](https://github.com/TauCetiProject/TauCeti/pull/65190).
-/

public section

open scoped AdicCompletionExtension NumberField

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
  (p : ℕ) [Fact p.Prime]

local notation "vₚ" => Equiv.symm (Rat.HeightOneSpectrum.primesEquiv (R := ℤ))
  (Subtype.mk p Fact.out)

variable [w.asIdeal.LiesOver
  ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, Fact.out⟩).asIdeal]

/-- The `ℤ_[p]`-algebra structure on the integers of `K_w` induced by the completed extension
from the rational place at `p`. -/
@[reducible]
noncomputable def adicCompletionIntegersPadicIntAlgebra :
    Algebra ℤ_[p] (w.adicCompletionIntegers K) :=
  ((vₚ).adicCompletionIntegersExtension ℚ K w).comp
    (RingEquiv.ofClass (PadicInt.adicCompletionIntegersEquiv ℤ ⟨p, Fact.out⟩)).toRingHom
    |>.toAlgebra

scoped[AdicCompletionExtension] attribute [instance]
  IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersPadicIntAlgebra

/-- The image of a `p`-adic integer in the integers of `K_w`. -/
theorem algebraMap_padicInt_adicCompletionIntegers (a : ℤ_[p]) :
    algebraMap ℤ_[p] (w.adicCompletionIntegers K) a =
      (vₚ).adicCompletionIntegersExtension ℚ K w
        (PadicInt.adicCompletionIntegersEquiv ℤ ⟨p, Fact.out⟩ a) := by
  simp [RingHom.algebraMap_toAlgebra]

/-- Multiplication by `p`-adic scalars is continuous in the valuation topology. -/
theorem continuousSMul_padicInt_adicCompletionIntegers :
    ContinuousSMul ℤ_[p] (w.adicCompletionIntegers K) := by
  apply continuousSMul_of_algebraMap
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  simp only [Function.comp_def, algebraMap_padicInt_adicCompletionIntegers,
    coe_adicCompletionIntegersExtension]
  exact ((vₚ).continuous_adicCompletionExtension ℚ K w).comp
    (continuous_subtypeVal.comp (map_continuous (PadicInt.adicCompletionIntegersEquiv ℤ
      ⟨p, Fact.out⟩)))

scoped[AdicCompletionExtension] attribute [instance]
  IsDedekindDomain.HeightOneSpectrum.continuousSMul_padicInt_adicCompletionIntegers

/-- The completed integers form a finite `ℤ_[p]`-module. -/
theorem moduleFinite_padicInt_adicCompletionIntegers :
    Module.Finite ℤ_[p] (w.adicCompletionIntegers K) := by
  let e := RingEquiv.ofClass (PadicInt.adicCompletionIntegersEquiv ℤ ⟨p, Fact.out⟩)
  refine Module.Finite.of_equiv_equiv e.symm (RingEquiv.refl _) ?_
  refine RingHom.ext fun x ↦ ?_
  simp only [RingHom.comp_apply, algebraMap_padicInt_adicCompletionIntegers,
    algebraMap_adicCompletionIntegersExtensionAlgebra]
  exact congrArg ((vₚ).adicCompletionIntegersExtension ℚ K w) (e.apply_symm_apply x)

scoped[AdicCompletionExtension] attribute [instance]
  IsDedekindDomain.HeightOneSpectrum.moduleFinite_padicInt_adicCompletionIntegers

/-- The completed integers form a free `ℤ_[p]`-module even at ramified primes. -/
theorem moduleFree_padicInt_adicCompletionIntegers :
    Module.Free ℤ_[p] (w.adicCompletionIntegers K) := by
  have : Module.IsTorsionFree ℤ_[p] (w.adicCompletionIntegers K) := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    intro a b h
    rw [algebraMap_padicInt_adicCompletionIntegers, algebraMap_padicInt_adicCompletionIntegers] at h
    exact (PadicInt.adicCompletionIntegersEquiv ℤ ⟨p, Fact.out⟩).injective
      ((vₚ).adicCompletionIntegersExtension_injective ℚ K w h)
  exact Module.free_of_finite_type_torsion_free'

scoped[AdicCompletionExtension] attribute [instance]
  IsDedekindDomain.HeightOneSpectrum.moduleFree_padicInt_adicCompletionIntegers

/-- The rank over `ℤ_[p]` is the ramification index times the inertia degree. -/
@[simp]
theorem finrank_padicInt_adicCompletionIntegers :
    Module.finrank ℤ_[p] (w.adicCompletionIntegers K) =
      w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ := by
  refine (Algebra.finrank_eq_of_equiv_equiv
    (RingEquiv.ofClass (PadicInt.adicCompletionIntegersEquiv ℤ ⟨p, Fact.out⟩))
    (RingEquiv.refl _) ?_).trans
    ((vₚ).finrank_adicCompletionIntegers_of_finite (K := ℚ) (L := K) w)
  refine RingHom.ext fun x ↦ ?_
  simp [algebraMap_padicInt_adicCompletionIntegers]

/-- The rational prime generates the ramification-index power of the local maximal ideal. -/
theorem span_natCast_adicCompletionIntegers_eq_maximalIdeal_pow :
    Ideal.span {(p : w.adicCompletionIntegers K)} =
      IsLocalRing.maximalIdeal (w.adicCompletionIntegers K) ^ w.asIdeal.ramificationIdx ℤ := by
  have h := (vₚ).map_maximalIdeal_adicCompletionIntegers_eq_pow (K := ℚ) (L := K) w
  rw [← IsLocalRing.map_ringEquiv_maximalIdeal
    (RingEquiv.ofClass (PadicInt.adicCompletionIntegersEquiv ℤ ⟨p, Fact.out⟩)),
    PadicInt.maximalIdeal_eq_span_p] at h
  simpa [Ideal.map_span] using h

end IsDedekindDomain.HeightOneSpectrum

namespace PadicInt

open TauCeti.PrimesDividingNat

/-- At the rational place over `p`, the completion equivalence is the scalar map. -/
theorem adicCompletionIntegersEquiv_ratPrimePlace_apply (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) :
    letI := (ratPrimePlace (𝓞 ℚ) p).liesOver
    PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) (⟨p, Fact.out⟩ : Nat.Primes) a =
      algebraMap ℤ_[p] ((ratPrimePlace (𝓞 ℚ) p).val.adicCompletionIntegers ℚ) a := by
  let w := ratPrimePlace (𝓞 ℚ) p
  have := w.liesOver
  let E := PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) (⟨p, Fact.out⟩ : Nat.Primes)
  simpa only [RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
    ContinuousAlgEquiv.coe_toAlgEquiv] using
    DFunLike.congr_fun (PadicInt.ringHom_ext_of_continuous
      (f := E.toAlgEquiv.toRingEquiv.toRingHom)
      (g := algebraMap ℤ_[p] (w.val.adicCompletionIntegers ℚ))
      (map_continuous E) (continuous_algebraMap ℤ_[p] (w.val.adicCompletionIntegers ℚ))) a

end PadicInt
