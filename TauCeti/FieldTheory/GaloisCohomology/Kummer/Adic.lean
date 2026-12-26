/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Cast.IsUnit
public import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TateModule.Kummer
public import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist
import TauCeti.Algebra.Module.LinearMap.InverseLimit

/-!
# The adic Kummer map `Kˣ → H¹(G_K, ℤ_ℓ(1))`

Let `K` be a field with absolute Galois group `G_K`, and `ℓ` a natural number invertible in `K`. A
unit `a` of `K` has a compatible system of `ℓ`-power roots `α₀ = a`, `α₍ₙ₊₁₎ ^ ℓ = αₙ` in a
separable closure `Kˢ`, and `g ↦ (g αₙ / αₙ)ₙ` is a continuous `1`-cocycle of `G_K` with values in
`ℤ_ℓ(1) = lim μ_{ℓⁿ}(Kˢ)`. Its class is the **adic Kummer class** of `a`. It lives in the continuous
cohomology of the compact module `ℤ_ℓ(1)`, and its image in `H¹(G_K, μ_{ℓʳ})` is the Kummer class of
`a` of level `ℓʳ`.

Cohomology is taken here in its description by inhomogeneous cocycles, for which cup products and
corestriction are available with compact coefficients. For the canonical continuous cohomology of
the representation `TauCeti.compactTateCoefficients`, the isomorphism
`TauCeti.padicKummerCohomologyEquiv` identifies the whole of `H¹(G_K, ℤ_ℓ(1))` with the `ℓ`-adic
completion of `Kˣ`; its inverse and the adic Kummer map both reduce to the Kummer classes of level
`ℓʳ`.

## Main definitions

* `TauCeti.adicKummerMap`: the adic Kummer map `Kˣ →* Multiplicative (H¹(G_K, ℤ_ℓ(1)))`.
* `TauCeti.tateTwistProj`: the `G_K`-equivariant projection `ℤ_ℓ(1) → μ_{ℓʳ}`.

## Main results

* `TauCeti.adicKummerMap_eq_mk`: any compatible system of roots computes the adic Kummer class.
* `TauCeti.explicitCoeff1_tateTwistProj_adicKummerMap`: the reduction of the adic Kummer class
  to level `ℓʳ` is the Kummer class.

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology

variable (ℓ : ℕ) (K : Type*) [Field K]

/-- **The adic Kummer map** `Kˣ → H¹(G_K, ℤ_ℓ(1))`, for `ℓ` invertible in `K`. It sends `a` to the
class of `g ↦ (g αₙ / αₙ)ₙ` for any compatible system `α` of `ℓ`-power roots of `a`; see
`TauCeti.adicKummerMap_eq_mk`. -/
def adicKummerMap (hℓ : IsUnit (ℓ : K)) :
    Kˣ →* Multiplicative (H1 (AbsoluteGaloisGroup K) (PadicTateTwist ℓ (SeparableClosure K))) :=
  ((tateKummerMap (AbsoluteGaloisGroup K) (nsmul_unitsCoeff_surjective hℓ)).comp
    (baseUnitsEquivInvariants K).toAddMonoidHom).toMultiplicativeRight

variable {ℓ K}

/-- The adic Kummer map is the Kummer map of the `G_K`-module `(Kˢ)ˣ`, read through the
identification of its invariants with `Kˣ`. -/
theorem toAdd_adicKummerMap (hℓ : IsUnit (ℓ : K)) (a : Kˣ) :
    (adicKummerMap ℓ K hℓ a).toAdd =
      tateKummerMap (AbsoluteGaloisGroup K) (nsmul_unitsCoeff_surjective hℓ)
        (baseUnitsEquivInvariants K (.ofMul a)) :=
  (rfl)

/-- **The adic Kummer class is computed by any compatible system of roots**: if `α₀ = a` and
`α₍ₙ₊₁₎ ^ ℓ = αₙ`, written additively in `(Kˢ)ˣ`, then the class of `a` is represented by
`g ↦ (g αₙ / αₙ)ₙ`. -/
theorem adicKummerMap_eq_mk (hℓ : IsUnit (ℓ : K)) {α : ℕ → UnitsCoeff K}
    (hα : ∀ n, ℓ • α (n + 1) = α n) (a : Kˣ)
    (h0 : α 0 = baseUnitsEquivInvariants K (.ofMul a)) :
    (adicKummerMap ℓ K hℓ a).toAdd =
      (tateKummerCocycle hα (h0 ▸ (baseUnitsEquivInvariants K (.ofMul a)).property) :
        H1 (AbsoluteGaloisGroup K) (PadicTateTwist ℓ (SeparableClosure K))) :=
  tateKummerMap_eq_mk _ hα _ h0

/-- The projection `ℤ_ℓ(1) → μ_{ℓʳ}`, followed by the inclusion of `μ_{ℓʳ}` in `(Kˢ)ˣ`, is the
`r`-th component of a point of the Tate module. -/
@[simp]
theorem kummerCoeffIncl_padicTateTwistProj (r : ℕ) (x : PadicTateTwist ℓ (SeparableClosure K)) :
    kummerCoeffIncl K (ℓ ^ r) (PadicTateTwist.proj r x) = (TateModule.proj r x : UnitsCoeff K) :=
  Additive.toMul.injective <| by rw [toMul_kummerCoeffIncl, PadicTateTwist.coe_proj]

-- `PadicTateTwist.proj_galoisRepresentation` is not used here, since `ℓ` need not be prime
private theorem proj_smul_absoluteGaloisGroup (r : ℕ) (g : AbsoluteGaloisGroup K)
    (x : PadicTateTwist ℓ (SeparableClosure K)) :
    (PadicTateTwist.proj r (g • x) : KummerCoeff K (ℓ ^ r)) = g • PadicTateTwist.proj r x :=
  kummerCoeffIncl_injective K _ <| by
    rw [kummerCoeffIncl_padicTateTwistProj, TateModule.coe_proj_smul, kummerCoeffIncl_equivariant,
      kummerCoeffIncl_padicTateTwistProj]

variable (ℓ K) in
/-- The `G_K`-equivariant projection `ℤ_ℓ(1) → μ_{ℓʳ}`. -/
def tateTwistProj (r : ℕ) :
    PadicTateTwist ℓ (SeparableClosure K) →+[AbsoluteGaloisGroup K] KummerCoeff K (ℓ ^ r) :=
  { PadicTateTwist.proj r with
    -- the underlying function of the additive map is `PadicTateTwist.proj r`
    map_smul' := proj_smul_absoluteGaloisGroup r }

@[simp]
theorem tateTwistProj_apply (r : ℕ) (x : PadicTateTwist ℓ (SeparableClosure K)) :
    tateTwistProj ℓ K r x = PadicTateTwist.proj r x :=
  (rfl)

/-- The projection `ℤ_ℓ(1) → μ_{ℓʳ}` is continuous. -/
theorem continuous_tateTwistProj (r : ℕ) : Continuous (tateTwistProj ℓ K r) :=
  (PadicTateTwist.isLocallyConstant_proj r).continuous.congr fun x ↦
    (tateTwistProj_apply r x).symm

/-- **The adic Kummer class reduces to the Kummer class** of every level `ℓʳ`. -/
theorem explicitCoeff1_tateTwistProj_adicKummerMap (hℓ : IsUnit (ℓ : K)) (r : ℕ)
    (a : Kˣ) :
    explicitCoeff1 (AbsoluteGaloisGroup K) (PadicTateTwist ℓ (SeparableClosure K))
        (tateTwistProj ℓ K r) (continuous_tateTwistProj r) (adicKummerMap ℓ K hℓ a).toAdd =
      (kummerMap K (ℓ ^ r) (hℓ.natCast_pow r) a).toAdd := by
  obtain ⟨α, h0, hα⟩ := exists_forall_smul_succ_eq (nsmul_unitsCoeff_surjective hℓ)
    (baseUnitsEquivInvariants K (.ofMul a) : UnitsCoeff K)
  have hroot : (α r).toMul ^ ℓ ^ r =
      Units.map (algebraMap K (SeparableClosure K)).toMonoidHom a := by
    rw [← toMul_nsmul, pow_smul_eq_of_forall_smul_succ_eq hα, h0,
      toMul_coe_baseUnitsEquivInvariants, toMul_ofMul]
  rw [adicKummerMap_eq_mk hℓ hα a h0, explicitCoeff1_mk, kummerMap_eq_kummerCocycleClass _ hroot,
    kummerCocycleClass_def]
  refine congrArg _ <| Subtype.ext <| funext fun g ↦ kummerCoeffIncl_injective K _ ?_
  rw [kummerCoeffIncl_kummerCocycle]
  -- `rw` cannot be used here: the equivariance proof inside `cocyclesMap1` is stated for `g • x`,
  -- not for `ContinuousMonoidHom.id _ g • x`
  refine (congrArg _ (cocyclesMap1_apply ..)).trans ?_
  simp

end TauCeti

end
