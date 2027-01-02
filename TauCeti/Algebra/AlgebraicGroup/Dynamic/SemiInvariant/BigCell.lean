/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.FieldPoints
import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.Integrality
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability

/-!
# The big cell is the nonvanishing locus of a semi-invariant function

Let `f` be a separating parabolic semi-invariant function for a cocharacter `λ` of a smooth affine
group `G`, and suppose that the coordinate ring of `G` is a domain; over a field this means that `G`
is connected. For a point `g` of `G` with values in a field `K`, the value `f(g)` is nonzero if and
only if `g` lies in the big cell `U(-λ)(K) P(λ)(K)`
(`TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant.apply_ne_zero_iff`).

On the big cell `f(v p) = f(p)` is a unit. Conversely, let `f(g) ≠ 0`. There is a valuation ring `V`
with algebraically closed fraction field `L` and a generic point `x ∈ G(V)` that reduces to `g`, up
to an extension of the residue fields. In `G(L)` one has `x = v p` with `v ∈ U(-λ)` and `p ∈ P(λ)`,
because `x` is generic. Here `f(p) = f(x)` is a unit of `V`, so `f(y v) = f(y x) f(x)⁻¹` is integral
for all `y ∈ G(V)`. By the integrality criterion `v ∈ G(V)`, so the factorization of `x` reduces to
one of `g`.

The function `f` is semi-invariant under right translation by `P(λ)` by definition. It follows that
it is also semi-invariant under left translation by `P(-λ)`
(`apply_mul_of_left_mem_parabolic_oppositeCocharacter` in the same namespace).

Connectedness is needed: for the inclusion `λ` of `𝔾ₘ` in `𝔾ₘ ⋊ ℤ/2`, with the action by inversion,
the constant function `1` is a separating parabolic semi-invariant, but the big cell is `𝔾ₘ`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), Proposition 2.1.8,
  for the big cell of a cocharacter.
* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41 (1972), §4.4,
  for the integrality argument.
-/

public section

open WithConv TauCeti TauCeti.Cocharacter IsLocalRing

universe u

namespace TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] [HopfAlgebra R H]
  {l : H →ₐc[R] LaurentPolynomial R} {f : H} {K : Type u} [Field K] [Algebra R K]

/-- Every prime ideal `P` of a domain `H` over `R` is the centre of a valuation ring over `R` whose
fraction field is an algebraic closure of the fraction field of `H`. -/
private theorem exists_valuationSubring_forall_mem_maximalIdeal_iff (R : Type u) [CommRing R]
    {H : Type u} [CommRing H] [IsDomain H] [Algebra R H] (P : Ideal H) [P.IsPrime] :
    ∃ (V : ValuationSubring (AlgebraicClosure (FractionRing H))) (_ : Algebra R V)
      (_ : IsScalarTower R V (AlgebraicClosure (FractionRing H))) (x : H →ₐ[R] V),
      Function.Injective x ∧ ∀ h, x h ∈ maximalIdeal V ↔ h ∈ P := by
  let L := AlgebraicClosure (FractionRing H)
  have hL : Function.Injective (algebraMap H L) := by
    rw [IsScalarTower.algebraMap_eq H (FractionRing H) L]
    exact (algebraMap (FractionRing H) L).injective.comp (IsFractionRing.injective _ _)
  let φ : Localization.AtPrime P →+* L :=
    IsLocalization.lift (M := P.primeCompl) (g := algebraMap H L) fun y ↦
      .mk0 _ <| (map_ne_zero_iff _ hL).2 fun h ↦ y.property (by simp [h])
  have hφ (h : H) : φ (algebraMap H _ h) = algebraMap H L h := IsLocalization.lift_eq _ h
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing φ
  let χ : H →+* V := (φ.codRestrict V.toSubring hV).comp (algebraMap H _)
  have hχ (h : H) : (χ h : L) = algebraMap H L h := hφ h
  let _ : Algebra R V := (χ.comp (algebraMap R H)).toAlgebra
  refine ⟨V, inferInstance, .of_algebraMap_eq fun r ↦ ?_, { χ with commutes' _ := rfl },
    fun a b hab ↦ hL ?_, fun h ↦ ?_⟩
  · rw [IsScalarTower.algebraMap_apply R H L, ← hχ]
    rfl
  · rw [← hχ, ← hχ]
    exact congrArg Subtype.val hab
  · have h1 : IsUnit (χ h) ↔ h ∈ P.primeCompl :=
      (isUnit_map_iff (φ.codRestrict V.toSubring hV) _).trans
        (IsLocalization.AtPrime.isUnit_to_map_iff _ P h)
    exact ((mem_maximalIdeal _).trans h1.not).trans not_not

/-- Let `V` be a valuation ring with algebraically closed fraction field, and let `x ∈ G(V)` be
injective on functions with `f(x)` a unit. Then the reduction of `x` lies in the big cell. -/
private theorem exists_mul_eq_mapValue_residueField [Algebra.Smooth R H]
    (hf : IsSeparatingParabolicSemiInvariant l f) {V L : Type u} [CommRing V] [IsDomain V]
    [ValuationRing V] [Field L] [IsAlgClosed L] [Algebra V L] [IsFractionRing V L] [Algebra R V]
    [Algebra R L] [IsScalarTower R V L] {x : WithConv (H →ₐ[R] V)}
    (hx : Function.Injective x.ofConv) (hxf : IsUnit (x.ofConv f)) :
    ∃ v ∈ unipotent (ResidueField V) l.oppositeCocharacter, ∃ p ∈ parabolic (ResidueField V) l,
      v * p = AlgHom.mapValue (IsScalarTower.toAlgHom R V (ResidueField V)) x := by
  let ι : V →ₐ[R] L := IsScalarTower.toAlgHom R V L
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective V L
  obtain ⟨v, hv, p, hp, hvp⟩ :=
    l.oppositeCocharacter.exists_unipotent_mul_parabolic_eq_of_injective
      (x := AlgHom.mapValue ι x) (by simpa [AlgHom.mapValue_apply] using hι.comp hx)
  rw [BialgHom.oppositeCocharacter_oppositeCocharacter] at hp
  have key (y : WithConv (H →ₐ[R] V)) :
      (AlgHom.mapValue ι y * v).ofConv f * p.ofConv f = ι ((y * x).ofConv f) := by
    rw [← hf.apply_mul_of_mem_parabolic _ hp, mul_assoc, hvp, ← map_mul, AlgHom.mapValue_apply,
      ofConv_toConv, AlgHom.comp_apply]
  have hpx : p.ofConv f = ι (x.ofConv f) := by
    have := key 1
    rwa [map_one, one_mul, one_mul, hf.apply_eq_one_of_mem_unipotent_oppositeCocharacter hv,
      one_mul] at this
  obtain ⟨w, hw⟩ := hxf
  obtain ⟨v, rfl⟩ := hf.exists_mapValue_eq hv fun y ↦ ⟨(y * x).ofConv f * ((w⁻¹ : Vˣ) : V), by
    refine (hf.isUnit_apply hp).mul_right_cancel ?_
    rw [key, hpx]
    exact (map_mul ι _ _).symm.trans (by rw [← hw, Units.inv_mul_cancel_right])⟩
  obtain rfl : AlgHom.mapValue ι (v⁻¹ * x) = p := by
    rw [map_mul, map_inv, ← hvp, inv_mul_cancel_left]
  refine ⟨_, unipotent_le_comap (IsScalarTower.toAlgHom R V _)
    ((mapValue_mem_unipotent_iff hι).1 hv), _, parabolic_le_comap (IsScalarTower.toAlgHom R V _)
    ((mapValue_mem_parabolic_iff hι).1 hp), ?_⟩
  rw [← map_mul, mul_inv_cancel_left]

/-- **The big cell is the nonvanishing locus of a semi-invariant function.** Let `f` be a separating
parabolic semi-invariant function for a cocharacter `λ` of a smooth affine group `G` whose
coordinate ring is a domain. A field-valued point `g` of `G` satisfies `f(g) ≠ 0` if and only if it
is a product of a point of `U(-λ)` and a point of `P(λ)`. -/
theorem apply_ne_zero_iff [IsDomain H] [Algebra.Smooth R H]
    (hf : IsSeparatingParabolicSemiInvariant l f) {g : WithConv (H →ₐ[R] K)} :
    g.ofConv f ≠ 0 ↔
      ∃ v ∈ unipotent K l.oppositeCocharacter, ∃ p ∈ parabolic K l, v * p = g := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  swap
  · rintro ⟨v, hv, p, hp, rfl⟩
    rw [hf.apply_mul_of_mem_parabolic _ hp,
      hf.apply_eq_one_of_mem_unipotent_oppositeCocharacter hv, one_mul]
    exact (hf.isUnit_apply hp).ne_zero
  -- There is a generic point `x` of `G` with values in a valuation ring `V` whose reduction has the
  -- same kernel `P` as `g`, so `f(x)` is a unit.
  let P := RingHom.ker (g.ofConv : H →+* K)
  have : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨V, _, _, x, hx, hxP⟩ := exists_valuationSubring_forall_mem_maximalIdeal_iff R P
  obtain ⟨v, hv, p, hp, hvp⟩ := hf.exists_mul_eq_mapValue_residueField
    (L := AlgebraicClosure (FractionRing H)) (x := toConv x) hx <| by
    simpa using (hxP f).not.2 hg
  rw [AlgHom.mapValue_apply, ofConv_toConv] at hvp
  -- So `g` and the reduction of `x` come from the same point over the residue field at `P`.
  let ψ : H →ₐ[R] ResidueField V := (IsScalarTower.toAlgHom R V (ResidueField V)).comp x
  have hψ (h : H) : ψ h = 0 ↔ h ∈ P := (residue_eq_zero_iff _).trans (hxP h)
  let i : P.ResidueField →ₐ[R] ResidueField V := Ideal.ResidueField.liftₐ P ψ
    (fun h hh ↦ (hψ h).2 hh) fun h hh ↦ .mk0 _ fun h0 ↦ hh ((hψ h).1 h0)
  let j : P.ResidueField →ₐ[R] K := Ideal.ResidueField.liftₐ P g.ofConv le_rfl
    fun _ hh ↦ .mk0 _ hh
  let g₀ : WithConv (H →ₐ[R] P.ResidueField) := toConv (IsScalarTower.toAlgHom R H _)
  have hi : AlgHom.mapValue i g₀ = toConv ψ := by
    rw [AlgHom.mapValue_apply, ofConv_toConv]
    exact congrArg toConv (Ideal.ResidueField.liftₐ_comp_toAlgHom ..)
  have hj : AlgHom.mapValue j g₀ = g := by
    rw [AlgHom.mapValue_apply, ofConv_toConv]
    exact congrArg toConv (Ideal.ResidueField.liftₐ_comp_toAlgHom ..)
  rw [← BialgHom.oppositeCocharacter_oppositeCocharacter l] at hp
  obtain ⟨v₀, hv₀, p₀, hp₀, h₀, -, -⟩ :=
    l.oppositeCocharacter.exists_unipotent_mul_parabolic_eq_of_mapValue i hv hp (hvp.trans hi.symm)
  rw [BialgHom.oppositeCocharacter_oppositeCocharacter] at hp₀
  exact ⟨_, unipotent_le_comap j hv₀, _, parabolic_le_comap j hp₀, by rw [← map_mul, h₀, hj]⟩

/-- Left translation by a field-valued point `q` of `P(-λ)` multiplies a semi-invariant function `f`
by `f(q)`, if the coordinate ring of `G` is a domain. If both factors lie in `P(-λ)`, this holds
over every ring and without that assumption, by `apply_mul_of_mem_parabolic_oppositeCocharacter`. -/
theorem apply_mul_of_left_mem_parabolic_oppositeCocharacter [IsDomain H] [Algebra.Smooth R H]
    (hf : IsSeparatingParabolicSemiInvariant l f) {q : WithConv (H →ₐ[R] K)}
    (hq : q ∈ parabolic K l.oppositeCocharacter) (g : WithConv (H →ₐ[R] K)) :
    (q * g).ofConv f = q.ofConv f * g.ofConv f := by
  have key {q g : WithConv (H →ₐ[R] K)} (hq : q ∈ parabolic K l.oppositeCocharacter)
      (hg : g.ofConv f ≠ 0) : (q * g).ofConv f = q.ofConv f * g.ofConv f := by
    obtain ⟨v, hv, p, hp, rfl⟩ := hf.apply_ne_zero_iff.1 hg
    rw [← mul_assoc, hf.apply_mul_of_mem_parabolic _ hp, hf.apply_mul_of_mem_parabolic _ hp,
      hf.apply_mul_of_mem_parabolic_oppositeCocharacter hq (unipotent_le_parabolic hv), mul_assoc]
  by_cases hg : g.ofConv f = 0
  · rw [hg, mul_zero]
    by_contra h
    have h1 := hf.apply_mul_of_mem_parabolic_oppositeCocharacter (inv_mem hq) hq
    have h2 := key (inv_mem hq) h
    rw [inv_mul_cancel_left, hg, zero_eq_mul, or_iff_left h] at h2
    rw [inv_mul_cancel, hf.apply_one, h2, zero_mul] at h1
    exact one_ne_zero h1
  · exact key hq hg

end TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant
