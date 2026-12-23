/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.StepField
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data.BaseChange
import TauCeti.Analysis.Normed.Field.Powers
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Grunwald
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.GlobalInertia
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.NumberTheory.NumberField.CMField.FinitePlace

/-!
# Steps of prime degree with a prescribed local character

Let `E` be a CM field with enough roots of unity and Weil data for a CM type `Φ`, `w` a split
finite place of `E` (`conj w ≠ w`), `p` a prime and `λ ≠ 1` a character of `E_wˣ` killed by `p`
that kills the `(q - 1)`-th powers of units, `q` the absolute norm of `w`. Grunwald's theorem
gives a character `μ` of `G_E^ab` with `μ ^ p = 1` that is trivial on the Artin symbols of the
ideles concentrated at `w`, is `λ` on those of their conjugates, and kills the local units at the
places fixed by conjugation and at those above `p`. The field `E_μ = stepField hc μ` cut out by
the symmetrised character is then a step of degree `p` over `E` with Weil data for the induced CM
type, and only one prime of `𝓞 E_μ` lies above `w`.

## Main definitions

* `TauCeti.NumberField.IsCMField.IsStepOfLocalChar`: `E_μ / E` is a step of degree `p` with Weil
  data, only one prime above `w`, and local character `λ` at `w`.

## Main statements

* `TauCeti.NumberField.IsCMField.exists_isStepOfLocalChar`: such a `μ` exists (Idelic 6.2 (c)).

## Provenance

Adapted from `New.GaloisRep.IsStepOfLocalChar`, `New.GaloisRep.exists_isStepOfLocalChar` and the
private `New.GaloisRep.exists_isGrunwaldChar` in `src/Lib/ClassField/Grunwald.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
characters take values in `ℚ/ℤ` and the place above `w` is a place of a fixed algebraic closure;
here `μ` and `λ` take values in a divisible commutative group `C` with exactly `p` elements killed
by `p`, and the uniqueness of the prime above `w` is stated for primes of `𝓞 E_μ`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField IntermediateField TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields FiniteAdeleRing
open scoped NumberField.AdeleRing Pointwise


namespace TauCeti.NumberField.IsCMField

variable {E : Type} [Field E] [NumberField E] [_root_.NumberField.IsCMField E]
  {C : Type*} [CommGroup C]

omit [_root_.NumberField.IsCMField E] in
/-- A rational prime `p` in a prime `w` of `𝓞 E` divides the absolute norm of `w`. -/
private theorem dvd_absNorm_of_natCast_mem {w : HeightOneSpectrum (𝓞 E)} {p : ℕ}
    (hp : p.Prime) (h : (p : 𝓞 E) ∈ w.asIdeal) : p ∣ Ideal.absNorm w.asIdeal := by
  by_contra hnd
  obtain ⟨a, b, hab⟩ : IsCoprime (p : 𝓞 E) (Ideal.absNorm w.asIdeal : 𝓞 E) := by
    simpa using (Nat.isCoprime_iff_coprime.mpr ((hp.coprime_iff_not_dvd).mpr hnd)).intCast
      (R := 𝓞 E)
  refine w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
  rw [← hab]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem _))

omit [_root_.NumberField.IsCMField E] in
/-- A character `λ` of `E_wˣ` killed by the prime `p` that kills the `(q - 1)`-th powers of units,
`q` the absolute norm of `w`, kills the units of `E_w` when `w` lies above `p`. -/
private theorem apply_eq_one_of_natCast_mem_asIdeal {w : HeightOneSpectrum (𝓞 E)} {p : ℕ}
    (hp : p.Prime) (lam : (w.adicCompletion E)ˣ →* C) (hlamp : ∀ x, lam x ^ p = 1)
    (htame : ∀ x : (w.adicCompletion E)ˣ, Valued.v (x : w.adicCompletion E) = 1 →
      lam (x ^ (Ideal.absNorm w.asIdeal - 1)) = 1)
    (hpw : (p : 𝓞 E) ∈ w.asIdeal) (x : (w.adicCompletion E)ˣ)
    (hx : Valued.v (x : w.adicCompletion E) = 1) : lam x = 1 := by
  have hcop : p.Coprime (Ideal.absNorm w.asIdeal - 1) := by
    refine Nat.Coprime.of_dvd_left (dvd_absNorm_of_natCast_mem hp hpw) ?_
    have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact w.ne_bot
    simpa using (Nat.coprime_self_sub_right (Nat.one_le_iff_ne_zero.mpr h0)).mpr
      (Nat.coprime_one_right _)
  exact (pow_eq_one_iff_of_coprime hcop).mp ⟨hlamp x, by rw [← map_pow, htame x hx]⟩

/-- The conjugate of the finite idele concentrated at `u` is concentrated at `conj u`. -/
private theorem star_unitsOfAdicCompletion_eq (u : HeightOneSpectrum (𝓞 E))
    (x : (u.adicCompletion E)ˣ) :
    star (unitsOfAdicCompletion E u x) = unitsOfAdicCompletion E u.conjPlace
      (unitsProj E u.conjPlace (star (unitsOfAdicCompletion E u x))) := by
  refine (eq_unitsOfAdicCompletion_iff _ _).mpr fun w' hw' ↦ ?_
  refine unitsProj_star_eq_one_iff.mpr (unitsProj_unitsOfAdicCompletion_of_ne ?_ x)
  rintro rfl
  exact hw' (HeightOneSpectrum.conjPlace_conjPlace _).symm

/-- The component of the conjugate idele at `conj u` has the valuation of `x`. -/
private theorem valued_unitsProj_star_unitsOfAdicCompletion (u : HeightOneSpectrum (𝓞 E))
    (x : (u.adicCompletion E)ˣ) :
    Valued.v (unitsProj E u.conjPlace (star (unitsOfAdicCompletion E u x)) :
      u.conjPlace.adicCompletion E) = Valued.v (x : u.adicCompletion E) := by
  rw [coe_unitsProj_apply, Units.coe_star, valued_star_apply,
    HeightOneSpectrum.conjPlace_conjPlace, ← coe_unitsProj_apply, unitsProj_unitsOfAdicCompletion]

/-- The local behaviour of the character `μ` of `G_E^ab` that Grunwald's theorem gives in the proof
of `exists_isStepOfLocalChar`, for a character `λ` of `E_wˣ` and a number `p`: `μ` has open
kernel and is killed by `p`; under the Artin map, `μ` is trivial on the ideles concentrated at `w`
and `μ ∘ star` is `λ` there; and `μ` kills the local units at every finite place that is fixed by
complex conjugation or lies above `p`. -/
private structure IsGrunwaldChar (w : HeightOneSpectrum (𝓞 E)) (lam : (w.adicCompletion E)ˣ →* C)
    (p : ℕ) (μ : Field.absoluteGaloisGroupAbelianization E →* C) : Prop where
  isOpen_ker : IsOpen (μ.ker : Set (Field.absoluteGaloisGroupAbelianization E))
  pow_eq_one (g : Field.absoluteGaloisGroupAbelianization E) : μ g ^ p = 1
  apply_artin (x : (w.adicCompletion E)ˣ) :
    μ (finiteIdeleArtinMap E (unitsOfAdicCompletion E w x)) = 1
  apply_artin_star (x : (w.adicCompletion E)ˣ) :
    μ (finiteIdeleArtinMap E (star (unitsOfAdicCompletion E w x))) = lam x
  apply_artin_of_unit (u : HeightOneSpectrum (𝓞 E)) (x : (u.adicCompletion E)ˣ)
    (hu : u.conjPlace = u ∨ (p : 𝓞 E) ∈ u.asIdeal) (hx : Valued.v (x : u.adicCompletion E) = 1) :
    μ (finiteIdeleArtinMap E (unitsOfAdicCompletion E u x)) = 1

/-- Grunwald's theorem, applied to the idele character `b ↦ λ ((star b)_w)` and the places `w`,
`conj w`, those above `p` and the conjugation-fixed places of prime norm, gives a character with
the local behaviour of `IsGrunwaldChar`. -/
private theorem exists_isGrunwaldChar [IsRootableBy C ℕ] {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ≠ w) {p : ℕ} (hp : p.Prime) (lam : (w.adicCompletion E)ˣ →* C)
    (hlamp : ∀ x, lam x ^ p = 1)
    (htame : ∀ x : (w.adicCompletion E)ˣ, Valued.v (x : w.adicCompletion E) = 1 →
      lam (x ^ (Ideal.absNorm w.asIdeal - 1)) = 1) :
    ∃ μ, IsGrunwaldChar w lam p μ := by
  let ψ : (FiniteAdeleRing (𝓞 E) E)ˣ →* C :=
    { toFun := fun b ↦ lam (unitsProj E w (star b))
      map_one' := by simp
      map_mul' := fun a b ↦ by rw [star_mul', map_mul, map_mul] }
  have hψ (b : (FiniteAdeleRing (𝓞 E) E)ˣ) : ψ b = lam (unitsProj E w (star b)) := rfl
  have hlam_open : IsOpen (lam.ker : Set (w.adicCompletion E)ˣ) := by
    refine Subgroup.isOpen_mono (H₁ := (powMonoidHom p : (w.adicCompletion E)ˣ →* _).range) ?_ ?_
    · rintro _ ⟨y, rfl⟩
      rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow, hlamp y]
    · refine TauCeti.isOpen_range_powMonoidHom_units ?_
      rw [← map_natCast (algebraMap E (w.adicCompletion E))]
      exact (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hψ_open : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 E) E)ˣ) :=
    hlam_open.preimage ((continuous_unitsProj w).comp continuous_star)
  let S : Set (HeightOneSpectrum (𝓞 E)) := {w, w.conjPlace} ∪ {u | (p : 𝓞 E) ∈ u.asIdeal} ∪
    {u | (Ideal.absNorm u.asIdeal).Prime ∧ u.conjPlace = u}
  have hS : S.Finite :=
    ((Set.toFinite _).union (finite_setOf_mem_asIdeal (Nat.cast_ne_zero.mpr hp.ne_zero))).union
      (finite_prime_absNorm_and_conjPlace_eq E)
  obtain ⟨μ, hμ, hμp, hgrun⟩ :=
    exists_eq_comp_finiteIdeleArtinMap_unitsOfAdicCompletion hp hS ψ hψ_open fun b ↦ hlamp _
  refine ⟨μ, hμ, hμp, fun x ↦ ?_, fun x ↦ ?_, fun u x hu hx ↦ ?_⟩
  · rw [hgrun w x (.inl (.inl (by simp))), hψ,
      unitsProj_star_eq_one_iff.mpr (unitsProj_unitsOfAdicCompletion_of_ne hw x), map_one]
  · rw [star_unitsOfAdicCompletion_eq, hgrun _ _ (.inl (.inl (by simp))), hψ,
      ← star_unitsOfAdicCompletion_eq, star_star, unitsProj_unitsOfAdicCompletion]
  · have hmem : u ∈ S ∨
        (¬ (Ideal.absNorm u.asIdeal).Prime ∧ Valued.v (x : u.adicCompletion E) = 1) := by
      rcases hu with hfix | hpu
      · by_cases hq : (Ideal.absNorm u.asIdeal).Prime
        · exact .inl (.inr ⟨hq, hfix⟩)
        · exact .inr ⟨hq, hx⟩
      · exact .inl (.inl (.inr hpu))
    rw [hgrun u x hmem, hψ, star_unitsOfAdicCompletion_eq]
    by_cases hwu : w = u.conjPlace
    · subst hwu
      rw [unitsProj_unitsOfAdicCompletion]
      have hpu : (p : 𝓞 E) ∈ u.asIdeal := hu.resolve_left fun hfix ↦ hw (by rw [hfix, hfix])
      exact apply_eq_one_of_natCast_mem_asIdeal hp lam hlamp htame
        ((HeightOneSpectrum.natCast_mem_asIdeal_conjPlace_iff u p).mpr hpu) _
        ((valued_unitsProj_star_unitsOfAdicCompletion u x).trans hx)
    · rw [unitsProj_unitsOfAdicCompletion_of_ne hwu, map_one]

variable {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
  (hc : ∀ x : E, c (algebraMap E (AlgebraicClosure E) x) =
    algebraMap E (AlgebraicClosure E) (_root_.NumberField.IsCMField.complexConj E x))
  {μ : Field.absoluteGaloisGroupAbelianization E →* C}

/-- **Steps with a prescribed local character.** For a CM type `Φ` of `E`, a finite place `w`
of `E`, a character `λ` of `E_wˣ`, a number `p` and a character `μ` of `G_E^ab`, the field
`E_μ = stepField hc μ` is a step over `E` of degree `p` for the idele character `μ ∘ Art_E`,
it carries Weil data for the CM type induced by `Φ`, and under the Artin map `μ` is trivial on
the ideles concentrated at `w` while `μ ∘ star` is `λ` there. -/
structure IsStepOfLocalChar (Φ : CMType E) (w : HeightOneSpectrum (𝓞 E))
    (lam : (w.adicCompletion E)ˣ →* C) (p : ℕ) (μ : Field.absoluteGaloisGroupAbelianization E →* C)
    [NumberField (stepField hc μ)] : Prop where
  /-- `E_μ / E` is a step for the idele character `μ ∘ Art_E`. -/
  isStep : IsStep E (stepField hc μ) (μ.comp (finiteIdeleArtinMap E))
  /-- `E_μ / E` has degree `p`. -/
  finrank_eq : Module.finrank E (stepField hc μ) = p
  /-- `E_μ` has Weil data for the CM type induced by `Φ`. -/
  nonempty_weilData : Nonempty (WeilData (Φ.induced (algebraMap E (stepField hc μ))))
  /-- `μ ∘ Art_E` is trivial on the ideles concentrated at `w`. -/
  apply_artin (x : (w.adicCompletion E)ˣ) :
    μ (finiteIdeleArtinMap E (unitsOfAdicCompletion E w x)) = 1
  /-- `μ ∘ Art_E ∘ star` is `λ` on the ideles concentrated at `w`. -/
  apply_artin_star (x : (w.adicCompletion E)ˣ) :
    μ (finiteIdeleArtinMap E (star (unitsOfAdicCompletion E w x))) = lam x
  /-- At most one prime of `𝓞 E_μ` lies above `w`. -/
  eq_of_liesOver (P P' : Ideal (𝓞 (stepField hc μ))) [P.IsPrime] [P'.IsPrime]
    [P.LiesOver w.asIdeal] [P'.LiesOver w.asIdeal] : P = P'

/-- **Weil data for `E_μ`.** If the symmetrised character is unramified at every finite place of
`E` fixed by complex conjugation, the relative different of `E_μ / E` is prime to every place of
`E_μ` fixed by conjugation, so Weil data of `E` for `Φ` give Weil data of `E_μ` for the induced CM
type. -/
theorem nonempty_weilData_stepField [NumberField (stepField hc μ)] {Φ : CMType E} (W : WeilData Φ)
    (hμ : IsOpen (μ.ker : Set (Field.absoluteGaloisGroupAbelianization E)))
    (hunram : ∀ v : HeightOneSpectrum (𝓞 E), v.conjPlace = v →
      ∀ Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E)), Q.IsMaximal →
        Q.under (𝓞 E) = v.asIdeal → GaloisRep.inertiaGroup E Q ≤
          (symmetrize hc (μ.comp (QuotientGroup.mk' _ : Field.absoluteGaloisGroup E →* _))).ker) :
    Nonempty (WeilData (Φ.induced (algebraMap E (stepField hc μ)))) := by
  refine W.nonempty_induced fun u hu ↦ ?_
  have hv : (u.under (𝓞 E)).conjPlace = u.under (𝓞 E) := by
    rw [← HeightOneSpectrum.under_conjPlace_eq_conjPlace_under, hu]
  have : u.asIdeal.LiesOver (u.under (𝓞 E)).asIdeal := ⟨rfl⟩
  have hnd := not_dvd_differentIdeal_stepField hc hμ
    (hunram _ hv) u.asIdeal
  have hne : differentIdeal (𝓞 E) (𝓞 (stepField hc μ)) ≠ 0 := differentIdeal_ne_bot
  rw [FractionalIdeal.count_coeIdeal (stepField hc μ) u hne]
  have h0 : (Associates.mk u.asIdeal).count
      (Associates.mk (differentIdeal (𝓞 E) (𝓞 (stepField hc μ)))).factors = 0 := by
    by_contra h
    exact hnd ((Associates.count_ne_zero_iff_dvd hne u.irreducible).mp h)
  rw [h0, Nat.cast_zero]
  exact Even.zero


/-- **One prime above `w`.** Let `E_μ / E` have prime degree. If for some `x₀ ∈ E_wˣ` the
symmetrised character is not trivial at the Artin symbol of the idele concentrated at `w` with
component `x₀`, then at most one prime of `𝓞 E_μ` lies above `w`: the decomposition group of a
prime of `Eᵃˡᵍ` above `w` maps onto `Gal(E_μ/E)`. -/
theorem eq_of_liesOver_stepField [NumberField (stepField hc μ)]
    (hμ : IsOpen (μ.ker : Set (Field.absoluteGaloisGroupAbelianization E)))
    (hp : (Module.finrank E (stepField hc μ)).Prime) {w : HeightOneSpectrum (𝓞 E)}
    {x₀ : (w.adicCompletion E)ˣ}
    (hx₀ : μ (finiteIdeleArtinMap E (unitsOfAdicCompletion E w x₀)) *
      μ (finiteIdeleArtinMap E (star (unitsOfAdicCompletion E w x₀))) ≠ 1)
    (P P' : Ideal (𝓞 (stepField hc μ))) [P.IsPrime] [P'.IsPrime] [P.LiesOver w.asIdeal]
    [P'.LiesOver w.asIdeal] : P = P' := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  obtain ⟨Q, hQm, _⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := integralClosure (𝓞 E) (AlgebraicClosure E)) w.asIdeal
  have : Q.IsPrime := hQm.isPrime
  obtain ⟨g₀, hg₀D, hg₀⟩ := GaloisRep.exists_mem_decompositionGroup_finiteIdeleArtinMap_eq Q x₀
  have hχg₀ : symmetrize hc (μ.comp (QuotientGroup.mk' _ : Field.absoluteGaloisGroup E →* _))
      g₀ ≠ 1 := by
    exact (symmetrize_comp_apply_of_mk_eq hc μ hg₀).trans_ne hx₀
  have := isGalois_stepField hc μ
  have := finiteDimensional_stepField hc hμ
  let σ₀ := AlgEquiv.restrictNormalHom (stepField hc μ) g₀
  have hσ₀ : σ₀ ≠ 1 := fun h ↦ hχg₀ <| (SetLike.ext_iff.mp
    ((fixingSubgroup_stepField hc hμ).symm.trans
      (stepField hc μ).restrictNormalHom_ker.symm) g₀).mpr h
  have : Fact (Module.finrank E (stepField hc μ)).Prime := ⟨hp⟩
  have htop : Subgroup.zpowers σ₀ = ⊤ :=
    zpowers_eq_top_of_prime_card (IsGalois.card_aut_eq_finrank _ _) hσ₀
  let ι := GaloisRep.ringOfIntegersToIntegralClosure (stepField hc μ)
  let P₀ := Q.comap (ι : 𝓞 (stepField hc μ) →+* _)
  have : P₀.IsPrime := Ideal.comap_isPrime _ _
  have : P₀.LiesOver w.asIdeal := by
    refine ⟨?_⟩
    rw [Ideal.under, Ideal.comap_comap, ι.comp_algebraMap, ← Ideal.under,
      ← Ideal.over_def Q w.asIdeal]
  have hσ₀P₀ : σ₀ • P₀ = P₀ := by
    have hinv : σ₀⁻¹ = AlgEquiv.restrictNormalHom (stepField hc μ) g₀⁻¹ := (map_inv _ _).symm
    ext y
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap, Ideal.mem_comap]
    change ι (σ₀⁻¹ • y) ∈ Q ↔ ι y ∈ Q
    rw [hinv, show ι (AlgEquiv.restrictNormalHom (stepField hc μ) g₀⁻¹ • y) = g₀⁻¹ • ι y from
      GaloisRep.ringOfIntegersToIntegralClosure_smul _ _ _]
    conv_rhs => rw [← MulAction.mem_stabilizer_iff.mp hg₀D]
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have hfix (σ : Gal(stepField hc μ/E)) : σ • P₀ = P₀ := by
    have hσ : σ ∈ Subgroup.zpowers σ₀ := htop ▸ Subgroup.mem_top σ
    have hle : Subgroup.zpowers σ₀ ≤ MulAction.stabilizer _ P₀ :=
      (Subgroup.zpowers_le).mpr hσ₀P₀
    exact hle hσ
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup w.asIdeal P₀ P Gal(stepField hc μ/E)
  obtain ⟨σ', hσ'⟩ := Ideal.exists_smul_eq_of_isGaloisGroup w.asIdeal P₀ P' Gal(stepField hc μ/E)
  rw [← hσ, ← hσ', hfix, hfix]

/-- The symmetrised Grunwald character is unramified at the places fixed by conjugation and at
those above `p`. -/
private theorem IsGrunwaldChar.inertiaGroup_le_ker {w : HeightOneSpectrum (𝓞 E)}
    {lam : (w.adicCompletion E)ˣ →* C} {p : ℕ} {μ : Field.absoluteGaloisGroupAbelianization E →* C}
    (hG : IsGrunwaldChar w lam p μ) (u : HeightOneSpectrum (𝓞 E))
    (hu : u.conjPlace = u ∨ (p : 𝓞 E) ∈ u.asIdeal)
    (Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) (hQ : Q.IsMaximal)
    (hQu : Q.under (𝓞 E) = u.asIdeal) : GaloisRep.inertiaGroup E Q ≤
      (symmetrize hc (μ.comp (QuotientGroup.mk' _ : Field.absoluteGaloisGroup E →* _))).ker := by
  have : Q.IsPrime := hQ.isPrime
  have : Q.LiesOver u.asIdeal := ⟨hQu.symm⟩
  have hu' : u.conjPlace.conjPlace = u.conjPlace ∨ (p : 𝓞 E) ∈ u.conjPlace.asIdeal :=
    hu.imp (fun h ↦ by rw [h, h])
      fun h ↦ (HeightOneSpectrum.natCast_mem_asIdeal_conjPlace_iff u p).mpr h
  refine GaloisRep.inertiaGroup_le_ker_of_finiteIdeleArtinMap (v := u) _ (fun x hx g hg ↦ ?_) Q
  refine (symmetrize_comp_apply_of_mk_eq hc μ hg).trans ?_
  rw [hG.apply_artin_of_unit u x hu hx, star_unitsOfAdicCompletion_eq,
    hG.apply_artin_of_unit _ _ hu'
      ((valued_unitsProj_star_unitsOfAdicCompletion u x).trans hx), one_mul]
/-- **Grunwald's theorem for CM steps of prime degree** (Idelic 6.2 (c)). Let `E` be a CM field
with enough roots of unity and Weil data for a CM type `Φ`, let `w` be a split finite place of `E`,
`p` a prime, `C` a divisible commutative group with exactly `p` elements killed by `p`, and
`λ ≠ 1` a character of `E_wˣ` killed by `p` that kills the `(q - 1)`-th powers of units, `q` the
absolute norm of `w`. Then some character `μ` of `G_E^ab` gives a step `stepField hc μ` of degree
`p` with Weil data and local character `λ` at `w`. -/
theorem exists_isStepOfLocalChar [IsRootableBy C ℕ] [HasEnoughRootsOfUnity E 5040]
    {Φ : CMType E} (W : WeilData Φ) {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    {p : ℕ} (hp : p.Prime) (hC : Nat.card (powMonoidHom p : C →* C).ker = p)
    (lam : (w.adicCompletion E)ˣ →* C) (hlam : lam ≠ 1) (hlamp : ∀ x, lam x ^ p = 1)
    (htame : ∀ x : (w.adicCompletion E)ˣ, Valued.v (x : w.adicCompletion E) = 1 →
      lam (x ^ (Ideal.absNorm w.asIdeal - 1)) = 1) :
    ∃ (μ : Field.absoluteGaloisGroupAbelianization E →* C)
      (_ : NumberField (stepField hc μ)), IsStepOfLocalChar hc Φ w lam p μ := by
  obtain ⟨μ, hG⟩ := exists_isGrunwaldChar hw hp lam hlamp htame
  have hnf := numberField_stepField hc hG.isOpen_ker
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, lam x₀ ≠ 1 := DFunLike.ne_iff.mp hlam
  have hx₀' : μ (finiteIdeleArtinMap E (unitsOfAdicCompletion E w x₀)) *
      μ (finiteIdeleArtinMap E (star (unitsOfAdicCompletion E w x₀))) ≠ 1 := by
    rwa [hG.apply_artin, hG.apply_artin_star, one_mul]
  -- the symmetrised character is not trivial: at `w` it is `λ`
  have hsym :
      symmetrize hc (μ.comp (QuotientGroup.mk' _ : Field.absoluteGaloisGroup E →* _)) ≠ 1 := by
    obtain ⟨g₀, hg₀⟩ :=
      QuotientGroup.mk_surjective (finiteIdeleArtinMap E (unitsOfAdicCompletion E w x₀))
    intro h
    apply hx₀'
    rw [← symmetrize_comp_apply_of_mk_eq hc μ hg₀, h]
    rfl
  have hdeg := finrank_stepField hc μ hp hC hG.isOpen_ker hG.pow_eq_one hsym
  exact ⟨μ, hnf, isStep_stepField hc hp hC hG.isOpen_ker hG.pow_eq_one hsym
    (fun v hv ↦ hG.inertiaGroup_le_ker hc v (.inr hv)), hdeg,
    nonempty_weilData_stepField hc W hG.isOpen_ker fun v hv ↦ hG.inertiaGroup_le_ker hc v (.inl hv),
    hG.apply_artin, hG.apply_artin_star,
    fun P P' _ _ _ _ ↦ eq_of_liesOver_stepField hc hG.isOpen_ker (hdeg ▸ hp) hx₀' P P'⟩

end TauCeti.NumberField.IsCMField
