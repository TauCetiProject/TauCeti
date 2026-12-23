/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
public import TauCeti.RingTheory.Valuation.Ramification.TameGenerator
import TauCeti.NumberTheory.LocalField.Tame.Character
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Basic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Exponent
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.RootsOfUnity.TateModule

/-!
# Existence of tame generators at the places of the algebraic closure of a number field

Let `K` be a number field, `Kᵃˡᵍ = AlgebraicClosure K`, `v` a finite place of `K` and `A` a place
of `Kᵃˡᵍ` above `v`, with inertia group `I_A ≤ Gal(Kᵃˡᵍ/K)`. For `m` prime to `v`, a uniformiser
`π ∈ K` at `v`, an `m`-th root `y` of `π` and an `m`-th root of unity `ζ`, some `γ ∈ I_A` has
`γ y = ζ y`: inertia acts transitively on the roots of `X ^ m - π`. Moreover some `γ ∈ I_A` is a
tame generator at `A` above `v` (`ValuationSubring.IsTameGeneratorAt`): a single `γ` for which
`γ y / y` is a primitive `n`-th root of unity for every `n` prime to `v`.

Both come from the local theory at the completion `K_v`: `A` is the pullback of the valuation ring
of `ℚ_pᵃˡᵍ` along an embedding `e : Kᵃˡᵍ →+* ℚ_pᵃˡᵍ`
(`ValuationSubring.LiesOver.exists_comap_integerValuationSubring_eq`), which identifies `I_A` with
the inertia subgroup of `G_{K_v}`. The first statement is the surjectivity of the Kummer character
of a uniformiser on `I_A` (`TauCeti.PadicAlgCl.inertiaKummerCharacterAt_surjective`). The second
uses that the tame character of `I_{K_v}` is onto at each level and that `I_{K_v}` is compact, so
some element has a primitive component at every level
(`TauCeti.PrimeToPTateModule.exists_forall_isPrimitiveRoot_proj`).

## Main results

* `ValuationSubring.LiesOver.exists_mem_inertia_apply_eq_mul`: for `m` prime to `v`, every
  `m`-th root of unity `ζ` is `γ y / y` for some `γ ∈ I_A`, for any uniformiser `π` and any
  `m`-th root `y` of `π`.
* `ValuationSubring.LiesOver.exists_isTameGeneratorAt`: tame generators exist at every place of
  `Kᵃˡᵍ` above a finite place of `K`.

## Provenance

Adapted from `New.exists_isTameGeneratorFor` in
`grh/src/Lib/ClassField/GreenbergWiles/SelmerLevels.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There a
generator is found at one level `m`, with `γ y / y` a fixed primitive root of unity, by the
transitivity of inertia on the roots of `X ^ m - π`. Here the level `m` statement holds for any
uniformiser, root and root of unity, and is proved from Tau Ceti's local Kummer theory; the
generator for all levels at once is new.
-/

public section

open IsDedekindDomain NumberField TauCeti
open scoped ValuativeRel

namespace ValuationSubring

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {K : Type*} [Field K] [NumberField K] {A : ValuationSubring (AlgebraicClosure K)}
  {v : HeightOneSpectrum (𝓞 K)}

/-- A place of `Kᵃˡᵍ` above `v` is the pullback of the valuation ring of `ℚ_pᵃˡᵍ` along an
embedding `e` inducing `v`, for `p` the residue characteristic of `v`. -/
private theorem LiesOver.exists_padicAlgCl (h : A.LiesOver v) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (e : AlgebraicClosure K →+* PadicAlgCl p),
      (PadicAlgCl.integerValuationSubring p).comap e = A ∧
        (e.comp (algebraMap K (AlgebraicClosure K))).padicPrime p = v := by
  have : Fact (ringChar (𝓞 K ⧸ v.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
  have hpv : ((ringChar (𝓞 K ⧸ v.asIdeal) : ℕ) : 𝓞 K) ∈ v.asIdeal :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast, ringChar.Nat.cast_ringChar])
  obtain ⟨e, he⟩ := h.exists_comap_integerValuationSubring_eq _ hpv
  exact ⟨_, this, e, he, LiesOver.unique _ (he ▸ liesOver_comap_integerValuationSubring _ e rfl) h⟩

/-- **Inertia is transitive on the roots of `X ^ m - π`.** Let `A` be a place of `Kᵃˡᵍ` above
`v`, `m` prime to `v`, `π ∈ K` a uniformiser at `v`, `y` an `m`-th root of `π` and `ζ` an `m`-th
root of unity. Some element `γ` of the inertia group of `A` satisfies `γ y = ζ y`. -/
theorem LiesOver.exists_mem_inertia_apply_eq_mul (h : A.LiesOver v) {m : ℕ}
    (hm : (m : 𝓞 K) ∉ v.asIdeal) {π : K} (hπ : v.valuation K π = WithZero.exp (-1))
    {y : AlgebraicClosure K} (hy : y ^ m = algebraMap K (AlgebraicClosure K) π)
    {ζ : AlgebraicClosure K} (hζ : ζ ^ m = 1) :
    ∃ γ ∈ (A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype, γ y = ζ * y := by
  obtain ⟨p, hp, e, rfl, rfl⟩ := h.exists_padicAlgCl
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (by rw [Nat.cast_zero]; exact Ideal.zero_mem _)
  have : NeZero m := ⟨hm0⟩
  -- `m` is prime to `p`, as `p` lies in `v`
  have hmp : m.Coprime p := Nat.Coprime.symm <| (Nat.Prime.coprime_iff_not_dvd hp.out).2
    fun ⟨k, hk⟩ ↦ hm <| by
      rw [hk, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ ((e.comp (algebraMap K _)).natCast_p_mem_padicPrime p)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hm0, eq_comm, map_eq_zero] at hy
    rw [hy, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  obtain ⟨πu, hπu, hπuni⟩ := HeightOneSpectrum.exists_isUniformizer_coe_eq_algebraMap _ hπ
  -- the Kummer character of a uniformiser is onto the `m`-th roots of unity
  obtain ⟨s, hs⟩ := PadicAlgCl.inertiaKummerCharacterAt_surjective (K := K) (e := e) (hm := hmp)
    hπuni (rootsOfUnity.mkOfPowEq ζ hζ)
  refine ⟨((s : _) : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K), ⟨s, s.property, rfl⟩, ?_⟩
  have hsy := PadicAlgCl.coe_inertiaKummerCharacterAt_apply (hm := hmp) hπu hy s
  rw [hs, rootsOfUnity.coe_mkOfPowEq] at hsy
  rw [hsy, div_mul_cancel₀ _ hy0]

/-- **Tame generators exist.** At every place `A` of `Kᵃˡᵍ` above a finite place `v` of `K`, some
element of `Gal(Kᵃˡᵍ/K)` is a tame generator of inertia: it lies in the inertia group of `A`, and
for every `n` prime to `v` it multiplies an `n`-th root of a uniformiser of `K` at `v` by a
primitive `n`-th root of unity. -/
theorem LiesOver.exists_isTameGeneratorAt (h : A.LiesOver v) :
    ∃ γ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, A.IsTameGeneratorAt v γ := by
  obtain ⟨p, hp, e, rfl, rfl⟩ := h.exists_padicAlgCl
  set w := (e.comp (algebraMap K (AlgebraicClosure K))).padicPrime p
  -- an element of `I_{K_v}` whose tame character has a primitive component at every level
  have : CompactSpace (TauCeti.inertiaSubgroup (w.adicCompletion K)) :=
    isCompact_iff_compactSpace.1 (TauCeti.isClosed_inertiaSubgroup (w.adicCompletion K)).isCompact
  obtain ⟨τ, hτ⟩ := PrimeToPTateModule.exists_forall_isPrimitiveRoot_proj
    (inertiaTameCharacter (w.adicCompletion K)).continuous
    (proj_inertiaTameCharacter_surjective (w.adicCompletion K)) fun n ↦ by
      have : NeZero ((n : ℕ) : AlgebraicClosure (w.adicCompletion K)) :=
        ⟨by exact_mod_cast n.property.1⟩
      exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot _ _
  set γ := PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup K e τ
  have hγ : γ ∈ ((PadicAlgCl.integerValuationSubring p).comap e).inertiaSubgroup K :=
    (PadicAlgCl.mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem K e
      τ).1 τ.property
  refine ⟨γ, ⟨γ, hγ, rfl⟩, fun n hn ↦ ?_⟩
  -- `n` is prime to the residue characteristic of `K_v`
  have hn' : n.Coprime (ringChar 𝓀[w.adicCompletion K]) :=
    ((CharP.prime_ringChar 𝓀[w.adicCompletion K]).coprime_iff_not_dvd.2
      (by rwa [w.ringChar_residueField_adicCompletion_dvd_iff (K := K)])).symm
  have hn0 : n ≠ 0 := Nat.Coprime.ne_zero_of_ne_one hn'.symm (CharP.prime_ringChar _).ne_one
  obtain ⟨ϖ, hϖ⟩ := w.valuation_exists_uniformizer K
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) ϖ)
    (Nat.pos_of_ne_zero hn0)
  refine ⟨ϖ, hϖ, y, hy, ?_⟩
  obtain ⟨πu, hπu_eq, hπu⟩ := w.exists_isUniformizer_coe_eq_algebraMap hϖ
  let ι := PadicAlgCl.algebraicClosureEquiv K e
  -- the level-`n` component of the tame character of `τ` is `γ y / y`, read in `K_vᵃˡᵍ`
  have hproj : ((PrimeToPTateModule.proj ⟨n, hn0, hn'⟩ (inertiaTameCharacter _ τ) :
      (AlgebraicClosure (w.adicCompletion K))ˣ) : AlgebraicClosure (w.adicCompletion K)) =
        ι.symm (e ((γ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) y / y)) := by
    rw [inertiaTameCharacter_eq_tameKummerCharacter hπu, proj_tameKummerCharacter_apply,
      ← PadicAlgCl.algebraicClosureEquiv_coe_inertiaKummerCharacter_apply K e hn' hπu_eq hy
        τ.property,
      AlgEquiv.symm_apply_apply]
  have hprim : IsPrimitiveRoot ((PrimeToPTateModule.proj ⟨n, hn0, hn'⟩
      (inertiaTameCharacter _ τ) : (AlgebraicClosure (w.adicCompletion K))ˣ) :
        AlgebraicClosure (w.adicCompletion K)) n :=
    IsPrimitiveRoot.coe_units_iff.2 (hτ ⟨n, hn0, hn'⟩)
  rw [hproj] at hprim
  exact (IsPrimitiveRoot.map_iff_of_injective e.injective).1
    ((IsPrimitiveRoot.map_iff_of_injective ι.symm.injective).1 hprim)

end ValuationSubring
