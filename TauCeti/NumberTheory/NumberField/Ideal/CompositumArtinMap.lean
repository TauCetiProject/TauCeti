/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Ideal.ArtinMap
public import TauCeti.RingTheory.FractionalIdeal.RelNorm
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.RingTheory.Frobenius

/-!
# Change of base field for the ideal-theoretic Artin map

Let `F` be a number field, `H / F` a finite abelian extension and `K / F` a finite extension.
Their compositum `L = H K` is presented abstractly: `L` is a Galois extension of `K` containing
`H`, over `F`, such that restriction `σ ↦ σ|_H` is injective on `Gal(L/K)`. That restriction is
Mathlib's `IntermediateField.restrictRestrictAlgEquivMapHom F H K L : Gal(L/K) →* Gal(H/F)`, and
`IntermediateField.restrictRestrictAlgEquivMapHom_injective` gives its injectivity when `H` and
`K` are intermediate fields of a common extension whose supremum is everything.

Let `S` be a finite set of primes of `𝓞 F` outside which `H / F` is unramified, and `T` a finite
set of primes of `𝓞 K` containing every prime over a prime of `S`. Then:

* `L / K` is abelian and unramified at every prime outside `T`, so the Artin map
  `artinHomAway T` of `L / K` is defined; neither is assumed. A prime of `𝓞 L` is unramified over
  `𝓞 K` as soon as the prime below it in `𝓞 H` is unramified over `𝓞 F`, because restriction
  carries inertia into inertia and is injective;
* for every fractional ideal `𝔞` of `K` away from `T`,

  ```text
  (artinHomAway T (L/K) 𝔞)|_H = artinHomAway S (H/F) (N_{K/F} 𝔞),
  ```

  where `N_{K/F}` is the relative norm of fractional ideals `FractionalIdeal.relNorm`.

Nothing is assumed of `K / F`: it need not be Galois, and primes of `K` outside `T` may ramify
over `F`. Taking for `T` exactly the primes over `S` gives the classical statement.

The identity reduces to a prime `𝔓` of `K` outside `T`, over `𝔭` in `F` with residue degree `f`,
whose norm is `𝔭 ^ f`. An arithmetic Frobenius of `L / K` at a prime `Q` over `𝔓` acts on the
residues of `𝓞 L` modulo `Q` as the power `N𝔭 ^ f`, so its restriction to `H` acts on the residues
of `𝓞 H` modulo `Q ∩ 𝓞 H` as the `f`-th power of a Frobenius of `H / F` does; since `H / F` is
unramified there, the two automorphisms agree
(`NumberField.restrictRestrictAlgEquivMapHom_eq_pow_inertiaDeg`).

## Main results

* `NumberField.isUnramifiedAt_of_injective_restrictRestrictAlgEquivMapHom`: unramifiedness in
  `H / F` gives unramifiedness in `L / K`.
* `NumberField.restrictRestrictAlgEquivMapHom_eq_pow_inertiaDeg`: the restriction of a Frobenius
  of `L / K` is the residue-degree power of a Frobenius of `H / F`.
* `TauCeti.NumberFieldArithmetic.restrictRestrictAlgEquivMapHom_comp_artinHomAway`: the Artin map
  of `L / K` restricts to the Artin map of `H / F` composed with the relative norm;
  `TauCeti.NumberFieldArithmetic.restrictRestrictAlgEquivMapHom_artinHomAway` is its pointwise
  form.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, Proposition 3.3, which treats the case
  `K ⊆ H`; the residue-degree argument given there is the one used here for the compositum.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField
open scoped NumberField nonZeroDivisors

namespace NumberField

section Restriction

variable {F K H L : Type*} [Field F] [Field K] [Field H] [Field L]
  [Algebra F K] [Algebra F H] [Algebra F L] [Algebra K L] [Algebra H L]
  [IsScalarTower F K L] [IsScalarTower F H L] [Normal F H]

/-- **Restriction to `H` commutes with the map between rings of integers.** For `σ ∈ Gal(L/K)`,
acting on `𝓞 H` by its restriction `σ|_H ∈ Gal(H/F)` and mapping to `𝓞 L` agrees with first
mapping and then acting by `σ`. -/
@[simp]
theorem algebraMap_restrictRestrictAlgEquivMapHom_smul (σ : L ≃ₐ[K] L) (x : 𝓞 H) :
    algebraMap (𝓞 H) (𝓞 L) (restrictRestrictAlgEquivMapHom F H K L σ • x) =
      σ • algebraMap (𝓞 H) (𝓞 L) x := by
  ext
  simp [restrictRestrictAlgEquivMapHom, AlgEquiv.restrictNormalHom,
    ← IsScalarTower.algebraMap_apply (𝓞 H) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 H) H L]

/-- **Restriction to `H` maps inertia into inertia.** If `σ ∈ Gal(L/K)` lies in the inertia group
of a prime `Q` of `𝓞 L`, then `σ|_H ∈ Gal(H/F)` lies in the inertia group of `Q ∩ 𝓞 H`. -/
theorem restrictRestrictAlgEquivMapHom_mem_inertia {Q : Ideal (𝓞 L)} {σ : L ≃ₐ[K] L}
    (hσ : σ ∈ Q.inertia (L ≃ₐ[K] L)) :
    restrictRestrictAlgEquivMapHom F H K L σ ∈ (Q.under (𝓞 H)).inertia (H ≃ₐ[F] H) := by
  rw [Ideal.mem_inertia] at hσ ⊢
  intro x
  rw [Ideal.mem_under, map_sub, algebraMap_restrictRestrictAlgEquivMapHom_smul]
  exact hσ _

/-- **Unramifiedness passes to the compositum.** Let `L / K` and `H / F` be Galois extensions of
number fields with `H ⊆ L` over `F ⊆ K`, such that restriction `Gal(L/K) → Gal(H/F)` is injective.
A prime `Q` of `𝓞 L` is unramified over `𝓞 K` as soon as `Q ∩ 𝓞 H` is unramified over `𝓞 F`. -/
theorem isUnramifiedAt_of_injective_restrictRestrictAlgEquivMapHom [NumberField H]
    [NumberField L] [IsGalois F H] [IsGalois K L]
    (hinj : Function.Injective (restrictRestrictAlgEquivMapHom F H K L))
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Algebra.IsUnramifiedAt (𝓞 F) (Q.under (𝓞 H))] :
    Algebra.IsUnramifiedAt (𝓞 K) Q := by
  have hbot := (Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := F) (Q.under (𝓞 H))).mp ‹_›
  rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot, Subgroup.eq_bot_iff_forall]
  intro σ hσ
  have h := restrictRestrictAlgEquivMapHom_mem_inertia (F := F) (H := H) hσ
  rw [hbot, Subgroup.mem_bot] at h
  exact hinj (h.trans (map_one _).symm)

/-- **The restriction of a Frobenius of `L / K` is a power of a Frobenius of `H / F`.** Let `Q` be
a prime of `𝓞 L` such that `Q ∩ 𝓞 H` is unramified over `𝓞 F`. If `σ ∈ Gal(L/K)` is an arithmetic
Frobenius at `Q` and `τ ∈ Gal(H/F)` is an arithmetic Frobenius at `Q ∩ 𝓞 H`, then
`σ|_H = τ ^ f`, where `f` is the residue degree of `Q ∩ 𝓞 K` over `𝓞 F`.

No injectivity of restriction is needed, and `K / F` need not be normal. -/
theorem restrictRestrictAlgEquivMapHom_eq_pow_inertiaDeg [NumberField F] [NumberField K]
    [NumberField H] [NumberField L] [IsGalois F H]
    {Q : Ideal (𝓞 L)} [Q.IsPrime] [Algebra.IsUnramifiedAt (𝓞 F) (Q.under (𝓞 H))]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q)
    {τ : H ≃ₐ[F] H} (hτ : IsArithFrobAt (𝓞 F) τ (Q.under (𝓞 H))) :
    restrictRestrictAlgEquivMapHom F H K L σ = τ ^ (Q.under (𝓞 K)).inertiaDeg (𝓞 F) := by
  have _ : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hσ.ne_bot inferInstance
  have _ : (Q.under (𝓞 K)).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q
  have _ : (Q.under (𝓞 F)).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q
  have _ : (Q.under (𝓞 K)).LiesOver (Q.under (𝓞 F)) := ⟨by rw [Ideal.under_under]⟩
  -- The residue field of `Q ∩ 𝓞 K` has `N𝔭 ^ f` elements, `𝔭 = Q ∩ 𝓞 F`.
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) =
      Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) ^ (Q.under (𝓞 K)).inertiaDeg (𝓞 F) := by
    have := Ideal.cardQuot_pow_inertiaDeg (R := 𝓞 F) (S := 𝓞 K)
      (Q.under (𝓞 F)) (Q.under (𝓞 K))
    simpa [Submodule.cardQuot_apply] using this.symm
  have hunder : (Q.under (𝓞 H)).under (𝓞 F) = Q.under (𝓞 F) := Ideal.under_under _
  -- Both `σ|_H` and `τ ^ f` act on the residues modulo `Q ∩ 𝓞 H` by `x ↦ x ^ (N𝔭 ^ f)`.
  have hres (x : 𝓞 H) : Ideal.Quotient.mk (Q.under (𝓞 H))
      (restrictRestrictAlgEquivMapHom F H K L σ • x) =
        Ideal.Quotient.mk (Q.under (𝓞 H)) x ^ Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) ^
          (Q.under (𝓞 K)).inertiaDeg (𝓞 F) := by
    rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_under, map_sub, map_pow,
      algebraMap_restrictRestrictAlgEquivMapHom_smul, ← hcard]
    exact hσ _
  have hpow (x : 𝓞 H) : Ideal.Quotient.mk (Q.under (𝓞 H))
      ((τ ^ (Q.under (𝓞 K)).inertiaDeg (𝓞 F)) • x) =
        Ideal.Quotient.mk (Q.under (𝓞 H)) x ^ Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) ^
          (Q.under (𝓞 K)).inertiaDeg (𝓞 F) := by
    rw [hτ.mk_pow_smul, hunder]
  -- Their quotient acts trivially on residues, so it is inertia, which is trivial.
  have hmem : restrictRestrictAlgEquivMapHom F H K L σ *
      (τ ^ (Q.under (𝓞 K)).inertiaDeg (𝓞 F))⁻¹ ∈ (Q.under (𝓞 H)).inertia (H ≃ₐ[F] H) := by
    rw [Ideal.mem_inertia]
    intro x
    rw [← Ideal.Quotient.eq, mul_smul, hres, ← hpow, smul_inv_smul]
  rw [(Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := F) (Q.under (𝓞 H))).mp ‹_›,
    Subgroup.mem_bot, mul_inv_eq_one] at hmem
  exact hmem

end Restriction

end NumberField

namespace TauCeti.NumberFieldArithmetic

section Tower

variable {F K H L : Type*} [Field F] [Field K] [Field H] [Field L]
  [Algebra F K] [Algebra F H] [Algebra F L] [Algebra K L] [Algebra H L]
  [IsScalarTower F K L] [IsScalarTower F H L]

/-- A prime of `𝓞 L` over a prime `w` of `𝓞 K` lies, in `𝓞 H`, over the prime of `𝓞 F` below
`w`. -/
private theorem liesOver_under_under (w : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L))
    [Q.LiesOver w.asIdeal] : (Q.under (𝓞 H)).LiesOver (w.under (𝓞 F)).asIdeal :=
  ⟨by rw [under_asIdeal, Ideal.under_under, Ideal.over_def Q w.asIdeal, Ideal.under_under]⟩

/-- **The compositum is abelian over `K`.** If restriction `Gal(L/K) → Gal(H/F)` is injective and
`Gal(H/F)` is commutative, then so is `Gal(L/K)`. -/
theorem commute_of_injective_restrictRestrictAlgEquivMapHom [Normal F H]
    (hinj : Function.Injective (restrictRestrictAlgEquivMapHom F H K L))
    (hab : ∀ σ τ : H ≃ₐ[F] H, Commute σ τ) (σ τ : L ≃ₐ[K] L) : Commute σ τ :=
  hinj <| by rw [map_mul, map_mul, (hab _ _).eq]

end Tower

variable {F K H L : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field H] [NumberField H] [Field L] [NumberField L]
  [Algebra F K] [Algebra F H] [Algebra F L] [Algebra K L] [Algebra H L]
  [IsScalarTower F K L] [IsScalarTower F H L] [IsGalois F H] [IsGalois K L]
  (hinj : Function.Injective (restrictRestrictAlgEquivMapHom F H K L))
  (hab : ∀ σ τ : H ≃ₐ[F] H, Commute σ τ)
  {S : Finset (HeightOneSpectrum (𝓞 F))}
  (hur : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
    ∀ (Q : Ideal (𝓞 H)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 F) Q)
  {T : Finset (HeightOneSpectrum (𝓞 K))}
  (hST : ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 F) ∈ S → w ∈ T)

omit [NumberField F] [NumberField K] in
include hinj hur hST in
/-- **The compositum is unramified over `K` outside `T`.** If `H / F` is unramified outside `S`,
restriction `Gal(L/K) → Gal(H/F)` is injective, and `T` contains every prime of `𝓞 K` over a prime
of `S`, then `L / K` is unramified at every prime of `𝓞 L` over a prime of `𝓞 K` outside `T`. This
is the hypothesis under which `artinHomAway T` is defined for `L / K`. -/
theorem isUnramifiedAway_of_injective_restrictRestrictAlgEquivMapHom :
    ∀ w : HeightOneSpectrum (𝓞 K), w ∉ T →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver w.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q := by
  intro w hw Q _ _
  have := liesOver_under_under (F := F) (H := H) w Q
  have := hur _ (fun h ↦ hw (hST w h)) (Q.under (𝓞 H))
  exact NumberField.isUnramifiedAt_of_injective_restrictRestrictAlgEquivMapHom hinj Q

/-- **Change of base field for the Artin map.** Let `H / F` be a finite abelian extension of number
fields, unramified outside `S`, and `L ⊇ H` a Galois extension of a finite extension `K / F` such
that restriction `Gal(L/K) → Gal(H/F)` is injective, as for the compositum `L = H K`. Let `T`
contain every prime of `𝓞 K` over a prime of `S`. Then for every fractional ideal `𝔞` of `K` away
from `T`, the restriction to `H` of the Artin symbol of `𝔞` in `L / K` is the Artin symbol in
`H / F` of the relative norm `N_{K/F} 𝔞`.

The commutativity and unramifiedness hypotheses for `L / K` are derived from those for `H / F`. -/
theorem restrictRestrictAlgEquivMapHom_comp_artinHomAway :
    (restrictRestrictAlgEquivMapHom F H K L).comp
        (artinHomAway (L := L) (commute_of_injective_restrictRestrictAlgEquivMapHom hinj hab) T
          (isUnramifiedAway_of_injective_restrictRestrictAlgEquivMapHom hinj hur hST)) =
      (artinHomAway (L := H) hab S hur).comp (idealsAwayRelNorm F hST) := by
  refine idealsAway_hom_ext fun I w hw hI ↦ ?_
  have hv : w.under (𝓞 F) ∉ S := fun h ↦ hw (hST w h)
  -- A Frobenius `σ` of `L / K` at a prime `Q` over `w`, and a Frobenius `τ` of `H / F` at
  -- `Q ∩ 𝓞 H`, which lies over the prime `w ∩ 𝓞 F` outside `S`.
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 L)))
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q)
  have := liesOver_under_under (F := F) (H := H) w Q
  have := hur _ hv (Q.under (𝓞 H))
  obtain ⟨τ, hτ⟩ := NumberField.exists_isArithFrobAt F (Q.under (𝓞 H))
    (Ideal.ne_bot_of_liesOver_of_ne_bot (w.under (𝓞 F)).ne_bot _)
  -- The norm of `w` is `(w ∩ 𝓞 F) ^ f`.
  let J : idealsAway F S := ⟨(w.under (𝓞 F)).unitOfPrime F,
    (idealsAway_eq_closure_primes S).ge
      (Subgroup.subset_closure ⟨_, hv, coe_unitOfPrime _ _⟩)⟩
  have hIw : (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = w.unitOfPrime K :=
    Units.ext (hI.trans (coe_unitOfPrime w K).symm)
  have hN : idealsAwayRelNorm F hST I = J ^ w.asIdeal.inertiaDeg (𝓞 F) := Subtype.ext <| by
    rw [coe_idealsAwayRelNorm, hIw, FractionalIdeal.relNorm_unitOfPrime_eq_pow,
      SubgroupClass.coe_pow]
  have hQw : Q.under (𝓞 K) = w.asIdeal := (Ideal.over_def Q w.asIdeal).symm
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hN, map_pow,
    artinHomAway_apply_prime _ T _ I w hI Q σ hσ,
    artinHomAway_apply_prime hab S hur J _ (coe_unitOfPrime _ _) (Q.under (𝓞 H)) τ hτ,
    NumberField.restrictRestrictAlgEquivMapHom_eq_pow_inertiaDeg hσ hτ, hQw]

/-- **Change of base field for the Artin map, pointwise.** For a fractional ideal `𝔞` of `K` away
from `T`, `(artinHomAway T (L/K) 𝔞)|_H = artinHomAway S (H/F) (N_{K/F} 𝔞)`; see
`TauCeti.NumberFieldArithmetic.restrictRestrictAlgEquivMapHom_comp_artinHomAway`. -/
theorem restrictRestrictAlgEquivMapHom_artinHomAway (I : idealsAway K T) :
    restrictRestrictAlgEquivMapHom F H K L
        (artinHomAway (L := L) (commute_of_injective_restrictRestrictAlgEquivMapHom hinj hab) T
          (isUnramifiedAway_of_injective_restrictRestrictAlgEquivMapHom hinj hur hST) I) =
      artinHomAway (L := H) hab S hur (idealsAwayRelNorm F hST I) :=
  DFunLike.congr_fun (restrictRestrictAlgEquivMapHom_comp_artinHomAway hinj hab hur hST) I

end TauCeti.NumberFieldArithmetic
