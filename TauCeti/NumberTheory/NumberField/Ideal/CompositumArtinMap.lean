/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Ideal.ArtinMap
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
public import TauCeti.RingTheory.FractionalIdeal.RelNorm
import TauCeti.FieldTheory.Galois.Compositum
import TauCeti.FieldTheory.IntermediateField.Lift
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction

/-!
# Change of base field for the ideal-theoretic Artin map

Let `F` be a number field, `H / F` a finite abelian extension and `K / F` a finite extension.
For intermediate fields of a common overfield, the compositum is `L = H ⊔ K`. We first treat
the compositum abstractly as a Galois extension `L` of `K` containing `H` over `F` such that
restriction `σ ↦ σ|_H` is injective on `Gal(L/K)`. That restriction is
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
over `F`. For `L = H ⊔ K`, we take `T` to be exactly the primes over `S` and deduce both the
Galois property of `L / K` and injectivity of restriction from the two inclusions.

The identity reduces to a prime `𝔓` of `K` outside `T`, over `𝔭` in `F` with residue degree `f`,
whose norm is `𝔭 ^ f`. An arithmetic Frobenius of `L / K` at a prime `Q` over `𝔓` acts on the
residues of `𝓞 L` modulo `Q` as the power `N𝔭 ^ f`, so its restriction to `H` acts on the residues
of `𝓞 H` modulo `Q ∩ 𝓞 H` as the `f`-th power of a Frobenius of `H / F` does; since `H / F` is
unramified there, the two automorphisms agree
(`NumberField.restrictRestrictAlgEquivMapHom_eq_pow_inertiaDeg`).

The two facts about restriction used here, transfer of unramifiedness
(`NumberField.isUnramifiedAt_of_injective_restrictRestrictAlgEquivMapHom`) and the Frobenius
power, live in `TauCeti.NumberTheory.NumberField.Frobenius.Restriction`.

## Main results

* `TauCeti.NumberFieldArithmetic.isUnramifiedAway_of_injective_restrictRestrictAlgEquivMapHom`:
  `L / K` is unramified outside `T`.
* `TauCeti.NumberFieldArithmetic.restrictRestrictAlgEquivMapHom_comp_artinHomAway`: the Artin map
  of `L / K` restricts to the Artin map of `H / F` composed with the relative norm;
  `TauCeti.NumberFieldArithmetic.restrictRestrictAlgEquivMapHom_artinHomAway` is its pointwise
  form.
* `IntermediateField.artinHomAway_sup` gives the restriction formula for `H ⊔ K` over `K`
  together with abelianity, injectivity of restriction and unramifiedness outside the primes
  over `S`.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, Proposition 3.3, which treats the case
  `K ⊆ H`; the residue-degree argument given there is the one used here for the compositum.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField
open scoped NumberField nonZeroDivisors

namespace TauCeti.NumberFieldArithmetic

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
  have : (Q.under (𝓞 H)).LiesOver (w.under (𝓞 F)).asIdeal := by rw [under_asIdeal]; infer_instance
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
        (artinHomAway (L := L) (fun _ _ ↦ (hab _ _).of_map hinj) T
          (isUnramifiedAway_of_injective_restrictRestrictAlgEquivMapHom hinj hur hST)) =
      (artinHomAway (L := H) hab S hur).comp (idealsAwayRelNorm F hST) := by
  refine idealsAway_hom_ext fun I w hw hI ↦ ?_
  have hv : w.under (𝓞 F) ∉ S := fun h ↦ hw (hST w h)
  -- A Frobenius `σ` of `L / K` at a prime `Q` over `w`, and a Frobenius `τ` of `H / F` at
  -- `Q ∩ 𝓞 H`, which lies over the prime `w ∩ 𝓞 F` outside `S`.
  obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 L)))
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q)
  have : (Q.under (𝓞 H)).LiesOver (w.under (𝓞 F)).asIdeal := by rw [under_asIdeal]; infer_instance
  have := hur _ hv (Q.under (𝓞 H))
  obtain ⟨τ, hτ⟩ := NumberField.exists_isArithFrobAt F (Q.under (𝓞 H))
    (Ideal.ne_bot_of_liesOver_of_ne_bot (w.under (𝓞 F)).ne_bot _)
  -- The norm of `w` is `(w ∩ 𝓞 F) ^ f`.
  obtain ⟨J, hJ, hN⟩ := exists_idealsAwayRelNorm_eq_pow F hST I hI
  have hQw : Q.under (𝓞 K) = w.asIdeal := (Ideal.over_def Q w.asIdeal).symm
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hN, map_pow,
    artinHomAway_apply_prime _ T _ I w hI Q σ hσ,
    artinHomAway_apply_prime hab S hur J _ hJ (Q.under (𝓞 H)) τ hτ,
    NumberField.restrictRestrictAlgEquivMapHom_eq_pow_inertiaDeg hσ hτ, hQw]

/-- **Change of base field for the Artin map, pointwise.** For a fractional ideal `𝔞` of `K` away
from `T`, `(artinHomAway T (L/K) 𝔞)|_H = artinHomAway S (H/F) (N_{K/F} 𝔞)`; see
`TauCeti.NumberFieldArithmetic.restrictRestrictAlgEquivMapHom_comp_artinHomAway`. -/
theorem restrictRestrictAlgEquivMapHom_artinHomAway (I : idealsAway K T) :
    restrictRestrictAlgEquivMapHom F H K L
        (artinHomAway (L := L) (fun _ _ ↦ (hab _ _).of_map hinj) T
          (isUnramifiedAway_of_injective_restrictRestrictAlgEquivMapHom hinj hur hST) I) =
      artinHomAway (L := H) hab S hur (idealsAwayRelNorm F hST I) :=
  DFunLike.congr_fun (restrictRestrictAlgEquivMapHom_comp_artinHomAway hinj hab hur hST) I

end TauCeti.NumberFieldArithmetic

namespace IntermediateField

open TauCeti TauCeti.NumberFieldArithmetic

/-- **Change of base field inside a common overfield.** Let `H / F` be a finite abelian
extension of number fields unramified outside a finite set `S` and `K / F` any finite extension.
Then `H ⊔ K` is abelian over `K`, restriction to `H` is injective, and every prime of `K` outside
the primes above `S` is unramified in `H ⊔ K`. On fractional ideals away from those primes,
restriction of the Artin map agrees with the Artin map of `H / F` after the relative norm. -/
theorem artinHomAway_sup {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    (H K : IntermediateField F Ω) [FiniteDimensional F H] [FiniteDimensional F K]
    [IsAbelianGalois F H] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hur : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      ∀ (Q : Ideal (𝓞 H)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 F) Q) :
    let +zeta L := H ⊔ K
    letI := (inclusion (le_sup_left : H ≤ L)).toAlgebra
    letI := (inclusion (le_sup_right : K ≤ L)).toAlgebra
    letI := NumberField.of_module_finite F H
    letI := NumberField.of_module_finite F K
    letI := NumberField.of_module_finite F L
    let +zeta T := (primesAbove_finite (𝓞 F) (𝓞 K) S.finite_toSet).toFinset
    ∃ _ : IsAbelianGalois K L,
      Function.Injective (restrictRestrictAlgEquivMapHom F H K L) ∧
      ∃ hL : ∀ w : HeightOneSpectrum (𝓞 K), w ∉ T →
          ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver w.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q,
        (restrictRestrictAlgEquivMapHom F H K L).comp
            (artinHomAway algEquiv_commute_of_isAbelianGalois T hL) =
          (artinHomAway algEquiv_commute_of_isAbelianGalois S hur).comp
            (idealsAwayRelNorm F (S := S) (T := T) (by simp [T])) := by
  let L := H ⊔ K
  let _ := (inclusion (le_sup_left : H ≤ L)).toAlgebra
  let _ := (inclusion (le_sup_right : K ≤ L)).toAlgebra
  have := NumberField.of_module_finite F H
  have := NumberField.of_module_finite F K
  have := NumberField.of_module_finite F L
  -- With the inclusion algebras, the two tower maps are the inclusions whose field ranges
  -- define `restrict`. The generation criterion takes the factors in the opposite order.
  have hgen : (IsScalarTower.toAlgHom F K L).fieldRange ⊔
      (IsScalarTower.toAlgHom F H L).fieldRange = ⊤ :=
    (sup_comm _ _).trans (restrict_sup_restrict_eq_top H K)
  have := IsGalois.tower_top_of_fieldRange_sup_fieldRange_eq_top hgen
  have hinj := restrictRestrictAlgEquivMapHom_injective_of_sup_eq_top hgen
  refine ⟨hinj.isAbelianGalois_of_restrictRestrictAlgEquivMapHom, hinj,
    isUnramifiedAway_of_injective_restrictRestrictAlgEquivMapHom hinj hur ?_,
    restrictRestrictAlgEquivMapHom_comp_artinHomAway hinj
      algEquiv_commute_of_isAbelianGalois hur ?_⟩ <;> simp

end IntermediateField
