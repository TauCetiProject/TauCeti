/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.ContinuousExistence
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.PadicEmbedding
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FinitePart
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.ArtinMap
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# The `p`-adic Galois character of an algebraic Hecke character

Let `K` be a number field, `χ` a Hecke character of `K` of algebraic infinity type `n`
(`χ.infinityType = n.toContinuous`, so that `χ_f(a) = ∏_τ τ(a) ^ (-n τ)` on `Kˣ` for the finite
part `χ_f` of `χ`), and `ι : ℂ →+* ℚ_pᵃˡᵍ` a ring homomorphism. The character of the finite ideles

`x ↦ ι (χ_f x) * ∏_τ (ι ∘ τ)_𝔸(x) ^ (n τ)`,

with `(ι ∘ τ)_𝔸` the extension of the `p`-adic embedding `ι ∘ τ` to the finite adeles, is continuous
(`χ_f` has open kernel) and trivial on `Kˣ`. By the existence theorem of global class field theory
it factors through the Artin map `Art_K` on finite ideles, which gives a continuous character
`r_χ : G_K → ℚ_pᵃˡᵍˣ` of the absolute Galois group: the `p`-adic Galois character attached to `χ`
(Weil; Serre, *Abelian ℓ-adic representations*, II–III).

At a Frobenius datum `(w, Q, s)` (so the residue field of `w` has prime order) where `χ` is
unramified and `n τ = 0` for every `τ` with `ι ∘ τ` inducing `w` (in particular when `w ∤ p`),
`r_χ(s)` is the value `ι (χ_w ϖ)` of `χ` at a uniformizer `ϖ` of `K_w`; in particular this holds
at most Frobenius data.

## Main definitions

* `TauCeti.GlobalNumberFields.HeckeCharacter.padicFinitePart χ n ι`: the character
  `x ↦ ι (χ_f x) * ∏_τ (ι ∘ τ)_𝔸(x) ^ (n τ)` of the finite ideles.
* `TauCeti.GlobalNumberFields.HeckeCharacter.galoisCharacter χ hn ι`: the `p`-adic Galois character
  `r_χ` of `χ`, for `hn : χ.infinityType = n.toContinuous`.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.galoisCharacter_apply_of_mk_eq`: the defining
  formula `r_χ(g) = ι (χ_f x) * ∏_τ (ι ∘ τ)_𝔸(x) ^ (n τ)` when `[g] = Art_K(x)`, and
  `TauCeti.GlobalNumberFields.HeckeCharacter.eq_galoisCharacter`: `r_χ` is the only continuous
  character with this property.
* `TauCeti.GlobalNumberFields.HeckeCharacter.coe_padicFinitePart_unitsOfAdicCompletion`: at the
  idele concentrated at a place `v`, the `p`-adic finite part is `ι ∘ χ_v` when `n τ = 0` for every
  `τ` with `ι ∘ τ` inducing `v`, in particular when `v ∤ p`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.coe_galoisCharacter_frob`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.coe_galoisCharacter_frob_of_notMem`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.eventually_coe_galoisCharacter_frob`: the values at
  the Frobenius elements of Frobenius data where `χ` is unramified and `n` vanishes at the
  embeddings inducing the place (in particular at places prime to `p`), and at most Frobenius
  data.
* `TauCeti.GlobalNumberFields.HeckeCharacter.galoisCharacter_mul`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.galoisCharacter_one`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.galoisCharacter_inv`: `χ ↦ r_χ` is multiplicative.

## Provenance

Adapted from `New.exists_avatar`, `New.AlgHeckeChar.avatar`, `New.AlgHeckeChar.continuous_avatar`,
`New.AlgHeckeChar.avatar_apply_of_artinMap_eq`, `New.AlgHeckeChar.avatar_localArtin`,
`New.AlgHeckeChar.avatar_frob` and `New.AlgHeckeChar.eventually_avatar_frob` in
`src/Lib/PadicHodge/Characters.lean` of https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (Apache 2.0, descended from https://github.com/lsernau/grh-lean, Copyright
2026 Anthropic, PBC). There the field is totally complex, the character is a pair `(θ, n)` of a
character of the finite ideles and its infinity type, and `θ ↦ r_θ` is one chosen homomorphism;
here `K` is any number field, `χ` is a Hecke character of Tau Ceti with a proof that its infinity
type is `n`, and the existence theorem is Tau Ceti's
`TauCeti.ClassFieldTheory.existsUnique_continuous_comp_finiteIdeleArtinMap_eq`.

## References

* A. Weil, *On a certain type of characters of the idèle-class group of an algebraic
  number-field* (1956).
* J.-P. Serre, *Abelian ℓ-adic representations and elliptic curves* (1968), Chapters II and III.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Filter
open TauCeti.ClassFieldTheory TauCeti.GaloisRep
open scoped WithZero

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

/-- The **`p`-adic finite part** of a Hecke character: the character
`x ↦ ι (χ_f x) * ∏_τ (ι ∘ τ)_𝔸(x) ^ (n τ)` of the finite ideles, for a Hecke character
`χ` of `K`, integers `n τ` at the complex embeddings `τ` of `K` and a ring homomorphism
`ι : ℂ →+* ℚ_pᵃˡᵍ`. Here `χ_f` is the finite part of `χ` and `(ι ∘ τ)_𝔸` the extension of the
`p`-adic embedding `ι ∘ τ` to the finite adeles, which reads the component at the prime induced by
`ι ∘ τ`. -/
noncomputable def padicFinitePart (χ : HeckeCharacter K) (n : AlgebraicInfinityType K)
    (ι : ℂ →+* PadicAlgCl p) : (FiniteAdeleRing (𝓞 K) K)ˣ →ₜ* (PadicAlgCl p)ˣ where
  toMonoidHom := (Units.map ι.toMonoidHom).comp (χ.finitePart : _ →* ℂˣ) *
    ∏ τ : K →+* ℂ, Units.map ((ι.comp τ).finiteAdeleRingExtension p).toMonoidHom ^ n τ
  continuous_toFun := by
    refine Continuous.mul ?_ ?_
    · refine (MonoidHom.isLocallyConstant_of_isOpen_ker _ ?_).continuous
      refine Subgroup.isOpen_mono (fun x hx ↦ ?_) (isOpen_ker_finitePart χ)
      rw [MonoidHom.mem_ker] at hx ⊢
      rw [MonoidHom.comp_apply, hx, map_one]
    · refine (continuous_finsetProd Finset.univ fun τ _ ↦
        (((ι.comp τ).continuous_finiteAdeleRingExtension p).units_map _).zpow (n τ)).congr
        fun x ↦ ?_
      simp

/-- The value of the `p`-adic finite part of `χ` at a finite idele `x`. -/
@[simp]
theorem coe_padicFinitePart_apply (χ : HeckeCharacter K) (n : AlgebraicInfinityType K)
    (ι : ℂ →+* PadicAlgCl p) (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    (padicFinitePart χ n ι x : PadicAlgCl p) =
      ι (χ.finitePart x) * ∏ τ : K →+* ℂ,
        (ι.comp τ).finiteAdeleRingExtension p (x : FiniteAdeleRing (𝓞 K) K) ^ n τ := by
  simp [padicFinitePart]

/-- The `p`-adic finite part of `χ` with the infinity type `n` of `χ` is trivial on `Kˣ`. -/
theorem padicFinitePart_unitEmbedding (χ : HeckeCharacter K)
    {n : AlgebraicInfinityType K} (hn : χ.infinityType = n.toContinuous) (ι : ℂ →+* PadicAlgCl p)
    (a : Kˣ) : padicFinitePart χ n ι (unitEmbedding (𝓞 K) K a) = 1 := by
  refine Units.ext ?_
  rw [coe_padicFinitePart_apply, coe_finitePart_unitEmbedding_of_infinityType_eq χ hn,
    map_prod, Units.val_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun τ _ ↦ ?_
  have : ι (τ a) ≠ 0 := by simp
  simp [map_zpow₀, zpow_neg, this]

/-- The `p`-adic Galois character of `χ` on the abelianization `G_K^ab`: the continuous
character `μ` with `μ ∘ Art_K = padicFinitePart χ n ι`, which exists by the existence theorem
`TauCeti.ClassFieldTheory.existsUnique_continuous_comp_finiteIdeleArtinMap_eq`. It is
`TopologicalAbelianization.lift (galoisCharacter χ hn ι)`. -/
private noncomputable def abelianGaloisCharacter (χ : HeckeCharacter K)
    {n : AlgebraicInfinityType K} (hn : χ.infinityType = n.toContinuous) (ι : ℂ →+* PadicAlgCl p) :
    Field.absoluteGaloisGroupAbelianization K →ₜ* (PadicAlgCl p)ˣ :=
  let h := (existsUnique_continuous_comp_finiteIdeleArtinMap_eq
    (padicFinitePart χ n ι : (FiniteAdeleRing (𝓞 K) K)ˣ →* (PadicAlgCl p)ˣ)
    (padicFinitePart χ n ι).continuous
    (padicFinitePart_unitEmbedding χ hn ι)).exists
  ⟨h.choose, h.choose_spec.1⟩

/-- **The `p`-adic Galois character of an algebraic Hecke character.** For a Hecke character `χ`
of `K` of algebraic infinity type `n` and `ι : ℂ →+* ℚ_pᵃˡᵍ`, the continuous character
`r_χ : G_K → ℚ_pᵃˡᵍˣ` with `r_χ(g) = ι (χ_f x) * ∏_τ (ι ∘ τ)_𝔸(x) ^ (n τ)` whenever the class of
`g` in `G_K^ab` is the Artin symbol of the finite idele `x`
(`galoisCharacter_apply_of_mk_eq`). -/
noncomputable def galoisCharacter (χ : HeckeCharacter K) {n : AlgebraicInfinityType K}
    (hn : χ.infinityType = n.toContinuous) (ι : ℂ →+* PadicAlgCl p) :
    Field.absoluteGaloisGroup K →ₜ* (PadicAlgCl p)ˣ :=
  TopologicalAbelianization.lift.symm (abelianGaloisCharacter χ hn ι)

variable (χ : HeckeCharacter K) {n : AlgebraicInfinityType K}
  (hn : χ.infinityType = n.toContinuous) (ι : ℂ →+* PadicAlgCl p)

/-- The `p`-adic Galois character of `χ` at the Artin symbol of a finite idele. -/
@[simp]
theorem lift_galoisCharacter_finiteIdeleArtinMap (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    TopologicalAbelianization.lift (galoisCharacter χ hn ι) (finiteIdeleArtinMap K x) =
      padicFinitePart χ n ι x := by
  rw [galoisCharacter, Equiv.apply_symm_apply]
  exact DFunLike.congr_fun (existsUnique_continuous_comp_finiteIdeleArtinMap_eq
    (padicFinitePart χ n ι : (FiniteAdeleRing (𝓞 K) K)ˣ →* (PadicAlgCl p)ˣ)
    (padicFinitePart χ n ι).continuous
    (padicFinitePart_unitEmbedding χ hn ι)).exists.choose_spec.2 x

/-- **The defining formula.** If the class of `g` in `G_K^ab` is the Artin symbol of the finite
idele `x`, then `r_χ(g) = ι (χ_f x) * ∏_τ (ι ∘ τ)_𝔸(x) ^ (n τ)`. -/
theorem galoisCharacter_apply_of_mk_eq {g : Field.absoluteGaloisGroup K}
    {x : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hg : (QuotientGroup.mk g : Field.absoluteGaloisGroupAbelianization K) =
      finiteIdeleArtinMap K x) :
    galoisCharacter χ hn ι g = padicFinitePart χ n ι x := by
  rw [← lift_galoisCharacter_finiteIdeleArtinMap, ← hg]
  exact (TopologicalAbelianization.lift_mk _ g).symm

/-- **Uniqueness.** A continuous character `ψ : G_K → ℚ_pᵃˡᵍˣ` that satisfies the defining
formula of `galoisCharacter χ hn ι` at every pair `(g, x)` with `[g] = Art_K(x)` is
`galoisCharacter χ hn ι`. -/
theorem eq_galoisCharacter {ψ : Field.absoluteGaloisGroup K →ₜ* (PadicAlgCl p)ˣ}
    (h : ∀ g x, (QuotientGroup.mk g : Field.absoluteGaloisGroupAbelianization K) =
      finiteIdeleArtinMap K x → ψ g = padicFinitePart χ n ι x) :
    ψ = galoisCharacter χ hn ι := by
  ext g : 1
  obtain ⟨x, hx⟩ := surjective_finiteIdeleArtinMap K (QuotientGroup.mk g)
  rw [h g x hx.symm, galoisCharacter_apply_of_mk_eq χ hn ι hx.symm]

/-- At the finite idele concentrated at a place `v`, the `p`-adic finite part of `χ` is
`ι ∘ χ_v`, provided `n τ = 0` for every `τ` such that `ι ∘ τ` induces `v`. -/
theorem coe_padicFinitePart_unitsOfAdicCompletion {v : HeightOneSpectrum (𝓞 K)}
    (n : AlgebraicInfinityType K)
    (hv : ∀ τ : K →+* ℂ, (ι.comp τ).padicPrime p = v → n τ = 0) (u : (v.adicCompletion K)ˣ) :
    (padicFinitePart χ n ι (unitsOfAdicCompletion K v u) : PadicAlgCl p) =
      ι (χ.finiteComponent v u) := by
  rw [coe_padicFinitePart_apply, finitePart_unitsOfAdicCompletion,
    Finset.prod_eq_one, mul_one]
  intro τ _
  by_cases hτ : (ι.comp τ).padicPrime p = v
  · rw [hv τ hτ, zpow_zero]
  · rw [RingHom.finiteAdeleRingExtension_apply, coe_unitsOfAdicCompletion_apply,
      ofAdicCompletion_apply_of_ne K hτ, map_one, one_zpow]

/-- At a place `v` not above `p`, the `p`-adic finite part of `χ` at the idele concentrated at
`v` is `ι ∘ χ_v`. -/
theorem coe_padicFinitePart_unitsOfAdicCompletion_of_notMem {v : HeightOneSpectrum (𝓞 K)}
    (n : AlgebraicInfinityType K) (hv : (p : 𝓞 K) ∉ v.asIdeal) (u : (v.adicCompletion K)ˣ) :
    (padicFinitePart χ n ι (unitsOfAdicCompletion K v u) : PadicAlgCl p) =
      ι (χ.finiteComponent v u) :=
  coe_padicFinitePart_unitsOfAdicCompletion χ ι (v := v) n (fun τ hτ ↦
    (hv (by rw [← hτ]; exact RingHom.natCast_p_mem_padicPrime _ p)).elim) u

/-- **Frobenius values.** At a Frobenius datum `(w, Q, s)` where `χ` is unramified and `n τ = 0`
for every `τ` such that `ι ∘ τ` induces `w`, `r_χ(s) = ι (χ_w ϖ)` for every uniformizer `ϖ` of
`K_w`. -/
theorem coe_galoisCharacter_frob {y : FrobeniusDatum K}
    (hv : ∀ τ : K →+* ℂ, (ι.comp τ).padicPrime p = y.place → n τ = 0)
    (hχ : χ.conductorExponent y.place = 0) {ϖ : (y.place.adicCompletion K)ˣ}
    (hϖ : Valued.v (ϖ : y.place.adicCompletion K) = WithZero.exp (-1)) :
    (galoisCharacter χ hn ι y.frob : PadicAlgCl p) = ι (χ.finiteComponent y.place ϖ) := by
  obtain ⟨π, hπ, hπy⟩ := y.exists_finiteIdeleArtinMap_eq
  rw [galoisCharacter_apply_of_mk_eq χ hn ι hπy.symm,
    coe_padicFinitePart_unitsOfAdicCompletion χ ι n hv,
    χ.finiteComponent_eq_of_valued_eq hχ (hπ.trans hϖ.symm)]

/-- **Frobenius values away from `p`.** At a Frobenius datum `(w, Q, s)` with `w ∤ p` and `χ`
unramified at `w`, `r_χ(s) = ι (χ_w ϖ)` for every uniformizer `ϖ` of `K_w`. -/
theorem coe_galoisCharacter_frob_of_notMem {y : FrobeniusDatum K}
    (hp : (p : 𝓞 K) ∉ y.place.asIdeal) (hχ : χ.conductorExponent y.place = 0)
    {ϖ : (y.place.adicCompletion K)ˣ}
    (hϖ : Valued.v (ϖ : y.place.adicCompletion K) = WithZero.exp (-1)) :
    (galoisCharacter χ hn ι y.frob : PadicAlgCl p) = ι (χ.finiteComponent y.place ϖ) :=
  coe_galoisCharacter_frob χ hn ι (fun τ hτ ↦
    (hp (by rw [← hτ]; exact RingHom.natCast_p_mem_padicPrime _ p)).elim) hχ hϖ

/-- **Frobenius values at most Frobenii.** For any choice `ϖ` of uniformizers, `r_χ(s)` is
`ι (χ_w (ϖ w))` at most Frobenius data `(w, Q, s)`. -/
theorem eventually_coe_galoisCharacter_frob
    (ϖ : ∀ w : HeightOneSpectrum (𝓞 K), (w.adicCompletion K)ˣ)
    (hϖ : ∀ w, Valued.v (ϖ w : w.adicCompletion K) = WithZero.exp (-1)) :
    ∀ᶠ y : FrobeniusDatum K in mostFrobenii K,
      (galoisCharacter χ hn ι y.frob : PadicAlgCl p) =
        ι (χ.finiteComponent y.place (ϖ y.place)) := by
  have h : ∀ᶠ w : HeightOneSpectrum (𝓞 K) in cofinite,
      χ.conductorExponent w = 0 ∧ (p : 𝓞 K) ∉ w.asIdeal :=
    χ.eventually_conductorExponent_eq_zero.and ?_
  · filter_upwards [eventually_mostFrobenii h] with y hy
    exact coe_galoisCharacter_frob_of_notMem χ hn ι hy.2 hy.1 (hϖ y.place)
  · exact Filter.eventually_cofinite.mpr ((finite_setOf_mem_asIdeal
      (by simpa using (Fact.out : p.Prime).ne_zero)).subset
      fun w hw ↦ not_not.mp hw)

/-- The `p`-adic finite part of a product is the product of the `p`-adic finite parts. -/
@[simp]
theorem padicFinitePart_mul (χ χ' : HeckeCharacter K) (n n' : AlgebraicInfinityType K) :
    padicFinitePart (χ * χ') (n + n') ι = padicFinitePart χ n ι * padicFinitePart χ' n' ι := by
  refine ContinuousMonoidHom.ext fun x ↦ Units.ext ?_
  have hne (τ : K →+* ℂ) :
      (ι.comp τ).finiteAdeleRingExtension p (x : FiniteAdeleRing (𝓞 K) K) ≠ 0 :=
    (Units.map ((ι.comp τ).finiteAdeleRingExtension p).toMonoidHom x).ne_zero
  simp only [_root_.mul_apply, Units.val_mul, coe_padicFinitePart_apply, map_mul, Pi.add_apply,
    zpow_add₀ (hne _), Finset.prod_mul_distrib]
  ring

/-- **`χ ↦ r_χ` is multiplicative.** -/
theorem galoisCharacter_mul {χ χ' : HeckeCharacter K} {n n' : AlgebraicInfinityType K}
    (hn : χ.infinityType = n.toContinuous) (hn' : χ'.infinityType = n'.toContinuous)
    (hnn' : (χ * χ').infinityType = (n + n').toContinuous) :
    galoisCharacter (χ * χ') hnn' ι = galoisCharacter χ hn ι * galoisCharacter χ' hn' ι := by
  ext g : 1
  obtain ⟨x, hx⟩ := surjective_finiteIdeleArtinMap K (QuotientGroup.mk g)
  rw [_root_.mul_apply, galoisCharacter_apply_of_mk_eq _ _ ι hx.symm,
    galoisCharacter_apply_of_mk_eq _ _ ι hx.symm, galoisCharacter_apply_of_mk_eq _ _ ι hx.symm,
    padicFinitePart_mul, _root_.mul_apply]

/-- The `p`-adic Galois character of the trivial Hecke character is trivial. -/
@[simp]
theorem galoisCharacter_one
    (h : (1 : HeckeCharacter K).infinityType = (0 : AlgebraicInfinityType K).toContinuous) :
    galoisCharacter 1 h ι = 1 := by
  ext g : 1
  obtain ⟨x, hx⟩ := surjective_finiteIdeleArtinMap K (QuotientGroup.mk g)
  rw [galoisCharacter_apply_of_mk_eq _ _ ι hx.symm]
  refine Units.ext ?_
  simp

/-- The `p`-adic Galois character of `χ⁻¹` is the inverse of that of `χ`. -/
theorem galoisCharacter_inv (hn' : χ⁻¹.infinityType = (-n).toContinuous) :
    galoisCharacter χ⁻¹ hn' ι = (galoisCharacter χ hn ι)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h : (χ⁻¹ * χ).infinityType = (-n + n).toContinuous := by
    rw [infinityType_mul, hn, hn', map_add]
  rw [← galoisCharacter_mul ι hn' hn h]
  have key (ψ : HeckeCharacter K) (m : AlgebraicInfinityType K)
      (hm : ψ.infinityType = m.toContinuous) (hψ : ψ = 1) (hm0 : m = 0) :
      galoisCharacter ψ hm ι = 1 := by
    subst hψ hm0
    exact galoisCharacter_one ι hm
  exact key _ _ h (inv_mul_cancel χ) (neg_add_cancel n)

end TauCeti.GlobalNumberFields.HeckeCharacter
