/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Subsemiring
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.NumberTheory.NumberField.CMType.InfinitePlace
public import TauCeti.NumberTheory.NumberField.CMField.ConjCompletion
public import TauCeti.NumberTheory.NumberField.CMField.FractionalIdeal
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
import TauCeti.Data.Matrix.Basic
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal

/-!
# Complex conjugation as a star structure on the adeles of a CM field

Let `E` be a CM field. Its complex conjugation `x ↦ conj x` is Mathlib's star structure on `E`
(`NumberField.IsCMField.starRing`, with `NumberField.IsCMField.star_eq_complexConj`). Transported
to the finite adeles `𝔸_f` and to the infinite adeles `E_∞ = ∏_w E_w` of `E`, it gives star
structures on these rings (`NumberField.IsCMField.finiteAdeleConj`,
`NumberField.IsCMField.infiniteAdeleConj`), semilinear over `E`: `conj (r • a) = conj r • conj a`
for `r ∈ E`; `star` is the `simp` normal form of both conjugations
(`NumberField.IsCMField.finiteAdeleConj_apply`, `NumberField.IsCMField.infiniteAdeleConj_apply`),
also on the diagonal copy of `E`, where `simp` rewrites the image of `complexConj E x` to
`star (algebraMap E _ x)` (`IsDedekindDomain.FiniteAdeleRing.algebraMap_complexConj`,
`NumberField.InfiniteAdeleRing.algebraMap_complexConj`).
Conjugation preserves the integral finite adeles `Ô`, which form a star subsemiring and inherit the
star structure. With them, the matrix groups of hermitian forms over the adeles, such as
`{g ∈ GL_n(𝔸_f) : g* g = 1}`, are the groups `Matrix.unitaryGroupOf A` of Tau Ceti's general
theory of unitary groups over a ring with involution.

Place by place, the two star structures behave differently.

* Conjugation permutes the finite places: the conjugate `conj w` of a finite place `w`
  (`IsDedekindDomain.HeightOneSpectrum.conjPlace`) is the unique finite place with
  `|conj x|_{conj w} = |x|_w` for `x ∈ E`. The component of `conj a` at `conj w` is the image of
  `a_w` under the isomorphism `E_w ≃ E_{conj w}` extending the conjugation of `E`
  (`IsDedekindDomain.FiniteAdeleRing.star_apply_conjPlace`). When `conj w ≠ w`, that is when the
  place of `E⁺` below `w` splits in `E`, conjugation exchanges the two completions `E_w` and
  `E_{conj w}` rather than acting within one of them.
* An infinite place `w` of a CM field is its own conjugate, and the component of `conj a` at `w`
  is the complex conjugate of that of `a` once `E_w` is identified with `ℂ` through the embedding
  attached to `w` (`NumberField.InfiniteAdeleRing.extensionEmbedding_star_apply`). As
  conjugation of `ℂ` commutes with conjugation, the same holds for the other identification of
  `E_w` with `ℂ`, through the conjugate embedding.

The finite adeles are only defined here for number fields, but the star structure on the
infinite adeles only needs `E` to be an algebraic CM field.

## Main declarations

* `NumberField.IsCMField.finiteAdeleConj`, `NumberField.IsCMField.infiniteAdeleConj`: complex
  conjugation on the finite and on the infinite adeles.
* `NumberField.IsCMField.instStarRingFiniteAdeleRing`,
  `NumberField.IsCMField.instStarRingInfiniteAdeleRing`: the star structures, with
  `ContinuousStar` and `StarModule E` instances, and
  `NumberField.IsCMField.instStarRingIntegralAdeles` on the integral finite adeles, which
  conjugation preserves (`NumberField.IsCMField.star_mem_integralAdeles_iff`, and coordinatewise
  `NumberField.IsCMField.forall_star_apply_mem_integralAdeles_iff`).
* `NumberField.IsCMField.star_algebraMap_integralAdeles`: conjugation on `Ô` extends complex
  conjugation of the ring of integers `𝓞 E`.
* `IsDedekindDomain.FiniteAdeleRing.finiteAdeleConj_finiteAdeleConj`,
  `NumberField.InfiniteAdeleRing.infiniteAdeleConj_infiniteAdeleConj`: the conjugations are
  involutions.
* `IsDedekindDomain.FiniteAdeleRing.algebraMap_inv_two_add_star_algebraMap_inv_two`: the finite
  adele `1/2` satisfies `1/2 + conj (1/2) = 1`.
* `IsDedekindDomain.FiniteAdeleRing.star_apply_conjPlace`: the components of the conjugate of a
  finite adele.
* `IsDedekindDomain.FiniteAdeleRing.valued_star_apply`: the component of `conj a` at `w` has the
  valuation of the component of `a` at `conj w`, and `IsDedekindDomain.FiniteAdeleRing.adicOrd_star`
  is the corresponding statement for the orders of a finite idele.
* `TauCeti.NumberField.IsCMField.exists_toFractionalIdeal_mul_star_eq`: a conjugation-invariant
  invertible fractional ideal with even orders at the places fixed by conjugation is the fractional
  ideal of `β conj β` for a finite idele `β`.
* `IsDedekindDomain.FiniteAdeleRing.star_mem_sIntegralAdeles_iff`: `conj a` is integral outside `S`
  exactly when `a` is integral outside the set of conjugates of the places of `S`.
* `IsDedekindDomain.FiniteAdeleRing.star_unit_eq_map`: conjugation on finite ideles is
  `Units.map` of the finite adele equivalence induced by `complexConj`.
* `IsDedekindDomain.FiniteAdeleRing.star_mem_toFractionalIdeal_iff`: conjugation transports
  membership in the fractional ideal of a finite idele, and
  `IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal_star`: the fractional ideal of `conj a` is
  the conjugate of that of `a`.
* `IsDedekindDomain.FiniteAdeleRing.unitsProj_star_eq_one_iff`: the corresponding criterion
  for a conjugate finite idele to have component `1` at a place, via `coe_unitsProj_apply`.
* `IsDedekindDomain.FiniteAdeleRing.star_unitsOfAdicCompletion_eq`: the conjugate of the finite
  idele concentrated at `v` with component `x` is concentrated at `conj v`, with component the
  transport of `x` along complex conjugation.
* `IsDedekindDomain.FiniteAdeleRing.unitsProj_unitsOfAdicCompletion_div_star_of_ne`,
  `IsDedekindDomain.FiniteAdeleRing.unitsOfAdicCompletion_div_star_mem_sIntegralUnits`,
  `IsDedekindDomain.FiniteAdeleRing.unitsOfAdicCompletion_div_star_mem_integralUnits`: for
  `x ∈ E_vˣ` embedded as the finite idele `ι_v(x)` concentrated at `v`, the norm-one idele
  `ι_v(x) / star ι_v(x)` has component `1` away from `v` and `conj v`, and is an integral unit
  when `x` is a unit.
* `IsDedekindDomain.finiteAdeleExtension_star`: extension of finite adeles commutes with star.
* `IsDedekindDomain.star_finiteAdeleExtension_rat`: star fixes the image of the finite adeles of
  `ℚ`.
* `RingEquiv.finiteAdeleEquiv_star`: transport of finite adeles along an
  isomorphism of CM fields commutes with conjugation.
* `IsDedekindDomain.FiniteAdeleRing.star_indicatorOne`: the conjugate of the indicator of a set
  of finite places is the indicator of the set of their conjugates, so the indicator of a set
  stable under conjugation is self-adjoint.
* `NumberField.InfiniteAdeleRing.extensionEmbedding_star_apply`: the components of the conjugate
  of an infinite adele, and `TauCeti.infiniteAdeleToComplex_star`,
  `Matrix.map_star_infiniteAdeleToComplex`: read in `ℂ` at an infinite place
  (`TauCeti.infiniteAdeleToComplex`), conjugation of infinite adeles and of matrices over them is
  complex conjugation, and `TauCeti.star_infiniteAdeleOfReals`: infinite adeles with real
  components are self-adjoint.
* `TauCeti.CMType.completionEmbedding_star_apply`,
  `TauCeti.CMType.infiniteAdeleToComplex_algebraMap`, `TauCeti.CMType.infiniteAdeleToComplex_star`,
  `TauCeti.CMType.infiniteAdeleHomeomorphPi`, `TauCeti.CMType.infiniteAdeleRingEquivPi`,
  `TauCeti.CMType.ext_map_infiniteAdeleToComplex`: read
  in `ℂ` through the embedding `Φ_w` of a CM type `Φ` above `w`
  (`TauCeti.CMType.infiniteAdeleToComplex`), conjugation of infinite adeles and matrices over them
  is complex conjugation, and these components identify `E_∞` with `∏_w ℂ`, as a homeomorphism and
  as a ring isomorphism. Hence the values
  `(Φ_w(x))_w` of `x ∈ E` are dense in `∏_w ℂ` (`TauCeti.CMType.denseRange_embedding`).
* `NumberField.InfiniteAdeleRing.norm_apply_le_one_of_star_dotProduct_self_eq_one`: the entries
  of a vector `u` over the infinite adeles with `u* u = 1` have norm at most one at every place.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.

## Attribution

That complex conjugation preserves `Ô` (`NumberField.IsCMField.star_mem_integralAdeles_iff`) is
`New.star_mem_Ô` in `src/Lib/Adelic/Adeles/Basic.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
`TauCeti.NumberField.IsCMField.exists_toFractionalIdeal_mul_star_eq` is adapted from the private
`exists_idele_val_mul_star_eq_inv` in `src/Lib/ClassField/Grunwald.lean` of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
`bc0e48a9c6`, Apache 2.0), which descends from grh-lean.
`TauCeti.star_infiniteAdeleOfReals` is a step of
`integral_gaussian_fourierCoeff_eq_mul_normDensity` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of the same repository at that commit.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing ComplexConjugate

/-! ### The finite adeles -/

namespace NumberField.IsCMField

section FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

variable (E) in
/-- Complex conjugation on the finite adeles of a CM field: the transport of finite adeles along
`complexConj E`, which sends the component at a finite place `w` to the component at `conj w`. -/
def finiteAdeleConj : 𝔸ᶠ[E] ≃+* 𝔸ᶠ[E] :=
  finiteAdeleEquiv E E (complexConj E).toRingEquiv

theorem finiteAdeleConj_def :
    finiteAdeleConj E = finiteAdeleEquiv E E (complexConj E).toRingEquiv :=
  (rfl)

/-- Complex conjugation on the finite adeles extends that of `E`. -/
theorem finiteAdeleConj_algebraMap (x : E) :
    finiteAdeleConj E (algebraMap E 𝔸ᶠ[E] x) = algebraMap E 𝔸ᶠ[E] (complexConj E x) :=
  finiteAdeleEquiv_algebraMap E E _ x

end FiniteAdeleRing

end NumberField.IsCMField

/-- Complex conjugation on the finite adeles of a CM field is an involution. -/
theorem IsDedekindDomain.FiniteAdeleRing.finiteAdeleConj_finiteAdeleConj {E : Type*} [Field E]
    [NumberField E] [IsCMField E] (a : 𝔸ᶠ[E]) : finiteAdeleConj E (finiteAdeleConj E a) = a := by
  rw [finiteAdeleConj_def, ← RingEquiv.trans_apply, finiteAdeleEquiv_trans,
    complexConj_trans_complexConj, finiteAdeleEquiv_refl, RingEquiv.refl_apply]

namespace NumberField.IsCMField

section FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- Complex conjugation `finiteAdeleConj` is a star structure on the finite adeles of a CM field. -/
instance instStarRingFiniteAdeleRing : StarRing 𝔸ᶠ[E] where
  star := finiteAdeleConj E
  star_involutive := FiniteAdeleRing.finiteAdeleConj_finiteAdeleConj
  star_mul a b := by rw [map_mul, mul_comm]
  star_add := map_add _

variable (E) in
/-- The star structure on the finite adeles is complex conjugation `finiteAdeleConj`. -/
theorem coe_finiteAdeleConj : ⇑(finiteAdeleConj E) = star :=
  (rfl)

/-- Complex conjugation on the finite adeles is the star structure: `star` is the `simp` normal
form. -/
@[simp]
theorem finiteAdeleConj_apply (a : 𝔸ᶠ[E]) : finiteAdeleConj E a = star a :=
  (rfl)

/-- Conjugation preserves the integral finite adeles. It takes priority over the place-by-place
unfolding `IsDedekindDomain.FiniteAdeleRing.mem_integralAdeles` as a `simp` lemma. -/
@[simp high]
theorem star_mem_integralAdeles_iff {a : 𝔸ᶠ[E]} :
    star a ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E ↔
      a ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  rw [← coe_finiteAdeleConj, finiteAdeleConj_def]
  exact finiteAdeleEquiv_mem_integralAdeles_iff _

/-- Complex conjugation preserves the image of the integral finite adeles in the scalar module. -/
theorem star_algebraMap_integralAdeles_mem_one (r : FiniteAdeleRing.integralAdeles (𝓞 E) E) :
    star (algebraMap (FiniteAdeleRing.integralAdeles (𝓞 E) E) 𝔸ᶠ[E] r) ∈
      (1 : Submodule (FiniteAdeleRing.integralAdeles (𝓞 E) E) 𝔸ᶠ[E]) :=
  Submodule.mem_one.mpr ⟨⟨_, star_mem_integralAdeles_iff.mpr r.property⟩, rfl⟩

/-- If `q` clears a finite idele `u` and `a` clears its inverse, then `a * q` clears
`star u / u`. -/
theorem _root_.Units.natCast_mul_star_div_mem_integralAdeles (u : 𝔸ᶠ[E]ˣ) {a q : ℕ}
    (hq : (q : 𝔸ᶠ[E]) * (u : 𝔸ᶠ[E]) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    (ha : (a : 𝔸ᶠ[E]) * (↑u⁻¹ : 𝔸ᶠ[E]) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) :
    (a : 𝔸ᶠ[E]) * q * (↑(star u / u) : 𝔸ᶠ[E]) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  simpa only [star_mul', star_natCast, div_eq_mul_inv, Units.val_mul, Units.coe_star,
    mul_assoc, mul_comm, mul_left_comm] using mul_mem ha (star_mem_integralAdeles_iff.mpr hq)

/-- Conjugation preserves the vectors all of whose coordinates are integral finite adeles. -/
theorem forall_star_apply_mem_integralAdeles_iff {n : Type*} {v : n → 𝔸ᶠ[E]} :
    (∀ i, star v i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) ↔
      ∀ i, v i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  simp only [Pi.star_apply, star_mem_integralAdeles_iff]

/-- The integral finite adeles `Ô` of a CM field inherit the star structure of the finite adeles:
complex conjugation preserves `Ô` (`star_mem_integralAdeles_iff`), so `Ô` is a star subsemiring of
the finite adeles, and this is the star structure `StarSubsemiring.starRing` of that star
subsemiring. -/
instance instStarRingIntegralAdeles : StarRing (FiniteAdeleRing.integralAdeles (𝓞 E) E) :=
  inferInstanceAs <| StarRing
    ({ (FiniteAdeleRing.integralAdeles (𝓞 E) E).toSubsemiring with
        star_mem' := star_mem_integralAdeles_iff.2 } : StarSubsemiring 𝔸ᶠ[E])

/-- The inclusion of the integral finite adeles in the finite adeles commutes with conjugation. -/
@[simp, norm_cast]
theorem coe_star_integralAdeles (a : FiniteAdeleRing.integralAdeles (𝓞 E) E) :
    ((star a : FiniteAdeleRing.integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) = star (a : 𝔸ᶠ[E]) :=
  (rfl)

instance : ContinuousStar 𝔸ᶠ[E] where
  continuous_star := by
    rw [← coe_finiteAdeleConj, finiteAdeleConj_def]
    exact continuous_finiteAdeleEquiv E E _

/-- Conjugation of finite adeles is semilinear over `E`: `star (r • a) = star r • star a` for
`r ∈ E` and a finite adele `a`. In particular the diagonal embedding of `E` commutes with
conjugation. -/
instance : StarModule E 𝔸ᶠ[E] :=
  ⟨fun r a ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, star_mul', ← coe_finiteAdeleConj,
      finiteAdeleConj_algebraMap, star_eq_complexConj]⟩

end FiniteAdeleRing

end NumberField.IsCMField

namespace IsDedekindDomain.FiniteAdeleRing

/-- On finite ideles of a CM field, `star` is the map on units induced by complex conjugation
on finite adeles. -/
theorem star_unit_eq_map {E : Type*} [Field E] [NumberField E] [IsCMField E] (a : 𝔸ᶠ[E]ˣ) :
    star a = Units.map (finiteAdeleEquiv E E (complexConj E).toRingEquiv).toMonoidHom a := by
  apply Units.ext
  rw [Units.coe_star, ← finiteAdeleConj_apply, finiteAdeleConj_def]
  let e := finiteAdeleEquiv E E (complexConj E).toRingEquiv
  have hmap : e.toMonoidHom = (e : 𝔸ᶠ[E] ≃* 𝔸ᶠ[E]).toMonoidHom := by
    simpa only [← RingEquiv.toRingHom_eq_coe] using e.toMonoidHom_commutes
  rw [Units.coe_map, hmap, MulEquiv.coe_toMonoidHom, RingEquiv.coe_toMulEquiv]

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The conjugate of a finite idele is everywhere integral exactly when the idele is. -/
theorem star_mem_integralUnits_iff {a : (𝔸ᶠ[E])ˣ} :
    star a ∈ integralUnits (𝓞 E) E ↔ a ∈ integralUnits (𝓞 E) E := by
  simp only [mem_integralUnits_iff_val_mem_and_inv_mem, Units.coe_star, Units.coe_star_inv,
    star_mem_integralAdeles_iff]

/-- Complex conjugation restricts to the subgroup of integral finite ideles. -/
instance instStarMulIntegralUnits : StarMul (integralUnits (𝓞 E) E) where
  star a := ⟨star a.val, star_mem_integralUnits_iff.mpr a.property⟩
  star_involutive a := Subtype.ext (star_star a.val)
  star_mul a b := Subtype.ext (star_mul a.val b.val)

/-- The inclusion of integral finite ideles commutes with conjugation. -/
@[simp, norm_cast]
theorem coe_star_integralUnits (a : integralUnits (𝓞 E) E) :
    ((star a : integralUnits (𝓞 E) E) : (𝔸ᶠ[E])ˣ) = star (a : (𝔸ᶠ[E])ˣ) := by
  rfl

open scoped nonZeroDivisors in
/-- Conjugating a field element and a finite idele preserves membership in the idele's fractional
ideal. -/
@[simp↓]
theorem star_mem_toFractionalIdeal_iff {a : 𝔸ᶠ[E]ˣ} {x : E} :
    star x ∈ (toFractionalIdeal (star a) : FractionalIdeal (𝓞 E)⁰ E) ↔
      x ∈ (toFractionalIdeal a : FractionalIdeal (𝓞 E)⁰ E) := by
  rw [← algebraMap_mem_finiteAdelicIdeal_iff, ← algebraMap_mem_finiteAdelicIdeal_iff,
    mem_finiteAdelicIdeal_iff (star a) rfl, mem_finiteAdelicIdeal_iff a rfl]
  simpa only [star_mul', ← algebraMap_star_comm, Units.coe_star_inv] using
    (star_mem_integralAdeles_iff (a := (↑a⁻¹ : 𝔸ᶠ[E]) * algebraMap E 𝔸ᶠ[E] x))

open scoped nonZeroDivisors in
/-- The fractional ideal of the conjugate of a finite idele is the conjugate of its fractional
ideal. -/
@[simp]
theorem toFractionalIdeal_star (a : 𝔸ᶠ[E]ˣ) :
    (toFractionalIdeal (star a) : FractionalIdeal (𝓞 E)⁰ E) =
      TauCeti.NumberField.IsCMField.conjugateFractionalIdeal E (toFractionalIdeal a) := by
  ext x
  have h := star_mem_toFractionalIdeal_iff (a := a) (x := complexConj E x)
  rwa [star_eq_complexConj, complexConj_apply_apply,
    ← TauCeti.NumberField.IsCMField.mem_conjugateFractionalIdeal_iff] at h

/-- **Conjugation of finite adeles at a place.** The component at the conjugate place `conj w` of
the conjugate of a finite adele `a` is the image of the component `a_w` under the isomorphism
`E_w ≃ E_{conj w}` extending the conjugation of `E`. -/
theorem star_apply_conjPlace (a : 𝔸ᶠ[E]) (w : HeightOneSpectrum (𝓞 E)) :
    (star a) w.conjPlace =
      HeightOneSpectrum.adicCompletionCongr w w.conjPlace (complexConj E).toRingEquiv
        (HeightOneSpectrum.valuation_conjPlace w) (a w) := by
  rw [← coe_finiteAdeleConj, finiteAdeleConj_def]
  exact finiteAdeleEquiv_apply_eq_adicCompletionCongr _ _ a

/-- **Conjugation of finite adeles at a place, for any presentation of the conjugate place.** If
`|conj x|_{w'} = |x|_w` for all `x ∈ E`, so that `w'` is the conjugate place `conj w`, the component
at `w'` of the conjugate of a finite adele `a` is the image of `a_w` under the isomorphism
`E_w ≃ E_{w'}` extending the conjugation of `E`. With `w = conj w'` this computes every component
of `star a`, and at a place `w` with `conj w = w` it reads `(star a)_w = conj (a_w)` for the
automorphism `t ↦ conj t` of `E_w`. -/
theorem star_apply_eq_adicCompletionCongr {w w' : HeightOneSpectrum (𝓞 E)}
    (hw : ∀ x, w'.valuation E ((complexConj E).toRingEquiv x) = w.valuation E x) (a : 𝔸ᶠ[E]) :
    (star a) w' =
      HeightOneSpectrum.adicCompletionCongr w w' (complexConj E).toRingEquiv hw (a w) := by
  obtain rfl := HeightOneSpectrum.eq_conjPlace_iff.2 hw
  exact star_apply_conjPlace a w

/-- The component at a finite place `w` of the conjugate of a finite adele `a` has the valuation
of the component of `a` at the conjugate place `conj w`. -/
@[simp]
theorem valued_star_apply (a : 𝔸ᶠ[E]) (w : HeightOneSpectrum (𝓞 E)) :
    Valued.v ((star a) w) = Valued.v (a w.conjPlace) := by
  have hw (x : E) : w.valuation E ((complexConj E).toRingEquiv x) =
      w.conjPlace.valuation E x :=
    HeightOneSpectrum.valuation_complexConj w x
  rw [star_apply_eq_adicCompletionCongr hw, HeightOneSpectrum.valued_adicCompletionCongr]

/-- The conjugate of a finite adele `a` is integral outside `S` exactly when `a` is integral outside
the conjugate set of places. -/
@[simp high]
theorem star_mem_sIntegralAdeles_iff {S : Set (HeightOneSpectrum (𝓞 E))} {a : 𝔸ᶠ[E]} :
    star a ∈ sIntegralAdeles (𝓞 E) E S ↔
      a ∈ sIntegralAdeles (𝓞 E) E (HeightOneSpectrum.conjPlace ⁻¹' S) := by
  simp only [mem_sIntegralAdeles, HeightOneSpectrum.mem_adicCompletionIntegers, valued_star_apply,
    Set.mem_preimage]
  have h_inv : Function.Involutive (HeightOneSpectrum.conjPlace (E := E)) :=
    HeightOneSpectrum.conjPlace_conjPlace
  refine .trans ?_ h_inv.surjective.forall.symm
  simp only [HeightOneSpectrum.conjPlace_conjPlace]

/-- The order at `w` of the conjugate of a finite idele of a CM field is its order at the
conjugate place `conj w`. -/
@[simp]
theorem adicOrd_star (a : 𝔸ᶠ[E]ˣ) (w : HeightOneSpectrum (𝓞 E)) :
    adicOrd (star a) w = adicOrd a w.conjPlace := by
  rw [adicOrd_def, adicOrd_def, Units.coe_star, valued_star_apply]

open scoped nonZeroDivisors in
/-- **Fractional ideals of the form `J (conj J)`.** In a CM field, an invertible fractional ideal
`I` with `conj I = I` whose orders at the places fixed by conjugation are even is the fractional
ideal of `β (conj β)` for some finite idele `β`. -/
theorem _root_.TauCeti.NumberField.IsCMField.exists_toFractionalIdeal_mul_star_eq
    {I : (FractionalIdeal (𝓞 E)⁰ E)ˣ}
    (hI : TauCeti.NumberField.IsCMField.conjugateFractionalIdeal E
      (I : FractionalIdeal (𝓞 E)⁰ E) = I)
    (heven : ∀ w : HeightOneSpectrum (𝓞 E), w.conjPlace = w →
      Even (FractionalIdeal.count E w (I : FractionalIdeal (𝓞 E)⁰ E))) :
    ∃ β : 𝔸ᶠ[E]ˣ, toFractionalIdeal (β * star β) = I := by
  classical
  obtain ⟨a, rfl⟩ := toFractionalIdeal_surjective I
  -- the orders of `a` are invariant under conjugation of the place
  have hconj (w : HeightOneSpectrum (𝓞 E)) : adicOrd a w.conjPlace = adicOrd a w := by
    rw [← adicOrd_star, ← count_coe_toFractionalIdeal, toFractionalIdeal_star, hI,
      count_coe_toFractionalIdeal]
  -- the orders of `β`: half the order of `a` at a fixed place, the order of `a` at the first place
  -- of each pair `{w, conj w}` for a well-ordering, and `0` at the second
  let n (w : HeightOneSpectrum (𝓞 E)) : ℤ :=
    if w.conjPlace = w then adicOrd a w / 2
    else if WellOrderingRel w w.conjPlace then adicOrd a w else 0
  have hn : n.support.Finite := by
    refine (Filter.eventually_cofinite.mp (eventually_adicOrd_eq_zero a)).subset fun w hw h0 ↦ hw ?_
    simp only [n, h0, Int.zero_ediv, ite_self]
  obtain ⟨β, hβ⟩ := exists_forall_adicOrd_eq (K := E) hn
  refine ⟨β, FractionalIdeal.units_ext_count fun w ↦ ?_⟩
  rw [count_coe_toFractionalIdeal, count_coe_toFractionalIdeal, adicOrd_mul, adicOrd_star, hβ,
    hβ]
  by_cases hw : w.conjPlace = w
  · obtain ⟨k, hk⟩ := heven w hw
    rw [count_coe_toFractionalIdeal] at hk
    simp only [n, hw, ↓reduceIte]
    omega
  · simp only [n, hw, HeightOneSpectrum.conjPlace_conjPlace, hconj, Ne.symm hw, ↓reduceIte]
    rcases trichotomous_of WellOrderingRel w w.conjPlace with hr | heq | hr
    · simp only [hr, asymm hr, ↓reduceIte, add_zero]
    · exact absurd heq.symm hw
    · simp only [hr, asymm hr, ↓reduceIte, zero_add]

/-- At a fixed place, the integral projection commutes with conjugation. -/
@[simp]
theorem integralProj_star (w : HeightOneSpectrum (𝓞 E)) (h : w.conjPlace = w) :
    letI := w.adicCompletionIntegersStarRing h
    ∀ a : integralAdeles (𝓞 E) E, integralProj E w (star a) = star (integralProj E w a) := by
  let _ := w.adicCompletionIntegersStarRing h
  intro a
  apply Subtype.ext
  simp only [coe_integralProj_apply, coe_star_integralAdeles,
    w.coe_star_adicCompletionIntegers h]
  exact star_apply_eq_adicCompletionCongr
    (HeightOneSpectrum.valuation_complexConj_of_conjPlace_eq h) _

/-- A conjugate finite idele has component `1` at a place if and only if the original
idele has component `1` at the conjugate place. -/
@[simp]
theorem unitsProj_star_eq_one_iff
    {v : HeightOneSpectrum (𝓞 E)} {a : (𝔸ᶠ[E])ˣ} :
    unitsProj E v (star a) = 1 ↔ unitsProj E v.conjPlace a = 1 := by
  have h (w : HeightOneSpectrum (𝓞 E)) :
      unitsProj E w.conjPlace (star a) = 1 ↔ unitsProj E w a = 1 := by
    simp only [← Units.val_eq_one, coe_unitsProj_apply, Units.coe_star, star_apply_conjPlace,
      RingEquiv.map_eq_one_iff]
  have hv := h v.conjPlace
  rw [HeightOneSpectrum.conjPlace_conjPlace] at hv
  exact hv

/-- The conjugate of the finite idele concentrated at `v` with component `x` is concentrated at
`conj v`, with component the transport of `x` along complex conjugation. -/
theorem star_unitsOfAdicCompletion_eq (v : HeightOneSpectrum (𝓞 E)) (x : (v.adicCompletion E)ˣ) :
    star (unitsOfAdicCompletion E v x) = unitsOfAdicCompletion E v.conjPlace
      (Units.map (HeightOneSpectrum.adicCompletionCongr v v.conjPlace (complexConj E).toRingEquiv
        (HeightOneSpectrum.valuation_conjPlace v)).toMonoidHom x) := by
  rw [star_unit_eq_map]
  exact unitsMap_finiteAdeleEquiv_unitsOfAdicCompletion _
    (HeightOneSpectrum.valuation_conjPlace v) x

/-- The finite idele `ι_v(x) / star ι_v(x)` has component `1` at every place other than `v` and
`conj v`. -/
@[simp]
theorem unitsProj_unitsOfAdicCompletion_div_star_of_ne {v w : HeightOneSpectrum (𝓞 E)}
    (hv : w ≠ v) (hc : w ≠ v.conjPlace) (x : (v.adicCompletion E)ˣ) :
    unitsProj E w (unitsOfAdicCompletion E v x / star (unitsOfAdicCompletion E v x)) = 1 := by
  have hc' : w.conjPlace ≠ v := fun h ↦ hc (by rw [← h, HeightOneSpectrum.conjPlace_conjPlace])
  rw [map_div, unitsProj_unitsOfAdicCompletion_of_ne hv,
    unitsProj_star_eq_one_iff.mpr (unitsProj_unitsOfAdicCompletion_of_ne hc' x), div_one]

/-- The finite idele `ι_v(x) / star ι_v(x)` is a unit off `{v, conj v}`. -/
theorem unitsOfAdicCompletion_div_star_mem_sIntegralUnits {v : HeightOneSpectrum (𝓞 E)}
    (x : (v.adicCompletion E)ˣ) :
    unitsOfAdicCompletion E v x / star (unitsOfAdicCompletion E v x) ∈
      sIntegralUnits (𝓞 E) E {v, v.conjPlace} := by
  refine mem_sIntegralUnits_iff.mpr fun w hw ↦ ?_
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
  rw [← coe_unitsProj_apply, unitsProj_unitsOfAdicCompletion_div_star_of_ne hw.1 hw.2,
    Units.val_one, map_one]

/-- If `x ∈ E_vˣ` is a unit of the valuation ring, the finite idele `ι_v(x) / star ι_v(x)` is an
everywhere-integral unit. -/
theorem unitsOfAdicCompletion_div_star_mem_integralUnits {v : HeightOneSpectrum (𝓞 E)}
    {x : (v.adicCompletion E)ˣ} (hx : Valued.v (x : v.adicCompletion E) = 1) :
    unitsOfAdicCompletion E v x / star (unitsOfAdicCompletion E v x) ∈ integralUnits (𝓞 E) E :=
  have h := unitsOfAdicCompletion_mem_integralUnits_iff.mpr hx
  div_mem h (star_mem_integralUnits_iff.mpr h)

/-- The diagonal embedding of a CM field in its finite adeles commutes with conjugation. As
`star_eq_complexConj` makes `complexConj E` the `simp` normal form of conjugation on `E` and
`finiteAdeleConj_apply` makes `star` the normal form on the finite adeles, this is the `simp`
lemma joining them. -/
@[simp]
theorem algebraMap_complexConj (x : E) :
    algebraMap E 𝔸ᶠ[E] (complexConj E x) = star (algebraMap E 𝔸ᶠ[E] x) := by
  rw [← finiteAdeleConj_apply, finiteAdeleConj_algebraMap]

/-- The finite adele `1/2` of a CM field has trace one: `1/2 + conj (1/2) = 1`. -/
theorem algebraMap_inv_two_add_star_algebraMap_inv_two :
    algebraMap E 𝔸ᶠ[E] 2⁻¹ + star (algebraMap E 𝔸ᶠ[E] 2⁻¹) = 1 := by
  have h : (2⁻¹ : E) + complexConj E 2⁻¹ = 1 := by rw [map_inv₀, map_ofNat]; norm_num
  rw [← algebraMap_complexConj, ← map_add, h, map_one]

/-- **Conjugating the indicator of a set of places.** The conjugate of the indicator of a set `S`
of finite places is the indicator of the set of places whose conjugate lies in `S`; in particular
the indicator of a set stable under conjugation is self-adjoint. This is the case of complex
conjugation of `TauCeti.GlobalNumberFields.finiteAdeleEquiv_indicatorOne`. -/
@[simp]
theorem star_indicatorOne (S : Set (HeightOneSpectrum (𝓞 E))) :
    star (indicatorOne (K := E) S) = indicatorOne (HeightOneSpectrum.conjPlace ⁻¹' S) := by
  -- The bijection of places induced by complex conjugation is `conjPlace`, an involution.
  rw [← finiteAdeleConj_apply, finiteAdeleConj_def, finiteAdeleEquiv_indicatorOne,
    HeightOneSpectrum.coe_equivOfRingEquiv_complexConj,
    Function.Involutive.image_eq_preimage_symm HeightOneSpectrum.conjPlace_conjPlace]

/-- `star` of the principal finite idele of `a` is the principal finite idele of `star a`. -/
@[simp]
theorem star_unitEmbedding (a : Eˣ) :
    star (unitEmbedding (𝓞 E) E a) = unitEmbedding (𝓞 E) E (star a) :=
  Units.ext (by simp [NumberField.IsCMField.star_eq_complexConj])

end IsDedekindDomain.FiniteAdeleRing

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- Conjugation on the integral finite adeles `Ô` extends complex conjugation of the ring of
integers `𝓞 E`. -/
@[simp]
theorem star_algebraMap_integralAdeles (y : 𝓞 E) :
    star (algebraMap (𝓞 E) (FiniteAdeleRing.integralAdeles (𝓞 E) E) y) =
      algebraMap (𝓞 E) (FiniteAdeleRing.integralAdeles (𝓞 E) E)
        (ringOfIntegersComplexConj E y) := by
  apply Subtype.ext
  rw [coe_star_integralAdeles, FiniteAdeleRing.coe_algebraMap_integralAdeles,
    FiniteAdeleRing.coe_algebraMap_integralAdeles, ← FiniteAdeleRing.algebraMap_complexConj]
  exact congrArg _ (coe_ringOfIntegersComplexConj (K := E) y).symm

end NumberField.IsCMField

namespace RingEquiv

variable {E E' : Type*} [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E']
  [IsCMField E']

/-- Transport of finite adeles along an isomorphism of CM fields commutes with complex conjugation:
the isomorphism intertwines the complex conjugations of the two fields
(`NumberField.IsCMField.complexConj_algebraMap`). -/
@[simp]
theorem finiteAdeleEquiv_star (e : E ≃+* E') (a : 𝔸ᶠ[E]) :
    finiteAdeleEquiv E E' e (star a) = star (finiteAdeleEquiv E E' e a) := by
  let : Algebra E E' := e.toRingHom.toAlgebra
  have h : (complexConj E).toRingEquiv.trans e = e.trans (complexConj E').toRingEquiv :=
    RingEquiv.ext fun x ↦ (complexConj_algebraMap E E' x).symm
  rw [← finiteAdeleConj_apply, ← finiteAdeleConj_apply, finiteAdeleConj_def, finiteAdeleConj_def,
    ← RingEquiv.trans_apply, ← RingEquiv.trans_apply, finiteAdeleEquiv_trans,
    finiteAdeleEquiv_trans, h]

end RingEquiv

namespace IsDedekindDomain

variable (E L : Type*) [Field E] [NumberField E] [IsCMField E] [Field L] [NumberField L]
  [IsCMField L] [Algebra E L]

/-- **The extension of finite adeles commutes with complex conjugation.** For an extension `L / E`
of CM fields, the extension map of finite adeles sends the conjugate of a finite adele of `E` to the
conjugate of its image. -/
@[simp]
theorem finiteAdeleExtension_star (a : 𝔸ᶠ[E]) :
    finiteAdeleExtension (𝓞 E) E (𝓞 L) L (star a) =
      star (finiteAdeleExtension (𝓞 E) E (𝓞 L) L a) := by
  -- `a ↦ star (ext (star a))` is a continuous ring homomorphism extending `E → L`.
  let f : 𝔸ᶠ[E] →+* 𝔸ᶠ[L] := (finiteAdeleConj L : 𝔸ᶠ[L] →+* 𝔸ᶠ[L]).comp
    ((finiteAdeleExtension (𝓞 E) E (𝓞 L) L).comp (finiteAdeleConj E : 𝔸ᶠ[E] →+* 𝔸ᶠ[E]))
  have hf : f = finiteAdeleExtension (𝓞 E) E (𝓞 L) L := by
    refine eq_finiteAdeleExtension_of_continuous _ _ _ _ ?_ fun x ↦ ?_
    · simp only [f, RingHom.coe_comp, RingHom.coe_coe, coe_finiteAdeleConj]
      fun_prop
    · -- On `E`, conjugation of `L` restricts to that of `E`.
      simp [f, ← FiniteAdeleRing.algebraMap_complexConj, complexConj_algebraMap]
  have h := congrArg star (RingHom.congr_fun hf a)
  simpa [f] using h

variable {E} in
/-- **Conjugation fixes the rational finite adeles**: the image in the finite adeles of a CM field
`E` of a finite adele of `ℚ`, such as a unit of `Ô_ℚ`, is fixed by complex conjugation, which is
the Galois action of `complexConj E` over `ℚ`. -/
@[simp]
theorem star_finiteAdeleExtension_rat (a : FiniteAdeleRing ℤ ℚ) :
    star (finiteAdeleExtension ℤ ℚ (𝓞 E) E a) = finiteAdeleExtension ℤ ℚ (𝓞 E) E a := by
  -- the Galois action fixes the finite adeles of `ℚ`, extended through `𝓞 ℚ`
  have h := finiteAdeleGaloisAction_finiteAdeleExtension ℚ E ((complexConj E).restrictScalars ℚ)
    (finiteAdeleExtension ℤ ℚ (𝓞 ℚ) ℚ a)
  rw [← RingHom.comp_apply (finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 E) E), finiteAdeleExtension_comp,
    finiteAdeleGaloisAction_apply] at h
  rwa [← finiteAdeleConj_apply, finiteAdeleConj_def]

end IsDedekindDomain

section Matrices

open IsDedekindDomain.FiniteAdeleRing
open scoped Matrix

/-- Projection of the conjugate transpose of a finite adelic matrix is transpose followed by
conjugation from the conjugate completion. -/
theorem Matrix.map_conjTranspose_proj {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {m n : Type*} (M : Matrix m n (FiniteAdeleRing (𝓞 E) E))
    {w w' : HeightOneSpectrum (𝓞 E)}
    (hw : ∀ x, w'.valuation E ((complexConj E).toRingEquiv x) = w.valuation E x) :
    Mᴴ.map (proj E w') =
      ((M.map (proj E w)).map
        (HeightOneSpectrum.adicCompletionCongr w w' _ hw))ᵀ :=
  Matrix.ext fun i j ↦ by
    simp only [proj_apply, Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      star_apply_eq_adicCompletionCongr hw]

/-- The components at a place `w'` of the conjugate transpose of a matrix over `Ô` are the
conjugates of the components of its transpose at the conjugate place `w` of `w'`. -/
theorem Matrix.map_conjTranspose_integralCompletionProj {E : Type*} [Field E] [NumberField E]
    [IsCMField E]
    {m n : Type*} (M : Matrix m n (integralAdeles (𝓞 E) E))
    {w w' : HeightOneSpectrum (𝓞 E)}
    (hw : ∀ x, w'.valuation E ((complexConj E).toRingEquiv x) = w.valuation E x) :
    Mᴴ.map (integralCompletionProj E w') =
      ((M.map (integralCompletionProj E w)).map
        (HeightOneSpectrum.adicCompletionCongr w w' _ hw))ᵀ :=
  by
    have hh := Matrix.map_conjTranspose_proj (M.map (integralAdeles (𝓞 E) E).val) hw
    apply Matrix.ext
    intro i j
    simpa only [Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      integralCompletionProj_apply, proj_apply, coe_star_integralAdeles,
      Subalgebra.val_apply] using
      congrFun (congrFun hh i) j


end Matrices

/-! ### The infinite adeles -/

namespace NumberField.IsCMField

section InfiniteAdeleRing

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]

variable (E) in
/-- Complex conjugation on the infinite adeles of a CM field: the transport of infinite adeles
along `complexConj E`. As conjugation fixes every infinite place of `E`, it acts on each completion
`E_w` separately, by the continuous extension of the conjugation of `E`. -/
def infiniteAdeleConj : InfiniteAdeleRing E ≃+* InfiniteAdeleRing E :=
  infiniteAdeleEquiv E E (complexConj E).toRingEquiv

variable (E) in
/-- Complex conjugation on the infinite adeles is the transport along `complexConj E`. -/
theorem infiniteAdeleConj_def :
    infiniteAdeleConj E = infiniteAdeleEquiv E E (complexConj E).toRingEquiv :=
  (rfl)

/-- Complex conjugation on the infinite adeles extends that of `E`. -/
theorem infiniteAdeleConj_algebraMap (x : E) :
    infiniteAdeleConj E (algebraMap E (InfiniteAdeleRing E) x) =
      algebraMap E (InfiniteAdeleRing E) (complexConj E x) :=
  infiniteAdeleEquiv_algebraMap E E _ x

end InfiniteAdeleRing

end NumberField.IsCMField

/-- Complex conjugation on the infinite adeles of an algebraic CM field is an involution. -/
theorem NumberField.InfiniteAdeleRing.infiniteAdeleConj_infiniteAdeleConj {E : Type*} [Field E]
    [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] (a : InfiniteAdeleRing E) :
    infiniteAdeleConj E (infiniteAdeleConj E a) = a := by
  rw [infiniteAdeleConj_def, ← RingEquiv.trans_apply, infiniteAdeleEquiv_trans,
    complexConj_trans_complexConj, infiniteAdeleEquiv_refl, RingEquiv.refl_apply]

namespace NumberField.IsCMField

section InfiniteAdeleRing

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]

/-- Complex conjugation `infiniteAdeleConj` is a star structure on the infinite adeles of a CM
field. -/
instance instStarRingInfiniteAdeleRing : StarRing (InfiniteAdeleRing E) where
  star := infiniteAdeleConj E
  star_involutive := InfiniteAdeleRing.infiniteAdeleConj_infiniteAdeleConj
  star_mul a b := by rw [map_mul, mul_comm]
  star_add := map_add _

variable (E) in
/-- The star structure on the infinite adeles is complex conjugation `infiniteAdeleConj`. -/
theorem coe_infiniteAdeleConj : ⇑(infiniteAdeleConj E) = star :=
  (rfl)

/-- Complex conjugation on the infinite adeles is the star structure: `star` is the `simp`
normal form. -/
@[simp]
theorem infiniteAdeleConj_apply (a : InfiniteAdeleRing E) : infiniteAdeleConj E a = star a :=
  (rfl)

instance : ContinuousStar (InfiniteAdeleRing E) where
  continuous_star := by
    rw [← coe_infiniteAdeleConj, infiniteAdeleConj_def]
    exact continuous_infiniteAdeleEquiv E E _

/-- Conjugation of infinite adeles is semilinear over `E`: `star (r • a) = star r • star a` for
`r ∈ E` and an infinite adele `a`. In particular the diagonal embedding of `E` commutes with
conjugation. -/
instance : StarModule E (InfiniteAdeleRing E) :=
  ⟨fun r a ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, star_mul', ← coe_infiniteAdeleConj,
      infiniteAdeleConj_algebraMap, star_eq_complexConj]⟩

end InfiniteAdeleRing

end NumberField.IsCMField

namespace NumberField.InfiniteAdeleRing

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]

/-- The diagonal embedding of a CM field in its infinite adeles commutes with conjugation. As
`star_eq_complexConj` makes `complexConj E` the `simp` normal form of conjugation on `E` and
`infiniteAdeleConj_apply` makes `star` the normal form on the infinite adeles, this is the `simp`
lemma joining them. -/
@[simp]
theorem algebraMap_complexConj (x : E) :
    algebraMap E (InfiniteAdeleRing E) (complexConj E x) =
      star (algebraMap E (InfiniteAdeleRing E) x) := by
  rw [← infiniteAdeleConj_apply, infiniteAdeleConj_algebraMap]

/-- The component at an infinite place `w` of the conjugate of an infinite adele only depends on
its component at `w`, as conjugation fixes `w`. -/
private theorem star_apply_eq_of_apply_eq {a b : InfiniteAdeleRing E} {w : InfinitePlace E}
    (h : a w = b w) : (star a) w = (star b) w := by
  rw [← coe_infiniteAdeleConj, infiniteAdeleConj_def, infiniteAdeleEquiv_apply,
    infiniteAdeleEquiv_apply]
  have key : ∀ u : InfinitePlace E, u = w → a u = b u := by rintro u rfl; exact h
  congr 1
  refine key _ (InfinitePlace.ext _ _ fun x ↦ ?_)
  rw [InfinitePlace.comap_apply]
  exact infinitePlace_complexConj E w x

/-- **Conjugation of infinite adeles at a place.** Read in `ℂ` through the embedding attached to
an infinite place `w`, the component at `w` of the conjugate of an infinite adele is the complex
conjugate of its component at `w`. -/
theorem extensionEmbedding_star_apply (a : InfiniteAdeleRing E) (w : InfinitePlace E) :
    InfinitePlace.Completion.extensionEmbedding w ((star a) w) =
      conj (InfinitePlace.Completion.extensionEmbedding w (a w)) := by
  classical
  have he : Continuous (InfinitePlace.Completion.extensionEmbedding w) :=
    (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous
  -- The infinite adele with component `z` at `w` and `0` elsewhere.
  let s : w.Completion → InfiniteAdeleRing E := fun z ↦ Function.update 0 w z
  have hs : Continuous s := continuous_const.update w continuous_id
  have hsw (z : w.Completion) : s z w = z := Function.update_self w z 0
  -- Both sides, as functions of the component `z` at `w`, are continuous on the completion
  -- `E_w` and agree on its dense subfield `E`.
  have key := AbsoluteValue.Completion.ext
    (f := fun z ↦ InfinitePlace.Completion.extensionEmbedding w ((star (s z)) w))
    (g := fun z ↦ conj (InfinitePlace.Completion.extensionEmbedding w z))
    (he.comp ((continuous_apply w).comp ((continuous_star (R := InfiniteAdeleRing E)).comp hs)))
    (Complex.continuous_conj.comp he) fun x ↦ by
      rw [star_apply_eq_of_apply_eq (b := algebraMap E (InfiniteAdeleRing E) (WithAbs.ofAbs x))
          (by rw [hsw, algebraMap_apply, WithAbs.toAbs_ofAbs]),
        ← algebraMap_star_comm, algebraMap_apply, star_eq_complexConj,
        InfinitePlace.Completion.extensionEmbedding_coe,
        InfinitePlace.Completion.extensionEmbedding_coe]
      exact complexEmbedding_complexConj E w.embedding _
  rw [star_apply_eq_of_apply_eq (hsw (a w)).symm]
  exact congr_fun key (a w)

/-- Read in `ℂ` at an infinite place, the conjugation of `E_∞` is complex conjugation. -/
theorem _root_.TauCeti.infiniteAdeleToComplex_star (w : InfinitePlace E) (a : InfiniteAdeleRing E) :
    TauCeti.infiniteAdeleToComplex E w (star a) = star (TauCeti.infiniteAdeleToComplex E w a) := by
  simpa only [TauCeti.infiniteAdeleToComplex_apply, starRingEnd_apply] using
    extensionEmbedding_star_apply a w

variable (E) in
/-- **Infinite adeles with real components are self-adjoint**: complex conjugation fixes them. -/
@[simp]
theorem _root_.TauCeti.star_infiniteAdeleOfReals (r : InfinitePlace E → ℝ) :
    star (TauCeti.infiniteAdeleOfReals E r) = TauCeti.infiniteAdeleOfReals E r := by
  refine TauCeti.eq_infiniteAdeleOfReals_iff.2 fun w ↦ ?_
  rw [TauCeti.infiniteAdeleToComplex_star, TauCeti.infiniteAdeleToComplex_infiniteAdeleOfReals,
    Complex.star_def, Complex.conj_ofReal]

variable (E) in
/-- **Real infinite adeles of a CM field are self-adjoint**: complex conjugation fixes them. -/
@[simp]
theorem _root_.TauCeti.star_infiniteAdeleOfReal (a : ℝ) :
    star (TauCeti.infiniteAdeleOfReal E a) = TauCeti.infiniteAdeleOfReal E a := by
  rw [TauCeti.infiniteAdeleOfReal_eq_infiniteAdeleOfReals, TauCeti.star_infiniteAdeleOfReals]

/-- Read in `ℂ` at an infinite place, the star (conjugate transpose) of a square matrix over `E_∞`
is the star of its image. -/
@[simp]
theorem _root_.Matrix.map_star_infiniteAdeleToComplex {n : Type*}
    (M : Matrix n n (InfiniteAdeleRing E)) (w : InfinitePlace E) :
    (star M).map (TauCeti.infiniteAdeleToComplex E w) =
      star (M.map (TauCeti.infiniteAdeleToComplex E w)) := by
  rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_map _ (TauCeti.infiniteAdeleToComplex_star w)]

open Matrix in
variable {ι : Type*} [Fintype ι] in
/-- **The entries of a unit vector over the infinite adeles have norm at most one.** If
`u* u = 1` for a vector `u` over the infinite adeles of a CM field, then every entry of `u` has
norm at most one at every infinite place `w`: read in `ℂ` through the embedding attached to `w`,
which turns conjugation into complex conjugation, `u` becomes a complex unit vector. -/
theorem norm_apply_le_one_of_star_dotProduct_self_eq_one {u : ι → InfiniteAdeleRing E}
    (hu : star u ⬝ᵥ u = 1) (j : ι) (w : InfinitePlace E) : ‖u j w‖ ≤ 1 := by
  have hsum : ∑ i, ‖TauCeti.infiniteAdeleToComplex E w (u i)‖ ^ 2 = 1 := by
    have h := congrArg (TauCeti.infiniteAdeleToComplex E w) hu
    simp only [dotProduct, Pi.star_apply, map_sum, map_mul, TauCeti.infiniteAdeleToComplex_star,
      RCLike.star_def, Complex.conj_mul', map_one] at h
    exact_mod_cast h
  have hj : ‖TauCeti.infiniteAdeleToComplex E w (u j)‖ ^ 2 ≤ 1 :=
    hsum ▸ Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖TauCeti.infiniteAdeleToComplex E w (u i)‖)
      (Finset.mem_univ j)
  rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
    (map_zero _) (u j w), ← TauCeti.infiniteAdeleToComplex_apply]
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 hj

end NumberField.InfiniteAdeleRing

namespace TauCeti.CMType

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]
  (Φ : CMType E)

omit [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] in
/-- The embedding of `E_w` attached by a CM type `Φ` sends a real number to itself, whichever of
the two conjugate embeddings `Φ` chooses at `w`. -/
@[simp]
theorem completionEmbedding_ofReal (w : InfinitePlace E) (a : ℝ) :
    Φ.completionEmbedding w (InfinitePlace.Completion.ofReal w a) = a := by
  rw [completionEmbedding_def]
  split_ifs
  · exact InfinitePlace.Completion.extensionEmbedding_ofReal w a
  · rw [RingHom.comp_apply, InfinitePlace.Completion.extensionEmbedding_ofReal, Complex.conj_ofReal]

/-- Read in `ℂ` through the embedding `Φ_w` of `Φ` above `w`, the component at `w` of the conjugate
of an infinite adele is the complex conjugate of its component at `w`. -/
@[simp]
theorem completionEmbedding_star_apply (a : InfiniteAdeleRing E) (w : InfinitePlace E) :
    Φ.completionEmbedding w ((star a) w) = conj (Φ.completionEmbedding w (a w)) := by
  rw [CMType.completionEmbedding_def]
  split_ifs <;> simp [InfiniteAdeleRing.extensionEmbedding_star_apply]

/-- The ring homomorphism `E_∞ → ℂ`, `a ↦ Φ_w(a_w)`: the component of an infinite adele at the
infinite place `w`, read in `ℂ` through the embedding `Φ_w` of `Φ` above `w`. Unlike
`TauCeti.infiniteAdeleToComplex`, which reads `a_w` through the embedding attached to `w`, this
uses the embedding chosen by `Φ`; the two differ by complex conjugation at the places where that
embedding is not in `Φ`. -/
def infiniteAdeleToComplex (w : InfinitePlace E) : InfiniteAdeleRing E →+* ℂ :=
  (Φ.completionEmbedding w).comp (Pi.evalRingHom _ w)

omit [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] in
@[simp]
theorem infiniteAdeleToComplex_apply (w : InfinitePlace E) (a : InfiniteAdeleRing E) :
    Φ.infiniteAdeleToComplex w a = Φ.completionEmbedding w (a w) := by
  rw [infiniteAdeleToComplex, RingHom.comp_apply, Pi.evalRingHom_apply]

omit [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] in
/-- The map `a ↦ Φ_w(a_w)` is continuous. -/
@[fun_prop, continuity]
theorem continuous_infiniteAdeleToComplex (w : InfinitePlace E) :
    Continuous (Φ.infiniteAdeleToComplex w) := by
  simp only [funext (Φ.infiniteAdeleToComplex_apply w)]
  exact (Φ.continuous_completionEmbedding w).comp (continuous_apply w)

omit [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] in
/-- Reading the diagonal image of `x ∈ E` in `E_∞` through `Φ_w` gives `Φ.embedding w x`.

Not `@[simp]`: `simp` already proves this via `infiniteAdeleToComplex_apply`,
`NumberField.InfiniteAdeleRing.algebraMap_apply`, and `completionEmbedding_coe`. -/
theorem infiniteAdeleToComplex_algebraMap (w : InfinitePlace E) (x : E) :
    Φ.infiniteAdeleToComplex w (algebraMap E (InfiniteAdeleRing E) x) = Φ.embedding w x := by
  simp

/-- `a ↦ Φ_w(a_w)` turns the conjugation of `E_∞` into complex conjugation. -/
theorem infiniteAdeleToComplex_star (w : InfinitePlace E) (a : InfiniteAdeleRing E) :
    Φ.infiniteAdeleToComplex w (star a) = star (Φ.infiniteAdeleToComplex w a) := by
  rw [infiniteAdeleToComplex_apply, infiniteAdeleToComplex_apply, completionEmbedding_star_apply,
    starRingEnd_apply]

omit [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] in
/-- The homeomorphism `E_∞ ≃ₜ ∏_w ℂ` reading the component at each infinite place `w` through the
embedding `Φ_w` of the CM type `Φ`. -/
def infiniteAdeleHomeomorphPi : InfiniteAdeleRing E ≃ₜ (InfinitePlace E → ℂ) :=
  Homeomorph.piCongrRight fun w ↦
    { toEquiv := (Φ.completionRingEquiv w).toEquiv
      continuous_toFun :=
        (Φ.continuous_completionEmbedding w).congr fun z ↦ (Φ.completionRingEquiv_apply w z).symm
      continuous_invFun := Φ.continuous_completionRingEquiv_symm w }

omit [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] in
/-- The component at `w` of `Φ.infiniteAdeleHomeomorphPi a` is `Φ.infiniteAdeleToComplex w a`. -/
@[simp]
theorem infiniteAdeleHomeomorphPi_apply (a : InfiniteAdeleRing E) (w : InfinitePlace E) :
    Φ.infiniteAdeleHomeomorphPi a w = Φ.infiniteAdeleToComplex w a := by
  rw [infiniteAdeleHomeomorphPi, Homeomorph.piCongrRight_apply, infiniteAdeleToComplex_apply]
  exact Φ.completionRingEquiv_apply w (a w)

omit [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] in
/-- **Weak approximation at the infinite places, read through `Φ`.** For a number field `E` with a
CM type `Φ`, the values `(Φ_w(x))_w` of the elements `x ∈ E` at the embeddings of `Φ` above the
infinite places `w` are dense in `∏_w ℂ`. -/
theorem denseRange_embedding [NumberField E] :
    DenseRange fun (x : E) (w : InfinitePlace E) ↦ Φ.embedding w x := by
  have h : (fun (x : E) (w : InfinitePlace E) ↦ Φ.embedding w x) =
      Φ.infiniteAdeleHomeomorphPi ∘ algebraMap E (InfiniteAdeleRing E) := by
    funext x w
    rw [Function.comp_apply, infiniteAdeleHomeomorphPi_apply, infiniteAdeleToComplex_algebraMap]
  rw [h]
  exact Φ.infiniteAdeleHomeomorphPi.surjective.denseRange.comp
    (InfiniteAdeleRing.denseRange_algebraMap E) Φ.infiniteAdeleHomeomorphPi.continuous

omit [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] in
/-- Reading the component at `w` of `Φ.infiniteAdeleHomeomorphPi.symm x` through `Φ_w` recovers
`x w`. -/
@[simp]
theorem completionEmbedding_infiniteAdeleHomeomorphPi_symm_apply (x : InfinitePlace E → ℂ)
    (w : InfinitePlace E) :
    Φ.completionEmbedding w (Φ.infiniteAdeleHomeomorphPi.symm x w) = x w := by
  rw [← infiniteAdeleToComplex_apply, ← infiniteAdeleHomeomorphPi_apply]
  exact congr_fun (Φ.infiniteAdeleHomeomorphPi.apply_symm_apply x) w

omit [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] in
/-- The ring isomorphism `E_∞ ≃+* ∏_w ℂ` reading the component at each infinite place `w` through
the embedding `Φ_w` of the CM type `Φ`. Its underlying map is `Φ.infiniteAdeleHomeomorphPi`. -/
def infiniteAdeleRingEquivPi : InfiniteAdeleRing E ≃+* (InfinitePlace E → ℂ) where
  __ := Φ.infiniteAdeleHomeomorphPi.toEquiv
  map_mul' a b := funext fun w ↦ by simp
  map_add' a b := funext fun w ↦ by simp

omit [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] in
/-- As a function, `Φ.infiniteAdeleRingEquivPi` is `Φ.infiniteAdeleHomeomorphPi`. -/
theorem coe_infiniteAdeleRingEquivPi :
    ⇑Φ.infiniteAdeleRingEquivPi = Φ.infiniteAdeleHomeomorphPi :=
  (rfl)

omit [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] in
/-- As a function, the inverse of `Φ.infiniteAdeleRingEquivPi` is that of
`Φ.infiniteAdeleHomeomorphPi`. -/
@[simp]
theorem coe_infiniteAdeleRingEquivPi_symm :
    ⇑Φ.infiniteAdeleRingEquivPi.symm = Φ.infiniteAdeleHomeomorphPi.symm :=
  (rfl)

omit [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] in
/-- The component at `w` of `Φ.infiniteAdeleRingEquivPi a` is `Φ.infiniteAdeleToComplex w a`. -/
@[simp]
theorem infiniteAdeleRingEquivPi_apply (a : InfiniteAdeleRing E) (w : InfinitePlace E) :
    Φ.infiniteAdeleRingEquivPi a w = Φ.infiniteAdeleToComplex w a := by
  rw [coe_infiniteAdeleRingEquivPi, infiniteAdeleHomeomorphPi_apply]

omit [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] in
/-- The ring isomorphism `Φ.infiniteAdeleRingEquivPi` is continuous. -/
theorem continuous_infiniteAdeleRingEquivPi : Continuous Φ.infiniteAdeleRingEquivPi := by
  rw [coe_infiniteAdeleRingEquivPi]
  exact Φ.infiniteAdeleHomeomorphPi.continuous

omit [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] in
/-- The inverse of the ring isomorphism `Φ.infiniteAdeleRingEquivPi` is continuous. -/
theorem continuous_infiniteAdeleRingEquivPi_symm : Continuous Φ.infiniteAdeleRingEquivPi.symm := by
  rw [coe_infiniteAdeleRingEquivPi_symm]
  exact Φ.infiniteAdeleHomeomorphPi.symm.continuous

omit [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] in
/-- Matrices over `E_∞` are equal when their images in `ℂ` through `Φ_w` agree at every infinite
place `w`. -/
theorem ext_map_infiniteAdeleToComplex {m n : Type*}
    {M N : Matrix m n (InfiniteAdeleRing E)}
    (h : ∀ w, M.map (Φ.infiniteAdeleToComplex w) = N.map (Φ.infiniteAdeleToComplex w)) :
    M = N :=
  Matrix.ext_of_map_injective_family (fun w ↦ Φ.infiniteAdeleToComplex w)
    (fun _ _ hab ↦ Φ.infiniteAdeleHomeomorphPi.injective <| funext fun w ↦ by
      simpa only [infiniteAdeleHomeomorphPi_apply] using congr_fun hab w) h

end TauCeti.CMType
