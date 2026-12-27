/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.ProductFormula
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Semilocal
public import TauCeti.NumberTheory.ClassFieldTheory.Global.QuadraticCharacter.Basic
public import TauCeti.NumberTheory.QuadraticForm.Global.IdeleCharacter
public import TauCeti.RingTheory.Norm.Character
import TauCeti.Algebra.Ring.Int.Units.MonoidHom
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.Kummer.Index
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Open
import TauCeti.NumberTheory.QuadraticForm.Global.SignPrescription
import TauCeti.NumberTheory.QuadraticForm.Global.Squares
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# The quadratic idele character as a product of local norm characters

Let `E/F` be a quadratic extension of number fields. At each place `v` of `F`, finite or infinite,
the local algebra `E_v = F_v ⊗[F] E` is a quadratic étale `F_v`-algebra, and its norm character
`η_v = TauCeti.normCharacter F_v E_v : F_vˣ → {±1}` is `1` exactly on the norms from `E_v`. The
**quadratic idele character** of `E/F` is the product of these local characters,

```text
η_{E/F}(x) = ∏_v η_v(x_v),
```

over the finite and the infinite places, for an idele `x` of `F`
(`TauCeti.ClassFieldTheory.quadraticIdeleCharacter`). The product is finite: by local reciprocity
`η_v` is the local Artin symbol at `v` followed by the sign `Gal(E/F) ≅ {±1}`
(`TauCeti.ClassFieldTheory.normCharacter_adicCompletion_eq_comp_localArtinAt`,
`TauCeti.ClassFieldTheory.normCharacter_completion_eq_comp_infiniteLocalArtinAt`), and the local
Artin symbol of a unit at a place unramified in `E` is trivial.

**Real and unramified places.** At a real place `v` of `F` the local character `η_v` is trivial on
the positive elements of `F_v ≅ ℝ` (`normCharacter_completion_eq_one_of_pos`). If `v` ramifies in
`E`, that is, a place of `E` above `v` is complex, then `η_v` is `-1` on the negative elements
(`normCharacter_completion_eq_neg_one_of_neg`), so `η_v` is the sign
(`coe_normCharacter_completion_eq_sign`). In particular, when `E` is totally imaginary, `η_v` is the
sign at every real place of `F` (`coe_normCharacter_completion_eq_sign_of_isTotallyComplex`). At a
finite place `v` unramified in `E`, `η_v` is trivial on the units of `F_v`
(`normCharacter_adicCompletion_eq_one_of_normalizedValuation_eq_one`).

**Reciprocity.** The global Artin symbol of an idele class is the product of the local Artin
symbols of a representative (`globalArtinMap_eq_ofMul_finprod_mul_prod`), so `η_{E/F}` is the
global Artin map followed by the sign of `Gal(E/F)`
(`TauCeti.ClassFieldTheory.quadraticIdeleCharacter_eq_lift_globalArtinMap`). In particular it is
trivial on the principal ideles, and the character of the idele class group `C_F` it induces is
`TauCeti.ClassFieldTheory.quadraticIdeleClassCharacter`, the sign of the global Artin symbol
(`TauCeti.ClassFieldTheory.quadraticIdeleClassCharacter_mk`). The kernel, index and continuity of
that character are in `TauCeti.NumberTheory.ClassFieldTheory.Global.QuadraticCharacter.Basic`; this
file identifies its local components. The restriction of `η_{E/F}` to the units of one completion
`F_v` is the local norm character `η_v`
(`TauCeti.ClassFieldTheory.quadraticIdeleCharacter_ofAdicCompletion`,
`TauCeti.ClassFieldTheory.quadraticIdeleCharacter_ofCompletion`).

**The Hilbert symbol.** When `E = F(√b)`, the quadratic idele character is the idele Hilbert
character `φ_b(x) = ∏_v (x_v, b)_v` (`TauCeti.NumberField.QuadraticForm.ideleHilbertCharacter`):
both are characters to `{±1}` with kernel `Fˣ · N_{E/F}(𝕀_E)`
(`TauCeti.ClassFieldTheory.ideleHilbertCharacter_eq_quadraticIdeleCharacter`). The character
`η_{E/F}` is attached to the extension and `φ_b` to a generator `b`, so facts stated with local
norms or the Artin map belong to the former and facts stated with Hilbert symbols to the latter.

## Main definition

* `TauCeti.ClassFieldTheory.quadraticIdeleCharacter F E`: the character `∏_v η_v` of the ideles
  of `F`.

## Main results

* `TauCeti.ClassFieldTheory.coe_normCharacter_completion_eq_sign_of_isTotallyComplex`: for `E`
  totally imaginary, `η_v` is the sign at every real place `v` of `F`.
* `TauCeti.ClassFieldTheory.normCharacter_adicCompletion_eq_one_of_normalizedValuation_eq_one`:
  `η_v` is trivial on the units at a finite place unramified in `E`.
* `TauCeti.ClassFieldTheory.quadraticIdeleCharacter_eq_lift_globalArtinMap`: reciprocity.
* `TauCeti.ClassFieldTheory.quadraticIdeleCharacter_unitEmbedding`: the product formula
  `∏_v η_v(a) = 1` for `a ∈ Fˣ`.
* `TauCeti.ClassFieldTheory.quadraticIdeleClassCharacter_mk`: the character of `C_F` induced by
  `η_{E/F}` is the quadratic idele class character.
* `TauCeti.ClassFieldTheory.ker_quadraticIdeleCharacter`: the kernel on ideles is
  `Fˣ · N_{E/F}(𝕀_E)`.
* `TauCeti.ClassFieldTheory.ideleHilbertCharacter_eq_quadraticIdeleCharacter`: for `E = F(√b)` the
  quadratic idele character is the idele Hilbert character `φ_b`.
* `TauCeti.ClassFieldTheory.continuous_quadraticIdeleCharacter`: the quadratic idele character is
  continuous.

## References

* J. S. Milne, *Class Field Theory*, Chapter V, Proposition 5.2 and Theorem 5.3.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §5 and §8.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain _root_.NumberField Algebra.IsQuadraticExtension
open scoped TensorProduct

variable (F : Type) [Field F] [NumberField F] (E : Type) [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]

/-! ### The local characters -/

/-- **The local norm character at a finite place is the local Artin symbol followed by the sign.**
At a finite place `v` of `F`, the norm character of the local algebra `F_v ⊗[F] E` is the local
Artin symbol at `v` read through the sign `Gal(E/F) ≅ {±1}`: both are homomorphisms to `ℤˣ` whose
kernel is the norm group from `F_v ⊗[F] E`. -/
theorem normCharacter_adicCompletion_eq_comp_localArtinAt (v : HeightOneSpectrum (𝓞 F)) :
    normCharacter (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) =
      (Group.Abelianization.lift (quadraticCharacter F E)).comp (localArtinAt F E v) :=
  normCharacter_eq_of_ker_eq <| by
    rw [MonoidHom.ker_comp_of_injective _ _
      (Group.Abelianization.lift_injective (quadraticCharacter_injective F E)),
      ker_localArtinAt]

/-- **The local norm character at an infinite place is the local Artin symbol followed by the
sign.** At an infinite place `v` of `F`, the norm character of `F_v ⊗[F] E` is the local Artin
symbol at `v` read through the sign `Gal(E/F) ≅ {±1}`. -/
theorem normCharacter_completion_eq_comp_infiniteLocalArtinAt (v : InfinitePlace F) :
    normCharacter v.Completion (v.Completion ⊗[F] E) =
      (Group.Abelianization.lift (quadraticCharacter F E)).comp (infiniteLocalArtinAt F E v) :=
  normCharacter_eq_of_ker_eq <| by
    rw [MonoidHom.ker_comp_of_injective _ _
      (Group.Abelianization.lift_injective (quadraticCharacter_injective F E)),
      ker_infiniteLocalArtinAt]

section Real

open _root_.NumberField.InfinitePlace

variable {F} {v : InfinitePlace F}

omit [NumberField E] in
/-- **The local character at a real place is trivial on the positive elements.** At a real place
`v` of `F`, the norm character of `F_v ⊗[F] E` takes the value `1` at every element of `F_v ≅ ℝ`
that is positive. -/
theorem normCharacter_completion_eq_one_of_pos (hv : v.IsReal) {x : v.Completionˣ}
    (hx : 0 < Completion.extensionEmbeddingOfIsReal hv (x : v.Completion)) :
    normCharacter v.Completion (v.Completion ⊗[F] E) x = 1 := by
  have := NumberField.of_module_finite F E
  rw [normCharacter_completion_eq_comp_infiniteLocalArtinAt, MonoidHom.comp_apply,
    infiniteLocalArtinAt_eq_one_of_pos hv hx, map_one]

omit [NumberField E] in
variable {E} in
/-- **The local character at a ramified real place is `-1` on the negative elements.** If a place
`w` of `E` above the real place `v` of `F` is complex, then the norm character of `F_v ⊗[F] E`
takes the value `-1` at every element of `F_v ≅ ℝ` that is negative: its local Artin symbol is the
complex conjugation at `w`, the nontrivial automorphism of `E/F`. -/
theorem normCharacter_completion_eq_neg_one_of_neg (w : InfinitePlace E) [w.LiesOver v]
    (hw : w.IsRamified F) {x : v.Completionˣ}
    (hx : Completion.extensionEmbeddingOfIsReal (hw.liesOver_isReal_under w v)
      (x : v.Completion) < 0) :
    normCharacter v.Completion (v.Completion ⊗[F] E) x = -1 := by
  have := NumberField.of_module_finite F E
  rw [normCharacter_completion_eq_comp_infiniteLocalArtinAt, MonoidHom.comp_apply,
    infiniteLocalArtinAt_eq_complexConjugationAt v w hw hx, Group.Abelianization.lift_apply_of,
    quadraticCharacter_eq_neg_one_iff]
  exact NumberField.complexConjugationAt_ne_one F w hw

omit [NumberField E] in
variable {E} in
/-- **The local character at a ramified real place is the sign.** If a place `w` of `E` above the
real place `v` of `F` is complex, then the norm character of `F_v ⊗[F] E`, read in `ℤ`, is the sign
of its argument in `F_v ≅ ℝ`. -/
theorem coe_normCharacter_completion_eq_sign (w : InfinitePlace E) [w.LiesOver v]
    (hw : w.IsRamified F) (x : v.Completionˣ) :
    (normCharacter v.Completion (v.Completion ⊗[F] E) x : ℤ) =
      SignType.sign (Completion.extensionEmbeddingOfIsReal (hw.liesOver_isReal_under w v)
        (x : v.Completion)) := by
  rcases ((map_ne_zero (Completion.extensionEmbeddingOfIsReal
      (hw.liesOver_isReal_under w v))).2 x.ne_zero).lt_or_gt with hneg | hpos
  · rw [normCharacter_completion_eq_neg_one_of_neg w hw hneg, sign_neg hneg, Units.val_neg,
      Units.val_one, SignType.coe_neg_one]
  · rw [normCharacter_completion_eq_one_of_pos E _ hpos, sign_pos hpos, Units.val_one,
      SignType.coe_one]

omit [NumberField E] in
/-- **For a totally imaginary `E`, the local character at every real place is the sign.** If `E`
is totally imaginary, then at every real place `v` of `F` the norm character of `F_v ⊗[F] E`, read
in `ℤ`, is the sign of its argument in `F_v ≅ ℝ`. This holds in particular for a CM extension of a
totally real field. -/
theorem coe_normCharacter_completion_eq_sign_of_isTotallyComplex [IsTotallyComplex E]
    (hv : v.IsReal) (x : v.Completionˣ) :
    (normCharacter v.Completion (v.Completion ⊗[F] E) x : ℤ) =
      SignType.sign (Completion.extensionEmbeddingOfIsReal hv (x : v.Completion)) := by
  obtain ⟨w, rfl⟩ := comap_surjective (K := E) v
  exact coe_normCharacter_completion_eq_sign w
    (isRamified_iff.mpr ⟨IsTotallyComplex.isComplex w, hv⟩) x

end Real

omit [NumberField E] in
/-- **The local character at an unramified finite place is trivial on the units.** If a finite
place `v` of `F` is unramified at a prime `w` of `E` above it, then the norm character of
`F_v ⊗[F] E` takes the value `1` at every unit of the valuation ring of `F_v`. -/
theorem normCharacter_adicCompletion_eq_one_of_normalizedValuation_eq_one
    {v : HeightOneSpectrum (𝓞 F)} (w : HeightOneSpectrum (𝓞 E)) [w.asIdeal.LiesOver v.asIdeal]
    [Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal] {u : (v.adicCompletion F)ˣ}
    (hu : normalizedValuation (v.adicCompletion F) u = 1) :
    normCharacter (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) u = 1 := by
  have := NumberField.of_module_finite F E
  rw [normCharacter_adicCompletion_eq_comp_localArtinAt, MonoidHom.comp_apply,
    localArtinAt_eq_one_of_normalizedValuation_eq_one v w hu, map_one]

/-- **The local norm characters of an idele are trivial at almost every finite place.** -/
theorem hasFiniteMulSupport_normCharacter_adicCompletion (x : IdeleGroup (𝓞 F) F) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 F) ↦
      normCharacter (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) (v.ideleFiniteCoord x) := by
  simp only [normCharacter_adicCompletion_eq_comp_localArtinAt, MonoidHom.comp_apply]
  exact (hasFiniteMulSupport_localArtinAt F E x).subset
    (Function.mulSupport_comp_subset (map_one _) _)

/-! ### The quadratic idele character -/

/-- **The quadratic idele character** `η_{E/F}` of a quadratic extension `E/F` of number fields:
the product over all places `v` of `F`, finite and infinite, of the norm characters `η_v` of the
local algebras `F_v ⊗[F] E` at the components `x_v` of the idele `x`,

```text
η_{E/F}(x) = ∏_v η_v(x_v).
```

Only finitely many factors are nontrivial
(`TauCeti.ClassFieldTheory.hasFiniteMulSupport_normCharacter_adicCompletion`). -/
def quadraticIdeleCharacter : IdeleGroup (𝓞 F) F →* ℤˣ where
  toFun x := (∏ᶠ v : HeightOneSpectrum (𝓞 F),
      normCharacter (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) (v.ideleFiniteCoord x)) *
    ∏ w : InfinitePlace F, normCharacter w.Completion (w.Completion ⊗[F] E) (w.ideleInfiniteCoord x)
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul]
    rw [finprod_mul_distrib (hasFiniteMulSupport_normCharacter_adicCompletion F E x)
      (hasFiniteMulSupport_normCharacter_adicCompletion F E y), Finset.prod_mul_distrib]
    ac_rfl

/-- The quadratic idele character of `x` is the product of the local norm characters of its
components. -/
theorem quadraticIdeleCharacter_apply (x : IdeleGroup (𝓞 F) F) :
    quadraticIdeleCharacter F E x =
      (∏ᶠ v : HeightOneSpectrum (𝓞 F),
        normCharacter (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) (v.ideleFiniteCoord x)) *
      ∏ w : InfinitePlace F,
        normCharacter w.Completion (w.Completion ⊗[F] E) (w.ideleInfiniteCoord x) :=
  (rfl)

/-- **Reciprocity for the quadratic idele character.** For every embedding `ι` of `E` into a
separable closure of `F`, the quadratic idele character of `x` is the global Artin symbol of the
class of `x` in `Gal(E/F)^ab`, read through the sign `Gal(E/F) ≅ {±1}`. -/
theorem quadraticIdeleCharacter_eq_lift_globalArtinMap (ι : E →ₐ[F] SeparableClosure F)
    (x : IdeleGroup (𝓞 F) F) :
    quadraticIdeleCharacter F E x = Group.Abelianization.lift (quadraticCharacter F E)
      (globalArtinMap F E ι (.ofMul (x : IdeleClassGroup (𝓞 F) F))).toMul := by
  rw [globalArtinMap_eq_ofMul_finprod_mul_prod, toMul_ofMul, map_mul,
    MonoidHom.map_finprod _ (hasFiniteMulSupport_localArtinAt F E x), map_prod,
    quadraticIdeleCharacter_apply]
  simp only [normCharacter_adicCompletion_eq_comp_localArtinAt,
    normCharacter_completion_eq_comp_infiniteLocalArtinAt, MonoidHom.comp_apply]

/-- **The product formula for the quadratic character**: the quadratic idele character is trivial
on the principal ideles, `∏_v η_v(a) = 1` for `a ∈ Fˣ`. -/
@[simp]
theorem quadraticIdeleCharacter_unitEmbedding (a : Fˣ) :
    quadraticIdeleCharacter F E (IdeleGroup.unitEmbedding (𝓞 F) F a) = 1 := by
  rw [quadraticIdeleCharacter_eq_lift_globalArtinMap F E IsSepClosed.lift,
    globalArtinMap_principal, toMul_zero, map_one]

/-- **The local component at a finite place.** On the units of the completion `F_v` at a finite
place `v`, embedded as ideles concentrated at `v`, the quadratic idele character is the local norm
character of `F_v ⊗[F] E`. -/
@[simp]
theorem quadraticIdeleCharacter_ofAdicCompletion (v : HeightOneSpectrum (𝓞 F))
    (y : (v.adicCompletion F)ˣ) :
    quadraticIdeleCharacter F E (IdeleGroup.ofAdicCompletion (𝓞 F) F v y) =
      normCharacter (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) y := by
  rw [quadraticIdeleCharacter_eq_lift_globalArtinMap F E IsSepClosed.lift, globalArtinMap_local,
    toMul_ofMul, normCharacter_adicCompletion_eq_comp_localArtinAt, MonoidHom.comp_apply]

/-- **The local component at an infinite place.** On the units of the completion `F_v` at an
infinite place `v`, embedded as ideles concentrated at `v`, the quadratic idele character is the
local norm character of `F_v ⊗[F] E`. -/
@[simp]
theorem quadraticIdeleCharacter_ofCompletion (v : InfinitePlace F) (y : v.Completionˣ) :
    quadraticIdeleCharacter F E (IdeleGroup.ofCompletion (𝓞 F) F v y) =
      normCharacter v.Completion (v.Completion ⊗[F] E) y := by
  rw [quadraticIdeleCharacter_eq_lift_globalArtinMap F E IsSepClosed.lift,
    globalArtinMap_infiniteLocal, toMul_ofMul,
    normCharacter_completion_eq_comp_infiniteLocalArtinAt, MonoidHom.comp_apply]

/-! ### The quadratic idele class character -/

/-- **The quadratic idele class character is the product of the local norm characters.** The
quadratic idele class character of the class of an idele `x` is the quadratic idele character
`∏_v η_v(x_v)` of `x`. -/
theorem quadraticIdeleClassCharacter_mk (x : IdeleGroup (𝓞 F) F) :
    quadraticIdeleClassCharacter F E (x : IdeleClassGroup (𝓞 F) F) =
      quadraticIdeleCharacter F E x := by
  rw [quadraticIdeleClassCharacter_apply_eq_lift_globalArtinMap F E IsSepClosed.lift,
    quadraticIdeleCharacter_eq_lift_globalArtinMap F E IsSepClosed.lift]

/-- **The quadratic idele character is continuous.** -/
theorem continuous_quadraticIdeleCharacter : Continuous (quadraticIdeleCharacter F E) :=
  ((map_continuous (quadraticIdeleClassCharacter F E)).comp continuous_quot_mk).congr
    (quadraticIdeleClassCharacter_mk F E)

/-! ### Comparison with the idele Hilbert character -/

/-- **The kernel of the quadratic idele character** is `Fˣ · N_{E/F}(𝕀_E)`, the subgroup of the
ideles of `F` generated by the principal ideles and the idele norms from `E`. -/
theorem ker_quadraticIdeleCharacter :
    (quadraticIdeleCharacter F E).ker =
      IdeleGroup.principalSubgroup (𝓞 F) F ⊔ (GlobalNumberFields.ideleNormMap F E).range := by
  ext x
  rw [MonoidHom.mem_ker, ← quadraticIdeleClassCharacter_mk, ← MonoidHom.coe_ofClass,
    ← MonoidHom.mem_ker, ker_quadraticIdeleClassCharacter, ← ContinuousMonoidHom.coe_toMonoidHom,
    GlobalNumberFields.range_ideleClassNormMap, ← QuotientGroup.comap_map_mk', Subgroup.mem_comap,
    QuotientGroup.mk'_apply]

variable {F} in
/-- **The idele Hilbert character is the quadratic idele character of `F(√b)`.** If `b ∈ Fˣ` is not
a square in `F` and becomes one in the quadratic extension `E`, so that `E = F(√b)`, then
`∏_v (x_v, b)_v = ∏_v η_v(x_v)` for every idele `x` of `F`: both characters have kernel
`Fˣ · N_{E/F}(𝕀_E)`. -/
theorem ideleHilbertCharacter_eq_quadraticIdeleCharacter {b : Fˣ} (hb : ¬IsSquare b)
    (hbE : IsSquare (algebraMap F E b)) :
    NumberField.QuadraticForm.ideleHilbertCharacter b = quadraticIdeleCharacter F E := by
  -- A global nonsquare is a nonsquare at some finite place, so the kernel of `φ_b` is known.
  have hv : ∃ v : HeightOneSpectrum (𝓞 F), ¬IsSquare (v.unitAtFinitePlace b) := by
    simpa [Units.isSquare_iff_forall_isSquare_unitAtFinitePlace] using hb
  exact MonoidHom.intUnits_eq_of_mker_eq <| congrArg Subgroup.toSubmonoid <|
    (NumberField.QuadraticForm.sup_range_ideleNormMap_eq_ker_ideleHilbertCharacter hbE
      (index_range_ideleClassNormMap_eq_two F E).dvd (.inl hv)).symm.trans
      (ker_quadraticIdeleCharacter F E).symm

end TauCeti.ClassFieldTheory
