/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsOpenUnits
public import TauCeti.Algebra.Ring.Pi
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.StrongApproximation
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Decomposition
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.Data.Set.Image
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup

/-!
# The completions of a CM field at finitely many conjugation-stable places

Let `E` be a CM field with finite adeles `𝔸_f`, and `S` a finite set of finite places of `E`.
Write `T = S ∪ conj S` for the set of the places of `S` and their conjugates. This file defines
the product `E_T = ∏_{w ∈ T} E_w` of the completions of `E` at the places of `T`
(`NumberField.IsCMField.CompletionsAt E S`), a topological ring, and gives it the complex
conjugation of `E`: the component of `conj y` at `w` is the image of the component of `y` at
`conj w` under the isomorphism `E_{conj w} ≃ E_w` extending the conjugation of `E`. When the place
of the maximal totally real subfield below `w` splits in `E`, this exchanges the two different
completions `E_w` and `E_{conj w}`; so the conjugation is not a product of involutions of the
factors, and this is why the product is its own type rather than a `Pi` type, which would carry the
factorwise star structure.

The conjugation is the transport of the conjugation of `𝔸_f` along the restriction
`𝔸_f → E_T` (`NumberField.IsCMField.CompletionsAt.restrict`), which therefore commutes with
conjugation (`NumberField.IsCMField.CompletionsAt.restrict_star`). The restriction has the
continuous section `NumberField.IsCMField.CompletionsAt.extendByZero` that extends by zero
outside `T`, built from the decomposition `𝔸_f ≃ E_T × 𝔸_f^T` of the finite adeles along `T`
(`IsDedekindDomain.FiniteAdeleRing.awayEquiv`).

On invertible matrices, extending by the identity matrix outside `T` is a continuous
homomorphism `GL_n(E_T) → GL_n(𝔸_f)` (`NumberField.IsCMField.CompletionsAt.extendGL`), and
restricting and then extending is cutting along the idempotent `e_T ∈ 𝔸_f` with component `1` on
`T` and `0` elsewhere (`NumberField.IsCMField.CompletionsAt.extendGL_map_restrict`). This lets a
statement about `GL_n(E_T)`, such as approximation by matrices over `E`, be carried back to the
components of an adelic matrix at the places of `T`.

Through the diagonal embedding, `E_T` is an `E`-algebra on which conjugation is semilinear. The
diagonal image of `E` is dense in `E_∞ × E_T`, where `E_∞` is the ring of infinite adeles: this is
strong approximation in the adeles of `E` omitting the finite places outside `T`
(`NumberField.AdeleRing.dense_range_algebraMap_add_supported`). And `E_∞ × E_T` is a finite
product of fields. These are the hypotheses of the approximation theorem for unitary groups by
Cayley coordinates (`Matrix.unitaryGroupOf.topologicalClosure_map_eq_of_exists_star_ne`), which
`NumberField.IsCMField.CompletionsAt.topologicalClosure_map_unitaryGroupOf_eq` applies to
`E_∞ × E_T`.

## Main definitions

* `NumberField.IsCMField.conjClosure S`: the set `S ∪ conj S`.
* `NumberField.IsCMField.CompletionsAt E S`: the ring `∏_{w ∈ S ∪ conj S} E_w`, with complex
  conjugation as star structure.
* `NumberField.IsCMField.CompletionsAt.continuousAddEquivPi S`: the identification of `E_T` with the
  product of the completions, as topological additive groups.
* `NumberField.IsCMField.CompletionsAt.restrict S`: the restriction `𝔸_f → E_T`.
* `NumberField.IsCMField.CompletionsAt.extendByZero S`: its section `E_T → 𝔸_f`, extending by
  zero.
* `NumberField.IsCMField.CompletionsAt.extendGL S`: the extension `GL_n(E_T) → GL_n(𝔸_f)` by the
  identity matrix.

## Main results

* `NumberField.IsCMField.exists_forall_mem_sIntegralAdeles_conjClosure`: for some finite `S`, the
  elements of a finite subset of `Eˣ` and their inverses, a finite set of finite adeles, and the
  entries of an invertible matrix and of its inverse are integral outside `S ∪ conj S`.
* `NumberField.IsCMField.CompletionsAt.restrict_star`: restriction commutes with conjugation.
* `NumberField.IsCMField.CompletionsAt.extendByZero_star`: so does extension by zero.
* `NumberField.IsCMField.CompletionsAt.star_apply`: the components of a conjugate.
* `NumberField.IsCMField.CompletionsAt.extendGL_map_restrict`: restricting to `T` and extending
  by the identity matrix is cutting along `e_T`.
* `NumberField.IsCMField.CompletionsAt.denseRange_algebraMap_prod`: `E` is dense in `E_∞ × E_T`.
* `NumberField.IsCMField.CompletionsAt.exists_star_dotProduct_mulVec_mem`: for any matrix `K` over
  `E`, a value of `star z ⬝ᵥ K *ᵥ z` over `E_∞ × E_T` is approximated by a value at a vector over
  `E`.
* `NumberField.IsCMField.CompletionsAt.exists_re_pos_and_valuation_eq_one`: if such a value is
  `1`, some vector over `E` gives a value of positive real part at every infinite place and of
  valuation `1` at every place of `T`.
* `NumberField.IsCMField.CompletionsAt.exists_re_pos_and_valuation_eq_one_of_adele`: the same
  from a vector over `E_∞ × 𝔸_f`.
* `NumberField.IsCMField.CompletionsAt.exists_ringEquiv_pi`: `E_∞ × E_T` is a finite product of
  fields.

## References

* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press (1994),
  Chapter 7.
* `exists_star_dotProduct_mulVec_mem` and `exists_re_pos_and_valuation_eq_one` are adapted from
  the strong approximation step and the choice of open set in
  `New.Core.exists_form_pos_and_unit` in `src/Lib/Adelic/Landherr.lean` of `grh-lean`
  (<https://github.com/lsernau/grh-lean>, commit `72fead1`).
* `exists_forall_mem_sIntegralAdeles_conjClosure` is adapted from
  `New.Filling.exists_places_integralOff` in `src/New/Spanning/MainTerm/FillingLevel.lean` of
  <https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
  which descends from `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

universe u

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The set `S ∪ conj S` of the places of a finite set `S` of finite places of a CM field and of
their conjugates: the smallest set of finite places containing `S` and stable under conjugation. -/
abbrev conjClosure (S : Finset (HeightOneSpectrum (𝓞 E))) : Set (HeightOneSpectrum (𝓞 E)) :=
  (S : Set (HeightOneSpectrum (𝓞 E))) ∪ conjPlace ⁻¹' S

/-- The set `S ∪ conj S` is finite. -/
theorem finite_conjClosure (S : Finset (HeightOneSpectrum (𝓞 E))) : (conjClosure S).Finite :=
  S.finite_toSet.union_preimage_conjPlace

/-- The set `S ∪ conj S` is stable under conjugation. -/
theorem preimage_conjPlace_conjClosure (S : Finset (HeightOneSpectrum (𝓞 E))) :
    conjPlace ⁻¹' conjClosure S = conjClosure S :=
  Function.Involutive.preimage_union_preimage conjPlace_conjPlace _

/-- The conjugate of a place of `S ∪ conj S` is a place of `S ∪ conj S`. -/
theorem conjPlace_mem_conjClosure {S : Finset (HeightOneSpectrum (𝓞 E))}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ conjClosure S) : w.conjPlace ∈ conjClosure S := by
  rw [← Set.mem_preimage, preimage_conjPlace_conjClosure]
  exact hw

/-- **Finitely many data are integral outside finitely many places and their conjugates.** Let `T₀`
be a finite set of nonzero elements of `E`, `A` a finite set of finite adeles, and `b` an invertible
matrix over the finite adeles. There is a finite set `S` of finite places such that, outside
`S ∪ conj S`, the elements of `T₀` and their inverses, the elements of `A`, and the entries of `b`
and of `b⁻¹` are integral. -/
theorem exists_forall_mem_sIntegralAdeles_conjClosure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T₀ : Finset Eˣ) (A : Finset 𝔸ᶠ[E]) (b : GL ι 𝔸ᶠ[E]) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 E)),
      (∀ t ∈ T₀,
        algebraMap E 𝔸ᶠ[E] t ∈ FiniteAdeleRing.sIntegralAdeles (𝓞 E) E (conjClosure S) ∧
        algebraMap E 𝔸ᶠ[E] ↑t⁻¹ ∈ FiniteAdeleRing.sIntegralAdeles (𝓞 E) E (conjClosure S)) ∧
      (∀ a ∈ A, a ∈ FiniteAdeleRing.sIntegralAdeles (𝓞 E) E (conjClosure S)) ∧
      ∀ i j, b.val i j ∈ FiniteAdeleRing.sIntegralAdeles (𝓞 E) E (conjClosure S) ∧
        b⁻¹.val i j ∈ FiniteAdeleRing.sIntegralAdeles (𝓞 E) E (conjClosure S) := by
  obtain ⟨S, hT, hA, hb⟩ :=
    (FiniteAdeleRing.eventually_forall_mem_sIntegralAdeles T₀ A b).exists
  have h := FiniteAdeleRing.sIntegralAdeles_mono (𝓞 E) E
    (Set.subset_union_left : (S : Set (HeightOneSpectrum (𝓞 E))) ⊆ conjClosure S)
  exact ⟨S, fun t ht ↦ ⟨h (hT t ht).1, h (hT t ht).2⟩, fun a ha ↦ h (hA a ha),
    fun i j ↦ ⟨h (hb i j).1, h (hb i j).2⟩⟩

variable (E) in
/-- **The completions of `E` at `S ∪ conj S`**: for a finite set `S` of finite places of a CM
field `E`, the product `E_T = ∏_{w ∈ T} E_w` of the completions at the places of
`T = S ∪ conj S`. It is a topological ring with the product structure, and its star structure is
complex conjugation, which carries the component at `conj w` to the component at `w`
(`star_apply`); see the module docstring for why it is not a `Pi` type. -/
def CompletionsAt (S : Finset (HeightOneSpectrum (𝓞 E))) : Type _ :=
  ∀ w : ↥(conjClosure S), w.val.adicCompletion E

namespace CompletionsAt

variable (S : Finset (HeightOneSpectrum (𝓞 E)))

instance instCommRing : CommRing (CompletionsAt E S) :=
  inferInstanceAs <| CommRing <| ∀ w : ↥(conjClosure S), w.val.adicCompletion E

instance instTopologicalSpace : TopologicalSpace (CompletionsAt E S) :=
  inferInstanceAs <| TopologicalSpace <| ∀ w : ↥(conjClosure S), w.val.adicCompletion E

instance instIsTopologicalRing : IsTopologicalRing (CompletionsAt E S) :=
  inferInstanceAs <| IsTopologicalRing <| ∀ w : ↥(conjClosure S), w.val.adicCompletion E

instance instT2Space : T2Space (CompletionsAt E S) :=
  inferInstanceAs <| T2Space <| ∀ w : ↥(conjClosure S), w.val.adicCompletion E

instance instIsOpenUnits : IsOpenUnits (CompletionsAt E S) :=
  have := (finite_conjClosure S).to_subtype
  inferInstanceAs <| IsOpenUnits <| ∀ w : ↥(conjClosure S), w.val.adicCompletion E

/-- The family of the components of an element of `E_T` at the places of `T`. -/
def toFun (y : CompletionsAt E S) : ∀ w : ↥(conjClosure S), w.val.adicCompletion E :=
  y

/-- An element of `E_T` is the family of its components at the places of `T`. -/
instance instCoeFun :
    CoeFun (CompletionsAt E S) fun _ ↦ ∀ w : ↥(conjClosure S), w.val.adicCompletion E :=
  ⟨toFun S⟩

variable {S}

/-- An element of `E_T` is determined by its components. -/
@[ext]
theorem ext {y z : CompletionsAt E S} (h : ∀ w, y w = z w) : y = z :=
  funext h

@[simp]
theorem zero_apply (w : ↥(conjClosure S)) : (0 : CompletionsAt E S) w = 0 :=
  (rfl)

@[simp]
theorem one_apply (w : ↥(conjClosure S)) : (1 : CompletionsAt E S) w = 1 :=
  (rfl)

@[simp]
theorem add_apply (y z : CompletionsAt E S) (w : ↥(conjClosure S)) :
    (y + z) w = y w + z w :=
  (rfl)

@[simp]
theorem neg_apply (y : CompletionsAt E S) (w : ↥(conjClosure S)) :
    (-y) w = -y w :=
  (rfl)

@[simp]
theorem sub_apply (y z : CompletionsAt E S) (w : ↥(conjClosure S)) :
    (y - z) w = y w - z w :=
  (rfl)

@[simp]
theorem mul_apply (y z : CompletionsAt E S) (w : ↥(conjClosure S)) :
    (y * z) w = y w * z w :=
  (rfl)

variable (S) in
/-- `E_T` is the product `∀ w : T, E_w` of the completions at the places of `T`, as a ring. -/
def equivPi :
    CompletionsAt E S ≃+* ∀ w : ↥(conjClosure S), w.val.adicCompletion E :=
  RingEquiv.refl _

@[simp]
theorem equivPi_apply (y : CompletionsAt E S) (w : ↥(conjClosure S)) :
    equivPi S y w = y w :=
  (rfl)

@[simp]
theorem equivPi_symm_apply (y : ∀ w : ↥(conjClosure S), w.val.adicCompletion E)
    (w : ↥(conjClosure S)) :
    (equivPi S).symm y w = y w :=
  (rfl)

variable (S) in
/-- The identification of `E_T` with the product of the completions is continuous. -/
theorem continuous_equivPi : Continuous (equivPi (E := E) S) :=
  continuous_id

variable (S) in
/-- The inverse identification of the product of the completions with `E_T` is continuous. -/
theorem continuous_equivPi_symm : Continuous (equivPi (E := E) S).symm :=
  continuous_id

variable (S)

/-- `E_T` is the product of the completions at the places of `T`, as a topological additive
group. -/
def continuousAddEquivPi :
    CompletionsAt E S ≃ₜ+ ∀ w : ↥(conjClosure S), w.val.adicCompletion E where
  __ := (equivPi S).toAddEquiv
  continuous_toFun := continuous_equivPi S
  continuous_invFun := continuous_equivPi_symm S

/-- As a function, `continuousAddEquivPi S` is the ring isomorphism `equivPi S`. -/
theorem coe_continuousAddEquivPi : ⇑(continuousAddEquivPi (E := E) S) = equivPi S :=
  (rfl)

@[simp]
theorem continuousAddEquivPi_apply (y : CompletionsAt E S) (w : ↥(conjClosure S)) :
    continuousAddEquivPi S y w = y w :=
  equivPi_apply y w

/-- As a function, the inverse of `continuousAddEquivPi S` is the inverse of `equivPi S`. -/
theorem coe_continuousAddEquivPi_symm :
    ⇑(continuousAddEquivPi (E := E) S).symm = (equivPi S).symm :=
  (rfl)

@[simp]
theorem continuousAddEquivPi_symm_apply (y : ∀ w : ↥(conjClosure S), w.val.adicCompletion E)
    (w : ↥(conjClosure S)) : (continuousAddEquivPi S).symm y w = y w :=
  equivPi_symm_apply y w

/-- `E_T` is locally compact, being a finite product of locally compact fields. -/
instance instLocallyCompactSpace : LocallyCompactSpace (CompletionsAt E S) :=
  have := (finite_conjClosure S).to_subtype
  (continuousAddEquivPi S).toHomeomorph.isClosedEmbedding.locallyCompactSpace

/-- `E_T` is second countable, being a finite product of second countable fields. -/
instance instSecondCountableTopology : SecondCountableTopology (CompletionsAt E S) :=
  have := (finite_conjClosure S).to_subtype
  (continuousAddEquivPi S).toHomeomorph.secondCountableTopology

variable {S}

/-! ### Restriction and extension by zero -/

variable (S) in
/-- The **restriction** `𝔸_f → E_T` of a finite adele to its components at the places of
`T = S ∪ conj S`. -/
def restrict : 𝔸ᶠ[E] →+* CompletionsAt E S :=
  (equivPi S).symm.toRingHom.comp (FiniteAdeleRing.restrictAt E (conjClosure S))

@[simp]
theorem restrict_apply (a : 𝔸ᶠ[E]) (w : ↥(conjClosure S)) :
    restrict S a w = a w.val := by
  simp [restrict]

variable (S) in
/-- The restriction `𝔸_f → E_T` is continuous. -/
@[fun_prop]
theorem continuous_restrict : Continuous (restrict (E := E) S) :=
  (continuous_equivPi_symm S).comp (FiniteAdeleRing.continuous_restrictAt E (conjClosure S))

/-- `E_T` is an algebra over `E` through the diagonal embedding `E → 𝔸_f → E_T`. -/
instance instAlgebra : Algebra E (CompletionsAt E S) :=
  ((restrict S).comp (algebraMap E 𝔸ᶠ[E])).toAlgebra

/-- The diagonal image of `x ∈ E` in `E_T` is the restriction of its image in `𝔸_f`. -/
theorem algebraMap_def (x : E) :
    algebraMap E (CompletionsAt E S) x = restrict S (algebraMap E 𝔸ᶠ[E] x) :=
  (rfl)

@[simp]
theorem algebraMap_apply (x : E) (w : ↥(conjClosure S)) :
    algebraMap E (CompletionsAt E S) x w = algebraMap E (w.val.adicCompletion E) x := by
  simp [algebraMap_def, HeightOneSpectrum.algebraMap_adicCompletion]

@[simp]
theorem smul_apply (x : E) (y : CompletionsAt E S) (w : ↥(conjClosure S)) :
    (x • y) w = x • y w := by
  simp [Algebra.smul_def]

variable (S) in
/-- The **extension by zero** `E_T → 𝔸_f`: the finite adele with the components of `y` at the
places of `T = S ∪ conj S` and `0` elsewhere. It is a section of the restriction
(`restrict_extendByZero`), and a non-unital ring homomorphism. -/
def extendByZero : CompletionsAt E S →ₙ+* 𝔸ᶠ[E] :=
  (FiniteAdeleRing.extendByZeroAt (finite_conjClosure S)).comp
    (equivPi S).toRingHom.toNonUnitalRingHom

/-- At a place of `T`, the extension by zero of `y` has the component of `y`. -/
@[simp]
theorem extendByZero_apply_of_mem (y : CompletionsAt E S) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ conjClosure S) :
    extendByZero S y w = y ⟨w, hw⟩ :=
  FiniteAdeleRing.extendByZeroAt_apply_of_mem _ _ hw

/-- Outside `T`, the extension by zero of `y` has component `0`. -/
@[simp]
theorem extendByZero_apply_of_notMem (y : CompletionsAt E S) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∉ conjClosure S) :
    extendByZero S y w = 0 :=
  FiniteAdeleRing.extendByZeroAt_apply_of_notMem _ _ hw

/-- Extending by zero and restricting gives back `y`. -/
@[simp]
theorem restrict_extendByZero (y : CompletionsAt E S) : restrict S (extendByZero S y) = y :=
  (equivPi S).symm_apply_eq.mpr (FiniteAdeleRing.restrictAt_extendByZeroAt _ _)

/-- Restricting a finite adele to `T` and extending by zero multiplies by the indicator of `T`. -/
theorem extendByZero_restrict (a : 𝔸ᶠ[E]) :
    extendByZero S (restrict S a) = FiniteAdeleRing.indicatorOne (conjClosure S) * a := by
  ext w
  by_cases hw : w ∈ conjClosure S <;> simp [hw]

variable (S) in
/-- The extension by zero `E_T → 𝔸_f` is continuous. -/
@[fun_prop]
theorem continuous_extendByZero : Continuous (extendByZero (E := E) S) :=
  (FiniteAdeleRing.continuous_extendByZeroAt (finite_conjClosure S)).comp
    (continuous_equivPi S)

/-! ### Complex conjugation -/

/-- Complex conjugation on `E_T`: the restriction of the conjugate of any finite adele extending
`y`, here its extension by zero. -/
instance instStar : Star (CompletionsAt E S) where
  star y := restrict S (star (extendByZero S y))

theorem star_def (y : CompletionsAt E S) : star y = restrict S (star (extendByZero S y)) :=
  (rfl)

/-- **Restriction commutes with conjugation**: the components of `conj a` at the places of `T`
only involve the components of `a` there, `T` being stable under conjugation. -/
theorem restrict_star (a : 𝔸ᶠ[E]) : restrict S (star a) = star (restrict S a) := by
  refine ext fun w ↦ ?_
  rw [star_def, restrict_apply, restrict_apply,
    FiniteAdeleRing.star_apply_eq_adicCompletionCongr (valuation_complexConj w.val),
    FiniteAdeleRing.star_apply_eq_adicCompletionCongr (valuation_complexConj w.val),
    extendByZero_apply_of_mem _ (conjPlace_mem_conjClosure w.property), restrict_apply]

/-- Complex conjugation is a star structure on `E_T`. -/
instance instStarRing : StarRing (CompletionsAt E S) where
  star := star
  star_involutive y := by
    rw [star_def y, ← restrict_star, star_star, restrict_extendByZero]
  star_mul y z := by
    rw [← restrict_extendByZero y, ← restrict_extendByZero z, ← map_mul, ← restrict_star,
      star_mul, map_mul, restrict_star, restrict_star]
  star_add y z := by
    rw [← restrict_extendByZero y, ← restrict_extendByZero z, ← map_add, ← restrict_star,
      star_add, map_add, restrict_star, restrict_star]

instance instContinuousStar : ContinuousStar (CompletionsAt E S) where
  continuous_star :=
    (continuous_restrict S).comp (continuous_star.comp (continuous_extendByZero S))

/-- Conjugation on `E_T` is semilinear over `E`: `conj (x • y) = conj x • conj y`. -/
instance instStarModule : StarModule E (CompletionsAt E S) where
  star_smul x y := by
    rw [Algebra.smul_def, Algebra.smul_def, star_mul, mul_comm, algebraMap_def, algebraMap_def,
      ← restrict_star, ← algebraMap_star_comm]

/-- **Components of a conjugate**: the component of `conj y` at a place `w` of `T` is the image
of the component of `y` at `conj w` under the isomorphism `E_{conj w} ≃ E_w` extending the
conjugation of `E`. -/
theorem star_apply (y : CompletionsAt E S) (w : ↥(conjClosure S)) :
    (star y) w = adicCompletionCongr w.val.conjPlace w.val (complexConj E).toRingEquiv
      (valuation_complexConj w.val)
      (y ⟨w.val.conjPlace, conjPlace_mem_conjClosure w.property⟩) := by
  rw [star_def, restrict_apply,
    FiniteAdeleRing.star_apply_eq_adicCompletionCongr (valuation_complexConj w.val),
    extendByZero_apply_of_mem]

/-- Extension by zero commutes with conjugation, as `T` is stable under conjugation. -/
theorem extendByZero_star (y : CompletionsAt E S) :
    extendByZero S (star y) = star (extendByZero S y) := by
  ext w
  by_cases hw : w ∈ conjClosure S
  · rw [extendByZero_apply_of_mem _ hw, star_def, restrict_apply]
  · have hw' : w.conjPlace ∉ conjClosure S := by
      rwa [← Set.mem_preimage, preimage_conjPlace_conjClosure]
    rw [extendByZero_apply_of_notMem _ hw,
      FiniteAdeleRing.star_apply_eq_adicCompletionCongr (valuation_complexConj w),
      extendByZero_apply_of_notMem _ hw', map_zero]

/-! ### Extension of invertible matrices by the identity -/

variable (S) in
/-- The **extension by the identity** `GL_n(E_T) → GL_n(𝔸_f)`: the invertible matrix with the
components of `g` at the places of `T = S ∪ conj S` and the identity matrix elsewhere
(`extendGL_apply_of_mem`, `extendGL_apply_of_notMem`). Through the decomposition
`𝔸_f ≃ E_T × 𝔸_f^T`, it is `g ↦ (g, 1)`. -/
def extendGL (ι : Type*) [Fintype ι] [DecidableEq ι] :
    GL ι (CompletionsAt E S) →* GL ι 𝔸ᶠ[E] :=
  Units.map <| ((((FiniteAdeleRing.awayEquiv (𝓞 E) E
      (finite_conjClosure S)).symm.toAlgEquiv.toRingEquiv : _ →+* 𝔸ᶠ[E]).comp
      ((equivPi S).toRingHom.prodMap (RingHom.id _))).mapMatrix.toMonoidHom).comp
    ((Matrix.prodRingEquiv ι (CompletionsAt E S)
      (FiniteAdeleRing.Away (𝓞 E) E (conjClosure S))).symm.toMonoidHom.comp
      (MonoidHom.inl (Matrix ι ι (CompletionsAt E S))
        (Matrix ι ι (FiniteAdeleRing.Away (𝓞 E) E (conjClosure S)))))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entries of the extension of `g` are the finite adeles with the entries of `g` at the
places of `T` and the entries of the identity matrix elsewhere. -/
theorem val_extendGL (g : GL ι (CompletionsAt E S)) :
    (extendGL S ι g : Matrix ι ι 𝔸ᶠ[E]) = Matrix.of fun i j ↦
      (FiniteAdeleRing.awayEquiv (𝓞 E) E (finite_conjClosure S)).symm
        (equivPi S ((g : Matrix ι ι (CompletionsAt E S)) i j), (1 : Matrix ι ι _) i j) :=
  (rfl)

/-- At a place of `T`, the entries of the extension of `g` are those of `g`. -/
@[simp]
theorem extendGL_apply_of_mem (g : GL ι (CompletionsAt E S)) (i j : ι)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ conjClosure S) :
    (extendGL S ι g : Matrix ι ι 𝔸ᶠ[E]) i j w =
      (g : Matrix ι ι (CompletionsAt E S)) i j ⟨w, hw⟩ := by
  rw [val_extendGL, Matrix.of_apply, FiniteAdeleRing.awayEquiv_symm_apply_of_mem _ _ _ _ w hw]
  -- `equivPi S` is the identity of the underlying product
  rfl

/-- Outside `T`, the entries of the extension of `g` are those of the identity matrix. -/
@[simp]
theorem extendGL_apply_of_notMem (g : GL ι (CompletionsAt E S)) (i j : ι)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ conjClosure S) :
    (extendGL S ι g : Matrix ι ι 𝔸ᶠ[E]) i j w = (1 : Matrix ι ι 𝔸ᶠ[E]) i j w := by
  rw [val_extendGL, Matrix.of_apply, FiniteAdeleRing.awayEquiv_symm_apply_of_notMem _ _ _ _ w hw]
  by_cases h : i = j
  · subst h
    simp only [Matrix.one_apply_eq, FiniteAdeleRing.Away.one_apply, FiniteAdeleRing.one_apply]
  · simp only [Matrix.one_apply_ne h, FiniteAdeleRing.Away.zero_apply,
      FiniteAdeleRing.zero_apply]

/-- An entry of `g` agrees with the identity entry exactly when its extension does. -/
@[simp]
theorem extendGL_apply_eq_one_apply_iff (g : GL ι (CompletionsAt E S)) (i j : ι) :
    (extendGL S ι g : Matrix ι ι 𝔸ᶠ[E]) i j = (1 : Matrix ι ι 𝔸ᶠ[E]) i j ↔
      (g : Matrix ι ι (CompletionsAt E S)) i j = (1 : Matrix ι ι (CompletionsAt E S)) i j := by
  have hone : (extendGL S ι (1 : GL ι (CompletionsAt E S)) : Matrix ι ι 𝔸ᶠ[E]) = 1 := by
    rw [map_one, Units.val_one]
  -- The second coordinate of each extended entry is the same identity entry.
  simp only [← hone, val_extendGL, Matrix.of_apply, EquivLike.apply_eq_iff_eq,
    Prod.mk.injEq, eq_self, and_true, Units.val_one]

/-- Restricting an invertible matrix extended by the identity recovers the original matrix. -/
@[simp]
theorem map_restrict_extendGL (g : GL ι (CompletionsAt E S)) :
    GeneralLinearGroup.map (restrict S) (extendGL S ι g) = g := by
  refine Units.ext <| Matrix.ext fun i j ↦ ext fun w ↦ ?_
  rw [GeneralLinearGroup.map_apply, restrict_apply, extendGL_apply_of_mem g i j w.property]

/-- The extension of an invertible matrix projects to the identity outside `T`. -/
@[simp]
theorem map_proj_extendGL_eq_one_of_notMem (g : GL ι (CompletionsAt E S))
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ conjClosure S) :
    GeneralLinearGroup.map (FiniteAdeleRing.proj E w : _ →+* w.adicCompletion E)
      (extendGL S ι g) = 1 := by
  rw [← GeneralLinearGroup.map_one (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E)]
  refine Units.ext <| Matrix.ext fun i j ↦ ?_
  simpa only [GeneralLinearGroup.map_apply, Units.val_one,
    RingHom.coe_coe, FiniteAdeleRing.proj_apply] using
    extendGL_apply_of_notMem g i j hw

variable (S ι) in
/-- The extension by the identity `GL_n(E_T) → GL_n(𝔸_f)` is continuous. -/
@[fun_prop]
theorem continuous_extendGL : Continuous (extendGL (E := E) S ι) := by
  refine Units.continuous_map (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  exact (FiniteAdeleRing.awayEquiv (𝓞 E) E (finite_conjClosure S)).symm.continuous.comp
    (((continuous_equivPi S).comp ((continuous_apply j).comp (continuous_apply i))).prodMk
      continuous_const)

/-- **Restricting and extending is cutting**: restricting `g ∈ GL_n(𝔸_f)` to the places of `T`
and extending by the identity matrix is cutting `g` along the idempotent `e_T` with component `1`
on `T` and `0` elsewhere, `e_T • g + (1 - e_T) • 1`. -/
theorem extendGL_map_restrict (g : GL ι 𝔸ᶠ[E]) :
    extendGL S ι (GeneralLinearGroup.map (restrict S) g) =
      (FiniteAdeleRing.isIdempotentElem_indicatorOne (conjClosure S)).cutGL g := by
  refine Units.ext <| Matrix.ext fun i j ↦ FiniteAdeleRing.ext E fun w ↦ ?_
  rw [IsIdempotentElem.val_cutGL, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    FiniteAdeleRing.add_apply, smul_eq_mul, smul_eq_mul, FiniteAdeleRing.mul_apply,
    FiniteAdeleRing.mul_apply]
  by_cases hw : w ∈ conjClosure S
  · rw [extendGL_apply_of_mem _ _ _ hw, FiniteAdeleRing.sub_apply,
      FiniteAdeleRing.indicatorOne_apply_of_mem hw]
    simp only [GeneralLinearGroup.map_apply, restrict_apply, one_mul, FiniteAdeleRing.one_apply,
      sub_self, zero_mul, add_zero]
  · rw [extendGL_apply_of_notMem _ _ _ hw, FiniteAdeleRing.sub_apply,
      FiniteAdeleRing.indicatorOne_apply_of_notMem hw]
    simp only [zero_mul, FiniteAdeleRing.one_apply, sub_zero, one_mul, zero_add]

/-! ### Approximation by the field, and the product of the fields -/

variable (S) in
/-- **`E` is dense in `E_∞ × E_T`**: the diagonal image of `E` in the product of the infinite
adeles and the completions at the places of `T = S ∪ conj S` is dense. This is strong
approximation in the adeles omitting the finite places outside `T`
(`NumberField.AdeleRing.dense_range_algebraMap_add_supported`), read through the continuous
surjection `𝔸 → E_∞ × E_T` that kills the adeles supported outside `T`. -/
theorem denseRange_algebraMap_prod :
    DenseRange (algebraMap E (InfiniteAdeleRing E × CompletionsAt E S)) := by
  let P : AdeleRing (𝓞 E) E → InfiniteAdeleRing E × CompletionsAt E S :=
    fun a ↦ (a.1, restrict S a.2)
  have hP : Continuous P := continuous_fst.prodMk ((continuous_restrict S).comp continuous_snd)
  have hsurj : Function.Surjective P := fun y ↦ ⟨(y.1, extendByZero S y.2), by
    simp only [P, restrict_extendByZero]⟩
  have hT : (conjClosure S)ᶜ.Nonempty :=
    (finite_conjClosure S).infinite_compl.nonempty
  refine (hsurj.denseRange.dense_image hP
    (AdeleRing.dense_range_algebraMap_add_supported hT)).mono ?_
  rintro _ ⟨_, ⟨_, ⟨x, rfl⟩, u, hu, rfl⟩, rfl⟩
  obtain ⟨hu₁, hu₂⟩ := AdeleRing.mem_supported.1 hu
  refine ⟨x, Prod.ext ?_ (ext fun w ↦ ?_)⟩
  · simp only [P, AdeleRing.fst_add, hu₁, add_zero, AdeleRing.algebraMap_fst_def,
      Prod.algebraMap_apply]
  · simp only [P, AdeleRing.snd_add, restrict_apply, AdeleRing.algebraMap_snd_def,
      Prod.algebraMap_apply, algebraMap_def]
    rw [FiniteAdeleRing.add_apply, hu₂ w.val (not_not_intro w.property), add_zero]

variable (S) in
/-- **Approximating a value of `zᴴ K z` over `E_∞ × E_T`.** Let `K` be an arbitrary matrix over
`E` (not necessarily hermitian) and `z` a vector over `E_∞ × E_T` such that `star z ⬝ᵥ K *ᵥ z`
lies in an open set `U`. Then some vector `u` over `E` has `star u ⬝ᵥ K *ᵥ u ∈ U` as well. -/
theorem exists_star_dotProduct_mulVec_mem {n : Type*} [Fintype n] (K : Matrix n n E)
    {U : Set (InfiniteAdeleRing E × CompletionsAt E S)} (hU : IsOpen U)
    {z : n → InfiniteAdeleRing E × CompletionsAt E S}
    (hz : star z ⬝ᵥ K.map (algebraMap E _) *ᵥ z ∈ U) :
    ∃ u : n → E, algebraMap E _ (star u ⬝ᵥ K *ᵥ u) ∈ U := by
  -- The form is continuous on vectors over `E_∞ × E_T`, and vectors over `E` are dense there.
  let f (y : n → InfiniteAdeleRing E × CompletionsAt E S) :
      InfiniteAdeleRing E × CompletionsAt E S :=
    star y ⬝ᵥ K.map (algebraMap E _) *ᵥ y
  have hf : Continuous f :=
    continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hd : DenseRange fun (u : n → E) i ↦
      algebraMap E (InfiniteAdeleRing E × CompletionsAt E S) (u i) :=
    DenseRange.piMap fun _ ↦ denseRange_algebraMap_prod S
  obtain ⟨u, hu⟩ := hd.exists_mem_open (hU.preimage hf) ⟨z, hz⟩
  refine ⟨u, ?_⟩
  simpa only [f, Set.mem_preimage, dotProduct, mulVec, map_sum, map_mul, Pi.star_apply,
    Matrix.map_apply, algebraMap_star_comm] using hu

variable (S) in
/-- **A value positive at infinity and a unit at `T`.** Let `K` be a matrix over `E` and `z` a
vector over `E_∞ × E_T` with `star z ⬝ᵥ K *ᵥ z = 1`. Then some vector `u` over `E` has
`star u ⬝ᵥ K *ᵥ u` of positive real part under every infinite place and of valuation `1` at
every place of `T`. -/
theorem exists_re_pos_and_valuation_eq_one {n : Type*} [Fintype n] (K : Matrix n n E)
    {z : n → InfiniteAdeleRing E × CompletionsAt E S}
    (hz : star z ⬝ᵥ K.map (algebraMap E _) *ᵥ z = 1) :
    ∃ u : n → E, (∀ v : InfinitePlace E, 0 < (v.embedding (star u ⬝ᵥ K *ᵥ u)).re) ∧
      ∀ w ∈ conjClosure S, w.valuation E (star u ⬝ᵥ K *ᵥ u) = 1 := by
  -- Both conditions define an open set `U` of `E_∞ × E_T` containing `1`.
  let U : Set (InfiniteAdeleRing E × CompletionsAt E S) :=
    Set.univ.pi (fun v ↦ {x | 0 < (InfinitePlace.Completion.extensionEmbedding v x).re}) ×ˢ
      Set.univ.pi fun w ↦ {x | Valued.v x = 1}
  have hU : IsOpen U := by
    refine (isOpen_set_pi Set.finite_univ fun v _ ↦ isOpen_lt continuous_const
      (Complex.continuous_re.comp
        (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous)).prod
      (isOpen_set_pi (@Set.finite_univ _ (finite_conjClosure S).to_subtype) fun w _ ↦ ?_)
    -- The unit sphere of a valued field is open.
    have hset : {x : w.val.adicCompletion E | Valued.v x = 1} =
        {x | Valued.v.restrict x = Valued.v.restrict (1 : w.val.adicCompletion E)} := by
      ext x
      simp
    rw [hset]
    exact Valued.isOpen_sphere _ (by simp)
  obtain ⟨u, hu⟩ := exists_star_dotProduct_mulVec_mem S K hU (z := z) (by
    rw [hz]
    -- The components of `1` are `1`: `E_∞` is a product, and `CompletionsAt.one_apply`.
    exact ⟨fun v _ ↦ (by simp : 0 < (InfinitePlace.Completion.extensionEmbedding v 1).re),
      fun w _ ↦ (congrArg Valued.v (CompletionsAt.one_apply w)).trans (map_one _)⟩)
  refine ⟨u, fun v ↦ by simpa using hu.1 v (Set.mem_univ v), fun w hw ↦ ?_⟩
  -- The component at `w` of the image of `x ∈ E` is its image in the completion at `w`.
  have h := (congrArg Valued.v (CompletionsAt.algebraMap_apply _ ⟨w, hw⟩)).symm.trans
    (hu.2 ⟨w, hw⟩ (Set.mem_univ _))
  rwa [algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation',
    Algebra.algebraMap_self_apply] at h

variable (S) in
/-- **A value positive at infinity and a unit at `T`, from an adelic vector.** Let `K` be a matrix
over `E` and `z` a vector over `E_∞ × 𝔸_f` with `star z ⬝ᵥ K *ᵥ z = 1`. Then some vector `u` over
`E` has `star u ⬝ᵥ K *ᵥ u` of positive real part under every infinite place and of valuation `1`
at every place of `T`. -/
theorem exists_re_pos_and_valuation_eq_one_of_adele {n : Type*} [Fintype n] (K : Matrix n n E)
    {z : n → InfiniteAdeleRing E × 𝔸ᶠ[E]} (hz : star z ⬝ᵥ K.map (algebraMap E _) *ᵥ z = 1) :
    ∃ u : n → E, (∀ v : InfinitePlace E, 0 < (v.embedding (star u ⬝ᵥ K *ᵥ u)).re) ∧
      ∀ w ∈ conjClosure S, w.valuation E (star u ⬝ᵥ K *ᵥ u) = 1 := by
  -- Restricting `z` to `E_∞ × E_T` keeps the value `1`.
  let r : InfiniteAdeleRing E × 𝔸ᶠ[E] →+* InfiniteAdeleRing E × CompletionsAt E S :=
    (RingHom.id _).prodMap (restrict S)
  have hr_star (a : InfiniteAdeleRing E × 𝔸ᶠ[E]) : r (star a) = star (r a) :=
    Prod.ext rfl (restrict_star a.2)
  have hr_alg (x : E) : r (algebraMap E _ x) = algebraMap E _ x :=
    Prod.ext rfl (algebraMap_def x).symm
  refine exists_re_pos_and_valuation_eq_one S K (z := fun i ↦ r (z i)) ?_
  simpa only [dotProduct, mulVec, map_sum, map_mul, Matrix.map_apply, Pi.star_apply, hr_star,
    hr_alg, map_one] using congrArg r hz

end CompletionsAt

/-- **`E_∞ × E_T` is a finite product of fields**: the product of the infinite completions and of
the completions at the places of `T = S ∪ conj S`. -/
theorem CompletionsAt.exists_ringEquiv_pi {E : Type u} [Field E] [NumberField E] [IsCMField E]
    (S : Finset (HeightOneSpectrum (𝓞 E))) :
    ∃ (I : Type u) (_ : Finite I) (L : I → Type u) (_ : ∀ i, Field (L i)),
      Nonempty (InfiniteAdeleRing E × CompletionsAt E S ≃+* ∀ i, L i) := by
  have := (finite_conjClosure S).to_subtype
  let L : InfinitePlace E ⊕ ↥(conjClosure S) → Type u :=
    Sum.elim (fun w ↦ w.Completion) (fun w ↦ w.val.adicCompletion E)
  let hL (i) : Field (L i) := Sum.rec (motive := fun i ↦ Field (L i))
    (fun w ↦ (inferInstance : Field w.Completion))
    (fun w ↦ (inferInstance : Field (w.val.adicCompletion E))) i
  exact ⟨_, inferInstance, L, hL,
    ⟨((RingEquiv.refl _).prodCongr (equivPi S)).trans (RingEquiv.sumPiEquivProdPi L).symm⟩⟩

end NumberField.IsCMField
