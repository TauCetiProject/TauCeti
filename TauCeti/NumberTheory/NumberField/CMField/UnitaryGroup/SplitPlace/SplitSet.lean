/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Product
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Star

/-!
# The finite adelic unitary group over a set of places disjoint from its conjugate

Let `E` be a CM field with finite adeles `𝔸_f`, `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group
(`TauCeti.finiteAdelicUnitaryGroup`), and `S` a finite set of finite places of `E` containing no
conjugate `conj v` of any of its places `v` (`IsDedekindDomain.HeightOneSpectrum.conjPlace`). Write
`E_S = ∏_{v ∈ S} E_v`. This file constructs the homomorphism

`ι_S : GL_n(E_S) → G_f`,

whose value at `g` has component `g_v` at each `v ∈ S`, the inverse transpose of the conjugate of
`g_v` at `conj v`, and `1` at every other place. With `y ∈ GL_n(𝔸_f)` the element with components
`g` at `S` and `1` elsewhere (`IsDedekindDomain.FiniteAdeleRing.extendByOneGL`), it is
`ι_S(g) = y (y*)⁻¹`: the adjoint `y*` is trivial at `S`, so it commutes with `y`, and `y (y*)⁻¹` is
then unitary (`MonoidHom.mulStarInv`). For `S = {w}` this is the embedding `ι_w` at the split place
`w` (`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`).

The map `ι_S` is a section of the restriction `GL_n(𝔸_f) → GL_n(E_S)` on `G_f`: every `g` is the
restriction to `S` of a point of `G_f` supported on `S ∪ conj S`, and every point of `G_f` supported
on `S ∪ conj S` is `ι_S` of its restriction to `S`; the second statement is transported from
the embedding at finitely many split places (`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlaces`),
which `ι_S` is up to `GL_n(E_S) ≃ ∏_{v ∈ S} GL_n(E_v)`. It is how a local statement about
`GL_n(E_S)` is read off from one about `G_f`, such as the action of `G_f` on theta data at `S`.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.ofSplitSet E ι hS hS'`: the homomorphism `ι_S : GL_n(E_S) → G_f`
  for a finite set `S` of places (`hS`) disjoint from its conjugate (`hS'`).

## Main results

* `IsDedekindDomain.FiniteAdeleRing.commute_extendByOneGL_star`: the element of `GL_n(𝔸_f)` with
  components `a` at `S` and `1` elsewhere commutes with the adjoint of any other such element.
* `TauCeti.finiteAdelicUnitaryGroup.map_restrictAt_ofSplitSet`,
  `TauCeti.finiteAdelicUnitaryGroup.ofSplitSet_injective`: the restriction of `ι_S(g)` to `S` is
  `g`, so `ι_S` is injective.
* `TauCeti.finiteAdelicUnitaryGroup.continuous_ofSplitSet`: `ι_S` is continuous.
* `TauCeti.finiteAdelicUnitaryGroup.proj_ofSplitSet`,
  `TauCeti.finiteAdelicUnitaryGroup.proj_conjPlace_ofSplitSet`,
  `TauCeti.finiteAdelicUnitaryGroup.proj_ofSplitSet_of_notMem`: the components of `ι_S(g)`.
* `TauCeti.finiteAdelicUnitaryGroup.ofSplitSet_eq_ofSplitPlaces`: `ι_S` is the embedding
  `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlaces` at the family of the places of `S`, read through
  `GL_n(E_S) ≃ ∏_{v ∈ S} GL_n(E_v)`.
* `TauCeti.finiteAdelicUnitaryGroup.ofSplitSet_map_restrictAt`,
  `TauCeti.finiteAdelicUnitaryGroup.range_ofSplitSet`: a point of `G_f` supported on `S ∪ conj S` is
  `ι_S` of its restriction to `S`, and the image of `ι_S` is the subgroup of these points.
* `TauCeti.finiteAdelicUnitaryGroup.cutGL_indicatorOne_ofSplitSet`: the cut of `ι_S(g)` along the
  indicator of `S` is the element with components `g` at `S` and `1` elsewhere.
* `TauCeti.finiteAdelicUnitaryGroup.det_ofSplitSet`: `det ι_S(g) = t (t*)⁻¹` for the finite idele
  `t` with components `det g` at `S` and `1` elsewhere.
* `TauCeti.finiteAdelicUnitaryGroup.ofSplitSet_mem_supportedOn`,
  `TauCeti.finiteAdelicUnitaryGroup.ofSplitSet_mem_integralOn_compl`: `ι_S(g)` is supported on
  `S ∪ conj S`, and so integral away from it.

## Attribution

The lift of a matrix at the places of `S` to a point of `G_f` supported on `S ∪ conj S` is adapted
from `SplitTameChar.exists_atPlaces_eq` in `src/Lib/ClassField/HeckeCharacter/TameModulus.lean`,
used in `src/New/Determinant/Exchange/EquivariantDifference.lean`, of the Riemann Hypothesis
project of the Lean community
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit `bc0e48a9c6`),
which descends from grh-lean (https://github.com/lsernau/grh-lean). The formalization here, through
the factorisation `ι_S(g) = y (y*)⁻¹`, follows `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing Matrix
  NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace IsDedekindDomain.FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {S : Set (HeightOneSpectrum (𝓞 E))} (hS : S.Finite)

/-- The adjoint of the element of `GL_n(𝔸_f)` with components `g` at `S` and `1` elsewhere is `1`
at every place whose conjugate is not in `S`. -/
@[simp]
theorem map_proj_star_extendByOneGL_of_conjPlace_notMem {u : HeightOneSpectrum (𝓞 E)}
    (hu : u.conjPlace ∉ S) (g : GL ι (∀ v : S, v.val.adicCompletion E)) :
    GeneralLinearGroup.map (FiniteAdeleRing.proj E u : _ →+* u.adicCompletion E)
      (star (extendByOneGL hS g)) = 1 := by
  rw [← conjPlace_conjPlace u]
  exact map_proj_conjPlace_star_eq_one (map_proj_extendByOneGL_of_notMem hS g hu)

/-- If `S` contains no conjugate of its places, the element of `GL_n(𝔸_f)` with components `a` at
`S` and `1` elsewhere commutes with the adjoint of the element with components `b` at `S` and `1`
elsewhere, which is trivial at `S`. -/
theorem commute_extendByOneGL_star (hS' : ∀ v ∈ S, v.conjPlace ∉ S)
    (a b : GL ι (∀ v : S, v.val.adicCompletion E)) :
    Commute (extendByOneGL hS a) (star (extendByOneGL hS b)) :=
  commute_of_forall_map_proj_eq_one_or fun u ↦ by
    by_cases hu : u ∈ S
    · exact Or.inr (map_proj_star_extendByOneGL_of_conjPlace_notMem hS (hS' u hu) b)
    · exact Or.inl (map_proj_extendByOneGL_of_notMem hS a hu)

end IsDedekindDomain.FiniteAdeleRing

namespace IsDedekindDomain.HeightOneSpectrum

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The places of `S` together with their conjugates, as a union of pairs `{v, conj v}`. -/
theorem iUnion_pair_conjPlace (S : Set (HeightOneSpectrum (𝓞 E))) :
    (⋃ v : S, ({v.val, v.val.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))) =
      S ∪ conjPlace ⁻¹' S := by
  rw [Set.iUnion_insert_eq_range_union_iUnion, Set.iUnion_singleton_eq_range, Subtype.range_val,
    ← Set.image_eq_range, (Function.Involutive.image_eq_preimage_symm conjPlace_conjPlace)]

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {S : Set (HeightOneSpectrum (𝓞 E))}

variable (E ι) in
/-- The **embedding `ι_S : GL_n(E_S) → G_f`** for a finite set `S` of finite places containing no
conjugate of its places: `ι_S(g)` has component `g_v` at `v ∈ S`, the inverse transpose of the
conjugate of `g_v` at `conj v`, and `1` at every other place. It is `y (y*)⁻¹` for the element
`y = extendByOneGL hS g` of `GL_n(𝔸_f)` with components `g` at `S` and `1` elsewhere
(`coe_ofSplitSet`). -/
def ofSplitSet (hS : S.Finite) (hS' : ∀ v ∈ S, v.conjPlace ∉ S) :
    GL ι (∀ v : S, v.val.adicCompletion E) →* finiteAdelicUnitaryGroup E ι :=
  (extendByOneGL hS).mulStarInv (commute_extendByOneGL_star hS hS')

variable (hS : S.Finite) (hS' : ∀ v ∈ S, v.conjPlace ∉ S)

/-- `ι_S(g) = y (y*)⁻¹` for the element `y` of `GL_n(𝔸_f)` with components `g` at `S` and `1`
elsewhere. -/
theorem coe_ofSplitSet (g : GL ι (∀ v : S, v.val.adicCompletion E)) :
    (ofSplitSet E ι hS hS' g : GL ι 𝔸ᶠ[E]) =
      extendByOneGL hS g * (star (extendByOneGL hS g))⁻¹ :=
  MonoidHom.coe_mulStarInv_apply _ _ g

/-- At a place whose conjugate is not in `S`, `ι_S(g)` has the component of the element of
`GL_n(𝔸_f)` with components `g` at `S` and `1` elsewhere. -/
theorem map_proj_ofSplitSet_of_conjPlace_notMem {u : HeightOneSpectrum (𝓞 E)}
    (hu : u.conjPlace ∉ S) (g : GL ι (∀ v : S, v.val.adicCompletion E)) :
    GeneralLinearGroup.map (FiniteAdeleRing.proj E u : _ →+* u.adicCompletion E)
        (ofSplitSet E ι hS hS' g : GL ι 𝔸ᶠ[E]) =
      GeneralLinearGroup.map (FiniteAdeleRing.proj E u : _ →+* u.adicCompletion E)
        (extendByOneGL hS g) := by
  rw [coe_ofSplitSet, map_mul, map_inv, map_proj_star_extendByOneGL_of_conjPlace_notMem hS hu,
    inv_one, mul_one]

/-- **The restriction of `ι_S(g)` to `S` is `g`.** -/
@[simp]
theorem map_restrictAt_ofSplitSet (g : GL ι (∀ v : S, v.val.adicCompletion E)) :
    GeneralLinearGroup.map (restrictAt E S) (ofSplitSet E ι hS hS' g : GL ι 𝔸ᶠ[E]) = g := by
  rw [coe_ofSplitSet, map_mul, map_inv, map_restrictAt_extendByOneGL,
    map_restrictAt_eq_one fun v hv ↦ map_proj_star_extendByOneGL_of_conjPlace_notMem hS
      (hS' v hv) g, inv_one, mul_one]

/-- `ι_S` is injective: restricting to `S` recovers `g`. -/
theorem ofSplitSet_injective : Function.Injective (ofSplitSet E ι hS hS') := fun g h hgh ↦ by
  rw [← map_restrictAt_ofSplitSet hS hS' g, hgh, map_restrictAt_ofSplitSet]

/-- `ι_S` is continuous. -/
@[fun_prop]
theorem continuous_ofSplitSet : Continuous (ofSplitSet E ι hS hS') := by
  have hy := continuous_extendByOneGL (K := E) (ι := ι) hS
  exact continuous_induced_rng.2 <|
    (continuous_congr (coe_ofSplitSet hS hS')).2 (hy.mul hy.star.inv)

/-- The component of `ι_S(g)` at a place `v ∈ S` is the component `g_v` of `g`. -/
@[simp]
theorem proj_ofSplitSet (g : GL ι (∀ v : S, v.val.adicCompletion E)) (v : S) :
    proj E ι v.val (ofSplitSet E ι hS hS' g) =
      GeneralLinearGroup.map (Pi.evalRingHom (fun w : S ↦ w.val.adicCompletion E) v) g := by
  rw [proj_eq_map, map_proj_ofSplitSet_of_conjPlace_notMem hS hS' (hS' v v.property),
    map_proj_extendByOneGL_of_mem hS _ v.property]

/-- The component of `ι_S(g)` at the conjugate of a place `v ∈ S` is `(σ(g_v)⁻¹)ᵀ`, for the
isomorphism `σ : E_v ≃ E_{conj v}` extending the conjugation of `E`. -/
@[simp]
theorem proj_conjPlace_ofSplitSet (g : GL ι (∀ v : S, v.val.adicCompletion E)) (v : S) :
    proj E ι v.val.conjPlace (ofSplitSet E ι hS hS' g) =
      GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map
        (adicCompletionCongr v.val v.val.conjPlace (complexConj E).toRingEquiv
          (valuation_conjPlace v.val) : v.val.adicCompletion E →+* v.val.conjPlace.adicCompletion E)
        (GeneralLinearGroup.map (Pi.evalRingHom (fun w : S ↦ w.val.adicCompletion E) v) g)) := by
  rw [proj_conjPlace, proj_ofSplitSet]

/-- The component of `ι_S(g)` at a place outside `S ∪ conj S` is `1`. -/
@[simp]
theorem proj_ofSplitSet_of_notMem {u : HeightOneSpectrum (𝓞 E)}
    (hu : u ∉ S ∪ conjPlace ⁻¹' S) (g : GL ι (∀ v : S, v.val.adicCompletion E)) :
    proj E ι u (ofSplitSet E ι hS hS' g) = 1 := by
  obtain ⟨huS, huc⟩ : u ∉ S ∧ u.conjPlace ∉ S := by simpa [not_or] using hu
  rw [proj_eq_map, map_proj_ofSplitSet_of_conjPlace_notMem hS hS' huc,
    map_proj_extendByOneGL_of_notMem hS g huS]

/-- **`ι_S(g)` is supported on `S ∪ conj S`.** -/
theorem ofSplitSet_mem_supportedOn (g : GL ι (∀ v : S, v.val.adicCompletion E)) :
    ofSplitSet E ι hS hS' g ∈ supportedOn E ι (S ∪ conjPlace ⁻¹' S) :=
  mem_supportedOn_iff.2 fun _ hu ↦ proj_ofSplitSet_of_notMem hS hS' hu g

/-- `ι_S(g)` is integral at every place outside `S ∪ conj S`. -/
theorem ofSplitSet_mem_integralOn_compl (g : GL ι (∀ v : S, v.val.adicCompletion E)) :
    ofSplitSet E ι hS hS' g ∈ integralOn E ι (S ∪ conjPlace ⁻¹' S)ᶜ :=
  supportedOn_le_integralOn_compl _ (ofSplitSet_mem_supportedOn hS hS' g)

/-- **`ι_S` is the embedding at the split places of `S`**: `ι_S(g) = ι_w((g_v)_{v ∈ S})` for the
family `w` of the places of `S` (`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlaces`). -/
theorem ofSplitSet_eq_ofSplitPlaces [Fintype S] (g : GL ι (∀ v : S, v.val.adicCompletion E)) :
    ofSplitSet E ι hS hS' g = ofSplitPlaces E ι Subtype.val_injective
      (fun v w h ↦ hS' v v.property (h ▸ w.property)) (GeneralLinearGroup.piEquiv _ g) := by
  refine (ofSplitPlaces_proj_of_mem_supportedOn Subtype.val_injective
    (fun v w h ↦ hS' v v.property (h ▸ w.property))
    ((iUnion_pair_conjPlace S).symm ▸ ofSplitSet_mem_supportedOn hS hS' g)).symm.trans ?_
  exact congrArg _ (funext fun v ↦ (proj_ofSplitSet hS hS' g v).trans
    (GeneralLinearGroup.piEquiv_apply_eq_map_eval _ g v).symm)

/-- **A point `x` of `G_f` supported on `S ∪ conj S` is `ι_S` of its restriction to `S`.** -/
theorem ofSplitSet_map_restrictAt {x : finiteAdelicUnitaryGroup E ι}
    (hx : x ∈ supportedOn E ι (S ∪ conjPlace ⁻¹' S)) :
    ofSplitSet E ι hS hS' (GeneralLinearGroup.map (restrictAt E S) (x : GL ι 𝔸ᶠ[E])) = x := by
  have := hS.fintype
  rw [ofSplitSet_eq_ofSplitPlaces]
  refine (congrArg _ (funext fun v ↦ ?_)).trans (ofSplitPlaces_proj_of_mem_supportedOn
    Subtype.val_injective (fun v w h ↦ hS' v v.property (h ▸ w.property))
    ((iUnion_pair_conjPlace S).symm ▸ hx))
  rw [proj_eq_map]
  exact GeneralLinearGroup.ext fun i j ↦ by simp [GeneralLinearGroup.map_apply, restrictAt_apply]

/-- **The image of `ι_S`** is the subgroup of the points of `G_f` supported on `S ∪ conj S`. -/
theorem range_ofSplitSet : (ofSplitSet E ι hS hS').range = supportedOn E ι (S ∪ conjPlace ⁻¹' S) :=
  le_antisymm (by rintro _ ⟨g, rfl⟩; exact ofSplitSet_mem_supportedOn hS hS' g)
    fun x hx ↦ ⟨_, ofSplitSet_map_restrictAt hS hS' hx⟩

/-- **The cut of `ι_S(g)` along the indicator of `S`** is the element of `GL_n(𝔸_f)` with
components `g` at `S` and `1` elsewhere. -/
@[simp]
theorem cutGL_indicatorOne_ofSplitSet (g : GL ι (∀ v : S, v.val.adicCompletion E)) :
    (isIdempotentElem_indicatorOne S).cutGL (ofSplitSet E ι hS hS' g : GL ι 𝔸ᶠ[E]) =
      extendByOneGL hS g := by
  rw [cutGL_indicatorOne_eq_extendByOneGL hS, map_restrictAt_ofSplitSet]

/-- **The determinant of `ι_S(g)`** is `t (t*)⁻¹` for the finite idele `t` with components `det g`
at `S` and `1` elsewhere. -/
theorem det_ofSplitSet (g : GL ι (∀ v : S, v.val.adicCompletion E)) :
    GeneralLinearGroup.det (ofSplitSet E ι hS hS' g : GL ι 𝔸ᶠ[E]) =
      extendByOneUnits hS (GeneralLinearGroup.det g) *
        (star (extendByOneUnits hS (GeneralLinearGroup.det g)))⁻¹ := by
  rw [coe_ofSplitSet, map_mul, map_inv, GeneralLinearGroup.det_star, det_extendByOneGL]

end TauCeti.finiteAdelicUnitaryGroup
