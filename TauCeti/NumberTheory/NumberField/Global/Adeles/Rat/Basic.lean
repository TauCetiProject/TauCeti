/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.NumberTheory.NumberField.Global.Adeles.InfinitePlace
import TauCeti.NumberTheory.NumberField.Global.Places.Connected

/-!
# The adele ring of `ℚ`

The only infinite place of `ℚ` is real, so the adele ring of `ℚ` is the product of `ℝ` and the
finite adele ring `𝔸_f`. The finite adeles are those of any Dedekind domain `R` with fraction field
`ℚ`, for instance `ℤ` or `𝓞 ℚ`.

## Main definitions

* `NumberField.InfiniteAdeleRing.ratContinuousAlgEquiv`: the isomorphism `ℚ_∞ ≃ ℝ` of topological
  `ℚ`-algebras.
* `NumberField.AdeleRing.ratRealComponent`: the real component `𝔸 → ℝ` for `ℚ`.
* `NumberField.AdeleRing.ratEquiv`: the ring isomorphism `𝔸 ≃ ℝ × 𝔸_f` for `ℚ`.

## Main results

* `NumberField.InfiniteAdeleRing.coe_ratContinuousAlgEquiv_symm`: the inverse of `ℚ_∞ ≃ ℝ` is the
  inclusion `TauCeti.infiniteAdeleOfReal ℚ` of the real infinite adeles.
* `NumberField.AdeleRing.ratEquiv_algebraMap`: the isomorphism is diagonal on `ℚ`.
* `NumberField.AdeleRing.continuous_ratEquiv`, `NumberField.AdeleRing.continuous_ratEquiv_symm`: the
  isomorphism is a homeomorphism.
-/

public noncomputable section

open IsDedekindDomain

namespace NumberField.InfiniteAdeleRing

/-- The infinite adele ring of `ℚ` is `ℝ`, as a topological `ℚ`-algebra: the only infinite place of
`ℚ` is real. -/
def ratContinuousAlgEquiv : InfiniteAdeleRing ℚ ≃A[ℚ] ℝ :=
  -- `realContinuousAlgEquiv` uses the algebra structure of a completion over its ground field,
  -- which is found here for a general field. Over `ℚ`, instance search would instead find the
  -- structure of a division ring of characteristic zero, which does not unify with it.
  let inst (K : Type) [Field K] (w : InfinitePlace K) : Algebra K w.Completion := inferInstance
  let : Algebra ℚ Rat.infinitePlace.Completion := inst ℚ _
  let r := InfinitePlace.Completion.realContinuousAlgEquiv Rat.isReal_infinitePlace
    (Subsingleton.elim _ _)
  let e : InfiniteAdeleRing ℚ ≃+* ℝ :=
    (RingEquiv.piUnique _).trans r.symm.toAlgEquiv.toRingEquiv
  { __ := AlgEquiv.ofCommutes (R := ℚ) e e.toRingHom.map_rat_algebraMap
    continuous_toFun := r.symm.continuous.comp (continuous_apply _)
    continuous_invFun := (Homeomorph.piUnique _).symm.continuous.comp r.continuous }

/-- The isomorphism `ℚ_∞ ≃ ℝ` is the real completion embedding at the unique infinite place. -/
@[simp]
theorem ratContinuousAlgEquiv_apply (x : InfiniteAdeleRing ℚ) :
    ratContinuousAlgEquiv x =
      InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
        (x Rat.infinitePlace) :=
  -- By definition the left side is the inverse of `realContinuousAlgEquiv` at the value of `x` at
  -- the default place, and this place is `Rat.infinitePlace` by definition. After unfolding, `rw`
  -- with `ContinuousAlgEquiv.coe_mk` fails: the term is not type-correct at the transparency `rw`
  -- uses.
  InfinitePlace.Completion.realContinuousAlgEquiv_symm_apply _ _ _

/-- The inverse of `ℚ_∞ ≃ ℝ` is the inclusion `ℝ → ℚ_∞` of the real infinite adeles. -/
@[simp]
theorem coe_ratContinuousAlgEquiv_symm :
    ⇑ratContinuousAlgEquiv.symm = TauCeti.infiniteAdeleOfReal ℚ := by
  ext1 r
  rw [ContinuousAlgEquiv.symm_apply_eq, ratContinuousAlgEquiv_apply,
    TauCeti.infiniteAdeleOfReal_apply,
    InfinitePlace.Completion.extensionEmbeddingOfIsReal_ofReal]

end NumberField.InfiniteAdeleRing

namespace NumberField.AdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]

/-- The real component of a rational adele, using the unique infinite place of `ℚ`. -/
def ratRealComponent : AdeleRing R ℚ →+* ℝ :=
  (InfiniteAdeleRing.ratContinuousAlgEquiv : InfiniteAdeleRing ℚ →+* ℝ).comp (RingHom.fst _ _)

/-- The real component is the real completion embedding at the unique infinite place. -/
theorem ratRealComponent_apply (a : AdeleRing R ℚ) :
    ratRealComponent a =
      InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
        (a.1 Rat.infinitePlace) := by
  rw [ratRealComponent, RingHom.comp_apply, RingHom.coe_fst, RingHom.coe_coe,
    InfiniteAdeleRing.ratContinuousAlgEquiv_apply]

/-- The adele ring of `ℚ` is `ℝ × 𝔸_f`, by the real component and the finite part: the only infinite
place of `ℚ` is real. -/
def ratEquiv : AdeleRing R ℚ ≃+* ℝ × FiniteAdeleRing R ℚ :=
  RingEquiv.prodCongr
    InfiniteAdeleRing.ratContinuousAlgEquiv.toAlgEquiv.toRingEquiv (RingEquiv.refl _)

/-- The isomorphism `𝔸 ≃ ℝ × 𝔸_f` is the product of `ℚ_∞ ≃ ℝ` and the identity of `𝔸_f`. -/
theorem coe_ratEquiv :
    ⇑(ratEquiv (R := R)) = Prod.map InfiniteAdeleRing.ratContinuousAlgEquiv id :=
  (rfl)

/-- The inverse of `𝔸 ≃ ℝ × 𝔸_f` is the product of `ℝ ≃ ℚ_∞` and the identity of `𝔸_f`. -/
theorem coe_ratEquiv_symm :
    ⇑(ratEquiv (R := R)).symm = Prod.map InfiniteAdeleRing.ratContinuousAlgEquiv.symm id :=
  (rfl)

/-- The first coordinate of `𝔸 ≃ ℝ × 𝔸_f` is the real component. -/
@[simp]
theorem ratEquiv_fst (x : AdeleRing R ℚ) : (ratEquiv x).1 = ratRealComponent x := by
  rw [coe_ratEquiv, Prod.map_fst, InfiniteAdeleRing.ratContinuousAlgEquiv_apply,
    ratRealComponent_apply]

/-- The second coordinate of `𝔸 ≃ ℝ × 𝔸_f` is the finite part. -/
@[simp]
theorem ratEquiv_snd (x : AdeleRing R ℚ) : (ratEquiv x).2 = x.2 := by
  rw [coe_ratEquiv, Prod.map_snd, id]

/-- The isomorphism `𝔸 ≃ ℝ × 𝔸_f` is diagonal on `ℚ`. -/
@[simp]
theorem ratEquiv_algebraMap (q : ℚ) :
    ratEquiv (algebraMap ℚ (AdeleRing R ℚ) q) =
      ((q : ℝ), algebraMap ℚ (FiniteAdeleRing R ℚ) q) :=
  Prod.ext (by rw [ratEquiv_fst, RingHom.map_rat_algebraMap, eq_ratCast])
    (by rw [ratEquiv_snd, algebraMap_snd_def])

/-- The infinite component of the adele with coordinates `(r, a)` corresponds to `r` under the
identification of the completion of `ℚ` at its infinite place with `ℝ`. -/
@[simp]
theorem ratEquiv_symm_fst (p : ℝ × FiniteAdeleRing R ℚ) :
    (ratEquiv.symm p).1 Rat.infinitePlace =
      (InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace).symm p.1 := by
  rw [coe_ratEquiv_symm, Prod.map_fst, InfiniteAdeleRing.coe_ratContinuousAlgEquiv_symm,
    TauCeti.infiniteAdeleOfReal_apply, IsometryEquiv.eq_symm_apply, InfinitePlace.Completion.isometryEquivRealOfIsReal_apply,
    InfinitePlace.Completion.extensionEmbeddingOfIsReal_ofReal]

/-- The finite part of the adele with coordinates `(r, a)` is `a`. -/
@[simp]
theorem ratEquiv_symm_snd (p : ℝ × FiniteAdeleRing R ℚ) : (ratEquiv.symm p).2 = p.2 := by
  rw [coe_ratEquiv_symm, Prod.map_snd, id]

/-- The real component of a rational adele is continuous. -/
@[fun_prop]
theorem continuous_ratRealComponent : Continuous (ratRealComponent (R := R)) :=
  (InfiniteAdeleRing.ratContinuousAlgEquiv.continuous.comp continuous_fst).congr fun a ↦ by
    rw [Function.comp_apply, InfiniteAdeleRing.ratContinuousAlgEquiv_apply, ratRealComponent_apply]

/-- The isomorphism `𝔸 ≃ ℝ × 𝔸_f` is continuous. -/
@[fun_prop]
theorem continuous_ratEquiv : Continuous (ratEquiv (R := R)) := by
  rw [coe_ratEquiv]
  exact InfiniteAdeleRing.ratContinuousAlgEquiv.continuous.prodMap continuous_id

/-- The inverse of the isomorphism `𝔸 ≃ ℝ × 𝔸_f` is continuous. -/
@[fun_prop]
theorem continuous_ratEquiv_symm : Continuous (ratEquiv (R := R)).symm := by
  rw [coe_ratEquiv_symm]
  exact InfiniteAdeleRing.ratContinuousAlgEquiv.symm.continuous.prodMap continuous_id

end NumberField.AdeleRing
