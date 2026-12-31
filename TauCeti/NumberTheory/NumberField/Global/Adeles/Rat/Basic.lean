/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real

/-!
# The adele ring of `ℚ`

The only infinite place of `ℚ` is real, so the adele ring of `ℚ` is the product of `ℝ` and the
finite adele ring `𝔸_f`. The finite adeles are those of any Dedekind domain `R` with fraction field
`ℚ`, for instance `ℤ` or `𝓞 ℚ`.

## Main definitions

* `NumberField.InfiniteAdeleRing.ratEquiv`: the isomorphism `ℚ_∞ ≃ ℝ` of topological `ℚ`-algebras.
* `NumberField.AdeleRing.ratRealComponent`: the real component `𝔸 → ℝ` for `ℚ`.
* `NumberField.AdeleRing.ratEquiv`: the ring isomorphism `𝔸 ≃ ℝ × 𝔸_f` for `ℚ`.

## Main results

* `NumberField.AdeleRing.ratEquiv_algebraMap`: the isomorphism is diagonal on `ℚ`.
* `NumberField.AdeleRing.continuous_ratEquiv`, `NumberField.AdeleRing.continuous_ratEquiv_symm`: the
  isomorphism is a homeomorphism.
-/

public noncomputable section

open IsDedekindDomain

namespace NumberField.InfiniteAdeleRing

-- `realContinuousAlgEquiv` is stated for the `ℚ`-algebra structure of the completion, and not for
-- the structure `DivisionRing.toRatAlgebra` that instance search finds first.
attribute [-instance] DivisionRing.toRatAlgebra in
/-- The infinite adele ring of `ℚ` is `ℝ`, because the only infinite place of `ℚ` is real. -/
def ratEquiv : InfiniteAdeleRing ℚ ≃A[ℚ] ℝ :=
  let e : InfiniteAdeleRing ℚ ≃+* Rat.infinitePlace.Completion :=
    RingEquiv.piUnique fun w : InfinitePlace ℚ ↦ w.Completion
  let h : InfiniteAdeleRing ℚ ≃ₜ Rat.infinitePlace.Completion :=
    Homeomorph.piUnique fun w : InfinitePlace ℚ ↦ w.Completion
  let ev : InfiniteAdeleRing ℚ ≃A[ℚ] Rat.infinitePlace.Completion :=
    { toAlgEquiv := AlgEquiv.ofCommutes (R := ℚ) (e := e) (RingHom.map_rat_algebraMap e.toRingHom)
      continuous_toFun := h.continuous
      continuous_invFun := h.symm.continuous }
  ev.trans (InfinitePlace.Completion.realContinuousAlgEquiv Rat.isReal_infinitePlace
    (Subsingleton.elim _ _)).symm

/-- The isomorphism `ℚ_∞ ≃ ℝ` is the real completion embedding at the infinite place. -/
@[simp]
theorem ratEquiv_apply (a : InfiniteAdeleRing ℚ) :
    ratEquiv a = InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
      (a Rat.infinitePlace) :=
  -- By definition `ratEquiv` evaluates at the infinite place and then applies the inverse of
  -- `realContinuousAlgEquiv`.
  InfinitePlace.Completion.realContinuousAlgEquiv_symm_apply Rat.isReal_infinitePlace
    (Subsingleton.elim _ _) (a Rat.infinitePlace)

/-- The infinite adele of `ℚ` corresponding to `r` is the real number `r` in the completion of `ℚ`
at its infinite place. -/
@[simp]
theorem ratEquiv_symm_apply (r : ℝ) :
    ratEquiv.symm r Rat.infinitePlace = InfinitePlace.Completion.ofReal Rat.infinitePlace r := by
  rw [← InfinitePlace.Completion.ofReal_extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
    (ratEquiv.symm r Rat.infinitePlace), ← ratEquiv_apply, ContinuousAlgEquiv.apply_symm_apply]

end NumberField.InfiniteAdeleRing

namespace NumberField.AdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ]

/-- The real component of a rational adele, using the unique infinite place of `ℚ`. -/
def ratRealComponent : AdeleRing R ℚ →+* ℝ :=
  (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace).comp
    ((Pi.evalRingHom (fun w : InfinitePlace ℚ ↦ w.Completion) Rat.infinitePlace).comp
      (RingHom.fst _ _))

/-- The real component is the real completion embedding at the unique infinite place. -/
theorem ratRealComponent_apply (a : AdeleRing R ℚ) :
    ratRealComponent a =
      InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
        (a.1 Rat.infinitePlace) :=
  (rfl)

/-- The adele ring of `ℚ` is `ℝ × 𝔸_f`, by the real component and the finite part: the only infinite
place of `ℚ` is real. -/
def ratEquiv : AdeleRing R ℚ ≃+* ℝ × FiniteAdeleRing R ℚ :=
  RingEquiv.prodCongr InfiniteAdeleRing.ratEquiv.toAlgEquiv.toRingEquiv (RingEquiv.refl _)

/-- The first coordinate of `𝔸 ≃ ℝ × 𝔸_f` is the real component. -/
@[simp]
theorem ratEquiv_fst (x : AdeleRing R ℚ) : (ratEquiv x).1 = ratRealComponent x := by
  rw [ratEquiv, RingEquiv.coe_prodCongr, Prod.map_fst, ratRealComponent_apply,
    AlgEquiv.coe_toRingEquiv, ContinuousAlgEquiv.coe_toAlgEquiv, InfiniteAdeleRing.ratEquiv_apply]

/-- The second coordinate of `𝔸 ≃ ℝ × 𝔸_f` is the finite part. -/
@[simp]
theorem ratEquiv_snd (x : AdeleRing R ℚ) : (ratEquiv x).2 = x.2 := by
  rw [ratEquiv, RingEquiv.coe_prodCongr, Prod.map_snd, RingEquiv.refl_apply]

/-- The isomorphism `𝔸 ≃ ℝ × 𝔸_f` is diagonal on `ℚ`. -/
@[simp]
theorem ratEquiv_algebraMap (q : ℚ) :
    ratEquiv (algebraMap ℚ (AdeleRing R ℚ) q) =
      ((q : ℝ), algebraMap ℚ (FiniteAdeleRing R ℚ) q) :=
  Prod.ext (by rw [ratEquiv_fst, RingHom.map_rat_algebraMap, eq_ratCast])
    (by rw [ratEquiv_snd, algebraMap_snd_def])

/-- The infinite component of the adele with coordinates `(r, a)` is the real number `r` in the
completion of `ℚ` at its infinite place. -/
@[simp]
theorem ratEquiv_symm_fst (p : ℝ × FiniteAdeleRing R ℚ) :
    (ratEquiv.symm p).1 Rat.infinitePlace =
      InfinitePlace.Completion.ofReal Rat.infinitePlace p.1 := by
  rw [← InfinitePlace.Completion.ofReal_extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
    ((ratEquiv.symm p).1 Rat.infinitePlace), ← ratRealComponent_apply, ← ratEquiv_fst,
    RingEquiv.apply_symm_apply]

/-- The finite part of the adele with coordinates `(r, a)` is `a`. -/
@[simp]
theorem ratEquiv_symm_snd (p : ℝ × FiniteAdeleRing R ℚ) : (ratEquiv.symm p).2 = p.2 := by
  rw [← ratEquiv_snd, RingEquiv.apply_symm_apply]

/-- The real component of a rational adele is continuous. -/
@[fun_prop]
theorem continuous_ratRealComponent : Continuous (ratRealComponent (R := R)) :=
  (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
    Rat.isReal_infinitePlace).continuous.comp
      ((continuous_apply Rat.infinitePlace).comp continuous_fst)

/-- The isomorphism `𝔸 ≃ ℝ × 𝔸_f` is continuous. -/
@[fun_prop]
theorem continuous_ratEquiv : Continuous (ratEquiv (R := R)) :=
  (continuous_ratRealComponent.prodMk continuous_snd).congr fun x ↦
    Prod.ext (ratEquiv_fst x).symm (ratEquiv_snd x).symm

/-- The inverse of the isomorphism `𝔸 ≃ ℝ × 𝔸_f` is continuous. -/
@[fun_prop]
theorem continuous_ratEquiv_symm : Continuous (ratEquiv (R := R)).symm := by
  refine Continuous.prodMk (f := fun p ↦ (ratEquiv.symm p).1) (g := fun p ↦ (ratEquiv.symm p).2)
    (continuous_pi fun v ↦ ?_) ?_
  · obtain rfl : v = Rat.infinitePlace := Subsingleton.elim _ _
    exact ((InfinitePlace.Completion.continuous_ofReal _).comp continuous_fst).congr
      fun p ↦ (ratEquiv_symm_fst p).symm
  · exact continuous_snd.congr fun p ↦ (ratEquiv_symm_snd p).symm

end NumberField.AdeleRing
