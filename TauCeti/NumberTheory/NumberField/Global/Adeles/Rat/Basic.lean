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

* `NumberField.InfiniteAdeleRing.ratContinuousAlgEquiv`: the isomorphism `ℚ_∞ ≃ ℝ` of topological
  `ℚ`-algebras.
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

/-- The infinite adele ring of `ℚ` is `ℝ`, as a topological `ℚ`-algebra: the only infinite place of
`ℚ` is real. -/
def ratContinuousAlgEquiv : InfiniteAdeleRing ℚ ≃A[ℚ] ℝ :=
  let e : InfiniteAdeleRing ℚ ≃+* ℝ := (RingEquiv.piUnique _).trans
    (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)
  { __ := AlgEquiv.ofCommutes (R := ℚ) e e.toRingHom.map_rat_algebraMap
    continuous_toFun :=
      (InfinitePlace.Completion.isometryEquivRealOfIsReal
        Rat.isReal_infinitePlace).continuous.comp (continuous_apply _)
    continuous_invFun :=
      (Homeomorph.piUnique _).symm.continuous.comp
        (InfinitePlace.Completion.isometryEquivRealOfIsReal
          Rat.isReal_infinitePlace).symm.continuous }

/-- The isomorphism `ℚ_∞ ≃ ℝ` is the real completion embedding at the unique infinite place. -/
@[simp]
theorem ratContinuousAlgEquiv_apply (x : InfiniteAdeleRing ℚ) :
    ratContinuousAlgEquiv x =
      InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
        (x Rat.infinitePlace) :=
  (rfl)

/-- The inverse of `ℚ_∞ ≃ ℝ` sends a real number to its image in the completion of `ℚ` at the
infinite place. -/
@[simp]
theorem ratContinuousAlgEquiv_symm_apply (r : ℝ) (w : InfinitePlace ℚ) :
    ratContinuousAlgEquiv.symm r w = InfinitePlace.Completion.ofReal w r := by
  obtain rfl : w = Rat.infinitePlace := Subsingleton.elim _ _
  apply (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace).injective
  rw [← ratContinuousAlgEquiv_apply, ContinuousAlgEquiv.apply_symm_apply,
    InfinitePlace.Completion.extensionEmbeddingOfIsReal_ofReal]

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
  RingEquiv.prodCongr
    InfiniteAdeleRing.ratContinuousAlgEquiv.toAlgEquiv.toRingEquiv (RingEquiv.refl _)

/-- The first coordinate of `𝔸 ≃ ℝ × 𝔸_f` is the real component. -/
@[simp]
theorem ratEquiv_fst (x : AdeleRing R ℚ) : (ratEquiv x).1 = ratRealComponent x := by
  rw [ratEquiv, RingEquiv.coe_prodCongr, Prod.map_fst, ratRealComponent_apply]
  exact InfiniteAdeleRing.ratContinuousAlgEquiv_apply x.1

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

/-- The infinite component of the adele with coordinates `(r, a)` corresponds to `r` under the
identification of the completion of `ℚ` at its infinite place with `ℝ`. -/
@[simp]
theorem ratEquiv_symm_fst (p : ℝ × FiniteAdeleRing R ℚ) :
    (ratEquiv.symm p).1 Rat.infinitePlace =
      (InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace).symm p.1 := by
  rw [IsometryEquiv.eq_symm_apply]
  refine (ratRealComponent_apply _).symm.trans ?_
  rw [← ratEquiv_fst, RingEquiv.apply_symm_apply]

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
    exact ((InfinitePlace.Completion.isometryEquivRealOfIsReal
      Rat.isReal_infinitePlace).symm.continuous.comp continuous_fst).congr
        fun p ↦ (ratEquiv_symm_fst p).symm
  · exact continuous_snd.congr fun p ↦ (ratEquiv_symm_snd p).symm

end NumberField.AdeleRing
