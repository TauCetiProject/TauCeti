/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing

/-!
# The adele ring of `ℚ`

The only infinite place of `ℚ` is real, so the adele ring of `ℚ` is the product of `ℝ` and the
finite adele ring `𝔸_f`.

## Main definitions

* `NumberField.AdeleRing.ratRealComponent`: the real component `𝔸 → ℝ` for `ℚ`.
* `NumberField.AdeleRing.ratEquiv`: the ring isomorphism `𝔸 ≃ ℝ × 𝔸_f` for `ℚ`.

## Main results

* `NumberField.AdeleRing.ratEquiv_algebraMap`: the isomorphism is diagonal on `ℚ`.
-/

public noncomputable section

open IsDedekindDomain

namespace NumberField.AdeleRing

section RealComponent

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

end RealComponent

/-- An adele of `ℚ` is determined by its real component and its finite part, which are arbitrary. -/
private theorem bijective_ratRealComponent_prod_snd :
    Function.Bijective ((ratRealComponent (R := ℤ)).prod (RingHom.snd _ _)) := by
  have hbij :=
    InfinitePlace.Completion.bijective_extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
  constructor
  · intro x y h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
    refine Prod.ext (funext fun v ↦ ?_) h₂
    obtain rfl := Subsingleton.elim Rat.infinitePlace v
    refine hbij.injective ?_
    rw [← ratRealComponent_apply, ← ratRealComponent_apply]
    exact h₁
  · rintro ⟨t, b⟩
    obtain ⟨s, rfl⟩ := hbij.surjective t
    obtain ⟨a, rfl⟩ := Function.surjective_eval Rat.infinitePlace s
    exact ⟨(a, b), Prod.ext (ratRealComponent_apply _) rfl⟩

/-- The adele ring of `ℚ` is `ℝ × 𝔸_f`, by the real component and the finite part: the only infinite
place of `ℚ` is real. -/
def ratEquiv : AdeleRing ℤ ℚ ≃+* ℝ × FiniteAdeleRing ℤ ℚ :=
  RingEquiv.ofBijective (ratRealComponent.prod (RingHom.snd _ _))
    bijective_ratRealComponent_prod_snd

/-- The first coordinate of `𝔸 ≃ ℝ × 𝔸_f` is the real component. -/
@[simp]
theorem ratEquiv_fst (x : AdeleRing ℤ ℚ) : (ratEquiv x).1 = ratRealComponent x :=
  (rfl)

/-- The second coordinate of `𝔸 ≃ ℝ × 𝔸_f` is the finite part. -/
@[simp]
theorem ratEquiv_snd (x : AdeleRing ℤ ℚ) : (ratEquiv x).2 = x.2 :=
  (rfl)

/-- The isomorphism `𝔸 ≃ ℝ × 𝔸_f` is diagonal on `ℚ`. -/
@[simp]
theorem ratEquiv_algebraMap (q : ℚ) :
    ratEquiv (algebraMap ℚ (AdeleRing ℤ ℚ) q) =
      ((q : ℝ), algebraMap ℚ (FiniteAdeleRing ℤ ℚ) q) :=
  Prod.ext ((ratEquiv_fst _).trans (RingHom.map_rat_algebraMap ratRealComponent q))
    ((ratEquiv_snd _).trans (algebraMap_snd_def ℤ ℚ q))

end NumberField.AdeleRing
