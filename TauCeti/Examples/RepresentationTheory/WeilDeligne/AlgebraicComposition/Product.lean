/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RepresentationTheory.WeilDeligne.AlgebraicComposition.Instances
import TauCeti.RepresentationTheory.WeilDeligne.Special

/-!
# Checks for composition with an algebraic representation of a product

* The composite of a family of parameters does not depend on the bases, up to isomorphism.
* A family with zero monodromies has composites with zero monodromy.
* The composite of copies of `Sp(2)` with the standard representation of one factor has nonzero
  monodromy.
* The empty family gives a parameter with trivial action and zero monodromy.
* The tensor product of two rank-one parameters is a line on which the product character acts, with
  zero monodromy.
-/

namespace TauCeti.WeilDeligneParameter.AlgebraicCompositionProductChecks

open GeneralLinear

universe u

variable {E : Type u} [Field E] {W : Type*} [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] {deg : W →* Multiplicative ℤ} {q : ℕ}

section Family

variable {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module E (V i)]
  {n : ι → ℕ} (D : ∀ i, WeilDeligneParameter E W (V i) deg q)
  (b b' : ∀ i, Module.Basis (Fin (n i)) E (V i))

/-- Two families of bases give isomorphic composites. -/
example (M : Type*) [AddCommGroup M] [Module E M] [Comodule E (coordinateHopfAlgebraPi E n) M]
    [FiniteDimensional E M] :
    Nonempty (Iso (algebraicCompPi D b M) (algebraicCompPi D b' M)) :=
  ⟨Iso.algebraicCompPi b M b' fun i ↦ Iso.refl (D i)⟩

/-- Zero monodromies are kept by every composition. -/
example (hD : ∀ i, (D i).N = 0) (M : Type*) [AddCommGroup M] [Module E M]
    [Comodule E (coordinateHopfAlgebraPi E n) M] [FiniteDimensional E M] :
    (algebraicCompPi D b M).N = 0 := by
  have h : (fun i ↦ LinearMap.toMatrix (b i) (b i) (D i).N) = 0 :=
    funext fun i ↦ by rw [hD i, map_zero, Pi.zero_apply]
  rw [algebraicCompPi_N, h, map_zero]

end Family

/-- For copies of `Sp(2)`, indexed by any finite type, the composite with the standard
representation of one factor has nonzero monodromy. -/
example {ι : Type*} [Finite ι] (hdeg : Continuous deg) (hq : (q : E) ≠ 0)
    (b : Module.Basis (Fin 2) E (Fin 2 → E)) (i : ι) :
    letI : Comodule E (coordinateHopfAlgebraPi E fun _ : ι ↦ 2) (Fin 2 → E) :=
      standardFactorComodule E (fun _ : ι ↦ 2) i
    (algebraicCompPi (n := fun _ : ι ↦ 2) (fun _ ↦ special (W := W) q 2 hdeg hq) (fun _ ↦ b)
      (Fin 2 → E)).N ≠ 0 := by
  let _ : Comodule E (coordinateHopfAlgebraPi E fun _ : ι ↦ 2) (Fin 2 → E) :=
    standardFactorComodule E (fun _ : ι ↦ 2) i
  refine fun h ↦ special_N_ne_zero (W := W) hdeg hq le_rfl (LinearMap.ext fun v ↦ ?_)
  have hv := (algebraicCompPiStandardIso (n := fun _ : ι ↦ 2)
    (fun _ ↦ special (W := W) q 2 hdeg hq) (fun _ ↦ b) i).map_N_apply v
  rw [h, LinearMap.zero_apply, EmbeddingLike.map_eq_zero_iff] at hv
  exact hv

/-- The empty family gives the trivial action and zero monodromy. -/
example {V : Empty → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module E (V i)] {n : Empty → ℕ}
    (D : ∀ i, WeilDeligneParameter E W (V i) deg q) (b : ∀ i, Module.Basis (Fin (n i)) E (V i))
    (M : Type*) [AddCommGroup M] [Module E M] [Comodule E (coordinateHopfAlgebraPi E n) M]
    [FiniteDimensional E M] (w : W) :
    (algebraicCompPi D b M).r w = 1 ∧ (algebraicCompPi D b M).N = 0 := by
  constructor
  · rw [algebraicCompPi_r, Subsingleton.elim (fun i ↦ (D i).r.matrixHom (b i) w) 1, map_one]
  · rw [algebraicCompPi_N, Subsingleton.elim (fun i ↦ LinearMap.toMatrix (b i) (b i) (D i).N) 0,
      map_zero]

/-- The tensor product of the rank-one parameters of `χ` and `ψ` is a line with zero monodromy on
which `w` acts by `ψ(w) χ(w)`. -/
example {χ ψ : W →* Eˣ} (hχ : IsOpen (χ.ker : Set W)) (hψ : IsOpen (ψ.ker : Set W)) :
    ∃ L : WeilDeligneParameter E W E deg q,
      Nonempty (Iso ((ofCharacter deg q χ hχ).tensor (ofCharacter deg q ψ hψ)) L) ∧ L.N = 0 ∧
        ∀ w x, L.r w x = ψ w * (χ w * x) :=
  ⟨(ofCharacter deg q χ hχ).twist ψ hψ, ⟨tensorOfCharacterIso _ ψ hψ⟩, by simp, fun w x ↦ by simp⟩

end TauCeti.WeilDeligneParameter.AlgebraicCompositionProductChecks
