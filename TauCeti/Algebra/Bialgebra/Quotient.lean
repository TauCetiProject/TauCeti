/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Quotient
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Bialgebra.Hom.Descend

/-!
# The universal property of a bialgebra quotient

For a two-sided ideal `J` of an `R`-bialgebra `H` whose underlying `R`-submodule is a coideal,
Mathlib equips the quotient ring `H ⧸ J` with the structure of an `R`-bialgebra, descending the
comultiplication and counit from `H` (see `Mathlib.RingTheory.Bialgebra.Quotient`). This file
supplies the matching **universal property** that Mathlib lacks: `Bialgebra.Quotient.liftBialgHom`,
the unique bialgebra morphism `H ⧸ J →ₐc[R] K` induced from a bialgebra morphism `H →ₐc[R] K` which
kills `J`.

The construction uses only the bialgebra-quotient structure — a two-sided ideal `J` that is a
coideal — so neither an antipode nor a Hopf-algebra structure is required. For the underlying ideal
of a `TauCeti.HopfIdeal`, use `Bialgebra.Quotient.liftBialgHom I.toIdeal` directly.

## Main definitions

* `Bialgebra.Quotient.liftBialgHom`: the bialgebra morphism `H ⧸ J →ₐc[R] K` induced from a
  bialgebra morphism `f : H →ₐc[R] K` which kills the two-sided coideal `J`, together with its
  computation lemmas (`liftBialgHom_mk`, `liftBialgHom_comp_mkBialgHom`) and its uniqueness
  characterization (`liftBialgHom_unique`).
* `Bialgebra.Quotient.factorBialgHom`: the bialgebra morphism `H ⧸ J →ₐc[R] H ⧸ J'` between the
  quotients by nested two-sided coideals `J ≤ J'`.

## Main results

* `Bialgebra.Quotient.ker_mkBialgHom`: the kernel of the quotient morphism `H → H ⧸ J` is `J`.
* `Bialgebra.Quotient.liftBialgHom_injective`: the induced morphism is injective when `J` contains
  the kernel of `f`.
* `Bialgebra.Quotient.liftBialgHom_surjective`: the induced morphism is surjective when `f` is.

## References

The construction descends an algebra homomorphism through the algebra quotient
`Ideal.Quotient.liftₐ`. The surjectivity of the quotient map allows
`BialgHom.ofCompOfSurjective` to promote it to a bialgebra morphism.
-/

public section

namespace Bialgebra.Quotient

variable {R H : Type*} [CommRing R] [Ring H] [Bialgebra R H]
variable (J : Ideal H) [J.IsTwoSided]
variable {K : Type*} [Semiring K] [Bialgebra R K]

variable [(J.restrictScalars R).IsCoideal]

/-- The algebra homomorphism underlying the quotient bialgebra morphism is the quotient map. -/
@[simp]
theorem mkBialgHom_toAlgHom :
    (mkBialgHom (R := R) J).toAlgHom = Ideal.Quotient.mkₐ R J := rfl

/-- The linear map underlying the quotient bialgebra morphism is the quotient map. -/
@[simp]
theorem mkBialgHom_toCoalgHom_toLinearMap :
    ((mkBialgHom (R := R) J).toCoalgHom : H →ₗ[R] H ⧸ J) =
      (Ideal.Quotient.mkₐ R J).toLinearMap := by
  rw [← CoalgHom.toLinearMap_eq_ofClass, BialgHom.toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap,
    mkBialgHom_toAlgHom]

/-- The quotient bialgebra morphism is surjective. -/
theorem mkBialgHom_surjective : Function.Surjective (mkBialgHom (R := R) J) := by
  intro q
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨h, mkBialgHom_apply (R := R) J h⟩

/-- The kernel of the linear map underlying the quotient bialgebra morphism by `J` is `J`. -/
theorem ker_mkBialgHom_toLinearMap :
    LinearMap.ker ((mkBialgHom (R := R) J).toCoalgHom : H →ₗ[R] H ⧸ J) = J.restrictScalars R := by
  ext x
  simp [Ideal.Quotient.eq_zero_iff_mem]

/-- The kernel of the ring homomorphism underlying the quotient bialgebra morphism by `J` is `J`. -/
@[simp]
theorem ker_mkBialgHom : RingHom.ker (mkBialgHom (R := R) J : H →+* H ⧸ J) = J := by
  ext x
  simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

/-- The ring homomorphism underlying the quotient bialgebra morphism is surjective. -/
instance instRingHomSurjectiveMkBialgHom :
    RingHomSurjective (mkBialgHom (R := R) J : H →+* H ⧸ J) :=
  ⟨mkBialgHom_surjective (R := R) J⟩

/-- A bialgebra morphism out of `H` which kills a two-sided coideal `J` factors through the
quotient bialgebra `H ⧸ J`. -/
noncomputable def liftBialgHom (f : H →ₐc[R] K)
    (hf : J ≤ RingHom.ker f.toAlgHom.toRingHom) : H ⧸ J →ₐc[R] K :=
  (mkBialgHom J).ofCompOfSurjective (mkBialgHom_surjective J) f
    (Ideal.Quotient.liftₐ J f.toAlgHom
      fun _ ha ↦ (RingHom.mem_ker (f := f.toAlgHom.toRingHom)).mp (hf ha))
    (by rw [mkBialgHom_toAlgHom, Ideal.Quotient.liftₐ_comp])

/-- The quotient lift composed with the quotient map is the original bialgebra morphism. -/
@[simp]
theorem liftBialgHom_comp_mkBialgHom (f : H →ₐc[R] K)
    (hf : J ≤ RingHom.ker f.toAlgHom.toRingHom) :
    (liftBialgHom J f hf).comp (Bialgebra.Quotient.mkBialgHom J) = f := by
  rw [liftBialgHom, BialgHom.ofCompOfSurjective_comp]

/-- The quotient lift, evaluated on a quotient class. -/
@[simp]
theorem liftBialgHom_mk (f : H →ₐc[R] K)
    (hf : J ≤ RingHom.ker f.toAlgHom.toRingHom) (h : H) :
    liftBialgHom J f hf (Ideal.Quotient.mk J h) = f h := by
  simpa only [BialgHom.comp_apply, mkBialgHom_apply] using
    BialgHom.congr_fun (liftBialgHom_comp_mkBialgHom J f hf) h

/-- The quotient lift is injective when the ideal contains the kernel of the morphism. -/
theorem liftBialgHom_injective (f : H →ₐc[R] K)
    (hf : J ≤ RingHom.ker f.toAlgHom.toRingHom) (hJ : RingHom.ker f.toAlgHom.toRingHom ≤ J) :
    Function.Injective (liftBialgHom J f hf) := by
  intro x y hxy
  simp only [liftBialgHom, BialgHom.ofCompOfSurjective_apply,
    Ideal.Quotient.liftₐ_apply] at hxy
  exact RingHom.lift_injective_of_ker_le_ideal J (f := f.toAlgHom.toRingHom)
    (fun _ ha ↦ hf ha) hJ hxy

/-- The quotient lift of a surjective morphism is surjective. -/
theorem liftBialgHom_surjective (f : H →ₐc[R] K)
    (hf : J ≤ RingHom.ker f.toAlgHom.toRingHom) (hsurj : Function.Surjective f) :
    Function.Surjective (liftBialgHom J f hf) := fun y ↦
  (hsurj y).imp' _ fun x hx ↦ (liftBialgHom_mk J f hf x).trans hx

/-- A bialgebra morphism out of the quotient is determined by its precomposition with the
quotient map. -/
theorem liftBialgHom_unique (f : H →ₐc[R] K)
    (hf : J ≤ RingHom.ker f.toAlgHom.toRingHom) (g : H ⧸ J →ₐc[R] K)
    (hg : g.comp (Bialgebra.Quotient.mkBialgHom J) = f) :
    g = liftBialgHom J f hf := by
  ext q
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mkₐ_surjective R J q
  simpa only [BialgHom.comp_apply, Bialgebra.Quotient.mkBialgHom_apply,
    Ideal.Quotient.mkₐ_eq_mk, liftBialgHom_mk] using BialgHom.congr_fun hg h

/-! ### Quotients by nested ideals -/

section Factor

variable (R) {J} {J' J'' : Ideal H} [J'.IsTwoSided] [(J'.restrictScalars R).IsCoideal]
  [J''.IsTwoSided] [(J''.restrictScalars R).IsCoideal]

/-- For two-sided coideals `J ≤ J'`, the projection `H ⧸ J → H ⧸ J'` as a bialgebra morphism. Its
underlying algebra morphism is `Ideal.Quotient.factorₐ`. -/
noncomputable def factorBialgHom (h : J ≤ J') : H ⧸ J →ₐc[R] H ⧸ J' :=
  liftBialgHom J (mkBialgHom J') fun x hx ↦ by
    rw [mkBialgHom_toAlgHom, RingHom.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h hx)

/-- The projection `H ⧸ J → H ⧸ J'` sends the class of `x` to the class of `x`. -/
@[simp]
theorem factorBialgHom_mk (h : J ≤ J') (x : H) :
    factorBialgHom R h (Ideal.Quotient.mk J x) = Ideal.Quotient.mk J' x := by
  rw [factorBialgHom, liftBialgHom_mk, mkBialgHom_apply]

/-- The projection `H ⧸ J → H ⧸ J'` composed with the quotient map of `J` is the quotient map of
`J'`. -/
@[simp]
theorem factorBialgHom_comp_mkBialgHom (h : J ≤ J') :
    (factorBialgHom R h).comp (mkBialgHom J) = mkBialgHom J' :=
  liftBialgHom_comp_mkBialgHom J _ _

/-- The algebra morphism underlying `factorBialgHom` is `Ideal.Quotient.factorₐ`. This is not a
`simp` lemma, so that `factorBialgHom` stays visible to its own `simp` lemmas. -/
theorem factorBialgHom_toAlgHom (h : J ≤ J') :
    (factorBialgHom R h).toAlgHom = Ideal.Quotient.factorₐ R h :=
  Ideal.Quotient.algHom_ext R (AlgHom.ext fun x ↦ factorBialgHom_mk R h x)

/-- The projection `H ⧸ J → H ⧸ J'` is surjective. -/
theorem factorBialgHom_surjective (h : J ≤ J') : Function.Surjective (factorBialgHom R h) :=
  fun y ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨_, factorBialgHom_mk R h x⟩

/-- The projection attached to `J ≤ J` is the identity. -/
@[simp]
theorem factorBialgHom_refl : factorBialgHom R (le_refl J) = BialgHom.id R (H ⧸ J) := by
  ext y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp

/-- The projections attached to `J ≤ J' ≤ J''` compose. -/
@[simp]
theorem factorBialgHom_comp (h : J ≤ J') (h' : J' ≤ J'') :
    (factorBialgHom R h').comp (factorBialgHom R h) = factorBialgHom R (h.trans h') := by
  ext y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp

end Factor

end Bialgebra.Quotient
