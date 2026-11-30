/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Quotient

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
  computation lemmas (`liftBialgHom_mk`, `liftBialgHom_comp_mkBialgHom`), its extensionality
  principle (`bialgHom_ext`), and its uniqueness characterization (`liftBialgHom_unique`).
* `Bialgebra.Quotient.quotientMap`: the bialgebra morphism `H ⧸ I →ₐc[R] K ⧸ J` induced by a
  bialgebra morphism `f : H →ₐc[R] K` with `I ≤ J.comap (f : H →+* K)`, together with
  `quotientMap_mk`, `quotientMap_comp_mkBialgHom`, `quotientMap_id`, and `quotientMap_comp`.

## References

The construction descends an algebra homomorphism through the algebra quotient
`Ideal.Quotient.liftₐ` and upgrades it to a bialgebra morphism via `BialgHom.ofAlgHom`, on top of
Mathlib's quotient bialgebra machinery (`Mathlib.RingTheory.Bialgebra.Quotient`).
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

/-- The quotient bialgebra morphism is surjective. -/
theorem mkBialgHom_surjective : Function.Surjective (mkBialgHom (R := R) J) := by
  intro q
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨h, mkBialgHom_apply (R := R) J h⟩

/-- The ring homomorphism underlying the quotient bialgebra morphism is surjective. -/
instance instRingHomSurjectiveMkBialgHom :
    RingHomSurjective (mkBialgHom (R := R) J : H →+* H ⧸ J) :=
  ⟨mkBialgHom_surjective (R := R) J⟩

/-- Two bialgebra morphisms out of a bialgebra quotient are equal if they agree after
precomposition with `mkBialgHom`. -/
theorem bialgHom_ext {J : Ideal H} [J.IsTwoSided] [(J.restrictScalars R).IsCoideal]
    ⦃f g : H ⧸ J →ₐc[R] K⦄
    (h : f.comp (mkBialgHom (R := R) J) = g.comp (mkBialgHom (R := R) J)) : f = g := by
  apply BialgHom.coe_toAlgHom_injective
  apply Ideal.Quotient.algHom_ext R
  simpa only [← mkBialgHom_toAlgHom (R := R) J, ← BialgHom.comp_toAlgHom] using
    congrArg BialgHom.toAlgHom h

/-- A bialgebra morphism out of `H` which kills a two-sided coideal `J` factors through the
quotient bialgebra `H ⧸ J`. -/
noncomputable def liftBialgHom (f : H →ₐc[R] K)
    (hf : J ≤ RingHom.ker f.toAlgHom.toRingHom) : H ⧸ J →ₐc[R] K :=
  BialgHom.ofAlgHom
    (Ideal.Quotient.liftₐ J f.toAlgHom
      fun _ ha ↦ (RingHom.mem_ker (f := f.toAlgHom.toRingHom)).mp (hf ha))
    (by
      apply Ideal.Quotient.algHom_ext R
      simp only [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp]
      simpa only [mkBialgHom_toAlgHom] using
        f.counitAlgHom_comp.trans (mkBialgHom (R := R) J).counitAlgHom_comp.symm)
    (by
      apply Ideal.Quotient.algHom_ext R
      simp only [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp]
      rw [← mkBialgHom_toAlgHom J, ← (mkBialgHom (R := R) J).map_comp_comulAlgHom]
      rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp]
      simp only [mkBialgHom_toAlgHom, Ideal.Quotient.liftₐ_comp]
      exact f.map_comp_comulAlgHom)

/-- The quotient lift, evaluated on a quotient class. -/
@[simp]
theorem liftBialgHom_mk (f : H →ₐc[R] K)
    (hf : J ≤ RingHom.ker f.toAlgHom.toRingHom) (h : H) :
    liftBialgHom J f hf (Ideal.Quotient.mk J h) = f h := by
  rfl

/-- The quotient lift composed with the quotient map is the original bialgebra morphism. -/
@[simp]
theorem liftBialgHom_comp_mkBialgHom (f : H →ₐc[R] K)
    (hf : J ≤ RingHom.ker f.toAlgHom.toRingHom) :
    (liftBialgHom J f hf).comp (Bialgebra.Quotient.mkBialgHom J) = f := by
  ext h
  rw [BialgHom.comp_apply, Bialgebra.Quotient.mkBialgHom_apply, liftBialgHom_mk]

/-- A bialgebra morphism out of the quotient is determined by its precomposition with the
quotient map. -/
theorem liftBialgHom_unique (f : H →ₐc[R] K)
    (hf : J ≤ RingHom.ker f.toAlgHom.toRingHom) (g : H ⧸ J →ₐc[R] K)
    (hg : g.comp (Bialgebra.Quotient.mkBialgHom J) = f) :
    g = liftBialgHom J f hf := by
  apply bialgHom_ext
  rw [hg, liftBialgHom_comp_mkBialgHom]

section QuotientMap

variable {R : Type*} [CommRing R]
variable {H : Type*} [Ring H] [Bialgebra R H]
variable {K : Type*} [Ring K] [Bialgebra R K]
variable {L : Type*} [Ring L] [Bialgebra R L]

/-- The bialgebra morphism `H ⧸ I →ₐc[R] K ⧸ J` induced by `f : H →ₐc[R] K` with
`I ≤ J.comap (f : H →+* K)`. -/
noncomputable def quotientMap (I : Ideal H) [I.IsTwoSided] [(I.restrictScalars R).IsCoideal]
    (J : Ideal K) [J.IsTwoSided] [(J.restrictScalars R).IsCoideal]
    (f : H →ₐc[R] K) (hf : I ≤ J.comap (f : H →+* K)) :
    H ⧸ I →ₐc[R] K ⧸ J :=
  liftBialgHom I ((mkBialgHom (R := R) J).comp f) fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hf hx)

/-- The induced quotient morphism sends the class of `x` modulo `I` to the class of `f x`
modulo `J`. -/
@[simp]
theorem quotientMap_mk (I : Ideal H) [I.IsTwoSided] [(I.restrictScalars R).IsCoideal]
    (J : Ideal K) [J.IsTwoSided] [(J.restrictScalars R).IsCoideal]
    (f : H →ₐc[R] K) (hf : I ≤ J.comap (f : H →+* K)) (x : H) :
    quotientMap I J f hf (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J (f x) :=
  liftBialgHom_mk I _ _ x

/-- The induced quotient morphism commutes with the quotient bialgebra morphisms. -/
@[simp]
theorem quotientMap_comp_mkBialgHom (I : Ideal H) [I.IsTwoSided] [(I.restrictScalars R).IsCoideal]
    (J : Ideal K) [J.IsTwoSided] [(J.restrictScalars R).IsCoideal]
    (f : H →ₐc[R] K) (hf : I ≤ J.comap (f : H →+* K)) :
    (quotientMap I J f hf).comp (mkBialgHom (R := R) I) =
      (mkBialgHom (R := R) J).comp f :=
  liftBialgHom_comp_mkBialgHom I _ _

/-- The induced quotient morphism of the identity bialgebra homomorphism is the identity. -/
@[simp]
theorem quotientMap_id (I : Ideal H) [I.IsTwoSided] [(I.restrictScalars R).IsCoideal]
    (h : I ≤ I.comap ((BialgHom.id R H : H →ₐc[R] H) : H →+* H)) :
    quotientMap I I (BialgHom.id R H) h = BialgHom.id R (H ⧸ I) := by
  apply bialgHom_ext
  rw [quotientMap_comp_mkBialgHom, BialgHom.comp_id, BialgHom.id_comp]

/-- Induced quotient morphisms compose along composable bialgebra morphisms. -/
@[simp]
theorem quotientMap_comp (I : Ideal H) [I.IsTwoSided] [(I.restrictScalars R).IsCoideal]
    (J : Ideal K) [J.IsTwoSided] [(J.restrictScalars R).IsCoideal]
    (M : Ideal L) [M.IsTwoSided] [(M.restrictScalars R).IsCoideal]
    (g : K →ₐc[R] L) (f : H →ₐc[R] K)
    (hg : J ≤ M.comap (g : K →+* L)) (hf : I ≤ J.comap (f : H →+* K)) :
    (quotientMap J M g hg).comp (quotientMap I J f hf) =
      quotientMap I M (g.comp f) (fun _ hx => hg (hf hx)) := by
  apply bialgHom_ext
  rw [BialgHom.comp_assoc, quotientMap_comp_mkBialgHom, ← BialgHom.comp_assoc,
    quotientMap_comp_mkBialgHom, BialgHom.comp_assoc]
  exact (quotientMap_comp_mkBialgHom I M (g.comp f) _).symm

end QuotientMap

end Bialgebra.Quotient
