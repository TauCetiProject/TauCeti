/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Congr

/-!
# Transporting finite Galois subextensions between separable closures

Let `L/K` be embedded in `Kˢ` by `σ`, and let `E/L` be embedded in `Kˢ` compatibly with `σ`.
The chosen identification `separableClosureRingEquiv K L σ : Lˢ ≃+* Kˢ` transports this
embedding to an `L`-embedding in `Lˢ`. If `E/L` is finite and normal, its image is a finite
Galois subextension of `Lˢ/L`, with an algebra equivalence recording the ambient embedding.

This supplies finite fields and compatible coefficient maps for comparing finite cocycle
restriction with restriction on absolute Galois cohomology. In particular, a finite Galois
extension of `K` containing the image of `L` can be read inside the separable closure of `L`.
No normality of `L/K` is needed.

A field isomorphism `e : K ≃+* L`, with `K` and `L` in independent universes, transports every
intermediate field of `Kˢ/K` to one of `Lˢ/L` through the chosen identification
`e.separableClosureCongr : Lˢ ≃+* Kˢ`; here this transport is packaged as an order isomorphism
of the lattices of intermediate fields. The transport of a single intermediate field is
`IntermediateField.separableClosureCongr`, whose API in
`TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Congr` shows that finiteness, degree, normality
and the Galois property are preserved, identifies each subextension with its transport by a ring
isomorphism semilinear over `e`, and identifies their automorphism groups compatibly with it.
These are the finite coefficient fields, coefficient maps and automorphism maps along which a
finite `2`-cocycle over `K` is transported to one over `L`, for instance when `L` is the universe
lift `ULift K`.

## Main definitions

* `AlgHom.liftToSeparableClosure`: an embedding of `E` into `Kˢ` compatible with `σ`, read as an
  `L`-embedding into `Lˢ`.
* `RingEquiv.intermediateFieldCongr e`: the order isomorphism between the intermediate fields of
  `Kˢ/K` and of `Lˢ/L` induced by `e : K ≃+* L`, sending `E` to `E.separableClosureCongr e`.

## Main results

* `AlgHom.exists_finiteGalois_subextension_equiv`: a finite normal extension of `L` embedded
  compatibly in `Kˢ` is isomorphic to a finite Galois subextension of `Lˢ/L`.

## References

* J.-P. Serre, *Local Fields*, Chapter X, §5.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter VI, §1.
-/

public section

noncomputable section

namespace AlgHom

open TauCeti

universe u v w

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  {E : Type w} [Field E] [Algebra K E] [Algebra L E]

/-- Transport a compatible embedding of `E` into `Kˢ` to an `L`-embedding into `Lˢ`, using
the chosen identification of separable closures extending `σ`. -/
def liftToSeparableClosure (σ : L →ₐ[K] SeparableClosure K)
    (ι : E →ₐ[K] SeparableClosure K) (hι : ∀ x : L, ι (algebraMap L E x) = σ x) :
    E →ₐ[L] SeparableClosure L :=
  { (separableClosureRingEquiv K L σ).symm.toRingHom.comp ι.toRingHom with
    commutes' x := by
      simp [hι] }

/-- The transported embedding is the original embedding followed by the inverse
identification of separable closures. -/
theorem liftToSeparableClosure_apply (σ : L →ₐ[K] SeparableClosure K)
    (ι : E →ₐ[K] SeparableClosure K) (hι : ∀ x : L, ι (algebraMap L E x) = σ x) (y : E) :
    σ.liftToSeparableClosure ι hι y = (separableClosureRingEquiv K L σ).symm (ι y) :=
  (rfl)

/-- The two ambient embeddings agree through the identification of separable closures. -/
@[simp]
theorem separableClosureRingEquiv_liftToSeparableClosure
    (σ : L →ₐ[K] SeparableClosure K) (ι : E →ₐ[K] SeparableClosure K)
    (hι : ∀ x : L, ι (algebraMap L E x) = σ x) (y : E) :
    separableClosureRingEquiv K L σ (σ.liftToSeparableClosure ι hι y) = ι y := by
  rw [liftToSeparableClosure_apply, RingEquiv.apply_symm_apply]

/-- A finite normal extension embedded compatibly in `Kˢ` is isomorphic to a finite Galois
subextension of `Lˢ/L`. The equivalence preserves the specified embedding into `Kˢ` through
the chosen identification of separable closures. -/
theorem exists_finiteGalois_subextension_equiv [FiniteDimensional L E] [Normal L E]
    (σ : L →ₐ[K] SeparableClosure K) (ι : E →ₐ[K] SeparableClosure K)
    (hι : ∀ x : L, ι (algebraMap L E x) = σ x) :
    ∃ M : IntermediateField L (SeparableClosure L),
      FiniteDimensional L M ∧ IsGalois L M ∧
        ∃ e : E ≃ₐ[L] M, ∀ y : E,
          separableClosureRingEquiv K L σ (e y : SeparableClosure L) = ι y := by
  let f := σ.liftToSeparableClosure ι hι
  have : FiniteDimensional L f.fieldRange := f.toLinearMap.finiteDimensional_range
  refine ⟨f.fieldRange, inferInstance, IsGalois.mk, f.equivFieldRange, fun y ↦ ?_⟩
  rw [equivFieldRange_apply_coe]
  exact separableClosureRingEquiv_liftToSeparableClosure σ ι hι y

end AlgHom

namespace RingEquiv

open TauCeti

universe u v

variable {K : Type u} [Field K] {L : Type v} [Field L] (e : K ≃+* L)

/-- A field isomorphism `e : K ≃+* L` identifies the intermediate fields of `Kˢ/K` with those of
`Lˢ/L`. The intermediate field `E` goes to its transport `E.separableClosureCongr e`, its image
under the inverse of the chosen identification `e.separableClosureCongr : Lˢ ≃+* Kˢ`, which
extends `e.symm`. -/
def intermediateFieldCongr :
    IntermediateField K (SeparableClosure K) ≃o IntermediateField L (SeparableClosure L) where
  toFun E := E.separableClosureCongr e
  invFun F := (F.toSubfield.comap e.separableClosureCongr.symm.toRingHom).toIntermediateField
    fun x ↦ by simp
  -- Membership in `invFun F` is by definition membership in `F` of the image under
  -- `e.separableClosureCongr.symm`; each `change` below unfolds it.
  left_inv E := IntermediateField.ext fun x ↦ by
    change e.separableClosureCongr.symm x ∈ E.separableClosureCongr e ↔ x ∈ E
    rw [IntermediateField.mem_separableClosureCongr, apply_symm_apply]
  right_inv F := IntermediateField.ext fun y ↦ by
    rw [IntermediateField.mem_separableClosureCongr]
    change e.separableClosureCongr.symm (e.separableClosureCongr y) ∈ F ↔ y ∈ F
    rw [symm_apply_apply]
  map_rel_iff' := IntermediateField.separableClosureCongr_le_iff e

/-- The transport of `E` is `E.separableClosureCongr e`, so the degree, finiteness, normality,
Galois and automorphism API of `IntermediateField.separableClosureCongr` applies to it. -/
@[simp]
theorem intermediateFieldCongr_apply (E : IntermediateField K (SeparableClosure K)) :
    e.intermediateFieldCongr E = E.separableClosureCongr e :=
  (rfl)

variable {e}

/-- An element of `Kˢ` lies in the inverse transport of an intermediate field of `Lˢ/L` exactly
when its image under the inverse identification lies in that intermediate field. -/
@[simp]
theorem mem_intermediateFieldCongr_symm {F : IntermediateField L (SeparableClosure L)}
    {x : SeparableClosure K} :
    x ∈ e.intermediateFieldCongr.symm F ↔ e.separableClosureCongr.symm x ∈ F :=
  Iff.rfl

end RingEquiv
