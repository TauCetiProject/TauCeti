/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Scalar actions recorded in the endomorphism ring over `ℤ`

Let `S` be a module over an `R`-algebra `A`. The scalar action of `R` on `S` can be
recorded in the additive endomorphism ring `Module.End ℤ S`: the scalar `r` acts through
`algebraMap R A r`, viewed as an additive endomorphism via `Module.toModuleEnd ℤ S`.
Recording the action over `ℤ`, rather than over `A`, puts the scalar action in the same
ring as any other additive endomorphism of `S`, without introducing an additional module
structure over the base ring on `S`.

When every element of an ideal `I` of `R` annihilates `S` through the algebra map, the
scalar action descends along the quotient `R → R ⧸ I`, and the descended action commutes
with every endomorphism coming from the `A`-action, by centrality of the algebra map.

## Main definitions

* `TauCeti.centralScalarIntRingHom`: the scalar action of `R` on `S`, as a ring
  homomorphism into `Module.End ℤ S`.
* `TauCeti.quotientScalarIntRingHom`: the descent of that action to `R ⧸ I` when `I`
  annihilates `S`.
-/

public section

namespace TauCeti

/-- The scalar action of the base ring on a module over an `R`-algebra, as a ring
homomorphism into the additive endomorphism ring: the scalar `r` acts through
`algebraMap R A r`, recorded as an additive endomorphism via `Module.toModuleEnd ℤ S`. -/
noncomputable def centralScalarIntRingHom (R A S : Type*) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup S] [Module A S] : R →+* Module.End ℤ S :=
  (Module.toModuleEnd ℤ S).comp (algebraMap R A)

@[simp]
theorem centralScalarIntRingHom_apply {R A S : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup S] [Module A S] (r : R) (s : S) :
    centralScalarIntRingHom R A S r s = (algebraMap R A r) • s := by
  simp only [centralScalarIntRingHom, RingHom.comp_apply, Module.toModuleEnd_apply,
    DistribSMul.toLinearMap_apply]

/-- The scalar action of the quotient `R ⧸ I` on a module over an `R`-algebra whose
annihilator contains `I`: the scalar action of `R` descends along `R → R ⧸ I`. -/
noncomputable def quotientScalarIntRingHom (R A S : Type*) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup S] [Module A S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R A r) • s = 0) :
    (R ⧸ I) →+* Module.End ℤ S :=
  Ideal.Quotient.lift I (centralScalarIntRingHom R A S) (fun r hr ↦ by
    ext s
    rw [centralScalarIntRingHom_apply]
    exact hann r hr s)

end TauCeti

@[simp]
theorem Ideal.quotientScalarIntRingHom_apply_mk {R A S : Type*} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup S] [Module A S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R A r) • s = 0) (r : R) (s : S) :
    TauCeti.quotientScalarIntRingHom R A S I hann (Ideal.Quotient.mk I r) s =
      (algebraMap R A r) • s :=
  TauCeti.centralScalarIntRingHom_apply r s

/-- The descended scalar action of `R ⧸ I` commutes with every endomorphism coming from the
`A`-action on `S`: this is the centrality of the algebra map, transported along
`Module.toModuleEnd ℤ S`. -/
theorem Ideal.commute_quotientScalarIntRingHom {R A S : Type*} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup S] [Module A S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R A r) • s = 0) (c : R ⧸ I) (a : A) :
    Commute (TauCeti.quotientScalarIntRingHom R A S I hann c)
      (Module.toModuleEnd ℤ S a) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact (Algebra.commute_algebraMap_left r a).map (Module.toModuleEnd ℤ S)
