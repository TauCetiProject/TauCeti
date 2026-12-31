/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Semilocal
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.LocalNorm

/-!
# Local norms and the local Artin symbol

Let `L/K` be a finite abelian extension of number fields and let `v` be a place of `K`. The kernel
of the local Artin symbol on `K_vˣ` is the norm group of the local étale algebra `K_v ⊗[K] L`
(`TauCeti.ClassFieldTheory.ker_localArtinAt`,
`TauCeti.ClassFieldTheory.ker_infiniteLocalArtinAt`). So an element of `Kˣ` is a local norm at `v`
exactly when its local Artin symbol at `v` is trivial.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.isFiniteLocalNorm_iff_localArtinAt_eq_one`,
  `NumberField.InfinitePlace.isInfiniteLocalNorm_iff_infiniteLocalArtinAt_eq_one`: an element of
  `Kˣ` is a local norm at a finite or an infinite place exactly when its local Artin symbol is
  trivial.

## References

* J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter I, §1, Theorem 1.1.
-/

public section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative Gal(L/K)]

/-- **Local norms and the local Artin symbol at a finite place.** For an abelian extension `L/K`, an
element of `Kˣ` is a local norm at the finite place `v` exactly when its local Artin symbol at `v`
is trivial. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.isFiniteLocalNorm_iff_localArtinAt_eq_one
    (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    IsFiniteLocalNorm K L v a ↔
      localArtinAt K L v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a) = 1 := by
  rw [isFiniteLocalNorm_def, ← ker_localArtinAt, MonoidHom.mem_ker]

/-- **Local norms and the local Artin symbol at an infinite place.** For an abelian extension `L/K`,
an element of `Kˣ` is a local norm at the infinite place `v` exactly when its local Artin symbol at
`v` is trivial. -/
theorem _root_.NumberField.InfinitePlace.isInfiniteLocalNorm_iff_infiniteLocalArtinAt_eq_one
    (v : InfinitePlace K) (a : Kˣ) :
    IsInfiniteLocalNorm K L v a ↔
      infiniteLocalArtinAt K L v (Units.map (algebraMap K v.Completion).toMonoidHom a) = 1 := by
  rw [isInfiniteLocalNorm_def, ← ker_infiniteLocalArtinAt, MonoidHom.mem_ker]

end TauCeti.ClassFieldTheory
