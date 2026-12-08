/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.Criteria
import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Basic

/-!
# The Hasse norm theorem for totally positive elements in the closure of the norms

For a cyclic extension `L/K` of number fields, the cyclic Hasse norm theorem
(`TauCeti.ClassFieldTheory.isGlobalNorm_iff_isLocalNormEverywhere`) says that `x ∈ Kˣ` is a norm
from `Lˣ` exactly when it is a norm from the local étale algebra `K_v ⊗[K] L` at every place `v`.
This file gives a sufficient condition that does not mention local norms: total positivity and
membership in the closure of `N_{L/K}(L)` in `K_v` at every finite place `v` together imply the
local conditions, hence that `x` is a global norm. Total positivity makes `x` a local norm at
every infinite place (`TauCeti.GlobalNumberFields.isInfiniteLocalNorm_of_isTotallyPositive`), and
membership in the closure makes `x` a local norm at `v` because the local norms form an open,
hence closed, subgroup of `K_vˣ`
(`IsDedekindDomain.HeightOneSpectrum.isFiniteLocalNorm_of_mem_closure`). Total positivity is not
necessary for `x` to be a global norm: `-1 = 1 ^ 2 - 2 * 1 ^ 2` is a norm from `ℚ(√2)`.

## Main results

* `TauCeti.ClassFieldTheory.mem_normGroup_of_isTotallyPositive_of_mem_closure`: for `L/K`
  cyclic, a totally positive `x ∈ Kˣ` that lies in the closure of `N_{L/K}(L)` in `K_v` at every
  finite place `v` is a norm from `Lˣ`.

## References

* H. Hasse, *Beweis eines Satzes und Widerlegung einer Vermutung über das allgemeine
  Normenrestsymbol*, Nachr. Ges. Wiss. Göttingen (1931).
* J. S. Milne, *Class Field Theory*, v4.03, Chapter VIII, §3 (Theorem 3.1, the Hasse norm
  theorem).
* The roadmap points to `New.hasse_norm` in `Lib/ClassField/Global/NormTheorems` of the folder
  `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207 for this statement.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.ClassFieldTheory

open GlobalNumberFields

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **The Hasse norm theorem for totally positive elements in the closure of the norms.** For a
cyclic extension `L/K` of number fields, a totally positive `x ∈ Kˣ` whose image in `K_v` lies,
at every finite place `v`, in the closure of the image of `N_{L/K}(L)` is a norm from `Lˣ`. -/
theorem mem_normGroup_of_isTotallyPositive_of_mem_closure [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] {x : Kˣ} (hpos : IsTotallyPositive (x : K))
    (hx : ∀ v : HeightOneSpectrum (𝓞 K), algebraMap K (v.adicCompletion K) x ∈
      closure (Set.range fun y : L ↦ algebraMap K (v.adicCompletion K) (Algebra.norm K y))) :
    x ∈ normGroup K L :=
  (isGlobalNorm_iff_isLocalNormEverywhere K L x).2 <| (isLocalNormEverywhere_def x).2
    ⟨fun v ↦ v.isFiniteLocalNorm_of_mem_closure (hx v),
      isInfiniteLocalNorm_of_isTotallyPositive hpos⟩

end TauCeti.ClassFieldTheory
