/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.FinitePlace
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.InfinitePlace
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Norm.Units

/-!
# The kernel of a local Artin symbol is a norm group of the local étale algebra

Let `L/K` be a finite Galois extension of number fields and `v` a place of `K`, finite or
infinite, with completion `K_v`. The local étale algebra `K_v ⊗[K] L` splits as the product of the
completions `L_w` at the places `w` of `L` above `v`
(`IsDedekindDomain.HeightOneSpectrum.adicCompletionSemilocalEquiv`,
`TauCeti.GlobalNumberFields.infiniteSemilocalEquiv`), so its norms are the products of norms from
the `L_w` (`TauCeti.mem_normGroup_adicCompletion_iff`, `TauCeti.mem_normGroup_completion_iff`).
Each such norm has trivial local Artin symbol at `v`, so

```text
N_{K_v ⊗ L / K_v}((K_v ⊗[K] L)ˣ) ≤ ker (Art_v : K_vˣ → Gal(L/K)^ab),
```

and when `Gal(L/K)` is commutative this is an equality, because the kernel is already the norm
group of a single `L_w` (`localArtinAt_eq_one_iff_mem_normGroup`,
`infiniteLocalArtinAt_eq_one_iff_mem_normGroup`).

This reads the local Artin symbol on the local algebra `K_v ⊗[K] L` itself, with no place of `L`
chosen above `v`. It is the form in which local symbols are compared with norm characters of the
local algebras, which are defined from `K_v ⊗[K] L` at every place, split or not.

## Main results

* `TauCeti.ClassFieldTheory.normGroup_adicCompletion_le_ker_localArtinAt`,
  `TauCeti.ClassFieldTheory.ker_localArtinAt`: at a finite place, the norms from `K_v ⊗[K] L` have
  trivial local Artin symbol, and for `L/K` abelian they are exactly its kernel.
* `TauCeti.ClassFieldTheory.normGroup_completion_le_ker_infiniteLocalArtinAt`,
  `TauCeti.ClassFieldTheory.ker_infiniteLocalArtinAt`: the same at an infinite place.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, (8.4) (the decomposition of `K_v ⊗[K] L`),
  and Chapter VI, §5 (the local factors of the global reciprocity law).
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open IsDedekindDomain _root_.NumberField
open scoped TensorProduct AdicCompletionExtension
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

variable {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-! ### Finite places -/

section Finite

variable (v : HeightOneSpectrum (𝓞 K))

/-- **Local norms have trivial local Artin symbol.** At a finite place `v` of `K`, every norm from
the local étale algebra `K_v ⊗[K] L` lies in the kernel of the local Artin symbol at `v`. -/
theorem normGroup_adicCompletion_le_ker_localArtinAt :
    TauCeti.normGroup (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) ≤
      (localArtinAt K L v).ker := by
  intro x hx
  obtain ⟨u, rfl⟩ := (mem_normGroup_adicCompletion_iff K L v x).1 hx
  -- each factor is a norm from one completion `L_w` above `v`
  refine finprod_induction (· ∈ (localArtinAt K L v).ker) (one_mem _) (fun _ _ ↦ mul_mem) fun w ↦ ?_
  have : w.val.asIdeal.LiesOver v.asIdeal := w.property
  exact normGroup_le_ker_localArtinAt v w.val (normUnits_mem_normGroup _ _ (u w))

/-- **The kernel of the local Artin symbol of an abelian extension is the local norm group.** If
`Gal(L/K)` is commutative, an element of `K_vˣ` has trivial local Artin symbol at the finite place
`v` exactly when it is a norm from the local étale algebra `K_v ⊗[K] L`. -/
theorem ker_localArtinAt [IsMulCommutative Gal(L/K)] :
    (localArtinAt K L v).ker =
      TauCeti.normGroup (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) := by
  refine le_antisymm (fun x hx ↦ ?_) (normGroup_adicCompletion_le_ker_localArtinAt v)
  -- a kernel element is a norm from the completion at one place `w` above `v`
  obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
  exact (w.under (𝓞 K)).adicCompletionSemilocalEquiv K (𝓞 L) L |>.normGroup_le_normGroup_of_pi
    ⟨w, inferInstance⟩ ((localArtinAt_eq_one_iff_mem_normGroup _ w x).1 hx)

end Finite

/-! ### Infinite places -/

section Infinite

variable (v : InfinitePlace K)

/-- **Local norms have trivial local Artin symbol at an infinite place.** At an infinite place `v`
of `K`, every norm from the local étale algebra `K_v ⊗[K] L` lies in the kernel of the local Artin
symbol at `v`. -/
theorem normGroup_completion_le_ker_infiniteLocalArtinAt :
    TauCeti.normGroup v.Completion (v.Completion ⊗[K] L) ≤ (infiniteLocalArtinAt K L v).ker := by
  intro x hx
  obtain ⟨u, rfl⟩ := (mem_normGroup_completion_iff K L v x).1 hx
  -- each factor is a norm from one completion `L_w` above `v`
  refine finprod_induction (· ∈ (infiniteLocalArtinAt K L v).ker) (one_mem _) (fun _ _ ↦ mul_mem)
    fun w ↦ ?_
  have : w.val.LiesOver v := w.property
  exact normGroup_le_ker_infiniteLocalArtinAt v w.val (normUnits_mem_normGroup _ _ (u w))

/-- **The kernel of the local Artin symbol of an abelian extension at an infinite place is the
local norm group.** If `Gal(L/K)` is commutative, an element of `K_vˣ` has trivial local Artin
symbol at the infinite place `v` exactly when it is a norm from `K_v ⊗[K] L`. -/
theorem ker_infiniteLocalArtinAt [IsMulCommutative Gal(L/K)] :
    (infiniteLocalArtinAt K L v).ker = TauCeti.normGroup v.Completion (v.Completion ⊗[K] L) := by
  refine le_antisymm (fun x hx ↦ ?_) (normGroup_completion_le_ker_infiniteLocalArtinAt v)
  -- a kernel element is a norm from the completion at one place `w` above `v`
  obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (k := K) (K := L) v
  exact (GlobalNumberFields.infiniteSemilocalEquiv L _).normGroup_le_normGroup_of_pi
    ⟨w, inferInstance⟩ ((infiniteLocalArtinAt_eq_one_iff_mem_normGroup _ w x).1 hx)

end Infinite

end TauCeti.ClassFieldTheory
