/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# Reducing conditions on roots to positive roots

Let `b` be a base of a finite root pairing in characteristic zero. A condition on roots that passes
from `β` to `-β`, such as `m ∣ ⟨x, β^∨⟩` for a weight `x`, holds for some root exactly when it holds
for some positive root (`TauCeti.exists_mem_posRootsFinset_iff`). The integers
`⟨x, β^∨⟩ + ht β^∨`, which are the values `⟨x + ρ, β^∨⟩` for the Weyl vector `ρ`, change sign under
`β ↦ -β` (`RootPairing.Base.coroot'_add_height_flip_reflectionPerm_self`), so this applies to their
divisibility.

For the condition `m ∣ ht β^∨` on the height of a coroot, which is `m ∣ ⟨ρ, β^∨⟩` for the Weyl
vector `ρ`, the reduction to positive roots allows a comparison of sizes: a positive root with
`ht β^∨ < m` does not satisfy it (`RootPairing.Base.IsPos.not_dvd_height_flip_of_lt`).

## Main results

* `TauCeti.exists_mem_posRootsFinset_iff`: the reduction to positive roots.
* `RootPairing.Base.coroot'_add_height_flip_reflectionPerm_self`:
  `⟨x, (-β)^∨⟩ + ht (-β)^∨ = -(⟨x, β^∨⟩ + ht β^∨)`.
* `RootPairing.Base.IsPos.not_dvd_height_flip_of_lt`: `m ∤ ht β^∨` for a positive root `β` of a
  crystallographic root pairing over a domain with `ht β^∨ < m`.
-/

public section

namespace TauCeti

open RootPairing

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (b : P.Base)

/-- **Reduction to positive roots**: a condition on roots that passes from `β` to `-β` holds for
some positive root exactly when it holds for some root. -/
theorem exists_mem_posRootsFinset_iff {p : ι → Prop}
    (hp : ∀ i, p i → p (P.reflectionPerm i i)) :
    (∃ i ∈ posRootsFinset P b, p i) ↔ ∃ i, p i := by
  refine ⟨fun ⟨i, _, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ?_⟩
  by_cases hi : b.IsPos i
  · exact ⟨i, by simpa using hi, h⟩
  · exact ⟨P.reflectionPerm i i, by simpa using hi, hp i h⟩

omit [Finite ι] in
variable {P} in
/-- `⟨x, (-β)^∨⟩ + ht (-β)^∨ = -(⟨x, β^∨⟩ + ht β^∨)`, where `⟨x, β^∨⟩ + ht β^∨` is `⟨x + ρ, β^∨⟩`
for the Weyl vector `ρ`. -/
theorem _root_.RootPairing.Base.coroot'_add_height_flip_reflectionPerm_self (x : M) (i : ι) :
    P.coroot' (P.reflectionPerm i i) x + (b.flip.height (P.reflectionPerm i i) : R) =
      -(P.coroot' i x + (b.flip.height i : R)) := by
  let := P.indexNeg
  have h : b.flip.height (P.reflectionPerm i i) = -b.flip.height i :=
    b.flip.height_reflectionPerm_self i
  rw [h, coroot'_reflectionPerm_self, LinearMap.neg_apply, Int.cast_neg, neg_add]

variable {P b} in
/-- **A positive root whose coroot has height less than `m` satisfies `m ∤ ht β^∨`**, where `ht β^∨`
is `⟨ρ, β^∨⟩` for the Weyl vector `ρ`. -/
theorem _root_.RootPairing.Base.IsPos.not_dvd_height_flip_of_lt [IsDomain R] [P.IsCrystallographic]
    {i : ι} (hi : b.IsPos i) {m : ℕ} (h : b.flip.height i < m) :
    ¬(m : ℤ) ∣ b.flip.height i := fun hm ↦
  have := b.isReduced
  have := P.flip_isReduced
  h.not_ge (Int.le_of_dvd ((Base.isPos_flip_iff P b i).mpr hi) hm)

end TauCeti
