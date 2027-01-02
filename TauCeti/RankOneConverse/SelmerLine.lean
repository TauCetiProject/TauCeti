/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.Algebra.Module.Torsion.TateModule
public import TauCeti.GroupTheory.Divisible.FiniteCotype

import TauCeti.Algebra.Module.Torsion.TateModule.PadicQuotient
import TauCeti.LinearAlgebra.SesquilinearForm.Basic

/-!
# A `p`-primary Selmer group with a line of `p`-torsion is `ℚ_p / ℤ_p`

Let `S` be an abelian `p`-group whose `p`-torsion `S[p]` has `p` elements. By the finite-cotype
decomposition (`IsAddPGroup.nonempty_addEquiv_padicQuotient_or_isAddCyclic`), `S` is either
`ℚ_p / ℤ_p` or a nonzero finite cyclic group. Suppose `S` surjects onto a group `X` with kernel
inside the maximal divisible subgroup of `S`, and `X` carries an alternating `ℤ`-bilinear pairing
whose left radical lies in the maximal divisible subgroup of `X`. Then the finite cyclic case is
impossible: the kernel would be a divisible subgroup of a finite group, hence zero, so `X` would be
nonzero, finite and cyclic, and every alternating pairing on a cyclic group vanishes
(`LinearMap.IsAlt.eq_zero_of_span_singleton_eq_top`), so its radical would be all of `X`, while a
finite group has no nonzero divisible subgroup. Hence `S` is `ℚ_p / ℤ_p`, and its `p`-adic Tate
module is `ℤ_p`.

In the arithmetic instance `S` is the `p^∞`-Selmer group `Sel_{p^∞}(E/ℚ)` of an elliptic curve
with `E(ℚ)[p] = 0`, so that `Sel_{p^∞}(E/ℚ)[p]` is the `p`-Selmer group, assumed to be an
`𝔽_p`-line. The map `π` is the quotient onto `Sha(E/ℚ)[p^∞]`, whose kernel
`E(ℚ) ⊗ ℚ_p/ℤ_p` is divisible, and `b` is the Cassels–Tate pairing, which is alternating with
radical the maximal divisible subgroup. The conclusion `Sel_{p^∞}(E/ℚ) ≅ ℚ_p/ℤ_p` holds without
any finiteness assumption on `Sha(E/ℚ)`.

## Main results

* `IsAddPGroup.nonempty_addEquiv_padicQuotient_of_surjective_of_isAlt`: under the hypotheses
  above, `S ≃+ ℚ_p / ℤ_p`.
* `IsAddPGroup.nonempty_linearEquiv_tateModule_of_surjective_of_isAlt`: under the same
  hypotheses, `T_p S ≃ₗ[ℤ_p] ℤ_p`.

## References

* C. Skinner, *A converse to a theorem of Gross, Zagier, and Kolyvagin*, Ann. of Math. 191
  (2020), §3, proof of Theorem C.
* B. Poonen, M. Stoll, *The Cassels–Tate pairing on polarized abelian varieties*,
  Ann. of Math. 150 (1999), 1109–1149, for the alternating Cassels–Tate pairing of an elliptic
  curve.
-/

public section

open scoped AddSubgroup

open TauCeti.AddCommGroup

namespace IsAddPGroup

variable {p : ℕ} [Fact p.Prime] {S X Q : Type*} [AddCommGroup S] [AddCommGroup X]
  [AddCommGroup Q]

/-- **A Selmer group with a line of `p`-torsion is `ℚ_p / ℤ_p`.** Let `S` be an abelian `p`-group
whose `p`-torsion has `p` elements, and `π : S →+ X` a surjection whose kernel lies in the maximal
divisible subgroup of `S`. If `X` carries an alternating pairing whose left radical lies in the
maximal divisible subgroup of `X`, then `S` is `ℚ_p / ℤ_p`: the alternative of a nonzero finite
cyclic `S` is excluded, since an alternating pairing on a cyclic group vanishes. -/
theorem nonempty_addEquiv_padicQuotient_of_surjective_of_isAlt (hS : IsAddPGroup p S)
    (h : Nat.card S[p] = p) {π : S →+ X} (hπ : Function.Surjective π)
    (hker : π.ker ≤ maxDivisible S) {b : X →ₗ[ℤ] X →ₗ[ℤ] Q} (hb : b.IsAlt)
    (hrad : (LinearMap.ker b).toAddSubgroup ≤ maxDivisible X) :
    Nonempty (S ≃+ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) := by
  refine (hS.nonempty_addEquiv_padicQuotient_or_isAddCyclic h).resolve_right ?_
  rintro ⟨hfin, hcyc, hnt⟩
  -- A finite group has no nonzero divisible subgroup, so `π` is injective and `X` is cyclic.
  have hinj : Function.Injective π := by
    rw [← π.ker_eq_bot_iff, eq_bot_iff, ← maxDivisible_eq_bot_of_residuallyFinite (A := S)]
    exact hker
  have : Finite X := Finite.of_surjective π hπ
  have := isAddCyclic_of_surjective π hπ
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := X)
  have hspan : (ℤ ∙ g) = ⊤ := Submodule.eq_top_iff'.mpr fun x ↦
    Submodule.mem_span_singleton.mpr (AddSubgroup.mem_zmultiples_iff.mp (hg x))
  -- The radical of `b` is a divisible subgroup of a finite group, so `b` is nondegenerate.
  have hsep : b.SeparatingLeft := fun x hx ↦ by
    have hx' : x ∈ maxDivisible X := hrad (LinearMap.mem_ker.mpr (LinearMap.ext hx))
    rwa [maxDivisible_eq_bot_of_residuallyFinite, AddSubgroup.mem_bot] at hx'
  have := hb.subsingleton_of_span_singleton_eq_top hsep hspan
  exact not_subsingleton S hinj.subsingleton

/-- **The Tate module of a Selmer group with a line of `p`-torsion is `ℤ_p`.** Under the
hypotheses of `IsAddPGroup.nonempty_addEquiv_padicQuotient_of_surjective_of_isAlt`, the `p`-adic
Tate module of `S` is free of rank one over `ℤ_p`. -/
theorem nonempty_linearEquiv_tateModule_of_surjective_of_isAlt (hS : IsAddPGroup p S)
    (h : Nat.card S[p] = p) {π : S →+ X} (hπ : Function.Surjective π)
    (hker : π.ker ≤ maxDivisible S) {b : X →ₗ[ℤ] X →ₗ[ℤ] Q} (hb : b.IsAlt)
    (hrad : (LinearMap.ker b).toAddSubgroup ≤ maxDivisible X) :
    Nonempty (TauCeti.TateModule p S ≃ₗ[ℤ_[p]] ℤ_[p]) := by
  obtain ⟨e⟩ := hS.nonempty_addEquiv_padicQuotient_of_surjective_of_isAlt h hπ hker hb hrad
  obtain ⟨f⟩ := TauCeti.TateModule.nonempty_linearEquiv_padicQuotient p
  exact ⟨(TauCeti.TateModule.mapLinearEquiv e).trans f⟩

end IsAddPGroup
