/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.DirectSum.Basis
public import TauCeti.LinearAlgebra.Basis.Semilinear
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.BasedModule.Basic
import TauCeti.Algebra.DirectSum.Submodule
import TauCeti.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Crystal.DirectSum

/-!
# Direct sums of based modules

Let `P_s` be based modules over a quantized enveloping algebra, for the same rings `A` and `O` and
the same set of simple roots, with bases `c_s` and bar maps `φ_s`. Then `⨁ P_s` is a based module:
its basis is the union of the images of the `c_s`, and its bar map acts on each summand `P_s` as
`φ_s`. The number of summands can be infinite.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsBasedModule.directSum`: direct sums, for any basis and bar
  map of `⨁ P_s` that restrict to the given ones.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBasedModule.directSum_basis`: the same for the basis
  `DFinsupp.basis c` and the semilinear map that fixes it.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  27.1.2.
-/

public section

open Module Submodule _root_.DirectSum TauCeti.DirectSum

namespace TauCeti.QuantizedEnvelopingAlgebra.IsBasedModule

variable {ι S X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  [DecidableEq S] {D : CartanDatum ι X Y} {q : K} {P I : S → Type*} [∀ s, AddCommGroup (P s)]
  [∀ s, Module K (P s)] [∀ s, Module (QuantizedEnvelopingAlgebra D q) (P s)]
  [∀ s, IsScalarTower K (QuantizedEnvelopingAlgebra D q) (P s)] {J : Set ι}
  {hM : ∀ s, IsIntegrableAlong D q (P s) J}
  {hgen : ∀ i ∈ J, IsGenericQuantumParameter (q ^ D.symmetrizer i)} {A O : Type*} [CommSemiring A]
  [Algebra A K] [∀ s, Module A (P s)] [∀ s, IsScalarTower A K (P s)] [CommRing O] [IsLocalRing O]
  [Algebra O K] [IsFractionRing O K] [∀ s, Module O (P s)] [∀ s, IsScalarTower O K (P s)]
  {σ : K →+* K} {φ : ∀ s, P s →ₛₗ[σ] P s} {c : ∀ s, Basis (I s) K (P s)}

/-- **Direct sums of based modules.** Let `K` be the fraction field of the local ring `O`, and let
the `P_s` be based modules with bases `c_s` and bar maps `φ_s`. If the basis `B` of `⨁ P_s` is the
union of the images of the `c_s`, and `Ψ` acts on each summand as `φ_s`, then `⨁ P_s` with `B` and
`Ψ` is a based module. -/
theorem directSum {Ψ : (⨁ s, P s) →ₛₗ[σ] ⨁ s, P s} {B : Basis (Σ s, I s) K (⨁ s, P s)}
    (h : ∀ s, IsBasedModule (hM s) hgen A O (φ s) (c s))
    (hB : ∀ s j, B ⟨s, j⟩ = lof K S P s (c s j))
    (hΨ : ∀ s x, Ψ (lof K S P s x) = lof K S P s (φ s x)) :
    IsBasedModule (.directSum hM) hgen A O Ψ B where
  __ := IsBarBasis.directSum (fun s => (h s).toIsBarBasis) hB hΨ
  isCrystalBasis := by
    have hr : ⋃ s, lof K S P s '' Set.range (c s) = Set.range B := by
      simp only [← Set.range_comp, Set.range_sigma_eq_iUnion_range, Function.comp_def, hB]
    have hL : piSubmodule (fun s => span O (Set.range (c s))) = span O (Set.range B) := by
      rw [piSubmodule_eq_iSup_map_lof, ← hr, span_iUnion]
      refine iSup_congr fun s => ?_
      rw [map_span]
      exact congrArg (span O) (Set.image_congr fun x _ => lof_eq_lof O K s x)
    rw [← hL, ← hr]
    exact IsCrystalBasis.directSum_lusztig (g := ((↑) : J → ι)) fun s => (h s).isCrystalBasis

omit [DecidableEq S] in
/-- **Direct sums of based modules**, for the basis `DFinsupp.basis c` of `⨁ P_s`, whose members
are the images of the members of the bases `c_s`, and the semilinear map that fixes this basis. -/
theorem directSum_basis (h : ∀ s, IsBasedModule (hM s) hgen A O (φ s) (c s)) :
    IsBasedModule (.directSum hM) hgen A O
      ((DFinsupp.basis c : Basis (Σ s, I s) K (⨁ s, P s)).semilinearMap σ
        (DFinsupp.basis c : Basis (Σ s, I s) K (⨁ s, P s)))
      (DFinsupp.basis c : Basis (Σ s, I s) K (⨁ s, P s)) := by
  classical
  have hB (s : S) (j : I s) :
      (DFinsupp.basis c : Basis (Σ s, I s) K (⨁ s, P s)) ⟨s, j⟩ = lof K S P s (c s j) :=
    (DFinsupp.basis_apply c ⟨s, j⟩).trans (single_eq_lof K s (c s j))
  refine directSum h hB fun s x => ?_
  -- Both sides are semilinear in `x`, and they agree on the basis `c s`.
  refine LinearMap.congr_fun (f := LinearMap.comp _ (lof K S P s))
    (g := (lof K S P s).comp (φ s)) ((c s).ext fun j => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, (h s).map_basis, ← hB,
    Basis.semilinearMap_apply_self]

end TauCeti.QuantizedEnvelopingAlgebra.IsBasedModule
