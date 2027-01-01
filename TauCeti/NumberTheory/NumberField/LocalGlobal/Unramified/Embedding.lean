/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Completion
public import TauCeti.NumberTheory.LocalField.Unramified.Lattice
public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.NumberTheory.LocalField.Unramified.Existence
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Ramification.Index

/-!
# Embeddings of number fields in unramified extensions of a completion

Let `L/K` be an extension of number fields and `v` a finite place of `K` outside the ramified
support of `L/K`. A `K`-embedding of `L` into an extension field `Ω` of the completion `K_v` extends
to the completion `L_w` at some place `w` of `L` above `v`. Since `w` is unramified over `v`, the
image of `L_w` is a finite unramified extension of `K_v` in `Ω`, and it contains the image of `L`.

## Main results

* `AlgHom.exists_finiteUnramifiedSubextension_of_notMem_ramifiedSupport`: at a place outside the
  ramified support of `L/K`, every embedding of `L` over `K` in an extension field of `K_v` has
  image in a finite unramified extension of `K_v`.
* `TauCeti.NumberField.nonempty_algHom_breve_of_notMem_ramifiedSupport`: at such a place, `L` embeds
  over `K` in the completed maximal unramified extension of `K_v`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, §8 (extensions of valuations).
-/

public section

open IsDedekindDomain NumberField
open scoped AdicCompletionExtension

namespace AlgHom

open TauCeti

/-- **A number field embeds in an unramified extension of the completion at an unramified place.**
Let `L/K` be an extension of number fields and `v` a finite place of `K` outside its ramified
support. Every `K`-embedding of `L` into an extension field `Ω` of `K_v` has image in a finite
unramified subextension of `Ω / K_v`. -/
theorem exists_finiteUnramifiedSubextension_of_notMem_ramifiedSupport {K L Ω : Type*} [Field K]
    [NumberField K] [Field L] [NumberField L] [Algebra K L] {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ TauCeti.NumberField.ramifiedSupport K L) [Field Ω] [Algebra (v.adicCompletion K) Ω]
    [Algebra K Ω] [IsScalarTower K (v.adicCompletion K) Ω] (φ : L →ₐ[K] Ω) :
    ∃ M : FiniteUnramifiedSubextension (v.adicCompletion K) Ω, ∀ x, φ x ∈ M.val := by
  obtain ⟨w, hw, φ', hφ⟩ := exists_algHom_adicCompletion_eq L v φ
  -- Register the instance that `w` lies over `v` for the unramifiedness results below.
  have hLiesOver : w.asIdeal.LiesOver v.asIdeal := hw
  have : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    TauCeti.NumberField.isUnramifiedAway_ramifiedSupport v hv w.asIdeal
  have : IsUnramified (v.adicCompletion K) (w.adicCompletion L) :=
    HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt v w
  have : Module.Finite (v.adicCompletion K) (w.adicCompletion L) :=
    finite_of_valuativeExtension _ _
  have : Module.Finite (v.adicCompletion K) φ'.fieldRange :=
    .equiv φ'.equivFieldRange.toLinearEquiv
  have hle : φ'.fieldRange ≤ maximalUnramifiedExtension (v.adicCompletion K) Ω := by
    rw [φ'.fieldRange_eq_unramifiedExtension]
    exact unramifiedExtension_le_maximalUnramifiedExtension _ _ _
  exact ⟨⟨φ'.fieldRange,
    (isFiniteUnramifiedSubextension_iff_finite_and_le_maximalUnramifiedExtension _ _ _).mpr
      ⟨inferInstance, hle⟩⟩, fun x ↦ ⟨_, (hφ x).symm⟩⟩

end AlgHom

namespace TauCeti.NumberField

open MaxUnramifiedCompletion

/-- **A number field embeds in the completed maximal unramified extension at an unramified place.**
Let `L/K` be an extension of number fields and `v` a finite place of `K` outside its ramified
support. Then there is a `K`-embedding of `L` into the completion of the maximal unramified
extension of `K_v`. -/
theorem nonempty_algHom_breve_of_notMem_ramifiedSupport {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ ramifiedSupport K L) :
    Nonempty (L →ₐ[K] Breve (v.adicCompletion K)) := by
  let φ : L →ₐ[K] AlgebraicClosure (v.adicCompletion K) := IsAlgClosed.lift
  obtain ⟨M, hM⟩ := φ.exists_finiteUnramifiedSubextension_of_notMem_ramifiedSupport hv
  exact ⟨((IsScalarTower.toAlgHom (v.adicCompletion K) (Unramified (v.adicCompletion K))
    (Breve (v.adicCompletion K))).restrictScalars K).comp
      (φ.codRestrict ((Unramified (v.adicCompletion K)).toSubalgebra.restrictScalars K)
        fun x ↦ M.le_maximalUnramifiedExtension (hM x))⟩

end TauCeti.NumberField
