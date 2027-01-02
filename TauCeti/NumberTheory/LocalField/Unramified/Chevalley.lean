/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.Comorphism
public import TauCeti.NumberTheory.LocalField.Unramified.Points

/-!
# The Frobenius of an unramified Chevalley group as a twisted Frobenius

Let `E` be a nonarchimedean local field, `φ` the Frobenius of its completed maximal unramified
extension `Breve E`, and `𝒢` the split simply connected Chevalley group of Dynkin type `t`. A
symmetry `σ` of the Dynkin diagram gives the endomorphism `F = γ_σ ∘ 𝒢(φ)` of the group
`𝒢(Breve E)` of matrices, where `γ_σ` is the graph automorphism. For a field `k` with `E` as a
`k`-algebra, this group is the group of points of the base change of `𝒢` to `k`, and this file
identifies `F` with the endomorphism `BialgEquiv.twistedFrobenius` of these points. So the results
on the twisted Frobenius of an affine group over `k` apply to the fixed points of `F`.

## Main results

* `TauCeti.DynkinType.baseChangePointsMulEquiv_comp_chevalleyGraphAut_comp_map_frobenius`: `F` is a
  twisted Frobenius.

## References

* J. Tits, *Reductive groups over local fields*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 1 (1979), §1.10.
-/

public section

open ValuativeRel
open scoped TensorProduct

-- Use the `ℤ`-module structure of the coordinate algebra in its tensor products.
attribute [local instance high] Algebra.toModule

namespace TauCeti.DynkinType

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

open MaxUnramifiedCompletion

variable {t : DynkinType} (ht : t.Valid) {σ : Equiv.Perm (Fin t.rank)}
  (hσ : σ ∈ t.diagramSymmetry)

/-- The Frobenius `γ_σ ∘ 𝒢(φ)` on the points over `A`. -/
local notation "Φ[" A ", " φ "]" => MonoidHom.comp
  (MulEquiv.toMonoidHom (chevalleyGraphAut ht hσ A))
  (GeneralLinear.IntegralPointsPresentation.map (ChevalleyDatum.pointsPresentation
    (scChevalleyDatum t ht) A) (ChevalleyDatum.pointsPresentation (scChevalleyDatum t ht) A)
    (RingHomClass.toRingHom φ))

variable (E) in
/-- **The Frobenius of an unramified group as a twisted Frobenius.** Let `E` be an algebra over a
field `k`. The identification of `𝒢(Breve E)` with the points of the base change of `𝒢` to `k`
carries `F = γ_σ ∘ 𝒢(φ)` to the twisted Frobenius `x ↦ φ ∘ x ∘ γ⁻¹`, where `γ` is the automorphism
`chevalleyGraphBialgEquiv` of the coordinate algebra. -/
theorem baseChangePointsMulEquiv_comp_chevalleyGraphAut_comp_map_frobenius (k : Type*) [Field k]
    [Algebra k E] :
    ((t.scChevalleyDatum ht).baseChangePointsMulEquiv k (Breve E) : _ →* _).comp
        Φ[Breve E, MaxUnramifiedCompletion.frobenius E] =
      ((t.chevalleyGraphBialgEquiv ht hσ k).twistedFrobenius E).comp
        ((t.scChevalleyDatum ht).baseChangePointsMulEquiv k (Breve E) : _ →* _) := by
  have hφ : (((MaxUnramifiedCompletion.frobenius E).restrictScalars k).toAlgHom :
      Breve E →+* Breve E) = RingHomClass.toRingHom (MaxUnramifiedCompletion.frobenius E) :=
    RingHom.ext fun x ↦ AlgEquiv.restrictScalars_apply k _ x
  refine MonoidHom.ext fun g ↦ ?_
  have h := t.twistedMapValue_chevalleyGraphBialgEquiv ht hσ
    ((MaxUnramifiedCompletion.frobenius E).restrictScalars k).toAlgHom g
  rw [hφ, ← BialgEquiv.twistedFrobenius_def] at h
  rw [MonoidHom.comp_apply, MonoidHom.coe_ofClass, ← h, MonoidHom.comp_apply, MonoidHom.coe_ofClass]

end TauCeti.DynkinType
