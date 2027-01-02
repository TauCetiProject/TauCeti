/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
public import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower

/-!
# Decomposition groups and characters

When a group of multiplicative type splits over the base completion, the decomposition
group acts trivially on the characters defined over the number field extension.
-/

public section

open IsDedekindDomain NumberField
open scoped AdicCompletionExtension NumberField Pointwise TensorProduct

namespace TauCeti.MultiplicativeType

variable {k L H : Type*} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [CommRing H] [HopfAlgebra k H]

/-- Let `L/k` be a number field extension and let `w` lie above `v`. If the group over
`k` splits over the completion at `v`, every character defined over `L` is fixed by
`k`-automorphisms of `L` stabilizing `w`. -/
theorem smul_characterGroup_eq_self_of_splitsOver_adicCompletion
    {v : HeightOneSpectrum (𝓞 k)} {w : HeightOneSpectrum (𝓞 L)}
    [w.asIdeal.LiesOver v.asIdeal] (hv : SplitsOver k (v.adicCompletion k) H)
    (σ : MulAction.stabilizer (L ≃ₐ[k] L) w.asIdeal) (χ : CharacterGroup k L H) :
    (σ : L ≃ₐ[k] L) • χ = χ := by
  let E := w.adicCompletion L
  let τ : E ≃ₐ[k] E := (HeightOneSpectrum.decompositionHom v w σ).restrictScalars k
  have hτ (x : L) : τ (algebraMap L E x) = algebraMap L E ((σ : L ≃ₐ[k] L) x) :=
    HeightOneSpectrum.decompositionHom_algebraMap σ x
  have he : groupLikeScalarTowerHom (K := E) ((σ : L ≃ₐ[k] L) • χ) =
      groupLikeScalarTowerHom χ := by
    rw [groupLikeScalarTowerHom_smul τ (σ : L ≃ₐ[k] L) hτ χ]
    exact GroupLike.smul_eq_self_of_span_eq_top hv
      (fun z ↦ (HeightOneSpectrum.decompositionHom v w σ).commutes z) _
  apply GroupLike.val_injective
  apply TensorProduct.map_injective_of_flat_flat
    (IsScalarTower.toAlgHom k L E).toLinearMap (AlgHom.id k H).toLinearMap
    (algebraMap L E).injective Function.injective_id
  simpa only [val_groupLikeScalarTowerHom, ← AlgHom.toLinearMap_apply,
    Algebra.TensorProduct.toLinearMap_map, TensorProduct.AlgebraTensorModule.map_eq] using
    congrArg (GroupLike.val (R := E) (A := E ⊗[k] H)) he

/-- Let `L` be a number field and let `w` lie above the prime `p`. If the group over
`ℚ` splits over `ℚ_[p]`, every character defined over `L` is fixed by
`ℚ`-automorphisms of `L` stabilizing `w`. -/
theorem smul_characterGroup_eq_self_of_splitsOver_padic
    {L H : Type*} [Field L] [NumberField L] [CommRing H] [HopfAlgebra ℚ H]
    (p : ℕ) [Fact p.Prime] (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal]
    (hp : SplitsOver ℚ ℚ_[p] H)
    (σ : MulAction.stabilizer (L ≃ₐ[ℚ] L) w.asIdeal) (χ : CharacterGroup ℚ L H) :
    (σ : L ≃ₐ[ℚ] L) • χ = χ := by
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩
  -- Padic.adicCompletionEquiv uses the adic-completion ℚ-algebra, whereas
  -- instance search would select the characteristic-zero ℚ-algebra.
  let _ : Algebra ℚ (v.adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  let e : ℚ_[p] ≃+* v.adicCompletion ℚ :=
    RingEquiv.ofClass (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩)
  -- Transport the p-adic algebra through e. Uniqueness of the rational algebra map
  -- gives the compatible scalar tower.
  let _ : Algebra ℚ_[p] (v.adicCompletion ℚ) := e.toRingHom.toAlgebra
  have : IsScalarTower ℚ ℚ_[p] (v.adicCompletion ℚ) := .of_algebraMap_eq fun x ↦
    DFunLike.congr_fun
      (Subsingleton.elim (algebraMap ℚ (v.adicCompletion ℚ))
        (e.toRingHom.comp (algebraMap ℚ ℚ_[p]))) x
  exact smul_characterGroup_eq_self_of_splitsOver_adicCompletion (v := v) (w := w)
    (span_groupLike_eq_top_of_scalarTower hp) σ χ

end TauCeti.MultiplicativeType
