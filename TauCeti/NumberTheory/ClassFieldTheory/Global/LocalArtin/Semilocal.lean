/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.FinitePlace
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.InfinitePlace
import TauCeti.NumberTheory.NumberField.Global.Places.Semilocal
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
import TauCeti.RingTheory.Norm.Subgroup

/-! # Semilocal norms as local Artin kernels

For a finite abelian Galois extension of number fields all completion factors above a place
have the same local Artin kernel as norm image. Thus the full algebra `Kᵥ ⊗[K] L` gives this
image without choosing a prolongation, by `normGroup_adicCompletion_baseChange_eq_ker_localArtinAt`
at finite places and `normGroup_completion_baseChange_eq_ker_infiniteLocalArtinAt` at infinity.
-/

public section
namespace TauCeti.ClassFieldTheory
open IsDedekindDomain _root_.NumberField GlobalNumberFields
open scoped TensorProduct AdicCompletionExtension
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver
variable (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [IsAbelianGalois K L]

/-- For abelian Galois extensions the finite local algebra has norm image the Artin kernel. -/
theorem normGroup_adicCompletion_baseChange_eq_ker_localArtinAt (v : HeightOneSpectrum (𝓞 K)) :
    normGroup (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) = (localArtinAt K L v).ker := by
  have := NumberField.of_module_finite K L
  have : Nonempty {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} := by
    obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
    exact ⟨⟨w, inferInstance⟩⟩
  exact (v.adicCompletionSemilocalEquiv K (𝓞 L) L).normGroup_eq_of_pi _ fun w ↦
    Subgroup.ext fun x ↦ by rw [MonoidHom.mem_ker, localArtinAt_eq_one_iff_mem_normGroup v w.val]

/-- For abelian Galois extensions the norm image at infinity is the local Artin kernel. -/
theorem normGroup_completion_baseChange_eq_ker_infiniteLocalArtinAt (v : InfinitePlace K) :
    normGroup v.Completion (v.Completion ⊗[K] L) = (infiniteLocalArtinAt K L v).ker := by
  have := NumberField.of_module_finite K L
  have : Nonempty {w : InfinitePlace L // w.LiesOver v} := by
    obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
    exact ⟨⟨w, inferInstance⟩⟩
  exact (infiniteSemilocalEquiv L v).normGroup_eq_of_pi _ fun w ↦ Subgroup.ext
    fun x ↦ by rw [MonoidHom.mem_ker, infiniteLocalArtinAt_eq_one_iff_mem_normGroup v w.val]
end TauCeti.ClassFieldTheory
