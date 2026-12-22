/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.ClusterAlgebra

/-!
# Base change of cluster algebras

Maps out of a base-changed cluster algebra are determined by the images of its generators, and
a base-changed algebra map into another cluster algebra is surjective once pure tensors hit the
generators along matching mutation words.
-/

public section

namespace TauCeti.Seed

open scoped TensorProduct

variable {𝕂 R I K B C D : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R]
  [Fintype I] [DecidableEq I] [DecidableEq K] [Semiring B] [Algebra R B]
  [CommSemiring C] [Algebra R C] [Semiring D] [Algebra C D]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

/-- Two algebra maps from a base-changed cluster algebra agree if they agree on pure tensors
with left factor one and right factor a reached mutable coordinate, an initial frozen coordinate,
or a selected frozen inverse. -/
theorem clusterAlgebra_baseChange_ext (s : Seed c row u B)
    (S : Set {i : I // i ∉ Set.range row}) ⦃f g : C ⊗[R] s.clusterAlgebra S →ₐ[C] D⦄
    (hm : ∀ t (ht : s.Reachable t) k,
      f (1 ⊗ₜ ⟨(t.chart.monomial (Finsupp.single (row k) 1) : B),
        coordinate_mem_clusterAlgebra ht S (row k)⟩) =
      g (1 ⊗ₜ ⟨_, coordinate_mem_clusterAlgebra ht S (row k)⟩))
    (hf : ∀ j,
      f (1 ⊗ₜ ⟨(s.chart.monomial (Finsupp.single j.val 1) : B),
        s.frozen_coordinate_mem_clusterAlgebra S j⟩) =
      g (1 ⊗ₜ ⟨_, s.frozen_coordinate_mem_clusterAlgebra S j⟩))
    (hi : ∀ j (hj : j ∈ S),
      f (1 ⊗ₜ ⟨(((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B),
        s.inv_frozen_mem_clusterAlgebra S hj⟩) =
      g (1 ⊗ₜ ⟨_, s.inv_frozen_mem_clusterAlgebra S hj⟩)) :
    f = g := by
  let : Algebra R D := Algebra.compHom D (algebraMap R C)
  have : IsScalarTower R C D := IsScalarTower.of_algebraMap_eq' rfl
  apply Algebra.TensorProduct.ext_ring
  apply AlgHom.ext_of_eq_adjoin (s.clusterAlgebra_def S)
  rintro _ ((hx | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
  · obtain ⟨t, ht, k, rfl⟩ := mem_clusterVariables_iff.mp hx
    exact hm t ht k
  · exact hf j
  · exact hi j hj

/-- A `C`-algebra homomorphism out of a base-changed cluster algebra `C ⊗[R] s.clusterAlgebra S`
into `t.clusterAlgebra S` is surjective once every mutation word from `t` exists from `s` and the
images of pure tensors `1 ⊗ₜ x` hit all coordinates along matching words; the selected frozen
inverses are then hit as well. -/
theorem clusterAlgebra_baseChange_surjective_of_words
    {𝕂' : Type*} [CommMonoidWithZero 𝕂'] {c' : CoefficientSystem 𝕂' C} {u' : Cˣ}
    (s : Seed c row u B) (t : Seed c' row u' D) (S : Set {i : I // i ∉ Set.range row})
    (f : C ⊗[R] s.clusterAlgebra S →ₐ[C] t.clusterAlgebra S)
    (hword : ∀ {w : List K} {t' : Seed c' row u' D}, t.IsMutationWord w t' →
      ∃ s', s.IsMutationWord w s')
    (hcoord : ∀ {w : List K} {s' : Seed c row u B} {t' : Seed c' row u' D}
      (hw_s : s.IsMutationWord w s') (_hw_t : t.IsMutationWord w t') (i : I),
      (f (1 ⊗ₜ ⟨(s'.chart.monomial (Finsupp.single i 1) : B),
        coordinate_mem_clusterAlgebra hw_s.reachable S i⟩) : D) =
        (t'.chart.monomial (Finsupp.single i 1) : D)) :
    Function.Surjective f := by
  -- The ambient value of `f (1 ⊗ₜ x)`, as a ring homomorphism out of `s.clusterAlgebra S`.
  let g : s.clusterAlgebra S →+* D := ((t.clusterAlgebra S).val.toRingHom.comp f.toRingHom).comp
    (Algebra.TensorProduct.includeRight (R := R) (A := C)).toRingHom
  have hg (x : s.clusterAlgebra S) : g x = (f (1 ⊗ₜ x) : D) := by
    simp only [g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, Subalgebra.coe_val]
  refine t.clusterAlgebra_algHom_surjective_of_generators S f (fun t' ht' k ↦ ?_)
    (fun j ↦ ⟨1 ⊗ₜ _, Subtype.ext (hcoord (.nil s) (.nil t) j.val)⟩)
    (fun j hj ↦ ⟨1 ⊗ₜ ⟨_, s.inv_frozen_mem_clusterAlgebra S hj⟩, Subtype.ext ?_⟩)
  · obtain ⟨w, hw_t⟩ := reachable_iff_exists_isMutationWord.mp ht'
    obtain ⟨s', hw_s⟩ := hword hw_t
    exact ⟨1 ⊗ₜ _, Subtype.ext (hcoord hw_s hw_t (row k))⟩
  · rw [← hg]
    exact s.clusterAlgebra_ringHom_inv_frozen_eq S g hj _
      ((hg _).trans (hcoord (.nil s) (.nil t) j.val))

end TauCeti.Seed
