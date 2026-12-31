/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.WeightFiltration
public import TauCeti.Algebra.Lie.Sl2.WeightedDiagram.Characteristic
import TauCeti.Algebra.Lie.AdjointAction.Regular
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.G2
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.F4
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.E6
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.E7
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.RootProfile.E8

/-!
# Recognition of exceptional neutral elements by the adjoint filtration

In each exceptional type the dimensions of the adjoint weight filtration recover the inner
orbit of the neutral element of an `sl₂` triple, including the zero triple. This is the
neutral-element step in the exceptional case of Ciubotaru and Harris, *On the generalized
Ramanujan and Arthur conjectures over function fields*, arXiv:2311.15300v1, Appendix,
Lemma 10.9.

The jumps give the adjoint root profile of the characteristic supplied by
`TauCeti.IsSl2TripleOrZero.existsUnique_mem_candidateCharacteristics`. The five profile
injectivity theorems apply on candidate characteristics. This restriction matters in type
E₆, where the diagram involution can exchange distinct labellings with the same profile.
-/

public section

open LieAlgebra LieAlgebra.IsKilling LieModule Module MulAction

namespace TauCeti.IsSl2TripleOrZero

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra ℚ L] [FiniteDimensional K L] [IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] {b : (rootSystem H).Base}

/-- In a Killing Lie algebra with Cartan matrix of exceptional type, two zero-inclusive
`sl₂` triples have equal adjoint filtration dimensions in every degree exactly when their
neutral elements are inner-conjugate. The numbering `σ` identifies the simple roots with
the nodes of the Bourbaki diagram. -/
theorem finrank_weightFiltration_adjoint_eq_iff_mem_orbit_of_exceptional
    {h e f h' e' f' : L} (T : IsSl2TripleOrZero h e f) (T' : IsSl2TripleOrZero h' e' f')
    {t : DynkinType} (ht : t = .G2 ∨ t = .F4 ∨ t = .E6 ∨ t = .E7 ∨ t = .E8)
    (σ : b.support ≃ Fin t.rank)
    (hσ : ∀ i j, b.cartanMatrix i j = t.cartanMatrix (σ i) (σ j)) :
    (∀ i : ℤ, finrank K (weightFiltration K h L i) = finrank K (weightFiltration K h' L i)) ↔
      h' ∈ orbit (intLieAlgebra K L) h := by
  rw [finrank_weightFiltration_eq_iff_finrank_eigenspace_eq, ← ad_eq_toEnd]
  have invariant {u v : L} (hv : v ∈ orbit (intLieAlgebra K L) u) (m : ℤ) :
      finrank K ((ad K L v).eigenspace (m : K)) = finrank K ((ad K L u).eigenspace (m : K)) := by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hv
    rw [Subgroup.smul_def, ← intLieAlgebraLieEquiv_apply, LieEquiv.finrank_eigenspace_ad_apply]
  refine ⟨fun heq ↦ ?_, fun ho m ↦ (invariant ho m).symm⟩
  have hv : t.Valid := by rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp
  have hinj : Set.InjOn (fun a : Fin t.rank → Fin 3 ↦
      t.adjointRootProfile hv (fun i ↦ (a i : ℤ))) (t.candidateCharacteristics hv) := by
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact DynkinType.adjointRootProfile_G2_injOn_candidateCharacteristics hv
    · exact DynkinType.adjointRootProfile_F4_injOn_candidateCharacteristics hv
    · exact DynkinType.adjointRootProfile_E6_injOn_candidateCharacteristics hv
    · exact DynkinType.adjointRootProfile_E7_injOn_candidateCharacteristics hv
    · exact DynkinType.adjointRootProfile_E8_injOn_candidateCharacteristics hv
  obtain ⟨a, ⟨ha, x, hx, hxa⟩, -⟩ := T.existsUnique_mem_candidateCharacteristics b hv σ hσ
  obtain ⟨a', ⟨ha', y, hy, hya⟩, -⟩ := T'.existsUnique_mem_candidateCharacteristics b hv σ hσ
  have haa : a = a' := by
    apply hinj ha ha'
    apply Finsupp.ext
    intro m
    dsimp only
    rw [← b.finrank_ad_eigenspace_eq_adjointRootProfile hv σ hσ x (fun i ↦ (a i : ℤ))
          (fun i ↦ by simpa using hxa i),
        ← b.finrank_ad_eigenspace_eq_adjointRootProfile hv σ hσ y (fun i ↦ (a' i : ℤ))
          (fun i ↦ by simpa using hya i), invariant hx, invariant hy, heq]
  subst a'
  have hxy : x = y := by
    apply Module.eval_apply_injective K
    apply b.toWeightBasis.ext
    intro i
    simpa using (hxa i).trans (hya i).symm
  subst y
  exact orbit_eq_iff.mp ((orbit_eq_iff.mpr hy).symm.trans (orbit_eq_iff.mpr hx))

end TauCeti.IsSl2TripleOrZero
