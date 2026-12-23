/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Density
public import TauCeti.RepresentationTheory.Continuous.KillingPolynomials

/-!
# Rank and characteristic polynomials of a seed representation

Adapted from `New.GaloisRep.card_eq_and_eventually_charpoly_eq_of_hasNoSmallRelations` in
`src/Lib/GaloisRep/Main/SeedRepresentation.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix Polynomial Function Filter Topology NumberField IsDedekindDomain

namespace TauCeti.GaloisRep

variable {E k K : Type*} [Field E] [NumberField E] [CommRing K] [Field k] [Algebra K k]
  [FaithfulSMul K k] [TopologicalSpace k] [IsTopologicalRing k] [T1Space k] {a b : ℕ}

/-- The rank criterion for killing polynomials on a dense set yields characteristic polynomials
along most Frobenii, when its torus condition is supplied by a Hodge–Tate frame. -/
theorem card_eq_and_eventually_charpoly_eq_of_hasNoSmallRelations
    (r : Field.absoluteGaloisGroup E →* GL (Fin b) K)
    (hr : Continuous fun g ↦ (r g : Matrix (Fin b) (Fin b) K).map (algebraMap K k))
    (hspan : ∀ v : Fin b → K,
      diagonal v ∈ Submodule.span K (Set.range fun g ↦ (r g : Matrix (Fin b) (Fin b) K)))
    {P : HeightOneSpectrum (𝓞 E) → K[X]}
    (hkill : ∀ᶠ y in mostFrobenii E, (P y.place).IsMonicOfDegree a ∧
      aeval (r y.frob : Matrix (Fin b) (Fin b) K) (P y.place) = 0)
    {e : Fin a → ℤ} (he : HasNoSmallRelations ((a + 1) ^ 2) e)
    {κ : Fin b → ℤ} (hκ : ∀ i, e i ∈ Set.range κ) (Q : GL (Fin b) k)
    (htorus : ∀ h : MvPolynomial (Fin b × Fin b) k,
      (∀ᶠ g in 𝓝 1, MvPolynomial.aeval
        (uncurry ((Q : Matrix (Fin b) (Fin b) k) *
          (r g : Matrix (Fin b) (Fin b) K).map (algebraMap K k))) h = 0) →
      MvPolynomial.aeval (uncurry (diagonal (fun j ↦ AddMonoidAlgebra.single (κ j) (1 : k)) *
        (Q : Matrix (Fin b) (Fin b) k).map (algebraMap k (AddMonoidAlgebra k ℤ)))) h = 0) :
    b = a ∧ ∀ᶠ y in mostFrobenii E, (r y.frob : Matrix (Fin b) (Fin b) K).charpoly = P y.place := by
  have hd : Dense {g | ∃ p : K[X], p.IsMonicOfDegree (Fintype.card (Fin a)) ∧
      aeval (r g : Matrix (Fin b) (Fin b) K) p = 0} :=
    Filter.Eventually.dense_of_mostFrobenii <| hkill.mono fun y hy ↦ ⟨P y.place, by simpa using hy⟩
  have hbound : Fintype.card (Fin a) * (Fintype.card (Fin a) + 1) / 2 ≤ (a + 1) ^ 2 := by
    rw [Fintype.card_fin]
    exact (Nat.div_le_self _ _).trans (by nlinarith)
  obtain ⟨hc, U, hU, hUd, hchar⟩ :=
    r.card_eq_and_exists_isOpen_dense_charpoly_eq hr hspan hd (he.mono hbound) hκ Q htorus
  have hUev : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E, y.frob ∈ U := by
    refine mem_mostFrobenii_iff.mpr fun V hV hVne ↦
      ⟨V ∩ U, Set.inter_subset_left, hV.inter hU, ?_, .of_forall fun _ _ _ h ↦ h.2⟩
    exact hUd.inter_open_nonempty V hV hVne
  refine ⟨by simpa using hc, ?_⟩
  filter_upwards [hkill, hUev] with y hy hyU
  refine hchar _ hyU _ ?_ hy.2
  simpa [hc] using hy.1

end TauCeti.GaloisRep

#lint only simpNF unusedArguments
