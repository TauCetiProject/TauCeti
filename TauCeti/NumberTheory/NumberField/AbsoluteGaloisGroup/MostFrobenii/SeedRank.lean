/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Density
public import TauCeti.RepresentationTheory.Continuous.KillingPolynomials

/-!
# Rank and characteristic polynomials from most Frobenii

Killing polynomials of a common degree along most Frobenii determine the rank and characteristic
polynomials of a representation whose matrix span contains the diagonals, when the vanishing
locus near the identity contains a suitable translate of a weight torus.

Adapted from `New.GaloisRep.card_eq_and_eventually_charpoly_eq_of_hasNoSmallRelations` in
`src/Lib/GaloisRep/Main/SeedRepresentation.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix Polynomial Function Filter Topology NumberField IsDedekindDomain
open TauCeti TauCeti.GaloisRep

namespace MonoidHom

variable {E k K N ι M : Type*} [Field E] [NumberField E] [CommRing K] [Field k] [Algebra K k]
  [FaithfulSMul K k] [TopologicalSpace k] [IsTopologicalRing k] [T1Space k]
  [Fintype N] [DecidableEq N] [Fintype ι] [AddCommMonoid M] [UniqueSums M]

/-- If the matrix span of `r` contains the diagonals, the weights `e` have no small relations
and occur among `κ`, and polynomials vanishing at `Q * r g` near the identity also vanish
on the translate of the weight torus by `Q`, then monic killing polynomials of degree
`Fintype.card ι` along most Frobenii force `r` to have that rank and are its characteristic
polynomials along most Frobenii. -/
theorem card_eq_and_eventually_charpoly_eq_of_hasNoSmallRelations
    (r : Field.absoluteGaloisGroup E →* GL N K)
    (hr : Continuous fun g ↦ (r g : Matrix N N K).map (algebraMap K k))
    (hspan : ∀ v : N → K,
      diagonal v ∈ Submodule.span K (Set.range fun g ↦ (r g : Matrix N N K)))
    {P : HeightOneSpectrum (𝓞 E) → K[X]}
    (hkill : ∀ᶠ y in mostFrobenii E, (P y.place).IsMonicOfDegree (Fintype.card ι) ∧
      aeval (r y.frob : Matrix N N K) (P y.place) = 0)
    {e : ι → M} (he : HasNoSmallRelations (Fintype.card ι * (Fintype.card ι + 1) / 2) e)
    {κ : N → M} (hκ : ∀ i, e i ∈ Set.range κ) (Q : GL N k)
    (htorus : ∀ h : MvPolynomial (N × N) k,
      (∀ᶠ g in 𝓝 1, MvPolynomial.aeval
        (uncurry ((Q : Matrix N N k) *
          (r g : Matrix N N K).map (algebraMap K k))) h = 0) →
      MvPolynomial.aeval (uncurry (diagonal (fun j ↦ AddMonoidAlgebra.single (κ j) (1 : k)) *
        (Q : Matrix N N k).map (algebraMap k (AddMonoidAlgebra k M)))) h = 0) :
    Fintype.card N = Fintype.card ι ∧
      ∀ᶠ y in mostFrobenii E, (r y.frob : Matrix N N K).charpoly = P y.place := by
  have hd : Dense {g | ∃ p : K[X], p.IsMonicOfDegree (Fintype.card ι) ∧
      aeval (r g : Matrix N N K) p = 0} :=
    Filter.Eventually.dense_of_mostFrobenii <| hkill.mono fun y hy ↦ ⟨P y.place, hy⟩
  obtain ⟨hc, U, hU, hUd, hchar⟩ :=
    r.card_eq_and_exists_isOpen_dense_charpoly_eq hr hspan hd he hκ Q htorus
  have hUev : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E, y.frob ∈ U := by
    refine mem_mostFrobenii_iff.mpr fun V hV hVne ↦
      ⟨V ∩ U, Set.inter_subset_left, hV.inter hU, ?_, .of_forall fun _ _ _ h ↦ h.2⟩
    exact hUd.inter_open_nonempty V hV hVne
  refine ⟨hc, ?_⟩
  filter_upwards [hkill, hUev] with y hy hyU
  refine hchar _ hyU _ ?_ hy.2
  simpa [hc] using hy.1

end MonoidHom
