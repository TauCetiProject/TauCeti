/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Theta.TranslationKernel
import TauCeti.AlgebraicGeometry.AbelianScheme.Etale
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Scheme.Connected.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Equalizer

/-!
# Points of the pairing kernel of a theta structure over a local ring

Let `A` be an abelian scheme over a local ring `R` and `L` a line bundle on `A` with a theta
structure indexed by a finite abelian group `H`, whose coordinates span the global sections of `L`
and define a monomorphism to projective space. The order of `H` kills every section of `A` in the
kernel `K(L)` of the pairing of `L` that commutes with the points of the theta structure, and it is
invertible in `R`, so these sections are unramified over `R`: such a section is trivial as soon as
its restriction to some nonempty scheme over `Spec R` is killed by an integer prime to the order of
`H`. In particular `K(L)` has no nontrivial section which becomes killed by a power of the residue
characteristic of `R` after such a restriction.

## Main results

* `TauCeti.AlgebraicGeometry.IsThetaStructure.eq_one_of_mem_pairingKernel_of_comp_pow_eq_one`: a
  section in the kernel of the pairing whose restriction to a nonempty scheme is killed by an
  integer prime to the order of `H` is the unit section.
* `TauCeti.AlgebraicGeometry.IsThetaStructure.eq_one_of_mem_pairingKernel_of_comp_prime_pow_eq_one`:
  the same when the restriction is killed by a power of a prime that is not invertible in `R`.

## References

* D. Mumford, *On the equations defining abelian varieties I*, Invent. Math. 1 (1966),
  287–354, §§1–2.
* Adapted from `New.ThetaObject.HasSpanningCoords.eq_zero_of_isTranslationLift` and
  `New.ThetaObject.HasSpanningCoords.eq_zero_of_pairing_eq_zero` in
  `src/Lib/Shimura/ThetaModuli/ThetaFamilyRigidity.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
  restated for one theta structure on an abelian scheme over a local ring.
-/

public section

open CategoryTheory MonoidalCategory Submodule

open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.IsThetaStructure

open _root_.AlgebraicGeometry

variable {R : Type u} [CommRing R] [IsLocalRing R] {A : AbelianScheme (Spec (.of R))}
  {H : Type u} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
  {z : Multiplicative H →* (𝟙_ (Over (Spec (.of R))) ⟶ A.toOver)}
  {L : InvertibleSheaf A.toOver.left} {X : H → Γ(L.obj, ⊤)} {c : H → AddChar H R}

/-- **The pairing kernel of a theta structure is unramified.** Let `L` be a line bundle on an
abelian scheme `A` over a local ring `R`, with a theta structure whose coordinates `X s`, `s ∈ H`,
span the global sections of `L` and define a monomorphism to projective space, and suppose that
every global function on `A` comes from `R`. A section `y` of `A` in the kernel of the pairing of
`L`, commuting with the points `z s`, is the unit section if its restriction to some nonempty scheme
over `Spec R` is killed by an integer `m` prime to the order of `H`. -/
theorem eq_one_of_mem_pairingKernel_of_comp_pow_eq_one (h : IsThetaStructure Lg z L X c)
    (h_span : span R (Set.range X) = ⊤)
    (hR : Function.Surjective (Scheme.Modules.baseRingToGlobalSections R A.toOver.left))
    [Mono (L.projectiveMap X (Scheme.Modules.baseRingToGlobalSections R A.toOver.left)
      h.iSup_nonvanishingLocus_eq_top)]
    {y : 𝟙_ (Over (Spec (.of R))) ⟶ A.toOver}
    (hyz : ∀ s : H, y * z (.ofAdd s) = z (.ofAdd s) * y)
    (hy : y ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) (𝟙_ (Over (Spec (.of R)))))
    {m : ℕ} (hm : m.Coprime (Nat.card H)) {W : Over (Spec (.of R))} [Nonempty W.left]
    (q : W ⟶ 𝟙_ (Over (Spec (.of R)))) (hq : (q ≫ y) ^ m = 1) : y = 1 := by
  have hcard : IsUnit (((Nat.card H : ℕ) : ℤ) : Γ(Spec (.of R), ⊤)) :=
    (CommRingCat.isUnit_intCast_ΓSpec_iff (.of R) _).2 (by simpa using h.isUnit_card)
  have : Etale (𝟙 A.toOver ^ ((Nat.card H : ℕ) : ℤ)).left :=
    A.mulBy_eq_zpow _ ▸ A.etale_mulBy_left_of_isUnit hcard
  have : IsLocalRing Γ(Spec (.of R), ⊤) :=
    (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.isLocalRing
  have := Scheme.connectedSpace_of_isLocalRing_Γ (Spec (.of R))
  -- the underlying scheme of the unit object is `Spec R`, by definition
  have : PreconnectedSpace (𝟙_ (Over (Spec (.of R)))).left :=
    inferInstanceAs (PreconnectedSpace (Spec (.of R)))
  refine GroupScheme.eq_one_of_zpow_eq_one_of_comp_zpow_eq_one (n := (Nat.card H : ℕ)) ?_
    (Nat.isCoprime_iff_coprime.2 hm) q ?_
  · rw [zpow_natCast]
    exact h.pow_card_eq_one_of_mem_pairingKernel h_span hR hyz hy
  · rwa [zpow_natCast]

/-- **The pairing kernel of a theta structure has no torsion at the residue characteristic.** Let
`L` be a line bundle on an abelian scheme `A` over a local ring `R`, with a theta structure whose
coordinates span the global sections of `L` and define a monomorphism to projective space, and
suppose that every global function on `A` comes from `R`. Let `p` be a prime that is not invertible
in `R`. A section `y` of `A` in the kernel of the pairing of `L`, commuting with the points `z s`,
is the unit section if its restriction to some nonempty scheme over `Spec R` is killed by a power
of `p`. -/
theorem eq_one_of_mem_pairingKernel_of_comp_prime_pow_eq_one (h : IsThetaStructure Lg z L X c)
    (h_span : span R (Set.range X) = ⊤)
    (hR : Function.Surjective (Scheme.Modules.baseRingToGlobalSections R A.toOver.left))
    [Mono (L.projectiveMap X (Scheme.Modules.baseRingToGlobalSections R A.toOver.left)
      h.iSup_nonvanishingLocus_eq_top)]
    {y : 𝟙_ (Over (Spec (.of R))) ⟶ A.toOver}
    (hyz : ∀ s : H, y * z (.ofAdd s) = z (.ofAdd s) * y)
    (hy : y ∈ LineBundleClass.pairingKernel (LineBundleClass.mk L) (𝟙_ (Over (Spec (.of R)))))
    {p : ℕ} (hp : p.Prime) (hpR : ¬ IsUnit (p : R)) {k : ℕ} {W : Over (Spec (.of R))}
    [Nonempty W.left] (q : W ⟶ 𝟙_ (Over (Spec (.of R)))) (hq : (q ≫ y) ^ p ^ k = 1) : y = 1 :=
  h.eq_one_of_mem_pairingKernel_of_comp_pow_eq_one h_span hR hyz hy
    (((hp.coprime_iff_not_dvd).2 fun hdvd ↦
      hpR (isUnit_of_dvd_unit (Nat.cast_dvd_cast hdvd) h.isUnit_card)).pow_left k) q hq

end TauCeti.AlgebraicGeometry.IsThetaStructure
