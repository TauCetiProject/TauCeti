/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.Structure
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.ProcyclicProdCoordinate
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Algebra.MonoidAlgebra.MvPowerSeries
import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RepresentationTheory.GroupAlgebra.IdempotentEval
import TauCeti.RingTheory.RegularLocalRing.MvPowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# The Iwasawa algebra of the CM ray group

Let `K` be an imaginary quadratic field, `p` a prime (`p = 2` and `p = 3` included), `𝔣` a
modulus of `K`, and `G = Gal(K(p^∞ 𝔣)/K)` the CM ray group, with finite torsion subgroup `Δ`.
For a commutative `ℤ_p`-algebra `O` that is finite and free as a `ℤ_p`-module, such as the ring of
integers of a finite extension of `ℚ_p`, this file presents the Iwasawa algebra
`R_O = O[[G]]` (`TauCeti.completedGroupAlgebra O G`) as the power-series ring `O[Δ]⟦S, T⟧` in two
variables over the finite group ring `O[Δ]`.

A complement `Γ ≅ ℤ_p²` of `Δ` in `G`
(`exists_continuousMulEquiv_torsion_prod_rayTowerField_of_isTotallyComplex`)
gives `G ≃ₜ* Δ × (ℤ_p × ℤ_p)`, and the coordinate
`TauCeti.completedGroupAlgebra.prodPowerSeriesCoordinateProd` of `O[[Δ × (ℤ_p × ℤ_p)]]`,
transported along it, sends each element `δ` of the group ring to `δ` and the two variables to
`γ₀ - 1` and `γ₁ - 1` for elements `γ₀, γ₁` of `G`
(`TauCeti.ClassFieldTheory.exists_algEquiv_mvPowerSeries_completedGroupAlgebra_rayTowerField`).
In the construction these are the images of `1` in the two `ℤ_p` factors, but the theorem records
only that they are elements of `G`.
The isomorphism depends on the choice of `Γ`. Through it, `R_O` is a domain exactly when `Δ` is
trivial, for every domain `O` of this kind
(`TauCeti.ClassFieldTheory.isDomain_completedGroupAlgebra_rayTowerField_iff`).

More generally, `R_O` is a finite product of normal domains exactly when `p ∤ #Δ`, provided `O` is
a regular local ring, such as the ring of integers of a finite extension of `ℚ_p`, containing the
values of the characters of `Δ`
(`exists_ringEquiv_pi_isIntegrallyClosed_iff_not_dvd_natCard_torsion_rayTowerField`).
When `p ∤ #Δ`, the order `#Δ` is a unit of `O` and the character idempotents split
`O[Δ]⟦S, T⟧ ≅ O⟦S, T⟧[Δ]` into `∏_χ O⟦S, T⟧`, over the characters `χ : Δ → Oˣ`
(`TauCeti.ClassFieldTheory.exists_algEquiv_pi_mvPowerSeries_completedGroupAlgebra_rayTowerField`);
each factor is a regular local ring, hence factorial and integrally closed. Conversely, if `R_O`
is any product of domains, so is `O⟦S, T⟧[Δ]`, and there the norm element `N = ∑_{δ ∈ Δ} δ`, which
satisfies `N² = #Δ · N`, is a multiple of `#Δ`; this makes `#Δ` a unit of `O`, so `p ∤ #Δ`
(`TauCeti.ClassFieldTheory.not_dvd_natCard_torsion_rayTowerField_of_ringEquiv_pi`). So when
`p ∣ #Δ`, `R_O` is reduced but not even a product of domains.

## Main results

* `TauCeti.ClassFieldTheory.exists_algEquiv_mvPowerSeries_completedGroupAlgebra_rayTowerField`:
  `O[Δ]⟦S, T⟧ ≃ₐ[O] O[[Gal(K(p^∞ 𝔣)/K)]]`, by an isomorphism that is the identity on `Δ` and sends
  the variables to `γᵢ - 1` for elements `γᵢ` of the Galois group.
* `TauCeti.ClassFieldTheory.isDomain_completedGroupAlgebra_rayTowerField_iff`:
  `O[[Gal(K(p^∞ 𝔣)/K)]]` is a domain exactly when `Δ` is trivial.
* `TauCeti.ClassFieldTheory.not_dvd_natCard_torsion_rayTowerField_of_ringEquiv_pi`: if
  `O[[Gal(K(p^∞ 𝔣)/K)]]` is a product of domains, then `p ∤ #Δ`.
* `TauCeti.ClassFieldTheory.exists_algEquiv_pi_mvPowerSeries_completedGroupAlgebra_rayTowerField`:
  for `p ∤ #Δ`, `O[[Gal(K(p^∞ 𝔣)/K)]] ≃ₐ[O] ∏_{χ : Δ → Oˣ} O⟦S, T⟧`.
* `exists_ringEquiv_pi_isIntegrallyClosed_iff_not_dvd_natCard_torsion_rayTowerField`:
  `O[[Gal(K(p^∞ 𝔣)/K)]]` is a finite product of normal domains exactly when `p ∤ #Δ`.

## References

* A. A. Burungale and Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier, Kolyvagin
  and Rubin*, Ann. of Math. 203 (2026), §2.1.1.
* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), §15.1.
* J. Johnson-Leung and G. Kings, *On the equivariant main conjecture for imaginary quadratic
  fields*, J. reine angew. Math. 653 (2011), §4.1.
-/

public section

open IntermediateField NumberField TauCeti.GlobalNumberFields TauCeti.completedGroupAlgebra
open scoped NumberField IsMulCommutative

universe u

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {p : ℕ} [hp : Fact p.Prime]
  {𝔣 : Modulus K} (O : Type u) [CommRing O] [Algebra ℤ_[p] O] [Module.Free ℤ_[p] O]
  [Module.Finite ℤ_[p] O]

/-- **The Iwasawa algebra of the CM ray group is `O[Δ]⟦S, T⟧`.** For an imaginary quadratic field
`K`, a prime `p` and a modulus `𝔣`, let `Δ` be the torsion subgroup of `G = Gal(K(p^∞ 𝔣)/K)`, and
`O` a commutative `ℤ_p`-algebra that is finite and free as a `ℤ_p`-module. There is an isomorphism
`O[Δ]⟦X₀, X₁⟧ ≃ₐ[O] O[[G]]` that sends each element `δ` of the group ring `O[Δ]` to `δ`, and each
variable `Xᵢ` to `γᵢ - 1` for an element `γᵢ` of `G`. -/
theorem exists_algEquiv_mvPowerSeries_completedGroupAlgebra_rayTowerField
    (hK : Module.finrank ℚ K = 2) :
    ∃ (Φ : MvPowerSeries (Fin 2) (MonoidAlgebra O (CommGroup.torsion Gal(rayTowerField p 𝔣/K)))
        ≃ₐ[O] completedGroupAlgebra O Gal(rayTowerField p 𝔣/K))
      (γ : Fin 2 → Gal(rayTowerField p 𝔣/K)),
      (∀ δ : CommGroup.torsion Gal(rayTowerField p 𝔣/K),
        Φ (MvPowerSeries.C (MonoidAlgebra.single δ 1)) = of O Gal(rayTowerField p 𝔣/K) δ) ∧
      ∀ i, Φ (MvPowerSeries.X i) = of O Gal(rayTowerField p 𝔣/K) (γ i) - 1 := by
  obtain ⟨g, hg⟩ :=
    exists_continuousMulEquiv_torsion_prod_rayTowerField_of_isTotallyComplex (p := p) (𝔣 := 𝔣) hK
  have := finite_torsion_rayTowerField_of_isTotallyComplex p 𝔣 hK hp.out.ne_one
  have := discreteTopology_torsion_rayTowerField (p := p) (𝔣 := 𝔣)
  let Ψ := prodPowerSeriesCoordinateProd O (CommGroup.torsion Gal(rayTowerField p 𝔣/K))
    (isProP_multiplicative_padicInt p) (isProP_multiplicative_padicInt p)
    (topologicallyGenerates_ofAdd_one_padicInt p) (topologicallyGenerates_ofAdd_one_padicInt p)
  refine ⟨Ψ.trans (domCongr O g.symm),
    fun i ↦ g.symm (1, prodGenerator (Multiplicative.ofAdd (1 : ℤ_[p]))
      (Multiplicative.ofAdd (1 : ℤ_[p])) i),
    fun δ ↦ ?_, fun i ↦ ?_⟩
  · rw [AlgEquiv.trans_apply, prodPowerSeriesCoordinateProd_C_single_one, domCongr_of,
      g.symm_apply_eq.mpr (hg δ).symm]
  · rw [AlgEquiv.trans_apply, prodPowerSeriesCoordinateProd_X, map_sub, domCongr_of,
      map_one (domCongr O g.symm)]

/-- **The Iwasawa algebra of the CM ray group is a domain exactly when `Δ` is trivial.** For an
imaginary quadratic field `K`, a prime `p`, a modulus `𝔣` and a domain `O` that is a finite free
`ℤ_p`-algebra, `O[[Gal(K(p^∞ 𝔣)/K)]]` is a domain exactly when the torsion subgroup `Δ` of
`Gal(K(p^∞ 𝔣)/K)` is trivial. -/
theorem isDomain_completedGroupAlgebra_rayTowerField_iff [IsDomain O]
    (hK : Module.finrank ℚ K = 2) :
    IsDomain (completedGroupAlgebra O Gal(rayTowerField p 𝔣/K)) ↔
      Subsingleton (CommGroup.torsion Gal(rayTowerField p 𝔣/K)) := by
  obtain ⟨g, -⟩ :=
    exists_continuousMulEquiv_torsion_prod_rayTowerField_of_isTotallyComplex (p := p) (𝔣 := 𝔣) hK
  have := finite_torsion_rayTowerField_of_isTotallyComplex p 𝔣 hK hp.out.ne_one
  have := discreteTopology_torsion_rayTowerField (p := p) (𝔣 := 𝔣)
  rw [(domCongr O g).toMulEquiv.isDomain_iff]
  exact isDomain_prod_iff_subsingleton O _ (isProP_multiplicative_padicInt p)
    (isProP_multiplicative_padicInt p) (topologicallyGenerates_ofAdd_one_padicInt p)
    (topologicallyGenerates_ofAdd_one_padicInt p)

/-- **The Iwasawa algebra of the CM ray group is a product of domains only if `p ∤ #Δ`.** For an
imaginary quadratic field `K`, a prime `p`, a modulus `𝔣` and a nontrivial commutative
`ℤ_p`-algebra `O` that is finite and free as a `ℤ_p`-module, if `O[[Gal(K(p^∞ 𝔣)/K)]]` is
isomorphic to a product of rings without zero divisors, then `p` does not divide the order of the
torsion subgroup `Δ` of `Gal(K(p^∞ 𝔣)/K)`. -/
theorem not_dvd_natCard_torsion_rayTowerField_of_ringEquiv_pi [Nontrivial O]
    (hK : Module.finrank ℚ K = 2) {ι : Type*} {D : ι → Type*} [∀ i, Ring (D i)]
    [∀ i, NoZeroDivisors (D i)]
    (e : completedGroupAlgebra O Gal(rayTowerField p 𝔣/K) ≃+* Π i, D i) :
    ¬ p ∣ Nat.card (CommGroup.torsion Gal(rayTowerField p 𝔣/K)) := by
  obtain ⟨Φ, -⟩ :=
    exists_algEquiv_mvPowerSeries_completedGroupAlgebra_rayTowerField (p := p) (𝔣 := 𝔣) O hK
  have := finite_torsion_rayTowerField_of_isTotallyComplex p 𝔣 hK hp.out.ne_one
  let := Fintype.ofFinite (CommGroup.torsion Gal(rayTowerField p 𝔣/K))
  -- `R_O ≅ O⟦X₀, X₁⟧[Δ]` is a product of domains, so `#Δ` is a unit of `O⟦X₀, X₁⟧`, hence of `O`.
  have hu := RingEquiv.isUnit_natCard_of_monoidAlgebra
    (((MonoidAlgebra.mvPowerSeriesAlgEquiv O O _ (Fin 2)).trans Φ).toRingEquiv.trans e) ⊤
  rw [Subgroup.card_top] at hu
  have hu' := hu.map (MvPowerSeries.constantCoeff (σ := Fin 2) (R := O))
  rw [map_natCast, ← map_natCast (algebraMap ℤ_[p] O), isUnit_map_iff] at hu'
  exact PadicInt.isUnit_natCast_iff.1 hu'

/-- **When `p ∤ #Δ`, the Iwasawa algebra of the CM ray group splits over the characters of `Δ`.**
For an imaginary quadratic field `K`, a prime `p` and a modulus `𝔣`, let `Δ` be the torsion
subgroup of `G = Gal(K(p^∞ 𝔣)/K)`, and let `O` be a domain that is a finite free `ℤ_p`-algebra and
contains the values of the characters of `Δ`. If `p` does not divide `#Δ`, there is an isomorphism
`O[[G]] ≃ₐ[O] ∏_{χ : Δ → Oˣ} O⟦X₀, X₁⟧` under which each `δ ∈ Δ` has `χ`-component `χ(δ)` and, for
elements `γ₀, γ₁` of `G`, each `γᵢ` has `χ`-component `1 + Xᵢ`. -/
theorem exists_algEquiv_pi_mvPowerSeries_completedGroupAlgebra_rayTowerField [IsDomain O]
    [HasEnoughRootsOfUnity O (Monoid.exponent (CommGroup.torsion Gal(rayTowerField p 𝔣/K)))]
    (hK : Module.finrank ℚ K = 2)
    (hΔ : ¬ p ∣ Nat.card (CommGroup.torsion Gal(rayTowerField p 𝔣/K))) :
    ∃ (Φ : completedGroupAlgebra O Gal(rayTowerField p 𝔣/K) ≃ₐ[O]
        ((CommGroup.torsion Gal(rayTowerField p 𝔣/K) →* Oˣ) → MvPowerSeries (Fin 2) O))
      (γ : Fin 2 → Gal(rayTowerField p 𝔣/K)),
      (∀ (δ : CommGroup.torsion Gal(rayTowerField p 𝔣/K)) χ,
        Φ (of O Gal(rayTowerField p 𝔣/K) δ) χ = MvPowerSeries.C (χ δ : O)) ∧
      ∀ i χ, Φ (of O Gal(rayTowerField p 𝔣/K) (γ i)) χ = 1 + MvPowerSeries.X i := by
  obtain ⟨Φ, γ, hδ, hX⟩ :=
    exists_algEquiv_mvPowerSeries_completedGroupAlgebra_rayTowerField (p := p) (𝔣 := 𝔣) O hK
  have := finite_torsion_rayTowerField_of_isTotallyComplex p 𝔣 hK hp.out.ne_one
  let := Fintype.ofFinite (CommGroup.torsion Gal(rayTowerField p 𝔣/K))
  have hu : IsUnit (Nat.card (CommGroup.torsion Gal(rayTowerField p 𝔣/K)) : O) := by
    rw [← map_natCast (algebraMap ℤ_[p] O)]
    exact (PadicInt.isUnit_natCast_iff.2 hΔ).map _
  let Ψ := (TauCeti.MonoidAlgebra.charEvalPiAlgEquiv O hu
    (A := MvPowerSeries (Fin 2) O)).restrictScalars O
  refine ⟨Φ.symm.trans ((MonoidAlgebra.mvPowerSeriesAlgEquiv O O _ (Fin 2)).symm.trans Ψ), γ,
    fun δ χ ↦ ?_, fun i χ ↦ ?_⟩
  · rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, ← hδ, AlgEquiv.symm_apply_apply,
      MonoidAlgebra.mvPowerSeriesAlgEquiv_symm_C_single, map_one]
    simp [Ψ, MvPowerSeries.algebraMap_apply]
  · have h1 : Φ.symm (of O Gal(rayTowerField p 𝔣/K) (γ i)) = 1 + MvPowerSeries.X i := by
      rw [AlgEquiv.symm_apply_eq, map_add, hX, map_one, add_sub_cancel]
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, h1, map_add, map_one,
      MonoidAlgebra.mvPowerSeriesAlgEquiv_symm_X]
    simp [Ψ]

/-- **The Iwasawa algebra of the CM ray group is a finite product of normal domains exactly when
`p ∤ #Δ`.** For an imaginary quadratic field `K`, a prime `p` and a modulus `𝔣`, let `Δ` be the
torsion subgroup of `G = Gal(K(p^∞ 𝔣)/K)`, and let `O` be a regular local ring, for instance the
ring of integers of a finite extension of `ℚ_p`, that is a finite free `ℤ_p`-algebra and contains
the values of the characters of `Δ`. Then `O[[G]]` is isomorphic to a finite product of integrally
closed domains exactly when `p` does not divide `#Δ`. -/
theorem exists_ringEquiv_pi_isIntegrallyClosed_iff_not_dvd_natCard_torsion_rayTowerField
    [IsRegularLocalRing O]
    [HasEnoughRootsOfUnity O (Monoid.exponent (CommGroup.torsion Gal(rayTowerField p 𝔣/K)))]
    (hK : Module.finrank ℚ K = 2) :
    (∃ (ι : Type u) (_ : Finite ι) (D : ι → Type u) (_ : ∀ i, CommRing (D i)),
      (∀ i, IsDomain (D i) ∧ IsIntegrallyClosed (D i)) ∧
        Nonempty (completedGroupAlgebra O Gal(rayTowerField p 𝔣/K) ≃+* Π i, D i)) ↔
      ¬ p ∣ Nat.card (CommGroup.torsion Gal(rayTowerField p 𝔣/K)) := by
  refine ⟨fun ⟨ι, _, D, _, hD, ⟨e⟩⟩ ↦ ?_, fun hΔ ↦ ?_⟩
  · have := fun i ↦ (hD i).1
    exact not_dvd_natCard_torsion_rayTowerField_of_ringEquiv_pi O hK e
  · obtain ⟨Φ, -⟩ := exists_algEquiv_pi_mvPowerSeries_completedGroupAlgebra_rayTowerField O hK hΔ
    have := finite_torsion_rayTowerField_of_isTotallyComplex p 𝔣 hK hp.out.ne_one
    exact ⟨_, inferInstance, fun _ ↦ MvPowerSeries (Fin 2) O, inferInstance,
      fun _ ↦ ⟨inferInstance, UniqueFactorizationMonoid.instIsIntegrallyClosed⟩, ⟨Φ.toRingEquiv⟩⟩

end TauCeti.ClassFieldTheory
