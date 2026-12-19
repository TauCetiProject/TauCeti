/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.Structure
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.ProcyclicProdCoordinate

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
`γ₀ - 1` and `γ₁ - 1`, for the topological generators `γ₀, γ₁` of `Γ`
(`TauCeti.ClassFieldTheory.exists_algEquiv_mvPowerSeries_completedGroupAlgebra_rayTowerField`).
The isomorphism depends on the choice of `Γ`. Through it, `R_O` is a domain exactly when `Δ` is
trivial, for every domain `O` of this kind
(`TauCeti.ClassFieldTheory.isDomain_completedGroupAlgebra_rayTowerField_iff`).

## Main results

* `TauCeti.ClassFieldTheory.exists_algEquiv_mvPowerSeries_completedGroupAlgebra_rayTowerField`:
  `O[Δ]⟦S, T⟧ ≃ₐ[O] O[[Gal(K(p^∞ 𝔣)/K)]]`, by an isomorphism that is the identity on `Δ` and sends
  the variables to `γᵢ - 1` for elements `γᵢ` of the Galois group.
* `TauCeti.ClassFieldTheory.isDomain_completedGroupAlgebra_rayTowerField_iff`:
  `O[[Gal(K(p^∞ 𝔣)/K)]]` is a domain exactly when `Δ` is trivial.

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

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {p : ℕ} [hp : Fact p.Prime]
  {𝔣 : Modulus K} (O : Type*) [CommRing O] [Algebra ℤ_[p] O] [Module.Free ℤ_[p] O]
  [Module.Finite ℤ_[p] O]

/-- The torsion subgroup of the CM ray group is finite and discrete, so it is a valid finite
factor for `TauCeti.completedGroupAlgebra.prodPowerSeriesCoordinateProd`. -/
private theorem finite_discreteTopology_torsion_rayTowerField (hK : Module.finrank ℚ K = 2) :
    Finite (CommGroup.torsion Gal(rayTowerField p 𝔣/K)) ∧
      DiscreteTopology (CommGroup.torsion Gal(rayTowerField p 𝔣/K)) := by
  have : T2Space Gal(rayTowerField p 𝔣/K) := krullTopology_t2
  have : Finite (CommGroup.torsion Gal(rayTowerField p 𝔣/K)) :=
    (finite_setOf_isOfFinOrder_rayTowerField_of_isTotallyComplex p 𝔣 hK
      hp.out.ne_one).to_subtype
  have : T1Space (CommGroup.torsion Gal(rayTowerField p 𝔣/K)) := T2Space.t1Space
  exact ⟨‹_›, Finite.instDiscreteTopology⟩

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
  obtain ⟨_, _⟩ := finite_discreteTopology_torsion_rayTowerField (p := p) (𝔣 := 𝔣) hK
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
  obtain ⟨_, _⟩ := finite_discreteTopology_torsion_rayTowerField (p := p) (𝔣 := 𝔣) hK
  rw [(domCongr O g).toMulEquiv.isDomain_iff]
  exact isDomain_prod_iff_subsingleton O _ (isProP_multiplicative_padicInt p)
    (isProP_multiplicative_padicInt p) (topologicallyGenerates_ofAdd_one_padicInt p)
    (topologicallyGenerates_ofAdd_one_padicInt p)

end TauCeti.ClassFieldTheory
