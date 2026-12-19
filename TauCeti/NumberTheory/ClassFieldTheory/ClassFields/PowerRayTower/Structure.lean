/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.Filtration
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Torsion.Free
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Split
import TauCeti.NumberTheory.NumberField.Quadratic.Units

/-!
# The `ℤ_p`-structure of the Galois group of `K(p^∞ 𝔣)`

Let `K` be a number field, `p` a prime and `𝔣` a modulus of `K`, and write
`G = Gal(K(p^∞ 𝔣)/K)` and `Uₘ` for the subgroup of automorphisms trivial on the ray class field
`K(pᵐ 𝔣)`. This file proves that, once `m ≥ 2` and no unit `u ≠ 1` of `𝓞 K` is congruent to one
modulo `pᵐ 𝔣`, the open subgroup `Uₘ` is topologically isomorphic to `ℤ_p ^ [K : ℚ]`
(`TauCeti.ClassFieldTheory.nonempty_continuousMulEquiv_ker_restrictNormalHom_rayTowerField`).
When `𝓞 K` has finitely many units, the quotient `G ⧸ Δ` of `G` by its torsion subgroup `Δ` is
then topologically isomorphic to `ℤ_p ^ [K : ℚ]`
(`TauCeti.ClassFieldTheory.nonempty_continuousMulEquiv_quotient_torsion_rayTowerField`). For an
imaginary quadratic field `K` this says that the torsion-free quotient of the CM ray group is
`ℤ_p²`, for every prime `p`, `p = 2` and `p = 3` included
(`nonempty_continuousMulEquiv_quotient_torsion_rayTowerField_of_isTotallyComplex`).
The quotient map `G → G ⧸ Δ ≅ ℤ_p ^ [K : ℚ]` has a continuous homomorphic section
(`ContinuousMonoidHom.exists_continuousMonoidHom_comp_eq_id_pi_padicInt`), so `Δ` has a
complement and `G ≃ₜ* Δ × ℤ_p ^ [K : ℚ]`
(`TauCeti.ClassFieldTheory.exists_continuousMulEquiv_torsion_prod_rayTowerField`); for an
imaginary quadratic field, `G ≃ₜ* Δ × (ℤ_p × ℤ_p)`
(`exists_continuousMulEquiv_torsion_prod_rayTowerField_of_isTotallyComplex`).

The subgroup `Uₘ` is open, and its quotients `Uₘ ⧸ Uₙ` have exponent dividing `p ^ (n - m)`
(`TauCeti.ClassFieldTheory.pow_pow_mem_ker_restrictNormalHom_rayTowerField`), so `Uₘ` is pro-`p`
for every `m ≥ 1`. Under the hypothesis on units, `Uₘ` is torsion-free
(`TauCeti.ClassFieldTheory.eq_one_of_isOfFinOrder_of_restrictNormalHom_eq_one`), its `p`-th
powers form the open subgroup `Uₘ₊₁`
(`TauCeti.ClassFieldTheory.range_powMonoidHom_ker_restrictNormalHom_rayTowerField`), and
`[Uₘ : Uₘ₊₁] = p ^ [K : ℚ]`
(`TauCeti.ClassFieldTheory.relIndex_ker_restrictNormalHom_rayTowerField`). So the Frattini subgroup
of `Uₘ` is open of index `p ^ [K : ℚ]`, and Burnside's basis theorem together with the structure
theorem for finitely generated abelian pro-`p` groups identifies `Uₘ` with `ℤ_p ^ [K : ℚ]`. The
torsion subgroup `Δ` meets `Uₘ` trivially, so the image of `Uₘ` in the torsion-free group `G ⧸ Δ`
is an open copy of `ℤ_p ^ [K : ℚ]`, and `TauCeti.nonempty_continuousMulEquiv_pi_padicInt_of_isOpen`
identifies `G ⧸ Δ` itself with `ℤ_p ^ [K : ℚ]`.

The torsion subgroup `Δ` is `CommGroup.torsion G`, for the commutative group structure that the
scoped instances of `IsMulCommutative` put on the abelian Galois group `G`.

## Main results

* `TauCeti.ClassFieldTheory.isProP_ker_restrictNormalHom_rayTowerField`: for `m ≥ 1` the
  automorphisms of `K(p^∞ 𝔣)` trivial on `K(pᵐ 𝔣)` form a pro-`p` group.
* `TauCeti.ClassFieldTheory.topologicalGeneratorRankNat_ker_restrictNormalHom_rayTowerField`: under
  the hypothesis on units, that group needs exactly `[K : ℚ]` topological generators.
* `TauCeti.ClassFieldTheory.nonempty_continuousMulEquiv_ker_restrictNormalHom_rayTowerField`: it is
  topologically isomorphic to `ℤ_p ^ [K : ℚ]`.
* `TauCeti.ClassFieldTheory.finite_torsion_rayTowerField`,
  `TauCeti.ClassFieldTheory.finite_torsion_rayTowerField_of_isTotallyComplex` and
  `TauCeti.ClassFieldTheory.discreteTopology_torsion_rayTowerField`: if `𝓞 K` has finitely many
  units, in particular for `K` imaginary quadratic, `Δ` is finite and discrete.
* `TauCeti.ClassFieldTheory.nonempty_continuousMulEquiv_quotient_torsion_rayTowerField`: if `𝓞 K`
  has finitely many units, `Gal(K(p^∞ 𝔣)/K) ⧸ Δ ≃ₜ* ℤ_p ^ [K : ℚ]`.
* `nonempty_continuousMulEquiv_quotient_torsion_rayTowerField_of_isTotallyComplex`: for `K`
  imaginary quadratic, `Gal(K(p^∞ 𝔣)/K) ⧸ Δ ≃ₜ* ℤ_p²`.
* `TauCeti.ClassFieldTheory.exists_continuousMulEquiv_torsion_prod_rayTowerField`: if `𝓞 K` has
  finitely many units, `Gal(K(p^∞ 𝔣)/K) ≃ₜ* Δ × ℤ_p ^ [K : ℚ]`, by an isomorphism that is the
  inclusion on `Δ`.
* `exists_continuousMulEquiv_torsion_prod_rayTowerField_of_isTotallyComplex`: for `K` imaginary
  quadratic, `Gal(K(p^∞ 𝔣)/K) ≃ₜ* Δ × (ℤ_p × ℤ_p)`, by an isomorphism that is the inclusion on
  `Δ`.

## References

* A. A. Burungale and Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier, Kolyvagin
  and Rubin*, Ann. of Math. 203 (2026), §2.1.1.
* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), §15.1.
* L. Ribes and P. Zalesskii, *Profinite Groups*, Sections 2.8 and 4.3.
-/

public section

open IntermediateField NumberField TauCeti.GlobalNumberFields Topology
open scoped NumberField IsMulCommutative

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {p : ℕ} {𝔣 : Modulus K}

/-! ### The subgroups `Uₘ` -/

section NeZero

variable [NeZero p]

/-- **The subgroups `Uₘ` are pro-`p`.** For `m ≥ 1` the automorphisms of `K(p^∞ 𝔣)` trivial on
`K(pᵐ 𝔣)` form a pro-`p` group: an open subgroup of it contains some `Uₙ`, and `Uₘ ⧸ Uₙ` has
exponent dividing `p ^ (n - m)`. No condition on the units of `𝓞 K` is needed. -/
theorem isProP_ker_restrictNormalHom_rayTowerField {m : ℕ} (hm : 1 ≤ m) :
    IsProP p (inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker := by
  set U := (inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker
  refine isProP_iff.mpr fun V ↦ ?_
  -- The image of `V` in `Gal(K(p^∞ 𝔣)/K)` is a neighbourhood of `1`, so it contains some `Uₙ`.
  have hV : (V.toSubgroup.map U.subtype : Set Gal(rayTowerField p 𝔣/K)) ∈ 𝓝 1 :=
    ((isOpen_ker_restrictNormalHom_rayTowerField p 𝔣 m).isOpenMap_subtypeVal _
      V.isOpen).mem_nhds ⟨1, V.one_mem, rfl⟩
  obtain ⟨n, -, hn⟩ := (hasBasis_nhds_one_ker_restrictNormalHom_rayTowerField p 𝔣).mem_iff.mp hV
  -- Every element of `Uₘ` has its `p ^ n`-th power in `U_{n + m} ≤ Uₙ`, hence in `V`.
  refine fun g ↦ ⟨n, ?_⟩
  obtain ⟨⟨σ, hσ⟩, rfl⟩ := QuotientGroup.mk_surjective g
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  have h := pow_pow_mem_ker_restrictNormalHom_rayTowerField (n := n + m) hm (by omega) hσ
  rw [Nat.add_sub_cancel] at h
  obtain ⟨τ, hτ, hτσ⟩ := hn (antitone_ker_restrictNormalHom_rayTowerField p 𝔣 (by omega) h)
  rwa [show τ = ⟨σ, hσ⟩ ^ p ^ n from Subtype.ext hτσ] at hτ

/-- **The subgroups `Uₘ` are topologically finitely generated** once `m ≥ 2` and no unit `u ≠ 1`
of `𝓞 K` is congruent to one modulo `pᵐ 𝔣`: their Frattini subgroup `Uₘ₊₁` is open. -/
theorem isTopologicallyFinitelyGenerated_ker_restrictNormalHom_rayTowerField (hp : p.Prime)
    {m : ℕ} (hm : 2 ≤ m) (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥) :
    IsTopologicallyFinitelyGenerated
      (inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker := by
  have : Fact p.Prime := ⟨hp⟩
  refine (isProP_ker_restrictNormalHom_rayTowerField (p := p) (𝔣 := 𝔣) (m := m) (by omega)
    ).isTopologicallyFinitelyGenerated_iff_isOpen_proPFrattini.mpr ?_
  rw [proPFrattini_eq_range_powMonoidHom hp,
    range_powMonoidHom_ker_restrictNormalHom_rayTowerField hp hm hU]
  exact (isOpen_ker_restrictNormalHom_rayTowerField p 𝔣 _).preimage continuous_subtypeVal

/-- **The subgroups `Uₘ` have rank `[K : ℚ]`.** Once `m ≥ 2` and no unit `u ≠ 1` of `𝓞 K` is
congruent to one modulo `pᵐ 𝔣`, the automorphisms of `K(p^∞ 𝔣)` trivial on `K(pᵐ 𝔣)` need exactly
`[K : ℚ]` topological generators: their Frattini quotient is `Uₘ ⧸ Uₘ₊₁`, of order
`p ^ [K : ℚ]`. -/
theorem topologicalGeneratorRankNat_ker_restrictNormalHom_rayTowerField (hp : p.Prime) {m : ℕ}
    (hm : 2 ≤ m) (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥) :
    topologicalGeneratorRankNat _
        (isTopologicallyFinitelyGenerated_ker_restrictNormalHom_rayTowerField hp hm hU) =
      Module.finrank ℚ K := by
  have : Fact p.Prime := ⟨hp⟩
  refine Nat.pow_right_injective hp.two_le ?_
  dsimp only
  rw [← (isProP_ker_restrictNormalHom_rayTowerField (p := p) (𝔣 := 𝔣) (m := m)
      (by omega)).natCard_quotient_proPFrattini,
    ← Subgroup.index_eq_card, proPFrattini_eq_range_powMonoidHom hp,
    range_powMonoidHom_ker_restrictNormalHom_rayTowerField hp hm hU, ← Subgroup.relIndex,
    relIndex_ker_restrictNormalHom_rayTowerField (by omega) (Nat.le_add_right m 1) hU,
    Nat.add_sub_cancel_left, mul_one]

/-! ### The torsion subgroup `Δ` -/

variable (p 𝔣) in
/-- **The torsion subgroup of `Gal(K(p^∞ 𝔣)/K)` is finite** when `𝓞 K` has finitely many units:
`finite_setOf_isOfFinOrder_rayTowerField` stated for the subgroup `CommGroup.torsion`. -/
theorem finite_torsion_rayTowerField [Finite (𝓞 K)ˣ] (hp : p ≠ 1) :
    Finite (CommGroup.torsion Gal(rayTowerField p 𝔣/K)) :=
  (finite_setOf_isOfFinOrder_rayTowerField p 𝔣 hp).to_subtype

variable (p 𝔣) in
/-- **The torsion subgroup `Δ` of the CM ray group is finite**: for an imaginary quadratic field
`K`, a natural number `p ≥ 2` (for instance a prime) and a modulus `𝔣`, the torsion subgroup of
`Gal(K(p^∞ 𝔣)/K)` is finite. -/
theorem finite_torsion_rayTowerField_of_isTotallyComplex [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (hp : p ≠ 1) :
    Finite (CommGroup.torsion Gal(rayTowerField p 𝔣/K)) :=
  (finite_setOf_isOfFinOrder_rayTowerField_of_isTotallyComplex p 𝔣 hK hp).to_subtype

/-- **A finite torsion subgroup of `Gal(K(p^∞ 𝔣)/K)` is discrete**, since the Krull topology is
Hausdorff (`krullTopology_t2`). With `finite_torsion_rayTowerField_of_isTotallyComplex` this makes
the torsion subgroup `Δ` of the CM ray group a finite discrete group. -/
theorem discreteTopology_torsion_rayTowerField
    [Finite (CommGroup.torsion Gal(rayTowerField p 𝔣/K))] :
    DiscreteTopology (CommGroup.torsion Gal(rayTowerField p 𝔣/K)) := by
  have : T2Space Gal(rayTowerField p 𝔣/K) := krullTopology_t2
  have : T1Space (CommGroup.torsion Gal(rayTowerField p 𝔣/K)) := T2Space.t1Space
  exact Finite.instDiscreteTopology

end NeZero

/-! ### The `ℤ_p`-structure -/

section PadicInt

variable [hp : Fact p.Prime]

/-- **The subgroups `Uₘ` are `ℤ_p ^ [K : ℚ]`.** Let `p` be prime and `m ≥ 2` be such that no unit
`u ≠ 1` of `𝓞 K` is congruent to one modulo `pᵐ 𝔣`. Then the automorphisms of `K(p^∞ 𝔣)` trivial
on `K(pᵐ 𝔣)` form a group topologically isomorphic to `ℤ_p ^ [K : ℚ]`. -/
theorem nonempty_continuousMulEquiv_ker_restrictNormalHom_rayTowerField {m : ℕ} (hm : 2 ≤ m)
    (hU : unitsCongruenceSubgroup (rayTowerModulus p 𝔣 m) = ⊥) :
    Nonempty ((inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker ≃ₜ*
      Multiplicative (Fin (Module.finrank ℚ K) → ℤ_[p])) := by
  have := isMulTorsionFree_ker_restrictNormalHom_rayTowerField hm hU
  rw [← topologicalGeneratorRankNat_ker_restrictNormalHom_rayTowerField hp.out hm hU]
  exact (isProP_ker_restrictNormalHom_rayTowerField (p := p) (𝔣 := 𝔣) (m := m)
    (by omega)).nonempty_continuousMulEquiv_pi_padicInt _

/-- **The torsion-free quotient of `Gal(K(p^∞ 𝔣)/K)` is `ℤ_p ^ [K : ℚ]`**, when `𝓞 K` has finitely
many units and `p` is prime: the quotient of `Gal(K(p^∞ 𝔣)/K)` by its torsion subgroup `Δ` is
topologically isomorphic to `ℤ_p ^ [K : ℚ]`. -/
theorem nonempty_continuousMulEquiv_quotient_torsion_rayTowerField [Finite (𝓞 K)ˣ] :
    Nonempty (Gal(rayTowerField p 𝔣/K) ⧸ CommGroup.torsion Gal(rayTowerField p 𝔣/K) ≃ₜ*
      Multiplicative (Fin (Module.finrank ℚ K) → ℤ_[p])) := by
  obtain ⟨m₀, hm₀⟩ := exists_unitsCongruenceSubgroup_rayTowerModulus_eq_bot p 𝔣 hp.out.ne_one
  have hm : 2 ≤ max m₀ 2 := le_max_right _ _
  have hU := hm₀ _ (le_max_left m₀ 2)
  set U := (inclusion (rayClassField_le_rayTowerField p 𝔣 (max m₀ 2))).restrictNormalHom.ker
  set Δ := CommGroup.torsion Gal(rayTowerField p 𝔣/K)
  -- `Δ` is finite, hence closed, so `G ⧸ Δ` is a torsion-free profinite group.
  have : T2Space Gal(rayTowerField p 𝔣/K) := krullTopology_t2
  have : T1Space Gal(rayTowerField p 𝔣/K) := T2Space.t1Space
  have : IsClosed (Δ : Set Gal(rayTowerField p 𝔣/K)) :=
    (finite_setOf_isOfFinOrder_rayTowerField p 𝔣 hp.out.ne_one).isClosed
  have hUp := isProP_ker_restrictNormalHom_rayTowerField (p := p) (𝔣 := 𝔣) (m := max m₀ 2)
    (by omega)
  have hUfg := isTopologicallyFinitelyGenerated_ker_restrictNormalHom_rayTowerField hp.out hm hU
  -- `Uₘ` maps isomorphically onto its image `V` in `G ⧸ Δ`, an open subgroup.
  let f : U →* U.map (QuotientGroup.mk' Δ) := (QuotientGroup.mk' Δ).subgroupMap U
  have hf : Continuous f :=
    (QuotientGroup.continuous_mk.comp continuous_subtypeVal).subtype_mk _
  have hfs : Function.Surjective f := (QuotientGroup.mk' Δ).subgroupMap_surjective U
  have hVo : IsOpen (U.map (QuotientGroup.mk' Δ) : Set (Gal(rayTowerField p 𝔣/K) ⧸ Δ)) :=
    QuotientGroup.isOpenMap_coe _ (isOpen_ker_restrictNormalHom_rayTowerField p 𝔣 _)
  -- `f` is injective, since `Uₘ` is torsion-free; in particular it preserves the rank.
  have hker : f.ker ≤ proPFrattini p U := fun σ hσ ↦ by
    have hσΔ : (σ : Gal(rayTowerField p 𝔣/K)) ∈ Δ := by
      rw [MonoidHom.mem_ker] at hσ
      exact (QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val hσ)
    rw [show σ = 1 from Subtype.ext (eq_one_of_isOfFinOrder_of_restrictNormalHom_eq_one hm hU
      σ.property ((CommGroup.mem_torsion _).mp hσΔ))]
    exact one_mem _
  have hrank := (hUp.topologicalGeneratorRankNat_eq_iff_ker_le_proPFrattini hUfg f hf hfs).mpr hker
  rw [← topologicalGeneratorRankNat_ker_restrictNormalHom_rayTowerField hp.out hm hU, ← hrank]
  exact nonempty_continuousMulEquiv_pi_padicInt_of_isOpen hVo (hUp.of_surjective f hf hfs) _

/-- **The torsion-free quotient of the CM ray group is `ℤ_p²`.** For an imaginary quadratic field
`K`, a prime `p` (`p = 2` and `p = 3` included) and a modulus `𝔣`, the quotient of
`Gal(K(p^∞ 𝔣)/K)` by its finite torsion subgroup `Δ` is topologically isomorphic to `ℤ_p²`. -/
theorem nonempty_continuousMulEquiv_quotient_torsion_rayTowerField_of_isTotallyComplex
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) :
    Nonempty (Gal(rayTowerField p 𝔣/K) ⧸ CommGroup.torsion Gal(rayTowerField p 𝔣/K) ≃ₜ*
      Multiplicative (Fin 2 → ℤ_[p])) := by
  have := TauCeti.NumberField.Units.finite_units_of_isTotallyComplex hK
  rw [← hK]
  exact nonempty_continuousMulEquiv_quotient_torsion_rayTowerField

/-- **The torsion of `Gal(K(p^∞ 𝔣)/K)` has a complement `ℤ_p ^ [K : ℚ]`**, when `𝓞 K` has finitely
many units and `p` is prime: `Gal(K(p^∞ 𝔣)/K)` is topologically isomorphic to `Δ × ℤ_p ^ [K : ℚ]`,
for its torsion subgroup `Δ`, by an isomorphism that is the inclusion on `Δ`. -/
theorem exists_continuousMulEquiv_torsion_prod_rayTowerField [Finite (𝓞 K)ˣ] :
    ∃ g : Gal(rayTowerField p 𝔣/K) ≃ₜ*
        CommGroup.torsion Gal(rayTowerField p 𝔣/K) ×
          Multiplicative (Fin (Module.finrank ℚ K) → ℤ_[p]),
      ∀ δ : CommGroup.torsion Gal(rayTowerField p 𝔣/K), g δ = (δ, 1) := by
  obtain ⟨e⟩ := nonempty_continuousMulEquiv_quotient_torsion_rayTowerField (p := p) (𝔣 := 𝔣)
  obtain ⟨g, hg, -⟩ := e.exists_continuousMulEquiv_prod_pi_padicInt_of_quotient
  exact ⟨g, hg⟩

/-- **The CM ray group is `Δ × ℤ_p²`.** For an imaginary quadratic field `K`, a prime `p`
(`p = 2` and `p = 3` included) and a modulus `𝔣`, `Gal(K(p^∞ 𝔣)/K)` is topologically isomorphic
to `Δ × (ℤ_p × ℤ_p)`, for its finite torsion subgroup `Δ`, by an isomorphism that is the
inclusion on `Δ`. The preimage of `ℤ_p × ℤ_p` is a chosen complement `Γ ≅ ℤ_p²` of `Δ`. -/
theorem exists_continuousMulEquiv_torsion_prod_rayTowerField_of_isTotallyComplex
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) :
    ∃ g : Gal(rayTowerField p 𝔣/K) ≃ₜ* CommGroup.torsion Gal(rayTowerField p 𝔣/K) ×
        (Multiplicative ℤ_[p] × Multiplicative ℤ_[p]),
      ∀ δ : CommGroup.torsion Gal(rayTowerField p 𝔣/K), g δ = (δ, 1) := by
  have := TauCeti.NumberField.Units.finite_units_of_isTotallyComplex hK
  have h := exists_continuousMulEquiv_torsion_prod_rayTowerField (p := p) (𝔣 := 𝔣)
  rw [hK] at h
  obtain ⟨g, hg⟩ := h
  -- Identify `ℤ_p ^ Fin 2` with `ℤ_p × ℤ_p`.
  let t : Multiplicative (Fin 2 → ℤ_[p]) ≃ₜ*
      Multiplicative ℤ_[p] × Multiplicative ℤ_[p] :=
    (ContinuousLinearEquiv.finTwoArrow ℤ_[p] ℤ_[p] |>.toContinuousAddEquiv.toMultiplicative.trans
      (ContinuousMulEquiv.prodMultiplicative ℤ_[p] ℤ_[p]))
  refine ⟨g.trans ((ContinuousMulEquiv.refl _).prodCongr t), fun δ ↦ ?_⟩
  simp [hg]

end PadicInt

end TauCeti.ClassFieldTheory
