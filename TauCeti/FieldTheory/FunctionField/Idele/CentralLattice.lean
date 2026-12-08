/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Idele.Degree
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
import TauCeti.GroupTheory.Index.Map
import TauCeti.GroupTheory.Index.SupDisjoint
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Index

/-!
# Central lattices in the idele class group of a function field

Let `F / k` be an algebraic function field with idele class group `C_F = J_F / Fˣ` and degree
`deg : C_F → ℤ`. A *central lattice* is a subgroup `Ξ ≤ C_F` on which the degree is injective and
whose degrees have finite index in the group `deg(C_F)` of all degrees. For the multiplicative
group, and hence for the centre `Z = 𝔾_m` of `GL_n`, this is the subgroup by which one divides
the automorphic functions on `Z(F) \ Z(𝔸) = C_F` to make spaces of cusp forms of fixed level
finite-dimensional: for `GL_n` one usually takes `Ξ = ⟨a⟩` for an idele `a` of nonzero degree.

Injectivity of the degree means that `Ξ` meets the degree-zero idele classes trivially, in
particular the classes of the unit ideles `U_F = ∏_P 𝒪_Pˣ`: dividing by `Ξ` introduces no new
degree-zero stabilizers. It also makes `Ξ` free, as it embeds in `ℤ`, and, once `C_F` carries its
topology, discrete, because the degree-zero classes form an open subgroup; no topology is put on
`C_F` here.

The main result is the count

`[C_F : V Ξ] = [U_F-classes : V] · h_F · [deg(C_F) : deg(Ξ)]`

for every subgroup `V` of the unit idele classes, where `h_F = #Cl⁰(F)` is the class number. Over
a finite constant field `h_F` is finite, so `C_F / (V Ξ)` is finite whenever `V` has finite index
in the unit idele classes. Every compact open subgroup `U` of the ideles lies in `U_F` with finite
index, so this is the finiteness of `Z(F) \ Z(𝔸) / ((Z(𝔸) ∩ U) Ξ)` for every compact open `U`,
the condition on `Ξ` under which the automorphic function modules of a reductive group with
centre `𝔾_m` are formed.

For a single idele class `a`, the cyclic subgroup `⟨a⟩` is a central lattice exactly when `a` has
nonzero degree; no rational point or degree-one place is needed. When the degree map is onto `ℤ`,
for instance when `F` has a place of degree one, the lattice `⟨a⟩` gives exactly `h_F · |deg a|`
classes modulo the unit ideles.

## Main definitions

* `TauCeti.IdeleClassGroup.unitIdeleClasses`: the image of the unit ideles in `C_F`.
* `TauCeti.IdeleClassGroup.IsCentralLattice`: subgroups of `C_F` on which the degree is
  injective, with degree image of finite index in `deg(C_F)`.

## Main results

* `TauCeti.IdeleClassGroup.relIndex_unitIdeleClasses_ker_degreeClass`: the unit idele classes have
  index `h_F` among the degree-zero idele classes.
* `TauCeti.IdeleClassGroup.isCentralLattice_zpowers_iff`: `⟨a⟩` is a central lattice exactly when
  `deg a ≠ 0`.
* `TauCeti.IdeleClassGroup.IsCentralLattice.of_le`: finite-index subgroups of central lattices are
  central lattices.
* `TauCeti.IdeleClassGroup.IsCentralLattice.index_sup`: the index formula above.
* `TauCeti.IdeleClassGroup.IsCentralLattice.finiteIndex_map_sup`: when `Cl⁰(F)` is finite,
  `C_F / (U Ξ)` is finite for every `U` meeting the unit ideles in a subgroup of finite index.
* `TauCeti.IdeleClassGroup.exists_isCentralLattice`: central lattices exist.
* `TauCeti.IdeleClassGroup.index_unitIdeleClasses_sup_zpowers`: `h_F · |deg a|` classes modulo
  `U_F ⟨a⟩` when the degree is onto `ℤ`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), §1 and Remarque 8.21, for the lattice `Ξ` in the centre.
* G. Harder, *Chevalley groups over function fields and automorphic forms*, Ann. of Math. 100
  (1974), §1.1, for automorphic forms invariant under a central lattice.
-/

public section
noncomputable section

namespace TauCeti

namespace IdeleClassGroup

open AlgebraicGeometry IdeleGroup Subgroup

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (hF : IsFunctionField k F)

/-! ### Unit idele classes -/

/-- **The unit idele classes**: the image in `C_F` of the unit ideles `U_F = ∏_P 𝒪_Pˣ`. -/
def unitIdeleClasses : Subgroup (IdeleClassGroup hF) :=
  (unitIdeles k F).map (QuotientGroup.mk' (unitEmbedding hF).range)

variable {hF} in
/-- An idele class is a unit idele class when it is the class of a unit idele. -/
theorem mem_unitIdeleClasses_iff {c : IdeleClassGroup hF} :
    c ∈ unitIdeleClasses hF ↔ ∃ u ∈ unitIdeles k F, (u : IdeleClassGroup hF) = c :=
  mem_map

/-- Unit idele classes have degree zero. -/
theorem unitIdeleClasses_le_ker_degreeClass :
    unitIdeleClasses hF ≤ (degreeClass hF).ker := by
  rintro _ ⟨u, hu, rfl⟩
  rw [MonoidHom.mem_ker, QuotientGroup.coe_mk', degreeClass_mk, degree_apply,
    divisor_eq_zero_iff.2 hu, map_zero, ofAdd_zero]

/-- The degree-zero ideles map onto the degree-zero divisor classes. -/
private theorem map_ker_degree_divisorClassHom :
    (degree : IdeleGroup k F →* Multiplicative ℤ).ker.map (divisorClassHom hF) =
      AddSubgroup.toSubgroup (Divisor.degreeClass hF).ker := by
  ext y
  rw [Multiplicative.mem_toSubgroup, AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, degree_apply, ofAdd_eq_one] at hx
    rw [divisorClassHom_apply, toAdd_ofAdd, Divisor.degreeClass_divisorClass, hx]
  · intro hy
    obtain ⟨x, rfl⟩ := divisorClassHom_surjective hF y
    refine ⟨x, ?_, rfl⟩
    rw [divisorClassHom_apply, toAdd_ofAdd, Divisor.degreeClass_divisorClass] at hy
    rw [SetLike.mem_coe, MonoidHom.mem_ker, degree_apply, hy, ofAdd_zero]

/-- **The unit idele classes have index `h_F` among the degree-zero idele classes**, where
`h_F = #Cl⁰(F)` is the class number: modulo the unit ideles, the degree-zero idele classes are
the degree-zero divisor classes. In general `Nat.card` gives `0` when `Cl⁰(F)` is infinite, and the
relative index is then infinite as well. -/
theorem relIndex_unitIdeleClasses_ker_degreeClass :
    (unitIdeleClasses hF).relIndex (degreeClass hF).ker = Divisor.classNumber hF := by
  set π := QuotientGroup.mk' (unitEmbedding hF).range
  -- Pull back to the idele group, where the two subgroups become `U_F Fˣ` and `ker deg`.
  have hU : (unitIdeleClasses hF).comap π = unitIdeles k F ⊔ (unitEmbedding hF).range := by
    rw [unitIdeleClasses, comap_map_eq, QuotientGroup.ker_mk']
  have hK : (degreeClass hF).ker.comap π = (degree : IdeleGroup k F →* Multiplicative ℤ).ker := by
    rw [MonoidHom.comap_ker, degreeClass_comp_mk']
  rw [← map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) (degreeClass hF).ker,
    ← relIndex_comap, hU, hK, ← ker_divisorClassHom]
  -- Restricted to `ker deg`, the divisor class map has kernel `U_F Fˣ` and image `Cl⁰(F)`.
  rw [relIndex, ← MonoidHom.ker_domRestrict, index_ker, MonoidHom.domRestrict_range,
    map_ker_degree_divisorClassHom, Divisor.classNumber_def]
  exact Nat.card_congr (Equiv.subtypeEquiv Multiplicative.toAdd fun _ ↦ Iff.rfl)

/-- Some idele class has nonzero degree, for instance the class of an idele whose divisor is a
single place. -/
theorem exists_degreeClass_ne_one : ∃ c : IdeleClassGroup hF, degreeClass hF c ≠ 1 := by
  obtain ⟨P⟩ := Place.nonempty hF
  obtain ⟨x, hx⟩ := divisor_surjective (WeilDivisor.ofPoint P)
  refine ⟨(x : IdeleClassGroup hF), ?_⟩
  rw [degreeClass_mk, degree_apply, hx, Divisor.degree_ofPoint, Ne, ofAdd_eq_one]
  exact_mod_cast Nat.one_le_iff_ne_zero.1 (P.one_le_degree_of_isFunctionField hF)

/-- The group of degrees of idele classes is infinite. -/
theorem infinite_range_degreeClass : Infinite (degreeClass hF).range := by
  obtain ⟨c, hc⟩ := exists_degreeClass_ne_one hF
  have hd : (degreeClass hF c).toAdd ≠ 0 := by rwa [Ne, toAdd_eq_zero]
  -- The powers of the degree of `c` are pairwise distinct.
  refine Infinite.of_injective (fun n : ℕ ↦ (⟨degreeClass hF (c ^ n), c ^ n, rfl⟩ :
    (degreeClass hF).range)) fun m n hmn ↦ ?_
  have h := congrArg (fun x : (degreeClass hF).range ↦ (x : Multiplicative ℤ).toAdd) hmn
  simp only [map_pow, toAdd_pow, nsmul_eq_mul] at h
  exact_mod_cast mul_right_cancel₀ hd h

/-- The degree-zero idele classes have infinite index in `C_F`, so their index is `0`. -/
theorem index_ker_degreeClass : (degreeClass hF).ker.index = 0 := by
  have := infinite_range_degreeClass hF
  rw [index_ker, Nat.card_eq_zero_of_infinite]

/-! ### Central lattices -/

/-- **A central lattice in the idele class group** `C_F` of a function field: a subgroup `Ξ` on
which the degree is injective, that is, which meets the degree-zero idele classes trivially, and
whose image under the degree has finite index in the group of all degrees `deg(C_F)`.

For `𝔾_m`, the centre of `GL_n`, this is the central lattice `Ξ ⊆ Z(F) \ Z(𝔸)`; the typical
example is `⟨a⟩` for an idele class `a` of nonzero degree (`isCentralLattice_zpowers_iff`). -/
structure IsCentralLattice (Ξ : Subgroup (IdeleClassGroup hF)) : Prop where
  /-- Only the identity of `Ξ` has degree zero. -/
  disjoint_ker : Disjoint Ξ (degreeClass hF).ker
  /-- The degrees of `Ξ` have finite index in the group of all degrees. -/
  relIndex_map_ne_zero : (Ξ.map (degreeClass hF)).relIndex (degreeClass hF).range ≠ 0

namespace IsCentralLattice

variable {hF} {Ξ : Subgroup (IdeleClassGroup hF)}

/-- **Degree zero detects the identity in a central lattice.** -/
theorem eq_one_of_degreeClass_eq_one (h : IsCentralLattice hF Ξ) {ξ : IdeleClassGroup hF}
    (hξ : ξ ∈ Ξ) (hdeg : degreeClass hF ξ = 1) : ξ = 1 :=
  h.disjoint_ker.le_bot ⟨hξ, hdeg⟩

/-- The degree is injective on a central lattice. -/
theorem injOn_degreeClass (h : IsCentralLattice hF Ξ) : Set.InjOn (degreeClass hF) Ξ :=
  fun x hx y hy hxy ↦ div_eq_one.1 <| h.eq_one_of_degreeClass_eq_one (div_mem hx hy) <| by
    rw [map_div, hxy, div_self']

/-- **A central lattice meets the unit idele classes trivially**, so dividing by it adds no
degree-zero stabilizers at any level contained in the unit ideles. -/
theorem disjoint_unitIdeleClasses (h : IsCentralLattice hF Ξ) :
    Disjoint Ξ (unitIdeleClasses hF) :=
  h.disjoint_ker.mono_right (unitIdeleClasses_le_ker_degreeClass hF)

/-- **The central-degree quotient is finite**: the degree-zero idele classes together with a
central lattice have finite index in `C_F`. -/
theorem finiteIndex_sup_ker (h : IsCentralLattice hF Ξ) :
    (Ξ ⊔ (degreeClass hF).ker).FiniteIndex :=
  ⟨by rw [index_sup_ker]; exact h.relIndex_map_ne_zero⟩

/-- **A finite-index subgroup of a central lattice is a central lattice.** -/
theorem of_le (h : IsCentralLattice hF Ξ) {Ξ' : Subgroup (IdeleClassGroup hF)} (hle : Ξ' ≤ Ξ)
    (hfin : Ξ'.relIndex Ξ ≠ 0) : IsCentralLattice hF Ξ' where
  disjoint_ker := h.disjoint_ker.mono_left hle
  relIndex_map_ne_zero := by
    have hmap : (Ξ'.map (degreeClass hF)).relIndex (Ξ.map (degreeClass hF)) = Ξ'.relIndex Ξ := by
      rw [relIndex_map_map, relIndex_sup_sup_of_disjoint hle h.disjoint_ker]
    rw [← relIndex_mul_relIndex _ _ _ (map_mono hle) (map_le_range (degreeClass hF) Ξ), hmap]
    exact mul_ne_zero hfin h.relIndex_map_ne_zero

/-- **The index formula for a central lattice**: for a subgroup `V` of the unit idele classes,
`[C_F : V Ξ] = [U_F-classes : V] · h_F · [deg(C_F) : deg(Ξ)]`. Indices are `0` when infinite. -/
theorem index_sup (h : IsCentralLattice hF Ξ) {V : Subgroup (IdeleClassGroup hF)}
    (hV : V ≤ unitIdeleClasses hF) :
    (V ⊔ Ξ).index = V.relIndex (unitIdeleClasses hF) * Divisor.classNumber hF *
      (Ξ.map (degreeClass hF)).relIndex (degreeClass hF).range := by
  rw [index_sup_of_disjoint_ker _ (hV.trans (unitIdeleClasses_le_ker_degreeClass hF))
      h.disjoint_ker,
    ← relIndex_mul_relIndex _ _ _ hV (unitIdeleClasses_le_ker_degreeClass hF),
    relIndex_unitIdeleClasses_ker_degreeClass]

/-- At the maximal level `U_F`, a central lattice has `h_F · [deg(C_F) : deg(Ξ)]` classes:
`[C_F : U_F Ξ] = h_F · [deg(C_F) : deg(Ξ)]`. -/
theorem index_unitIdeleClasses_sup (h : IsCentralLattice hF Ξ) :
    (unitIdeleClasses hF ⊔ Ξ).index =
      Divisor.classNumber hF * (Ξ.map (degreeClass hF)).relIndex (degreeClass hF).range := by
  rw [h.index_sup le_rfl, relIndex_self, one_mul]

/-- **Finiteness modulo a central lattice**: if `Cl⁰(F)` is finite, as it is over a finite
constant field (`TauCeti.Divisor.finite_ker_degreeClass`), then `V Ξ` has finite index in `C_F` for
every subgroup `V` meeting the unit idele classes in a subgroup of finite index. -/
theorem finiteIndex_sup (h : IsCentralLattice hF Ξ) (hker : Finite (Divisor.degreeClass hF).ker)
    {V : Subgroup (IdeleClassGroup hF)} (hfin : V.relIndex (unitIdeleClasses hF) ≠ 0) :
    (V ⊔ Ξ).FiniteIndex := by
  -- Apply the index formula to `V ⊓ U_F`, which has the same relative index in `U_F`.
  have : (V ⊓ unitIdeleClasses hF ⊔ Ξ).FiniteIndex := ⟨by
    rw [h.index_sup inf_le_right, inf_relIndex_right, Divisor.classNumber_def]
    exact mul_ne_zero (mul_ne_zero hfin Nat.card_pos.ne') h.relIndex_map_ne_zero⟩
  exact finiteIndex_of_le (sup_le_sup_right (inf_le_left : V ⊓ unitIdeleClasses hF ≤ V) Ξ)

/-- **Finiteness of `Z(F) \ Z(𝔸) / ((Z(𝔸) ∩ U) Ξ)` for the multiplicative group**: if `Cl⁰(F)` is
finite, as it is over a finite constant field, then for every subgroup `U` of the ideles meeting
the unit ideles `U_F` in a subgroup of finite index, the image of `U` and a central lattice
generate a subgroup of finite index in the idele class group. For the restricted-product topology
on `J_F`, every compact open subgroup is such a `U`. -/
theorem finiteIndex_map_sup (h : IsCentralLattice hF Ξ) (hker : Finite (Divisor.degreeClass hF).ker)
    {U : Subgroup (IdeleGroup k F)} (hfin : U.relIndex (unitIdeles k F) ≠ 0) :
    (U.map (QuotientGroup.mk' (unitEmbedding hF).range) ⊔ Ξ).FiniteIndex :=
  h.finiteIndex_sup hker <| ne_zero_of_dvd_ne_zero hfin
    (relIndex_map_map_dvd (QuotientGroup.mk' (unitEmbedding hF).range) U (unitIdeles k F))

end IsCentralLattice

/-! ### Cyclic central lattices -/

/-- **A cyclic subgroup `⟨a⟩` of `C_F` is a central lattice exactly when `a` has nonzero
degree.** In particular any idele of nonzero degree generates one, and no rational point or
degree-one place is needed; an idele class of degree zero cannot generate one. -/
theorem isCentralLattice_zpowers_iff {a : IdeleClassGroup hF} :
    IsCentralLattice hF (zpowers a) ↔ degreeClass hF a ≠ 1 := by
  constructor
  · intro h ha
    -- Then `a = 1` and the degrees of `⟨a⟩` are trivial, of infinite index among all degrees.
    have ha1 : a = 1 := h.eq_one_of_degreeClass_eq_one (mem_zpowers a) ha
    apply h.relIndex_map_ne_zero
    rw [ha1, zpowers_one_eq_bot, Subgroup.map_bot, relIndex_bot_left, ← index_ker,
      index_ker_degreeClass]
  · intro ha
    refine ⟨?_, ?_⟩
    · rw [disjoint_def]
      intro x hx hker
      obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hx
      rw [MonoidHom.mem_ker, map_zpow, ← toAdd_eq_zero, toAdd_zpow, smul_eq_mul, mul_eq_zero,
        toAdd_eq_zero] at hker
      rcases hker with rfl | hker
      · exact zpow_zero a
      · exact absurd hker ha
    · rw [MonoidHom.map_zpowers]
      have hidx : (zpowers (degreeClass hF a)).index ≠ 0 := by
        rw [← ofAdd_toAdd (degreeClass hF a), index_zpowers_ofAdd, Int.natAbs_ne_zero,
          Ne, toAdd_eq_zero]
        exact ha
      exact ne_zero_of_dvd_ne_zero hidx (relIndex_dvd_index_of_normal _ _)

/-- **Central lattices exist**: the cyclic subgroup generated by any idele class of nonzero
degree is one. -/
theorem exists_isCentralLattice : ∃ Ξ : Subgroup (IdeleClassGroup hF), IsCentralLattice hF Ξ :=
  let ⟨a, ha⟩ := exists_degreeClass_ne_one hF
  ⟨zpowers a, (isCentralLattice_zpowers_iff hF).2 ha⟩

/-- **Counting classes modulo a cyclic subgroup**: if the degree map of `C_F` is onto `ℤ`, then
`C_F / (U_F ⟨a⟩)` has exactly `h_F · |deg a|` elements. For `deg a ≠ 0` this is the count modulo
the central lattice `⟨a⟩`; for `deg a = 0` both sides are `0`, the junk value of an infinite
index. -/
theorem index_unitIdeleClasses_sup_zpowers (hdeg : Function.Surjective (degreeClass hF))
    (a : IdeleClassGroup hF) :
    (unitIdeleClasses hF ⊔ zpowers a).index =
      Divisor.classNumber hF * (degreeClass hF a).toAdd.natAbs := by
  by_cases ha : degreeClass hF a = 1
  · -- Everything lies in the degree-zero classes, which have infinite index.
    have hle : unitIdeleClasses hF ⊔ zpowers a ≤ (degreeClass hF).ker :=
      sup_le (unitIdeleClasses_le_ker_degreeClass hF) (zpowers_le.2 ha)
    rw [ha, toAdd_one, Int.natAbs_zero, mul_zero, ← zero_dvd_iff, ← index_ker_degreeClass hF]
    exact index_dvd_of_le hle
  · rw [((isCentralLattice_zpowers_iff hF).2 ha).index_unitIdeleClasses_sup,
      MonoidHom.range_eq_top_of_surjective _ hdeg, relIndex_top_right, MonoidHom.map_zpowers,
      ← index_zpowers_ofAdd, ofAdd_toAdd]

end IdeleClassGroup

end TauCeti
