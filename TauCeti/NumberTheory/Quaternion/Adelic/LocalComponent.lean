/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Adelic.CentralCharacterL2
public import TauCeti.NumberTheory.Quaternion.Adelic.PlaceProd
public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.ExternalTensor.Basic
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.DivisionAlgebra.Cocompact
import TauCeti.NumberTheory.Quaternion.Adelic.StrongApproximation
import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.Factorization
import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.NormalSubgroup
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Commutator
import TauCeti.Topology.Algebra.Quaternion.NoSmallSubgroups

/-!
# Local components of automorphic representations of a quaternion algebra

Let `F` be a number field with adele ring `𝔸`, let `D = ℍ[F,a,b]` be a quaternion algebra over `F`,
and let `ω` be a unitary character of `𝔸ˣ` trivial on `Fˣ`. This file studies the irreducible
unitary representations `π` of `D(𝔸)ˣ` that occur in the space `L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω; ρ)` of square
integrable functions with central character `ω`, that is, those with a nonzero intertwining map to
the right translation representation, through their restrictions to the groups `D_vˣ`.

If `D` is a division algebra, then the quotient is compact, so the integrated operators of `π` are
compact, and `π` splits at every place: as a representation of `D(𝔸)ˣ = D^{(v)ˣ} × D_vˣ` it is an
external tensor product of two irreducible unitary representations. The second factor is the local
component of `π` at `v`, and it is unique up to unitary equivalence.

At a finite place `v` where `D` is split, strong approximation restricts the local component: if it
is finite-dimensional then `π` itself is one-dimensional, hence of the form `χ ∘ Nrd` for a Hecke
character `χ` with `χ² = ω`. In other words, the local components of a constituent that is not
one-dimensional are infinite-dimensional at all finite places where `D` is split.

## Main results

* `TauCeti.QuaternionAlgebra.exists_unitarilyEquivalent_externalTensorCompletion_finitePlace`,
  `TauCeti.QuaternionAlgebra.exists_unitarilyEquivalent_externalTensorCompletion_infinitePlace`:
  the constituents are external tensor products at every place.
* `TauCeti.QuaternionAlgebra.unitarilyEquivalent_of_ne_zero_restrict_finitePlaceEmbedding`,
  `TauCeti.QuaternionAlgebra.unitarilyEquivalent_of_ne_zero_restrict_infinitePlaceEmbedding`:
  uniqueness of the local component.
* `TauCeti.QuaternionAlgebra.invariants_rightTranslation_restrict_le_of_not_isRamifiedAt`: vectors
  fixed by the norm one group at a split finite place are fixed by the adelic norm one group.
* `TauCeti.QuaternionAlgebra.finrank_eq_one_of_finiteDimensional`: a constituent with a
  finite-dimensional component at a split finite place is one-dimensional.
* `TauCeti.QuaternionAlgebra.existsUnique_heckeCharacter_apply_eq_smul_of_finrank_eq_one`: the
  one-dimensional constituents are the characters `χ ∘ Nrd` with `χ² = ω`.

## References

* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §14.
* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic Forms,
  Representations and L-functions*, Proc. Sympos. Pure Math. 33, Part 1, AMS, 1979, 179–183.
* I. M. Gelfand, M. I. Graev, I. I. Piatetski-Shapiro, *Representation Theory and Automorphic
  Functions*, Saunders, 1969, Chapter 3.
-/

public section

open IsDedekindDomain MeasureTheory Module MulAction NumberField TauCeti.GlobalNumberFields
open scoped ContRepresentation NumberField.AdeleRing Quaternion Topology

namespace TauCeti.QuaternionAlgebra

open _root_.QuaternionAlgebra

variable {F : Type*} [Field F] [NumberField F] {a b : Fˣ} {ω : 𝔸[F]ˣ →* unitary ℂ}
  {hω : ∀ x : Fˣ, ω (Units.map (algebraMap F 𝔸[F] : F →* 𝔸[F]) x) = 1}
  [MeasurableSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ]
  {ρ : Measure (orbitRel.Quotient (rationalUnitsMulIdeles a b)
    ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ)}
  [TopologicalSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [IsModuleTopology 𝔸[F] ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]]
  [BorelSpace ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ]
  [IsFiniteMeasureOnCompacts ρ]
  [SMulInvariantMeasure ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣᵐᵒᵖ
    (orbitRel.Quotient (rationalUnitsMulIdeles a b)
      ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) ρ]
  {v : HeightOneSpectrum (𝓞 F)}

/-! ### The adelic quotient

The next instances collect the properties of `Dˣ 𝔸ˣ \ D(𝔸)ˣ` used below. They are given explicitly,
since the search for them does not see through `rationalUnitsMulIdeles`. -/

private instance : IsTopologicalRing ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b] :=
  _root_.QuaternionAlgebra.isTopologicalRing (algebraMap F 𝔸[F] a) 0 (algebraMap F 𝔸[F] b)

private instance : IsClosed (rationalUnitsMulIdeles a b :
    Set ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) :=
  isClosed_unitsMulIdeles (isBaseChange_mapAlgHom F 𝔸[F] (a : F) 0 (b : F) rfl (map_zero _) rfl)

private instance [IsDomain ℍ[F,(a : F),(b : F)]] :
    CompactSpace (orbitRel.Quotient (rationalUnitsMulIdeles a b)
      ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ) :=
  compactSpace_orbitRelQuotient_range_unitsMap_sup_range_algebraMap
    (isBaseChange_mapAlgHom F 𝔸[F] (a : F) 0 (b : F) rfl (map_zero _) rfl)

/-! ### Rigidity at split finite places -/

/-- **Strong approximation in the automorphic spectrum.** If the finite place `v` of `F` is
unramified in the quaternion algebra `D`, then every vector of `L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω; ρ)` fixed by
the elements of reduced norm `1` of `D_vˣ` is fixed by all elements of reduced norm `1` of
`D(𝔸)ˣ`. -/
theorem invariants_rightTranslation_restrict_le_of_not_isRamifiedAt (hv : ¬IsRamifiedAt a b v) :
    ((EquivariantL2.rightTranslation ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ ℂ
        (rationalUnitsMulIdelesCharacter a b hω) ρ).restrict
      ((Units.map (normFormMonoidHom (algebraMap F (v.adicCompletion F) a) 0
        (algebraMap F (v.adicCompletion F) b))).ker.map
          (Units.map (finitePlaceEmbedding a b v))).subtype).invariants ≤
    ((EquivariantL2.rightTranslation ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ ℂ
        (rationalUnitsMulIdelesCharacter a b hω) ρ).restrict
      (Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0
        (algebraMap F 𝔸[F] b))).ker.subtype).invariants := by
  refine EquivariantL2.invariants_rightTranslation_restrict_le ?_
  rw [← topologicalClosure_map_ker_sup_map_ker_eq_ker hv]
  refine Subgroup.topologicalClosure_mono (sup_le_sup_right ?_ _)
  rintro _ ⟨γ, -, rfl⟩
  refine ⟨⟨_, Subgroup.mem_sup_left ⟨γ, rfl⟩⟩, ?_, by rw [← unitsMap_mapAlgHom]; rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, IsBaseChange.unitsMulScalarsCharacter_map]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {π : ContRepresentation ℂ ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ V}

/-- An irreducible unitary representation that occurs in `L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω; ρ)` is strongly
continuous. -/
private theorem continuous_apply_of_ne_zero (hirr : π.IsTopologicallyIrreducible)
    (hπ : π.IsUnitary)
    {T : π →ⁱL EquivariantL2.rightTranslation ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ ℂ
      (rationalUnitsMulIdelesCharacter a b hω) ρ} (hT : T ≠ 0) (x : V) :
    Continuous fun g ↦ π g x := by
  exact hirr.continuous_apply_of_ne_zero hπ EquivariantL2.isUnitary_rightTranslation
    (continuous_rightTranslation_apply_unitsCentralCharacterL2 (isBaseChange_mapAlgHom F 𝔸[F]
      (a : F) 0 (b : F) rfl (map_zero _) rfl) hω) hT x

/-- **Rigidity at a split finite place.** Let `v` be a finite place of `F` that is unramified in
`D`, and let `π` be an irreducible unitary representation of `D(𝔸)ˣ` that occurs in
`L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω; ρ)`. If some nonzero vector of `π` is fixed by the elements of reduced norm
`1` of `D_vˣ`, then `π` is one-dimensional. -/
theorem finrank_eq_one_of_forall_apply_finitePlaceEmbedding_eq_self (hv : ¬IsRamifiedAt a b v)
    (hirr : π.IsTopologicallyIrreducible) (hπ : π.IsUnitary)
    {T : π →ⁱL EquivariantL2.rightTranslation ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ ℂ
      (rationalUnitsMulIdelesCharacter a b hω) ρ} (hT : T ≠ 0) {x : V} (hx : x ≠ 0)
    (h : ∀ d : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ,
      normForm _ 0 _ (d : ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]) = 1 →
        π (Units.map (finitePlaceEmbedding a b v) d) x = x) :
    finrank ℂ V = 1 := by
  obtain ⟨K, hK⟩ := hirr.exists_antilipschitzWith_of_ne_zero hπ
    EquivariantL2.isUnitary_rightTranslation hT
  refine hirr.finrank_eq_one_of_mem_invariants_restrict hπ
    (Group.Abelianization.commutator_le_ker (Units.map (normFormMonoidHom (algebraMap F 𝔸[F] a) 0
      (algebraMap F 𝔸[F] b)))) hx (ContRepresentation.mem_invariants_restrict.2 fun y hy ↦ ?_)
  refine hK.injective ((T.isIntertwining y x).trans ?_)
  refine ContRepresentation.mem_invariants_restrict.1
    (invariants_rightTranslation_restrict_le_of_not_isRamifiedAt (ω := ω) (hω := hω) (ρ := ρ) hv
      (ContRepresentation.mem_invariants_restrict.2 ?_)) y hy
  rintro _ ⟨d, hd, rfl⟩
  rw [← T.isIntertwining, h d ((mem_ker_units_map_normFormMonoidHom_iff _ _ _).1 hd)]

/-- **Constituents with a finite-dimensional component at a split place.** Let `v` be a finite place
of `F` that is unramified in `D`, and let `π` be an irreducible unitary representation of `D(𝔸)ˣ`
that occurs in `L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω; ρ)`. If a finite-dimensional representation of `D_vˣ` has a
nonzero intertwining map to the restriction of `π`, then `π` is one-dimensional. By
`existsUnique_heckeCharacter_apply_eq_smul_of_finrank_eq_one`, it is then `χ ∘ Nrd` for a Hecke
character `χ`. -/
theorem finrank_eq_one_of_finiteDimensional (hv : ¬IsRamifiedAt a b v)
    (hirr : π.IsTopologicallyIrreducible) (hπ : π.IsUnitary)
    {T : π →ⁱL EquivariantL2.rightTranslation ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ ℂ
      (rationalUnitsMulIdelesCharacter a b hω) ρ} (hT : T ≠ 0) {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [FiniteDimensional ℂ X]
    {σ : ContRepresentation ℂ
      ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ X}
    {A : σ →ⁱL π.restrict (Units.map (finitePlaceEmbedding a b v))} (hA : A ≠ 0) :
    finrank ℂ V = 1 := by
  let : TopologicalSpace ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)] :=
    moduleTopology (v.adicCompletion F) _
  have : IsModuleTopology (v.adicCompletion F)
    ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)] := ⟨rfl⟩
  have hcont := ContRepresentation.continuous_restrict_apply
    (φ := Units.map (finitePlaceEmbedding a b v))
    (continuous_apply_of_ne_zero hirr hπ hT)
    ((continuous_finitePlaceEmbedding v).units_map _)
  obtain ⟨x, hx⟩ : ∃ x, A x ≠ 0 := by simpa using DFunLike.ne_iff.1 hA
  refine finrank_eq_one_of_forall_apply_finitePlaceEmbedding_eq_self hv hirr hπ hT hx fun d hd ↦ ?_
  -- The range of `A` is a finite-dimensional subspace that is stable under the local units.
  let U := A.toIntertwiningMap.range
  have : FiniteDimensional ℂ U.toSubmodule :=
    Module.Finite.range (A.toContinuousLinearMap : X →ₗ[ℂ] V)
  have hU := ContRepresentation.continuous_subrepresentation_of_finiteDimensional
    (hW := U.contRepresentation_apply_mem_toSubmodule) hcont
  have : (𝓝[≠] (0 : v.adicCompletion F)).NeBot :=
    let _ : NontriviallyNormedField (v.adicCompletion F) := Valued.toNontriviallyNormedField _ _
    NormedField.nhdsNE_neBot 0
  rw [isRamifiedAt_iff_isEmpty_algEquiv_matrix, not_isEmpty_iff] at hv
  obtain ⟨e⟩ := hv
  simpa using congrArg Subtype.val
    (contRepresentation_apply_eq_self_of_normForm_eq_one e hU hd ⟨A x, x, rfl⟩)

omit [CompleteSpace V] [IsFiniteMeasureOnCompacts ρ] in
/-- The range of an injective intertwining map `T` from a one-dimensional representation `π` is
spanned by `χ ∘ Nrd` exactly if `π` is given by this character. -/
private theorem range_eq_span_heckeCharacter_iff [IsFiniteMeasure ρ]
    {T : π →ⁱL EquivariantL2.rightTranslation ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ ℂ
      (rationalUnitsMulIdelesCharacter a b hω) ρ} (hT : Function.Injective T)
    (h1 : finrank ℂ (LinearMap.range T.toContinuousLinearMap.toLinearMap) = 1)
    {χ : HeckeCharacter F} (hχ : ∀ z : 𝔸[F]ˣ, (χ (QuotientGroup.mk z) : ℂ) ^ 2 = ω z) :
    LinearMap.range T.toContinuousLinearMap.toLinearMap = Submodule.span ℂ
        {(isEquivariantL2_heckeCharacter_comp_normIdeleClass (ρ := ρ) hω hχ).toEquivariantL2} ↔
      ∀ g x, π g x = (χ (normIdeleClass a b g) : ℂ) • x := by
  have hmem (x : V) : T x ∈ Submodule.span ℂ
      {(isEquivariantL2_heckeCharacter_comp_normIdeleClass (ρ := ρ) hω hχ).toEquivariantL2} ↔
      ∀ g, π g x = (χ (normIdeleClass a b g) : ℂ) • x := by
    rw [mem_span_heckeCharacter_comp_normIdeleClass_iff hω hχ]
    refine forall_congr' fun g ↦ ?_
    rw [← T.isIntertwining, ← map_smul, hT.eq_iff]
  refine ⟨fun h g x ↦ (hmem x).1 (h ▸ ⟨x, rfl⟩) g, fun h ↦ ?_⟩
  refine Submodule.eq_of_le_of_finrank_le ?_ ((finrank_span_le_card _).trans (by simp [h1]))
  rintro _ ⟨x, rfl⟩
  exact (hmem x).2 fun g ↦ h g x

omit [CompleteSpace V] [IsFiniteMeasureOnCompacts ρ] in
/-- **The one-dimensional constituents are the characters `χ ∘ Nrd`.** A one-dimensional
representation `π` of `D(𝔸)ˣ` that occurs in `L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω; ρ)` acts through `χ ∘ Nrd` for a
unique Hecke character `χ` of `F` with `χ² = ω`. -/
theorem existsUnique_heckeCharacter_apply_eq_smul_of_finrank_eq_one [IsFiniteMeasure ρ]
    {T : π →ⁱL EquivariantL2.rightTranslation ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ ℂ
      (rationalUnitsMulIdelesCharacter a b hω) ρ} (hT : T ≠ 0) (h1 : finrank ℂ V = 1) :
    ∃! χ : HeckeCharacter F, (∀ z : 𝔸[F]ˣ, (χ (QuotientGroup.mk z) : ℂ) ^ 2 = ω z) ∧
      ∀ g x, π g x = (χ (normIdeleClass a b g) : ℂ) • x := by
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun x hx ↦ by
    by_contra hx0
    refine hT (DFunLike.ext _ _ fun y ↦ ?_)
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one h1 hx0 y
    simp [hx]
  have hW := (LinearMap.finrank_range_of_inj
    (f := T.toContinuousLinearMap.toLinearMap) hinj).trans h1
  obtain ⟨χ, ⟨hχ, hWχ⟩, huniq⟩ := existsUnique_heckeCharacter_comp_normIdeleClass_eq_span a b hω hW
    (by rintro g _ ⟨x, rfl⟩; exact ⟨π g x, T.isIntertwining g x⟩)
  exact ⟨χ, ⟨hχ, (range_eq_span_heckeCharacter_iff hinj hW hχ).1 hWχ⟩, fun χ' ⟨hχ', h⟩ ↦
    huniq χ' ⟨hχ', (range_eq_span_heckeCharacter_iff hinj hW hχ').2 h⟩⟩

/-! ### Local components -/

/-- **The local component of a constituent at a finite place.** Let `D` be a quaternion division
algebra over `F` and let `v` be a finite place of `F`. An irreducible unitary representation `π` of
`D(𝔸)ˣ` that occurs in `L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω; ρ)` is unitarily equivalent to an external tensor
product of irreducible unitary representations of the group of adelic units with trivial component
at `v` and of `D_vˣ`, realized on closed subspaces of the space of `π`. -/
theorem exists_unitarilyEquivalent_externalTensorCompletion_finitePlace
    [IsDomain ℍ[F,(a : F),(b : F)]]
    [TopologicalSpace ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]]
    [IsModuleTopology (v.adicCompletion F)
      ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]]
    (hirr : π.IsTopologicallyIrreducible) (hπ : π.IsUnitary)
    {T : π →ⁱL EquivariantL2.rightTranslation ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ ℂ
      (rationalUnitsMulIdelesCharacter a b hω) ρ} (hT : T ≠ 0) :
    ∃ (N : Subrepresentation (π.restrict (unitsAwayFinitePlace a b v).subtype).toRepresentation)
      (M : Subrepresentation
        (π.restrict (Units.map (finitePlaceEmbedding a b v))).toRepresentation),
      IsClosed (N : Set V) ∧ IsClosed (M : Set V) ∧
      ((π.restrict (unitsAwayFinitePlace a b v).subtype).subrepresentation N.toSubmodule
        N.contRepresentation_apply_mem_toSubmodule).IsTopologicallyIrreducible ∧
      ((π.restrict (Units.map (finitePlaceEmbedding a b v))).subrepresentation M.toSubmodule
        M.contRepresentation_apply_mem_toSubmodule).IsTopologicallyIrreducible ∧
      (((π.restrict (unitsAwayFinitePlace a b v).subtype).subrepresentation N.toSubmodule
        N.contRepresentation_apply_mem_toSubmodule).externalTensorCompletion
          ((π.restrict (Units.map (finitePlaceEmbedding a b v))).subrepresentation M.toSubmodule
            M.contRepresentation_apply_mem_toSubmodule)).UnitarilyEquivalent
        (π.restrict (finitePlaceProdEquiv a b v :
          _ →* ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ)) :=
  EquivariantL2.exists_unitarilyEquivalent_externalTensorCompletion hirr hπ hT
    (finitePlaceProdEquiv a b v) (by simp) (by simp)

/-- **The local component of a constituent at a finite place is unique.** Let `D` be a quaternion
division algebra over `F`, let `v` be a finite place of `F`, and let `π` be an irreducible unitary
representation of `D(𝔸)ˣ` that occurs in `L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω; ρ)`. Any two irreducible unitary
representations of `D_vˣ` that occur in the restriction of `π` are unitarily equivalent. -/
theorem unitarilyEquivalent_of_ne_zero_restrict_finitePlaceEmbedding
    [IsDomain ℍ[F,(a : F),(b : F)]] (hirr : π.IsTopologicallyIrreducible) (hπ : π.IsUnitary)
    {T : π →ⁱL EquivariantL2.rightTranslation ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ ℂ
      (rationalUnitsMulIdelesCharacter a b hω) ρ} (hT : T ≠ 0) {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {σ : ContRepresentation ℂ
      ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ X}
    {τ : ContRepresentation ℂ
      ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ Y}
    (hirrσ : σ.IsTopologicallyIrreducible) (hσ : σ.IsUnitary)
    (hirrτ : τ.IsTopologicallyIrreducible) (hτ : τ.IsUnitary)
    {A : σ →ⁱL π.restrict (Units.map (finitePlaceEmbedding a b v))} (hA : A ≠ 0)
    {B : τ →ⁱL π.restrict (Units.map (finitePlaceEmbedding a b v))} (hB : B ≠ 0) :
    σ.UnitarilyEquivalent τ := by
  let : TopologicalSpace ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)] :=
    moduleTopology (v.adicCompletion F) _
  have : IsModuleTopology (v.adicCompletion F)
    ℍ[v.adicCompletion F,algebraMap F _ (a : F),algebraMap F _ (b : F)] := ⟨rfl⟩
  exact EquivariantL2.unitarilyEquivalent_of_ne_zero_restrict hirr hπ hT
    (finitePlaceProdEquiv a b v) (by simp) hirrσ hσ hirrτ hτ hA hB

/-- **The local component of a constituent at an infinite place.** Let `D` be a quaternion division
algebra over `F` and let `w` be an infinite place of `F`. An irreducible unitary representation `π`
of `D(𝔸)ˣ` that occurs in `L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω; ρ)` is unitarily equivalent to an external tensor
product of irreducible unitary representations of the group of adelic units with trivial component
at `w` and of `D_wˣ`, realized on closed subspaces of the space of `π`. -/
theorem exists_unitarilyEquivalent_externalTensorCompletion_infinitePlace
    [IsDomain ℍ[F,(a : F),(b : F)]] {w : InfinitePlace F}
    [TopologicalSpace ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]]
    [IsModuleTopology w.Completion
      ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]]
    (hirr : π.IsTopologicallyIrreducible) (hπ : π.IsUnitary)
    {T : π →ⁱL EquivariantL2.rightTranslation ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ ℂ
      (rationalUnitsMulIdelesCharacter a b hω) ρ} (hT : T ≠ 0) :
    ∃ (N : Subrepresentation (π.restrict (unitsAwayInfinitePlace a b w).subtype).toRepresentation)
      (M : Subrepresentation
        (π.restrict (Units.map (infinitePlaceEmbedding a b w))).toRepresentation),
      IsClosed (N : Set V) ∧ IsClosed (M : Set V) ∧
      ((π.restrict (unitsAwayInfinitePlace a b w).subtype).subrepresentation N.toSubmodule
        N.contRepresentation_apply_mem_toSubmodule).IsTopologicallyIrreducible ∧
      ((π.restrict (Units.map (infinitePlaceEmbedding a b w))).subrepresentation M.toSubmodule
        M.contRepresentation_apply_mem_toSubmodule).IsTopologicallyIrreducible ∧
      (((π.restrict (unitsAwayInfinitePlace a b w).subtype).subrepresentation N.toSubmodule
        N.contRepresentation_apply_mem_toSubmodule).externalTensorCompletion
          ((π.restrict (Units.map (infinitePlaceEmbedding a b w))).subrepresentation M.toSubmodule
            M.contRepresentation_apply_mem_toSubmodule)).UnitarilyEquivalent
        (π.restrict (infinitePlaceProdEquiv a b w :
          _ →* ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ)) :=
  EquivariantL2.exists_unitarilyEquivalent_externalTensorCompletion hirr hπ hT
    (infinitePlaceProdEquiv a b w) (by simp) (by simp)

/-- **The local component of a constituent at an infinite place is unique.** Let `D` be a quaternion
division algebra over `F`, let `w` be an infinite place of `F`, and let `π` be an irreducible
unitary representation of `D(𝔸)ˣ` that occurs in `L²(Dˣ 𝔸ˣ \ D(𝔸)ˣ, ω; ρ)`. Any two irreducible
unitary representations of `D_wˣ` that occur in the restriction of `π` are unitarily
equivalent. -/
theorem unitarilyEquivalent_of_ne_zero_restrict_infinitePlaceEmbedding
    [IsDomain ℍ[F,(a : F),(b : F)]] {w : InfinitePlace F}
    (hirr : π.IsTopologicallyIrreducible) (hπ : π.IsUnitary)
    {T : π →ⁱL EquivariantL2.rightTranslation ℍ[𝔸[F],algebraMap F 𝔸[F] a,algebraMap F 𝔸[F] b]ˣ ℂ
      (rationalUnitsMulIdelesCharacter a b hω) ρ} (hT : T ≠ 0) {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {σ : ContRepresentation ℂ ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ X}
    {τ : ContRepresentation ℂ ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)]ˣ Y}
    (hirrσ : σ.IsTopologicallyIrreducible) (hσ : σ.IsUnitary)
    (hirrτ : τ.IsTopologicallyIrreducible) (hτ : τ.IsUnitary)
    {A : σ →ⁱL π.restrict (Units.map (infinitePlaceEmbedding a b w))} (hA : A ≠ 0)
    {B : τ →ⁱL π.restrict (Units.map (infinitePlaceEmbedding a b w))} (hB : B ≠ 0) :
    σ.UnitarilyEquivalent τ := by
  let : TopologicalSpace ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)] :=
    moduleTopology w.Completion _
  have : IsModuleTopology w.Completion
    ℍ[w.Completion,algebraMap F _ (a : F),algebraMap F _ (b : F)] := ⟨rfl⟩
  exact EquivariantL2.unitarilyEquivalent_of_ne_zero_restrict hirr hπ hT
    (infinitePlaceProdEquiv a b w) (by simp) hirrσ hσ hirrτ hτ hA hB

end TauCeti.QuaternionAlgebra
