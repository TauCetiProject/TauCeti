/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.Connection.Equivalence
public import TauCeti.Analysis.PDE.YangMills.Rough.GoodRepresentative
import TauCeti.Analysis.PDE.YangMills.Rough.GaugeAtInfinity.Uniqueness
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Critical

/-!
# Topological classes of rough connections on Euclidean space

Let `S` be a compact matrix structure group with group `G`, and let `E` be a real inner product
space of finite dimension `d ≥ 3` with unit sphere `S^{d-1}`. If a rough connection on `E` is
equivalent to the one of a global potential `A` with a gauge at infinity `O`, the free homotopy
class of `O : S^{d-1} → G` describes its topology.

The class of `O` is determined up to multiplication on both sides by constants. The set of classes
modulo these constants is denoted `Top(d, G)` by Oh and Tataru, and the element obtained in this way
is the *topological class* of the connection. They also prove that every connection of finite energy
has such an `A`. This existence theorem is not proved here, so this file does not define a map from
connections to `Top(d, G)`. It defines the relation `D.HasTopologicalClass c` between a rough
connection `D` and a class `c ∈ [S^{d-1}, G]`, and proves that

* it depends only on the equivalence class of `D`, that is, it is gauge invariant;
* the classes of a given `D` are an orbit of the action of `G × G` by multiplication on both sides
  by classes of constants, that is, a single element of `Top(d, G)`, unless there are none;
* if `G` is connected, `D` has at most one class.

A connection is *topologically trivial* if it is equivalent to the one of a global potential in
`\dot W^{1,d/2}(E)`. Then every class of a constant is one of its topological classes. The converse
is a theorem of Oh and Tataru that is not proved here.

## Main declarations

* `TauCeti.CompactMatrixStructureGroup.RoughConnection.HasTopologicalClass`: the relation, with
  `TauCeti.CompactMatrixStructureGroup.RoughConnection.IsEquivalent.hasTopologicalClass_iff`,
  `TauCeti.CompactMatrixStructureGroup.RoughConnection.HasTopologicalClass.const_mul_mul_const`
  and, for a global potential,
  `TauCeti.CompactMatrixStructureGroup.RoughConnection.hasTopologicalClass_ofPotential_iff`.
* `TauCeti.CompactMatrixStructureGroup.RoughConnection.HasTopologicalClass.hasTopologicalClass_iff`:
  the classes of a connection are an orbit of `G × G`, with
  `TauCeti.CompactMatrixStructureGroup.RoughConnection.HasTopologicalClass.unique` for connected
  `G`.
* `TauCeti.CompactMatrixStructureGroup.RoughConnection.IsTopologicallyTrivial`: topological
  triviality, with the corresponding statements.
* `TauCeti.CompactMatrixStructureGroup.RoughConnection.IsTopologicallyTrivial.hasTopologicalClass`:
  a topologically trivial connection has the classes of the constants.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1, in particular
  Proposition 1.6 and Remark 1.7.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set TopologicalSpace

namespace TauCeti.CompactMatrixStructureGroup

universe w₁ w₂ w

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

namespace RoughConnection

/-! ### The topological classes of a rough connection -/

/-- `D.HasTopologicalClass c` says that the free homotopy class `c` of maps from the unit sphere to
`G` is a **topological class** of the rough connection `D` on `E`: the connection is equivalent to
that of a global potential `A` which has a gauge at infinity `O` of class `c`. The class of `O` is
`ClosedSubgroup.sphereClass`, on the annulus `0 < ‖x‖ < 1`; by
`ClosedSubgroup.IsSmoothHomogeneous.sphereClass_eq` it is the class of the restriction of `O` to the
unit sphere. -/
def HasTopologicalClass (D : RoughConnection.{w} S ⊤ μ)
    (c : HomotopyClassGroup (sphere (0 : E) 1) S.group) : Prop :=
  ∃ (A : E → E →L[ℝ] S.NormedLieAlgebra) (hA : S.IsRoughPotential ⊤ A μ) (O : E → Matrix n n ℂ),
    D.IsEquivalent (ofPotential.{0} hA) ∧ S.IsGaugeAtInfinity O A μ ∧
      S.group.sphereClass 0 1 O μ = c

variable {D : RoughConnection.{w₁} S ⊤ μ} {D' : RoughConnection.{w₂} S ⊤ μ}
  {c c' : HomotopyClassGroup (sphere (0 : E) 1) S.group}
  {A : E → E →L[ℝ] S.NormedLieAlgebra}

/-- The constructor-and-eliminator form of
`TauCeti.CompactMatrixStructureGroup.RoughConnection.HasTopologicalClass`. -/
theorem hasTopologicalClass_iff : D.HasTopologicalClass c ↔
    ∃ (A : E → E →L[ℝ] S.NormedLieAlgebra) (hA : S.IsRoughPotential ⊤ A μ)
      (O : E → Matrix n n ℂ), D.IsEquivalent (ofPotential.{0} hA) ∧ S.IsGaugeAtInfinity O A μ ∧
        S.group.sphereClass 0 1 O μ = c :=
  Iff.rfl

/-- **Gauge invariance.** Equivalent rough connections have the same topological classes. -/
theorem IsEquivalent.hasTopologicalClass_iff (h : D.IsEquivalent D') (hd : 3 ≤ finrank ℝ E) :
    D.HasTopologicalClass c ↔ D'.HasTopologicalClass c :=
  ⟨fun ⟨A, hA, O, hD, hO⟩ ↦ ⟨A, hA, O, (h.symm hd).trans hD hd, hO⟩,
    fun ⟨A, hA, O, hD, hO⟩ ↦ ⟨A, hA, O, h.trans hD hd, hO⟩⟩

/-- **The topological classes of a global potential.** The class `c` is a topological class of the
potential `A` exactly when some gauge transform `P·A`, with `P ∈ G^{2,d/2}_loc(E)`, has a gauge at
infinity of class `c`. -/
theorem hasTopologicalClass_ofPotential_iff (hA : S.IsRoughPotential ⊤ A μ)
    (hd : 3 ≤ finrank ℝ E) :
    (ofPotential.{w} hA).HasTopologicalClass c ↔
      ∃ P A' O, S.group.MemWkpLoc 2 (finrank ℝ E / 2) ⊤ P μ ∧
        S.IsGaugeTransformOn ⊤ P A A' μ ∧ S.IsGaugeAtInfinity O A' μ ∧
          S.group.sphereClass 0 1 O μ = c := by
  constructor
  · rintro ⟨A', hA', O, hD, hO, hc⟩
    obtain ⟨P, hP, hPA⟩ := (isEquivalent_ofPotential_iff hA hA' hd).1 hD
    exact ⟨P, A', O, hP, hPA, hO, hc⟩
  · rintro ⟨P, A', O, hP, hPA, hO, hc⟩
    exact ⟨A', hO.isRoughPotential, O,
      (isEquivalent_ofPotential_iff hA hO.isRoughPotential hd).2 ⟨P, hP, hPA⟩, hO, hc⟩

/-- A gauge at infinity for a potential gives a topological class of the potential. -/
theorem _root_.TauCeti.CompactMatrixStructureGroup.IsGaugeAtInfinity.hasTopologicalClass
    {O : E → Matrix n n ℂ} (hO : S.IsGaugeAtInfinity O A μ) :
    (ofPotential.{0} hO.isRoughPotential).HasTopologicalClass (S.group.sphereClass 0 1 O μ) :=
  ⟨A, hO.isRoughPotential, O, .refl _, hO, rfl⟩

/-- **Constants act on the topological classes of a connection.** If `c` is a topological class of
`D`, so is `[g] c [h]` for all `g, h ∈ G`, where `[g]` is the class of the constant map `g`. The
elements of `Top(d, G)` are the orbits of this action on the free homotopy classes. -/
theorem HasTopologicalClass.const_mul_mul_const (hD : D.HasTopologicalClass c)
    (hd : 3 ≤ finrank ℝ E) (g h : S.group) :
    D.HasTopologicalClass (HomotopyClassGroup.mk _ S.group (ContinuousMap.const _ g) * c *
      HomotopyClassGroup.mk _ S.group (ContinuousMap.const _ h)) := by
  obtain ⟨A, hA, O, hDA, hO, rfl⟩ := hD
  have hO' := hO.const_mul_mul_const g h
  refine ⟨_, hO'.isRoughPotential, _, hDA.trans ((isEquivalent_ofPotential_iff hA
    hO'.isRoughPotential hd).2 ⟨_, ClosedSubgroup.memWkpLoc_const g,
      isGaugeTransformOn_const g⟩) hd, hO', ?_⟩
  have hs := hO.isSmoothHomogeneous
  rw [hs.sphereClass_eq le_rfl zero_lt_one, mul_assoc]
  exact ((ClosedSubgroup.hasSphereClass_const g).mul ((hs.hasSphereClass le_rfl zero_lt_one).mul
    (ClosedSubgroup.hasSphereClass_const h))).sphereClass_eq zero_lt_one

/-- **Uniqueness of the topological class.** Two topological classes `c` and `c'` of a rough
connection satisfy `c' = [g] c [h]` for some constants `g, h ∈ G`. -/
theorem HasTopologicalClass.exists_eq_const_mul_mul_const (hD : D.HasTopologicalClass c)
    (hD' : D.HasTopologicalClass c') (hd : 3 ≤ finrank ℝ E) :
    ∃ g h : S.group, c' = HomotopyClassGroup.mk _ S.group (ContinuousMap.const _ g) * c *
      HomotopyClassGroup.mk _ S.group (ContinuousMap.const _ h) := by
  obtain ⟨A, hA, O, hDA, hO, rfl⟩ := hD
  obtain ⟨A', hA', O', hDA', hO', rfl⟩ := hD'
  obtain ⟨P, hP, hPA⟩ := (isEquivalent_ofPotential_iff hA hA' hd).1 ((hDA.symm hd).trans hDA' hd)
  exact hO.exists_sphereClass_eq hO' (by omega)
    (ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank one_le_two (by omega) (by exact_mod_cast hP))
    hPA

/-- **The topological classes of a connection are an orbit of `G × G`.** If `c` is a topological
class of `D`, the topological classes of `D` are exactly the classes `[g] c [h]` with `g, h ∈ G`.
This orbit is the element of `Top(d, G)` attached to `D`. -/
theorem HasTopologicalClass.hasTopologicalClass_iff (hD : D.HasTopologicalClass c)
    (hd : 3 ≤ finrank ℝ E) : D.HasTopologicalClass c' ↔
      ∃ g h : S.group, c' = HomotopyClassGroup.mk _ S.group (ContinuousMap.const _ g) * c *
        HomotopyClassGroup.mk _ S.group (ContinuousMap.const _ h) :=
  ⟨fun hD' ↦ hD.exists_eq_const_mul_mul_const hD' hd,
    fun ⟨g, h, hc⟩ ↦ hc ▸ hD.const_mul_mul_const hd g h⟩

/-- **Uniqueness of the topological class for connected `G`**: then a rough connection has at most
one topological class. -/
theorem HasTopologicalClass.unique [ConnectedSpace S.group] (hD : D.HasTopologicalClass c)
    (hD' : D.HasTopologicalClass c') (hd : 3 ≤ finrank ℝ E) : c = c' := by
  obtain ⟨A, hA, O, hDA, hO, rfl⟩ := hD
  obtain ⟨A', hA', O', hDA', hO', rfl⟩ := hD'
  obtain ⟨P, hP, hPA⟩ := (isEquivalent_ofPotential_iff hA hA' hd).1 ((hDA.symm hd).trans hDA' hd)
  exact (hO.sphereClass_eq_of_connectedSpace hO' (ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank
    one_le_two (by omega) (by exact_mod_cast hP)) hPA).symm

/-! ### Topologically trivial connections -/

/-- A rough connection on `E` is **topologically trivial** if it is equivalent to the connection of
a global potential in `\dot W^{1,d/2}(E; 𝔤) = {A ∈ L^d : ∇A ∈ L^{d/2}}`. -/
def IsTopologicallyTrivial (D : RoughConnection.{w} S ⊤ μ) : Prop :=
  ∃ (A : E → E →L[ℝ] S.NormedLieAlgebra) (hA : S.IsRoughPotential ⊤ A μ),
    D.IsEquivalent (ofPotential.{0} hA) ∧ MemD1p (finrank ℝ E) (finrank ℝ E / 2) ⊤ A μ

/-- The constructor-and-eliminator form of
`TauCeti.CompactMatrixStructureGroup.RoughConnection.IsTopologicallyTrivial`. -/
theorem isTopologicallyTrivial_iff : D.IsTopologicallyTrivial ↔
    ∃ (A : E → E →L[ℝ] S.NormedLieAlgebra) (hA : S.IsRoughPotential ⊤ A μ),
      D.IsEquivalent (ofPotential.{0} hA) ∧ MemD1p (finrank ℝ E) (finrank ℝ E / 2) ⊤ A μ :=
  Iff.rfl

/-- Topological triviality is invariant under equivalence of rough connections. -/
theorem IsEquivalent.isTopologicallyTrivial_iff (h : D.IsEquivalent D') (hd : 3 ≤ finrank ℝ E) :
    D.IsTopologicallyTrivial ↔ D'.IsTopologicallyTrivial :=
  ⟨fun ⟨A, hA, hD, hA'⟩ ↦ ⟨A, hA, (h.symm hd).trans hD hd, hA'⟩,
    fun ⟨A, hA, hD, hA'⟩ ↦ ⟨A, hA, h.trans hD hd, hA'⟩⟩

/-- **Topological triviality of a global potential**: `A` is topologically trivial exactly when a
gauge transformation `P ∈ G^{2,d/2}_loc(E)` puts it in `\dot W^{1,d/2}(E)`. -/
theorem isTopologicallyTrivial_ofPotential_iff (hA : S.IsRoughPotential ⊤ A μ)
    (hd : 3 ≤ finrank ℝ E) :
    (ofPotential.{w} hA).IsTopologicallyTrivial ↔
      ∃ P A', S.group.MemWkpLoc 2 (finrank ℝ E / 2) ⊤ P μ ∧ S.IsGaugeTransformOn ⊤ P A A' μ ∧
        MemD1p (finrank ℝ E) (finrank ℝ E / 2) ⊤ A' μ := by
  constructor
  · rintro ⟨A', hA', hD, h⟩
    obtain ⟨P, hP, hPA⟩ := (isEquivalent_ofPotential_iff hA hA' hd).1 hD
    exact ⟨P, A', hP, hPA, h⟩
  · rintro ⟨P, A', hP, hPA, h⟩
    have hA' : S.IsRoughPotential ⊤ A' μ :=
      isRoughPotential_iff.2 (h.memW1pLoc ENNReal.half_le_self)
    exact ⟨A', hA', (isEquivalent_ofPotential_iff hA hA' hd).2 ⟨P, hP, hPA⟩, h⟩

/-- **A topologically trivial connection has the classes of the constants.** All of these are the
same element of `Top(d, G)`, although for a disconnected group `G` they are not all homotopic. -/
theorem IsTopologicallyTrivial.hasTopologicalClass (h : D.IsTopologicallyTrivial) (g : S.group) :
    D.HasTopologicalClass (HomotopyClassGroup.mk _ S.group (ContinuousMap.const _ g)) := by
  obtain ⟨A, hA, hD, hA'⟩ := h
  exact ⟨A, hA, _, hD, (isGaugeAtInfinity_const_iff g).2 hA',
    ClosedSubgroup.sphereClass_const zero_lt_one g⟩

/-- **Topological triviality through gauges at infinity**: a connection is topologically trivial
exactly when it is equivalent to one with a global potential for which the constant map `1` is a
gauge at infinity. -/
theorem isTopologicallyTrivial_iff_exists_isGaugeAtInfinity_one : D.IsTopologicallyTrivial ↔
    ∃ (A : E → E →L[ℝ] S.NormedLieAlgebra) (hA : S.IsRoughPotential ⊤ A μ),
      D.IsEquivalent (ofPotential.{0} hA) ∧ S.IsGaugeAtInfinity (fun _ ↦ 1) A μ := by
  rw [isTopologicallyTrivial_iff]
  refine exists₂_congr fun A hA ↦ and_congr_right fun _ ↦ ?_
  simpa using (isGaugeAtInfinity_const_iff (A := A) (μ := μ) (1 : S.group)).symm

end RoughConnection

end TauCeti.CompactMatrixStructureGroup
