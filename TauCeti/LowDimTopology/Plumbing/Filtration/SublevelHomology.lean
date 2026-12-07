/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.AEval
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.LowDimTopology.Plumbing.Filtration.Cubical

/-!
# Lattice homology as the homology of the sublevel sets

For a plumbing graph `P` and a characteristic covector `k`, the lattice complex over `𝔽₂[U]` is
the direct sum over `n : ℤ` of the cubical chain complexes over `𝔽₂` of the sublevel sets
`S_n = ⋃ {C : w(C) ≤ n}`, with `U` acting by the inclusions `S_n ⊆ S_{n + 1}`
(`TauCeti.PlumbingGraph.characteristicWeightDecomposition`). This file passes to homology: in each
cubical degree `q` the lattice homology is, as an `𝔽₂[U]`-module, the direct sum

`H_q(CF(P, k)) ≅ ⨁ₙ H_q(S_n; 𝔽₂)`

on which `U` acts through the maps `H_q(S_n; 𝔽₂) → H_q(S_{n + 1}; 𝔽₂)` induced by the inclusions
(Némethi, §3.1.11).

**The `𝔽₂[U]`-module structure.** The maps induced by the inclusions assemble into an
`𝔽₂`-linear endomorphism of `⨁ₙ H_q(S_n; 𝔽₂)`, moving the summand `n` to the summand `n + 1`
(`TauCeti.PlumbingGraph.sublevelCubeHomologyShift`). Mathlib's `Module.AEval'` makes a module with
an endomorphism into a module over the polynomial ring, `U` acting by the endomorphism
(`Module.AEval'.X_smul_of`); this is the `𝔽₂[U]`-module `⨁ₙ H_q(S_n; 𝔽₂)`.

**Cycles and their classes.** On both sides the homology classes are represented by explicit
cycles: the chains of `S_n` of cubical degree `q` with vanishing cubical boundary
(`TauCeti.PlumbingGraph.sublevelCubeCycles`), with class map
`TauCeti.PlumbingGraph.sublevelCubeCycleClass`, and the chains of the lattice complex of cubical
degree `q` with vanishing lattice differential (`TauCeti.PlumbingGraph.latticeChainCycles`), with
class map `TauCeti.PlumbingGraph.latticeChainCycleClass`. Each class map is onto, and a cycle has
class zero exactly when it is the boundary of a chain of cubical degree `q + 1`. The weight
decomposition restricts to an isomorphism of `𝔽₂`-vector spaces between the direct sum of the
cycles of the `S_n` and the cycles of the lattice complex
(`TauCeti.PlumbingGraph.sublevelCubeCyclesDecomposition`).

**The isomorphism.** Sending a lattice cycle to the family of the classes of its weight
projections is `𝔽₂[U]`-linear, onto, and kills exactly the boundaries; this is the content of
the descriptions of the cycles and boundaries of the lattice complex weight by weight
(`TauCeti.PlumbingGraph.latticeDifferential_apply_eq_zero_iff`,
`TauCeti.PlumbingGraph.exists_latticeDifferential_eq_iff`). It induces the isomorphism of
`𝔽₂[U]`-modules `TauCeti.PlumbingGraph.latticeChainHomologyEquiv`, which sends the class of the
weight-`n` embedding `U ^ (n - w(c)) c` of a cycle `c` of `S_n` to the class of `c` in the summand
`n` (`TauCeti.PlumbingGraph.latticeChainHomologyEquiv_latticeChainCycleClass_embedding`).

Homotopy equivalences of the sublevel sets compatible with the inclusions, such as those of
Némethi's proof of the invariance of lattice homology under blow-ups, act on the right-hand side.
An `𝔽₂`-linear isomorphism between two such direct sums which intertwines their shifts is the same
as an isomorphism of the corresponding `𝔽₂[U]`-modules
(`Module.AEval'.linearEquivEquivIntertwining`, in `TauCeti.Algebra.Polynomial.Module.AEval`);
through `TauCeti.PlumbingGraph.latticeChainHomologyEquiv` it is then an isomorphism of lattice
homologies.

## Main definitions

* `TauCeti.PlumbingGraph.sublevelCubeCycles` and `TauCeti.PlumbingGraph.sublevelCubeCycleClass`:
  the cycles of `S_n` of cubical degree `q` and their classes in `H_q(S_n; 𝔽₂)`.
* `TauCeti.PlumbingGraph.sublevelCubeHomologyShift`: the inclusions `S_n ⊆ S_{n + 1}` on
  `⨁ₙ H_q(S_n; 𝔽₂)`.
* `TauCeti.PlumbingGraph.latticeChainCycles` and `TauCeti.PlumbingGraph.latticeChainCycleClass`:
  the cycles of the lattice complex of cubical degree `q` and their classes in lattice homology.
* `TauCeti.PlumbingGraph.sublevelCubeCyclesDecomposition`: the weight decomposition of the cycles.
* `TauCeti.PlumbingGraph.latticeChainHomologyEquiv`: lattice homology in cubical degree `q` is
  `⨁ₙ H_q(S_n; 𝔽₂)` as an `𝔽₂[U]`-module.

## Main results

* `TauCeti.PlumbingGraph.sublevelCubeCycleClass_surjective`,
  `TauCeti.PlumbingGraph.sublevelCubeCycleClass_eq_zero_iff`,
  `TauCeti.PlumbingGraph.latticeChainCycleClass_surjective` and
  `TauCeti.PlumbingGraph.latticeChainCycleClass_eq_zero_iff`: every class is the class of a cycle,
  and the cycles of class zero are the boundaries.
* `TauCeti.PlumbingGraph.sublevelCubeHomologyMap_sublevelCubeCycleClass`: the inclusions act on
  classes of cycles by inclusion.
* `TauCeti.PlumbingGraph.latticeChainHomologyEquiv_latticeChainCycleClass` and
  `TauCeti.PlumbingGraph.latticeChainHomologyEquiv_latticeChainCycleClass_embedding`: the
  isomorphism on classes of cycles.

## References

* A. Némethi, *Lattice cohomology of normal surface singularities*,
  [arXiv:0709.0841](https://arxiv.org/abs/0709.0841), §3.1.11 (the identification of lattice
  homology with the homology of the sublevel cube complexes `S_n`) and Remark 3.4.3(a) (the
  homological form over `𝔽₂[U]`).
-/

public section

open CategoryTheory Polynomial
open scoped DirectSum

namespace TauCeti

namespace PlumbingGraph

variable {V : Type*} [DecidableEq V] [Fintype V] (P : PlumbingGraph V) (k : P.characteristicVectors)

/-! ### Cycles of a sublevel set -/

/-- The cycles of the sublevel set `S_n` in cubical degree `q`: the chains over `𝔽₂` on the
`q`-dimensional cubes of characteristic weight at most `n` whose cubical boundary vanishes. -/
noncomputable def sublevelCubeCycles (n : ℤ) (q : ℕ) :
    Submodule (ZMod 2) (PlumbingCube V →₀ ZMod 2) :=
  P.sublevelCubeDegreeChains k n q ⊓ LinearMap.ker (PlumbingCube.cubicalBoundary V)

variable {P k} in
/-- A chain is a cycle of `S_n` in cubical degree `q` exactly when it is a chain of `S_n` of
cubical degree `q` with vanishing cubical boundary. -/
@[simp]
theorem mem_sublevelCubeCycles {n : ℤ} {q : ℕ} {c : PlumbingCube V →₀ ZMod 2} :
    c ∈ P.sublevelCubeCycles k n q ↔
      c ∈ P.sublevelCubeDegreeChains k n q ∧ PlumbingCube.cubicalBoundary V c = 0 :=
  Iff.rfl

/-- The cycles of `S_n` of a cubical degree increase with the level. -/
theorem sublevelCubeCycles_mono {n m : ℤ} (h : n ≤ m) (q : ℕ) :
    P.sublevelCubeCycles k n q ≤ P.sublevelCubeCycles k m q :=
  inf_le_inf_right _ (P.sublevelCubeDegreeChains_mono k h q)

/-- The cycles of `S_n` are chains of `S_n`. -/
theorem sublevelCubeCycles_le_sublevelCubeChains (n : ℤ) (q : ℕ) :
    P.sublevelCubeCycles k n q ≤ P.sublevelCubeChains k n :=
  inf_le_left.trans (P.sublevelCubeDegreeChains_le_sublevelCubeChains k n q)

-- A chain supported on zero-dimensional cubes has vanishing cubical boundary: a point has no
-- faces.
private theorem cubicalBoundary_eq_zero_of_mem_sublevelCubeDegreeChains_zero {n : ℤ}
    {c : PlumbingCube V →₀ ZMod 2} (hc : c ∈ P.sublevelCubeDegreeChains k n 0) :
    PlumbingCube.cubicalBoundary V c = 0 := by
  rw [PlumbingCube.cubicalBoundary_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun C hC => ?_
  have hdir : C.directions = ∅ :=
    Finset.card_eq_zero.mp (mem_sublevelCubeDegreeChains.mp hc C hC).2
  rw [PlumbingCube.faceSum_eq_sum, hdir, Finset.sum_empty, smul_zero]

/-- The identification of the degree-`q` term of the cubical chain complex of `S_n` with the
chains of `S_n` of cubical degree `q`. -/
private noncomputable def sublevelCubeChainComplexXEquiv (n : ℤ) (q : ℕ) :
    (P.sublevelCubeChainComplex k n).X q ≃ₗ[ZMod 2] P.sublevelCubeDegreeChains k n q :=
  (eqToIso (P.sublevelCubeChainComplex_X k n q)).toLinearEquiv

-- Through the identifications of the terms, the differential is the cubical boundary.
private theorem coe_sublevelCubeChainComplexXEquiv_d (n : ℤ) (q : ℕ)
    (x : (P.sublevelCubeChainComplex k n).X (q + 1)) :
    (P.sublevelCubeChainComplexXEquiv k n q ((P.sublevelCubeChainComplex k n).d (q + 1) q x) :
        PlumbingCube V →₀ ZMod 2) =
      PlumbingCube.cubicalBoundary V (P.sublevelCubeChainComplexXEquiv k n (q + 1) x) := by
  rw [sublevelCubeChainComplex_d]
  exact (congrArg Subtype.val (Iso.inv_hom_id_apply (eqToIso (P.sublevelCubeChainComplex_X k n q))
    (P.sublevelCubeBoundaryDegree k n q (P.sublevelCubeChainComplexXEquiv k n (q + 1) x)))).trans
    (P.coe_sublevelCubeBoundaryDegree_apply k n q _)

/-- A cycle of `S_n` as an element of the degree-`q` term of the cubical chain complex of `S_n`. -/
private noncomputable def sublevelCubeCyclesToX (n : ℤ) (q : ℕ) :
    P.sublevelCubeCycles k n q →ₗ[ZMod 2] (P.sublevelCubeChainComplex k n).X q :=
  (P.sublevelCubeChainComplexXEquiv k n q).symm.toLinearMap ∘ₗ Submodule.inclusion inf_le_left

private theorem sublevelCubeChainComplexXEquiv_sublevelCubeCyclesToX (n : ℤ) (q : ℕ)
    (z : P.sublevelCubeCycles k n q) :
    (P.sublevelCubeChainComplexXEquiv k n q (P.sublevelCubeCyclesToX k n q z) :
      PlumbingCube V →₀ ZMod 2) = z := by
  rw [sublevelCubeCyclesToX, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  rfl

private theorem sublevelCubeChainComplex_d_sublevelCubeCyclesToX (n : ℤ) (q : ℕ) (l : ℕ)
    (z : P.sublevelCubeCycles k n q) :
    (P.sublevelCubeChainComplex k n).d q l (P.sublevelCubeCyclesToX k n q z) = 0 := by
  by_cases hl : (ComplexShape.down ℕ).Rel q l
  · obtain rfl : l + 1 = q := hl
    refine (P.sublevelCubeChainComplexXEquiv k n l).injective (Subtype.ext ?_)
    rw [coe_sublevelCubeChainComplexXEquiv_d,
      sublevelCubeChainComplexXEquiv_sublevelCubeCyclesToX, map_zero,
      (mem_sublevelCubeCycles.mp z.property).2, ZeroMemClass.coe_zero]
  · rw [(P.sublevelCubeChainComplex k n).shape _ _ hl]
    rfl

/-- The **class of a cycle** of `S_n` in its cubical homology `H_q(S_n; 𝔽₂)`. -/
noncomputable def sublevelCubeCycleClass (n : ℤ) (q : ℕ) :
    P.sublevelCubeCycles k n q →ₗ[ZMod 2] P.sublevelCubeHomology k n q :=
  (P.sublevelCubeChainComplex k n).moduleCatHomologyClass rfl (P.sublevelCubeCyclesToX k n q)
    fun z => P.sublevelCubeChainComplex_d_sublevelCubeCyclesToX k n q _ z

/-- Every class in `H_q(S_n; 𝔽₂)` is the class of a cycle. -/
theorem sublevelCubeCycleClass_surjective (n : ℤ) (q : ℕ) :
    Function.Surjective (P.sublevelCubeCycleClass k n q) := by
  refine HomologicalComplex.moduleCatHomologyClass_surjective _ _ _ _ fun x hx => ?_
  set e := P.sublevelCubeChainComplexXEquiv k n q
  have hc : (e x : PlumbingCube V →₀ ZMod 2) ∈ P.sublevelCubeCycles k n q := by
    refine mem_sublevelCubeCycles.mpr ⟨(e x).property, ?_⟩
    cases q with
    | zero =>
      exact P.cubicalBoundary_eq_zero_of_mem_sublevelCubeDegreeChains_zero k (e x).property
    | succ q =>
      have hx' := (P.sublevelCubeChainComplex k n).d_apply_eq_zero_of_d_next_apply_eq_zero rfl
        hx q
      rw [← coe_sublevelCubeChainComplexXEquiv_d, hx', map_zero, ZeroMemClass.coe_zero]
  exact ⟨⟨_, hc⟩, e.injective (Subtype.ext
    (P.sublevelCubeChainComplexXEquiv_sublevelCubeCyclesToX k n q _))⟩

/-- **Boundaries of a sublevel set.** A cycle of `S_n` of cubical degree `q` has class zero in
`H_q(S_n; 𝔽₂)` exactly when it is the cubical boundary of a chain of `S_n` of cubical degree
`q + 1`. -/
theorem sublevelCubeCycleClass_eq_zero_iff {n : ℤ} {q : ℕ} (z : P.sublevelCubeCycles k n q) :
    P.sublevelCubeCycleClass k n q z = 0 ↔
      ∃ b ∈ P.sublevelCubeDegreeChains k n (q + 1),
        PlumbingCube.cubicalBoundary V b = (z : PlumbingCube V →₀ ZMod 2) := by
  refine (HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ _ _ _
    (ChainComplex.prev ℕ q) z).trans ?_
  set e₁ := P.sublevelCubeChainComplexXEquiv k n (q + 1)
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e₁ y, (e₁ y).property, ?_⟩
    rw [← coe_sublevelCubeChainComplexXEquiv_d, hy,
      sublevelCubeChainComplexXEquiv_sublevelCubeCyclesToX]
  · rintro ⟨b, hb, hbz⟩
    refine ⟨e₁.symm ⟨b, hb⟩, (P.sublevelCubeChainComplexXEquiv k n q).injective (Subtype.ext ?_)⟩
    rw [coe_sublevelCubeChainComplexXEquiv_d, LinearEquiv.apply_symm_apply,
      sublevelCubeChainComplexXEquiv_sublevelCubeCyclesToX, hbz]

/-- **The inclusions on classes of cycles.** The map `H_q(S_n; 𝔽₂) → H_q(S_m; 𝔽₂)` induced by the
inclusion `S_n ⊆ S_m` sends the class of a cycle of `S_n` to its class as a cycle of `S_m`. -/
theorem sublevelCubeHomologyMap_sublevelCubeCycleClass {n m : ℤ} (h : n ≤ m) (q : ℕ)
    (z : P.sublevelCubeCycles k n q) :
    P.sublevelCubeHomologyMap k h q (P.sublevelCubeCycleClass k n q z) =
      P.sublevelCubeCycleClass k m q
        (Submodule.inclusion (P.sublevelCubeCycles_mono k h q) z) := by
  rw [sublevelCubeHomologyMap_def, sublevelCubeCycleClass, sublevelCubeCycleClass]
  refine HomologicalComplex.homologyMap_moduleCatHomologyClass (R := ZMod 2)
    (Z := P.sublevelCubeCycles k n q) (Z' := P.sublevelCubeCycles k m q) _ _ _ _ _ _
    (Submodule.inclusion (P.sublevelCubeCycles_mono k h q)) (fun w => ?_) z
  rw [sublevelCubeInclusion_f]
  refine (P.sublevelCubeChainComplexXEquiv k m q).injective (Subtype.ext ?_)
  rw [sublevelCubeChainComplexXEquiv_sublevelCubeCyclesToX]
  exact (congrArg Subtype.val (Iso.inv_hom_id_apply (eqToIso (P.sublevelCubeChainComplex_X k m q))
    (Submodule.inclusion (P.sublevelCubeDegreeChains_mono k h q)
      (P.sublevelCubeChainComplexXEquiv k n q (P.sublevelCubeCyclesToX k n q w))))).trans
    (P.sublevelCubeChainComplexXEquiv_sublevelCubeCyclesToX k n q w)

/-! ### The `𝔽₂[U]`-module `⨁ₙ H_q(S_n; 𝔽₂)` -/

/-- The inclusions `S_n ⊆ S_{n + 1}` on the direct sum `⨁ₙ H_q(S_n; 𝔽₂)` of the cubical homology
groups of the sublevel sets: the map sending the summand `n` to the summand `n + 1` by the map
induced by the inclusion. `U` acts on lattice homology by this map
(`TauCeti.PlumbingGraph.latticeChainHomologyEquiv`). -/
noncomputable def sublevelCubeHomologyShift (q : ℕ) :
    (⨁ n : ℤ, P.sublevelCubeHomology k n q) →ₗ[ZMod 2] ⨁ n : ℤ, P.sublevelCubeHomology k n q :=
  DirectSum.toModule (ZMod 2) ℤ _ fun n =>
    (DirectSum.lof (ZMod 2) ℤ (fun n => P.sublevelCubeHomology k n q) (n + 1)).comp
      (P.sublevelCubeHomologyMap k (Int.le_add_one le_rfl) q).hom

/-- The shift sends a class `x` of `S_n`, placed in summand `n`, to its image in `H_q(S_{n + 1})`,
placed in summand `n + 1`. -/
@[simp]
theorem sublevelCubeHomologyShift_lof (q : ℕ) (n : ℤ) (x : P.sublevelCubeHomology k n q) :
    P.sublevelCubeHomologyShift k q
        (DirectSum.lof (ZMod 2) ℤ (fun n => P.sublevelCubeHomology k n q) n x) =
      DirectSum.lof (ZMod 2) ℤ (fun n => P.sublevelCubeHomology k n q) (n + 1)
        (P.sublevelCubeHomologyMap k (Int.le_add_one le_rfl) q x) :=
  DirectSum.toModule_lof _ _ _

/-! ### Cycles of the lattice complex -/

/-- The cycles of the lattice complex in cubical degree `q`: the chains over `𝔽₂[U]` on the
`q`-dimensional cubes whose lattice differential vanishes. -/
noncomputable def latticeChainCycles (q : ℕ) : Submodule PlumbingCoefficient (PlumbingChain V) :=
  PlumbingChain.degreePart V q ⊓ LinearMap.ker (P.latticeDifferential k)

variable {P k} in
/-- A chain is a cycle of the lattice complex in cubical degree `q` exactly when it has cubical
degree `q` and vanishing lattice differential. -/
@[simp]
theorem mem_latticeChainCycles {q : ℕ} {c : PlumbingChain V} :
    c ∈ P.latticeChainCycles k q ↔
      c ∈ PlumbingChain.degreePart V q ∧ P.latticeDifferential k c = 0 :=
  Iff.rfl

/-- The identification of the degree-`q` term of the lattice chain complex with the chains of
cubical degree `q`. -/
private noncomputable def latticeChainComplexXEquiv (q : ℕ) :
    (P.latticeChainComplex k).X q ≃ₗ[PlumbingCoefficient] PlumbingChain.degreePart V q :=
  (eqToIso (P.latticeChainComplex_X k q)).toLinearEquiv

-- Through the identifications of the terms, the differential is the lattice differential.
private theorem coe_latticeChainComplexXEquiv_d (q : ℕ) (x : (P.latticeChainComplex k).X (q + 1)) :
    (P.latticeChainComplexXEquiv k q ((P.latticeChainComplex k).d (q + 1) q x) :
        PlumbingChain V) =
      P.latticeDifferential k (P.latticeChainComplexXEquiv k (q + 1) x) := by
  rw [latticeChainComplex_d]
  exact (congrArg Subtype.val (Iso.inv_hom_id_apply (eqToIso (P.latticeChainComplex_X k q))
    (P.latticeDifferentialDegree k q (P.latticeChainComplexXEquiv k (q + 1) x)))).trans
    (P.latticeDifferentialDegree_apply k q _)

/-- A cycle of the lattice complex as an element of the degree-`q` term of the lattice chain
complex. -/
private noncomputable def latticeChainCyclesToX (q : ℕ) :
    P.latticeChainCycles k q →ₗ[PlumbingCoefficient] (P.latticeChainComplex k).X q :=
  (P.latticeChainComplexXEquiv k q).symm.toLinearMap ∘ₗ Submodule.inclusion inf_le_left

private theorem latticeChainComplexXEquiv_latticeChainCyclesToX (q : ℕ)
    (z : P.latticeChainCycles k q) :
    (P.latticeChainComplexXEquiv k q (P.latticeChainCyclesToX k q z) : PlumbingChain V) = z := by
  rw [latticeChainCyclesToX, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  rfl

private theorem latticeChainComplex_d_latticeChainCyclesToX (q : ℕ) (l : ℕ)
    (z : P.latticeChainCycles k q) :
    (P.latticeChainComplex k).d q l (P.latticeChainCyclesToX k q z) = 0 := by
  by_cases hl : (ComplexShape.down ℕ).Rel q l
  · obtain rfl : l + 1 = q := hl
    refine (P.latticeChainComplexXEquiv k l).injective (Subtype.ext ?_)
    rw [coe_latticeChainComplexXEquiv_d, latticeChainComplexXEquiv_latticeChainCyclesToX,
      map_zero, (mem_latticeChainCycles.mp z.property).2, ZeroMemClass.coe_zero]
  · rw [(P.latticeChainComplex k).shape _ _ hl]
    rfl

/-- The **class of a cycle** of the lattice complex in lattice homology. -/
noncomputable def latticeChainCycleClass (q : ℕ) :
    P.latticeChainCycles k q →ₗ[PlumbingCoefficient] P.latticeChainHomology k q :=
  (eqToIso (P.latticeChainHomology_def k q)).symm.toLinearEquiv.toLinearMap ∘ₗ
    (P.latticeChainComplex k).moduleCatHomologyClass rfl (P.latticeChainCyclesToX k q)
      fun z => P.latticeChainComplex_d_latticeChainCyclesToX k q _ z

/-- Every class in lattice homology is the class of a cycle. -/
theorem latticeChainCycleClass_surjective (q : ℕ) :
    Function.Surjective (P.latticeChainCycleClass k q) := by
  refine (LinearEquiv.surjective _).comp
    (HomologicalComplex.moduleCatHomologyClass_surjective _ _ _ _ fun x hx => ?_)
  set e := P.latticeChainComplexXEquiv k q
  have hc : (e x : PlumbingChain V) ∈ P.latticeChainCycles k q := by
    refine mem_latticeChainCycles.mpr ⟨(e x).property, ?_⟩
    cases q with
    | zero =>
      refine P.latticeDifferential_eq_zero_of_forall_directions_eq_empty k fun C hC => ?_
      exact Finset.card_eq_zero.mp ((PlumbingChain.mem_degreePart V 0 _).mp (e x).property C hC)
    | succ q =>
      have hx' := (P.latticeChainComplex k).d_apply_eq_zero_of_d_next_apply_eq_zero rfl hx q
      rw [← coe_latticeChainComplexXEquiv_d, hx', map_zero, ZeroMemClass.coe_zero]
  exact ⟨⟨_, hc⟩, e.injective (Subtype.ext
    (P.latticeChainComplexXEquiv_latticeChainCyclesToX k q _))⟩

/-- **Boundaries of the lattice complex.** A cycle of the lattice complex of cubical degree `q`
has class zero in lattice homology exactly when it is the lattice differential of a chain of
cubical degree `q + 1`. -/
theorem latticeChainCycleClass_eq_zero_iff {q : ℕ} (z : P.latticeChainCycles k q) :
    P.latticeChainCycleClass k q z = 0 ↔
      ∃ b ∈ PlumbingChain.degreePart V (q + 1),
        P.latticeDifferential k b = (z : PlumbingChain V) := by
  rw [latticeChainCycleClass, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.map_eq_zero_iff]
  refine (HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ _ _ _
    (ChainComplex.prev ℕ q) z).trans ?_
  set e₁ := P.latticeChainComplexXEquiv k (q + 1)
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e₁ y, (e₁ y).property, ?_⟩
    rw [← coe_latticeChainComplexXEquiv_d, hy, latticeChainComplexXEquiv_latticeChainCyclesToX]
  · rintro ⟨b, hb, hbz⟩
    refine ⟨e₁.symm ⟨b, hb⟩, (P.latticeChainComplexXEquiv k q).injective (Subtype.ext ?_)⟩
    rw [coe_latticeChainComplexXEquiv_d, LinearEquiv.apply_symm_apply,
      latticeChainComplexXEquiv_latticeChainCyclesToX, hbz]

/-! ### The weight decomposition of the cycles -/

/-- The weight-`n` embedding `c ↦ U ^ (n - w(c)) c` sends cycles of `S_n` to cycles of the lattice
complex of the same cubical degree. -/
theorem characteristicWeightEmbedding_mem_latticeChainCycles {n : ℤ} {q : ℕ}
    {c : PlumbingCube V →₀ ZMod 2} (hc : c ∈ P.sublevelCubeCycles k n q) :
    P.characteristicWeightEmbedding k n c ∈ P.latticeChainCycles k q := by
  refine ⟨P.characteristicWeightEmbedding_mem_degreePart k hc.1, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, P.latticeDifferential_characteristicWeightEmbedding k
    (P.sublevelCubeCycles_le_sublevelCubeChains k n q hc), (mem_sublevelCubeCycles.mp hc).2,
    map_zero]

/-- The weight-`n` projection of a cycle of the lattice complex is a cycle of `S_n` of the same
cubical degree. -/
theorem characteristicWeightProjection_mem_sublevelCubeCycles (n : ℤ) {q : ℕ}
    {c : PlumbingChain V} (hc : c ∈ P.latticeChainCycles k q) :
    P.characteristicWeightProjection k n c ∈ P.sublevelCubeCycles k n q :=
  ⟨P.characteristicWeightProjection_mem_sublevelCubeDegreeChains k n hc.1,
    (P.latticeDifferential_apply_eq_zero_iff k c).mp hc.2 n⟩

/-- The sum of the weight embeddings of a family of cycles of the sublevel sets. -/
private noncomputable def sublevelCubeCyclesSum (q : ℕ) :
    (⨁ n : ℤ, P.sublevelCubeCycles k n q) →ₗ[ZMod 2] PlumbingChain V :=
  (P.characteristicWeightDecomposition k).toLinearMap ∘ₗ
    DirectSum.lmap fun n => Submodule.inclusion (P.sublevelCubeCycles_le_sublevelCubeChains k n q)

private theorem sublevelCubeCyclesSum_lof (q : ℕ) (n : ℤ) (c : P.sublevelCubeCycles k n q) :
    P.sublevelCubeCyclesSum k q
        (DirectSum.lof (ZMod 2) ℤ (fun n => P.sublevelCubeCycles k n q) n c) =
      P.characteristicWeightEmbedding k n c := by
  simp [sublevelCubeCyclesSum, DirectSum.lmap_lof]

private theorem characteristicWeightProjection_sublevelCubeCyclesSum (q : ℕ) (m : ℤ)
    (x : ⨁ n : ℤ, P.sublevelCubeCycles k n q) :
    P.characteristicWeightProjection k m (P.sublevelCubeCyclesSum k q x) = x m := by
  simp [sublevelCubeCyclesSum, DirectSum.lmap_apply]

private theorem sublevelCubeCyclesSum_mem (q : ℕ) (x : ⨁ n : ℤ, P.sublevelCubeCycles k n q) :
    P.sublevelCubeCyclesSum k q x ∈ P.latticeChainCycles k q := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n c =>
    rw [← DirectSum.lof_eq_of (ZMod 2), sublevelCubeCyclesSum_lof]
    exact P.characteristicWeightEmbedding_mem_latticeChainCycles k c.property
  | add x y hx hy => simpa using add_mem hx hy

/-- The sum of the weight embeddings of a family of cycles of the sublevel sets, as a cycle of the
lattice complex. -/
private noncomputable def sublevelCubeCyclesToLatticeChainCycles (q : ℕ) :
    (⨁ n : ℤ, P.sublevelCubeCycles k n q) →ₗ[ZMod 2] P.latticeChainCycles k q where
  toFun x := ⟨P.sublevelCubeCyclesSum k q x, P.sublevelCubeCyclesSum_mem k q x⟩
  map_add' x y := Subtype.ext (map_add _ x y)
  map_smul' a x := Subtype.ext (map_smul _ a x)

private theorem coe_sublevelCubeCyclesToLatticeChainCycles (q : ℕ)
    (x : ⨁ n : ℤ, P.sublevelCubeCycles k n q) :
    (P.sublevelCubeCyclesToLatticeChainCycles k q x : PlumbingChain V) =
      P.sublevelCubeCyclesSum k q x :=
  (rfl)

private theorem sublevelCubeCyclesToLatticeChainCycles_bijective (q : ℕ) :
    Function.Bijective (P.sublevelCubeCyclesToLatticeChainCycles k q) := by
  refine ⟨fun x y hxy => DFinsupp.ext fun m => Subtype.ext ?_, fun z => ?_⟩
  · have h := congrArg (fun z : P.latticeChainCycles k q =>
      P.characteristicWeightProjection k m (z : PlumbingChain V)) hxy
    simpa [coe_sublevelCubeCyclesToLatticeChainCycles,
      P.characteristicWeightProjection_sublevelCubeCyclesSum k q] using h
  classical
  set x := (P.characteristicWeightDecomposition k).symm z
  have hx (n : ℤ) : (x n : PlumbingCube V →₀ ZMod 2) ∈ P.sublevelCubeCycles k n q := by
    rw [coe_characteristicWeightDecomposition_symm_apply]
    exact P.characteristicWeightProjection_mem_sublevelCubeCycles k n z.property
  refine ⟨∑ n ∈ x.support, DirectSum.lof (ZMod 2) ℤ (fun n => P.sublevelCubeCycles k n q) n
    ⟨x n, hx n⟩, Subtype.ext ?_⟩
  have hz : (z : PlumbingChain V) = P.characteristicWeightDecomposition k x := by simp [x]
  rw [coe_sublevelCubeCyclesToLatticeChainCycles, map_sum, hz]
  conv_rhs => rw [← DirectSum.sum_support_of x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sublevelCubeCyclesSum_lof, ← DirectSum.lof_eq_of (ZMod 2),
    characteristicWeightDecomposition_lof]

/-- **The weight decomposition of the cycles.** Over `𝔽₂`, the cycles of the lattice complex of
cubical degree `q` are the direct sum over `n` of the cycles of the sublevel sets `S_n` of cubical
degree `q`, a cycle of `S_n` sitting in weight `n` by the weight-`n` embedding
`c ↦ U ^ (n - w(c)) c`. The inverse sends a cycle to its weight projections
(`TauCeti.PlumbingGraph.coe_sublevelCubeCyclesDecomposition_symm_apply`). -/
noncomputable def sublevelCubeCyclesDecomposition (q : ℕ) :
    (⨁ n : ℤ, P.sublevelCubeCycles k n q) ≃ₗ[ZMod 2] P.latticeChainCycles k q :=
  LinearEquiv.ofBijective _ (P.sublevelCubeCyclesToLatticeChainCycles_bijective k q)

/-- The decomposition sends a cycle `c` of `S_n`, placed in summand `n`, to its weight-`n`
embedding. -/
@[simp]
theorem coe_sublevelCubeCyclesDecomposition_lof (q : ℕ) (n : ℤ) (c : P.sublevelCubeCycles k n q) :
    (P.sublevelCubeCyclesDecomposition k q
        (DirectSum.lof (ZMod 2) ℤ (fun n => P.sublevelCubeCycles k n q) n c) : PlumbingChain V) =
      P.characteristicWeightEmbedding k n c :=
  P.sublevelCubeCyclesSum_lof k q n c

/-- The inverse of the decomposition of the cycles consists of the weight projections. -/
@[simp]
theorem coe_sublevelCubeCyclesDecomposition_symm_apply (q : ℕ) (z : P.latticeChainCycles k q)
    (n : ℤ) :
    ((P.sublevelCubeCyclesDecomposition k q).symm z n : PlumbingCube V →₀ ZMod 2) =
      P.characteristicWeightProjection k n z := by
  conv_rhs => rw [← (P.sublevelCubeCyclesDecomposition k q).apply_symm_apply z]
  exact (P.characteristicWeightProjection_sublevelCubeCyclesSum k q n _).symm

/-! ### Lattice homology as the homology of the sublevel sets -/

/-- The inclusions `S_n ⊆ S_{n + 1}` on the direct sum of the cycles of the sublevel sets. -/
private noncomputable def sublevelCubeCyclesShift (q : ℕ) :
    (⨁ n : ℤ, P.sublevelCubeCycles k n q) →ₗ[ZMod 2] ⨁ n : ℤ, P.sublevelCubeCycles k n q :=
  DirectSum.toModule (ZMod 2) ℤ _ fun n =>
    (DirectSum.lof (ZMod 2) ℤ (fun n => P.sublevelCubeCycles k n q) (n + 1)).comp
      (Submodule.inclusion (P.sublevelCubeCycles_mono k (Int.le_add_one le_rfl) q))

-- `U` acts on the decomposition of the cycles by the inclusions `S_n ⊆ S_{n + 1}`.
private theorem X_smul_sublevelCubeCyclesDecomposition (q : ℕ)
    (x : ⨁ n : ℤ, P.sublevelCubeCycles k n q) :
    (X : PlumbingCoefficient) • P.sublevelCubeCyclesDecomposition k q x =
      P.sublevelCubeCyclesDecomposition k q (P.sublevelCubeCyclesShift k q x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n c =>
    refine Subtype.ext ?_
    rw [Submodule.coe_smul, ← DirectSum.lof_eq_of (ZMod 2), sublevelCubeCyclesShift,
      DirectSum.toModule_lof, LinearMap.comp_apply, coe_sublevelCubeCyclesDecomposition_lof,
      coe_sublevelCubeCyclesDecomposition_lof, Submodule.coe_inclusion,
      P.X_smul_characteristicWeightEmbedding k
        (P.sublevelCubeCycles_le_sublevelCubeChains k n q c.property)]
  | add x y hx hy => rw [map_add, smul_add, hx, hy, map_add, map_add]

-- The classes of the cycles commute with the inclusions `S_n ⊆ S_{n + 1}`.
private theorem lmap_sublevelCubeCycleClass_sublevelCubeCyclesShift (q : ℕ)
    (x : ⨁ n : ℤ, P.sublevelCubeCycles k n q) :
    DirectSum.lmap (fun n => P.sublevelCubeCycleClass k n q) (P.sublevelCubeCyclesShift k q x) =
      P.sublevelCubeHomologyShift k q
        (DirectSum.lmap (fun n => P.sublevelCubeCycleClass k n q) x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n c =>
    rw [← DirectSum.lof_eq_of (ZMod 2), sublevelCubeCyclesShift, DirectSum.toModule_lof,
      LinearMap.comp_apply, DirectSum.lmap_lof, DirectSum.lmap_lof, sublevelCubeHomologyShift_lof,
      sublevelCubeHomologyMap_sublevelCubeCycleClass]
  | add x y hx hy => simp [hx, hy]

/-- The family of the classes in the `H_q(S_n; 𝔽₂)` of the weight projections of a cycle of the
lattice complex. -/
private noncomputable def latticeChainCyclesToSublevelHomology (q : ℕ) :
    P.latticeChainCycles k q →ₗ[ZMod 2] ⨁ n : ℤ, P.sublevelCubeHomology k n q :=
  DirectSum.lmap (fun n => P.sublevelCubeCycleClass k n q) ∘ₗ
    (P.sublevelCubeCyclesDecomposition k q).symm.toLinearMap

private theorem latticeChainCyclesToSublevelHomology_X_smul (q : ℕ)
    (z : P.latticeChainCycles k q) :
    P.latticeChainCyclesToSublevelHomology k q ((X : PlumbingCoefficient) • z) =
      P.sublevelCubeHomologyShift k q (P.latticeChainCyclesToSublevelHomology k q z) := by
  obtain ⟨x, rfl⟩ := (P.sublevelCubeCyclesDecomposition k q).surjective z
  rw [X_smul_sublevelCubeCyclesDecomposition, latticeChainCyclesToSublevelHomology,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    lmap_sublevelCubeCycleClass_sublevelCubeCyclesShift]

/-- The `𝔽₂[U]`-linear map sending a cycle of the lattice complex to the family of the classes of
its weight projections in `⨁ₙ H_q(S_n; 𝔽₂)`. -/
private noncomputable def latticeChainCyclesToAEval (q : ℕ) :
    P.latticeChainCycles k q →ₗ[PlumbingCoefficient]
      Module.AEval' (P.sublevelCubeHomologyShift k q) where
  toFun z := Module.AEval'.of _ (P.latticeChainCyclesToSublevelHomology k q z)
  map_add' z w := by rw [map_add, map_add]
  map_smul' p z := by
    rw [RingHom.id_apply]
    induction p using Polynomial.induction_on generalizing z with
    | C a =>
      rw [Module.AEval.C_smul, ← map_smul, ← map_smul, C_eq_algebraMap, algebraMap_smul]
    | add p q hp hq => rw [add_smul, map_add, map_add, hp, hq, add_smul]
    | monomial i a h =>
      rw [pow_succ, ← mul_assoc, mul_smul (C a * X ^ i) X, mul_smul (C a * X ^ i) X, h,
        Module.AEval'.X_smul_of, latticeChainCyclesToSublevelHomology_X_smul]

private theorem latticeChainCyclesToAEval_apply (q : ℕ) (z : P.latticeChainCycles k q) :
    P.latticeChainCyclesToAEval k q z = Module.AEval'.of _
      (DirectSum.lmap (fun n => P.sublevelCubeCycleClass k n q)
        ((P.sublevelCubeCyclesDecomposition k q).symm z)) :=
  (rfl)

private theorem latticeChainCyclesToSublevelHomology_eq_zero_iff (q : ℕ)
    (z : P.latticeChainCycles k q) :
    P.latticeChainCyclesToSublevelHomology k q z = 0 ↔ P.latticeChainCycleClass k q z = 0 := by
  rw [latticeChainCycleClass_eq_zero_iff, exists_latticeDifferential_eq_iff,
    latticeChainCyclesToSublevelHomology, LinearMap.comp_apply, DirectSum.ext_iff]
  simp only [LinearEquiv.coe_toLinearMap, DirectSum.lmap_apply, DirectSum.zero_apply,
    sublevelCubeCycleClass_eq_zero_iff, coe_sublevelCubeCyclesDecomposition_symm_apply]

-- Cycles with the same class in lattice homology have the same classes of weight projections.
private theorem latticeChainCyclesToSublevelHomology_eq_iff (q : ℕ)
    (z w : P.latticeChainCycles k q) :
    P.latticeChainCyclesToSublevelHomology k q z = P.latticeChainCyclesToSublevelHomology k q w ↔
      P.latticeChainCycleClass k q z = P.latticeChainCycleClass k q w := by
  rw [← sub_eq_zero, ← map_sub, latticeChainCyclesToSublevelHomology_eq_zero_iff, map_sub,
    sub_eq_zero]

-- Cycles with the same class in lattice homology have the same image in `⨁ₙ H_q(S_n; 𝔽₂)`.
private theorem latticeChainCyclesToAEval_eq_of_latticeChainCycleClass_eq (q : ℕ)
    {z w : P.latticeChainCycles k q}
    (h : P.latticeChainCycleClass k q z = P.latticeChainCycleClass k q w) :
    P.latticeChainCyclesToAEval k q z = P.latticeChainCyclesToAEval k q w :=
  congrArg (Module.AEval'.of (P.sublevelCubeHomologyShift k q))
    ((P.latticeChainCyclesToSublevelHomology_eq_iff k q z w).mpr h)

/-- The map from lattice homology to `⨁ₙ H_q(S_n; 𝔽₂)` sending the class of a cycle to the family
of the classes of its weight projections. -/
private noncomputable def latticeChainHomologyToAEval (q : ℕ) :
    P.latticeChainHomology k q →ₗ[PlumbingCoefficient]
      Module.AEval' (P.sublevelCubeHomologyShift k q) where
  toFun x := P.latticeChainCyclesToAEval k q
    (Function.surjInv (P.latticeChainCycleClass_surjective k q) x)
  map_add' x y := by
    rw [← map_add]
    refine P.latticeChainCyclesToAEval_eq_of_latticeChainCycleClass_eq k q ?_
    simp only [map_add, Function.surjInv_eq (P.latticeChainCycleClass_surjective k q)]
  map_smul' p x := by
    rw [RingHom.id_apply, ← map_smul]
    refine P.latticeChainCyclesToAEval_eq_of_latticeChainCycleClass_eq k q ?_
    simp only [map_smul, Function.surjInv_eq (P.latticeChainCycleClass_surjective k q)]

private theorem latticeChainHomologyToAEval_latticeChainCycleClass (q : ℕ)
    (z : P.latticeChainCycles k q) :
    P.latticeChainHomologyToAEval k q (P.latticeChainCycleClass k q z) =
      P.latticeChainCyclesToAEval k q z :=
  P.latticeChainCyclesToAEval_eq_of_latticeChainCycleClass_eq k q
    (Function.surjInv_eq (P.latticeChainCycleClass_surjective k q) _)

private theorem latticeChainHomologyToAEval_bijective (q : ℕ) :
    Function.Bijective (P.latticeChainHomologyToAEval k q) := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := P.latticeChainCycleClass_surjective k q x
    obtain ⟨w, rfl⟩ := P.latticeChainCycleClass_surjective k q y
    rw [latticeChainHomologyToAEval_latticeChainCycleClass,
      latticeChainHomologyToAEval_latticeChainCycleClass] at hxy
    exact (P.latticeChainCyclesToSublevelHomology_eq_iff k q z w).mp
      ((Module.AEval'.of (P.sublevelCubeHomologyShift k q)).injective hxy)
  · obtain ⟨x, hx⟩ := (DirectSum.lmap_surjective _).mpr
      (fun n => P.sublevelCubeCycleClass_surjective k n q) ((Module.AEval'.of _).symm y)
    refine ⟨P.latticeChainCycleClass k q (P.sublevelCubeCyclesDecomposition k q x), ?_⟩
    rw [latticeChainHomologyToAEval_latticeChainCycleClass, latticeChainCyclesToAEval_apply,
      LinearEquiv.symm_apply_apply, hx, LinearEquiv.apply_symm_apply]

/-- **Lattice homology is the homology of the sublevel sets.** In cubical degree `q`, the lattice
homology of `P` and `k` is isomorphic as an `𝔽₂[U]`-module to the direct sum over `n : ℤ` of the
cubical homology groups `H_q(S_n; 𝔽₂)` of the sublevel sets, on which `U` acts by the maps
induced by the inclusions `S_n ⊆ S_{n + 1}` (`TauCeti.PlumbingGraph.sublevelCubeHomologyShift`,
through `Module.AEval'.X_smul_of`). The class of a cycle goes to the family of the classes of its
weight projections (`TauCeti.PlumbingGraph.latticeChainHomologyEquiv_latticeChainCycleClass`). -/
noncomputable def latticeChainHomologyEquiv (q : ℕ) :
    P.latticeChainHomology k q ≃ₗ[PlumbingCoefficient]
      Module.AEval' (P.sublevelCubeHomologyShift k q) :=
  LinearEquiv.ofBijective _ (P.latticeChainHomologyToAEval_bijective k q)

/-- The isomorphism `TauCeti.PlumbingGraph.latticeChainHomologyEquiv` sends the class of a cycle of
the lattice complex to the family of the classes of its weight projections, the cycles of the
sublevel sets given by the decomposition of the cycles
(`TauCeti.PlumbingGraph.coe_sublevelCubeCyclesDecomposition_symm_apply`). -/
theorem latticeChainHomologyEquiv_latticeChainCycleClass (q : ℕ) (z : P.latticeChainCycles k q) :
    P.latticeChainHomologyEquiv k q (P.latticeChainCycleClass k q z) =
      Module.AEval'.of _ (DirectSum.lmap (fun n => P.sublevelCubeCycleClass k n q)
        ((P.sublevelCubeCyclesDecomposition k q).symm z)) :=
  (P.latticeChainHomologyToAEval_latticeChainCycleClass k q z).trans
    (P.latticeChainCyclesToAEval_apply k q z)

/-- **The isomorphism on a single weight.** The isomorphism
`TauCeti.PlumbingGraph.latticeChainHomologyEquiv` sends the class of the weight-`n` embedding
`U ^ (n - w(c)) c` of a cycle `c` of `S_n` to the class of `c` in `H_q(S_n; 𝔽₂)`, placed in
summand `n`. -/
theorem latticeChainHomologyEquiv_latticeChainCycleClass_embedding {n : ℤ} {q : ℕ}
    (c : P.sublevelCubeCycles k n q) :
    P.latticeChainHomologyEquiv k q (P.latticeChainCycleClass k q
        ⟨P.characteristicWeightEmbedding k n c,
          P.characteristicWeightEmbedding_mem_latticeChainCycles k c.property⟩) =
      Module.AEval'.of _ (DirectSum.lof (ZMod 2) ℤ (fun n => P.sublevelCubeHomology k n q) n
        (P.sublevelCubeCycleClass k n q c)) := by
  rw [latticeChainHomologyEquiv_latticeChainCycleClass]
  congr 1
  have h : (⟨P.characteristicWeightEmbedding k n c,
      P.characteristicWeightEmbedding_mem_latticeChainCycles k c.property⟩ :
        P.latticeChainCycles k q) =
      P.sublevelCubeCyclesDecomposition k q
        (DirectSum.lof (ZMod 2) ℤ (fun n => P.sublevelCubeCycles k n q) n c) :=
    Subtype.ext (P.coe_sublevelCubeCyclesDecomposition_lof k q n c).symm
  rw [h, LinearEquiv.symm_apply_apply, DirectSum.lmap_lof]

end PlumbingGraph

end TauCeti
