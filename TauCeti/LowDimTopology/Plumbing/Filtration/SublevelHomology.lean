/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Shift
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Polynomial.Module.AEval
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
class map `TauCeti.PlumbingGraph.latticeChainCycleClass`. Both are instances of
`HomologicalComplex.moduleCatHomologyClassOfSubmodule`, for complexes whose terms are submodules
of one module and whose differential is an endomorphism of it. Each class map is onto, and a cycle
has class zero exactly when it is the boundary of a chain of cubical degree `q + 1`. The weight
decomposition restricts to an isomorphism of `𝔽₂`-vector spaces between the direct sum of the
cycles of the `S_n` and the cycles of the lattice complex
(`TauCeti.PlumbingGraph.sublevelCubeCyclesDecomposition`), on which `U` acts by the inclusions
`S_n ⊆ S_{n + 1}` (`TauCeti.PlumbingGraph.X_smul_sublevelCubeCyclesDecomposition`).

**The isomorphism.** Sending a lattice cycle to the family of the classes of its weight
projections is `𝔽₂[U]`-linear, onto, and kills exactly the boundaries; this is the content of
the descriptions of the cycles and boundaries of the lattice complex weight by weight
(`TauCeti.PlumbingGraph.latticeDifferential_apply_eq_zero_iff`,
`TauCeti.PlumbingGraph.exists_latticeDifferential_eq_iff`). Through
`HomologicalComplex.homologyLinearEquivOfSubmodule` it induces the isomorphism of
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
* `TauCeti.PlumbingGraph.sublevelCubeCyclesShift`: the inclusions `S_n ⊆ S_{n + 1}` on the direct
  sum of the cycles of the sublevel sets.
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

/-- The identification of the degree-`q` term of the cubical chain complex of `S_n` with the
chains of `S_n` of cubical degree `q`. -/
private noncomputable def sublevelCubeChainComplexXEquiv (n : ℤ) (q : ℕ) :
    (P.sublevelCubeChainComplex k n).X q ≃ₗ[ZMod 2] P.sublevelCubeDegreeChains k n q :=
  (eqToIso (P.sublevelCubeChainComplex_X k n q)).toLinearEquiv

-- The identification of the terms is the transport `eqToHom` out of the complex.
private theorem sublevelCubeChainComplexXEquiv_apply (n : ℤ) (q : ℕ)
    (x : (P.sublevelCubeChainComplex k n).X q) :
    P.sublevelCubeChainComplexXEquiv k n q x = eqToHom (P.sublevelCubeChainComplex_X k n q) x := by
  rw [sublevelCubeChainComplexXEquiv, Iso.toLinearEquiv_apply, eqToIso.hom]

-- The identification of the terms undoes the transport of a chain back into the complex.
private theorem sublevelCubeChainComplexXEquiv_eqToHom (n : ℤ) (q : ℕ)
    (y : P.sublevelCubeDegreeChains k n q) :
    P.sublevelCubeChainComplexXEquiv k n q (eqToHom (P.sublevelCubeChainComplex_X k n q).symm y) =
      y :=
  Iso.inv_hom_id_apply (eqToIso (P.sublevelCubeChainComplex_X k n q)) y

-- Through the identifications of the terms, the differential is the cubical boundary.
private theorem coe_sublevelCubeChainComplexXEquiv_d (n : ℤ) (q : ℕ)
    (x : (P.sublevelCubeChainComplex k n).X (q + 1)) :
    (P.sublevelCubeChainComplexXEquiv k n q ((P.sublevelCubeChainComplex k n).d (q + 1) q x) :
        PlumbingCube V →₀ ZMod 2) =
      PlumbingCube.cubicalBoundary V (P.sublevelCubeChainComplexXEquiv k n (q + 1) x) := by
  rw [sublevelCubeChainComplex_d, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    sublevelCubeChainComplexXEquiv_eqToHom, ModuleCat.ofHom_apply,
    coe_sublevelCubeBoundaryDegree_apply, sublevelCubeChainComplexXEquiv_apply]

/-- The **class of a cycle** of `S_n` in its cubical homology `H_q(S_n; 𝔽₂)`. -/
noncomputable def sublevelCubeCycleClass (n : ℤ) (q : ℕ) :
    P.sublevelCubeCycles k n q →ₗ[ZMod 2] P.sublevelCubeHomology k n q :=
  (P.sublevelCubeChainComplex k n).moduleCatHomologyClassOfSubmodule
    (P.sublevelCubeChainComplexXEquiv k n) (PlumbingCube.cubicalBoundary V)
    (P.coe_sublevelCubeChainComplexXEquiv_d k n) q

/-- Every class in `H_q(S_n; 𝔽₂)` is the class of a cycle. -/
theorem sublevelCubeCycleClass_surjective (n : ℤ) (q : ℕ) :
    Function.Surjective (P.sublevelCubeCycleClass k n q) :=
  HomologicalComplex.moduleCatHomologyClassOfSubmodule_surjective _ _ _ _
    (fun _ hc => PlumbingCube.cubicalBoundary_eq_zero_of_forall_directions_eq_empty fun C hC =>
      Finset.card_eq_zero.mp (mem_sublevelCubeDegreeChains.mp hc C hC).2) q

/-- **Boundaries of a sublevel set.** A cycle of `S_n` of cubical degree `q` has class zero in
`H_q(S_n; 𝔽₂)` exactly when it is the cubical boundary of a chain of `S_n` of cubical degree
`q + 1`. -/
theorem sublevelCubeCycleClass_eq_zero_iff {n : ℤ} {q : ℕ} (z : P.sublevelCubeCycles k n q) :
    P.sublevelCubeCycleClass k n q z = 0 ↔
      ∃ b ∈ P.sublevelCubeDegreeChains k n (q + 1),
        PlumbingCube.cubicalBoundary V b = (z : PlumbingCube V →₀ ZMod 2) :=
  HomologicalComplex.moduleCatHomologyClassOfSubmodule_eq_zero_iff _ _ _ _ z

/-- **The inclusions on classes of cycles.** The map `H_q(S_n; 𝔽₂) → H_q(S_m; 𝔽₂)` induced by the
inclusion `S_n ⊆ S_m` sends the class of a cycle of `S_n` to its class as a cycle of `S_m`. -/
theorem sublevelCubeHomologyMap_sublevelCubeCycleClass {n m : ℤ} (h : n ≤ m) (q : ℕ)
    (z : P.sublevelCubeCycles k n q) :
    P.sublevelCubeHomologyMap k h q (P.sublevelCubeCycleClass k n q z) =
      P.sublevelCubeCycleClass k m q
        (Submodule.inclusion (P.sublevelCubeCycles_mono k h q) z) := by
  rw [sublevelCubeHomologyMap_def, sublevelCubeCycleClass, sublevelCubeCycleClass,
    HomologicalComplex.moduleCatHomologyClassOfSubmodule_eq_moduleCatHomologyClass,
    HomologicalComplex.moduleCatHomologyClassOfSubmodule_eq_moduleCatHomologyClass]
  refine HomologicalComplex.homologyMap_moduleCatHomologyClass (R := ZMod 2)
    (Z := P.sublevelCubeCycles k n q) (Z' := P.sublevelCubeCycles k m q) _ _ _ _ _ _
    (Submodule.inclusion (P.sublevelCubeCycles_mono k h q)) (fun w => ?_) z
  -- The class maps transport a cycle by `(e n q).symm ∘ₗ Submodule.inclusion inf_le_left`, whose
  -- domain is the meet `sublevelCubeDegreeChains k n q ⊓ ker ∂`, while `w` lies in
  -- `sublevelCubeCycles k n q`. The two types agree only after unfolding `sublevelCubeCycles`, so
  -- `rw [LinearMap.comp_apply]` and `simp` cannot apply the composites to `w`; `change` does.
  set e := P.sublevelCubeChainComplexXEquiv k
  have hc (n : ℤ) : P.sublevelCubeCycles k n q ≤ P.sublevelCubeDegreeChains k n q := inf_le_left
  refine (e m q).injective (Subtype.ext ?_)
  change (e m q ((P.sublevelCubeInclusion k h).f q ((e n q).symm (Submodule.inclusion (hc n) w))) :
      PlumbingCube V →₀ ZMod 2) =
    e m q ((e m q).symm (Submodule.inclusion (hc m)
      (Submodule.inclusion (P.sublevelCubeCycles_mono k h q) w)))
  rw [LinearEquiv.apply_symm_apply, sublevelCubeInclusion_f, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, sublevelCubeChainComplexXEquiv_eqToHom, ModuleCat.ofHom_apply,
    ← sublevelCubeChainComplexXEquiv_apply, LinearEquiv.apply_symm_apply]
  simp only [Submodule.coe_inclusion]

/-! ### The `𝔽₂[U]`-module `⨁ₙ H_q(S_n; 𝔽₂)` -/

/-- The inclusions `S_n ⊆ S_{n + 1}` on the direct sum `⨁ₙ H_q(S_n; 𝔽₂)` of the cubical homology
groups of the sublevel sets: the map sending the summand `n` to the summand `n + 1` by the map
induced by the inclusion, as a `DirectSum.shiftLinearMap`. `U` acts on lattice homology by this
map (`TauCeti.PlumbingGraph.latticeChainHomologyEquiv`). -/
noncomputable def sublevelCubeHomologyShift (q : ℕ) :
    (⨁ n : ℤ, P.sublevelCubeHomology k n q) →ₗ[ZMod 2] ⨁ n : ℤ, P.sublevelCubeHomology k n q :=
  DirectSum.shiftLinearMap 1 fun _ => (P.sublevelCubeHomologyMap k (Int.le_add_one le_rfl) q).hom

/-- The shift sends a class `x` of `S_n`, placed in summand `n`, to its image in `H_q(S_{n + 1})`,
placed in summand `n + 1`. -/
@[simp]
theorem sublevelCubeHomologyShift_lof (q : ℕ) (n : ℤ) (x : P.sublevelCubeHomology k n q) :
    P.sublevelCubeHomologyShift k q
        (DirectSum.lof (ZMod 2) ℤ (fun n => P.sublevelCubeHomology k n q) n x) =
      DirectSum.lof (ZMod 2) ℤ (fun n => P.sublevelCubeHomology k n q) (n + 1)
        (P.sublevelCubeHomologyMap k (Int.le_add_one le_rfl) q x) :=
  DirectSum.shiftLinearMap_lof _ _ _ _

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

-- The identification of the terms undoes the transport of a chain back into the complex.
private theorem latticeChainComplexXEquiv_eqToHom (q : ℕ) (y : PlumbingChain.degreePart V q) :
    P.latticeChainComplexXEquiv k q (eqToHom (P.latticeChainComplex_X k q).symm y) = y :=
  Iso.inv_hom_id_apply (eqToIso (P.latticeChainComplex_X k q)) y

-- Through the identifications of the terms, the differential is the lattice differential.
private theorem coe_latticeChainComplexXEquiv_d (q : ℕ) (x : (P.latticeChainComplex k).X (q + 1)) :
    (P.latticeChainComplexXEquiv k q ((P.latticeChainComplex k).d (q + 1) q x) :
        PlumbingChain V) =
      P.latticeDifferential k (P.latticeChainComplexXEquiv k (q + 1) x) := by
  rw [latticeChainComplex_d, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    latticeChainComplexXEquiv_eqToHom, ModuleCat.ofHom_apply, latticeDifferentialDegree_apply,
    latticeChainComplexXEquiv, Iso.toLinearEquiv_apply, eqToIso.hom]

-- The differential of the lattice complex kills the chains of cubical degree zero.
private theorem latticeDifferential_eq_zero_of_mem_degreePart_zero {c : PlumbingChain V}
    (hc : c ∈ PlumbingChain.degreePart V 0) : P.latticeDifferential k c = 0 :=
  P.latticeDifferential_eq_zero_of_forall_directions_eq_empty k fun C hC =>
    Finset.card_eq_zero.mp ((PlumbingChain.mem_degreePart V 0 _).mp hc C hC)

/-- The **class of a cycle** of the lattice complex in lattice homology. -/
noncomputable def latticeChainCycleClass (q : ℕ) :
    P.latticeChainCycles k q →ₗ[PlumbingCoefficient] P.latticeChainHomology k q :=
  (eqToIso (P.latticeChainHomology_def k q)).symm.toLinearEquiv.toLinearMap ∘ₗ
    (P.latticeChainComplex k).moduleCatHomologyClassOfSubmodule (P.latticeChainComplexXEquiv k)
      (P.latticeDifferential k) (P.coe_latticeChainComplexXEquiv_d k) q

-- The class map of the lattice complex, as the class map of the cycles followed by the
-- identification of the homology of `latticeChainComplex` with `latticeChainHomology`.
private theorem latticeChainCycleClass_apply (q : ℕ) (z : P.latticeChainCycles k q) :
    P.latticeChainCycleClass k q z = (eqToIso (P.latticeChainHomology_def k q)).symm.toLinearEquiv
      ((P.latticeChainComplex k).moduleCatHomologyClassOfSubmodule (P.latticeChainComplexXEquiv k)
        (P.latticeDifferential k) (P.coe_latticeChainComplexXEquiv_d k) q z) :=
  (rfl)

/-- Every class in lattice homology is the class of a cycle. -/
theorem latticeChainCycleClass_surjective (q : ℕ) :
    Function.Surjective (P.latticeChainCycleClass k q) :=
  (LinearEquiv.surjective _).comp
    (HomologicalComplex.moduleCatHomologyClassOfSubmodule_surjective _ _ _ _
      (fun _ => P.latticeDifferential_eq_zero_of_mem_degreePart_zero k) q)

/-- **Boundaries of the lattice complex.** A cycle of the lattice complex of cubical degree `q`
has class zero in lattice homology exactly when it is the lattice differential of a chain of
cubical degree `q + 1`. -/
theorem latticeChainCycleClass_eq_zero_iff {q : ℕ} (z : P.latticeChainCycles k q) :
    P.latticeChainCycleClass k q z = 0 ↔
      ∃ b ∈ PlumbingChain.degreePart V (q + 1),
        P.latticeDifferential k b = (z : PlumbingChain V) :=
  (LinearEquiv.map_eq_zero_iff _).trans
    (HomologicalComplex.moduleCatHomologyClassOfSubmodule_eq_zero_iff _ _ _ _ z)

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

/-- The inclusions `S_n ⊆ S_{n + 1}` on the direct sum of the cycles of the sublevel sets, as a
`DirectSum.shiftLinearMap`: the map on the cycles which multiplication by `U` induces
(`TauCeti.PlumbingGraph.X_smul_sublevelCubeCyclesDecomposition`). -/
noncomputable def sublevelCubeCyclesShift (q : ℕ) :
    (⨁ n : ℤ, P.sublevelCubeCycles k n q) →ₗ[ZMod 2] ⨁ n : ℤ, P.sublevelCubeCycles k n q :=
  DirectSum.shiftLinearMap 1 fun _ =>
    Submodule.inclusion (P.sublevelCubeCycles_mono k (Int.le_add_one le_rfl) q)

/-- The shift sends a cycle `c` of `S_n`, placed in summand `n`, to the same cycle placed in
summand `n + 1`. -/
@[simp]
theorem sublevelCubeCyclesShift_lof (q : ℕ) (n : ℤ) (c : P.sublevelCubeCycles k n q) :
    P.sublevelCubeCyclesShift k q
        (DirectSum.lof (ZMod 2) ℤ (fun n => P.sublevelCubeCycles k n q) n c) =
      DirectSum.lof (ZMod 2) ℤ (fun n => P.sublevelCubeCycles k n q) (n + 1)
        (Submodule.inclusion (P.sublevelCubeCycles_mono k (Int.le_add_one le_rfl) q) c) :=
  DirectSum.shiftLinearMap_lof _ _ _ _

/-- **`U` on the cycles is induced by the inclusions `S_n ⊆ S_{n + 1}`.** Under the weight
decomposition of the cycles, multiplication by `U` is the inclusion of the cycles of each sublevel
set into the next. -/
theorem X_smul_sublevelCubeCyclesDecomposition (q : ℕ)
    (x : ⨁ n : ℤ, P.sublevelCubeCycles k n q) :
    (X : PlumbingCoefficient) • P.sublevelCubeCyclesDecomposition k q x =
      P.sublevelCubeCyclesDecomposition k q (P.sublevelCubeCyclesShift k q x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n c =>
    refine Subtype.ext ?_
    rw [Submodule.coe_smul, ← DirectSum.lof_eq_of (ZMod 2), sublevelCubeCyclesShift_lof,
      coe_sublevelCubeCyclesDecomposition_lof, coe_sublevelCubeCyclesDecomposition_lof,
      Submodule.coe_inclusion,
      P.X_smul_characteristicWeightEmbedding k
        (P.sublevelCubeCycles_le_sublevelCubeChains k n q c.property)]
  | add x y hx hy => rw [map_add, smul_add, hx, hy, map_add, map_add]

-- The classes of the cycles commute with the inclusions `S_n ⊆ S_{n + 1}`.
private theorem lmap_sublevelCubeCycleClass_sublevelCubeCyclesShift (q : ℕ)
    (x : ⨁ n : ℤ, P.sublevelCubeCycles k n q) :
    DirectSum.lmap (fun n => P.sublevelCubeCycleClass k n q) (P.sublevelCubeCyclesShift k q x) =
      P.sublevelCubeHomologyShift k q
        (DirectSum.lmap (fun n => P.sublevelCubeCycleClass k n q) x) :=
  DirectSum.lmap_shiftLinearMap 1
    (fun _ c => (P.sublevelCubeHomologyMap_sublevelCubeCycleClass k _ q c).symm) x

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
      Module.AEval' (P.sublevelCubeHomologyShift k q) :=
  (P.latticeChainCyclesToSublevelHomology k q).toAEval'
    (P.latticeChainCyclesToSublevelHomology_X_smul k q)

private theorem latticeChainCyclesToAEval_apply (q : ℕ) (z : P.latticeChainCycles k q) :
    P.latticeChainCyclesToAEval k q z = Module.AEval'.of _
      (DirectSum.lmap (fun n => P.sublevelCubeCycleClass k n q)
        ((P.sublevelCubeCyclesDecomposition k q).symm z)) :=
  LinearMap.toAEval'_apply _ _ z

-- A cycle of the lattice complex has classes of weight projections zero exactly when it is the
-- lattice differential of a chain of the next cubical degree.
private theorem latticeChainCyclesToAEval_eq_zero_iff (q : ℕ) (z : P.latticeChainCycles k q) :
    P.latticeChainCyclesToAEval k q z = 0 ↔
      ∃ b ∈ PlumbingChain.degreePart V (q + 1),
        P.latticeDifferential k b = (z : PlumbingChain V) := by
  rw [latticeChainCyclesToAEval_apply, LinearEquiv.map_eq_zero_iff,
    exists_latticeDifferential_eq_iff, DirectSum.ext_iff]
  simp only [DirectSum.lmap_apply, DirectSum.zero_apply, sublevelCubeCycleClass_eq_zero_iff,
    coe_sublevelCubeCyclesDecomposition_symm_apply]

private theorem latticeChainCyclesToAEval_surjective (q : ℕ) :
    Function.Surjective (P.latticeChainCyclesToAEval k q) := fun y => by
  obtain ⟨x, hx⟩ := (DirectSum.lmap_surjective _).mpr
    (fun n => P.sublevelCubeCycleClass_surjective k n q) ((Module.AEval'.of _).symm y)
  refine ⟨P.sublevelCubeCyclesDecomposition k q x, ?_⟩
  rw [latticeChainCyclesToAEval_apply, LinearEquiv.symm_apply_apply, hx,
    LinearEquiv.apply_symm_apply]

/-- **Lattice homology is the homology of the sublevel sets.** In cubical degree `q`, the lattice
homology of `P` and `k` is isomorphic as an `𝔽₂[U]`-module to the direct sum over `n : ℤ` of the
cubical homology groups `H_q(S_n; 𝔽₂)` of the sublevel sets, on which `U` acts by the maps
induced by the inclusions `S_n ⊆ S_{n + 1}` (`TauCeti.PlumbingGraph.sublevelCubeHomologyShift`,
through `Module.AEval'.X_smul_of`). The class of a cycle goes to the family of the classes of its
weight projections (`TauCeti.PlumbingGraph.latticeChainHomologyEquiv_latticeChainCycleClass`). -/
noncomputable def latticeChainHomologyEquiv (q : ℕ) :
    P.latticeChainHomology k q ≃ₗ[PlumbingCoefficient]
      Module.AEval' (P.sublevelCubeHomologyShift k q) :=
  (eqToIso (P.latticeChainHomology_def k q)).toLinearEquiv ≪≫ₗ
    (P.latticeChainComplex k).homologyLinearEquivOfSubmodule (P.latticeChainComplexXEquiv k)
      (P.latticeDifferential k) (P.coe_latticeChainComplexXEquiv_d k)
      (fun _ => P.latticeDifferential_eq_zero_of_mem_degreePart_zero k)
      (P.latticeChainCyclesToAEval k q) (P.latticeChainCyclesToAEval_surjective k q)
      (P.latticeChainCyclesToAEval_eq_zero_iff k q)

/-- The isomorphism `TauCeti.PlumbingGraph.latticeChainHomologyEquiv` sends the class of a cycle of
the lattice complex to the family of the classes of its weight projections, the cycles of the
sublevel sets given by the decomposition of the cycles
(`TauCeti.PlumbingGraph.coe_sublevelCubeCyclesDecomposition_symm_apply`). -/
@[simp]
theorem latticeChainHomologyEquiv_latticeChainCycleClass (q : ℕ) (z : P.latticeChainCycles k q) :
    P.latticeChainHomologyEquiv k q (P.latticeChainCycleClass k q z) =
      Module.AEval'.of _ (DirectSum.lmap (fun n => P.sublevelCubeCycleClass k n q)
        ((P.sublevelCubeCyclesDecomposition k q).symm z)) := by
  rw [latticeChainHomologyEquiv, LinearEquiv.trans_apply, latticeChainCycleClass_apply,
    ← Iso.toLinearEquiv_symm, LinearEquiv.apply_symm_apply]
  exact (HomologicalComplex.homologyLinearEquivOfSubmodule_moduleCatHomologyClassOfSubmodule _ _ _ _
    _ _ _ _ z).trans (P.latticeChainCyclesToAEval_apply k q z)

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
