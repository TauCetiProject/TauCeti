/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Disk
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.FiberComponents
public import TauCeti.AlgebraicTopology.LocalCoefficient.Contractible
public import TauCeti.Topology.Homotopy.Affine
public import TauCeti.Topology.Homotopy.SerreFibration.Section
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# The fibre-evaluation map of a Serre fibration over a disk

Let `p : E ⟶ Dʳ` be a Serre fibration over the closed unit ball of a real normed space `V` of
finite dimension `r`, with boundary sphere `Sʳ⁻¹`, and let `L` be the local system
`x ↦ H⁰(p⁻¹(x); R, M)` of zeroth cohomology of the fibres. Evaluating the classes of
`H⁰(p⁻¹(p e); R, M)` at the points `e` of `E` is a flat section of `Hom(p*L, M)`
(`TauCeti.TopCat.serreFiberEvaluation`); pulling relative cohomology back along it gives the
**fibre-evaluation map over the disk**

`Hⁿ(Dʳ, Sʳ⁻¹; L) ⟶ Hⁿ(E, p⁻¹(Sʳ⁻¹); R, M)`

(`TauCeti.TopCat.serreDiskFiberEvaluationMap`): a cochain `c` goes to the cochain whose value on a
singular simplex `σ` of `E` is the class `c (p ∘ σ)` evaluated at the initial vertex of `σ`. It
is the map that the fibre-evaluation map `TauCeti.TopCat.serreFiberEvaluationMap` from the
cellular cochains with values in `H⁰(F)` to the row `t = 0` of the first page of the cohomological
Serre spectral sequence restricts to over one cell. This file shows that it is an isomorphism in
degree `r` (`TauCeti.TopCat.isIso_serreDiskFiberEvaluationMap`), computing it along sections:

* a Serre fibration over the disk has a section through the path component of every point of the
  central fibre (`TauCeti.TopCat.exists_section_of_mem_serreFibrations_closedBall`);
* for a section `s`, once the local system `L` on the contractible disk is identified with the
  constant system at its fibre `H⁰(p⁻¹(0); R, M)` over the centre, the fibre-evaluation map
  followed by the map induced by `s` is the change of values `H⁰(p⁻¹(0); R, M) ⟶ M` along the
  evaluation at `s 0` (`TauCeti.TopCat.serreDiskFiberEvaluationMap_comp_singularCohomologyMap`).
  Indeed transport along a path `δ` of the disk followed by evaluation at `s (δ 1)` is evaluation
  at `s (δ 0)`, because `s ∘ δ` lifts `δ`.

Both sides of the fibre-evaluation map in degree `r` are identified with `H⁰(p⁻¹(0); R, M)`, the
target by the computation of the cohomology of a fibration over a disk
(`TauCeti.TopCat.singularCohomologyPreimageSphereIso`), the source by the same computation for the
identity fibration, which is natural in the values
(`TauCeti.TopCat.singularCohomologyPreimageSphereIso_hom_coefficient_naturality`). A class of
`H⁰(p⁻¹(0); R, M)` is determined by its values at the points
(`TauCeti.singularCohomologyZeroEvalHom_ext`), and along a section `s` with `s 0` joined to `y`
the value at `y` of the image of a class is its value at `s 0`, that is at `y`. So the
fibre-evaluation map becomes the identity of `H⁰(p⁻¹(0); R, M)`, an isomorphism. This is the
computation over a single cell behind the identification of the row `t = 0` of the second page of
the cohomological Serre spectral sequence with the cohomology of the base with values in `H⁰(F)`,
for fibres that need not be path connected. It is the cohomological counterpart of
`TauCeti.TopCat.isIso_serreDiskFiberClassMap`.

## Main definitions

* `TauCeti.TopCat.serreDiskFiberEvaluationMap`: `Hⁿ(Dʳ, Sʳ⁻¹; H⁰(F)) ⟶ Hⁿ(E, p⁻¹(Sʳ⁻¹); R, M)`.

## Main results

* `TauCeti.TopCat.serreDiskFiberEvaluationMap_comp_singularCohomologyMap`: the fibre-evaluation
  map followed by the map induced by a section.
* `TauCeti.TopCat.isIso_serreDiskFiberEvaluationMap`: the fibre-evaluation map over a disk is an
  isomorphism in the degree of the disk.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2 (the cohomology spectral sequence with local coefficients).
-/

public section

noncomputable section

open CategoryTheory Metric Module

universe u

namespace TauCeti.TopCat

variable {V : Type u} [NormedAddCommGroup V] {E : _root_.TopCat.{u}}
  {p : E ⟶ _root_.TopCat.of (closedBall (0 : V) 1)}

variable (hp : serreFibrations p) {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-- **The fibre-evaluation map over a disk.** For a Serre fibration `p : E ⟶ Dʳ` over the closed
unit ball, the pullback `Hⁿ(Dʳ, Sʳ⁻¹; H⁰(F)) ⟶ Hⁿ(E, p⁻¹(Sʳ⁻¹); R, M)` of relative cohomology
with values in the local system of zeroth cohomology of the fibres along the flat section
`TauCeti.TopCat.serreFiberEvaluation`: a cochain `c` goes to the cochain whose value on a singular
simplex `σ` of `E` is the class `c (p ∘ σ)` on the fibre over the initial vertex of `p ∘ σ`,
evaluated at the initial vertex of `σ`. -/
def serreDiskFiberEvaluationMap (n : ℕ) :
    (TopPair.ofSubset ((𝟙 (_root_.TopCat.of (closedBall (0 : V) 1))) ⁻¹'
        {x | (x : V) ∈ sphere (0 : V) 1})).directCohomology
        (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0) n ⟶
      (TopPair.ofSubset (p ⁻¹' {x | (x : V) ∈ sphere (0 : V) 1})).singularCohomology
        (ModuleCat.of R R) R M n :=
  TopPair.sectionCohomologyMap
    (TopPair.ofSubsetMap p (p.mapsTo_preimage_of_comp_eq (Category.comp_id p) _))
    (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0)
    (serreFiberEvaluation hp M ((Category.id_comp p).trans (TopPair.ofSubsetMap_fst _ _).symm)) n

lemma serreDiskFiberEvaluationMap_def (n : ℕ) :
    serreDiskFiberEvaluationMap hp M n =
      TopPair.sectionCohomologyMap
        (TopPair.ofSubsetMap p (p.mapsTo_preimage_of_comp_eq (Category.comp_id p) _))
        (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0)
        (serreFiberEvaluation hp M
          ((Category.id_comp p).trans (TopPair.ofSubsetMap_fst _ _).symm)) n :=
  (rfl)

variable {hp M} in
/-- Transport in the local system of zeroth fibre cohomology along a path `δ` of the disk to `b₁`,
followed by evaluation at the point `s b₁` of a section `s`, is evaluation at `e₀ = s (δ 0)`: the
path `s ∘ δ` lifts `δ`. -/
private lemma map_comp_singularCohomologyZeroEvalHom_of_section
    {s : _root_.TopCat.of (closedBall (0 : V) 1) ⟶ E} (hs : s ≫ p = 𝟙 _)
    {b₀ b₁ : closedBall (0 : V) 1} (δ : Path b₀ b₁) {e₀ : E} (he₀ : p e₀ = b₀) (hse : s b₀ = e₀) :
    (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0).map
        (Path.Homotopic.Quotient.mk δ) ≫
      (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M 0
        (FundamentalGroupoid.mk b₁)).hom ≫
      singularCohomologyZeroEvalHom M
        (⟨s b₁, ConcreteCategory.congr_hom hs _⟩ : p.fiber b₁) =
      (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M 0
        (FundamentalGroupoid.mk b₀)).hom ≫
      singularCohomologyZeroEvalHom M (⟨e₀, he₀⟩ : p.fiber b₀) := by
  rw [serreFiberCohomologyLocalSystem_map_mk, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    fiberCohomologyTransport_comp_singularCohomologyZeroEvalHom hp M δ
      ((δ.map s.hom.continuous).cast hse.symm rfl)
      (fun t ↦ ConcreteCategory.congr_hom hs (δ t)) he₀ (ConcreteCategory.congr_hom hs b₁)]

variable {hp M} in
/-- **The fibre-evaluation map over a disk followed by a section.** Let `s` be a section of the
Serre fibration `p : E ⟶ Dʳ`, and identify the local system `L = H⁰(F)` on the disk with the
constant system at its fibre `H⁰(p⁻¹(0); R, M)` over the centre, by transport along a contraction
`H` of the disk onto `0`. Then this identification, followed by the fibre-evaluation map
`TauCeti.TopCat.serreDiskFiberEvaluationMap` and the map induced by `s` on relative cohomology, is
the change of values of `Hⁿ(Dʳ, Sʳ⁻¹)` along the evaluation `H⁰(p⁻¹(0); R, M) ⟶ M` at `s 0`. -/
theorem serreDiskFiberEvaluationMap_comp_singularCohomologyMap
    {s : _root_.TopCat.of (closedBall (0 : V) 1) ⟶ E} (hs : s ≫ p = 𝟙 _)
    (H : (ContinuousMap.id (closedBall (0 : V) 1)).Homotopy
      (ContinuousMap.const (closedBall (0 : V) 1) ⟨0, mem_closedBall_self zero_le_one⟩))
    (n : ℕ) :
    (TopPair.directCohomologyConstantIso _
        ((serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0).obj
          (FundamentalGroupoid.mk ⟨0, mem_closedBall_self zero_le_one⟩)) n).inv ≫
      TopPair.directCohomologyCoefficientMap _
        (LocalCoefficientSystem.isoConstantOfHomotopy (X := _root_.TopCat.of _) H
          (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0)).inv n ≫
      serreDiskFiberEvaluationMap hp M n ≫
      TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap s (s.mapsTo_preimage_of_comp_eq hs {x | (x : V) ∈ sphere (0 : V) 1}))
          n =
    HomologicalComplex.homologyMap
      (((TopPair.ofSubset ((𝟙 (_root_.TopCat.of (closedBall (0 : V) 1))) ⁻¹'
        {x | (x : V) ∈ sphere (0 : V) 1})).singularChainComplex
          (ModuleCat.of R R)).linearYonedaObjMap R
        ((serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M 0
            (FundamentalGroupoid.mk ⟨0, mem_closedBall_self zero_le_one⟩)).hom ≫
          singularCohomologyZeroEvalHom M
            (⟨s ⟨0, mem_closedBall_self zero_le_one⟩, ConcreteCategory.congr_hom hs _⟩ :
              p.fiber ⟨0, mem_closedBall_self zero_le_one⟩))) n := by
  refine TopPair.sectionCohomologyMap_comp_singularCohomologyMap_of_comp_eq_id _ _ _ _ ?_ _ _
    (fun x ↦ ?_) n
  · exact TopPair.hom_ext_of_fst _ (by
      rw [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
      exact hs)
  · -- The trivialization and the evaluation are indexed by the fundamental groupoid of the first
    -- space of an `ofSubset` pair, which is the disk or the total space only up to unfolding the
    -- pair, so their evaluation lemmas match only up to that unfolding.
    erw [serreFiberEvaluation_app]
    rw [← Iso.app_inv]
    refine (Iso.inv_comp_eq _).2 ?_
    erw [Iso.app_hom, LocalCoefficientSystem.isoConstantOfHomotopy_hom_app]
    refine (map_comp_singularCohomologyZeroEvalHom_of_section hs (H.evalAt _) _ ?_).symm
    rw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
    exact congrArg s (ConcreteCategory.congr_hom hs _)

variable {hp} [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Under the identification of `Hʳ(E, p⁻¹(Sʳ⁻¹); R, M)` with the zeroth cohomology of the fibre
over the centre (`TauCeti.TopCat.singularCohomologyPreimageSphereIso`), the value at a point `y` of
that fibre is the map induced by a section `s` with `s 0` joined to `y`, followed by the same
identification for the identity fibration of the disk and the value at the centre. -/
private lemma singularCohomologyPreimageSphereIso_inv_comp_singularCohomologyZeroEvalHom
    {s : _root_.TopCat.of (closedBall (0 : V) 1) ⟶ E} (hs : s ≫ p = 𝟙 _)
    {y : _root_.TopCat.of (p ⁻¹' {x | (x : V) = 0})}
    (hy : Joined y ⟨s ⟨0, mem_closedBall_self zero_le_one⟩,
      congrArg Subtype.val (ConcreteCategory.congr_hom hs _)⟩) :
    (singularCohomologyPreimageSphereIso (ModuleCat.of R R) R M hp 0 (finrank ℝ V)
        (zero_add _)).inv ≫ singularCohomologyZeroEvalHom M y =
      TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
          (TopPair.ofSubsetMap s
            (s.mapsTo_preimage_of_comp_eq hs {x | (x : V) ∈ sphere (0 : V) 1})) (finrank ℝ V) ≫
        (singularCohomologyPreimageSphereIso (ModuleCat.of R R) R M
          (serreFibrations.id_mem (_root_.TopCat.of (closedBall (0 : V) 1))) 0 (finrank ℝ V)
          (zero_add _)).inv ≫
        singularCohomologyZeroEvalHom M (X := _root_.TopCat.of
          ((𝟙 (_root_.TopCat.of (closedBall (0 : V) 1))) ⁻¹' {x | (x : V) = 0}))
          ⟨⟨0, mem_closedBall_self zero_le_one⟩, rfl⟩ := by
  -- The section restricts to a map `g` from the centre of the disk to the fibre over it, which
  -- the disk computations intertwine with the map induced by `s`.
  let g : _root_.TopCat.of ((𝟙 (_root_.TopCat.of (closedBall (0 : V) 1))) ⁻¹' {x | (x : V) = 0}) ⟶
      _root_.TopCat.of (p ⁻¹' {x | (x : V) = 0}) :=
    _root_.TopCat.ofHom ⟨fun x ↦ ⟨s x.val,
      (congrArg Subtype.val (ConcreteCategory.congr_hom hs x.val)).trans x.prop⟩, by fun_prop⟩
  have hnat := singularCohomologyPreimageSphereIso_hom_naturality (ModuleCat.of R R) R M
    (serreFibrations.id_mem _) hp hs g (fun _ ↦ rfl) 0 (finrank ℝ V) (zero_add _)
  -- `g` sends the centre to the point `s 0` of the fibre over the centre.
  have hg : g ⟨_, rfl⟩ =
      ⟨s ⟨0, mem_closedBall_self zero_le_one⟩,
        congrArg Subtype.val (ConcreteCategory.congr_hom hs _)⟩ := Subtype.ext rfl
  rw [← hg] at hy
  rw [singularCohomologyZeroEvalHom_eq_of_joined M hy,
    ← singularCohomologyMap_comp_singularCohomologyZeroEvalHom, ← Category.assoc,
    ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  rw [Iso.inv_comp_eq, ← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- Both sides are `singularCohomologyMap g 0`, but the degree-zero lemmas take singular chains
  -- with coefficients in the tensor unit `𝟙_ (ModuleCat R)` and the disk isomorphisms in
  -- `ModuleCat.of R R`; Mathlib defines the former as the latter, which `rfl` unfolds.
  rfl

variable {hp} [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- **The fibre-evaluation map over a disk at a point of the central fibre.** Identify the source
of the fibre-evaluation map in degree `r` with `H⁰` of the centre of the disk with values in
`L₀ = H⁰(p⁻¹(0); R, M)`, by the disk computation for the identity fibration and a trivialization
`H` of the local system, and its target with `H⁰(p⁻¹(0); R, M)`, by the disk computation for `p`.
Then the value at a point `y` of `p⁻¹(0)` of the image of a class is the value of the class at the
centre, read in `H⁰(p⁻¹(0); R, M)` and evaluated at `y`. -/
private lemma serreDiskFiberEvaluationMap_comp_singularCohomologyZeroEvalHom
    (H : (ContinuousMap.id (closedBall (0 : V) 1)).Homotopy
      (ContinuousMap.const (closedBall (0 : V) 1) ⟨0, mem_closedBall_self zero_le_one⟩))
    (y : _root_.TopCat.of (p ⁻¹' {x | (x : V) = 0})) :
    (singularCohomologyPreimageSphereIso (ModuleCat.of R R) R
        ((serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0).obj
          (FundamentalGroupoid.mk ⟨0, mem_closedBall_self zero_le_one⟩))
        (serreFibrations.id_mem (_root_.TopCat.of (closedBall (0 : V) 1))) 0 (finrank ℝ V)
        (zero_add _)).hom ≫
      (TopPair.directCohomologyConstantIso _
        ((serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0).obj
          (FundamentalGroupoid.mk ⟨0, mem_closedBall_self zero_le_one⟩)) (finrank ℝ V)).inv ≫
      TopPair.directCohomologyCoefficientMap _
        (LocalCoefficientSystem.isoConstantOfHomotopy (X := _root_.TopCat.of _) H
          (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0)).inv (finrank ℝ V) ≫
      serreDiskFiberEvaluationMap hp M (finrank ℝ V) ≫
      (singularCohomologyPreimageSphereIso (ModuleCat.of R R) R M hp 0 (finrank ℝ V)
        (zero_add _)).inv ≫ singularCohomologyZeroEvalHom M y =
    singularCohomologyZeroEvalHom _ (X := _root_.TopCat.of
        ((𝟙 (_root_.TopCat.of (closedBall (0 : V) 1))) ⁻¹' {x | (x : V) = 0}))
        ⟨⟨0, mem_closedBall_self zero_le_one⟩, rfl⟩ ≫
      (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M 0
        (FundamentalGroupoid.mk ⟨0, mem_closedBall_self zero_le_one⟩)).hom ≫
      singularCohomologyZeroEvalHom M
        (⟨y.val, Subtype.ext y.prop⟩ : p.fiber ⟨0, mem_closedBall_self zero_le_one⟩) := by
  obtain ⟨s, hs, hy⟩ :=
    exists_section_of_mem_serreFibrations_closedBall hp ⟨y.val, Subtype.ext y.prop⟩
  -- The same path, read in the fibre over the centre written as a preimage of `{x | x = 0}`.
  have hjy : Joined y ⟨s ⟨0, mem_closedBall_self zero_le_one⟩,
      congrArg Subtype.val (ConcreteCategory.congr_hom hs _)⟩ :=
    hy.map (f := fun z : p.fiber ⟨0, mem_closedBall_self zero_le_one⟩ ↦
      (⟨z.val, congrArg Subtype.val z.prop⟩ : _root_.TopCat.of (p ⁻¹' {x | (x : V) = 0})))
      (by fun_prop)
  rw [singularCohomologyPreimageSphereIso_inv_comp_singularCohomologyZeroEvalHom M hs hjy,
    reassoc_of% serreDiskFiberEvaluationMap_comp_singularCohomologyMap hs H (finrank ℝ V),
    singularCohomologyPreimageSphereIso_hom_coefficient_naturality_assoc, Iso.hom_inv_id_assoc,
    singularCohomologyValueMap_comp_singularCohomologyZeroEvalHom]
  -- Both sides are the value at `s 0` in the fibre over the centre.
  exact congrArg (_ ≫ _ ≫ ·) (singularCohomologyZeroEvalHom_eq_of_joined M hy).symm

variable {hp} [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- **The fibre-evaluation map over a disk is an isomorphism.** For a Serre fibration
`p : E ⟶ Dʳ` over the closed unit ball of a real normed space of finite dimension `r`, the
fibre-evaluation map `Hʳ(Dʳ, Sʳ⁻¹; H⁰(F)) ⟶ Hʳ(E, p⁻¹(Sʳ⁻¹); R, M)` is an isomorphism. Both sides
are `H⁰(p⁻¹(0); R, M)`: the target by the computation of the cohomology of a fibration over a
disk (`TauCeti.TopCat.singularCohomologyPreimageSphereIso`), the source because the local system
is constant on the disk and the disk computation is natural in the values
(`TauCeti.TopCat.singularCohomologyPreimageSphereIso_hom_coefficient_naturality`). Under these
identifications the fibre-evaluation map keeps the value of a class at each point of `p⁻¹(0)`, as
computed along a section through it
(`TauCeti.TopCat.serreDiskFiberEvaluationMap_comp_singularCohomologyMap` and
`TauCeti.TopCat.exists_section_of_mem_serreFibrations_closedBall`), and a class of
`H⁰(p⁻¹(0); R, M)` is determined by these values. -/
theorem isIso_serreDiskFiberEvaluationMap :
    IsIso (C := ModuleCat.{u} R) (serreDiskFiberEvaluationMap hp M (finrank ℝ V)) := by
  let o : closedBall (0 : V) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let B := _root_.TopCat.of (closedBall (0 : V) 1)
  let L := serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0
  let L₀ : ModuleCat.{u} R := L.obj (FundamentalGroupoid.mk o)
  let P₀ : TopPair.{u} := TopPair.ofSubset ((𝟙 B) ⁻¹' {x | (x : V) ∈ sphere (0 : V) 1})
  let H := ContinuousMap.Homotopy.affineOfConvex (convex_closedBall (0 : V) 1) (.id _) (.const _ o)
  -- The identifications of both sides with the cohomology of the fibre over the centre.
  let Ψ := singularCohomologyPreimageSphereIso (ModuleCat.of R R) R M hp 0 (finrank ℝ V)
    (zero_add _)
  let Θ := singularCohomologyPreimageSphereIso (ModuleCat.of R R) R L₀
    (serreFibrations.id_mem B) 0 (finrank ℝ V) (zero_add _)
  let κ := (P₀.directCohomologyConstantIso L₀ (finrank ℝ V)).inv ≫
    P₀.directCohomologyCoefficientMap
      (LocalCoefficientSystem.isoConstantOfHomotopy (X := B) H L).inv (finrank ℝ V)
  have : IsIso κ := by
    have : IsIso (P₀.directCohomologyCoefficientMap
        (LocalCoefficientSystem.isoConstantOfHomotopy (X := B) H L).inv (finrank ℝ V)) :=
      ⟨_, TopPair.directCohomologyCoefficientMap_inv_hom_id _ _ _,
        TopPair.directCohomologyCoefficientMap_hom_inv_id _ _ _⟩
    infer_instance
  -- The fibre of the identity over the centre is a point.
  let c₀ : _root_.TopCat.of ((𝟙 B) ⁻¹' {x | (x : V) = 0}) := ⟨o, rfl⟩
  have : PathConnectedSpace (_root_.TopCat.of ((𝟙 B) ⁻¹' {x | (x : V) = 0})) :=
    ⟨⟨c₀⟩, fun x y ↦ (Subtype.ext (Subtype.ext (x.prop.trans y.prop.symm)) : x = y) ▸ .refl x⟩
  have := isIso_singularCohomologyZeroEvalHom L₀ c₀
  -- The two fibres over the centre, as a preimage of `{x | x = 0}` and of `{0}`, agree.
  let e : _root_.TopCat.of (p ⁻¹' {x | (x : V) = 0}) ≅ p.fiber o :=
    _root_.TopCat.isoOfHomeo (Homeomorph.setCongr (Set.ext fun _ ↦
      ⟨fun hx ↦ Subtype.ext hx, fun hx ↦ congrArg Subtype.val hx⟩))
  have hT : Θ.hom ≫ κ ≫ serreDiskFiberEvaluationMap hp M (finrank ℝ V) ≫ Ψ.inv =
      singularCohomologyZeroEvalHom L₀ c₀ ≫
        (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M 0
          (FundamentalGroupoid.mk o)).hom ≫ _root_.TopCat.singularCohomologyMap e.hom 0 := by
    ext u
    refine singularCohomologyZeroEvalHom_ext fun y ↦ congrArg (fun φ : _ ⟶ M ↦ φ.hom u)
      (?_ : _ ≫ singularCohomologyZeroEvalHom M y = _ ≫ singularCohomologyZeroEvalHom M y)
    simp only [κ, Category.assoc]
    -- `e` is `Homeomorph.setCongr`, which keeps the underlying point of `E`.
    have he : e.hom y = ⟨y.val, Subtype.ext y.prop⟩ := rfl
    rw [singularCohomologyMap_comp_singularCohomologyZeroEvalHom, he]
    exact serreDiskFiberEvaluationMap_comp_singularCohomologyZeroEvalHom (hp := hp) M H y
  have : IsIso (Θ.hom ≫ κ ≫ serreDiskFiberEvaluationMap hp M (finrank ℝ V) ≫ Ψ.inv) := by
    rw [hT]
    infer_instance
  have := IsIso.of_isIso_comp_left Θ.hom
    (κ ≫ serreDiskFiberEvaluationMap hp M (finrank ℝ V) ≫ Ψ.inv)
  have := IsIso.of_isIso_comp_left κ (serreDiskFiberEvaluationMap hp M (finrank ℝ V) ≫ Ψ.inv)
  exact IsIso.of_isIso_comp_right _ Ψ.inv

end TauCeti.TopCat
