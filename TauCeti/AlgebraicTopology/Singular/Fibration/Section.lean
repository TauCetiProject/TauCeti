/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.Contractible
public import TauCeti.AlgebraicTopology.Singular.Fibration.Disk
public import TauCeti.AlgebraicTopology.Singular.Fibration.FiberComponents
public import TauCeti.AlgebraicTopology.Singular.Twisted.Coefficients
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Topology.Homotopy.Affine

/-!
# The fibre-class map of a Serre fibration over a disk

Let `p : E ⟶ Dʳ` be a Serre fibration over the closed unit ball of a real normed space `V` of
finite dimension `r`, with boundary sphere `Sʳ⁻¹`, and let `L` be the local system
`x ↦ H₀(p⁻¹(x); M)` of zeroth homology of the fibres. The classes `[e]` of the points of `E` in
their fibres form a flat section of the pullback of `L` to `E`
(`TauCeti.TopCat.serreFiberClassSection`); pushing relative homology forward along it gives the
**fibre-class map over the disk**

`Hₙ(E, p⁻¹(Sʳ⁻¹); M) ⟶ Hₙ(Dʳ, Sʳ⁻¹; L)`

(`TauCeti.TopCat.serreDiskFiberClassMap`): a singular simplex `σ` of `E` goes to `p ∘ σ` with
coefficient the class of its initial vertex in its fibre. This is the map that the fibre-class
map `TauCeti.TopCat.serreFiberClassMap` from the row `q = 0` of the first page of the Serre
spectral sequence to cellular chains with coefficients in `H₀(F)` restricts to over one cell. This
file shows that it is an isomorphism in degree `r`
(`TauCeti.TopCat.isIso_serreDiskFiberClassMap`), computing it on the classes carried by sections:

* a Serre fibration over the disk has a section through the path component of every point of the
  central fibre (`TauCeti.TopCat.exists_section_of_mem_serreFibrations_closedBall`), lifting the
  straight-line contraction of the disk (`TauCeti.HasHomotopyLiftingProperty.exists_section`);
* for a section `s`, the composite of the map induced by `s` with the fibre-class map is, once the
  local system `L` on the contractible disk is identified with the constant system at its fibre
  `H₀(p⁻¹(0); M)` over the centre, the change of coefficients `M ⟶ H₀(p⁻¹(0); M)` along
  `m ↦ m [s 0]` (`TauCeti.TopCat.singularHomologyMap_comp_serreDiskFiberClassMap`). Indeed the
  flat section `x ↦ [s x]` is carried by transport to the constant section `[s 0]`, because the
  path of the contraction from `x` to `0` lifts along `s`.

Both sides of the fibre-class map in degree `r` are identified with `H₀(p⁻¹(0); M)`, the source by
the computation of the homology of a fibration over a disk
(`TauCeti.TopCat.singularHomologyPreimageSphereIso`), the target by the same computation for the
identity fibration, which is natural in the coefficient module
(`TauCeti.TopCat.singularHomologyPreimageSphereIso_hom_coefficient_naturality`). Through a section
`s` with `s 0` joined to `y`, the class of a point `y` of `p⁻¹(0)` goes to the class `[s 0]` of the
coefficient module `H₀(p⁻¹(0); M)` at the centre, that is to `[y]`, so the fibre-class map becomes
an isomorphism. This is the computation over a single cell on which the identification
`E²_{n,0} ≅ Hₙ(B; H₀(F))` of the row `q = 0` of the second page of the Serre spectral sequence
rests.

## Main definitions

* `TauCeti.TopCat.serreDiskFiberClassMap`: `Hₙ(E, p⁻¹(Sʳ⁻¹); M) ⟶ Hₙ(Dʳ, Sʳ⁻¹; H₀(F))`.

## Main results

* `TauCeti.TopCat.exists_section_of_mem_serreFibrations_closedBall`: sections through every
  component of the central fibre.
* `TauCeti.TopCat.singularHomologyMap_comp_serreDiskFiberClassMap`: the fibre-class map on the
  classes carried by a section.
* `TauCeti.TopCat.isIso_serreDiskFiberClassMap`: the fibre-class map over a disk is an
  isomorphism in the degree of the disk.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1 (the Serre spectral sequence with local coefficients).
-/

public section

noncomputable section

open CategoryTheory Metric Module

open scoped unitInterval

universe u

namespace TauCeti.TopCat

variable {V : Type u} [NormedAddCommGroup V] {E : _root_.TopCat.{u}}
  {p : E ⟶ _root_.TopCat.of (closedBall (0 : V) 1)}

section Existence

variable [NormedSpace ℝ V]

variable [FiniteDimensional ℝ V]

/-- **Sections of a Serre fibration over a disk.** A Serre fibration `p : E ⟶ Dʳ` over the closed
unit ball of a finite-dimensional real normed space has, through the path component of every point
`y` of the fibre over the centre, a section `s`: `s 0` is joined to `y` inside that fibre. It is
the end of a lift of the straight-line contraction of the disk starting at the constant map at
`y`. -/
theorem exists_section_of_mem_serreFibrations_closedBall (hp : serreFibrations p)
    (y : p.fiber ⟨0, mem_closedBall_self zero_le_one⟩) :
    ∃ (s : _root_.TopCat.of (closedBall (0 : V) 1) ⟶ E) (hs : s ≫ p = 𝟙 _),
      Joined y ⟨s ⟨0, mem_closedBall_self zero_le_one⟩, ConcreteCategory.congr_hom hs _⟩ := by
  obtain ⟨φ⟩ := nonempty_homeomorph_cube_closedBall V
  have hlift : HasHomotopyLiftingProperty p (closedBall (0 : V) 1) :=
    φ.hasHomotopyLiftingProperty_iff.1 (mem_serreFibrations_iff_cube.1 hp _)
  obtain ⟨s, hs, hjoin⟩ := hlift.exists_section
    (.affineOfConvex (convex_closedBall 0 1) (.const _ _) (.id _))
    (fun t ↦ ContinuousMap.Homotopy.affineOfConvex_eq_of_eq _ t rfl) y.prop
  exact ⟨_root_.TopCat.ofHom s, ConcreteCategory.hom_ext _ _ (congrFun hs), hjoin.joined_subtype⟩

end Existence

variable (hp : serreFibrations p) {R : Type*} [Ring R] (M : ModuleCat.{u} R)

/-- **The fibre-class map over a disk.** For a Serre fibration `p : E ⟶ Dʳ` over the closed unit
ball, the pushforward `Hₙ(E, p⁻¹(Sʳ⁻¹); M) ⟶ Hₙ(Dʳ, Sʳ⁻¹; H₀(F))` of relative homology along the
flat section `e ↦ [e]` (`TauCeti.TopCat.serreFiberClassSection`), with coefficients in the local
system of zeroth homology of the fibres: a singular simplex `σ` of `E` goes to `p ∘ σ` with
coefficient the class of its initial vertex in its fibre. -/
def serreDiskFiberClassMap (n : ℕ) :
    (TopPair.ofSubset (p ⁻¹' {x | (x : V) ∈ sphere (0 : V) 1})).singularHomology M n ⟶
      (TopPair.ofSubset ((𝟙 (_root_.TopCat.of (closedBall (0 : V) 1))) ⁻¹'
        {x | (x : V) ∈ sphere (0 : V) 1})).twistedHomology (serreFiberLocalSystem hp M 0) n :=
  TopPair.sectionHomologyMap
    (TopPair.ofSubsetMap p (p.mapsTo_preimage_of_comp_eq (Category.comp_id p) _))
    (serreFiberLocalSystem hp M 0)
    (serreFiberClassSection hp M ((Category.id_comp p).trans (TopPair.ofSubsetMap_fst _ _).symm))
    n

lemma serreDiskFiberClassMap_def (n : ℕ) :
    serreDiskFiberClassMap hp M n =
      TopPair.sectionHomologyMap
        (TopPair.ofSubsetMap p (p.mapsTo_preimage_of_comp_eq (Category.comp_id p) _))
        (serreFiberLocalSystem hp M 0)
        (serreFiberClassSection hp M
          ((Category.id_comp p).trans (TopPair.ofSubsetMap_fst _ _).symm)) n :=
  (rfl)

variable {hp M} in
/-- Transport in the local system of zeroth fibre homology along a path `δ` of the disk sends the
class of a point `e₀ = s (δ 0)` of a section `s` to the class of `s (δ 1)`: the path `s ∘ δ` lifts
`δ`. -/
private lemma singularHomology₀Section_comp_map_of_section
    {s : _root_.TopCat.of (closedBall (0 : V) 1) ⟶ E} (hs : s ≫ p = 𝟙 _)
    {b₀ b₁ : closedBall (0 : V) 1} (δ : Path b₀ b₁) {e₀ : E} (he₀ : p e₀ = b₀) (hse : s b₀ = e₀) :
    (singularHomology₀Section (X := p.fiber b₀) M ⟨e₀, he₀⟩ ≫
        (serreFiberLocalSystemObjIso hp M 0 (FundamentalGroupoid.mk b₀)).inv) ≫
        (serreFiberLocalSystem hp M 0).map (Path.Homotopic.Quotient.mk δ) =
      singularHomology₀Section (X := p.fiber b₁) M ⟨s b₁, ConcreteCategory.congr_hom hs _⟩ ≫
        (serreFiberLocalSystemObjIso hp M 0 (FundamentalGroupoid.mk b₁)).inv := by
  rw [serreFiberLocalSystem_map_mk, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
    singularHomology₀Section_comp_fiberHomologyTransport hp M δ
      ((δ.map s.hom.continuous).cast hse.symm rfl)
      (fun t ↦ ConcreteCategory.congr_hom hs (δ t)) he₀ (ConcreteCategory.congr_hom hs b₁)]

variable {hp M} in
/-- **The fibre-class map over a disk on the classes carried by a section.** Let `s` be a section
of the Serre fibration `p : E ⟶ Dʳ`, and identify the local system `L = H₀(F)` on the disk with the
constant system at its fibre `H₀(p⁻¹(0); M)` over the centre, by transport along a contraction `H`
of the disk onto `0`. Then the map induced by `s` on `Hₙ(Dʳ, Sʳ⁻¹; M)` followed by the fibre-class
map `TauCeti.TopCat.serreDiskFiberClassMap` is the change of coefficients along
`M ⟶ H₀(p⁻¹(0); M)`, `m ↦ m [s 0]`. -/
theorem singularHomologyMap_comp_serreDiskFiberClassMap
    {s : _root_.TopCat.of (closedBall (0 : V) 1) ⟶ E} (hs : s ≫ p = 𝟙 _)
    (H : (ContinuousMap.id (closedBall (0 : V) 1)).Homotopy
      (ContinuousMap.const (closedBall (0 : V) 1) ⟨0, mem_closedBall_self zero_le_one⟩))
    (n : ℕ) :
    TopPair.singularHomologyMap
        (TopPair.ofSubsetMap s (s.mapsTo_preimage_of_comp_eq hs {x | (x : V) ∈ sphere (0 : V) 1}))
          M n ≫
        serreDiskFiberClassMap hp M n ≫
        TopPair.twistedHomologyCoefficientMap _
          (LocalCoefficientSystem.isoConstantOfHomotopy (X := _root_.TopCat.of _) H
            (serreFiberLocalSystem hp M 0)).hom n ≫
        (TopPair.twistedHomologyConstantIso _ ((serreFiberLocalSystem hp M 0).obj
          (FundamentalGroupoid.mk ⟨0, mem_closedBall_self zero_le_one⟩)) n).hom =
      HomologicalComplex.homologyMap
        (((SSetPair.chainComplexFunctor (ModuleCat.{u} R)).map
          (singularHomology₀Section (X := p.fiber ⟨0, mem_closedBall_self zero_le_one⟩) M
              ⟨s ⟨0, mem_closedBall_self zero_le_one⟩, ConcreteCategory.congr_hom hs _⟩ ≫
            (serreFiberLocalSystemObjIso hp M 0
              (FundamentalGroupoid.mk ⟨0, mem_closedBall_self zero_le_one⟩)).inv)).app
          (TopPair.toSSetPair.obj (TopPair.ofSubset
            ((𝟙 (_root_.TopCat.of (closedBall (0 : V) 1))) ⁻¹' {x | (x : V) ∈ sphere (0 : V) 1}))))
        n := by
  refine TopPair.singularHomologyMap_comp_sectionHomologyMap_of_comp_eq_id _ _ _ _ ?_ _ _
    (fun x ↦ ?_) n
  · exact TopPair.hom_ext_of_fst _ (by
      rw [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
      exact hs)
  · -- The section and the trivialization are indexed by the fundamental groupoid of the first
    -- space of an `ofSubset` pair, which is the total space only up to unfolding the pair, so
    -- their evaluation lemmas match only up to that unfolding.
    erw [serreFiberClassSection_app, LocalCoefficientSystem.isoConstantOfHomotopy_hom_app]
    refine singularHomology₀Section_comp_map_of_section hs (H.evalAt _) _ ?_
    rw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
    exact congrArg s (ConcreteCategory.congr_hom hs _)

variable {hp} [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Under the identification of `Hᵣ(E, p⁻¹(Sʳ⁻¹); M)` with the zeroth homology of the fibre over
the centre (`TauCeti.TopCat.singularHomologyPreimageSphereIso`), the class of a point `y` of that
fibre is the image, under the map induced by a section `s` with `s 0` joined to `y`, of the class
of the centre in the same identification for the identity fibration of the disk. -/
private lemma singularHomology₀Section_comp_singularHomologyPreimageSphereIso_inv
    {s : _root_.TopCat.of (closedBall (0 : V) 1) ⟶ E} (hs : s ≫ p = 𝟙 _)
    {y : _root_.TopCat.of (p ⁻¹' {x | (x : V) = 0})}
    (hy : Joined y ⟨s ⟨0, mem_closedBall_self zero_le_one⟩,
      congrArg Subtype.val (ConcreteCategory.congr_hom hs _)⟩) :
    singularHomology₀Section M y ≫
        (singularHomologyPreimageSphereIso M hp 0 (finrank ℝ V) (zero_add _)).inv =
      singularHomology₀Section M (X := _root_.TopCat.of
          ((𝟙 (_root_.TopCat.of (closedBall (0 : V) 1))) ⁻¹' {x | (x : V) = 0}))
          ⟨⟨0, mem_closedBall_self zero_le_one⟩, rfl⟩ ≫
        (singularHomologyPreimageSphereIso M (serreFibrations.id_mem _) 0 (finrank ℝ V)
          (zero_add _)).inv ≫
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap s (s.mapsTo_preimage_of_comp_eq hs _)) M (finrank ℝ V) := by
  -- The section restricts to a map `g` from the centre of the disk to the fibre over it, which
  -- the disk computations intertwine with the map induced by `s`.
  let g : _root_.TopCat.of ((𝟙 (_root_.TopCat.of (closedBall (0 : V) 1))) ⁻¹' {x | (x : V) = 0}) ⟶
      _root_.TopCat.of (p ⁻¹' {x | (x : V) = 0}) :=
    _root_.TopCat.ofHom ⟨fun x ↦ ⟨s x.val,
      (congrArg Subtype.val (ConcreteCategory.congr_hom hs x.val)).trans x.prop⟩, by fun_prop⟩
  have hnat := singularHomologyPreimageSphereIso_hom_naturality M (serreFibrations.id_mem _) hp hs
    g (fun _ ↦ rfl) 0 (finrank ℝ V) (zero_add _)
  have hy' : Joined y (g ⟨_, rfl⟩) := hy
  rw [singularHomology₀Section_eq_of_joined M hy', ← singularHomology₀Section_naturality_assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [Iso.comp_inv_eq, Category.assoc, hnat, Iso.inv_hom_id_assoc]

variable {hp M} [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Read through the identification of `Hᵣ(Dʳ, Sʳ⁻¹; –)` with the zeroth homology of the centre
(`TauCeti.TopCat.singularHomologyPreimageSphereIso` for the identity fibration of the disk), the
map induced by a section `s`, followed by the fibre-class map and the trivialization of the local
system along a contraction `H`, is the change of coefficients `M ⟶ H₀(p⁻¹(0); M)`,
`m ↦ m [s 0]`, on the homology of that point. -/
private lemma singularHomologyPreimageSphereIso_inv_comp_serreDiskFiberClassMap
    {s : _root_.TopCat.of (closedBall (0 : V) 1) ⟶ E} (hs : s ≫ p = 𝟙 _)
    (H : (ContinuousMap.id (closedBall (0 : V) 1)).Homotopy
      (ContinuousMap.const (closedBall (0 : V) 1) ⟨0, mem_closedBall_self zero_le_one⟩)) :
    (singularHomologyPreimageSphereIso M (serreFibrations.id_mem _) 0 (finrank ℝ V)
        (zero_add _)).inv ≫
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap s (s.mapsTo_preimage_of_comp_eq hs _)) M (finrank ℝ V) ≫
      serreDiskFiberClassMap hp M (finrank ℝ V) ≫
      TopPair.twistedHomologyCoefficientMap _
        (LocalCoefficientSystem.isoConstantOfHomotopy (X := _root_.TopCat.of _) H
          (serreFiberLocalSystem hp M 0)).hom (finrank ℝ V) ≫
      (TopPair.twistedHomologyConstantIso _ ((serreFiberLocalSystem hp M 0).obj
        (FundamentalGroupoid.mk ⟨0, mem_closedBall_self zero_le_one⟩)) (finrank ℝ V)).hom ≫
      (singularHomologyPreimageSphereIso _ (serreFibrations.id_mem _) 0 (finrank ℝ V)
        (zero_add _)).hom =
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) 0).map
      (singularHomology₀Section (X := p.fiber ⟨0, mem_closedBall_self zero_le_one⟩) M
          ⟨s ⟨0, mem_closedBall_self zero_le_one⟩, ConcreteCategory.congr_hom hs _⟩ ≫
        (serreFiberLocalSystemObjIso hp M 0
          (FundamentalGroupoid.mk ⟨0, mem_closedBall_self zero_le_one⟩)).inv)).app
      (_root_.TopCat.of ((𝟙 (_root_.TopCat.of (closedBall (0 : V) 1))) ⁻¹' {x | (x : V) = 0})) := by
  rw [reassoc_of% singularHomologyMap_comp_serreDiskFiberClassMap hs H (finrank ℝ V),
    ← singularHomologyPreimageSphereIso_hom_coefficient_naturality, Iso.inv_hom_id_assoc]

variable {hp} [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- **The fibre-class map over a disk is an isomorphism.** For a Serre fibration `p : E ⟶ Dʳ` over
the closed unit ball of a real normed space of finite dimension `r`, the fibre-class map
`Hᵣ(E, p⁻¹(Sʳ⁻¹); M) ⟶ Hᵣ(Dʳ, Sʳ⁻¹; H₀(F))` is an isomorphism. Both sides are `H₀(p⁻¹(0); M)`:
the source by the computation of the homology of a fibration over a disk
(`TauCeti.TopCat.singularHomologyPreimageSphereIso`), the target because the local system is
constant on the disk and the disk computation is natural in the coefficient module
(`TauCeti.TopCat.singularHomologyPreimageSphereIso_hom_coefficient_naturality`); under these
identifications the fibre-class map sends the class of each point of `p⁻¹(0)` to itself, as
computed along a section through it
(`TauCeti.TopCat.singularHomologyMap_comp_serreDiskFiberClassMap` and
`TauCeti.TopCat.exists_section_of_mem_serreFibrations_closedBall`). -/
theorem isIso_serreDiskFiberClassMap :
    IsIso (C := ModuleCat.{u} R) (serreDiskFiberClassMap hp M (finrank ℝ V)) := by
  let o : closedBall (0 : V) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let B := _root_.TopCat.of (closedBall (0 : V) 1)
  let L₀ : ModuleCat.{u} R := (serreFiberLocalSystem hp M 0).obj (FundamentalGroupoid.mk o)
  let P₀ : TopPair.{u} := TopPair.ofSubset ((𝟙 B) ⁻¹' {x | (x : V) ∈ sphere (0 : V) 1})
  let H := ContinuousMap.Homotopy.affineOfConvex (convex_closedBall (0 : V) 1) (.id _) (.const _ o)
  -- The identifications of both sides with the homology of the fibre over the centre.
  let Ψ := singularHomologyPreimageSphereIso M hp 0 (finrank ℝ V) (zero_add _)
  let Θ := fun N : ModuleCat.{u} R ↦
    singularHomologyPreimageSphereIso N (serreFibrations.id_mem B) 0 (finrank ℝ V) (zero_add _)
  let κ := TopPair.twistedHomologyCoefficientIso.{_, u, u} (P := P₀)
      (LocalCoefficientSystem.isoConstantOfHomotopy (X := B) H
        (serreFiberLocalSystem hp M 0)) (finrank ℝ V) ≪≫
    TopPair.twistedHomologyConstantIso.{_, u, u} P₀ L₀ (finrank ℝ V)
  -- The fibre of the identity over the centre is a point.
  let c₀ : _root_.TopCat.of ((𝟙 B) ⁻¹' {x | (x : V) = 0}) := ⟨o, rfl⟩
  have : PathConnectedSpace (_root_.TopCat.of ((𝟙 B) ⁻¹' {x | (x : V) = 0})) :=
    ⟨⟨c₀⟩, fun x y ↦ (Subtype.ext (Subtype.ext (x.prop.trans y.prop.symm)) : x = y) ▸ .refl x⟩
  have : IsIso (singularHomology₀Section L₀ c₀) :=
    ⟨⟨_, singularHomology₀Section_singularHomology₀ε L₀ c₀,
      singularHomology₀ε_singularHomology₀Section L₀ c₀⟩⟩
  -- The two fibres over the centre, as a preimage of `{x | x = 0}` and of `{0}`, agree.
  let e : _root_.TopCat.of (p ⁻¹' {x | (x : V) = 0}) ≅ p.fiber o :=
    _root_.TopCat.isoOfHomeo (Homeomorph.setCongr (Set.ext fun _ ↦
      ⟨fun hx ↦ Subtype.ext hx, fun hx ↦ congrArg Subtype.val hx⟩))
  have hT : Ψ.inv ≫ serreDiskFiberClassMap hp M (finrank ℝ V) ≫ κ.hom ≫ (Θ L₀).hom =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) 0).obj M).map e.hom ≫
        (serreFiberLocalSystemObjIso hp M 0 (FundamentalGroupoid.mk o)).inv ≫
        singularHomology₀Section L₀ c₀ := by
    refine singularHomology₀_hom_ext M fun y ↦ ?_
    obtain ⟨s, hs, hy⟩ := exists_section_of_mem_serreFibrations_closedBall hp (e.hom y)
    have hjy := hy.map e.inv.hom.continuous
    rw [show e.inv.hom (e.hom y) = y from ConcreteCategory.congr_hom e.hom_inv_id y] at hjy
    have hΨ :=
      singularHomology₀Section_comp_singularHomologyPreimageSphereIso_inv (hp := hp) M hs hjy
    have hκ : κ.hom = TopPair.twistedHomologyCoefficientMap _
        (LocalCoefficientSystem.isoConstantOfHomotopy (X := B) H
          (serreFiberLocalSystem hp M 0)).hom (finrank ℝ V) ≫
        (TopPair.twistedHomologyConstantIso _ L₀ (finrank ℝ V)).hom :=
      congrArg (· ≫ _) (TopPair.twistedHomologyCoefficientIso_hom _ _)
    rw [← Category.assoc, hΨ, hκ]
    simp only [Category.assoc]
    rw [singularHomologyPreimageSphereIso_inv_comp_serreDiskFiberClassMap hs H]
    -- Both sides are the class of `s 0` in the fibre over the centre, carried to the point class
    -- with coefficients in that fibre's zeroth homology.
    exact (singularHomology₀Section_coefficient_naturality _ c₀).trans
      ((Category.assoc _ _ _).trans ((congrArg (· ≫ _)
        (singularHomology₀Section_eq_of_joined M hy).symm).trans
          (singularHomology₀Section_naturality_assoc M e.hom y _).symm))
  rw [← isIso_comp_right_iff _ (κ.hom ≫ (Θ L₀).hom), ← isIso_comp_left_iff Ψ.inv, hT]
  infer_instance

end TauCeti.TopCat
