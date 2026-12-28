/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Support
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor.Naturality
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor.Turaev

/-!
# The difference of two classes of vector fields is supported where they differ

Let `E` be an oriented rank-three vector bundle with fibre metrics over a closed three-manifold `M`,
such as its tangent bundle. When `E` has a nowhere vanishing section, the classes of such sections
form a torsor under `H²(M; ℤ)` (`TauCeti.VectorFieldClass.addTorsor`), so two such sections `V` and
`W` have a difference class `[W] - [V] ∈ H²(M; ℤ)`. This file shows that the difference class, and,
for a homological orientation of `M`, its Poincaré dual in `H₁(M; ℤ)`, only see the part of `M`
where `V` and `W` differ up to homotopy.

* **In cohomology.** If `V` and `W` are homotopic through sections without zeros over `A ⊆ M`, then
  `[W] - [V]` pulls back to zero along every smooth map with values in `A`
  (`TauCeti.VectorFieldClass.singularCohomologyMap_vsub_eq_zero`): the `Spinᶜ` structures of `V` and
  `W` agree there, and the action of `H²` on `Spinᶜ` structures is natural and free.
* **In homology.** Let `M` have a homological orientation. If `V` and `W` are homotopic through
  sections without zeros outside a closed set `K`, then the Poincaré dual of `[W] - [V]` lies in
  the image of `H₁(N; ℤ) → H₁(M; ℤ)` for every open neighbourhood `N` of `K`
  (`TauCeti.VectorFieldClass.poincareDual_vsub_mem_range`). In particular `[V] = [W]` when the
  inclusion of `N` is zero on `H₁(-; ℤ)`
  (`TauCeti.VectorFieldClass.mk_eq_mk_of_nonvanishingHomotopicOn_compl`), as it is for a ball `N`;
  Turaev's homology relation is defined by such changes inside balls.

The first Chern classes of the `Spinᶜ` structures of `V` and `W` differ by twice `[W] - [V]`, up to
a universal sign (`TauCeti.VectorFieldClass.firstChernClass_toSpinCIsoClass_eq_add_vsub`). For a
homological orientation of `M`, the same holds for the Poincaré duals
(`TauCeti.VectorFieldClass.poincareDual_firstChernClass_toSpinCIsoClass`).

## Main results

* `TauCeti.VectorFieldClass.singularCohomologyMap_vsub_eq_zero`: the difference class vanishes where
  the sections are homotopic.
* `TauCeti.VectorFieldClass.poincareDual_vsub_mem_range`: its Poincaré dual is carried by every open
  neighbourhood of a closed set outside which they are homotopic.
* `TauCeti.VectorFieldClass.mk_eq_mk_of_nonvanishingHomotopicOn_compl`: sections homotopic outside a
  set with a homologically trivial neighbourhood are in the same class.
* `TauCeti.VectorFieldClass.firstChernClass_toSpinCIsoClass_eq_add_vsub` and
  `TauCeti.VectorFieldClass.poincareDual_firstChernClass_toSpinCIsoClass`: the effect on the first
  Chern class, and on its Poincaré dual.

## References

* V. Turaev, *Torsion invariants of `Spinᶜ`-structures on 3-manifolds*, Mathematical Research
  Letters 4, 679–695.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, arXiv:math/0101206, Section 2.6.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Module MonoidalCategory Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.VectorFieldClass

/-- The forgetful functor from `ℤ`-modules to abelian groups does not change the values of a map. -/
private theorem forget₂_map_apply {A B : ModuleCat.{0} ℤ} (g : A ⟶ B) (a : A) :
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map g a = g a := by
  rw [ModuleCat.forget₂_map, AddCommGrpCat.ofHom_apply, AddMonoidHom.coe_ofClass]

variable {HM : Type*} [TopologicalSpace HM] {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : M → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3)) [T2Space M] [CompactSpace M]
  {V W : ∀ x, E x}
  {hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)} {hV₀ : ∀ x, V x ≠ 0}
  {hW : Continuous fun x ↦ (⟨x, W x⟩ : TotalSpace F E)} {hW₀ : ∀ x, W x ≠ 0}

/-! ### In cohomology -/

section Cohomology

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  (IM : ModelWithCorners ℝ EM HM) [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
  [IM.Boundaryless] (hEM : finrank ℝ EM = 3) (hF : finrank ℝ F = 3)

/-- **The difference class vanishes where the sections are homotopic.** Let `V` and `W` be nowhere
vanishing sections of `E`, homotopic through sections without zeros over `A ⊆ M`. Then the
difference class `[W] - [V] ∈ H²(M; ℤ)` pulls back to zero along every smooth map `f : N → M` with
values in `A`, for instance the inclusion of an open subset contained in `A`. -/
theorem singularCohomologyMap_vsub_eq_zero {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] {N : Type} [TopologicalSpace N] [ChartedSpace HN N]
    {IN : ModelWithCorners ℝ EN HN} [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] [T2Space N]
    [SecondCountableTopology N] [IN.Boundaryless] (f : C^∞⟮IN, N; IM, M⟯) {A : Set M}
    (hf : ∀ y, f y ∈ A) (h : NonvanishingHomotopicOn F A V W) :
    haveI : Nonempty (VectorFieldClass F E) := ⟨mk hV hV₀⟩
    haveI := IM.secondCountableTopology
    haveI := ChartedSpace.secondCountable_of_sigmaCompact HM M
    letI := addTorsor IM (V := E) s o hEM hF
    (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).map
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩) 2) (mk hW hW₀ -ᵥ mk hV hV₀) = 0 := by
  have : Nonempty (VectorFieldClass F E) := ⟨mk hV hV₀⟩
  have := IM.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact HM M
  have := Manifold.locallyCompact_of_finiteDimensional (M := N) IN
  exact (SpinCStructure.singularCohomologyMap_eq_zero_iff_pullback_eq _ f
    ((vsub_eq_iff IM s o hEM hF _ _ _).1 rfl)).2
      (pullback_toSpinCIsoClass_mk_eq s o hF f hf h)

/-- **First Chern classes and the difference class.** For two classes `v` and `w` of nowhere
vanishing sections, `c₁(𝔰(w)) = c₁(𝔰(v)) + 2 ε (w - v)` in `H²(M; ℤ)`, for the universal sign
`ε = TauCeti.circleBundleTransitionSign` relating the transition classes of circle bundles, through
which `H²(M; ℤ)` acts, to first Chern classes. -/
theorem firstChernClass_toSpinCIsoClass_eq_add_vsub (v w : VectorFieldClass F E) :
    haveI : Nonempty (VectorFieldClass F E) := ⟨v⟩
    haveI := IM.secondCountableTopology
    haveI := ChartedSpace.secondCountable_of_sigmaCompact HM M
    letI := addTorsor IM (V := E) s o hEM hF
    (toSpinCIsoClass s o hF w).firstChernClass = (toSpinCIsoClass s o hF v).firstChernClass +
      (2 * (circleBundleTransitionSign : ℤ)) •
        ((TopCat.of M).uliftIntCohomologyIso 2).inv (w -ᵥ v) := by
  have : Nonempty (VectorFieldClass F E) := ⟨v⟩
  have := IM.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact HM M
  let := addTorsor IM (V := E) s o hEM hF
  rw [← (vsub_eq_iff IM s o hEM hF (w -ᵥ v) v w).1 rfl,
    SpinCStructure.IsoClass.firstChernClass_vadd]

end Cohomology

/-! ### In homology -/

section Homology

-- Homological orientations and Poincaré duality use a model vector space `EM` in `Type` and an
-- atlas of `M` with values in `EM` itself; it may be the given atlas when `HM = EM`.
variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  (IM : ModelWithCorners ℝ EM HM) [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
  [IM.Boundaryless] (hEM : finrank ℝ EM = 3) (hF : finrank ℝ F = 3)
  [ChartedSpace EM M] (oM : HomologicalOrientation M EM 3)

/-- **The difference of two vector fields is dual to a class near where they differ.** Let `V` and
`W` be nowhere vanishing sections of `E`, homotopic through sections without zeros outside a closed
set `K` of the closed oriented three-manifold `M`. Then the Poincaré dual of the difference class
`[W] - [V] ∈ H²(M; ℤ)` lies in the image of `H₁(N; ℤ) → H₁(M; ℤ)` for every open `N ⊇ K`. -/
theorem poincareDual_vsub_mem_range {K : Set M} (hK : IsClosed K)
    (h : NonvanishingHomotopicOn F Kᶜ V W) (N : Opens M) (hKN : K ⊆ N) :
    haveI : Nonempty (VectorFieldClass F E) := ⟨mk hV hV₀⟩
    haveI := IM.secondCountableTopology
    haveI := ChartedSpace.secondCountable_of_sigmaCompact HM M
    letI := addTorsor IM (V := E) s o hEM hF
    oM.intCohomologyPoincareDualEquiv hEM (p := 2) (q := 1) rfl (mk hW hW₀ -ᵥ mk hV hV₀) ∈
      Set.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of N ⟶ TopCat.of M)).hom := by
  have : Nonempty (VectorFieldClass F E) := ⟨mk hV hV₀⟩
  have := IM.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact HM M
  let U : Opens M := ⟨Kᶜ, hK.isOpen_compl⟩
  refine (oM.intCohomologyPoincareDualEquiv_mem_range_iff hEM _ N _).2 ⟨K, hK.isCompact, hKN, ?_⟩
  -- By definition, the carrier of `U` is `Kᶜ` and the smooth inclusion of `U` is `Subtype.val`.
  exact (forget₂_map_apply _ _).symm.trans <| singularCohomologyMap_vsub_eq_zero s o IM hEM hF
    (N := U) (IN := IM) ⟨Subtype.val, contMDiff_subtypeVal⟩ (fun y ↦ y.property) h

include s IM oM hEM hF in
/-- **Vector fields homotopic outside a homologically trivial set are in the same class.** Let `V`
and `W` be nowhere vanishing sections of `E`, homotopic through sections without zeros outside a
closed set `K` with an open neighbourhood `N` whose inclusion is zero on `H₁(-; ℤ)`. Then `V` and
`W` have the same class for Turaev's homology relation. -/
theorem mk_eq_mk_of_nonvanishingHomotopicOn_compl {K : Set M} (hK : IsClosed K)
    (h : NonvanishingHomotopicOn F Kᶜ V W) (N : Opens M) (hKN : K ⊆ N)
    (hN : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).map
      (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩ : TopCat.of N ⟶ TopCat.of M) = 0) :
    mk hV hV₀ = mk hW hW₀ := by
  let o := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
  have : Nonempty (VectorFieldClass F E) := ⟨mk hV hV₀⟩
  have := IM.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact HM M
  let := addTorsor IM (V := E) s o hEM hF
  obtain ⟨z, hz⟩ := poincareDual_vsub_mem_range s o IM hEM hF (hV₀ := hV₀) (hW₀ := hW₀)
    (hV := hV) (hW := hW) oM hK h N hKN
  rw [hN, ModuleCat.hom_zero, LinearMap.zero_apply] at hz
  exact (eq_of_vsub_eq_zero ((oM.intCohomologyPoincareDualEquiv hEM (p := 2) (q := 1)
    rfl).injective (hz.symm.trans (map_zero _).symm))).symm

/-- **Poincaré duals of first Chern classes and the difference class.** For two classes `v` and `w`
of nowhere vanishing sections, `PD(c₁(𝔰(w))) = PD(c₁(𝔰(v))) + 2 ε PD(w - v)` in `H₁(M; ℤ)`, for the
universal sign `ε = TauCeti.circleBundleTransitionSign` relating the transition classes of circle
bundles, through which `H²(M; ℤ)` acts, to first Chern classes. -/
theorem poincareDual_firstChernClass_toSpinCIsoClass (v w : VectorFieldClass F E) :
    haveI : Nonempty (VectorFieldClass F E) := ⟨v⟩
    haveI := IM.secondCountableTopology
    haveI := ChartedSpace.secondCountable_of_sigmaCompact HM M
    letI := addTorsor IM (V := E) s o hEM hF
    oM.poincareDualEquiv hEM (p := 2) (q := 1) rfl ((TopCat.of M).uliftIntegralCohomologyEquiv 2
        (toSpinCIsoClass s o hF w).firstChernClass) =
      oM.poincareDualEquiv hEM (p := 2) (q := 1) rfl ((TopCat.of M).uliftIntegralCohomologyEquiv 2
        (toSpinCIsoClass s o hF v).firstChernClass) +
      (2 * (circleBundleTransitionSign : ℤ)) •
        oM.intCohomologyPoincareDualEquiv hEM (p := 2) (q := 1) rfl (w -ᵥ v) := by
  have : Nonempty (VectorFieldClass F E) := ⟨v⟩
  have := IM.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact HM M
  let := addTorsor IM (V := E) s o hEM hF
  rw [firstChernClass_toSpinCIsoClass_eq_add_vsub s o IM hEM hF v w, map_add, map_add,
    map_zsmul, map_zsmul, HomologicalOrientation.intCohomologyPoincareDualEquiv_apply]

end Homology

end TauCeti.VectorFieldClass
