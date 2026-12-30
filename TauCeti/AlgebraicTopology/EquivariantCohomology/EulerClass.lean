/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EquivariantCohomology.Torus
public import TauCeti.Topology.VectorBundle.Associated.EulerClass.Weight
public import TauCeti.Topology.VectorBundle.Orientation.Complex.CoefficientEulerClass
public import TauCeti.Topology.VectorBundle.Thom.SelfCompleting
import TauCeti.AlgebraicTopology.Cohomology.BaseChange.Cup
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Regular
import TauCeti.RepresentationTheory.Compact.Commutative

/-!
# Equivariant Euler classes of a torus and equivariant Morse exact sequences

Let `T = (S¹)^ι` be a torus with Milnor's classifying space `BT`, let `Y` be a path-connected space
with trivial action, and let `N → Y` be a complex vector bundle on which `T` acts by automorphisms.
The Borel construction of `N` is a bundle `E = ET ×_T N` over `BT × Y`, whose restriction to a
slice `BT × {y}` is the bundle `ET ×_T V` associated with the representation `V = N_y`. This file
proves that, if `V` has no nonzero fixed vector, then the Euler class of `E` is a regular element
(a nonzero divisor) of the cohomology ring `H*(BT × Y; k)`, for `k` an integral domain of
characteristic zero over which the homology of `Y` is free of finite rank in every degree
(`TauCeti.EquivariantCohomology.isRegular_complexEulerClassCoeff_of_fiberwise_slice`). The steps
are:

* The Euler class of `ET ×_T V` is the product of the weights of `V`
  (`TauCeti.EquivariantCohomology.of_complexEulerClassCoeff_associatedBundle_eq_prod_weight`, for
  any topological group and a representation with a basis of weight vectors).
* The weights are nonzero, so their product is a nonzero divisor of the polynomial ring `H*(BT; k)`
  (`TauCeti.EquivariantCohomology.isRegular_complexEulerClassCoeff_associatedBundle_torus`).
* Regularity of a class on `BT × Y` is detected on the slice `BT × {y}`
  (`TopCat.isRegular_of_isRegular_singularCohomologyMap_slice`).

The bundle `E` enters only through its restriction to one slice: the statements hold for every
complex vector bundle over `BT × Y` with a fibrewise isomorphism from `ET ×_T V` to its restriction
to `BT × {y}`.

Over a field `K`, a complex vector bundle also has Thom classes with coefficients in `K`, and each
has an Euler class. If the Euler class of the bundle is regular, then so is that of every Thom class
(`TauCeti.IsThomClass.isRegular_eulerClass_of_isRegular_complexEulerClassCoeff`), since the former
is a multiple of the latter by the exactness of the Gysin sequence.

By the self-completing principle this gives the **equivariant Morse exact sequences**. Let `(X, A)`
be a pair with a map `(D(E), S(E)) ⟶ (X, A)` that is an isomorphism on relative cohomology over a
field `K` of characteristic zero, such as the Borel constructions of two sublevel sets of an
invariant Morse–Bott function, when `Y` is the critical manifold between them, `T` fixes `Y`, and
`N` is the negative normal bundle. Then `0 → Hᵐ(X, A) → Hᵐ(X) → Hᵐ(A) → 0` is exact in every degree
(`TauCeti.EquivariantCohomology.shortExact_singularCohomology_of_fiberwise_slice`), and
`dim Hᵐ(X) = dim Hᵖ(BT × Y) + dim Hᵐ(A)` for `m = p + 2 rank N`
(`TauCeti.EquivariantCohomology.finrank_singularCohomology_eq_add_of_fiberwise_slice`).

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philosophical
  Transactions of the Royal Society A 308 (1983), 523–615, Proposition 13.4.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2 (equivariant Euler classes as products of weights).
* F. C. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical
  Notes 31, Princeton University Press (1984), Part I, §§4–5.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory DirectSum Limits Metric Module MonoidalCategory

namespace TauCeti

section ThomClass

variable {B : Type} [TopologicalSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
  {r : ℕ} (hF : finrank ℂ F = r + 1)

local instance instVectorBundleRealThomClassEulerClass : VectorBundle ℝ F E :=
  VectorBundle.restrictScalars ℝ ℂ F E

/-- **Regularity does not depend on the Thom class.** Let `K` be a field, and suppose that the
Euler class of a complex vector bundle `E` is a regular element of `H*(B; K)`. Then the Euler class
of every Thom class of `E` with coefficients in `K` is regular. -/
theorem IsThomClass.isRegular_eulerClass_of_isRegular_complexEulerClassCoeff
    {K : Type} [Field K]
    {u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)}
    (hu : IsThomClass F E u)
    (hreg : IsRegular (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) n : Type)) (2 * (r + 1))
        (complexEulerClassCoeff F E hF K))) :
    IsRegular (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology
      (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) n : Type)) (finrank ℝ F)
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E (finrank ℝ F) u)) :=
  hu.isRegular_eulerClass_of_isRegular (p := 0)
    (by rw [finrank_real_eq_two_mul_finrank_complex, hF, zero_add])
    (singularCohomologyMap_zeroSectionComplProjHom_complexEulerClassCoeff F E hF K) hreg

end ThomClass

namespace EquivariantCohomology

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

section Weights

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] {r : ℕ}
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]
  (k : Type) [CommRing k]

/-- The cup product of the first Chern classes of the lines `EG ×_{χⱼ} ℂ`, read with coefficients
in `k`, is the product of the classes of the weights `χⱼ`. -/
private theorem of_degreeTwoCupMultilinear_eq_prod_weight (χ : Fin (r + 1) → G →ₜ* Circle) :
    DirectSum.of (fun i ↦ ((TopCat.of (MilnorClassifyingSpace G)).singularCohomology
      (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) (2 * i) : Type)) (r + 1)
      ((TopCat.of (MilnorClassifyingSpace G)).singularCohomologyRingCoefficientMap
        (Int.castRingHom k) (2 * (r + 1))
        ((TopCat.of (MilnorClassifyingSpace G)).uliftIntegralCohomologyEquiv (2 * (r + 1))
          ((TopCat.of (MilnorClassifyingSpace G)).degreeTwoCupMultilinear r fun j ↦
            PrincipalBundle.characterFirstChernClass (MilnorBundleFiber G) (χ j)))) =
      ∏ j, weight k (.ofMul (χ j)) := by
  induction r with
  | zero => rw [Fin.prod_univ_one, weight_ofMul, TopCat.degreeTwoCupMultilinear_zero_apply]
  | succ r ih =>
    let X := TopCat.of (MilnorClassifyingSpace G)
    let c := fun j ↦ PrincipalBundle.characterFirstChernClass (MilnorBundleFiber G) (χ j)
    have hdeg : 2 * 1 + 2 * (r + 1) = 2 * (r + 1 + 1) := by omega
    -- The integral step, in the degrees `2 * i` of the even cohomology ring. The lemmas on
    -- `degreeTwoCupMultilinear` write the degree `2 * (r + 1)` as `2 * r + 2` and the family
    -- `fun j ↦ c j.succ` as `Fin.tail c`. Both agree by definition, but the degree occurs in the
    -- types of the classes, so `rw` cannot change it.
    have hstep : X.uliftIntegralCohomologyEquiv (2 * (r + 1 + 1))
        (X.degreeTwoCupMultilinear (r + 1) c) =
        -- the `ℤ`-linear structure of the codomain of `TopCat.uliftIntegralCohomologyEquiv`
        (letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
        X.singularCup ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom
          (2 * 1) (2 * (r + 1)) (2 * (r + 1 + 1)) hdeg
          (X.uliftIntegralCohomologyEquiv (2 * 1) (c 0))
          (X.uliftIntegralCohomologyEquiv (2 * (r + 1))
            (X.degreeTwoCupMultilinear r fun j ↦ c j.succ))) := by
      rw [TopCat.degreeTwoCupMultilinear_succ_apply]
      exact X.uliftIntegralCohomologyEquiv_singularCup _ _ _ hdeg _ _
    rw [Fin.prod_univ_succ, ← ih fun j ↦ χ j.succ, weight_ofMul, hstep,
      TopCat.singularCohomologyRingCoefficientMap_singularCup,
      TopCat.of_singularCup_evenSingularCohomology]

/-- **The equivariant Euler class of a representation is the product of its weights.** If
`b₀, …, b_r` is a basis of a complex representation `V` of `G` with `g • bⱼ = χⱼ(g) bⱼ`, then the
Euler class of the bundle `EG ×_G V` over `BG` is the product of the classes of the weights `χⱼ`
in the even cohomology ring of `BG`. -/
theorem of_complexEulerClassCoeff_associatedBundle_eq_prod_weight
    (b : Basis (Fin (r + 1)) ℂ V) (χ : Fin (r + 1) → G →ₜ* Circle)
    (hb : ∀ (g : G) j, g • b j = (χ j g : ℂ) • b j) (hV : finrank ℂ V = r + 1) :
    DirectSum.of (fun i ↦ ((TopCat.of (MilnorClassifyingSpace G)).singularCohomology
      (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) (2 * i) : Type)) (r + 1)
      (complexEulerClassCoeff V (AssociatedBundle G (MilnorBundleFiber G) V) hV k) =
      ∏ j, weight k (.ofMul (χ j)) := by
  rw [← of_degreeTwoCupMultilinear_eq_prod_weight, complexEulerClassCoeff_def,
    PrincipalBundle.complexEulerClass_associatedBundle_eq_degreeTwoCupMultilinear_of_basis
      (MilnorBundleFiber G) b χ hb hV]

end Weights

section Torus

variable {ι : Type} [Finite ι]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] {r : ℕ}
  [DistribMulAction (ι → sphere (0 : ℂ) 1) V] [SMulCommClass (ι → sphere (0 : ℂ) 1) ℂ V]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) V]

/-- **The equivariant Euler class of a representation without fixed vectors is regular.** If a
continuous complex representation `V` of the torus `T` has no nonzero fixed vector, then the Euler
class of `ET ×_T V` is a regular element of `H*(BT; k)`, for every integral domain `k` of
characteristic zero. -/
theorem isRegular_complexEulerClassCoeff_associatedBundle_torus
    (k : Type) [CommRing k] [IsDomain k] [CharZero k] (hV : finrank ℂ V = r + 1)
    (hfix : ∀ v : V, (∀ t : ι → sphere (0 : ℂ) 1, t • v = v) → v = 0) :
    IsRegular (DirectSum.of (fun n ↦ ((TopCat.of (MilnorClassifyingSpace
      (ι → sphere (0 : ℂ) 1))).singularCohomology
        (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) n : Type)) (2 * (r + 1))
      (complexEulerClassCoeff V (AssociatedBundle (ι → sphere (0 : ℂ) 1)
        (MilnorBundleFiber (ι → sphere (0 : ℂ) 1)) V) hV k)) := by
  -- A basis of weight vectors; none of the weights is trivial.
  obtain ⟨b, χ, hχ⟩ := Representation.exists_basis_apply_eq_smul_of_continuous
    (Representation.ofDistribMulAction ℂ (ι → sphere (0 : ℂ) 1) V) fun f v ↦
      (LinearMap.continuous_of_finiteDimensional f).comp (continuous_id.smul continuous_const)
  let e := finCongr hV
  have hb (t : ι → sphere (0 : ℂ) 1) (j : Fin (r + 1)) :
      t • b.reindex e j = ((χ (e.symm j) : (ι → sphere (0 : ℂ) 1) →ₜ* Circle) t : ℂ) •
        b.reindex e j := by
    rw [Basis.reindex_apply]
    exact hχ t _
  have hne (j : Fin (r + 1)) : (χ (e.symm j) : (ι → sphere (0 : ℂ) 1) →ₜ* Circle) ≠ 1 := fun h ↦
    (b.reindex e).ne_zero j (hfix _ fun t ↦ by rw [hb, h]; simp)
  rw [← TopCat.evenSingularCohomologyInclusion_of]
  refine TopCat.isRegular_evenSingularCohomologyInclusion
    (fun _ hn ↦ isZero_singularCohomology_milnorClassifyingSpace_torus_of_odd ι k hn) ?_
  rw [of_complexEulerClassCoeff_associatedBundle_eq_prod_weight k (b.reindex e)
    (fun j ↦ χ (e.symm j)) hb hV]
  exact nonzeroWeightSubmonoid_torus_le_nonZeroDivisors k (Submonoid.prod_mem _ fun j _ ↦
    weight_mem_nonzeroWeightSubmonoid fun h ↦ hne j (ofMul_eq_zero.1 h))

variable {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  {E : MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1) × Y → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
  (hV : finrank ℂ V = r + 1) (hfix : ∀ v : V, (∀ t : ι → sphere (0 : ℂ) 1, t • v = v) → v = 0)
  (hF : finrank ℂ F = r + 1) (y : Y)
  {φ : ∀ b, AssociatedBundle (ι → sphere (0 : ℂ) 1)
    (MilnorBundleFiber (ι → sphere (0 : ℂ) 1)) V b ≃L[ℂ] E (b, y)}
  (hφ : Continuous fun v : TotalSpace V (AssociatedBundle (ι → sphere (0 : ℂ) 1)
    (MilnorBundleFiber (ι → sphere (0 : ℂ) 1)) V) ↦
      TotalSpace.mk' F (v.proj, y) (φ v.proj v.snd))

include hV hfix hφ in
/-- **Euler classes over a fixed component are regular.** Let `Y` be a path-connected space whose
homology with coefficients in `k`, an integral domain of characteristic zero, is free of finite rank
in every degree. Let `E` be a complex vector bundle over `BT × Y` whose restriction to a slice
`BT × {y}` is isomorphic to `ET ×_T V` for a representation `V` of the torus `T` without nonzero
fixed vectors. Then the Euler class of `E` is a regular element of `H*(BT × Y; k)`. -/
theorem isRegular_complexEulerClassCoeff_of_fiberwise_slice
    (k : Type) [CommRing k] [IsDomain k] [CharZero k]
    [∀ p, Module.Free k (((singularHomologyFunctor (ModuleCat.{0} k) p).obj
      (𝟙_ (ModuleCat.{0} k))).obj (TopCat.of Y))]
    [∀ p, Module.Finite k (((singularHomologyFunctor (ModuleCat.{0} k) p).obj
      (𝟙_ (ModuleCat.{0} k))).obj (TopCat.of Y))] :
    IsRegular (DirectSum.of (fun n ↦ ((TopCat.of (MilnorClassifyingSpace
      (ι → sphere (0 : ℂ) 1) × Y)).singularCohomology
        (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) n : Type)) (2 * (r + 1))
      (complexEulerClassCoeff F E hF k)) := by
  have h := isRegular_complexEulerClassCoeff_associatedBundle_torus k hV hfix
  rw [complexEulerClassCoeff_eq_singularCohomologyMap_of_fiberwise hF k hV
    (g := ⟨fun b ↦ (b, y), by fun_prop⟩) hφ] at h
  have : PathConnectedSpace (TopCat.of Y) := ‹_›
  exact TopCat.isRegular_of_isRegular_singularCohomologyMap_slice
    (X := TopCat.of (MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1))) (Y := TopCat.of Y) y _ h

local instance instVectorBundleRealEquivariantEulerClass : VectorBundle ℝ F E :=
  VectorBundle.restrictScalars ℝ ℂ F E

include hV hfix hF hφ in
/-- Under the hypotheses of
`TauCeti.EquivariantCohomology.isRegular_complexEulerClassCoeff_of_fiberwise_slice`, over a field
`K` of characteristic zero, the bundle `E` has a Thom class with coefficients in `K` whose Euler
class is a regular element of `H*(BT × Y; K)`. -/
theorem exists_isThomClass_isRegular_eulerClass_of_fiberwise_slice (K : Type) [Field K]
    [CharZero K]
    [∀ p, Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) p).obj
      (𝟙_ (ModuleCat.{0} K))).obj (TopCat.of Y))] :
    ∃ u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F),
      IsThomClass F E u ∧ IsRegular (DirectSum.of (fun n ↦ ((TopCat.of (MilnorClassifyingSpace
        (ι → sphere (0 : ℂ) 1) × Y)).singularCohomology
          (𝟙_ (ModuleCat.{0} K)) K (𝟙_ (ModuleCat.{0} K)) n : Type)) (finrank ℝ F)
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E (finrank ℝ F) u)) := by
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  obtain ⟨u, hu⟩ := VectorBundleOrientation.exists_isThomClass
    (by rw [Fintype.card_fin, finrank_real_eq_two_mul_finrank_complex])
    (VectorBundleOrientation.complex F E) K
  exact ⟨u, hu, hu.isRegular_eulerClass_of_isRegular_complexEulerClassCoeff hF
    (isRegular_complexEulerClassCoeff_of_fiberwise_slice hV hfix hF y hφ K)⟩

variable {K : Type} [Field K] [CharZero K]
  [∀ p, Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) p).obj
    (𝟙_ (ModuleCat.{0} K))).obj (TopCat.of Y))]
  {ρ : TotalSpace F E → ℝ} (hρ : IsFiberGauge ρ) {P : TopPair.{0}}
  (ψ : gaugeDiscSpherePair ρ ⟶ P)
  (hψ : ∀ m, IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
    (M := ModuleCat.of K K) ψ m))

include hV hfix hF hφ hρ hψ in
/-- **The equivariant Morse exact sequences.** Let `K` be a field of characteristic zero, let `Y`
be a path-connected space whose homology with coefficients in `K` is finite-dimensional in every
degree, and let `E` be a complex vector bundle over `BT × Y` whose restriction to a slice
`BT × {y}` is isomorphic to `ET ×_T V`, for a representation `V` of the torus `T` without nonzero
fixed vectors. Let `(D(E), S(E)) ⟶ (X, A)` be a map of pairs from the disc and sphere bundles of a
fibre gauge that is an isomorphism on relative cohomology over `K`. Then
`0 → Hᵐ(X, A; K) → Hᵐ(X; K) → Hᵐ(A; K) → 0` is exact for every `m`. -/
theorem shortExact_singularCohomology_of_fiberwise_slice (m : ℕ) :
    (ShortComplex.mk (P.singularCohomologyπ (ModuleCat.of K K) K (ModuleCat.of K K) m)
      (TopCat.singularCohomologyMap P.map m)
      (P.singularCohomologyπ_comp_singularCohomologyMap _ K _ m)).ShortExact := by
  obtain ⟨u, hu, hreg⟩ :=
    exists_isThomClass_isRegular_eulerClass_of_fiberwise_slice hV hfix hF y hφ K
  exact hu.shortExact_singularCohomology_of_isRegular_eulerClass hreg hρ ψ hψ m

include hV hfix hF hφ hρ hψ in
/-- **Equivariant perfection across a critical level.** Under the hypotheses of
`TauCeti.EquivariantCohomology.shortExact_singularCohomology_of_fiberwise_slice`, for `E` of complex
rank `r + 1`, and if `Hᵐ(X; K)` is finite-dimensional,
`dim Hᵐ(X; K) = dim Hᵖ(BT × Y; K) + dim Hᵐ(A; K)` for `m = p + 2 (r + 1)`. -/
theorem finrank_singularCohomology_eq_add_of_fiberwise_slice {p m : ℕ} (h : p + 2 * (r + 1) = m)
    [Module.Finite K (P.fst.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) m)] :
    finrank K (P.fst.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) m) =
      finrank K ((TopCat.of (MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1) × Y)).singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) p) +
        finrank K (P.snd.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) m) := by
  obtain ⟨u, hu, hreg⟩ :=
    exists_isThomClass_isRegular_eulerClass_of_fiberwise_slice hV hfix hF y hφ K
  exact hu.finrank_singularCohomology_eq_add_of_isRegular_eulerClass hreg hρ ψ hψ
    (by rw [finrank_real_eq_two_mul_finrank_complex, hF, h])

end Torus

end EquivariantCohomology

end TauCeti
