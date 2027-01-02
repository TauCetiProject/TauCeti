/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.HopfLine
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.Pi
public import TauCeti.AlgebraicTopology.EquivariantCohomology.Localization
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Classifying
import TauCeti.Algebra.DirectSum.MvPolynomial
import TauCeti.Algebra.Module.LocalizedModule.Map
import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# The cohomology ring of the classifying space of a torus

Let `T = (S¹)^ι` be the torus of a finite type `ι`, let `BT` be Milnor's classifying space, and let
`k` be a commutative ring. Write `uᵢ ∈ H²(BT; k)` for the class of the coordinate character
`t ↦ tᵢ`, the image of the first Chern class of the line `ET ×_{χᵢ} ℂ`
(`TauCeti.EquivariantCohomology.torusClass`). This file proves that

`H*(BT; k) = k[uᵢ : i ∈ ι]`

(`TauCeti.EquivariantCohomology.torusEvenClassifyingCohomologyAlgEquiv` for the even cohomology
ring, and
`TauCeti.EquivariantCohomology.isZero_singularCohomology_milnorClassifyingSpace_torus_of_odd` for
the odd degrees), and that the character `t ↦ ∏ᵢ tᵢ ^ aᵢ` has the class `∑ᵢ aᵢ uᵢ`
(`TauCeti.EquivariantCohomology.weight_prod_torusCoordinate_zpow`).

The torus acts on `ET` on the right, and on the finite models `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι` by
`x · t = t • x`. With this convention `ET ×_{χᵢ} ℂ` restricts on the `i`-th factor `CPⁿ` to the
tautological line, so `uᵢ` restricts to `-hᵢ`, for `hᵢ` the hyperplane class
(`TauCeti.EquivariantCohomology.evenSingularCohomologyAlgHom_torusModelClassifyingMap_torusClass`).

The proof compares `BT` with `(CPⁿ)^ι` by the classifying map
`TauCeti.ComplexProjectiveSpace.torusModelClassifyingMap`, an isomorphism on cohomology in degrees
at most `2n`. The cohomology ring of `(CPⁿ)^ι` is the truncated polynomial ring on the restrictions
of the `uᵢ`. A polynomial relation between the `uᵢ`, or a class of `BT`, is seen by a large enough
`n`.

Over a domain `k` of characteristic zero, the class of a nonzero weight is a nonzero linear form in
a polynomial ring, so the products of nonzero weights, which the localization theorem inverts, are
nonzero divisors
(`TauCeti.EquivariantCohomology.nonzeroWeightSubmonoid_torus_le_nonZeroDivisors`).
Let `M` be a compact Hausdorff `T`-space whose fixed locus is an equivariant deformation retract of
an invariant open neighbourhood, as in
`TauCeti.EquivariantCohomology.bijective_localizedModule_map_fixedPoints`. If `H_T^*(M; k)` is
torsion-free over `H*(BT; k)`, it therefore embeds in the equivariant cohomology of the fixed locus
(`TauCeti.EquivariantCohomology.injective_map_fixedPoints_of_isTorsionFree`).

## Main definitions

* `TauCeti.EquivariantCohomology.torusClass k i`: the class `uᵢ` of the `i`-th coordinate character.
* `TauCeti.EquivariantCohomology.torusEvenClassifyingCohomologyAlgEquiv ι k`: the isomorphism from
  the polynomial ring `k[Xᵢ : i ∈ ι]` to the even cohomology ring of `BT`, sending `Xᵢ` to `uᵢ`.

## Main results

In the namespace `TauCeti.EquivariantCohomology`:

* `evenSingularCohomologyAlgHom_torusModelClassifyingMap_torusClass`: `uᵢ` restricts on `(CPⁿ)^ι`
  to the pullback of the first Chern class of the Hopf line along the `i`-th projection.
* `aeval_torusClass_homogeneousComponent` and `aeval_torusClass_mem_summand_iff`: evaluation at the
  classes `uᵢ` respects the gradings, and `H²ᵈ(BT; k)` corresponds to the homogeneous polynomials of
  degree `d`.
* `mem_span_range_torusClass_iff`: the ideal `(uᵢ)` of `H*(BT; k)` consists of the classes without
  component of degree zero.
* `isZero_singularCohomology_milnorClassifyingSpace_torus_of_odd`: `BT` has no odd cohomology.
* `weight_prod_torusCoordinate_zpow`: the class of the weight `a ∈ ℤ^ι` is `∑ᵢ aᵢ uᵢ`.
* `weight_torus_injective`: in characteristic zero, a weight is determined by its class.
* `nonzeroWeightSubmonoid_torus_le_nonZeroDivisors`: products of nonzero weights are nonzero
  divisors.
* `injective_map_fixedPoints_of_isTorsionFree`: over a domain of characteristic zero, torsion-free
  equivariant cohomology of a compact Hausdorff space is detected on the fixed locus, if the fixed
  locus is an equivariant deformation retract of an invariant open neighbourhood.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §§2–3.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 17.
-/

public section

noncomputable section

open CategoryTheory Limits Metric MonoidalCategory MvPolynomial
open scoped DirectSum

namespace TauCeti.EquivariantCohomology

open ComplexProjectiveSpace

variable {ι : Type} (k : Type) [CommRing k]

/-! ### The classes of the coordinate characters -/

/-- The class `uᵢ ∈ H²(BT; k)` of the coordinate character `t ↦ tᵢ` of the torus `T = (S¹)^ι`. -/
def torusClass (i : ι) : EvenClassifyingCohomology (ι → sphere (0 : ℂ) 1) k :=
  weight k (.ofMul (torusCoordinate i))

/-- The class of the coordinate character `t ↦ tᵢ` is `uᵢ`. -/
@[simp]
theorem weight_torusCoordinate (i : ι) :
    weight k (.ofMul (torusCoordinate i)) = torusClass k i :=
  (rfl)

/-- The class `uᵢ` is homogeneous of degree one: it is the first Chern class of the line
`ET ×_{χᵢ} ℂ` of the coordinate character `χᵢ`, read with coefficients in `k`, in the summand
`H²(BT; k)` of the even cohomology ring. -/
theorem torusClass_eq_of (i : ι) :
    torusClass k i = DirectSum.of _ 1
      (TopCat.singularCohomologyRingCoefficientMap _ (Int.castRingHom k) 2
        (TopCat.uliftIntegralCohomologyEquiv _ 2
          (PrincipalBundle.characterFirstChernClass
            (MilnorBundleFiber (ι → sphere (0 : ℂ) 1)) (torusCoordinate i)))) :=
  weight_ofMul k _

/-- The classes of the coordinate characters have no component of degree zero. -/
@[simp]
theorem torusClass_apply_zero (i : ι) : torusClass k i 0 = 0 := by
  rw [torusClass_eq_of, DirectSum.of_eq_of_ne _ _ _ zero_ne_one]

/-- **Evaluation at the classes `uᵢ` respects the gradings**: the value of the homogeneous component
of degree `d` of a polynomial `p` is the component in `H²ᵈ(BT; k)` of the value of `p`. -/
theorem aeval_torusClass_homogeneousComponent (p : MvPolynomial ι k) (d : ℕ) :
    aeval (torusClass k) (homogeneousComponent d p) =
      DirectSum.of _ d (aeval (torusClass k) p d) := by
  rw [funext (torusClass_eq_of k), DirectSum.aeval_of_one_homogeneousComponent]

/-- **The class of a weight of the torus**: the character `t ↦ ∏ᵢ tᵢ ^ aᵢ` has class
`∑ᵢ aᵢ uᵢ`. -/
theorem weight_prod_torusCoordinate_zpow [Fintype ι] (a : ι → ℤ) :
    weight k (.ofMul (∏ i, torusCoordinate i ^ a i)) = ∑ i, a i • torusClass k i := by
  simp

/-! ### Restriction to the finite models -/

variable [Finite ι]

/-- **The restriction of `uᵢ` to the finite models.** The class `uᵢ` restricts on `(CPⁿ)^ι` to the
pullback of the first Chern class of the Hopf line along the `i`-th projection. -/
@[simp]
theorem evenSingularCohomologyAlgHom_torusModelClassifyingMap_torusClass (n : ℕ) (i : ι) :
    TopCat.evenSingularCohomologyAlgHom (TopCat.ofHom (torusModelClassifyingMap ι n))
      (torusClass k i) = piClass (hopfLineClass k n) i := by
  rw [← weight_torusCoordinate, weight_ofMul, piClass_eq_of, hopfLineClass_def]
  refine (TopCat.evenSingularCohomologyAlgHom_of _ _).trans (congrArg (DirectSum.of _ 1) ?_)
  refine (TopCat.singularCohomologyRingCoefficientMap_naturality _ _ 2 _).symm.trans ?_
  refine Eq.trans ?_ (TopCat.singularCohomologyRingCoefficientMap_naturality _ _ 2 _)
  rw [← TopCat.uliftIntegralCohomologyEquiv_naturality,
    ← TopCat.uliftIntegralCohomologyEquiv_naturality,
    ← characterFirstChernClass_torusModel_eq_map_classifyingMap,
    characterFirstChernClass_torusModel_torusCoordinate]
  -- The projection `ContinuousMap.eval i` is the bundled projection of `piClass_eq_of`.
  have hi : ContinuousMap.eval i =
      (⟨fun x : ι → ComplexProjectiveSpace n ↦ x i, continuous_apply i⟩ : C(_, _)) :=
    ContinuousMap.ext fun x ↦ by
      simp only [ContinuousMap.eval_apply, Function.eval, ContinuousMap.coe_mk]
  rw [hi]

/-- The value of a polynomial at the classes `uᵢ` restricts on `(CPⁿ)^ι` to its value at the
pullbacks of the first Chern class of the Hopf line along the projections. -/
theorem evenSingularCohomologyAlgHom_torusModelClassifyingMap_aeval (n : ℕ)
    (p : MvPolynomial ι k) :
    TopCat.evenSingularCohomologyAlgHom (TopCat.ofHom (torusModelClassifyingMap ι n))
      (aeval (torusClass k) p) = aeval (piClass (hopfLineClass k n)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  simp

variable (ι) in
/-- Restriction from `BT` to `(CPⁿ)^ι` is an isomorphism on cohomology in degrees at most `2n`. -/
theorem isIso_singularCohomologyMap_torusModelClassifyingMap (R : Type) [Ring R]
    (S : Type*) [Ring S] [Linear S (ModuleCat.{0} R)] (M : ModuleCat.{0} R) {n m : ℕ}
    (hm : m ≤ 2 * n) :
    IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := S) (M := M)
      (TopCat.ofHom (torusModelClassifyingMap ι n)) m) :=
  (isNConnected_torusModelClassifyingMap ι n).isIso_singularCohomologyMap R S M (by omega)

variable (ι) in
/-- **The classifying space of a torus has no odd cohomology.** -/
theorem isZero_singularCohomology_milnorClassifyingSpace_torus_of_odd {m : ℕ} (hm : Odd m) :
    IsZero ((TopCat.of (MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1))).singularCohomology
      (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) m) :=
  -- The coefficients `𝟙_ (ModuleCat k)` are `ModuleCat.of k k` by definition.
  haveI := isIso_singularCohomologyMap_torusModelClassifyingMap ι k k (𝟙_ (ModuleCat.{0} k))
    (n := m) (m := m) (by omega)
  (isZero_singularCohomology_pi_of_odd (n := m) (K := k) (ι := ι) hm).of_iso
    (asIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := 𝟙_ (ModuleCat.{0} k)) (TopCat.ofHom (torusModelClassifyingMap ι m)) m))

/-! ### The cohomology ring -/

/-- The classes of the coordinate characters satisfy no polynomial relation. -/
private theorem injective_aeval_torusClass :
    Function.Injective (aeval (R := k) (torusClass k (ι := ι))) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp ↦ ?_
  let n := p.totalDegree + 1
  refine eq_zero_of_mem_restrictDegree_of_aeval_piClass_eq_zero
    (span_hopfLineClass_eq_top (n := n) k) ?_
    ((evenSingularCohomologyAlgHom_torusModelClassifyingMap_aeval k n p).symm.trans
      (by rw [hp, map_zero]))
  exact (mem_restrictDegree _ _ _).2 fun e he i ↦
    ((e.le_degree i).trans (le_totalDegree he)).trans (Nat.le_succ _)

/-- The classes of the coordinate characters generate the even cohomology ring of `BT`. -/
private theorem surjective_aeval_torusClass :
    Function.Surjective (aeval (R := k) (torusClass k (ι := ι))) := by
  intro y
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add y z hy hz =>
    obtain ⟨p, rfl⟩ := hy
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p + q, map_add _ _ _⟩
  | of d g =>
    let f := TopCat.ofHom (torusModelClassifyingMap ι (d + 1))
    obtain ⟨p, hp⟩ := surjective_aeval_piClass (ι := ι)
      (span_hopfLineClass_eq_top (n := d + 1) k)
      (TopCat.evenSingularCohomologyAlgHom (k := k) f (DirectSum.of _ d g))
    -- In degree `d`, the value of `p` at the `uᵢ` has the same restriction as `g`.
    have hd : TopCat.singularCohomologyMap f (2 * d) (aeval (torusClass k) p d) =
        TopCat.singularCohomologyMap f (2 * d) g := by
      -- The restriction of the value at the `uᵢ` of the component of degree `d` of `p`.
      have h₁ := evenSingularCohomologyAlgHom_torusModelClassifyingMap_aeval k (d + 1)
        (homogeneousComponent d p)
      rw [aeval_torusClass_homogeneousComponent, TopCat.evenSingularCohomologyAlgHom_of] at h₁
      -- The value at the restrictions of the `uᵢ` of the component of degree `d` of `p`.
      have h₂ : aeval (piClass (hopfLineClass k (d + 1))) (homogeneousComponent d p) =
          DirectSum.of _ d (TopCat.singularCohomologyMap f (2 * d) g) := by
        rw [aeval_piClass_homogeneousComponent, hp, TopCat.evenSingularCohomologyAlgHom_of,
          DirectSum.of_eq_same]
      exact DirectSum.of_injective d (h₁.trans h₂)
    -- So the component of degree `d` of `p` takes the value `g`, since restriction to
    -- `(CPᵈ⁺¹)^ι` is injective in degree `2d`.
    refine ⟨homogeneousComponent d p, ?_⟩
    rw [aeval_torusClass_homogeneousComponent]
    -- The coefficients `𝟙_ (ModuleCat k)` are `ModuleCat.of k k` by definition.
    have := isIso_singularCohomologyMap_torusModelClassifyingMap ι k k (𝟙_ (ModuleCat.{0} k))
      (n := d + 1) (m := 2 * d) (by omega)
    exact congrArg _ ((ConcreteCategory.bijective_of_isIso
      (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := 𝟙_ (ModuleCat.{0} k))
        f (2 * d))).1 hd)

variable (ι) in
/-- **The cohomology ring of the classifying space of a torus is a polynomial ring.** For the torus
`T = (S¹)^ι` and every commutative ring `k`, evaluating polynomials at the classes
`uᵢ ∈ H²(BT; k)` of the coordinate characters is an isomorphism of `k`-algebras
`k[Xᵢ : i ∈ ι] ≃ ⨁ i, H²ⁱ(BT; k)`. With `k = ℤ` this is `H*(BT; ℤ) = ℤ[u₁, …, u_m]`; the odd
cohomology vanishes
(`TauCeti.EquivariantCohomology.isZero_singularCohomology_milnorClassifyingSpace_torus_of_odd`). -/
def torusEvenClassifyingCohomologyAlgEquiv :
    MvPolynomial ι k ≃ₐ[k] EvenClassifyingCohomology (ι → sphere (0 : ℂ) 1) k :=
  AlgEquiv.ofBijective (aeval (torusClass k))
    ⟨injective_aeval_torusClass k, surjective_aeval_torusClass k⟩

/-- The isomorphism `k[Xᵢ : i ∈ ι] ≃ H*(BT; k)` evaluates a polynomial at the classes `uᵢ`. -/
@[simp]
theorem torusEvenClassifyingCohomologyAlgEquiv_apply (p : MvPolynomial ι k) :
    torusEvenClassifyingCohomologyAlgEquiv ι k p = aeval (torusClass k) p :=
  (rfl)

/-- The isomorphism `k[Xᵢ : i ∈ ι] ≃ H*(BT; k)` sends the class `uᵢ` back to the variable `Xᵢ`. -/
@[simp]
theorem torusEvenClassifyingCohomologyAlgEquiv_symm_torusClass (i : ι) :
    (torusEvenClassifyingCohomologyAlgEquiv ι k).symm (torusClass k i) = X i := by
  rw [AlgEquiv.symm_apply_eq, torusEvenClassifyingCohomologyAlgEquiv_apply, aeval_X]

variable {k} in
/-- The ideal of the cohomology ring of `BT` generated by the classes `uᵢ` of the coordinate
characters consists of the classes whose component of degree zero vanishes. -/
theorem mem_span_range_torusClass_iff {c : EvenClassifyingCohomology (ι → sphere (0 : ℂ) 1) k} :
    c ∈ Ideal.span (Set.range (torusClass k (ι := ι))) ↔ c 0 = 0 := by
  obtain ⟨p, rfl⟩ := (torusEvenClassifyingCohomologyAlgEquiv ι k).surjective c
  -- The isomorphism is evaluation at the classes `uᵢ`.
  have hspan : Ideal.span (Set.range (torusClass k (ι := ι))) =
      (idealOfVars ι k).map (torusEvenClassifyingCohomologyAlgEquiv ι k) :=
    (map_aeval_idealOfVars (torusClass k)).symm
  have hp : p ∈ idealOfVars ι k ↔ homogeneousComponent 0 p = 0 := by
    rw [← ker_constantCoeff, RingHom.mem_ker, constantCoeff_eq,
      homogeneousComponent_zero, map_eq_zero_iff _ (C_injective ι k)]
  rw [hspan]
  refine (Ideal.mem_map_iff_of_surjective _
    (torusEvenClassifyingCohomologyAlgEquiv ι k).surjective).trans ⟨?_, fun h ↦ ⟨p, hp.2 ?_, rfl⟩⟩
  · rintro ⟨q, hq, hqp⟩
    obtain rfl := (torusEvenClassifyingCohomologyAlgEquiv ι k).injective hqp
    have h := aeval_torusClass_homogeneousComponent k q 0
    rw [hp.1 hq, map_zero] at h
    rw [torusEvenClassifyingCohomologyAlgEquiv_apply]
    exact DirectSum.of_injective 0 (h.symm.trans (map_zero _).symm)
  · refine (torusEvenClassifyingCohomologyAlgEquiv ι k).injective ?_
    rw [torusEvenClassifyingCohomologyAlgEquiv_apply, aeval_torusClass_homogeneousComponent,
      ← torusEvenClassifyingCohomologyAlgEquiv_apply, h, map_zero, map_zero]

/-- **The degree of a polynomial in the classes `uᵢ`**: a polynomial is homogeneous of degree `d`
exactly when its value at the `uᵢ` lies in `H²ᵈ(BT; k)`. So the isomorphism
`TauCeti.EquivariantCohomology.torusEvenClassifyingCohomologyAlgEquiv` identifies the homogeneous
polynomials of degree `d` with `H²ᵈ(BT; k)`. -/
theorem aeval_torusClass_mem_summand_iff {p : MvPolynomial ι k} {d : ℕ} :
    aeval (torusClass k) p ∈ DirectSum.summand k _ d ↔ p.IsHomogeneous d := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨y, hy⟩ := DirectSum.mem_summand.1 h
    have hp : homogeneousComponent d p = p := injective_aeval_torusClass k (by
      rw [aeval_torusClass_homogeneousComponent, ← hy, DirectSum.of_eq_same])
    exact hp ▸ homogeneousComponent_isHomogeneous d p
  · have hp : homogeneousComponent d p = p := by rw [homogeneousComponent_of_mem h, ite_eq_left rfl]
    rw [← hp, aeval_torusClass_homogeneousComponent]
    exact DirectSum.of_mem_summand d _

/-- The cohomology ring of the classifying space of a torus is an integral domain, over an integral
domain of coefficients. -/
instance isDomain_evenClassifyingCohomology_torus [IsDomain k] :
    IsDomain (EvenClassifyingCohomology (ι → sphere (0 : ℂ) 1) k) :=
  (torusEvenClassifyingCohomologyAlgEquiv ι k).symm.toMulEquiv.isDomain _

/-! ### The classes of nonzero weights -/

/-- **The class of a weight determines it, in characteristic zero**: for a ring `k` of
characteristic zero, the homomorphism `χ ↦ c₁(ET ×_χ ℂ)` from the characters of the torus to
`H²(BT; k)` is injective. -/
theorem weight_torus_injective [CharZero k] :
    Function.Injective (weight (G := ι → sphere (0 : ℂ) 1) k) := by
  have := Fintype.ofFinite ι
  refine (injective_iff_map_eq_zero _).2 fun χ hχ ↦ ?_
  obtain ⟨a, ha⟩ := exists_eq_prod_torusCoordinate_zpow χ.toMul
  rw [← ofMul_toMul χ, ha, weight_prod_torusCoordinate_zpow] at hχ
  -- The linear form `∑ aᵢ Xᵢ` vanishes at the `uᵢ`, so it is zero.
  have h : ∑ i, (a i : k) • (X i : MvPolynomial ι k) = 0 :=
    injective_aeval_torusClass k (by
      simpa only [map_sum, map_zsmul, aeval_X, map_zero, Int.cast_smul_eq_zsmul] using hχ)
  have h0 (i : ι) : a i = 0 :=
    Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 (linearIndependent_X ι k) _ h i)
  rw [← ofMul_toMul χ, ha]
  simp [h0]

/-- **Products of nonzero weights of a torus are nonzero divisors**: over an integral domain `k` of
characteristic zero, the classes inverted by the localization theorem are nonzero divisors in
`H*(BT; k)`. -/
theorem nonzeroWeightSubmonoid_torus_le_nonZeroDivisors [IsDomain k] [CharZero k] :
    nonzeroWeightSubmonoid (ι → sphere (0 : ℂ) 1) k ≤
      nonZeroDivisors (EvenClassifyingCohomology (ι → sphere (0 : ℂ) 1) k) :=
  nonzeroWeightSubmonoid_le_iff.2 fun _ hχ ↦ mem_nonZeroDivisors_of_ne_zero fun h ↦
    hχ (weight_torus_injective k (h.trans (map_zero _).symm))

/-- **Torsion-free equivariant cohomology is detected on the fixed locus.** Let the torus `T` act
continuously on a compact Hausdorff space `M`, and suppose that an invariant open set `V` containing
the fixed locus `M^T` retracts onto it equivariantly, as in
`TauCeti.EquivariantCohomology.bijective_localizedModule_map_fixedPoints`. If `H_T^*(M; k)` is
torsion-free over `H*(BT; k)`, for `k` a domain of characteristic zero, then the restriction
`H_T^*(M; k) → H_T^*(M^T; k)` is injective. -/
theorem injective_map_fixedPoints_of_isTorsionFree [IsDomain k] [CharZero k]
    {M : Type} [TopologicalSpace M] [MulAction (ι → sphere (0 : ℂ) 1) M]
    [ContinuousSMul (ι → sphere (0 : ℂ) 1) M] [CompactSpace M] [T2Space M]
    [Module.IsTorsionFree (EvenClassifyingCohomology (ι → sphere (0 : ℂ) 1) k)
      (EquivariantCohomology (ι → sphere (0 : ℂ) 1) M k)]
    {V : SubMulAction (ι → sphere (0 : ℂ) 1) M} (hV : IsOpen (V : Set M))
    (hfix : SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) M ≤ V)
    (r : V →[ι → sphere (0 : ℂ) 1] SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) M)
    (hr : Continuous r) (hri : ∀ x, r (SubMulAction.inclusionOfLE hfix x) = x)
    (H : ContinuousMap.Homotopy ⟨SubMulAction.inclusionOfLE hfix ∘ r,
      (SubMulAction.continuous_inclusionOfLE hfix).comp hr⟩ (ContinuousMap.id V))
    (hH : ∀ (s : unitInterval) (t : ι → sphere (0 : ℂ) 1) (v : V), H (s, t • v) = t • H (s, v)) :
    Function.Injective (map (G := ι → sphere (0 : ℂ) 1) k
      (SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) M).subtype continuous_subtypeVal) := by
  let S := nonzeroWeightSubmonoid (ι → sphere (0 : ℂ) 1) k
  refine IsLocalizedModule.injective_of_map_injective S (LocalizedModule.mkLinearMap S _)
    (LocalizedModule.mkLinearMap S _) (g := (map k _ continuous_subtypeVal).toLinearMap)
    (fun s ↦ ?_) ?_
  · exact (isRegular_iff_mem_nonZeroDivisors.2
      (nonzeroWeightSubmonoid_torus_le_nonZeroDivisors k s.property)).isSMulRegular
  · exact (IsLocalizedModule.map_injective_iff_localizedModuleMap_injective _ _).2
      (bijective_localizedModule_map_fixedPoints k hV hfix r hr hri H hH).1

end TauCeti.EquivariantCohomology
