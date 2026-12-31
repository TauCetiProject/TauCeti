/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.EquivariantCohomology.Torus.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Character
public import TauCeti.Topology.VectorBundle.Associated.EulerClass.Weight
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.Complex.RegularEulerClass
import TauCeti.Algebra.Module.NatInt
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.HopfLine
import TauCeti.AlgebraicTopology.Cohomology.BaseChange.Cup
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Regular
import TauCeti.Analysis.Normed.Module.FiniteDimension.ContinuousSMul
import TauCeti.RepresentationTheory.Compact.Commutative
import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.EulerClass
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv

/-!
# Equivariant Euler classes and equivariant Morse exact sequences

This file proves that the equivariant Euler class of a complex vector bundle over a space with
trivial action is not a zero divisor when the representation on a fibre has no nonzero fixed vector.
It does so in two settings: for the circle, integrally and in a range of degrees, over the finite
stages `Y × CPᴺ` of the Borel construction; and for a torus `T`, over `BT × Y` with coefficients in
an integral domain of characteristic zero. The second gives equivariant Morse exact sequences.

## The circle at a finite stage

Let the circle act trivially on a space `Y` and linearly on the fibres of a complex vector bundle
over `Y`: for instance, `Y` is a component of the fixed locus of a circle action on a manifold and
the bundle is a sum of eigenbundles of its normal bundle. The `N`-th finite Borel construction of
`Y` is the product `Y × CPᴺ`, and that of the bundle is a complex vector bundle `E` over
`Y × CPᴺ`. Its Euler class is the equivariant Euler class of the bundle, read at the stage `N`. On a
slice `{y} × CPᴺ` the bundle `E` is the bundle `S²ᴺ⁺¹ ×_{S¹} V` associated with the representation
`V` of the circle on the fibre over `y`.

The Euler class of `E` is not a zero divisor when `V` has no nonzero fixed vector: if the integral
cohomology of the path-connected space `Y` is torsion-free in degrees at most `m`, and `E` has rank
`r + 1`, then cup product with the Euler class of `E` is injective on `Hᵐ(Y × CPᴺ; ℤ)` as long as
`2 (r + 1) + m ≤ 2 N`
(`injective_singularCup_complexEulerClass_of_eq_zero_of_forall_apply_eq`, in the namespace
`TauCeti.ComplexProjectiveSpace`). For fixed `m` this covers all large `N`. When `E` is the `N`-th
finite Borel construction of the negative normal bundle of a critical manifold `Y` of an invariant
Morse–Bott function, this is the input from which Atiyah and Bott deduce that the equivariant
Morse–Bott sequence of the function splits into short exact sequences.

In this statement the representation is a homomorphism `ρ` out of `Circle`, and the bundle on the
slice is an equivariant family of isomorphisms over the sphere `S²ᴺ⁺¹`: Mathlib's `Circle` already
acts on every complex vector space, by scalar multiplication, and the action through `ρ` is a
different one.

The result is deduced from one for a principal bundle `P` over `CPᴺ` for any compact commutative
group `G`, for instance a torus, and a representation `V` of `G`. The hypothesis is then that every
character of `G` occurring in `V` has a line over `CPᴺ` with nonzero first Chern class
(`injective_singularCup_complexEulerClass_of_characterFirstChernClass_ne_zero`). For the Hopf bundle
and `1 ≤ N` this says that `V` has no nonzero fixed vector, since a character of the circle is
determined by its first Chern class (`characterFirstChernClass_hopf_injective`). When a weight basis
of `V` is given, `P` may be a principal bundle for any topological group
(`injective_singularCup_complexEulerClass_of_isSMulRegular`).

**The proof.** The representation `V` has a basis of weight vectors, so the Euler class of the
bundle associated with it is the product of the first Chern classes of the characters
(`uliftIntegralCohomologyEquiv_complexEulerClass_associatedBundle`). Each of these is a multiple
`aⱼ c` of the first Chern class `c` of the Hopf line, and `aⱼ ≠ 0` by hypothesis. Hence the Euler
class of `E` restricts on the slice to `(∏ⱼ aⱼ) cʳ⁺¹`, and the criterion
`TopCat.injective_singularCup_tensorObj_complexProjectiveSpace` applies.

## A torus, and equivariant Morse exact sequences

Let `T = (S¹)^ι` be a torus with Milnor's classifying space `BT`, let `Y` be a path-connected space
with trivial action, and let `N → Y` be a complex vector bundle on which `T` acts by automorphisms.
The Borel construction of `N` is a bundle `E = ET ×_T N` over `BT × Y`, whose restriction to a
slice `BT × {y}` is the bundle `ET ×_T V` associated with the representation `V = N_y`. If
`V` has no nonzero fixed vector, then the Euler class of `E` is a regular element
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
(`TauCeti.IsThomClass.isRegular_eulerClass_of_isRegular_complexEulerClassCoeff`, in
`TauCeti.Topology.VectorBundle.Orientation.Complex.RegularEulerClass`).

By the self-completing principle this gives the **equivariant Morse exact sequences**. Let `(X, A)`
be a pair with a map `(D(E), S(E)) ⟶ (X, A)` that is an isomorphism on relative cohomology over a
field `K` of characteristic zero, such as the Borel constructions of two sublevel sets of an
invariant Morse–Bott function, when `Y` is the critical manifold between them, `T` fixes `Y`, and
`N` is the negative normal bundle. Then `0 → Hᵐ(X, A) → Hᵐ(X) → Hᵐ(A) → 0` is exact in every degree
(`TauCeti.EquivariantCohomology.shortExact_singularCohomology_of_fiberwise_slice`), and
`dim Hᵐ(X) = dim Hᵖ(BT × Y) + dim Hᵐ(A)` for `m = p + 2 rank N`
(`TauCeti.EquivariantCohomology.finrank_singularCohomology_eq_add_of_fiberwise_slice`).

## Main results

In the namespace `TauCeti.ComplexProjectiveSpace`:

* `injective_singularCup_complexEulerClass_of_isSMulRegular`: the Euler class of `E` is not a zero
  divisor if the product of the weights acts injectively on the cohomology of `Y`.
* `injective_singularCup_complexEulerClass_of_characterFirstChernClass_ne_zero`: the Euler class of
  `E` is not a zero divisor if the characters occurring in the representation have nonzero first
  Chern classes and the cohomology of `Y` is torsion-free.
* `injective_singularCup_complexEulerClass_of_eq_zero_of_forall_apply_eq`: for the Hopf bundle and a
  representation of `Circle`, the Euler class of `E` is not a zero divisor if the representation has
  no nonzero fixed vector and the cohomology of `Y` is torsion-free.

In the namespace `TauCeti.EquivariantCohomology`:

* `of_complexEulerClassCoeff_associatedBundle_eq_prod_weight`: the Euler class of `EG ×_G V` is the
  product of the weights of `V`.
* `isRegular_complexEulerClassCoeff_of_fiberwise_slice`: the Euler class of `E` over `BT × Y` is
  regular if `V` has no nonzero fixed vector.
* `shortExact_singularCohomology_of_fiberwise_slice` and
  `finrank_singularCohomology_eq_add_of_fiberwise_slice`: the equivariant Morse exact sequences and
  the resulting dimension formula.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philosophical
  Transactions of the Royal Society of London A 308 (1983), 523–615, §13 (Proposition 13.4).
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2 (equivariant Euler classes as products of weights).
* F. C. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical Notes
  31, Princeton University Press, 1984, Part I, §§4–5.
-/

public section

noncomputable section

/-! ### The circle at a finite stage -/

section ComplexProjectiveSpace

open Bundle CategoryTheory MonoidalCategory Module TopCat

namespace TauCeti.ComplexProjectiveSpace

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

section Slice

variable {N r : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  {E : Y × ComplexProjectiveSpace N → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, Module ℂ (E b)]
  [∀ b, IsScalarTower ℝ ℂ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℂ F E]

section Weights

variable {G : Type} [Group G] [TopologicalSpace G]
  {P : ComplexProjectiveSpace N → Type} [TopologicalSpace (TotalSpace G P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]

/-- **An Euler class with regular weights is not a zero divisor.** Let `E` be a complex vector
bundle of rank `r + 1` over `Y × CPᴺ`, for `Y` path connected, whose restriction to a slice
`{y} × CPᴺ` is isomorphic to `P ×_G V`, for a principal `G`-bundle `P` over `CPᴺ` and a complex
representation `V` of `G` with a weight basis of characters `χ₀, …, χ_r`. Let the line of `χⱼ` have
first Chern class `aⱼ c`, for `c` the first Chern class of the Hopf line. If the integer `∏ⱼ aⱼ`
acts injectively on `H^q(Y; ℤ)` for every `q ≤ m`, then `z ↦ e(E) ⌣ z` is injective on
`Hᵐ(Y × CPᴺ; ℤ)` as long as `2 r + 2 + m ≤ 2 N`. -/
theorem injective_singularCup_complexEulerClass_of_isSMulRegular (hF : finrank ℂ F = r + 1)
    (b : Basis (Fin (r + 1)) ℂ V) (χ : Fin (r + 1) → G →ₜ* Circle)
    (hb : ∀ (g : G) j, g • b j = (χ j g : ℂ) • b j) (a : Fin (r + 1) → ℤ)
    (ha : ∀ j, PrincipalBundle.characterFirstChernClass P (χ j) = a j • hopfLineFirstChernClass N)
    (y : Y) (φ : ∀ x, AssociatedBundle G P V x ≃L[ℂ] E (y, x))
    (hφ : Continuous fun v : TotalSpace V (AssociatedBundle G P V) ↦
      TotalSpace.mk' F (y, v.proj) (φ v.proj v.snd))
    {m n : ℕ} (h : 2 * r + 2 + m = n) (hn : n ≤ 2 * N)
    (hY : ∀ q ≤ m, IsSMulRegular ((TopCat.of Y).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) q) (∏ j, a j)) :
    Function.Injective ((TopCat.of (Y × ComplexProjectiveSpace N)).singularCup ℤ
      (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
      (2 * r + 2) m n h (complexEulerClass F E hF)) := by
  have : FiniteDimensional ℂ V := .of_basis b
  have hV : finrank ℂ V = r + 1 := by simpa using finrank_eq_card_basis b
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  -- The Euler class of `E` restricts to the slice over `y` as `∏ aⱼ` times a power of `c`.
  have he := uliftIntegralCohomologyEquiv_complexEulerClass_associatedBundle b χ hb a ha hV
  rw [complexEulerClass_eq_singularCohomologyMap_of_fiberwise hF hV
    (g := (ContinuousMap.const _ y).prodMk (ContinuousMap.id _)) (φ := φ) hφ,
    uliftIntegralCohomologyEquiv_naturality] at he
  have hY' (q : ℕ) (hq : q ≤ m) := (((TopCat.of Y).uliftIntegralCohomologyEquiv
    q).isSMulRegular_congr (∏ j, a j)).1 ((isSMulRegular_int_iff_zsmul _ _).2 (hY q hq))
  -- The carrier of `TopCat.of Y ⊗ TopCat.of CPᴺ` is `Y × CPᴺ` by definition of `⊗` in `TopCat`, so
  -- `TopCat.of (Y × CPᴺ)` and the tensor product agree definitionally. `hslice` states the slice
  -- inclusion for the tensor product, and `key` reads its criterion on `TopCat.of (Y × CPᴺ)`.
  have hslice : prodFiberInclusion (TopCat.of Y) (TopCat.of (ComplexProjectiveSpace N)) y =
      TopCat.ofHom ((ContinuousMap.const _ y).prodMk (ContinuousMap.id _)) :=
    ConcreteCategory.hom_ext _ _ fun x ↦ prodFiberInclusion_apply _ _ _ x
  rw [← hslice] at he
  -- The criterion is stated in degree `2 * (r + 1)`, which is `2 * r + 2` by definition of `*` on
  -- `ℕ`, so it applies to `h`, `he` and the cup product with `e(E)` as they stand.
  have key := injective_singularCup_tensorObj_complexProjectiveSpace (K := ℤ) (X := TopCat.of Y)
    span_uliftIntegralCohomologyEquiv_hopfLineFirstChernClass_eq_top (d := r + 1) h hn
    ((TopCat.of (Y × ComplexProjectiveSpace N)).uliftIntegralCohomologyEquiv (2 * r + 2)
      (complexEulerClass F E hF)) y (r := ∏ j, a j)
    (by refine Eq.trans ?_ (int_smul_eq_zsmul _ _ _).symm; exact he) hY'
  intro u v huv
  apply ((TopCat.of (Y × ComplexProjectiveSpace N)).uliftIntegralCohomologyEquiv m).injective
  apply key
  have := congrArg ((TopCat.of (Y × ComplexProjectiveSpace N)).uliftIntegralCohomologyEquiv n) huv
  rwa [uliftIntegralCohomologyEquiv_singularCup, uliftIntegralCohomologyEquiv_singularCup] at this

end Weights

section NonzeroWeights

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {P : ComplexProjectiveSpace N → Type} [TopologicalSpace (TotalSpace G P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]

/-- **An Euler class with nonzero weights is not a zero divisor.** Let `P` be a principal bundle
over `CPᴺ` for a compact commutative group `G`, and let `V` be a complex representation of `G` such
that every character `χ` of `G` with a nonzero weight vector in `V` has a line `P ×_χ ℂ` with
nonzero first Chern class. Let `E` be a complex vector bundle of rank `r + 1` over `Y × CPᴺ`, for
`Y` path connected, whose restriction to a slice `{y} × CPᴺ` is isomorphic to `P ×_G V`. If
`H^q(Y; ℤ)` is torsion-free for every `q ≤ m`, then `z ↦ e(E) ⌣ z` is injective on `Hᵐ(Y × CPᴺ; ℤ)`
as long as `2 r + 2 + m ≤ 2 N`.

For the Hopf bundle, use `injective_singularCup_complexEulerClass_of_eq_zero_of_forall_apply_eq`,
which takes a representation of `Circle` without nonzero fixed vectors as a homomorphism, since
`Circle` already acts on `V` by scalar multiplication. -/
theorem injective_singularCup_complexEulerClass_of_characterFirstChernClass_ne_zero
    (hF : finrank ℂ F = r + 1)
    (hP : ∀ (χ : G →ₜ* Circle) (v : V), v ≠ 0 → (∀ g : G, g • v = (χ g : ℂ) • v) →
      PrincipalBundle.characterFirstChernClass P χ ≠ 0)
    (y : Y) (φ : ∀ x, AssociatedBundle G P V x ≃L[ℂ] E (y, x))
    (hφ : Continuous fun v : TotalSpace V (AssociatedBundle G P V) ↦
      TotalSpace.mk' F (y, v.proj) (φ v.proj v.snd))
    {m n : ℕ} (h : 2 * r + 2 + m = n) (hn : n ≤ 2 * N)
    (hY : ∀ q ≤ m, Module.IsTorsionFree ℤ ((TopCat.of Y).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) q)) :
    Function.Injective ((TopCat.of (Y × ComplexProjectiveSpace N)).singularCup ℤ
      (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
      (2 * r + 2) m n h (complexEulerClass F E hF)) := by
  -- A frame of `P`, then `φ`, then a trivialization of `E` identify `V` with `F`.
  obtain ⟨x⟩ : Nonempty (ComplexProjectiveSpace N) := inferInstance
  let ψ : V ≃L[ℂ] F :=
    (AssociatedBundle.mkContinuousLinearEquiv ℂ G ((FiberBundle.homeomorphAt G P x).symm 1)).trans
      ((φ x).trans ((trivializationAt F E (y, x)).continuousLinearEquivAt ℂ (y, x)
        (mem_baseSet_trivializationAt F E (y, x))))
  have : FiniteDimensional ℂ V := ψ.symm.toLinearEquiv.finiteDimensional
  have hV : finrank ℂ V = r + 1 := ψ.toLinearEquiv.finrank_eq.trans hF
  obtain ⟨b, χ, hχ⟩ :=
    (Representation.ofDistribMulAction ℂ G V).exists_basis_apply_eq_smul_of_continuous
      fun f v ↦ (LinearMap.continuous_of_finiteDimensional f).comp
        (continuous_id.smul continuous_const)
  simp only [Representation.ofDistribMulAction_apply_apply] at hχ
  choose a ha using fun j ↦ exists_eq_zsmul_hopfLineFirstChernClass
    (PrincipalBundle.characterFirstChernClass P (χ j))
  refine injective_singularCup_complexEulerClass_of_isSMulRegular hF
    (b.reindex (finCongr hV)) (fun j ↦ χ (finCongr hV.symm j)) (fun g j ↦ ?_)
    (fun j ↦ a (finCongr hV.symm j)) (fun j ↦ ha _) y φ hφ h hn fun q hq ↦ ?_
  · rw [Basis.reindex_apply]
    exact hχ g _
  · have := hY q hq
    have h0 : ∏ j, a (finCongr hV.symm j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ h0 ↦
      hP _ _ (b.ne_zero _) (fun g ↦ hχ g _) ((ha _).trans (by rw [h0, zero_smul]))
    exact (isSMulRegular_int_iff_zsmul _ _).1 (IsRegular.of_ne_zero h0).isSMulRegular

end NonzeroWeights

section Hopf

open Metric MulOpposite

/-- **The Euler class of a bundle without fixed vectors is not a zero divisor**, for the Hopf
bundle and a representation given as a homomorphism. Let `ρ` be a complex representation of the
circle on `V` without nonzero fixed vectors, and let `E` be a complex vector bundle of rank
`r + 1` over `Y × CPᴺ`, for `Y` path connected. Let the restriction of `E` to a slice `{y} × CPᴺ` be
the bundle `S²ᴺ⁺¹ ×_{S¹} V`, in the form of a jointly continuous family of isomorphisms
`Φ x : V ≃ E_{(y, [x])}`, for `x ∈ S²ᴺ⁺¹`, with `Φ (z x) v = Φ x (ρ z v)` for `z ∈ S¹`. If
`H^q(Y; ℤ)` is torsion-free for every `q ≤ m`, then `u ↦ e(E) ⌣ u` is injective on `Hᵐ(Y × CPᴺ; ℤ)`
as long as `2 r + 2 + m ≤ 2 N`. The representation `ρ` is then continuous, as `Φ` is. -/
theorem injective_singularCup_complexEulerClass_of_eq_zero_of_forall_apply_eq
    (hF : finrank ℂ F = r + 1) (ρ : Representation ℂ Circle V)
    (hfix : ∀ v : V, (∀ z, ρ z v = v) → v = 0) (y : Y)
    (Φ : ∀ x : sphere (0 : EuclideanSpace ℂ (Fin (N + 1))) 1, V ≃L[ℂ] E (y, mk N x))
    (hΦ : ∀ (z : Circle) x v, TotalSpace.mk' F (y, mk N (z • x)) (Φ (z • x) v) =
      TotalSpace.mk' F (y, mk N x) (Φ x (ρ z v)))
    (hcont : Continuous fun p : sphere (0 : EuclideanSpace ℂ (Fin (N + 1))) 1 × V ↦
      TotalSpace.mk' F (y, mk N p.1) (Φ p.1 p.2))
    {m n : ℕ} (h : 2 * r + 2 + m = n) (hn : n ≤ 2 * N)
    (hY : ∀ q ≤ m, Module.IsTorsionFree ℤ ((TopCat.of Y).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) q)) :
    Function.Injective ((TopCat.of (Y × ComplexProjectiveSpace N)).singularCup ℤ
      (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
      (2 * r + 2) m n h (complexEulerClass F E hF)) := by
  obtain ⟨x⟩ : Nonempty (sphere (0 : EuclideanSpace ℂ (Fin (N + 1))) 1) := inferInstance
  -- `Φ x` and a trivialization of `E` identify `V` with `F`.
  have : FiniteDimensional ℂ V :=
    ((Φ x).trans ((trivializationAt F E (y, mk N x)).continuousLinearEquivAt ℂ (y, mk N x)
      (mem_baseSet_trivializationAt F E (y, mk N x)))).symm.toLinearEquiv.finiteDimensional
  -- `ρ` is continuous: by `hΦ`, in the frame `Φ x`, `ρ z v` is read off the continuous family
  -- `z ↦ Φ (z x) v` within the fibre over `[x]`, a subspace of `E`.
  have hρ (v : V) : Continuous fun z : Circle ↦ ρ z v := by
    have hx : Continuous fun z : Circle ↦ Φ x (ρ z v) :=
      (FiberBundle.totalSpaceMk_isInducing F E (y, mk N x)).continuous_iff.2 <|
        (hcont.comp ((continuous_id.smul continuous_const).prodMk continuous_const)).congr
          fun z ↦ hΦ z x v
    exact ((Φ x).symm.continuous.comp hx).congr fun z ↦ (Φ x).symm_apply_apply _
  -- The action of the circle on `V` through `ρ`. As local instances, it and its underlying actions
  -- are preferred, in the statements used below, to the action by scalar multiplication.
  let act : DistribMulAction Circle V := DistribMulAction.compHom V (ρ : Circle →* Module.End ℂ V)
  let _ : MulAction Circle V := act.toMulAction
  let _ : SMul Circle V := act.toSMul
  have hact (z : Circle) (v : V) : z • v = ρ z v := MulAction.compHom_smul_def _ z v
  have hcomm : SMulCommClass Circle ℂ V := ⟨fun z c v ↦ by rw [hact, hact, map_smul]⟩
  have hsmul : ContinuousSMul Circle V :=
    continuousSMul_of_continuous_smul_apply ℂ fun v ↦ (hρ v).congr fun z ↦ (hact z v).symm
  -- A character with first Chern class zero is trivial, so its weight vectors are fixed.
  have hP (χ : Circle →ₜ* Circle) (v : V) (hv : v ≠ 0) (hχ : ∀ z : Circle, z • v = (χ z : ℂ) • v) :
      PrincipalBundle.characterFirstChernClass (MapFiber (mk N)) χ ≠ 0 := fun h0 ↦ by
    have h1 : χ = 1 := characterFirstChernClass_hopf_injective (by omega)
      (h0.trans (PrincipalBundle.characterFirstChernClass_one _).symm)
    exact hv (hfix v fun z ↦ (hact z v).symm.trans ((hχ z).trans (by rw [h1]; simp)))
  -- The family `Φ`, indexed by the points of the fibres of the Hopf bundle.
  let Ψ (b : ComplexProjectiveSpace N) (p : MapFiber (mk N) b) : V ≃L[ℂ] E (y, b) :=
    p.property ▸ Φ p.val
  have hΨ (b : ComplexProjectiveSpace N) (p : MapFiber (mk N) b) (v : V) :
      TotalSpace.mk' F (y, b) (Ψ b p v) = TotalSpace.mk' F (y, mk N p.val) (Φ p.val v) := by
    obtain ⟨x, rfl⟩ := p
    rfl
  have hΨeq (b : ComplexProjectiveSpace N) (p : MapFiber (mk N) b) (z : Circle) (v : V) :
      Ψ b (op z • p) v = Ψ b p (z • v) :=
    TotalSpace.mk_injective (y, b) <| (hΨ b _ v).trans <| Eq.trans
      (by rw [MapFiber.coe_smul, hopfRightAction_op_smul, hact]; exact hΦ z p.val v) (hΨ b p _).symm
  exact injective_singularCup_complexEulerClass_of_characterFirstChernClass_ne_zero hF hP y
    (fun b ↦ AssociatedBundle.descendContinuousLinearEquiv ℂ Circle (MapFiber (mk N)) (Ψ b))
    (AssociatedBundle.continuous_descendContinuousLinearEquiv (f := fun b ↦ (y, b)) hΨeq
      ((hcont.comp (((MapFiber.totalSpaceHomeomorph Circle (mk N)).continuous.comp
        continuous_fst).prodMk continuous_snd)).congr fun x ↦ Eq.trans
          (by simp only [Function.comp_apply, MapFiber.totalSpaceHomeomorph_apply])
          (hΨ _ x.1.snd x.2).symm)) h hn hY

end Hopf

end Slice

end TauCeti.ComplexProjectiveSpace

end ComplexProjectiveSpace

/-! ### Tori and equivariant Morse exact sequences -/

section EquivariantCohomology

open AlgebraicTopology Bundle CategoryTheory DirectSum Limits Metric Module MonoidalCategory

namespace TauCeti.EquivariantCohomology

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
  simp only [Representation.ofDistribMulAction_apply_apply] at hχ
  let e := finCongr hV
  -- A character in `PontryaginDual` is by definition a continuous homomorphism to `Circle`.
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
  (hfix : ∀ v : V, (∀ t : ι → sphere (0 : ℂ) 1, t • v = v) → v = 0)
  (hF : finrank ℂ F = r + 1) (y : Y)
  {φ : ∀ b, AssociatedBundle (ι → sphere (0 : ℂ) 1)
    (MilnorBundleFiber (ι → sphere (0 : ℂ) 1)) V b ≃L[ℂ] E (b, y)}
  (hφ : Continuous fun v : TotalSpace V (AssociatedBundle (ι → sphere (0 : ℂ) 1)
    (MilnorBundleFiber (ι → sphere (0 : ℂ) 1)) V) ↦
      TotalSpace.mk' F (v.proj, y) (φ v.proj v.snd))

include hfix hφ in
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
  -- The rank of `V` is that of `E`, by the isomorphism on any fibre.
  have hV : finrank ℂ V = r + 1 := by
    rw [← AssociatedBundle.finrank_eq ℂ (ι → sphere (0 : ℂ) 1) V
      (MilnorBundleFiber (ι → sphere (0 : ℂ) 1)) default, (φ default).toLinearEquiv.finrank_eq,
      VectorBundle.finrank_eq ℂ F E, hF]
  have h := isRegular_complexEulerClassCoeff_associatedBundle_torus k hV hfix
  rw [complexEulerClassCoeff_eq_singularCohomologyMap_of_fiberwise hF k hV
    (g := ⟨fun b ↦ (b, y), by fun_prop⟩) hφ] at h
  -- The slice map `b ↦ (b, y)` is the pairing `lift (𝟙 _) (TopCat.const y)`; this holds by
  -- definition, since `TopCat.of B ⊗ TopCat.of Y` is `TopCat.of (B × Y)` in the cartesian
  -- monoidal structure of `TopCat`.
  have hslice : TopCat.ofHom (⟨fun b ↦ (b, y), by fun_prop⟩ :
        C(MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1), MilnorClassifyingSpace
          (ι → sphere (0 : ℂ) 1) × Y)) =
      CartesianMonoidalCategory.lift
        (𝟙 (TopCat.of (MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1))))
        (TopCat.const (X := TopCat.of (MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1)))
          (show TopCat.of Y from y)) :=
    rfl
  rw [hslice] at h
  have : PathConnectedSpace (TopCat.of Y) := inferInstanceAs (PathConnectedSpace Y)
  exact TopCat.isRegular_of_isRegular_singularCohomologyMap_slice
    (X := TopCat.of (MilnorClassifyingSpace (ι → sphere (0 : ℂ) 1))) (Y := TopCat.of Y) y _ h

local instance instVectorBundleRealEquivariantEulerClass : VectorBundle ℝ F E :=
  VectorBundle.restrictScalars ℝ ℂ F E

include hfix hF hφ in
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
    (isRegular_complexEulerClassCoeff_of_fiberwise_slice hfix hF y hφ K)⟩

variable {K : Type} [Field K] [CharZero K]
  [∀ p, Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) p).obj
    (𝟙_ (ModuleCat.{0} K))).obj (TopCat.of Y))]
  {ρ : TotalSpace F E → ℝ} (hρ : IsFiberGauge ρ) {P : TopPair.{0}}
  (ψ : gaugeDiscSpherePair ρ ⟶ P)
  (hψ : ∀ m, IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
    (M := ModuleCat.of K K) ψ m))

include hfix hF hφ hρ hψ in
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
    exists_isThomClass_isRegular_eulerClass_of_fiberwise_slice hfix hF y hφ K
  exact hu.shortExact_singularCohomology_of_isRegular_eulerClass hreg hρ ψ hψ m

include hfix hF hφ hρ hψ in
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
    exists_isThomClass_isRegular_eulerClass_of_fiberwise_slice hfix hF y hφ K
  exact hu.finrank_singularCohomology_eq_add_of_isRegular_eulerClass hreg hρ ψ hψ
    (by rw [finrank_real_eq_two_mul_finrank_complex, hF, h])

end Torus

end TauCeti.EquivariantCohomology

end EquivariantCohomology
