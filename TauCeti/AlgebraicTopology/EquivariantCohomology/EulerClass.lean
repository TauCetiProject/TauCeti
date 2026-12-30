/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Character
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
import TauCeti.Algebra.Module.NatInt
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology.HopfLine
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Regular
import TauCeti.RepresentationTheory.Compact.Commutative
import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.EulerClass
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv

/-!
# Equivariant Euler classes with nonzero weights are not zero divisors

Let the circle act trivially on a space `Y` and linearly on the fibres of a complex vector bundle
over `Y`: for instance, `Y` is a component of the fixed locus of a circle action on a manifold and
the bundle is a sum of eigenbundles of its normal bundle. The `N`-th finite Borel construction of
`Y` is the product `Y × CPᴺ`, and that of the bundle is a complex vector bundle `E` over
`Y × CPᴺ`. Its Euler class is the equivariant Euler class of the bundle, read at the stage `N`. On a
slice `{y} × CPᴺ` the bundle `E` is the bundle `S²ᴺ⁺¹ ×_{S¹} V` associated with the representation
`V` of the circle on the fibre over `y`.

This file proves that the Euler class of `E` is not a zero divisor when `V` has no nonzero fixed
vector: if the integral cohomology of the path-connected space `Y` is torsion-free in degrees at
most `m`, and `E` has rank `r + 1`, then cup product with the Euler class of `E` is injective on
`Hᵐ(Y × CPᴺ; ℤ)` as long as `2 (r + 1) + m ≤ 2 N`
(`injective_singularCup_complexEulerClass_of_eq_zero_of_forall_smul_eq`, in the namespace
`TauCeti.ComplexProjectiveSpace`). For fixed `m` this covers all large `N`. When `E` is the `N`-th
finite Borel construction of the negative normal bundle of a critical manifold `Y` of an invariant
Morse–Bott function, this is the input from which Atiyah and Bott deduce that the equivariant
Morse–Bott sequence of the function splits into short exact sequences.

In the statement the circle is a compact commutative group `G`, and the Hopf bundle is a principal
`G`-bundle `P → CPᴺ` for which distinct characters of `G` have distinct first Chern classes. The
Hopf bundle has this property for `1 ≤ N` (`characterFirstChernClass_hopf_injective`). This does not
extend the result to other groups: the characters of `G` then embed in `H²(CPᴺ; ℤ)`, which is
cyclic, so a compact commutative Hausdorff group `G` with a nontrivial character is a circle. The
group is a variable because Mathlib's `Circle` already acts on every complex vector space, by scalar
multiplication, and the action of the representation `V` is a different one. For the Hopf bundle
itself, `injective_singularCup_complexEulerClass_of_eq_zero_of_forall_apply_eq` takes the
representation as a homomorphism `ρ` out of `Circle` and the bundle on the slice as an equivariant
family of isomorphisms over the sphere `S²ᴺ⁺¹`, so that no second action of `Circle` on `V` is
needed. When a weight basis of `V` is given, `P` may be a principal bundle for any topological group
(`injective_singularCup_complexEulerClass_of_isSMulRegular`).

**The proof.** The representation `V` has a basis of weight vectors, so the Euler class of the
bundle associated with it is the product of the first Chern classes of the characters
(`uliftIntegralCohomologyEquiv_complexEulerClass_associatedBundle`). Each of these is a multiple
`aⱼ c` of the first Chern class `c` of the Hopf line, and `aⱼ ≠ 0` since the character is not
trivial. Hence the Euler class of `E` restricts on the slice to `(∏ⱼ aⱼ) cʳ⁺¹`, and the criterion
`TopCat.injective_singularCup_tensorObj_complexProjectiveSpace` applies.

## Main results

All in the namespace `TauCeti.ComplexProjectiveSpace`.

* `injective_singularCup_complexEulerClass_of_isSMulRegular`: the Euler class of `E` is not a zero
  divisor if the product of the weights acts injectively on the cohomology of `Y`.
* `injective_singularCup_complexEulerClass_of_eq_zero_of_forall_smul_eq`: the Euler class of `E` is
  not a zero divisor if the representation has no nonzero fixed vector and the cohomology of `Y` is
  torsion-free.
* `injective_singularCup_complexEulerClass_of_eq_zero_of_forall_apply_eq`: the same for the Hopf
  bundle, with the representation given as a homomorphism from `Circle`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philosophical
  Transactions of the Royal Society of London A 308 (1983), 523–615, §13 (Proposition 13.4).
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2.
* F. C. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical Notes
  31, Princeton University Press, 1984, Part I, §§4–5.
-/

public section

noncomputable section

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

section FixedVectors

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {P : ComplexProjectiveSpace N → Type} [TopologicalSpace (TotalSpace G P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [DistribMulAction G V] [SMulCommClass G ℂ V] [ContinuousSMul G V]

/-- **The Euler class of a bundle without fixed vectors is not a zero divisor.** Let `P` be a
principal bundle over `CPᴺ` for the circle `G`, such that distinct characters of `G` have lines with
distinct first Chern classes: for instance the Hopf bundle, for `1 ≤ N`
(`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_hopf_injective`). Let `V` be a complex
representation of `G` without nonzero fixed vectors, and let `E` be a complex vector bundle of rank
`r + 1` over `Y × CPᴺ`, for `Y` path connected, whose restriction to a slice `{y} × CPᴺ` is
isomorphic to `P ×_G V`. If `H^q(Y; ℤ)` is torsion-free for every `q ≤ m`, then `z ↦ e(E) ⌣ z` is
injective on `Hᵐ(Y × CPᴺ; ℤ)` as long as `2 r + 2 + m ≤ 2 N`.

The group `G` is a compact commutative group rather than Mathlib's `Circle`, since `Circle` already
acts on `V` by scalar multiplication. For the Hopf bundle, use
`injective_singularCup_complexEulerClass_of_eq_zero_of_forall_apply_eq`, which takes the
representation as a homomorphism. The hypothesis `hP` on the first Chern classes holds for no
compact commutative Hausdorff group other than the circle and the trivial group. -/
theorem injective_singularCup_complexEulerClass_of_eq_zero_of_forall_smul_eq
    (hF : finrank ℂ F = r + 1)
    (hP : Function.Injective (PrincipalBundle.characterFirstChernClass P : (G →ₜ* Circle) → _))
    (hfix : ∀ v : V, (∀ g : G, g • v = v) → v = 0)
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
    have h0 : ∏ j, a (finCongr hV.symm j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ h0 ↦ by
      -- A weight zero would give the character `1`, hence a nonzero fixed vector.
      have h1 : χ (finCongr hV.symm j) = 1 := hP
        (((ha _).trans (by rw [h0, zero_smul])).trans
          (PrincipalBundle.characterFirstChernClass_one P).symm)
      exact b.ne_zero _ (hfix _ fun g ↦ (hχ g _).trans (by rw [h1]; simp))
    exact (isSMulRegular_int_iff_zsmul _ _).1 (IsRegular.of_ne_zero h0).isSMulRegular

end FixedVectors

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
  have hsmul : ContinuousSMul Circle V := by
    have hcl : Continuous fun z ↦ (ρ z).toContinuousLinearMap := continuous_clm_apply.2 hρ
    exact ⟨((hcl.comp continuous_fst).clm_apply continuous_snd).congr fun p ↦ (hact p.1 p.2).symm⟩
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
  exact injective_singularCup_complexEulerClass_of_eq_zero_of_forall_smul_eq hF
    (characterFirstChernClass_hopf_injective (by omega))
    (fun v hv ↦ hfix v fun z ↦ (hact z v).symm.trans (hv z)) y
    (fun b ↦ AssociatedBundle.descendContinuousLinearEquiv ℂ Circle (MapFiber (mk N)) (Ψ b))
    (AssociatedBundle.continuous_descendContinuousLinearEquiv (f := fun b ↦ (y, b)) hΨeq
      ((hcont.comp (((MapFiber.totalSpaceHomeomorph Circle (mk N)).continuous.comp
        continuous_fst).prodMk continuous_snd)).congr fun x ↦ Eq.trans
          (by simp only [Function.comp_apply, MapFiber.totalSpaceHomeomorph_apply])
          (hΨ _ x.1.snd x.2).symm)) h hn hY

end Hopf

end Slice

end TauCeti.ComplexProjectiveSpace
