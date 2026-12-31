/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Continuation
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Pairing

/-!
# Pairing twisted complexes of cubical chains with solutions of the cocycle equation

Let `G` be a topological monoid and `m` a row-finite twisting cocycle over the normalized cubical
chains `C_*(G; R)`, on generators `P`. Let `Y` be a space with a left action of `G`, and
`c : P → C_*(Y; R)` a family of chains solving the cocycle equation `∑_y m_{x,y} · c_y = ∂ c_x`:
the generator `x` goes to `c_x`, and the free module `K_m` maps to `C_*(Y; R)`, linearly over the
chains of `G` and compatibly with the differentials. A Brown model of the chains on a based path
space is of this kind (`TauCeti.BrownModel`).

Let `X` be a space with a right action of `G` and `f : X × Y → Z` a continuous map balanced over
`G`, `f (x · g, y) = f (x, g · y)`. The twisted complex of `m` with coefficients in the right DG
module `C_*(X; R)` is the module `P →₀ C_*(X; R)` of finitely supported coefficient vectors, with
differential `D (σ e_x) = ∂σ e_x + (-1)^{|σ|} ∑_y (σ · m_{x,y}) e_y`. Pairing the coefficient at
`x` with `c_x` (`TauCeti.coefficientPairing`),

`P →₀ C_*(X; R) → C_*(Z; R)`,  `σ e_x ↦ f_*(σ × c_x)`,

commutes with the differentials (`TauCeti.coefficientPairing_coefficientDifferential`): the
boundary is a derivation for the pairing, the pairing is balanced over the chains of `G`, and the
cocycle equation turns the twisting part of `D` into the boundary of `c_x`. Pushing the
coefficients forward along an equivariant map of right `G`-spaces also commutes with the twisted
differentials
(`TauCeti.RowFiniteTwistingCocycle.coefficientDifferential_mapRange_cubicalChainModuleLinearMap`).

The pairing is compatible with the maps between twisted complexes. Pairing the image of a vector
under a continuation cocycle `ν` with a family `c'` is pairing the vector with the family
`x ↦ ∑_y ν_{x,y} · c'_y` (`TauCeti.coefficientPairing_coefficientMap`). For a family `k` of chains
with `∂ k_x + ∑_y (-1)^{|m_{x,y}|} m_{x,y} · k_y = c_x - c'_x`, pairing with `k`, after the Koszul
sign on the coefficients, satisfies the homotopy equation between the pairings with `c` and `c'`
(`TauCeti.coefficientPairing_sub_coefficientPairing`). When `c` and `c'` are solutions of the
cocycle equation with `c_x` and `c'_x` of degree `-ind x`, and `k_x` has degree `-ind x - 1`, this
is a chain homotopy of degree `-1` between two maps of complexes; the identity itself does not need
these conditions.

Concatenating paths gives the instances of interest: the change of basepoint of a Brown model
(`TauCeti.BrownModel.basepointChangeComparison`), and its comparison with the total space of a
map (`TauCeti.BrownModel.fibrationComparison`).

## Main definitions

* `TauCeti.coefficientPairing c f`: the map `σ e_x ↦ f_*(σ × c_x)` on coefficient vectors.

## Main results

* `TauCeti.coefficientPairing_coefficientDifferential`: it commutes with the differentials.
* `TauCeti.coefficientPairing_mem_cubicalChainModuleGrading`: it adds degrees.
* `TauCeti.isHomogeneous_coefficientPairing`: it preserves degrees when each `c x` has degree
  `-ind x`.
* `TauCeti.isHomogeneous_coefficientPairing_comp_koszulTwist`: after the Koszul sign, pairing with
  chains `k x` of degree `-ind x - 1` lowers degrees by one.
* `TauCeti.coefficientPairing_coefficientMap`: pairing after a continuation map.
* `TauCeti.coefficientPairing_sub_coefficientPairing`: the homotopy equation between the pairings
  with two families `c` and `c'` related by a family `k`.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 2 and §7.1.
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti

universe uX uY uZ

section CoefficientPairing

variable {G K : Type*} {X : Type uX} {Y : Type uY} {Z : Type uZ} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] {R : Type*} [CommRing R] {P : Type*}

/-- The **pairing of coefficient vectors with a family of chains** `c : P → C_*(Y; R)` along a
map `f : X × Y → Z`: the map `P →₀ C_*(X; R) → C_*(Z; R)`, `σ e_x ↦ f_*(σ × c_x)`, which pairs
the coefficient at each generator `x` with the chain `c_x`. -/
def coefficientPairing (c : P → cubicalChainModule Y K R) (f : C(X × Y, Z)) :
    (P →₀ cubicalChainModule X G R) →ₗ[R] cubicalChainModule Z K R :=
  Finsupp.lsum R fun x ↦ (cubicalChainPairing G K R f).flip (c x)

/-- The pairing of a coefficient `σ` at a single generator `x` is `f_*(σ × c_x)`. -/
@[simp]
theorem coefficientPairing_single (c : P → cubicalChainModule Y K R) (f : C(X × Y, Z)) (x : P)
    (σ : cubicalChainModule X G R) :
    coefficientPairing c f (Finsupp.single x σ) = cubicalChainPairing G K R f σ (c x) := by
  simp [coefficientPairing]

/-- **Pushing the pairing forward** along `g : Z → Z'` is the pairing along `g ∘ f`. -/
theorem cubicalChainModuleLinearMap_coefficientPairing {Z' : Type*} [TopologicalSpace Z']
    (c : P → cubicalChainModule Y K R) (f : C(X × Y, Z)) (g : C(Z, Z'))
    (u : P →₀ cubicalChainModule X G R) :
    cubicalChainModuleLinearMap R g (coefficientPairing c f u) =
      coefficientPairing c (g.comp f) u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, hu, hu']
  | single x σ =>
    rw [coefficientPairing_single, coefficientPairing_single,
      cubicalChainModuleLinearMap_cubicalChainPairing]

/-- **Pairing push-forwards of the coefficients** along `h : X' → X` is the pairing along
`f ∘ (h × 1)`. -/
theorem coefficientPairing_mapRange_cubicalChainModuleLinearMap {X' : Type*}
    [TopologicalSpace X'] {G' : Type*} (c : P → cubicalChainModule Y K R) (f : C(X × Y, Z))
    (h : C(X', X)) (u : P →₀ cubicalChainModule X' G' R) :
    coefficientPairing c f
        (Finsupp.mapRange.linearMap (cubicalChainModuleLinearMap (G' := G) R h) u) =
      coefficientPairing c (f.comp (h.prodMap (ContinuousMap.id Y))) u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, hu, hu']
  | single x σ =>
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, coefficientPairing_single,
      coefficientPairing_single, cubicalChainPairing_cubicalChainModuleLinearMap_left]

/-- **Pairing with push-forwards of the family** along `k : Y' → Y` is the pairing along
`f ∘ (1 × k)`. -/
theorem coefficientPairing_cubicalChainModuleLinearMap_comp {Y' : Type*} [TopologicalSpace Y']
    (c : P → cubicalChainModule Y' K R) (k : C(Y', Y)) (f : C(X × Y, Z))
    (u : P →₀ cubicalChainModule X G R) :
    coefficientPairing (cubicalChainModuleLinearMap (G' := K) R k ∘ c) f u =
      coefficientPairing c (f.comp ((ContinuousMap.id X).prodMap k)) u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, hu, hu']
  | single x σ =>
    rw [coefficientPairing_single, coefficientPairing_single, Function.comp_apply,
      cubicalChainPairing_cubicalChainModuleLinearMap_right]

/-- **The pairing preserves support**: if `f : X × Y → Z` sends `X × T` into `S` and `c x` is
supported in `T` for every generator `x` in the support of the coefficient vector `u`, then
`coefficientPairing c f u` is supported in `S`. -/
theorem coefficientPairing_mem_cubicalChainModuleSupportedIn {c : P → cubicalChainModule Y K R}
    {f : C(X × Y, Z)} {T : Set Y} {S : Set Z} (hf : ∀ x, ∀ y ∈ T, f (x, y) ∈ S)
    {u : P →₀ cubicalChainModule X G R}
    (hu : ∀ x ∈ u.support, c x ∈ cubicalChainModuleSupportedIn K R T) :
    coefficientPairing c f u ∈ cubicalChainModuleSupportedIn K R S := by
  rw [coefficientPairing, Finsupp.lsum_apply]
  exact Submodule.finsuppSum_mem _ _ _ _ fun x hx ↦
    cubicalChainPairing_mem_cubicalChainModuleSupportedIn hf _
      (hu x (Finsupp.mem_support_iff.2 hx))

/-- **The pairing adds degrees**: if every chain `c x` has degree `-ind x + j`, the pairing with
`c` sends a coefficient vector of total degree `n` to a chain of degree `n + j`. -/
theorem coefficientPairing_mem_cubicalChainModuleGrading {ind : P → ℤ} {n j : ℤ}
    {c : P → cubicalChainModule Y K R}
    (hc : ∀ x, c x ∈ cubicalChainModuleGrading Y K R (-ind x + j)) (f : C(X × Y, Z))
    {u : P →₀ cubicalChainModule X G R}
    (hu : u ∈ rowFiniteTotalGrading (cubicalChainModuleGrading X G R) ind n) :
    coefficientPairing c f u ∈ cubicalChainModuleGrading Z K R (n + j) := by
  rw [coefficientPairing, Finsupp.lsum_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun x _ ↦ ?_
  have h := cubicalChainPairing_mem f ((mem_rowFiniteTotalGrading_iff _ _).1 hu x) (hc x)
  rwa [add_assoc, add_neg_cancel_left] at h

/-- Pairing with chains `c x` of degree `-ind x` preserves degrees. -/
theorem isHomogeneous_coefficientPairing {ind : P → ℤ} {c : P → cubicalChainModule Y K R}
    (hc : ∀ x, c x ∈ cubicalChainModuleGrading Y K R (-ind x)) (f : C(X × Y, Z)) :
    LinearMap.IsHomogeneous (coefficientPairing (G := G) c f)
      (rowFiniteTotalGrading (cubicalChainModuleGrading X G R) ind)
      (cubicalChainModuleGrading Z K R) 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hu ↦
    coefficientPairing_mem_cubicalChainModuleGrading (fun x ↦ by simpa using hc x) f hu

/-- Pairing with chains `k x` of degree `-ind x - 1`, after the Koszul sign on the coefficients,
lowers degrees by one. This is the form of the chain homotopy between the pairings with two
homotopic solutions of the cocycle equation
(`TauCeti.coefficientPairing_sub_coefficientPairing`). -/
theorem isHomogeneous_coefficientPairing_comp_koszulTwist {ind : P → ℤ}
    {k : P → cubicalChainModule Y K R}
    (hk : ∀ x, k x ∈ cubicalChainModuleGrading Y K R (-ind x - 1)) (f : C(X × Y, Z)) :
    LinearMap.IsHomogeneous (coefficientPairing (G := G) k f ∘ₗ Finsupp.mapRange.linearMap
        ((InternalGrading.ofDecomposition (cubicalChainModuleGrading X G R)).koszulTwist 1))
      (rowFiniteTotalGrading (cubicalChainModuleGrading X G R) ind)
      (cubicalChainModuleGrading Z K R) (-1) :=
  LinearMap.isHomogeneous_def.mpr fun n u hu ↦ by
    have hu' (x : P) := InternalGrading.koszulTwist_mem_ofDecomposition _
      ((mem_rowFiniteTotalGrading_iff _ _).1 hu x) 1
    simpa only [LinearMap.comp_apply, ← sub_eq_add_neg] using
      coefficientPairing_mem_cubicalChainModuleGrading (j := -1)
        (fun x ↦ by simpa only [sub_eq_add_neg] using hk x) f
        ((mem_rowFiniteTotalGrading_iff _ _).2 fun x ↦ by simpa using hu' x)

variable [Monoid G] [TopologicalSpace G] [ContinuousMul G] [MulAction Gᵐᵒᵖ X]
  [ContinuousSMul Gᵐᵒᵖ X] [MulAction G Y] [ContinuousSMul G Y] {ind : P → ℤ}

/-- **The coefficient pairing commutes with the differentials.** Let `m` be a row-finite twisting
cocycle over `C_*(G; R)`, `c : P → C_*(Y; R)` a solution of its cocycle equation
`∑_y m_{x,y} · c_y = ∂ c_x`, and `f : X × Y → Z` balanced over `G`. Then pairing with `c` sends
the twisted differential, with coefficients in `C_*(X; R)`, to the boundary of chains of `Z`. -/
theorem coefficientPairing_coefficientDifferential
    (m : RowFiniteTwistingCocycle (R := R) (A := normalizedCubicalChainAlgebra G R)
      (cubicalChainGrading G R) (cubicalChainDifferential G R) P ind)
    {c : P → cubicalChainModule Y K R}
    (hc : ∀ x, Finsupp.linearCombination (normalizedCubicalChainAlgebra G R) c (m.m x) =
      cubicalChainModuleDifferential Y K R (c x))
    {f : C(X × Y, Z)} (hf : ∀ (g : G) (x : X) (y : Y), f (op g • x, y) = f (x, g • y))
    (u : P →₀ cubicalChainModule X G R) :
    coefficientPairing c f
        (m.coefficientDifferential (cubicalChainModule_isDGRightModule X G R) u) =
      cubicalChainModuleDifferential Z K R (coefficientPairing c f u) := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, hu, hu']
  | single x σ =>
    induction σ using DirectSum.Decomposition.inductionOn (cubicalChainModuleGrading X G R) with
    | zero => simp
    | add σ σ' hσ hσ' => simp only [Finsupp.single_add, map_add, hσ, hσ']
    | @homogeneous q σ =>
      -- The Leibniz rule for the pairing splits off `f_*(∂σ × c_x)`; the remaining term
      -- `(-1)^q f_*(σ × ∂ c_x)` is the twisting part, by the cocycle equation for `c`.
      rw [m.coefficientDifferential_single _ x σ.property, map_add, Units.smul_def, map_zsmul,
        coefficientPairing_single, coefficientPairing_single,
        cubicalChainModuleDifferential_cubicalChainPairing _ σ.property, ← hc,
        Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum, Units.smul_def]
      congr 2
      refine Finsupp.sum_congr fun y _ ↦ ?_
      rw [coefficientPairing_single, cubicalChainPairing_op_smul_left _ hf]

/-- **Pairing after a continuation map.** For a row-finite continuation cocycle `ν` from `mP` to
`mQ` over `C_*(G; R)` and `f : X × Y → Z` balanced over `G`, pairing the image under `ν` of a
coefficient vector with a family `c : Q → C_*(Y; R)` is pairing the vector itself with the family
`x ↦ ∑_y ν_{x,y} · c_y`. -/
theorem coefficientPairing_coefficientMap {Q : Type*} {indQ : Q → ℤ}
    {mP : RowFiniteTwistingCocycle (R := R) (A := normalizedCubicalChainAlgebra G R)
      (cubicalChainGrading G R) (cubicalChainDifferential G R) P ind}
    {mQ : RowFiniteTwistingCocycle (R := R) (A := normalizedCubicalChainAlgebra G R)
      (cubicalChainGrading G R) (cubicalChainDifferential G R) Q indQ}
    (ν : RowFiniteContinuationCocycle mP mQ) (c : Q → cubicalChainModule Y K R) {f : C(X × Y, Z)}
    (hf : ∀ (g : G) (x : X) (y : Y), f (op g • x, y) = f (x, g • y))
    (u : P →₀ cubicalChainModule X G R) :
    coefficientPairing c f (ν.coefficientMap u) =
      coefficientPairing
        (fun x ↦ Finsupp.linearCombination (normalizedCubicalChainAlgebra G R) c (ν.ν x)) f u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, hu, hu']
  | single x σ =>
    rw [RowFiniteContinuationCocycle.coefficientMap_single, map_finsuppSum,
      coefficientPairing_single, Finsupp.linearCombination_apply, map_finsuppSum]
    refine Finsupp.sum_congr fun y _ ↦ ?_
    rw [coefficientPairing_single, cubicalChainPairing_op_smul_left _ hf]

/-- **The homotopy equation between the pairings with two families.** Let `m` be a row-finite
twisting cocycle over `C_*(G; R)`, `f : X × Y → Z` balanced over `G`, and `c, c', k : P → C_*(Y; R)`
with `∂ k_x + ∑_y (-1)^{|m_{x,y}|} m_{x,y} · k_y = c_x - c'_x`. Let `K` be the pairing with `k`
after the Koszul sign `σ ↦ (-1)^{|σ|} σ` on the coefficients. Then
`f_*(σ × c_x) - f_*(σ × c'_x) = ∂ K (σ e_x) + K (D (σ e_x))`.

No degrees are assumed for `c`, `c'` and `k`. When `c` and `c'` are solutions of the cocycle
equation with `c_x` and `c'_x` of degree `-ind x`, and `k_x` has degree `-ind x - 1`, then `K` has
degree `-1` and is a chain homotopy between the two pairings. -/
theorem coefficientPairing_sub_coefficientPairing
    (m : RowFiniteTwistingCocycle (R := R) (A := normalizedCubicalChainAlgebra G R)
      (cubicalChainGrading G R) (cubicalChainDifferential G R) P ind)
    {c c' k : P → cubicalChainModule Y K R}
    (hk : ∀ x, cubicalChainModuleDifferential Y K R (k x) +
        rowFiniteSignedMap (R := R) (A := normalizedCubicalChainAlgebra G R)
          (𝒜 := cubicalChainGrading G R) k (m.m x) = c x - c' x)
    {f : C(X × Y, Z)} (hf : ∀ (g : G) (x : X) (y : Y), f (op g • x, y) = f (x, g • y))
    (u : P →₀ cubicalChainModule X G R) :
    coefficientPairing c f u - coefficientPairing c' f u =
      cubicalChainModuleDifferential Z K R (coefficientPairing k f
          (Finsupp.mapRange.linearMap
            ((InternalGrading.ofDecomposition (cubicalChainModuleGrading X G R)).koszulTwist 1)
            u)) +
        coefficientPairing k f (Finsupp.mapRange.linearMap
          ((InternalGrading.ofDecomposition (cubicalChainModuleGrading X G R)).koszulTwist 1)
          (m.coefficientDifferential (cubicalChainModule_isDGRightModule X G R) u)) := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' =>
    simp only [map_add]
    rw [add_sub_add_comm, hu, hu']
    abel
  | single x σ =>
    induction σ using DirectSum.Decomposition.inductionOn (cubicalChainModuleGrading X G R) with
    | zero => simp
    | add σ σ' hσ hσ' =>
      simp only [Finsupp.single_add, map_add]
      rw [add_sub_add_comm, hσ, hσ']
      abel
    | @homogeneous q σ =>
      have hdσ : cubicalChainModuleDifferential X G R σ ∈ cubicalChainModuleGrading X G R (q + 1) :=
        by simpa [add_comm] using
          (cubicalChainModuleDifferential_isHomogeneous X G R).map_mem σ.property
      -- The parity of `q` cancels: `(-1)^q (-1)^{q + n} = (-1)^n`.
      have hqn (n : ℤ) : (q.negOnePow : ℤ) * (q + n).negOnePow = n.negOnePow := by
        simp [Int.negOnePow_add, ← mul_assoc]
      have hq : (q.negOnePow : ℤ) * q.negOnePow = 1 := by simp
      -- The twisting part: `(-1)^q (-1)^{q + |a|} f_*(a σ × k_y) = (-1)^{|a|} f_*(σ × a k_y)`.
      have htw : coefficientPairing k f (Finsupp.mapRange.linearMap
          ((InternalGrading.ofDecomposition (cubicalChainModuleGrading X G R)).koszulTwist 1)
          (q.negOnePow • (m.m x).sum fun y a ↦
            Finsupp.single y (op a • (σ : cubicalChainModule X G R)))) =
          cubicalChainPairing G K R f σ (rowFiniteSignedMap (R := R)
            (A := normalizedCubicalChainAlgebra G R) (𝒜 := cubicalChainGrading G R) k
            (m.m x)) := by
        simp only [rowFiniteSignedMap_apply, Units.smul_def, map_zsmul, map_finsuppSum,
          Finsupp.smul_sum]
        refine Finsupp.sum_congr fun y _ ↦ ?_
        have ha := m.mem_graded x y
        rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, coefficientPairing_single,
          koszulTwist_one_eq_negOnePow_smul (op_smul_mem_of_mem_graded ha σ.property),
          koszulTwist_one_eq_negOnePow_smul ha]
        simp only [Units.smul_def, map_zsmul, LinearMap.smul_apply, smul_smul]
        rw [cubicalChainPairing_op_smul_left _ hf, hqn, smul_assoc, map_zsmul]
      rw [m.coefficientDifferential_single _ x σ.property, map_add, map_add, htw]
      simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
        coefficientPairing_single]
      rw [koszulTwist_one_eq_negOnePow_smul hdσ, koszulTwist_one_eq_negOnePow_smul σ.property,
        ← map_sub, ← hk, map_add]
      simp only [Units.smul_def, map_zsmul, LinearMap.smul_apply]
      rw [cubicalChainModuleDifferential_cubicalChainPairing _ σ.property]
      simp only [Units.smul_def, smul_add, smul_smul, hq, one_smul, Int.negOnePow_succ,
        Units.val_neg, neg_smul]
      abel

/-- **Pushing the coefficients forward** along a `G`-equivariant map `h : X → X'` commutes with
the twisted differentials, with coefficients in `C_*(X; R)` and in `C_*(X'; R)`. -/
theorem RowFiniteTwistingCocycle.coefficientDifferential_mapRange_cubicalChainModuleLinearMap
    (m : RowFiniteTwistingCocycle (R := R) (A := normalizedCubicalChainAlgebra G R)
      (cubicalChainGrading G R) (cubicalChainDifferential G R) P ind)
    {X' : Type uX} [TopologicalSpace X'] [MulAction Gᵐᵒᵖ X'] [ContinuousSMul Gᵐᵒᵖ X']
    (h : C(X, X')) (hh : ∀ (g : G) (x : X), h (op g • x) = op g • h x)
    (u : P →₀ cubicalChainModule X G R) :
    m.coefficientDifferential (cubicalChainModule_isDGRightModule X' G R)
        (Finsupp.mapRange.linearMap (cubicalChainModuleLinearMap R h) u) =
      Finsupp.mapRange.linearMap (cubicalChainModuleLinearMap R h)
        (m.coefficientDifferential (cubicalChainModule_isDGRightModule X G R) u) := by
  have hl : (cubicalChainModuleMap R h hh).toLinearMap.restrictScalars R =
      cubicalChainModuleLinearMap R h :=
    LinearMap.ext (cubicalChainModuleMap_apply h hh)
  rw [← hl]
  exact m.coefficientDifferential_mapRange _ _ _ u

end CoefficientPairing

end TauCeti
