/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.QuasiIso
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CochainComplex
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CoefficientPairing

-- The terms of the coefficient complex are graded pieces only after unfolding its definition.
import all TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Coefficients

/-!
# The coefficient pairing as a cochain map

Let `m` be a row-finite twisting cocycle over the normalized cubical chains `C_*(G; R)` of a
topological monoid `G`, on generators `x` of index `ind x`, let `Y` be a space with a left action of
`G`, and let `c x` be chains of `Y` of cohomological degree `-ind x` solving the cocycle equation
`∑_y m_{x,y} · c_y = ∂ c_x`. For a space `X` with a right action of `G` and a map `f : X × Y → Z`
balanced over `G`, the pairing `σ e_x ↦ f_*(σ × c_x)` (`TauCeti.coefficientPairing`) preserves
degrees and commutes with the differentials. This file reads it as a cochain map

`C_*(X; R) ⊗ ⟨P⟩ ⟶ C_*(Z; R)`

from the twisted complex of `m` with coefficients in the chains of `X` to the normalized cubical
chain complex of `Z`, reindexed as a cochain complex in nonpositive degrees
(`TauCeti.coefficientPairingCochainMap`), and shows that it is natural in `Z` and, for equivariant
maps, in `X` and in `Y`.

## Main definitions

* `TauCeti.coefficientPairingCochainMap`: the coefficient pairing as a cochain map.

## Main results

* `TauCeti.coefficientPairingCochainMap_f_apply`: its value on a coefficient vector.
* `TauCeti.quasiIso_coefficientPairingCochainMap_iff`: it is a quasi-isomorphism exactly when every
  relative cycle is a relative boundary.
* `TauCeti.coefficientPairingCochainMap_comp_extendMap`: followed by the push-forward along
  `g : Z → Z'`, it is the pairing along `g ∘ f`.
* `TauCeti.coefficientPairingCochainMap_cubicalChainModuleLinearMap_comp`: naturality in the space
  `Y` of the chains `c x`.
* `TauCeti.coefficientCochainComplexMap_comp_coefficientPairingCochainMap`: naturality in the space
  of coefficients.
* `TauCeti.coefficientCochainComplexMap_comp_coefficientPairingCochainMap_eq_comp_extendMap`:
  naturality in both spaces at once.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 2 and §7.1.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex MulOpposite

namespace TauCeti

universe u

variable {G K : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G] {X X' : Type u}
  [TopologicalSpace X] [TopologicalSpace X'] {Y : Type*} [TopologicalSpace Y] {Z Z' : Type u}
  [TopologicalSpace Z] [TopologicalSpace Z'] [MulAction Gᵐᵒᵖ X] [ContinuousSMul Gᵐᵒᵖ X]
  [MulAction Gᵐᵒᵖ X'] [ContinuousSMul Gᵐᵒᵖ X'] [MulAction G Y] [ContinuousSMul G Y]
  {R : Type u} [CommRing R] {P : Type u} {ind : P → ℤ}
  (m : RowFiniteTwistingCocycle (R := R) (A := normalizedCubicalChainAlgebra G R)
    (cubicalChainGrading G R) (cubicalChainDifferential G R) P ind)
  {c : P → cubicalChainModule Y K R}
  (hdeg : ∀ x, c x ∈ cubicalChainModuleGrading Y K R (-ind x))
  (hc : ∀ x, Finsupp.linearCombination (normalizedCubicalChainAlgebra G R) c (m.m x) =
    cubicalChainModuleDifferential Y K R (c x))

/-- The coefficient pairing, as a cochain map to the graded cochain complex of the chain module of
`Z`. -/
private def coefficientPairingGradedHom {f : C(X × Y, Z)}
    (hf : ∀ (g : G) (x : X) (y : Y), f (op g • x, y) = f (x, g • y)) :
    m.coefficientCochainComplex (cubicalChainModule_isDGRightModule X G R) ⟶
      cubicalChainModuleCochainComplex Z K R :=
  gradedCochainComplexHom (coefficientPairing c f) (isHomogeneous_coefficientPairing hdeg f)
    fun _ u ↦ (coefficientPairing_coefficientDifferential m hc hf u).symm

/-- **The coefficient pairing as a cochain map.** For chains `c x` of degree `-ind x` solving the
cocycle equation of `m`, and a map `f : X × Y → Z` balanced over `G`, the pairing
`σ e_x ↦ f_*(σ × c_x)`, from the twisted complex of `m` with coefficients in the chains of `X` to
the normalized cubical chain complex of `Z`, reindexed as a cochain complex in nonpositive
degrees. -/
def coefficientPairingCochainMap {f : C(X × Y, Z)}
    (hf : ∀ (g : G) (x : X) (y : Y), f (op g • x, y) = f (x, g • y)) :
    m.coefficientCochainComplex (cubicalChainModule_isDGRightModule X G R) ⟶
      ((normalizedCubicalChainComplex R).obj (TopCat.of Z)).extend
        ComplexShape.embeddingDownNat :=
  coefficientPairingGradedHom m hdeg hc hf ≫ (cubicalChainModuleCochainComplexIso Z K R).hom

variable {f : C(X × Y, Z)} (hf : ∀ (g : G) (x : X) (y : Y), f (op g • x, y) = f (x, g • y))

/-- The cochain map `TauCeti.coefficientPairingCochainMap` sends a coefficient vector of total
degree `-n` to its pairing with the chains `c x`, a chain of dimension `n`. -/
theorem coefficientPairingCochainMap_f_apply {n : ℕ} {i : ℤ}
    (h : ComplexShape.embeddingDownNat.f n = i)
    (x : (m.coefficientCochainComplex (cubicalChainModule_isDGRightModule X G R)).X i) :
    cubicalChainModuleLof Z K R n
      ((((normalizedCubicalChainComplex R).obj (TopCat.of Z)).extendXIso
        ComplexShape.embeddingDownNat h).hom
          (((coefficientPairingCochainMap m hdeg hc hf).f i).hom x)) =
      coefficientPairing (G := G) c f (m.coefficientCochainComplexXEquiv _ i x).val :=
  (cubicalChainModuleCochainComplexIso_hom_f_apply h _).trans
    (gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ i x)

/-- **The coefficient pairing is a quasi-isomorphism exactly when every relative cycle is a relative
boundary**: the cochain map `TauCeti.coefficientPairingCochainMap` is a quasi-isomorphism exactly
when for every coefficient vector `u` with `D u = 0` and every chain `w` with `Ψ u = ∂ w`, where `Ψ`
is the pairing, there are `u'` and `w'` with `D u' = u` and `Ψ u' + ∂ w' = w`. -/
theorem quasiIso_coefficientPairingCochainMap_iff :
    QuasiIso (coefficientPairingCochainMap m hdeg hc hf) ↔
      ∀ u w, m.coefficientDifferential (cubicalChainModule_isDGRightModule X G R) u = 0 →
        coefficientPairing (G := G) c f u = cubicalChainModuleDifferential Z K R w →
        ∃ u' w', m.coefficientDifferential (cubicalChainModule_isDGRightModule X G R) u' = u ∧
          coefficientPairing (G := G) c f u' + cubicalChainModuleDifferential Z K R w' = w :=
  -- The coefficient complex is a graded cochain complex only up to unfolding, which `rw` does
  -- not see through; the term-mode `Iff.trans` elaborates up to definitional unfolding.
  (quasiIso_iff_comp_right _ _).trans (quasiIso_gradedCochainComplexHom_iff_forall_exists _ _ _)

/-- **Naturality in the target**: the pairing along `f` followed by the push-forward along
`g : Z → Z'` is the pairing along `g ∘ f`. -/
@[reassoc]
theorem coefficientPairingCochainMap_comp_extendMap (g : C(Z, Z')) :
    coefficientPairingCochainMap m hdeg hc hf ≫
        extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom g))
          ComplexShape.embeddingDownNat =
      coefficientPairingCochainMap m hdeg hc (f := g.comp f) fun a x y ↦ congrArg g (hf a x y) := by
  rw [coefficientPairingCochainMap, coefficientPairingCochainMap, Category.assoc,
    ← cubicalChainModuleCochainComplexHom_comp_cubicalChainModuleCochainComplexIso_hom
      (G := K) (G' := K) g, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  unfold coefficientPairingGradedHom
  refine (gradedCochainComplexHom_comp _ _ _ _ _ _).symm.trans ?_
  congr 1
  exact LinearMap.ext fun u ↦ cubicalChainModuleLinearMap_coefficientPairing c f g u

/-- **Naturality in the space of the chains `c x`**: the pairing with the push-forwards of the
chains `c x` along `k : Y → Y'`, along a map `f : X × Y' → Z`, is the pairing with the chains `c x`
along `f ∘ (1 × k)`. -/
theorem coefficientPairingCochainMap_cubicalChainModuleLinearMap_comp {Y' : Type*}
    [TopologicalSpace Y'] [MulAction G Y'] [ContinuousSMul G Y'] (k : C(Y, Y')) {f : C(X × Y', Z)}
    (hdeg' : ∀ x, (cubicalChainModuleLinearMap (G' := K) R k ∘ c) x ∈
      cubicalChainModuleGrading Y' K R (-ind x))
    (hc' : ∀ x, Finsupp.linearCombination (normalizedCubicalChainAlgebra G R)
        (cubicalChainModuleLinearMap (G' := K) R k ∘ c) (m.m x) =
      cubicalChainModuleDifferential Y' K R ((cubicalChainModuleLinearMap (G' := K) R k ∘ c) x))
    (hf : ∀ (g : G) (x : X) (y : Y'), f (op g • x, y) = f (x, g • y)) {f' : C(X × Y, Z)}
    (hf' : ∀ (g : G) (x : X) (y : Y), f' (op g • x, y) = f' (x, g • y))
    (hff' : f.comp ((ContinuousMap.id X).prodMap k) = f') :
    coefficientPairingCochainMap m hdeg' hc' hf = coefficientPairingCochainMap m hdeg hc hf' := by
  rw [coefficientPairingCochainMap, coefficientPairingCochainMap]
  refine congrArg (· ≫ _) ?_
  unfold coefficientPairingGradedHom
  congr 1
  refine LinearMap.ext fun u ↦ ?_
  rw [← hff', coefficientPairing_cubicalChainModuleLinearMap_comp]

/-- **Naturality in the space of coefficients**: let `h : X' → X` be an equivariant map, inducing
the morphism `φ` of DG modules of chains. The map which `φ` induces on the twisted complexes,
followed by the pairing along `f`, is the pairing along `f ∘ (h × 1)`. -/
@[reassoc]
theorem coefficientCochainComplexMap_comp_coefficientPairingCochainMap (h : C(X', X))
    (φ : DGRightModuleHom (cubicalChainModule_isDGRightModule X' G R)
      (cubicalChainModule_isDGRightModule X G R))
    (hφ : ∀ σ, φ σ = cubicalChainModuleLinearMap R h σ) {f' : C(X' × Y, Z)}
    (hf' : ∀ (g : G) (x : X') (y : Y), f' (op g • x, y) = f' (x, g • y))
    (hff' : f.comp (h.prodMap (.id Y)) = f') :
    m.coefficientCochainComplexMap _ _ φ ≫ coefficientPairingCochainMap m hdeg hc hf =
      coefficientPairingCochainMap m hdeg hc hf' := by
  rw [coefficientPairingCochainMap, coefficientPairingCochainMap, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  unfold coefficientPairingGradedHom
  refine (gradedCochainComplexHom_comp _ _ _ _ _ _).symm.trans ?_
  congr 1
  refine LinearMap.ext fun u ↦ ?_
  rw [← hff', ← coefficientPairing_mapRange_cubicalChainModuleLinearMap (G := G)]
  refine congrArg (coefficientPairing (G := G) c f) (Finsupp.ext fun x ↦ ?_)
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_apply]
  exact hφ (u x)

/-- **Naturality in both spaces**: let `h : X' → X` be an equivariant map, inducing the morphism
`φ` of DG modules of chains, and let `f' : X' × Y → Z'` be balanced, with
`f ∘ (h × 1) = g ∘ f'` for a map `g : Z' → Z`. The map which `φ` induces on the twisted complexes,
followed by the pairing along `f`, is the pairing along `f'` followed by the push-forward along
`g`. -/
@[reassoc]
theorem coefficientCochainComplexMap_comp_coefficientPairingCochainMap_eq_comp_extendMap
    (h : C(X', X))
    (φ : DGRightModuleHom (cubicalChainModule_isDGRightModule X' G R)
      (cubicalChainModule_isDGRightModule X G R))
    (hφ : ∀ σ, φ σ = cubicalChainModuleLinearMap R h σ) {f' : C(X' × Y, Z')}
    (hf' : ∀ (g : G) (x : X') (y : Y), f' (op g • x, y) = f' (x, g • y)) (g : C(Z', Z))
    (hfg : f.comp (h.prodMap (.id Y)) = g.comp f') :
    m.coefficientCochainComplexMap _ _ φ ≫ coefficientPairingCochainMap m hdeg hc hf =
      coefficientPairingCochainMap m hdeg hc hf' ≫
        extendMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom g))
          ComplexShape.embeddingDownNat :=
  (coefficientCochainComplexMap_comp_coefficientPairingCochainMap m hdeg hc hf h φ hφ _ hfg).trans
    (coefficientPairingCochainMap_comp_extendMap m hdeg hc hf' g).symm

end TauCeti
