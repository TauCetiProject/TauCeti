/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Projection
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Extension
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Prod

/-!
# The determinant circle bundle of a `Spinᶜ` lift and its map to `P ×_B Q`

Let `R` be a principal `Spinᶜ(n)`-bundle over `B` and `P` a principal `SO(n)`-bundle, and let
`φ : R → P` be a fibrewise map equivariant along the rotation part `[s, z] ↦ π(s)` of `Spinᶜ(n)`
(`CliffordAlgebra.spinCGroup.realToSpecialOrthogonalRange`). For `P` the oriented orthonormal
frame bundle of an oriented Riemannian manifold this is a `Spinᶜ` structure: a lift of the frame
bundle along `Spinᶜ(n) → SO(n)`.

The **determinant circle bundle** of `R` is the principal `U(1)`-bundle
`Q = R ×_det U(1)` (`TauCeti.PrincipalBundle.spinCDetCircleBundle`), the extension of structure
group of `R` along the determinant character `[s, z] ↦ z²`; it is a `C^k` principal bundle when
`R` is. The map `r ↦ [r, 1]` from `R` to `Q` is equivariant along `det`
(`TauCeti.PrincipalBundle.inl_op_smul_spinCDetCircleBundle`) and then `C^k`
(`TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_inl_spinCDetCircleBundle`). The determinant
line `R ×_det ℂ` of `R` is the line associated with `Q` by the standard character of `U(1)`.

The map `r ↦ (φ r, [r, 1])` (`TauCeti.PrincipalBundle.spinCToProdDetCircle`) from `R` to the fibre
product `P ×_B Q`

* covers the identity of `B`, being fibrewise;
* is smooth when `φ` is (`TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_spinCToProdDetCircle_iff`,
  for any structure group of `P`);
* is equivariant along the homomorphism `[s, z] ↦ (π(s), z²) : Spinᶜ(n) → SO(n) × U(1)`
  (`TauCeti.PrincipalBundle.spinCToProdDetCircle_op_smul` on fibres,
  `TauCeti.PrincipalBundle.fiberwiseMap_spinCToProdDetCircle_op_smul` on total spaces, for `φ`
  equivariant along any homomorphism `ψ` from `Spinᶜ(n)` to the structure group of `P`), whose
  differential at the identity is the isomorphism `spinᶜ(n) ≃ so(n) × u(1)`
  (`CliffordAlgebra.spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv`);
* is a fibrewise double cover: it is onto every fibre of `P ×_B Q`
  (`TauCeti.PrincipalBundle.spinCToProdDetCircle_surjective`), and two points of a fibre of `R`
  have the same image exactly when they agree or differ by the central element `[1, -1]`
  (`TauCeti.PrincipalBundle.spinCToProdDetCircle_eq_spinCToProdDetCircle_iff`), the kernel of
  `Spinᶜ(n) → SO(n) × U(1)`.

These are the properties along which a connection form on `P × Q`, such as a Levi-Civita
connection together with a unitary connection on the determinant line, lifts to a connection form
on `R` (`TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_symm_mpullback`), the `Spinᶜ`
connection. The general facts used, for pairs of equivariant maps into a fibre product, are
`TauCeti.PrincipalBundle.FiberProd.contMDiff_fiberwiseMap_mk_iff`,
`TauCeti.PrincipalBundle.FiberProd.fiberwiseMap_mk_op_smul`,
`TauCeti.PrincipalBundle.FiberProd.mk_eq_mk_iff_division_mem_ker` and
`TauCeti.PrincipalBundle.FiberProd.mk_surjective_of_surjective`.

## Main definitions

* `TauCeti.PrincipalBundle.spinCDetCircleBundle`: the determinant circle bundle `R ×_det U(1)`.
* `TauCeti.PrincipalBundle.spinCToProdDetCircle`: the map `r ↦ (φ r, [r, 1])` into `P ×_B Q`.

## Main results

* `TauCeti.PrincipalBundle.inl_op_smul_spinCDetCircleBundle`,
  `TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_inl_spinCDetCircleBundle`: `r ↦ [r, 1]` is
  equivariant along `det` and `C^k`.
* `TauCeti.PrincipalBundle.contMDiff_fiberwiseMap_spinCToProdDetCircle_iff`: it is `C^k` exactly
  when `φ` is.
* `TauCeti.PrincipalBundle.spinCToProdDetCircle_op_smul`,
  `TauCeti.PrincipalBundle.fiberwiseMap_spinCToProdDetCircle_op_smul`: it is equivariant along
  `g ↦ (ψ g, det g)` when `φ` is equivariant along `ψ`, for instance along `[s, z] ↦ (π(s), z²)`.
* `TauCeti.PrincipalBundle.spinCToProdDetCircle_surjective`,
  `TauCeti.PrincipalBundle.spinCToProdDetCircle_eq_spinCToProdDetCircle_iff`: it is a fibrewise
  double cover.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace TauCeti.PrincipalBundle

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace

local notation "SpecialOrthogonalUnitsRange(" n ")" =>
  MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
    (realCliffordForm n 0 : QuadraticForm ℝ (Fin n → ℝ)))

local notation "SpecialOrthogonalLieModel(" n ")" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (SpecialOrthogonalUnitsRange(n)))

variable (n : ℕ) (hQ : realCliffordForm n 0 ≠ 0)

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)
local notation "ISO" => 𝓘(ℝ, SpecialOrthogonalLieModel(n))
local notation "G" => spinCGroup (realCliffordForm n 0) hQ

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  (R : B → Type*) [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) R)]
  [∀ b, TopologicalSpace (R b)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) R]
  [∀ b, MulAction (spinCGroup (realCliffordForm n 0) hQ)ᵐᵒᵖ (R b)]
  [PrincipalBundle (spinCGroup (realCliffordForm n 0) hQ) R]

/-! ### The determinant circle bundle -/

/-- The **determinant circle bundle** `R ×_det U(1)` of a principal `Spinᶜ(n)`-bundle `R`: the
principal `U(1)`-bundle obtained by extending the structure group of `R` along the determinant
character `[s, z] ↦ z²`. -/
abbrev spinCDetCircleBundle : B → Type _ :=
  Extend R (detContinuousMonoidHom (realCliffordForm n 0) hQ).toMonoidHom
    (detContinuousMonoidHom (realCliffordForm n 0) hQ).continuous_toFun

/-- The determinant circle bundle of a `C^k` principal `Spinᶜ(n)`-bundle is a `C^k` principal
`U(1)`-bundle. -/
instance {k : ℕ∞ω} [ENat.LEInfty k] [ContMDiffFiberBundle k G R IB IC] :
    ContMDiffFiberBundle k Circle (spinCDetCircleBundle n hQ R) IB (𝓡 1) :=
  Extend.contMDiffFiberBundle IC ((contMDiff_detContinuousMonoidHom n hQ).of_le ENat.LEInfty.out)

/-! ### The map to the fibre product -/

variable {R} {P : B → Type*}

/-- **Equivariance of `r ↦ [r, 1]`.** The canonical map from a principal `Spinᶜ(n)`-bundle `R` to
its determinant circle bundle is equivariant along the determinant character:
`[r · g, 1] = [r, 1] · det g`. -/
theorem inl_op_smul_spinCDetCircleBundle {b : B} (r : R b) (g : G) :
    (Extend.inl (detContinuousMonoidHom (realCliffordForm n 0) hQ).toMonoidHom
        (detContinuousMonoidHom (realCliffordForm n 0) hQ).continuous_toFun (op g • r) :
          spinCDetCircleBundle n hQ R b) =
      op (det (realCliffordForm n 0) hQ g) •
        Extend.inl (detContinuousMonoidHom (realCliffordForm n 0) hQ).toMonoidHom
          (detContinuousMonoidHom (realCliffordForm n 0) hQ).continuous_toFun r := by
  rw [← detContinuousMonoidHom_apply]
  simp only [Extend.inl_smul, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass]

/-- The map `r ↦ (φ r, [r, 1])` from a principal `Spinᶜ(n)`-bundle `R` with a fibrewise map
`φ : R → P` to the fibre product of `P` and the determinant circle bundle of `R`. When `P` is a
principal `SO(n)`-bundle and `φ` is equivariant along `Spinᶜ(n) → SO(n)`, it is equivariant along
`[s, z] ↦ (π(s), z²) : Spinᶜ(n) → SO(n) × U(1)` and a fibrewise double cover. -/
def spinCToProdDetCircle (φ : ∀ b, R b → P b) (b : B) (r : R b) :
    FiberProd P (spinCDetCircleBundle n hQ R) b :=
  FiberProd.mk (φ b r) (Extend.inl _ _ r)

variable (φ : ∀ b, R b → P b)

/-- `spinCToProdDetCircle n hQ φ` sends `r` to `(φ r, [r, 1])`. -/
theorem spinCToProdDetCircle_def :
    spinCToProdDetCircle n hQ φ = fun b r ↦ FiberProd.mk (φ b r) (Extend.inl _ _ r) :=
  (rfl)

@[simp]
theorem fst_spinCToProdDetCircle (b : B) (r : R b) :
    (spinCToProdDetCircle n hQ φ b r).fst = φ b r :=
  (rfl)

@[simp]
theorem snd_spinCToProdDetCircle (b : B) (r : R b) :
    (spinCToProdDetCircle n hQ φ b r).snd = Extend.inl _ _ r :=
  (rfl)

section Smooth

variable {H : Type*} [One H] [TopologicalSpace H] {EH : Type*} [NormedAddCommGroup EH]
  [NormedSpace ℝ EH] {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [ChartedSpace HH H] [TopologicalSpace (TotalSpace H P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle H P] {k : ℕ∞ω} [ENat.LEInfty k]

/-- **Smoothness of `r ↦ [r, 1]`.** The map from a principal `Spinᶜ(n)`-bundle `R` to its
determinant circle bundle `R ×_det U(1)` is `C^k` on total spaces, because the determinant
character is smooth. -/
theorem contMDiff_fiberwiseMap_inl_spinCDetCircleBundle :
    ContMDiff (IB.prod IC) (IB.prod (𝓡 1)) k
      (fiberwiseMap (F := G) (F' := Circle) fun b (r : R b) ↦
        Extend.inl (detContinuousMonoidHom (realCliffordForm n 0) hQ).toMonoidHom
          (detContinuousMonoidHom (realCliffordForm n 0) hQ).continuous_toFun r) := by
  rw [ManifoldTotalSpace.fiberwiseMap_eq]
  exact Extend.contMDiff_inl _ ((contMDiff_detContinuousMonoidHom n hQ).of_le ENat.LEInfty.out)

/-- **Smoothness of `r ↦ (φ r, [r, 1])`.** It is `C^k` on total spaces exactly when `φ` is. The
model fibre `H` of `P` is arbitrary: it is `SO(n)` for an oriented frame bundle and `O(n)` for the
orthonormal frame bundle of a Riemannian vector bundle. -/
theorem contMDiff_fiberwiseMap_spinCToProdDetCircle_iff :
    ContMDiff (IB.prod IC) (IB.prod (IH.prod (𝓡 1))) k
        (fiberwiseMap (F := G) (F' := H × Circle) (spinCToProdDetCircle n hQ φ)) ↔
      ContMDiff (IB.prod IC) (IB.prod IH) k (fiberwiseMap (F := G) (F' := H) φ) := by
  rw [spinCToProdDetCircle_def]
  exact FiberProd.contMDiff_fiberwiseMap_mk_iff.trans
    (and_iff_left (contMDiff_fiberwiseMap_inl_spinCDetCircleBundle n hQ))

end Smooth

section Equivariant

variable {H : Type*} [Group H] [∀ b, MulAction Hᵐᵒᵖ (P b)]
  {ψ : spinCGroup (realCliffordForm n 0) hQ →* H} {φ}
  (hφ : ∀ b (r : R b) (g : spinCGroup (realCliffordForm n 0) hQ),
    φ b (op g • r) = op (ψ g) • φ b r)
include hφ

/-- **Equivariance of `r ↦ (φ r, [r, 1])` on fibres.** If `φ` is equivariant along a
homomorphism `ψ : Spinᶜ(n) →* H`, then `r ↦ (φ r, [r, 1])` is equivariant along
`g ↦ (ψ g, det g) : Spinᶜ(n) → H × U(1)`. For `ψ` the rotation part `[s, z] ↦ π(s)` into `SO(n)`
this is `[s, z] ↦ (π(s), z²)`
(`CliffordAlgebra.spinCGroup.realToSpecialOrthogonalProdDetSmoothRange`). -/
theorem spinCToProdDetCircle_op_smul (b : B) (r : R b) (g : G) :
    spinCToProdDetCircle n hQ φ b (op g • r) =
      op (ψ g, det (realCliffordForm n 0) hQ g) • spinCToProdDetCircle n hQ φ b r := by
  simp only [spinCToProdDetCircle_def, hφ, inl_op_smul_spinCDetCircleBundle,
    FiberProd.op_smul_mk]

variable [TopologicalSpace (TotalSpace H P)]

/-- **Equivariance of `r ↦ (φ r, [r, 1])`.** If `φ` is equivariant along a homomorphism
`ψ : Spinᶜ(n) →* H`, then `r ↦ (φ r, [r, 1])` is equivariant along
`g ↦ (ψ g, det g) : Spinᶜ(n) → H × U(1)` on the charted total spaces. -/
theorem fiberwiseMap_spinCToProdDetCircle_op_smul (g : G) (x : ManifoldTotalSpace G R) :
    fiberwiseMap (F := G) (F' := H × Circle) (spinCToProdDetCircle n hQ φ) (op g • x) =
      op (ψ g, det (realCliffordForm n 0) hQ g) •
        fiberwiseMap (F := G) (F' := H × Circle) (spinCToProdDetCircle n hQ φ) x := by
  rw [spinCToProdDetCircle_def, ← detContinuousMonoidHom_apply]
  exact FiberProd.fiberwiseMap_mk_op_smul (χ := (detContinuousMonoidHom _ hQ).toMonoidHom) hφ
    (fun _ ↦ Extend.inl_smul _ _) g x

end Equivariant

section Principal

variable [∀ b, MulAction (SpecialOrthogonalUnitsRange(n))ᵐᵒᵖ (P b)] {φ}
  (hφ : ∀ b (r : R b) (g : spinCGroup (realCliffordForm n 0) hQ),
    φ b (op g • r) = op (realToSpecialOrthogonalRange n hQ g) • φ b r)
include hφ

variable [TopologicalSpace (TotalSpace (SpecialOrthogonalUnitsRange(n)) P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle (SpecialOrthogonalUnitsRange(n)) P]
  [PrincipalBundle (SpecialOrthogonalUnitsRange(n)) P]

/-- **`r ↦ (φ r, [r, 1])` is onto every fibre of `P ×_B Q`** when `φ` is equivariant along
`[s, z] ↦ π(s)`: every pair of a point of `P` and a point of the determinant circle bundle over
the same base point comes from a point of `R`. -/
theorem spinCToProdDetCircle_surjective (b : B) :
    Function.Surjective (spinCToProdDetCircle n hQ φ b) := by
  have := nonempty_fiber_of_nonempty G R
  rw [spinCToProdDetCircle_def]
  refine FiberProd.mk_surjective_of_surjective hφ (fun _ ↦ Extend.inl_smul _ _) ?_
  intro y
  obtain ⟨g, rfl⟩ := realToSpecialOrthogonalProdDetSmoothRange_surjective n hQ y
  exact ⟨g, (realToSpecialOrthogonalProdDetSmoothRange_eq_prod n hQ g).symm⟩

/-- **The fibres of `r ↦ (φ r, [r, 1])` are the orbits of `{1, [1, -1]}`** when `φ` is
equivariant along `[s, z] ↦ π(s)`: two points of a fibre of `R` have the same image exactly when
they agree or differ by the central element `[1, -1]` of `Spinᶜ(n)`, the kernel of
`[s, z] ↦ (π(s), z²)`. -/
theorem spinCToProdDetCircle_eq_spinCToProdDetCircle_iff {b : B} (r r' : R b) :
    spinCToProdDetCircle n hQ φ b r = spinCToProdDetCircle n hQ φ b r' ↔
      r' = r ∨ r' = op (ofCircle (realCliffordForm n 0) hQ (-1)) • r := by
  simp only [spinCToProdDetCircle_def]
  rw [FiberProd.mk_eq_mk_iff_division_mem_ker hφ (fun _ ↦ Extend.inl_smul _ _), MonoidHom.mem_ker,
    ← realToSpecialOrthogonalProdDetSmoothRange_eq_prod,
    realToSpecialOrthogonalProdDetSmoothRange_eq_one_iff]
  simp [division_eq_iff, eq_comm]

end Principal

end TauCeti.PrincipalBundle
