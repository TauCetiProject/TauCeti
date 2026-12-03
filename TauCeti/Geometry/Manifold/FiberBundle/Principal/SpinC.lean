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
`Q = R ×_det U(1)` (`CliffordAlgebra.spinCGroup.detCircleBundle`), the extension of structure
group of `R` along the determinant character `[s, z] ↦ z²`; it is a `C^k` principal bundle when
`R` is. The determinant line `R ×_det ℂ` of `R` is the line associated with `Q` by the standard
character of `U(1)`.

The map `r ↦ (φ r, [r, 1])` (`CliffordAlgebra.spinCGroup.toProdDetCircle`) from `R` to the fibre
product `P ×_B Q`

* covers the identity of `B`, being fibrewise;
* is smooth when `φ` is (`CliffordAlgebra.spinCGroup.contMDiff_fiberwiseMap_toProdDetCircle_iff`);
* is equivariant along the homomorphism `[s, z] ↦ (π(s), z²) : Spinᶜ(n) → SO(n) × U(1)`
  (`CliffordAlgebra.spinCGroup.fiberwiseMap_toProdDetCircle_op_smul`), whose differential at the
  identity is the isomorphism `spinᶜ(n) ≃ so(n) × u(1)`
  (`CliffordAlgebra.spinCGroup.realToSpecialOrthogonalProdDetGroupLieAlgebraEquiv`);
* is a fibrewise double cover: it is onto every fibre of `P ×_B Q`
  (`CliffordAlgebra.spinCGroup.toProdDetCircle_surjective`), and two points of a fibre of `R`
  have the same image exactly when they agree or differ by the central element `[1, -1]`
  (`CliffordAlgebra.spinCGroup.toProdDetCircle_eq_toProdDetCircle_iff`), the kernel of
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

* `CliffordAlgebra.spinCGroup.detCircleBundle`: the determinant circle bundle `R ×_det U(1)`.
* `CliffordAlgebra.spinCGroup.toProdDetCircle`: the map `r ↦ (φ r, [r, 1])` into `P ×_B Q`.

## Main results

* `CliffordAlgebra.spinCGroup.contMDiff_fiberwiseMap_toProdDetCircle_iff`: it is `C^k` exactly
  when `φ` is.
* `CliffordAlgebra.spinCGroup.fiberwiseMap_toProdDetCircle_op_smul`: it is equivariant along
  `[s, z] ↦ (π(s), z²)`.
* `CliffordAlgebra.spinCGroup.toProdDetCircle_surjective`,
  `CliffordAlgebra.spinCGroup.toProdDetCircle_eq_toProdDetCircle_iff`: it is a fibrewise double
  cover.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite CliffordAlgebra TauCeti TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace CliffordAlgebra.spinCGroup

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
abbrev detCircleBundle : B → Type _ :=
  Extend R (detContinuousMonoidHom (realCliffordForm n 0) hQ).toMonoidHom
    (detContinuousMonoidHom (realCliffordForm n 0) hQ).continuous_toFun

/-- The determinant character, as the homomorphism along which `detCircleBundle` extends, is
smooth. -/
private theorem contMDiff_detContinuousMonoidHom {k : ℕ∞ω} [ENat.LEInfty k] :
    ContMDiff IC (𝓡 1) k (detContinuousMonoidHom (realCliffordForm n 0) hQ).toMonoidHom := by
  have h : ⇑(detContinuousMonoidHom (realCliffordForm n 0) hQ).toMonoidHom =
      ⇑(det (realCliffordForm n 0) hQ) :=
    funext (detContinuousMonoidHom_apply _ hQ)
  rw [h]
  exact (contMDiff_realDet n hQ).of_le ENat.LEInfty.out

/-- The determinant circle bundle of a `C^k` principal `Spinᶜ(n)`-bundle is a `C^k` principal
`U(1)`-bundle. -/
instance {k : ℕ∞ω} [ENat.LEInfty k] [ContMDiffFiberBundle k G R IB IC] :
    ContMDiffFiberBundle k Circle (detCircleBundle n hQ R) IB (𝓡 1) :=
  Extend.contMDiffFiberBundle IC (contMDiff_detContinuousMonoidHom n hQ)

/-! ### The map to the fibre product -/

variable {R} {P : B → Type*}

/-- The map `r ↦ (φ r, [r, 1])` from a principal `Spinᶜ(n)`-bundle `R` with a fibrewise map
`φ : R → P` to the fibre product of `P` and the determinant circle bundle of `R`. When `P` is a
principal `SO(n)`-bundle and `φ` is equivariant along `Spinᶜ(n) → SO(n)`, it is equivariant along
`[s, z] ↦ (π(s), z²) : Spinᶜ(n) → SO(n) × U(1)` and a fibrewise double cover. -/
def toProdDetCircle (φ : ∀ b, R b → P b) (b : B) (r : R b) :
    FiberProd P (detCircleBundle n hQ R) b :=
  FiberProd.mk (φ b r) (Extend.inl _ _ r)

variable (φ : ∀ b, R b → P b)

/-- `toProdDetCircle n hQ φ` sends `r` to `(φ r, [r, 1])`. -/
theorem toProdDetCircle_def :
    toProdDetCircle n hQ φ = fun b r ↦ FiberProd.mk (φ b r) (Extend.inl _ _ r) :=
  (rfl)

@[simp]
theorem fst_toProdDetCircle (b : B) (r : R b) : (toProdDetCircle n hQ φ b r).fst = φ b r :=
  (rfl)

@[simp]
theorem snd_toProdDetCircle (b : B) (r : R b) :
    (toProdDetCircle n hQ φ b r).snd = Extend.inl _ _ r :=
  (rfl)

/-- The pair of the rotation part and the determinant character is `[s, z] ↦ (π(s), z²)`. -/
private theorem prod_apply_eq (g : G) :
    (realToSpecialOrthogonalRange n hQ).toMonoidHom.prod
        (detContinuousMonoidHom (realCliffordForm n 0) hQ).toMonoidHom g =
      realToSpecialOrthogonalProdDetSmoothRange n hQ g := by
  rw [realToSpecialOrthogonalProdDetSmoothRange_apply, MonoidHom.prod_apply]
  exact Prod.ext (rfl) (detContinuousMonoidHom_apply _ hQ g)

section Smooth

variable [TopologicalSpace (TotalSpace (SpecialOrthogonalUnitsRange(n)) P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle (SpecialOrthogonalUnitsRange(n)) P]
  {k : ℕ∞ω} [ENat.LEInfty k]

/-- **Smoothness of `r ↦ (φ r, [r, 1])`.** It is `C^k` on total spaces exactly when `φ` is. -/
theorem contMDiff_fiberwiseMap_toProdDetCircle_iff :
    ContMDiff (IB.prod IC) (IB.prod (𝓘(ℝ, SpecialOrthogonalLieModel(n)).prod (𝓡 1))) k
        (fiberwiseMap (F := G) (F' := SpecialOrthogonalUnitsRange(n) × Circle)
          (toProdDetCircle n hQ φ)) ↔
      ContMDiff (IB.prod IC) (IB.prod ISO) k
        (fiberwiseMap (F := G) (F' := SpecialOrthogonalUnitsRange(n)) φ) := by
  have hinl : ContMDiff (IB.prod IC) (IB.prod (𝓡 1)) k
      (fiberwiseMap (F := G) (F' := Circle) fun b (r : R b) ↦
        Extend.inl (detContinuousMonoidHom (realCliffordForm n 0) hQ).toMonoidHom
          (detContinuousMonoidHom (realCliffordForm n 0) hQ).continuous_toFun r) := by
    rw [ManifoldTotalSpace.fiberwiseMap_eq]
    exact Extend.contMDiff_inl _ (contMDiff_detContinuousMonoidHom n hQ)
  rw [toProdDetCircle_def]
  exact FiberProd.contMDiff_fiberwiseMap_mk_iff.trans (and_iff_left hinl)

end Smooth

section Principal

variable [TopologicalSpace (TotalSpace (SpecialOrthogonalUnitsRange(n)) P)]
  [∀ b, MulAction (SpecialOrthogonalUnitsRange(n))ᵐᵒᵖ (P b)] {φ}
  (hφ : ∀ b (r : R b) (g : spinCGroup (realCliffordForm n 0) hQ),
    φ b (op g • r) = op (realToSpecialOrthogonalRange n hQ g) • φ b r)
include hφ

/-- **Equivariance of `r ↦ (φ r, [r, 1])`.** If `φ` is equivariant along `[s, z] ↦ π(s)`, then
`r ↦ (φ r, [r, 1])` is equivariant along `[s, z] ↦ (π(s), z²) : Spinᶜ(n) → SO(n) × U(1)` on the
charted total spaces. -/
theorem fiberwiseMap_toProdDetCircle_op_smul (g : G) (x : ManifoldTotalSpace G R) :
    fiberwiseMap (F := G) (F' := SpecialOrthogonalUnitsRange(n) × Circle)
        (toProdDetCircle n hQ φ) (op g • x) =
      op (realToSpecialOrthogonalProdDetSmoothRange n hQ g) •
        fiberwiseMap (F := G) (F' := SpecialOrthogonalUnitsRange(n) × Circle)
          (toProdDetCircle n hQ φ) x := by
  rw [← prod_apply_eq, toProdDetCircle_def]
  exact FiberProd.fiberwiseMap_mk_op_smul hφ (fun _ ↦ Extend.inl_smul _ _) g x

variable [∀ b, TopologicalSpace (P b)] [FiberBundle (SpecialOrthogonalUnitsRange(n)) P]
  [PrincipalBundle (SpecialOrthogonalUnitsRange(n)) P]

/-- **`r ↦ (φ r, [r, 1])` is onto every fibre of `P ×_B Q`** when `φ` is equivariant along
`[s, z] ↦ π(s)`: every pair of a point of `P` and a point of the determinant circle bundle over
the same base point comes from a point of `R`. -/
theorem toProdDetCircle_surjective (b : B) : Function.Surjective (toProdDetCircle n hQ φ b) := by
  have := nonempty_fiber_of_nonempty G R
  rw [toProdDetCircle_def]
  refine FiberProd.mk_surjective_of_surjective hφ (fun _ ↦ Extend.inl_smul _ _) ?_
  intro y
  obtain ⟨g, rfl⟩ := realToSpecialOrthogonalProdDetSmoothRange_surjective n hQ y
  exact ⟨g, prod_apply_eq n hQ g⟩

/-- **The fibres of `r ↦ (φ r, [r, 1])` are the orbits of `{1, [1, -1]}`** when `φ` is
equivariant along `[s, z] ↦ π(s)`: two points of a fibre of `R` have the same image exactly when
they agree or differ by the central element `[1, -1]` of `Spinᶜ(n)`, the kernel of
`[s, z] ↦ (π(s), z²)`. -/
theorem toProdDetCircle_eq_toProdDetCircle_iff {b : B} (r r' : R b) :
    toProdDetCircle n hQ φ b r = toProdDetCircle n hQ φ b r' ↔
      r' = r ∨ r' = op (ofCircle (realCliffordForm n 0) hQ (-1)) • r := by
  simp only [toProdDetCircle_def]
  rw [FiberProd.mk_eq_mk_iff_division_mem_ker hφ (fun _ ↦ Extend.inl_smul _ _), MonoidHom.mem_ker,
    prod_apply_eq, realToSpecialOrthogonalProdDetSmoothRange_eq_one_iff, division_eq_iff,
    division_eq_iff, op_one, one_smul, eq_comm (a := r), eq_comm (b := r')]

end Principal

end CliffordAlgebra.spinCGroup
