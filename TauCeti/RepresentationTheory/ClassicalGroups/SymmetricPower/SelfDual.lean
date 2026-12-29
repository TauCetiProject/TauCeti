/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorPower.Symmetric.SelfDual
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.Tensor.Pi.External

/-!
# Self-duality of the symmetric powers of the standard representation of `SL₂`

Over a commutative ring `k` in which every binomial coefficient `d.choose i` is a unit (for
instance a field of characteristic zero), the determinant pairing
`Module.Basis.symmetricPowerEquivDual` on `Symᵈ(k²)` pairs `vᵈ` with `wᵈ` by `det (v, w) ^ d`. A
matrix `g ∈ GL₂(k)` multiplies it by `det g ^ d`, so it is an invariant form for `SL₂(k)` and
identifies the representation `Symᵈ(k²)` of `SL₂(k)` with its dual. Tensoring these
self-dualities factor by factor, the representation `W_d = ⨂ᵢ Sym^{dᵢ}(k²)` of `SL₂(k)^ι`, `ι`
finite, on which each factor acts on its own symmetric power, is self-dual too.

Restricting along a group homomorphism (`Representation.Equiv.res`) keeps the self-duality. In
particular `W_d` is self-dual on every subgroup of `SL₂(ℤ_p)^ι`, through `ℤ_p → K` for a field `K`
of characteristic zero, for instance the first congruence subgroup `G₁^ι` and its open subgroups,
on which `W_d` is also absolutely irreducible
(`TauCeti.span_range_piTensorProduct_map_symPowerRep_eq_top`).

## Main definitions

* `TauCeti.symPowerSLRepEquivDual`: the self-duality of `Symᵈ(k²)` as a representation of
  `SL₂(k)`.
* `TauCeti.piSymPowerSLRepEquivDual`: the self-duality of `⨂ᵢ Sym^{dᵢ}(k²)` as a representation
  of `SL₂(k)^ι`.

## Main results

* `TauCeti.symmetricPowerEquivDual_symPowerRep`: `g ∈ GL₂(k)` multiplies the pairing by
  `det g ^ d`.
* `TauCeti.isInvariantForm_symmetricPowerEquivDual`: the pairing is invariant under `SL₂(k)`.

## References

* G. Kings, D. Loeffler and S. L. Zerbes, *Rankin–Eisenstein classes for modular forms*,
  Amer. J. Math. 142 (2020), §5.1, for the determinant pairing.
* W. Fu, *Sharp bounds for multiplicities of Bianchi modular forms*, Ann. of Math. (2) 200
  (2024), §6, where the self-duality of these representations is used.
-/

public section

open Matrix
open scoped TensorProduct

universe u v

namespace TauCeti

variable (k : Type u) [CommRing k]

section SymPower

variable (d : ℕ)

/-- **`GL₂` acts on the self-duality of `Symᵈ(k²)` by `det ^ d`.** Pairing `Symᵈ(g) x` with
`Symᵈ(g) y` multiplies the pairing of `x` and `y` by `det g ^ d`. -/
theorem symmetricPowerEquivDual_symPowerRep (h : ∀ i ≤ d, IsUnit (d.choose i : k))
    (g : GL (Fin 2) k) (x y : Sym[k]^d(Fin 2 → k)) :
    (Pi.basisFun k (Fin 2)).symmetricPowerEquivDual h (symPowerRep k 2 d g x)
        (symPowerRep k 2 d g y) =
      (GeneralLinearGroup.det g : k) ^ d *
        (Pi.basisFun k (Fin 2)).symmetricPowerEquivDual h x y := by
  rw [symPowerRep, Representation.symmetricPower_apply,
    Module.Basis.symmetricPowerEquivDual_map_map, stdRep_apply, Matrix.det_mulVecLin,
    GeneralLinearGroup.val_det_apply]

/-- **The self-duality of `Symᵈ(k²)` is invariant under `SL₂(k)`.** -/
theorem isInvariantForm_symmetricPowerEquivDual (h : ∀ i ≤ d, IsUnit (d.choose i : k)) :
    Representation.IsInvariantForm ((symPowerRep k 2 d).comp SpecialLinearGroup.toGL)
      ((Pi.basisFun k (Fin 2)).symmetricPowerEquivDual h).toLinearMap := by
  refine Representation.isInvariantForm_iff.mpr fun g x y ↦ ?_
  rw [MonoidHom.comp_apply, LinearEquiv.coe_toLinearMap, symmetricPowerEquivDual_symPowerRep]
  simp

/-- **`Symᵈ(k²)` is a self-dual representation of `SL₂(k)`**, when every binomial coefficient
`d.choose i` is a unit in `k`. The equivalence with the dual is the determinant pairing
`Module.Basis.symmetricPowerEquivDual`, which pairs `vᵈ` with `wᵈ` by `det (v, w) ^ d`. -/
noncomputable def symPowerSLRepEquivDual (h : ∀ i ≤ d, IsUnit (d.choose i : k)) :
    Representation.Equiv ((symPowerRep k 2 d).comp SpecialLinearGroup.toGL)
      (Representation.dual ((symPowerRep k 2 d).comp SpecialLinearGroup.toGL)) :=
  .mk ((Pi.basisFun k (Fin 2)).symmetricPowerEquivDual h) fun g ↦ LinearMap.ext fun v ↦
    ((Representation.isInvariantForm_iff_isIntertwiningMap _ _).mp
      (isInvariantForm_symmetricPowerEquivDual k d h)).isIntertwining g v

/-- The self-duality of `Symᵈ(k²)` is the determinant pairing. -/
@[simp]
theorem symPowerSLRepEquivDual_apply (h : ∀ i ≤ d, IsUnit (d.choose i : k))
    (x : Sym[k]^d(Fin 2 → k)) :
    symPowerSLRepEquivDual k d h x = (Pi.basisFun k (Fin 2)).symmetricPowerEquivDual h x :=
  (rfl)

end SymPower

section PiTensorProduct

variable {ι : Type v} [Finite ι] (d : ι → ℕ)

/-- **`W_d = ⨂ᵢ Sym^{dᵢ}(k²)` is a self-dual representation of `SL₂(k)^ι`**, for `ι` finite and
when every binomial coefficient `(d i).choose j` is a unit in `k`. Each factor of `SL₂(k)^ι` acts
on its own symmetric power, and the equivalence with the dual is the tensor product of the
determinant pairings of the factors. -/
noncomputable def piSymPowerSLRepEquivDual (h : ∀ i, ∀ j ≤ d i, IsUnit ((d i).choose j : k)) :
    Representation.Equiv
      (Representation.piExternalTensor fun i ↦
        (symPowerRep k 2 (d i)).comp SpecialLinearGroup.toGL)
      (Representation.piExternalTensor fun i ↦
        (symPowerRep k 2 (d i)).comp SpecialLinearGroup.toGL).dual :=
  (Representation.Equiv.piExternalTensor fun i ↦ symPowerSLRepEquivDual k (d i) (h i)).trans
    (Representation.piExternalTensorDualEquiv _)

/-- The self-duality of `⨂ᵢ Sym^{dᵢ}(k²)` pairs two pure tensors by the product of the
determinant pairings of their factors. -/
@[simp]
theorem piSymPowerSLRepEquivDual_tprod_tprod [Fintype ι]
    (h : ∀ i, ∀ j ≤ d i, IsUnit ((d i).choose j : k)) (x y : ∀ i, Sym[k]^(d i)(Fin 2 → k)) :
    piSymPowerSLRepEquivDual k d h (PiTensorProduct.tprod k x) (PiTensorProduct.tprod k y) =
      ∏ i, (Pi.basisFun k (Fin 2)).symmetricPowerEquivDual (h i) (x i) (y i) := by
  simp [piSymPowerSLRepEquivDual]

end PiTensorProduct

end TauCeti
