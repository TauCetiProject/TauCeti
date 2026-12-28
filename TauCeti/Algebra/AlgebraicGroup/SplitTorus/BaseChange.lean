/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import TauCeti.Algebra.Group.FreeAbelianCharacter
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality

/-!
# Base change of split-torus points

The rank-`σ` split torus over `k` is the diagonalizable group
`D(Multiplicative (σ →₀ ℤ))`, represented by the group algebra
`k[Multiplicative (σ →₀ ℤ)]`. This file records the base-changed functor-of-points
calculation: if `K` is a `k`-algebra and `A` is a commutative `K`-algebra, then the
convolution group of `K`-algebra maps out of
`K ⊗[k] k[Multiplicative (σ →₀ ℤ)]` is the product group `σ → Aˣ`.

The equivalence is the specialization of
`DiagonalizableGroup.baseChangePointsMulEquiv` to the free abelian character group, followed
by `freeAbelianCharEquiv`. The pointwise API reads a base-changed point on the standard
coordinate characters `1 ⊗ single (ofAdd (single i 1)) 1`, records the inverse evaluation,
and gives the finite-rank specialization.

More generally, let `H` be a `k`-bialgebra with an isomorphism `e` of `K ⊗[k] H` with the group
algebra `K[Multiplicative (σ →₀ ℤ)]`, for instance the coordinate ring of a torus split by `K`.
Then the points of `H` in a commutative `K`-algebra `A` are again the families `σ → Aˣ`.

## Main declarations

* `TauCeti.SplitTorus.baseChangePointsMulEquiv`: the multiplicative equivalence from
  base-changed points of the rank-`σ` split torus to coordinate families `σ → Aˣ`.
* `TauCeti.SplitTorus.baseChangePointsMulEquiv_apply_coe`: the equivalence reads a point on
  the base-changed standard coordinate generator.
* `TauCeti.SplitTorus.baseChangePointsMulEquiv_symm_apply_single_one`: the inverse equivalence
  takes each standard coordinate generator to the chosen coordinate.
* `TauCeti.SplitTorus.pointsMulEquivOfSplitting`: the coordinates `σ → Aˣ` of the `A`-points of `H`
  that a splitting of `H` over `K` defines.
* `TauCeti.SplitTorus.pointsMulEquivOfSplitting_mapValue`: these coordinates are natural in the
  `K`-algebra `A`.

## References

The base-change step is Tau Ceti's `DiagonalizableGroup.baseChangePointsMulEquiv`, and the
free-abelian character calculation is Tau Ceti's `freeAbelianCharEquiv`, built from Mathlib's
`Finsupp.liftAddHom` and `zmultiplesHom`.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti

namespace SplitTorus

universe u v w w'

variable {k : Type u} {K : Type v} {A : Type w} {σ : Type w'}
variable [CommSemiring k] [CommSemiring K] [CommSemiring A]
variable [Algebra k K] [Algebra K A] [Algebra k A] [IsScalarTower k K A]

/-- The `A`-points of the base change of the rank-`σ` split torus are coordinate families
`σ → Aˣ`.

The source is the convolution group of `K`-algebra maps out of the base-changed Hopf algebra
`K ⊗[k] k[Multiplicative (σ →₀ ℤ)]`; the target is the product group of units of the value
algebra. -/
noncomputable def baseChangePointsMulEquiv :
    WithConv (K ⊗[k] MonoidAlgebra k (Multiplicative (σ →₀ ℤ)) →ₐ[K] A) ≃* (σ → Aˣ) :=
  (DiagonalizableGroup.baseChangePointsMulEquiv (k := k) (K := K) (A := A)
      (G := Multiplicative (σ →₀ ℤ))).trans freeAbelianCharEquiv

/-- The base-changed split-torus points equivalence reads a point by evaluating it on the
base-changed standard coordinate generator indexed by `i`. -/
@[simp]
theorem baseChangePointsMulEquiv_apply_coe
    (f : WithConv (K ⊗[k] MonoidAlgebra k (Multiplicative (σ →₀ ℤ)) →ₐ[K] A))
    (i : σ) :
    (baseChangePointsMulEquiv f i : A) =
      f.ofConv (1 ⊗ₜ[k]
        MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) (1 : k)) := by
  rw [baseChangePointsMulEquiv, MulEquiv.trans_apply, freeAbelianCharEquiv_apply,
    DiagonalizableGroup.baseChangePointsMulEquiv_apply_coe]

/-- The inverse base-changed split-torus points equivalence sends a pure tensor
`s ⊗ single (ofAdd m) r` to the scalar multiple of the monomial in the chosen coordinates
with exponent vector `m`. -/
@[simp]
theorem baseChangePointsMulEquiv_symm_apply_tmul_single (c : σ → Aˣ) (s : K)
    (m : σ →₀ ℤ) (r : k) :
    ((baseChangePointsMulEquiv (k := k) (K := K) (A := A) (σ := σ)).symm c).ofConv
        (s ⊗ₜ[k] MonoidAlgebra.single (Multiplicative.ofAdd m) r) =
      s • (r • ((m.prod fun i n => c i ^ n : Aˣ) : A)) := by
  rw [baseChangePointsMulEquiv, MulEquiv.symm_trans_apply,
    DiagonalizableGroup.baseChangePointsMulEquiv_symm_apply_tmul_single]
  simp only [freeAbelianCharEquiv_symm_apply_ofAdd]

/-- The inverse base-changed split-torus points equivalence takes the standard coordinate
generator indexed by `i` to the chosen coordinate `c i`. -/
theorem baseChangePointsMulEquiv_symm_apply_single_one (c : σ → Aˣ) (i : σ) :
    ((baseChangePointsMulEquiv (k := k) (K := K) (A := A) (σ := σ)).symm c).ofConv
        (1 ⊗ₜ[k] MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) (1 : k)) =
      (c i : A) := by
  rw [baseChangePointsMulEquiv_symm_apply_tmul_single]
  simp

/-- The base-changed rank-`n` split torus has `A`-points `Fin n → Aˣ = (Aˣ)ⁿ`. -/
noncomputable example (n : ℕ) :
    WithConv (K ⊗[k] MonoidAlgebra k (Multiplicative (Fin n →₀ ℤ)) →ₐ[K] A) ≃*
      (Fin n → Aˣ) :=
  baseChangePointsMulEquiv

section Splitting

variable {H B : Type*} [Semiring H] [Bialgebra k H] [CommSemiring B] [Algebra K B] [Algebra k B]
  [IsScalarTower k K B] (e : MonoidAlgebra K (Multiplicative (σ →₀ ℤ)) ≃ₐc[K] K ⊗[k] H)

variable (A) in
/-- A splitting of `G = Spec H` over `K`, that is, an isomorphism `e` of `G_K` with the split torus
`𝔾ₘ^σ`, identifies the points of `G` in a `K`-algebra `A` with the families of units of `A`. -/
noncomputable def pointsMulEquivOfSplitting : WithConv (H →ₐ[k] A) ≃* (σ → Aˣ) :=
  (AlgHom.baseChangePointsMulEquiv (K := K)).trans (e.mapDomainMulEquiv.trans pointsMulEquiv)

/-- The `i`-th coordinate of a point is the value of its `K`-linear extension at the character of
`G_K` that corresponds to the `i`-th standard generator. -/
@[simp]
theorem pointsMulEquivOfSplitting_apply_coe (x : WithConv (H →ₐ[k] A)) (i : σ) :
    (pointsMulEquivOfSplitting A e x i : A) =
      AlgHom.liftEquiv k K H A x.ofConv
        (e (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single i 1)) 1)) := by
  simp [pointsMulEquivOfSplitting]

/-- The point with coordinates `c` takes at `h` the value of the point `c` of the split torus at the
element that corresponds to `1 ⊗ h`. -/
@[simp]
theorem pointsMulEquivOfSplitting_symm_apply_apply (c : σ → Aˣ) (h : H) :
    ((pointsMulEquivOfSplitting A e).symm c).ofConv h =
      ((pointsMulEquiv (R := K)).symm c).ofConv (e.symm (1 ⊗ₜ[k] h)) := by
  simp [pointsMulEquivOfSplitting]

/-- The coordinates of a point are natural in the `K`-algebra. -/
theorem pointsMulEquivOfSplitting_mapValue (φ : A →ₐ[K] B) (x : WithConv (H →ₐ[k] A)) (i : σ) :
    pointsMulEquivOfSplitting B e (AlgHom.mapValue (φ.restrictScalars k) x) i =
      Units.map (φ : A →* B) (pointsMulEquivOfSplitting A e x i) := by
  simp only [pointsMulEquivOfSplitting, MulEquiv.trans_apply,
    ← AlgHom.mapValue_baseChangePointsMulEquiv]
  rw [BialgEquiv.mapDomainMulEquiv_apply, BialgHom.mapDomain_mapValue_apply,
    pointsMulEquiv_mapValue]
  simp

end Splitting

end SplitTorus

end TauCeti
