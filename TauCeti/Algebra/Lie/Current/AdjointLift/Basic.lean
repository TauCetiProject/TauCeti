/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.ExtensionTopology
public import TauCeti.Algebra.Lie.Current.MaurerCartanLift
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Infinitesimal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Cotangent
public import TauCeti.RingTheory.LaurentSeries.Derivative
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

import TauCeti.LinearAlgebra.BilinearForm.BaseChange

/-!
# The affine action of the formal loop group

Let `G` be an affine group over a commutative ring `R` with commutative coordinate Hopf algebra
`H`, whose augmentation cotangent space is finite projective, so that its Lie algebra is
`𝔤 = Module.Dual R (Bialgebra.CotangentSpace R H)`. A loop `g ∈ G(R⸨t⸩)`, a point
`H →ₐ[R] R⸨t⸩`, acts on the formal currents `𝔤⸨t⸩ = R⸨t⸩ ⊗[R] 𝔤` by its adjoint action
(`TauCeti.CurrentAlgebra.loopAdjoint`, the Lie automorphism `Derivation.adjointLieEquiv`): the
currents are the tangent vectors of `G` with values in `R⸨t⸩`
(`Derivation.tangentScalarExtensionLieEquiv`), on which `g` acts by convolution conjugation
(`Derivation.adDerivation`). Its logarithmic derivative `dlog g = (dg/dt) g⁻¹`
(`Derivation.pointRightLogDeriv`) is a current (`TauCeti.CurrentAlgebra.loopLogDeriv`), and the
two satisfy the Maurer–Cartan equation

`d/dt (Ad g u) = Ad g (d/dt u) + ⁅dlog g, Ad g u⁆`

(`TauCeti.CurrentAlgebra.vectorFieldDerivation_one_loopAdjoint`), the case `A = 0` of the gauge
covariance of the adjoint connection (`Derivation.tangentDeriv_adDerivation`). With the
crossed-homomorphism law `dlog (g h) = dlog g + Ad g (dlog h)`
(`TauCeti.CurrentAlgebra.loopLogDeriv_mul`) this makes `(Ad g, dlog g)` a Maurer–Cartan pair
for every form `Φ` on `𝔤` whose `R⸨t⸩`-bilinear extension `g` preserves
(`TauCeti.CurrentAlgebra.isMaurerCartanPair_loopAdjoint`). Such loops form a subgroup
(`TauCeti.CurrentAlgebra.loopFormStabilizer`), and for an invariant symmetric form `Φ` it acts on
the residue central extension `ĝ = 𝔤⸨t⸩ ⊕ R K` by Lie automorphisms

`g · (u + a K) = Ad g u + (a - Res Φ(dlog g, Ad g u)) K`

(`TauCeti.CurrentAlgebra.loopLift`, `TauCeti.CurrentAlgebra.loopLift_ofProd`), a group
homomorphism lying over `Ad g` and fixing `K`. For the level `κ = -Φ` the central correction is
`Res κ(dlog g, Ad g u) = Res κ(g⁻¹ dg, u)`, where `g⁻¹ dg = -dlog (g⁻¹)` is the left logarithmic
derivative (`TauCeti.CurrentAlgebra.residueProductPairing_loopLogDeriv_loopAdjoint`); this is the
affine action of the loop group on the affine Kac–Moody algebra.

The stabilizer condition is a genuine hypothesis: invariance of `Φ` under the Lie algebra does
not give invariance under a disconnected group, and over an arbitrary ring of coefficients
connectedness is not available. For instance the semidirect product of `𝔾ₐ²` with the swap of
its factors has abelian Lie algebra, so every form is invariant, while the swap does not preserve
`Φ(x, y) = x₁ y₁`. For a commutative group the adjoint action is trivial
(`TauCeti.CurrentAlgebra.loopAdjoint_eq_one_of_isCocomm`), every loop preserves every form, and
the lift is the spectral flow `u + a K ↦ u + (a - Res Φ(dlog g, u)) K`
(`TauCeti.CurrentAlgebra.loopLift_ofProd_of_isCocomm`).

The adjoint action of a loop is linear over the Laurent series and `𝔤` is finitely generated, so it
shifts the orders of currents by a bounded amount
(`TauCeti.CurrentAlgebra.exists_forall_loopAdjoint_mem_orderSubmodule`), and both it and the affine
action are continuous (`TauCeti.CurrentAlgebra.continuous_loopLift`).

Nothing here needs `R` to be a field or `Φ` to be nondegenerate.

## Main definitions

* `TauCeti.CurrentAlgebra.loopAdjoint R H`: the adjoint action of `G(R⸨t⸩)` on `𝔤⸨t⸩`, as a group
  homomorphism into the Lie automorphisms.
* `TauCeti.CurrentAlgebra.loopLogDeriv R H g`: the logarithmic derivative of a loop, as a current.
* `TauCeti.CurrentAlgebra.loopFormStabilizer R H Φ`: the loops whose adjoint action preserves the
  `R⸨t⸩`-bilinear extension of `Φ`.
* `TauCeti.CurrentAlgebra.loopLift`: the action of these loops on the residue central extension.

## Main results

* `TauCeti.CurrentAlgebra.vectorFieldDerivation_one_loopAdjoint`: the Maurer–Cartan equation.
* `TauCeti.CurrentAlgebra.isMaurerCartanPair_loopAdjoint`: `(Ad g, dlog g)` is a Maurer–Cartan
  pair for every loop preserving `Φ`.
* `TauCeti.CurrentAlgebra.loopAdjoint_tmul`: the adjoint action through the coaction of the adjoint
  comodule.
* `TauCeti.CurrentAlgebra.loopLift_ofProd`: the formula for the affine action.
* `TauCeti.CurrentAlgebra.exists_forall_loopAdjoint_mem_orderSubmodule`: the order estimate for the
  adjoint action.
* `TauCeti.CurrentAlgebra.continuous_loopLift`: continuity of the affine action.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, pp. 29–30, for the action of the loop group on the affine Kac–Moody algebra.
* V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., Chapter 7, for the affine Kac–Moody
  algebra as a central extension of the loop algebra.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open LieAlgebra LieModule.Cohomology WithConv
open LieAlgebra.ofTwoCocycle (centralElement)

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- `R`-algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable (R H : Type*) [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)
local notation "C" => currentAlgebra R 𝔤
local notation "e" => Derivation.tangentScalarExtensionEquiv (R := R) (A := H) (B := R⸨X⸩)

/-! ### The adjoint action and the logarithmic derivative of a loop -/

/-- **The adjoint action of the formal loop group** `G(R⸨t⸩)` on the formal currents `𝔤⸨t⸩` of
the Lie algebra of `G`: the Lie automorphism `Derivation.adjointLieEquiv` of `R⸨t⸩`-valued points,
with its scalars restricted to `R`. -/
def loopAdjoint : WithConv (H →ₐ[R] R⸨X⸩) →* (C ≃ₗ⁅R⁆ C) where
  toFun g := (Derivation.adjointLieEquiv (CommAlgCat.of R R⸨X⸩) g).restrictScalars R
  map_one' := by
    rw [Derivation.adjointLieEquiv_one, LieEquiv.one_eq_refl, LieEquiv.restrictScalars_refl,
      LieEquiv.one_eq_refl]
  map_mul' g h := by
    rw [Derivation.adjointLieEquiv_mul, LieEquiv.restrictScalars_trans, LieEquiv.mul_eq_trans]

variable {R H}

/-- The coefficients of a current `u ∈ 𝔤⸨t⸩`, as functionals on the cotangent space, are the
coefficients of the values of the corresponding Laurent-valued tangent vector. -/
theorem coeff_algEquivSelf_tangentScalarExtensionEquiv (u : C) (n : ℤ) (h : H) :
    (Bialgebra.CounitAlgebra.algEquivSelf R H R⸨X⸩ (e u h)).coeff n =
      coeff R 𝔤 n u (Bialgebra.cotangentMap R H h) := by
  induction u using TensorProduct.inductionOn with
  | tmul f x =>
    rw [Derivation.algEquivSelf_tangentScalarExtensionEquiv_tmul_apply, coeff_tmul, mul_comm,
      ← Algebra.smul_def, HahnSeries.coeff_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_comm]
  | add u v hu hv =>
    simp only [map_add, add_apply, HahnSeries.coeff_add, LinearMap.add_apply, hu, hv]

/-- The adjoint action of a loop on currents is its adjoint Lie automorphism over `R⸨t⸩`. -/
theorem loopAdjoint_apply (g : WithConv (H →ₐ[R] R⸨X⸩)) (u : C) :
    loopAdjoint R H g u = Derivation.adjointLieEquiv (CommAlgCat.of R R⸨X⸩) g u :=
  LieEquiv.restrictScalars_apply _ u

/-- `Derivation.tangentScalarExtensionEquiv` intertwines the adjoint actions of a loop. -/
@[simp]
theorem tangentScalarExtensionEquiv_loopAdjoint (g : WithConv (H →ₐ[R] R⸨X⸩)) (u : C) :
    e (loopAdjoint R H g u) =
      Derivation.adDerivation R⸨X⸩ ((Bialgebra.CounitAlgebra.pointsMulEquiv R H R⸨X⸩).symm g)
        (e u) := by
  rw [loopAdjoint_apply, Derivation.adjointLieEquiv_apply]
  exact (Derivation.tangentScalarExtensionEquiv_adjointActionHom (CommAlgCat.of R R⸨X⸩) g u).trans
    (by rw [Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm])

/-- The adjoint action of a loop is linear over the Laurent series. -/
theorem loopAdjoint_smul (g : WithConv (H →ₐ[R] R⸨X⸩)) (f : R⸨X⸩) (u : C) :
    loopAdjoint R H g (f • u) = f • loopAdjoint R H g u := by
  rw [loopAdjoint_apply, loopAdjoint_apply, map_smul]

/-- The adjoint action of a loop `g` on a pure tensor is the value at `g` of the coaction of the
adjoint comodule: if `x ↦ ∑ xⱼ ⊗ hⱼ`, then `Ad g (f ⊗ x) = ∑ f g(hⱼ) ⊗ xⱼ`. -/
theorem loopAdjoint_tmul (g : WithConv (H →ₐ[R] R⸨X⸩)) (f : R⸨X⸩) (x : 𝔤) :
    loopAdjoint R H g (f ⊗ₜ x) = f • Comodule.pointCochain 𝔤 g.ofConv
      ((Derivation.adjointComodule (R := R) (H := H)).coact x) := by
  let := Derivation.adjointComodule (R := R) (H := H)
  rw [loopAdjoint_apply, Derivation.adjointLieEquiv_apply,
    ← Derivation.adjointComodule_endOfPoint_eq_adjointActionHom, Comodule.endOfPoint_tmul,
    ← Comodule.pointCochain_apply]

/-- The identity loop acts trivially on currents. -/
theorem loopAdjoint_one_apply (u : C) : loopAdjoint R H 1 u = u := by
  rw [map_one, LieEquiv.one_eq_refl, LieEquiv.refl_apply]

/-- The adjoint action of a product of loops is the composite of the adjoint actions. -/
theorem loopAdjoint_mul_apply (g h : WithConv (H →ₐ[R] R⸨X⸩)) (u : C) :
    loopAdjoint R H (g * h) u = loopAdjoint R H g (loopAdjoint R H h u) := by
  rw [map_mul, mul_apply_eq_comp]

/-- The inverse loop undoes the adjoint action of a loop. -/
theorem loopAdjoint_inv_apply_loopAdjoint (g : WithConv (H →ₐ[R] R⸨X⸩)) (u : C) :
    loopAdjoint R H g⁻¹ (loopAdjoint R H g u) = u := by
  rw [← loopAdjoint_mul_apply, inv_mul_cancel, loopAdjoint_one_apply]

/-- A loop undoes the adjoint action of its inverse. -/
theorem loopAdjoint_loopAdjoint_inv_apply (g : WithConv (H →ₐ[R] R⸨X⸩)) (u : C) :
    loopAdjoint R H g (loopAdjoint R H g⁻¹ u) = u := by
  rw [← loopAdjoint_mul_apply, mul_inv_cancel, loopAdjoint_one_apply]

/-- **The adjoint action of a loop shifts orders by a bounded amount**: for one integer `M`, it
carries the currents of order at least `N` to currents of order at least `M + N`, for every `N`. -/
theorem exists_forall_loopAdjoint_mem_orderSubmodule (g : WithConv (H →ₐ[R] R⸨X⸩)) :
    ∃ M : ℤ, ∀ N : ℤ, ∀ u ∈ orderSubmodule R 𝔤 N,
      loopAdjoint R H g u ∈ orderSubmodule R 𝔤 (M + N) := by
  -- The adjoint action is the underlying map of `Derivation.adjointLieEquiv`, which is linear over
  -- the Laurent series.
  obtain ⟨M, hM⟩ := exists_forall_map_mem_orderSubmodule
    (Derivation.adjointLieEquiv (CommAlgCat.of R R⸨X⸩) g).toLinearEquiv.toLinearMap
  refine ⟨M, fun N u hu ↦ ?_⟩
  rw [loopAdjoint_apply]
  exact hM N u hu

/-- The adjoint action of a loop is continuous for the order topology of the currents. -/
theorem continuous_loopAdjoint (g : WithConv (H →ₐ[R] R⸨X⸩)) : Continuous (loopAdjoint R H g) :=
  -- As above, the adjoint action is linear over the Laurent series.
  (continuous_linearMap
    (Derivation.adjointLieEquiv (CommAlgCat.of R R⸨X⸩) g).toLinearEquiv.toLinearMap).congr
      fun u ↦ (loopAdjoint_apply g u).symm

/-- For a commutative group the adjoint action is trivial. -/
theorem loopAdjoint_eq_one_of_isCocomm [Coalgebra.IsCocomm R H] (g : WithConv (H →ₐ[R] R⸨X⸩)) :
    loopAdjoint R H g = 1 :=
  LieEquiv.ext fun u ↦ (e).injective <| by
    rw [tangentScalarExtensionEquiv_loopAdjoint, Derivation.adDerivation_eq_self_of_isCocomm,
      LieEquiv.one_eq_refl, LieEquiv.refl_apply]

variable (R H) in
/-- **The logarithmic derivative of a loop** `dlog g = (dg/dt) g⁻¹`, the right logarithmic
derivative `Derivation.pointRightLogDeriv` along `d/dt`, as a current. -/
def loopLogDeriv (g : WithConv (H →ₐ[R] R⸨X⸩)) : C :=
  (e).symm ((relativeLaurentSeriesDerivation R R).pointRightLogDeriv g)

/-- The logarithmic derivative of a loop is the right logarithmic derivative along `d/dt`, read on
the currents. -/
@[simp]
theorem tangentScalarExtensionEquiv_loopLogDeriv (g : WithConv (H →ₐ[R] R⸨X⸩)) :
    e (loopLogDeriv R H g) = (relativeLaurentSeriesDerivation R R).pointRightLogDeriv g :=
  LinearEquiv.apply_symm_apply _ _

/-- The identity loop has zero logarithmic derivative. -/
@[simp]
theorem loopLogDeriv_one : loopLogDeriv R H 1 = 0 := by
  rw [loopLogDeriv, Derivation.pointRightLogDeriv_one, map_zero]

/-- **The logarithmic derivative is a crossed homomorphism** for the adjoint action:
`dlog (g h) = dlog g + Ad g (dlog h)`. -/
theorem loopLogDeriv_mul (g h : WithConv (H →ₐ[R] R⸨X⸩)) :
    loopLogDeriv R H (g * h) = loopLogDeriv R H g + loopAdjoint R H g (loopLogDeriv R H h) := by
  apply (e).injective
  rw [map_add, tangentScalarExtensionEquiv_loopAdjoint, tangentScalarExtensionEquiv_loopLogDeriv,
    tangentScalarExtensionEquiv_loopLogDeriv, tangentScalarExtensionEquiv_loopLogDeriv,
    Derivation.pointRightLogDeriv_mul]

/-- The logarithmic derivative of an inverse: `dlog g⁻¹ = -Ad g⁻¹ (dlog g)`. -/
theorem loopLogDeriv_inv (g : WithConv (H →ₐ[R] R⸨X⸩)) :
    loopLogDeriv R H g⁻¹ = -loopAdjoint R H g⁻¹ (loopLogDeriv R H g) := by
  apply (e).injective
  rw [map_neg, tangentScalarExtensionEquiv_loopAdjoint, tangentScalarExtensionEquiv_loopLogDeriv,
    tangentScalarExtensionEquiv_loopLogDeriv, Derivation.pointRightLogDeriv_inv]

/-! ### The Maurer–Cartan equation -/

/-- The derivative `d/dt` of currents is the derivative of Laurent-valued tangent vectors. -/
@[simp]
theorem tangentScalarExtensionEquiv_vectorFieldDerivation_one (u : C) :
    e (vectorFieldDerivation R 𝔤 1 u) =
      (relativeLaurentSeriesDerivation R R).tangentDeriv (e u) := by
  rw [← Derivation.tangentScalarExtensionEquiv_ofDerivation]
  congr 1
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul f x =>
    rw [vectorFieldDerivation_tmul, one_mul, Lie.Derivation.ofDerivation_apply,
      LinearMap.rTensor_tmul, Derivation.coeFn_coe, relativeLaurentSeriesDerivation_apply]

/-- **The Maurer–Cartan equation** for the adjoint action of a loop on currents:
`d/dt (Ad g u) = Ad g (d/dt u) + ⁅dlog g, Ad g u⁆`. -/
theorem vectorFieldDerivation_one_loopAdjoint (g : WithConv (H →ₐ[R] R⸨X⸩)) (u : C) :
    vectorFieldDerivation R 𝔤 1 (loopAdjoint R H g u) =
      loopAdjoint R H g (vectorFieldDerivation R 𝔤 1 u) +
        ⁅loopLogDeriv R H g, loopAdjoint R H g u⁆ := by
  apply (e).injective
  rw [tangentScalarExtensionEquiv_vectorFieldDerivation_one, map_add,
    Derivation.tangentScalarExtensionEquiv_bracket,
    tangentScalarExtensionEquiv_loopAdjoint, tangentScalarExtensionEquiv_loopAdjoint,
    tangentScalarExtensionEquiv_loopLogDeriv,
    tangentScalarExtensionEquiv_vectorFieldDerivation_one, Derivation.tangentDeriv_adDerivation]

/-! ### Loops preserving a form -/

variable (R H) in
/-- The loops `g ∈ G(R⸨t⸩)` whose adjoint action preserves the `R⸨t⸩`-bilinear extension of a
bilinear form `Φ` on `𝔤`. -/
def loopFormStabilizer (Φ : LinearMap.BilinForm R 𝔤) : Subgroup (WithConv (H →ₐ[R] R⸨X⸩)) where
  carrier := {g | (LinearMap.BilinForm.baseChange R⸨X⸩ Φ).IsOrthogonal (loopAdjoint R H g)}
  one_mem' u v := by rw [loopAdjoint_one_apply, loopAdjoint_one_apply]
  mul_mem' {g h} hg hh u v := by
    rw [loopAdjoint_mul_apply, loopAdjoint_mul_apply]
    exact (hg _ _).trans (hh u v)
  inv_mem' {g} hg u v := by
    have h := hg (loopAdjoint R H g⁻¹ u) (loopAdjoint R H g⁻¹ v)
    rwa [loopAdjoint_loopAdjoint_inv_apply, loopAdjoint_loopAdjoint_inv_apply, eq_comm] at h

-- The local notation `𝔤` does not elaborate in a `variable` binder, so the type is spelled out.
variable {Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}

/-- Membership in `TauCeti.CurrentAlgebra.loopFormStabilizer`. -/
@[simp]
theorem mem_loopFormStabilizer_iff {g : WithConv (H →ₐ[R] R⸨X⸩)} :
    g ∈ loopFormStabilizer R H Φ ↔
      (LinearMap.BilinForm.baseChange R⸨X⸩ Φ).IsOrthogonal (loopAdjoint R H g) :=
  Iff.rfl

/-- A loop preserving `Φ` preserves every multiple of `Φ`. -/
theorem loopFormStabilizer_le_of_eq_smul {Ψ : LinearMap.BilinForm R 𝔤} {k : R}
    (h : Ψ = k • Φ) :
    loopFormStabilizer R H Φ ≤ loopFormStabilizer R H Ψ := by
  intro g hg
  rw [mem_loopFormStabilizer_iff] at hg ⊢
  intro u v
  simp only [h, LinearMap.BilinForm.baseChange_smul, LinearMap.smul_apply, hg u v]

/-- For a commutative group every loop preserves every form. -/
@[simp]
theorem loopFormStabilizer_eq_top_of_isCocomm [Coalgebra.IsCocomm R H] :
    loopFormStabilizer R H Φ = ⊤ :=
  (Subgroup.eq_top_iff' _).2 fun g u v ↦ by
    rw [loopAdjoint_eq_one_of_isCocomm, LieEquiv.one_eq_refl, LieEquiv.refl_apply,
      LieEquiv.refl_apply]

/-- A loop preserving `Φ` preserves the residue product pairing. -/
theorem residueProductPairing_loopAdjoint {g : WithConv (H →ₐ[R] R⸨X⸩)}
    (hg : g ∈ loopFormStabilizer R H Φ) (u v : C) :
    residueProductPairing R 𝔤 Φ (loopAdjoint R H g u) (loopAdjoint R H g v) =
      residueProductPairing R 𝔤 Φ u v := by
  rw [residueProductPairing_apply_eq_coeff_baseChange,
    residueProductPairing_apply_eq_coeff_baseChange, mem_loopFormStabilizer_iff.1 hg u v]

/-- **Loops are Maurer–Cartan pairs.** The adjoint action of a loop preserving `Φ` and its
logarithmic derivative form a Maurer–Cartan pair for `Φ`. -/
theorem isMaurerCartanPair_loopAdjoint {g : WithConv (H →ₐ[R] R⸨X⸩)}
    (hg : g ∈ loopFormStabilizer R H Φ) :
    IsMaurerCartanPair Φ (loopAdjoint R H g) (loopLogDeriv R H g) where
  residueProductPairing_map_map := residueProductPairing_loopAdjoint hg
  vectorFieldDerivation_one_apply := vectorFieldDerivation_one_loopAdjoint g

/-- The central correction in terms of the left logarithmic derivative `g⁻¹ dg = -dlog (g⁻¹)`:
`Res Φ(dlog g, Ad g u) = Res Φ(g⁻¹ dg, u)`. -/
theorem residueProductPairing_loopLogDeriv_loopAdjoint {g : WithConv (H →ₐ[R] R⸨X⸩)}
    (hg : g ∈ loopFormStabilizer R H Φ) (u : C) :
    residueProductPairing R 𝔤 Φ (loopLogDeriv R H g) (loopAdjoint R H g u) =
      residueProductPairing R 𝔤 Φ (-loopLogDeriv R H g⁻¹) u := by
  rw [loopLogDeriv_inv, neg_neg, ← residueProductPairing_loopAdjoint (inv_mem hg),
    loopAdjoint_inv_apply_loopAdjoint]

/-! ### The affine action on the residue central extension -/

variable (hΦ : Φ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R H))) (hΦs : Φ.IsSymm)

local notation "EΦ" => LieAlgebra.ofTwoCocycle (twoCocycleOfBilinear R 𝔤 Φ hΦ hΦs)

/-- **The affine action of the loop group.** A loop `g` preserving an invariant symmetric form
`Φ` acts on the residue central extension `ĝ = 𝔤⸨t⸩ ⊕ R K` by the Lie automorphism
`u + a K ↦ Ad g u + (a - Res Φ(dlog g, Ad g u)) K`, the lift of the Maurer–Cartan pair
`(Ad g, dlog g)`. -/
def loopLift : loopFormStabilizer R H Φ →* (EΦ ≃ₗ⁅R⁆ EΦ) where
  toFun g := maurerCartanLiftEquiv hΦ hΦs (isMaurerCartanPair_loopAdjoint g.property)
  map_one' := (maurerCartanLiftEquiv_congr hΦ hΦs _ IsMaurerCartanPair.one (map_one _)
    loopLogDeriv_one).trans (maurerCartanLiftEquiv_one hΦ hΦs)
  map_mul' g h := (maurerCartanLiftEquiv_congr hΦ hΦs _
    ((isMaurerCartanPair_loopAdjoint g.property).mul (isMaurerCartanPair_loopAdjoint h.property))
    (map_mul _ _ _) (loopLogDeriv_mul _ _)).trans (maurerCartanLiftEquiv_mul hΦ hΦs _ _)

/-- The affine action of a loop is the lift of its Maurer–Cartan pair. -/
theorem loopLift_apply (g : loopFormStabilizer R H Φ) :
    loopLift hΦ hΦs g = maurerCartanLiftEquiv hΦ hΦs (isMaurerCartanPair_loopAdjoint g.property) :=
  (rfl)

/-- **The affine action in product coordinates**:
`g · (u + a K) = Ad g u + (a - Res Φ(dlog g, Ad g u)) K`. -/
@[simp]
theorem loopLift_ofProd (g : loopFormStabilizer R H Φ) (u : C) (a : TrivialLieModule R C R) :
    loopLift hΦ hΦs g (ofProd _ (u, a)) =
      ofProd _ (loopAdjoint R H g u, a + (TrivialLieModule.equiv R C R).symm
        (-residueProductPairing R 𝔤 Φ (loopLogDeriv R H g) (loopAdjoint R H g u))) := by
  rw [loopLift_apply, maurerCartanLiftEquiv_ofProd]

/-- The affine action of a loop lies over its adjoint action on currents. -/
theorem proj_loopLift (g : loopFormStabilizer R H Φ) (v : EΦ) :
    ofTwoCocycle.proj _ (loopLift hΦ hΦs g v) = loopAdjoint R H g (ofTwoCocycle.proj _ v) :=
  proj_maurerCartanLiftEquiv ..

/-- The affine action of a loop fixes the central element `K`. -/
@[simp]
theorem loopLift_centralElement (g : loopFormStabilizer R H Φ) :
    loopLift hΦ hΦs g (centralElement _) = centralElement _ :=
  maurerCartanLiftEquiv_centralElement ..

/-- The affine action of a loop on the residue central extension is continuous. -/
theorem continuous_loopLift (g : loopFormStabilizer R H Φ) : Continuous (loopLift hΦ hΦs g) := by
  have hu : Continuous fun v : EΦ ↦ loopAdjoint R H g ((ofProd _).symm v).1 :=
    (continuous_loopAdjoint _).comp (ofTwoCocycle.continuous_ofProd_symm_fst _)
  simp only [ofTwoCocycle.continuous_iff, loopLift_apply, ofProd_symm_maurerCartanLiftEquiv]
  exact ⟨hu, (ofTwoCocycle.isLocallyConstant_snd _).add <|
    ((isLocallyConstant_residueProductPairing R 𝔤 Φ _).comp_continuous hu).comp
      fun r ↦ (TrivialLieModule.equiv R C R).symm (-r)⟩

/-- **Spectral flow.** For a commutative group the affine action of a loop fixes the currents up
to the central shift `u + a K ↦ u + (a - Res Φ(dlog g, u)) K`. -/
theorem loopLift_ofProd_of_isCocomm [Coalgebra.IsCocomm R H] (g : loopFormStabilizer R H Φ)
    (u : C) (a : TrivialLieModule R C R) :
    loopLift hΦ hΦs g (ofProd _ (u, a)) =
      ofProd _ (u, a + (TrivialLieModule.equiv R C R).symm
        (-residueProductPairing R 𝔤 Φ (loopLogDeriv R H g) u)) := by
  simp [loopAdjoint_eq_one_of_isCocomm, LieEquiv.one_eq_refl]

end TauCeti.CurrentAlgebra
