/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.ExtensionTopology
public import TauCeti.Algebra.Lie.Current.MaurerCartanAction
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.ScalarExtension
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.FormStabilizer
public import TauCeti.Algebra.Lie.RestrictScalars
public import TauCeti.RingTheory.LaurentSeries.Derivative
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# The affine action of the formal loop group

Let `G` be an affine group over a commutative ring `R` with commutative coordinate Hopf algebra
`H`, whose augmentation cotangent space is finite projective, so that its Lie algebra is
`𝔤 = Module.Dual R (Bialgebra.CotangentSpace R H)`. A loop `g ∈ G(R⸨t⸩)`, a point
`H →ₐ[R] R⸨t⸩`, acts on the formal currents `𝔤⸨t⸩ = R⸨t⸩ ⊗[R] 𝔤` by its adjoint action
(`TauCeti.CurrentAlgebra.loopAdjoint`, from `Derivation.adjointLieAut`): the
currents are the tangent vectors of `G` with values in `R⸨t⸩`
(`Derivation.tangentScalarExtensionLieEquiv`), on which `g` acts by convolution conjugation
(`Derivation.adDerivation`). Its logarithmic derivative `dlog g = (dg/dt) g⁻¹`
(`Derivation.scalarExtensionLogDeriv`) is a current (`TauCeti.CurrentAlgebra.loopLogDeriv`), and the
two satisfy the Maurer–Cartan equation

`d/dt (Ad g u) = Ad g (d/dt u) + ⁅dlog g, Ad g u⁆`

(`TauCeti.CurrentAlgebra.vectorFieldDerivation_one_loopAdjoint`), the case `A = 0` of the gauge
covariance of the adjoint connection (`Derivation.rTensor_derivation_adjointLieAut`). With the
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
* `TauCeti.CurrentAlgebra.loopMaurerCartanAction`: the adjoint action and the logarithmic derivative
  of these loops, as a Maurer–Cartan action.
* `TauCeti.CurrentAlgebra.loopLift`: the action of these loops on the residue central extension.

## Main results

* `TauCeti.CurrentAlgebra.vectorFieldDerivation_one_loopAdjoint`: the Maurer–Cartan equation.
* `TauCeti.CurrentAlgebra.isMaurerCartanPair_loopAdjoint`: `(Ad g, dlog g)` is a Maurer–Cartan
  pair for every loop preserving `Φ`.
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
the Lie algebra of `G`: the adjoint action `Derivation.adjointLieAut` of `R⸨t⸩`-valued points,
with its scalars restricted to `R`. -/
def loopAdjoint : WithConv (H →ₐ[R] R⸨X⸩) →* (C ≃ₗ⁅R⁆ C) :=
  (LieEquiv.restrictScalarsHom R R⸨X⸩ C).comp (Derivation.adjointLieAut R H R⸨X⸩)

variable {R H}

/-- The adjoint action of a loop on currents is its adjoint Lie automorphism over `R⸨t⸩`. -/
theorem loopAdjoint_apply (g : WithConv (H →ₐ[R] R⸨X⸩)) (u : C) :
    loopAdjoint R H g u = Derivation.adjointLieAut R H R⸨X⸩ g u := by
  rw [loopAdjoint, MonoidHom.comp_apply, LieEquiv.restrictScalarsHom_apply,
    LieEquiv.restrictScalars_apply]

/-- `Derivation.tangentScalarExtensionEquiv` intertwines the adjoint actions of a loop. -/
@[simp]
theorem tangentScalarExtensionEquiv_loopAdjoint (g : WithConv (H →ₐ[R] R⸨X⸩)) (u : C) :
    e (loopAdjoint R H g u) =
      Derivation.adDerivation R⸨X⸩ ((Bialgebra.CounitAlgebra.pointsMulEquiv R H R⸨X⸩).symm g)
        (e u) := by
  rw [loopAdjoint_apply, Derivation.tangentScalarExtensionEquiv_adjointLieAut]

/-- The adjoint action of a loop is linear over the Laurent series. -/
theorem loopAdjoint_smul (g : WithConv (H →ₐ[R] R⸨X⸩)) (f : R⸨X⸩) (u : C) :
    loopAdjoint R H g (f • u) = f • loopAdjoint R H g u := by
  rw [loopAdjoint_apply, loopAdjoint_apply, map_smul]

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
  simp only [loopAdjoint_apply]
  exact exists_forall_map_mem_orderSubmodule
    (Derivation.adjointLieAut R H R⸨X⸩ g).toLinearEquiv.toLinearMap

/-- The adjoint action of a loop is continuous for the order topology of the currents. -/
theorem continuous_loopAdjoint (g : WithConv (H →ₐ[R] R⸨X⸩)) : Continuous (loopAdjoint R H g) :=
  (continuous_linearMap (Derivation.adjointLieAut R H R⸨X⸩ g).toLinearEquiv.toLinearMap).congr
    fun u ↦ (loopAdjoint_apply g u).symm

/-- For a commutative group the adjoint action is trivial. -/
theorem loopAdjoint_eq_one_of_isCocomm [Coalgebra.IsCocomm R H] (g : WithConv (H →ₐ[R] R⸨X⸩)) :
    loopAdjoint R H g = 1 :=
  LieEquiv.ext fun u ↦ by
    rw [loopAdjoint_apply, Derivation.adjointLieAut_eq_one_of_isCocomm, one_apply_eq_self,
      one_apply_eq_self]

variable (R H) in
/-- **The logarithmic derivative of a loop** `dlog g = (dg/dt) g⁻¹`, the right logarithmic
derivative `Derivation.scalarExtensionLogDeriv` along `d/dt`, as a current. -/
def loopLogDeriv (g : WithConv (H →ₐ[R] R⸨X⸩)) : C :=
  (relativeLaurentSeriesDerivation R R).scalarExtensionLogDeriv g

/-- The logarithmic derivative of a loop is `Derivation.scalarExtensionLogDeriv` along `d/dt`. -/
theorem loopLogDeriv_def (g : WithConv (H →ₐ[R] R⸨X⸩)) :
    loopLogDeriv R H g = (relativeLaurentSeriesDerivation R R).scalarExtensionLogDeriv g :=
  (rfl)

/-- The logarithmic derivative of a loop is the right logarithmic derivative along `d/dt`, read on
the currents. -/
@[simp]
theorem tangentScalarExtensionEquiv_loopLogDeriv (g : WithConv (H →ₐ[R] R⸨X⸩)) :
    e (loopLogDeriv R H g) = (relativeLaurentSeriesDerivation R R).pointRightLogDeriv g :=
  Derivation.tangentScalarExtensionEquiv_scalarExtensionLogDeriv _ g

/-- The identity loop has zero logarithmic derivative. -/
@[simp]
theorem loopLogDeriv_one : loopLogDeriv R H 1 = 0 := by
  rw [loopLogDeriv_def, Derivation.scalarExtensionLogDeriv_one]

/-- **The logarithmic derivative is a crossed homomorphism** for the adjoint action:
`dlog (g h) = dlog g + Ad g (dlog h)`. -/
theorem loopLogDeriv_mul (g h : WithConv (H →ₐ[R] R⸨X⸩)) :
    loopLogDeriv R H (g * h) = loopLogDeriv R H g + loopAdjoint R H g (loopLogDeriv R H h) := by
  simp only [loopLogDeriv_def, loopAdjoint_apply, Derivation.scalarExtensionLogDeriv_mul]

/-- The logarithmic derivative of an inverse: `dlog g⁻¹ = -Ad g⁻¹ (dlog g)`. -/
theorem loopLogDeriv_inv (g : WithConv (H →ₐ[R] R⸨X⸩)) :
    loopLogDeriv R H g⁻¹ = -loopAdjoint R H g⁻¹ (loopLogDeriv R H g) := by
  simp only [loopLogDeriv_def, loopAdjoint_apply, Derivation.scalarExtensionLogDeriv_inv]

/-! ### The Maurer–Cartan equation -/

/-- The derivative `d/dt` of currents is the derivative of Laurent-valued tangent vectors. -/
@[simp]
theorem tangentScalarExtensionEquiv_vectorFieldDerivation_one (u : C) :
    e (vectorFieldDerivation R 𝔤 1 u) =
      (relativeLaurentSeriesDerivation R R).tangentDeriv (e u) := by
  rw [vectorFieldDerivation_one_apply, ← Lie.Derivation.ofDerivation_apply,
    Derivation.tangentScalarExtensionEquiv_ofDerivation]

/-- **The Maurer–Cartan equation** for the adjoint action of a loop on currents:
`d/dt (Ad g u) = Ad g (d/dt u) + ⁅dlog g, Ad g u⁆`. -/
theorem vectorFieldDerivation_one_loopAdjoint (g : WithConv (H →ₐ[R] R⸨X⸩)) (u : C) :
    vectorFieldDerivation R 𝔤 1 (loopAdjoint R H g u) =
      loopAdjoint R H g (vectorFieldDerivation R 𝔤 1 u) +
        ⁅loopLogDeriv R H g, loopAdjoint R H g u⁆ := by
  simp only [vectorFieldDerivation_one_apply, loopAdjoint_apply, loopLogDeriv_def,
    Derivation.rTensor_derivation_adjointLieAut]

/-! ### Loops preserving a form -/

variable (R H) in
/-- The loops `g ∈ G(R⸨t⸩)` whose adjoint action preserves the `R⸨t⸩`-bilinear extension of a
bilinear form `Φ` on `𝔤`. -/
def loopFormStabilizer (Φ : LinearMap.BilinForm R 𝔤) : Subgroup (WithConv (H →ₐ[R] R⸨X⸩)) :=
  Derivation.adjointFormStabilizer R⸨X⸩ Φ

variable (R H) in
/-- The loops preserving `Φ` are the `R⸨t⸩`-valued points preserving `Φ`. -/
theorem loopFormStabilizer_def (Φ : LinearMap.BilinForm R 𝔤) :
    loopFormStabilizer R H Φ = Derivation.adjointFormStabilizer R⸨X⸩ Φ :=
  (rfl)

-- The local notation `𝔤` does not elaborate in a `variable` binder, so the type is spelled out.
variable {Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}

/-- Membership in `TauCeti.CurrentAlgebra.loopFormStabilizer`. -/
@[simp]
theorem mem_loopFormStabilizer_iff {g : WithConv (H →ₐ[R] R⸨X⸩)} :
    g ∈ loopFormStabilizer R H Φ ↔
      (LinearMap.BilinForm.baseChange R⸨X⸩ Φ).IsOrthogonal (loopAdjoint R H g) := by
  simp only [loopFormStabilizer_def, Derivation.mem_adjointFormStabilizer_iff,
    LinearMap.IsOrthogonal, loopAdjoint_apply]

/-- A loop preserving `Φ` preserves every multiple of `Φ`. -/
theorem loopFormStabilizer_le_of_eq_smul {Ψ : LinearMap.BilinForm R 𝔤} {k : R}
    (h : Ψ = k • Φ) :
    loopFormStabilizer R H Φ ≤ loopFormStabilizer R H Ψ :=
  Derivation.adjointFormStabilizer_le_of_eq_smul h

/-- For a commutative group every loop preserves every form. -/
@[simp]
theorem loopFormStabilizer_eq_top_of_isCocomm [Coalgebra.IsCocomm R H] :
    loopFormStabilizer R H Φ = ⊤ :=
  Derivation.adjointFormStabilizer_eq_top_of_isCocomm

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

variable (R H Φ) in
/-- The loops preserving `Φ` act on the currents by the Maurer–Cartan action `(Ad, dlog)`. -/
def loopMaurerCartanAction : MaurerCartanAction (loopFormStabilizer R H Φ) Φ where
  toMonoidHom := (loopAdjoint R H).comp (loopFormStabilizer R H Φ).subtype
  logDeriv g := loopLogDeriv R H g
  logDeriv_mul g h := loopLogDeriv_mul (g : WithConv (H →ₐ[R] R⸨X⸩)) h
  isMaurerCartanPair g := isMaurerCartanPair_loopAdjoint g.property
  exists_forall_mem_orderSubmodule g :=
    exists_forall_loopAdjoint_mem_orderSubmodule (g : WithConv (H →ₐ[R] R⸨X⸩))

/-- The Maurer–Cartan action of a loop on the currents is its adjoint action. -/
@[simp]
theorem loopMaurerCartanAction_toMonoidHom_apply (g : loopFormStabilizer R H Φ) :
    (loopMaurerCartanAction R H Φ).toMonoidHom g = loopAdjoint R H g :=
  (rfl)

/-- The crossed homomorphism of the Maurer–Cartan action of loops is the logarithmic derivative. -/
@[simp]
theorem loopMaurerCartanAction_logDeriv (g : loopFormStabilizer R H Φ) :
    (loopMaurerCartanAction R H Φ).logDeriv g = loopLogDeriv R H g :=
  (rfl)

/-- **The affine action of the loop group.** A loop `g` preserving an invariant symmetric form
`Φ` acts on the residue central extension `ĝ = 𝔤⸨t⸩ ⊕ R K` by the Lie automorphism
`u + a K ↦ Ad g u + (a - Res Φ(dlog g, Ad g u)) K`, the lift of the Maurer–Cartan pair
`(Ad g, dlog g)`. -/
def loopLift : loopFormStabilizer R H Φ →* (EΦ ≃ₗ⁅R⁆ EΦ) :=
  (loopMaurerCartanAction R H Φ).lift hΦ hΦs

/-- The lift of the Maurer–Cartan action of loops is the affine action. -/
@[simp]
theorem lift_loopMaurerCartanAction :
    (loopMaurerCartanAction R H Φ).lift hΦ hΦs = loopLift hΦ hΦs :=
  (rfl)

/-- The affine action of a loop is the lift of its Maurer–Cartan pair. -/
theorem loopLift_apply (g : loopFormStabilizer R H Φ) :
    loopLift hΦ hΦs g = maurerCartanLiftEquiv hΦ hΦs (isMaurerCartanPair_loopAdjoint g.property) :=
  (loopMaurerCartanAction R H Φ).lift_apply hΦ hΦs g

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
    ofTwoCocycle.proj _ (loopLift hΦ hΦs g v) = loopAdjoint R H g (ofTwoCocycle.proj _ v) := by
  rw [loopLift_apply, proj_maurerCartanLiftEquiv]

/-- The affine action of a loop fixes the central element `K`. -/
@[simp]
theorem loopLift_centralElement (g : loopFormStabilizer R H Φ) :
    loopLift hΦ hΦs g (centralElement _) = centralElement _ :=
  (loopMaurerCartanAction R H Φ).lift_centralElement hΦ hΦs g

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
