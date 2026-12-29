/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Family.Action
public import TauCeti.Algebra.Module.ZLattice.Family.Fiber
public import TauCeti.Analysis.Complex.SiegelPeriodMatrix
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Manifold
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Topology
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# The Siegel universal family

Over the Siegel upper half space `H_g` (`TauCeti.SiegelUpperHalfSpace`), the period map
`Π_Ω(a, b) = Ω a + b` (`TauCeti.siegelPeriod`) embeds `ℤ^{2g} = ℤ^g × ℤ^g` as a full lattice
`ℤ^g + Ω ℤ^g` in `ℂ^g`, depending holomorphically on `Ω`. The **Siegel family**
`TauCeti.SiegelFamily g` is the corresponding family of complex tori
`(H_g × ℂ^g)/ℤ^{2g} → H_g`, the orbit space of the period translation action
`l +ᵥ (Ω, z) = (Ω, z + Π_Ω l)` (`TauCeti.periodAddAction`). Its fibre over `Ω` is the complex torus
`X_Ω = ℂ^g/(ℤ^g + Ω ℤ^g)` (`TauCeti.SiegelFamily.fiberHomeomorph`).

The integral symplectic group `Sp_{2g}(ℤ)` acts on it: `M = [[A, B], [C, D]]` sends the class of
`(Ω, z)` to the class of `(M · Ω, (C Ω + D)⁻ᵀ z)`, where `M · Ω = (A Ω + B)(C Ω + D)⁻¹`. The fibre
maps `R_M(Ω) = (C Ω + D)⁻ᵀ` (`TauCeti.siegelFiberMap`) form a cocycle over the action on `H_g`
(`TauCeti.siegelFiberCocycle_mul`), and the periods are equivariant for the lattice
representation `ρ(M) = M⁻ᵀ` (`TauCeti.siegelLatticeRepresentation`):
`Π_{M · Ω}(M⁻ᵀ v) = R_M(Ω) Π_Ω(v)` (`TauCeti.siegelPeriod_smul`). These are exactly the inputs of
the linear constructor `TauCeti.torusFamilyLinearMulAction`, which gives the action
`TauCeti.SiegelFamily.symplecticAction`. On fibres, `M` acts by the additive map
`X_Ω → X_{M · Ω}`, `[z] ↦ [(C Ω + D)⁻ᵀ z]` (`TauCeti.SiegelFamily.fiberMap`).

## Main definitions

* `TauCeti.siegelPeriod`: the period map `Π_Ω : ℤ^{2g} → ℂ^g`, `(a, b) ↦ Ω a + b`.
* `TauCeti.siegelLatticeRepresentation`: the representation `M ↦ M⁻ᵀ` of `Sp_{2g}(ℤ)` on `ℤ^{2g}`.
* `TauCeti.siegelFiberCocycle`: the fibre maps `z ↦ (C Ω + D)⁻ᵀ z`.
* `TauCeti.SiegelFamily`: the family of complex tori `(H_g × ℂ^g)/ℤ^{2g}`.
* `TauCeti.SiegelFamily.fiber`: the complex torus `ℂ^g/(ℤ^g + Ω ℤ^g)`.
* `TauCeti.SiegelFamily.symplecticAction`: the action of `Sp_{2g}(ℤ)` on the family.
* `TauCeti.SiegelFamily.fiberMap`: the additive map `X_Ω → X_{M · Ω}`, `[z] ↦ [(C Ω + D)⁻ᵀ z]`.

## Main results

* `TauCeti.injective_siegelPeriod` and the `DiscreteTopology` and `IsZLattice` instances: each
  period map embeds `ℤ^{2g}` as a full lattice of `ℂ^g`.
* `TauCeti.contMDiff_siegelPeriod`: the periods depend holomorphically on `Ω`.
* The `IsManifold` instance on `TauCeti.SiegelFamily g`: the family is a complex manifold, and its
  projection to `H_g` is a holomorphic submersion
  (`TauCeti.SiegelFamily.isSubmersionOfComplement_torusFamilyProjection`) with holomorphic zero
  section (`TauCeti.SiegelFamily.contMDiff_mk_zero`).
* `TauCeti.siegelPeriod_smul`: equivariance of the periods.
* `TauCeti.SiegelFamily.torusFamilyProjection_smul`: the projection to `H_g` is equivariant, so
  `M` carries the fibre over `Ω` to the fibre over `M · Ω`.
* `TauCeti.SiegelFamily.smul_fiberHomeomorph`: the action of `Sp_{2g}(ℤ)` on the family restricts
  to the fibre maps.
* `TauCeti.SiegelFamily.stabilizer_mk_zero`: the stabilizer of the origin of the fibre over `Ω` is
  the stabilizer of `Ω`.
* The `ContMDiffConstSMul` instance: `Sp_{2g}(ℤ)` acts by biholomorphisms of the family.

## References

* Christina Birkenhake and Herbert Lange, *Complex Abelian Varieties*, second edition,
  Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, §8.1 (the Siegel upper half
  space and the period matrices `[Ω 1]`) and §8.7 (the universal family of polarized abelian
  varieties and the action of the symplectic group).
* David Mumford, *Tata Lectures on Theta I*, Progress in Mathematics 28, Birkhäuser, 1983,
  Chapter II, §4 (the family of tori `(H_g × ℂ^g)/ℤ^{2g}` and the action of `Sp_{2g}(ℤ)`).
-/

public section

noncomputable section

open Function Matrix Module

open scoped Manifold ContDiff

namespace TauCeti

open SiegelUpperHalfSpace

variable {g : ℕ}

/-! ### The period lattices -/

/-- The **period map** `Π_Ω : ℤ^{2g} → ℂ^g` of `Ω` in the Siegel upper half space: the period
matrix `[Ω 1]` (`TauCeti.siegelPeriodMatrix`) applied to integral vectors, so that
`Π_Ω(a, b) = Ω a + b` (`TauCeti.siegelPeriod_sumElim`). Its image is the lattice
`ℤ^g + Ω ℤ^g`. -/
def siegelPeriod (Ω : SiegelUpperHalfSpace g) : (Fin g ⊕ Fin g → ℤ) →ₗ[ℤ] (Fin g → ℂ) :=
  ((siegelPeriodMatrix (Ω : Matrix (Fin g) (Fin g) ℂ)).mulVecLin.restrictScalars ℤ) ∘ₗ
    (Int.castAddHom ℂ).toIntLinearMap.compLeft (Fin g ⊕ Fin g)

@[simp]
theorem siegelPeriod_apply (Ω : SiegelUpperHalfSpace g) (v : Fin g ⊕ Fin g → ℤ) :
    siegelPeriod Ω v = siegelPeriodMatrix (Ω : Matrix (Fin g) (Fin g) ℂ) *ᵥ fun i ↦ (v i : ℂ) :=
  (rfl)

/-- The period map sends `(a, b)` to `Ω a + b`. -/
theorem siegelPeriod_sumElim (Ω : SiegelUpperHalfSpace g) (a b : Fin g → ℤ) :
    siegelPeriod Ω (Sum.elim a b) =
      (Ω : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i ↦ (a i : ℂ)) + fun i ↦ (b i : ℂ) := by
  rw [siegelPeriod_apply, ← siegelPeriodMatrix_mulVec_sumElim]
  congr 1
  ext (i | i) <;> rfl

/-- The period map is the restriction to `ℤ^{2g}` of the real period map
`TauCeti.siegelRealPeriodMap`. -/
theorem siegelPeriod_eq_siegelRealPeriodMap (Ω : SiegelUpperHalfSpace g)
    (v : Fin g ⊕ Fin g → ℤ) :
    siegelPeriod Ω v = siegelRealPeriodMap (Ω : Matrix (Fin g) (Fin g) ℂ) fun i ↦ (v i : ℝ) := by
  simp [siegelRealPeriodMap_apply]

/-- **The period map is injective**: `Ω a + b = 0` with `a, b` integral forces `a = b = 0`, since
`Im Ω` is invertible. -/
theorem injective_siegelPeriod (Ω : SiegelUpperHalfSpace g) : Injective (siegelPeriod Ω) :=
  fun v w h ↦ by
    rw [siegelPeriod_eq_siegelRealPeriodMap, siegelPeriod_eq_siegelRealPeriodMap] at h
    funext i
    exact_mod_cast congrFun (injective_siegelRealPeriodMap (det_im_ne_zero Ω.property) h) i

/-- The real basis of `ℂ^g` formed by the periods of the standard basis of `ℤ^{2g}`. -/
private def siegelPeriodRealBasis (Ω : SiegelUpperHalfSpace g) :
    Basis (Fin g ⊕ Fin g) ℝ (Fin g → ℂ) :=
  (Pi.basisFun ℝ (Fin g ⊕ Fin g)).map (LinearEquiv.ofBijective _
    (bijective_siegelRealPeriodMap (det_im_ne_zero Ω.property)))

/-- The period lattice is the integral span of the real basis of periods. -/
private theorem range_siegelPeriod (Ω : SiegelUpperHalfSpace g) :
    LinearMap.range (siegelPeriod Ω) = Submodule.span ℤ (Set.range (siegelPeriodRealBasis Ω)) := by
  have hb : siegelPeriod Ω ∘ Pi.basisFun ℤ (Fin g ⊕ Fin g) = siegelPeriodRealBasis Ω := by
    ext i : 1
    simp [siegelPeriodRealBasis, siegelRealPeriodMap_apply, Pi.single_apply, apply_ite]
  rw [LinearMap.range_eq_map, ← (Pi.basisFun ℤ (Fin g ⊕ Fin g)).span_eq, Submodule.map_span,
    ← Set.range_comp, hb]

/-- The period lattice `ℤ^g + Ω ℤ^g` is discrete in `ℂ^g`. -/
instance (Ω : SiegelUpperHalfSpace g) : DiscreteTopology (LinearMap.range (siegelPeriod Ω)) := by
  rw [range_siegelPeriod]
  infer_instance

/-- The period lattice `ℤ^g + Ω ℤ^g` is a full lattice in `ℂ^g`. -/
instance (Ω : SiegelUpperHalfSpace g) : IsZLattice ℝ (LinearMap.range (siegelPeriod Ω)) where
  span_top := by
    rw [range_siegelPeriod]
    exact ZSpan.span_top _

/-- **The periods depend holomorphically on `Ω`.** -/
theorem contMDiff_siegelPeriod {n : ℕ∞ω} (v : Fin g ⊕ Fin g → ℤ) :
    ContMDiff 𝓘(ℂ, Coordinates g) 𝓘(ℂ, Fin g → ℂ) n fun Ω ↦ siegelPeriod Ω v :=
  contMDiff_of_contDiffAt (fun u ↦ siegelPeriodMatrix (ofUpperEntries u) *ᵥ fun i ↦ (v i : ℂ))
    (fun _ ↦ AnalyticAt.contDiffAt <| analyticAt_pi_iff.2 <| AnalyticAt.matrix_mulVec_apply
      (fun i j ↦ by
        rcases j with j | j
        · simpa [siegelPeriodMatrix_def] using analyticAt_id.matrix_ofUpperEntries_apply i j
        · simpa [siegelPeriodMatrix_def] using analyticAt_const)
      fun _ ↦ analyticAt_const)
    fun Ω ↦ by rw [siegelPeriod_apply, ofUpperEntries_upperEntries_coe]

/-- The periods depend continuously on `Ω`. -/
theorem continuous_siegelPeriod (v : Fin g ⊕ Fin g → ℤ) :
    Continuous fun Ω : SiegelUpperHalfSpace g ↦ siegelPeriod Ω v :=
  (contMDiff_siegelPeriod (n := 0) v).continuous

/-! ### The action of the integral symplectic group on the periods -/

/-- The **lattice representation** `ρ(M) = M⁻ᵀ` of `Sp_{2g}(ℤ)` on `ℤ^{2g}`
(`TauCeti.siegelLatticeMap`). -/
def siegelLatticeRepresentation :
    Representation ℤ (symplecticGroup (Fin g) ℤ) (Fin g ⊕ Fin g → ℤ) where
  toFun M := (siegelLatticeMap (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)).mulVecLin
  map_one' := LinearMap.ext fun v ↦ by simp
  map_mul' M N := LinearMap.ext fun v ↦ by
    simp [siegelLatticeMap_mul, mulVec_mulVec]

@[simp]
theorem siegelLatticeRepresentation_apply (M : symplecticGroup (Fin g) ℤ)
    (v : Fin g ⊕ Fin g → ℤ) :
    siegelLatticeRepresentation M v =
      siegelLatticeMap (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) *ᵥ v :=
  (rfl)

/-- The **fibre cocycle** of the Siegel family: the complex linear map `z ↦ (C Ω + D)⁻ᵀ z` from the
fibre over `Ω` to the fibre over `M · Ω`, for `M = [[A, B], [C, D]]` in `Sp_{2g}(ℤ)`
(`TauCeti.siegelFiberMap`), as an additive map. -/
def siegelFiberCocycle (M : symplecticGroup (Fin g) ℤ) (Ω : SiegelUpperHalfSpace g) :
    (Fin g → ℂ) →+ (Fin g → ℂ) :=
  (siegelFiberMap (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (Ω : Matrix (Fin g) (Fin g) ℂ)).mulVecLin.toAddMonoidHom

@[simp]
theorem siegelFiberCocycle_apply (M : symplecticGroup (Fin g) ℤ) (Ω : SiegelUpperHalfSpace g)
    (z : Fin g → ℂ) :
    siegelFiberCocycle M Ω z =
      siegelFiberMap (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
        (Ω : Matrix (Fin g) (Fin g) ℂ) *ᵥ z :=
  (rfl)

/-- The fibre cocycle of the identity is the identity. -/
theorem siegelFiberCocycle_one (Ω : SiegelUpperHalfSpace g) (z : Fin g → ℂ) :
    siegelFiberCocycle 1 Ω z = z := by
  simp

/-- **The cocycle law** `R_{M N}(Ω) = R_M(N · Ω) ∘ R_N(Ω)`. -/
theorem siegelFiberCocycle_mul (M N : symplecticGroup (Fin g) ℤ) (Ω : SiegelUpperHalfSpace g)
    (z : Fin g → ℂ) :
    siegelFiberCocycle (M * N) Ω z = siegelFiberCocycle M (N • Ω) (siegelFiberCocycle N Ω z) := by
  simp only [siegelFiberCocycle_apply, Submonoid.coe_mul, val_smul, mulVec_mulVec,
    siegelFiberMap_mul N.property Ω.property]

/-- **Equivariance of the periods**: `Π_{M · Ω}(M⁻ᵀ v) = (C Ω + D)⁻ᵀ Π_Ω(v)` for `M` in
`Sp_{2g}(ℤ)`. -/
theorem siegelPeriod_smul (M : symplecticGroup (Fin g) ℤ) (Ω : SiegelUpperHalfSpace g)
    (v : Fin g ⊕ Fin g → ℤ) :
    siegelPeriod (M • Ω) (siegelLatticeRepresentation M v) =
      siegelFiberCocycle M Ω (siegelPeriod Ω v) := by
  rw [siegelPeriod_apply, siegelPeriod_apply, siegelLatticeRepresentation_apply,
    siegelFiberCocycle_apply, val_smul]
  exact (siegelFiberMap_mulVec_siegelPeriodMatrix_mulVec M.property Ω.property v).symm

open scoped Matrix.Norms.Elementwise in
/-- **The fibre maps are holomorphic**: `(Ω, z) ↦ (C Ω + D)⁻ᵀ z` is holomorphic on `H_g × ℂ^g`. -/
theorem contMDiff_siegelFiberCocycle {n : ℕ∞ω} (M : symplecticGroup (Fin g) ℤ) :
    ContMDiff (𝓘(ℂ, Coordinates g).prod 𝓘(ℂ, Fin g → ℂ)) 𝓘(ℂ, Fin g → ℂ) n
      fun p : SiegelUpperHalfSpace g × (Fin g → ℂ) ↦ siegelFiberCocycle M p.1 p.2 := by
  let M' := (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map ((↑) : ℤ → ℝ)
  refine contMDiff_prod_of_contDiffAt
    (fun q ↦ (siegelFactor M' (ofUpperEntries q.1))⁻¹ᵀ *ᵥ q.2)
    (fun Ω z ↦ AnalyticAt.contDiffAt ?_) fun Ω z ↦ ?_
  · have hu : AnalyticAt ℂ (fun q : Coordinates g × (Fin g → ℂ) ↦ ofUpperEntries q.1)
        (upperEntries Ω.val, z) :=
      (analyticAt_ofUpperEntries _).comp analyticAt_fst
    have h := (analyticAt_siegelFactor M' _).comp hu
    have hfac (i j : Fin g) : AnalyticAt ℂ (fun q : Coordinates g × (Fin g → ℂ) ↦
        siegelFactor M' (ofUpperEntries q.1) i j) (upperEntries Ω.val, z) :=
      analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h i) j
    exact analyticAt_pi_iff.2 <| AnalyticAt.matrix_mulVec_apply
      (fun i j ↦ AnalyticAt.matrix_inv_apply hfac
        (isUnit_det_siegelFactor_ofUpperEntries
          (transpose_map_intCast_mul_J_mul M.property) one_ne_zero Ω).ne_zero j i)
      fun j ↦ ((ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.snd ℂ (Coordinates g) (Fin g → ℂ))).analyticAt _
  · rw [siegelFiberCocycle_apply, siegelFiberMap_def, ofUpperEntries_upperEntries_coe]

/-! ### The Siegel family -/

/-- The **Siegel family** `(H_g × ℂ^g)/ℤ^{2g}`: the family of complex tori over the Siegel upper
half space whose fibre over `Ω` is `ℂ^g/(ℤ^g + Ω ℤ^g)`. It is the orbit space of the period
translation action `l +ᵥ (Ω, z) = (Ω, z + Π_Ω l)` of `ℤ^{2g}` on `H_g × ℂ^g`
(`TauCeti.periodAddAction`), with projection `TauCeti.torusFamilyProjection siegelPeriod` to
`H_g`. -/
abbrev SiegelFamily (g : ℕ) : Type :=
  letI := periodAddAction (siegelPeriod (g := g))
  AddAction.orbitRel.Quotient (Fin g ⊕ Fin g → ℤ) (SiegelUpperHalfSpace g × (Fin g → ℂ))

namespace SiegelFamily

/-- The complex charted space structure of the Siegel family: Mathlib's quotient atlas, whose
charts are local sections of the orbit map followed by the chart of `H_g × ℂ^g`. -/
instance : ChartedSpace (ModelProd (Coordinates g) (Fin g → ℂ)) (SiegelFamily g) :=
  torusFamilyChartedSpace siegelPeriod continuous_siegelPeriod injective_siegelPeriod

/-- **The Siegel family is a complex manifold.** -/
instance : IsManifold (𝓘(ℂ, Coordinates g).prod 𝓘(ℂ, Fin g → ℂ)) ω (SiegelFamily g) :=
  isManifold_torusFamily siegelPeriod injective_siegelPeriod contMDiff_siegelPeriod

/-- The Siegel family is Hausdorff. -/
instance : T2Space (SiegelFamily g) :=
  t2Space_torusFamily siegelPeriod continuous_siegelPeriod injective_siegelPeriod

/-- The Siegel family is locally compact. -/
instance : LocallyCompactSpace (SiegelFamily g) :=
  locallyCompactSpace_torusFamily siegelPeriod continuous_siegelPeriod

/-- **The projection of the Siegel family to `H_g` is a holomorphic submersion.** -/
theorem isSubmersionOfComplement_torusFamilyProjection :
    Manifold.IsSubmersionOfComplement (Fin g → ℂ) (𝓘(ℂ, Coordinates g).prod 𝓘(ℂ, Fin g → ℂ))
      𝓘(ℂ, Coordinates g) ω (torusFamilyProjection (siegelPeriod (g := g))) :=
  TauCeti.isSubmersionOfComplement_torusFamilyProjection siegelPeriod injective_siegelPeriod
    contMDiff_siegelPeriod

/-- The projection of the Siegel family to `H_g` is holomorphic. -/
theorem contMDiff_torusFamilyProjection :
    ContMDiff (𝓘(ℂ, Coordinates g).prod 𝓘(ℂ, Fin g → ℂ)) 𝓘(ℂ, Coordinates g) ω
      (torusFamilyProjection (siegelPeriod (g := g))) :=
  isSubmersionOfComplement_torusFamilyProjection.contMDiff

/-- **The zero section of the Siegel family is holomorphic.** -/
theorem contMDiff_mk_zero :
    ContMDiff 𝓘(ℂ, Coordinates g) (𝓘(ℂ, Coordinates g).prod 𝓘(ℂ, Fin g → ℂ)) ω
      fun Ω : SiegelUpperHalfSpace g ↦ (Quotient.mk _ (Ω, 0) : SiegelFamily g) :=
  contMDiff_torusFamily_mk_zero siegelPeriod injective_siegelPeriod contMDiff_siegelPeriod

/-! ### The fibres -/

/-- The **fibre** of the Siegel family over `Ω`: the complex torus `ℂ^g/(ℤ^g + Ω ℤ^g)`, the
quotient of `ℂ^g` by the period lattice. -/
abbrev fiber (Ω : SiegelUpperHalfSpace g) : Type :=
  AddAction.orbitRel.Quotient (LinearMap.range (siegelPeriod Ω)) (Fin g → ℂ)

/-- The torus `ℂ^g/(ℤ^g + Ω ℤ^g)` is homeomorphic to the fibre of the Siegel family over `Ω`, by
`[z] ↦ [Ω, z]`. -/
def fiberHomeomorph (Ω : SiegelUpperHalfSpace g) :
    fiber Ω ≃ₜ {x : SiegelFamily g | torusFamilyProjection siegelPeriod x = Ω} :=
  torusFamilyFiberHomeomorph siegelPeriod Ω continuous_siegelPeriod

@[simp]
theorem fiberHomeomorph_mk (Ω : SiegelUpperHalfSpace g) (z : Fin g → ℂ) :
    fiberHomeomorph Ω (Quotient.mk _ z) =
      ⟨Quotient.mk _ (Ω, z), torusFamilyProjection_mk siegelPeriod (Ω, z)⟩ :=
  torusFamilyFiberHomeomorph_mk siegelPeriod Ω continuous_siegelPeriod z

@[simp]
theorem fiberHomeomorph_symm_mk (Ω : SiegelUpperHalfSpace g) (z : Fin g → ℂ) :
    (fiberHomeomorph Ω).symm
        ⟨Quotient.mk _ (Ω, z), torusFamilyProjection_mk siegelPeriod (Ω, z)⟩ =
      Quotient.mk _ z :=
  torusFamilyFiberHomeomorph_symm_mk siegelPeriod Ω continuous_siegelPeriod z

/-! ### The action of `Sp_{2g}(ℤ)` -/

/-- The **action of `Sp_{2g}(ℤ)` on the Siegel family**: `M = [[A, B], [C, D]]` sends the class of
`(Ω, z)` to the class of `(M · Ω, (C Ω + D)⁻ᵀ z)`. It is the descent of the linear cocycle
`TauCeti.siegelFiberCocycle` along the period-equivariance law `TauCeti.siegelPeriod_smul`. -/
instance symplecticAction : MulAction (symplecticGroup (Fin g) ℤ) (SiegelFamily g) :=
  torusFamilyLinearMulAction siegelFiberCocycle siegelFiberCocycle_one siegelFiberCocycle_mul
    siegelPeriod siegelLatticeRepresentation siegelPeriod_smul

/-- The action of `M = [[A, B], [C, D]]` on the class of `(Ω, z)`:
`M • [(Ω, z)] = [(M · Ω, (C Ω + D)⁻ᵀ z)]`. Simp reaches it through the generic simp lemma
`TauCeti.torusFamilyLinearMulAction_smul_mk`. -/
theorem smul_mk (M : symplecticGroup (Fin g) ℤ) (p : SiegelUpperHalfSpace g × (Fin g → ℂ)) :
    M • (Quotient.mk _ p : SiegelFamily g) =
      Quotient.mk _ (M • p.1, siegelFiberCocycle M p.1 p.2) :=
  torusFamilyLinearMulAction_smul_mk siegelFiberCocycle siegelFiberCocycle_one
    siegelFiberCocycle_mul siegelPeriod siegelLatticeRepresentation siegelPeriod_smul M p

/-- The fibre map `R_M(Ω) = (C Ω + D)⁻ᵀ` carries the period lattice at `Ω` into the period lattice
at `M · Ω`. -/
theorem range_siegelPeriod_le_comap (M : symplecticGroup (Fin g) ℤ) (Ω : SiegelUpperHalfSpace g) :
    LinearMap.range (siegelPeriod Ω) ≤
      (LinearMap.range (siegelPeriod (M • Ω))).comap (siegelFiberCocycle M Ω).toIntLinearMap :=
  LinearMap.range_le_comap_range_of_comp_eq (LinearMap.ext fun l ↦ (siegelPeriod_smul M Ω l).symm)

/-- **The fibre map** of `M = [[A, B], [C, D]]` in `Sp_{2g}(ℤ)`: the additive map from the fibre
over `Ω` to the fibre over `M · Ω` induced by the complex linear map `z ↦ (C Ω + D)⁻ᵀ z`
(`TauCeti.siegelFiberCocycle`). It is the restriction of the action of `M` on the family
(`TauCeti.SiegelFamily.smul_fiberHomeomorph`). -/
def fiberMap (M : symplecticGroup (Fin g) ℤ) (Ω : SiegelUpperHalfSpace g) :
    fiber Ω →+ fiber (M • Ω) :=
  (LinearMap.range (siegelPeriod Ω)).orbitRelQuotientMap _ (siegelFiberCocycle M Ω).toIntLinearMap
    (range_siegelPeriod_le_comap M Ω)

/-- The fibre map sends the class of `z` to the class of `(C Ω + D)⁻ᵀ z`. -/
@[simp]
theorem fiberMap_mk (M : symplecticGroup (Fin g) ℤ) (Ω : SiegelUpperHalfSpace g) (z : Fin g → ℂ) :
    fiberMap M Ω (Quotient.mk _ z) = Quotient.mk _ (siegelFiberCocycle M Ω z) :=
  Submodule.orbitRelQuotientMap_mk _ _ _ _ z

/-- **The action of `Sp_{2g}(ℤ)` restricts to the fibre maps**: `M` sends the point `x` of the fibre
over `Ω` to the point `fiberMap M Ω x` of the fibre over `M · Ω`. -/
theorem smul_fiberHomeomorph (M : symplecticGroup (Fin g) ℤ) (Ω : SiegelUpperHalfSpace g)
    (x : fiber Ω) :
    M • (fiberHomeomorph Ω x : SiegelFamily g) = fiberHomeomorph (M • Ω) (fiberMap M Ω x) := by
  induction x using Quotient.inductionOn with
  | h z => rw [fiberHomeomorph_mk, fiberMap_mk, fiberHomeomorph_mk, smul_mk]

/-- **The projection is equivariant**: `M` carries the fibre over `Ω` to the fibre over
`M · Ω`. -/
theorem torusFamilyProjection_smul (M : symplecticGroup (Fin g) ℤ) (x : SiegelFamily g) :
    torusFamilyProjection siegelPeriod (M • x) = M • torusFamilyProjection siegelPeriod x :=
  TauCeti.torusFamilyProjection_smul siegelFiberCocycle siegelFiberCocycle_one
    siegelFiberCocycle_mul siegelPeriod siegelLatticeRepresentation siegelPeriod_smul M x

/-- The stabilizer of the origin of the fibre over `Ω` is the stabilizer of `Ω` in
`Sp_{2g}(ℤ)`. -/
theorem stabilizer_mk_zero (Ω : SiegelUpperHalfSpace g) :
    MulAction.stabilizer (symplecticGroup (Fin g) ℤ) (Quotient.mk _ (Ω, 0) : SiegelFamily g) =
      MulAction.stabilizer (symplecticGroup (Fin g) ℤ) Ω :=
  torusFamilyLinearMulAction_stabilizer_mk_zero siegelFiberCocycle siegelFiberCocycle_one
    siegelFiberCocycle_mul siegelPeriod siegelLatticeRepresentation siegelPeriod_smul Ω

/-- **`Sp_{2g}(ℤ)` acts on the Siegel family by biholomorphisms.** -/
instance : ContMDiffConstSMul (𝓘(ℂ, Coordinates g).prod 𝓘(ℂ, Fin g → ℂ)) ω
    (symplecticGroup (Fin g) ℤ) (SiegelFamily g) :=
  contMDiffConstSMul_torusFamilyLinearMulAction siegelPeriod injective_siegelPeriod
    contMDiff_siegelPeriod siegelFiberCocycle siegelFiberCocycle_one siegelFiberCocycle_mul
    siegelLatticeRepresentation siegelPeriod_smul contMDiff_siegelFiberCocycle

end SiegelFamily

end TauCeti
