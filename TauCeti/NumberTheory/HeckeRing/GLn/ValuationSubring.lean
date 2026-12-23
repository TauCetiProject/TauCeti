/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.Algebra.GroupAction.DiagonalOrbits
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
public import TauCeti.RepresentationTheory.HeckeAlgebra.Level
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Symmetric
import TauCeti.NumberTheory.HeckeRing.Commensurated

/-!
# Gelfand's trick for `GL_n` over a valuation subring

Let `O : ValuationSubring F` be a valuation subring of a field `F`, and let
`K = HeckeRing.GLn.integralGL O F n` be the subgroup of `O`-integral matrices in `GL n F`.
Combining the symmetrizing right factor over a valuation pair
(`Subring.IsValuationPair.exists_isSymm_mul_map`) with inverse transpose
(`Matrix.GeneralLinearGroup.inverseTranspose`), we establish:

* `ValuationSubring.exists_inverseTranspose_inv_eq`: every `g : GL n F` satisfies
  `inverseTranspose g⁻¹ = inverseTranspose k * g * k` for some `k ∈ integralGL O F n`.
* `ValuationSubring.exists_inverseTranspose_inv_mem_doubleCoset`: every `g : GL n F` satisfies
  `inverseTranspose g⁻¹ ∈ integralGL O F n * g * integralGL O F n`.
* `Subgroup.IsHeckeFunction.dual_integralGL`: the dual `g ↦ σ (f g⁻¹)` of a Hecke function for
  `integralGL O F n` is again a Hecke function.
* `Subgroup.IsHeckeFunction.heckeOp_adjoint_integralGL`: adjointness of spherical Hecke operators
  for `(GL n F, integralGL O F n)`.
* `Subgroup.IsHeckeFunction.heckeConv_comm_integralGL`: commutativity of Hecke convolution for
  `(GL n F, integralGL O F n)`.
* `Subgroup.IsHeckeFunction.heckeOp_comm_integralGL`: commutativity of spherical Hecke operators
  on `integralGL O F n`-fixed vectors.
* `Representation.doubleCosetOperator_apply_comm_integralGL`: commutativity of the double coset
  operators of `integralGL O F n` on `integralGL O F n`-fixed vectors.
* `Subgroup.HeckeFunctionAlgebra.instCommSemiringIntegralGL`: the algebra of Hecke functions of
  `(GL n F, integralGL O F n)` over a commutative semiring is commutative.
* `ValuationSubring.isMulCommutative_heckeAlgebraLevel_integralGL`: the Hecke algebra of level
  `integralGL O F n` over a commutative ring is commutative.
* `ValuationSubring.isOpen_integralGL`, `ValuationSubring.compactSpace_integralGL`,
  `ValuationSubring.isHeckeTriple_integralGL`: for a compact open valuation subring `O` of a
  topological field `F`, the subgroup `integralGL O F n` is open, compact and commensurated by
  `GL n F`.
* `Valuation.integralGL_integer_eq`: the integral points over the ring of integers of a
  valuation are those over its valuation subring.
* `Valuation.isMulCommutative_heckeAlgebraLevel_integralGL_integer`: the Hecke algebra of level
  `integralGL v.integer F n` over a commutative ring is commutative, for a valuation `v` of `F`.

## References

* J. Tits, *Reductive groups over local fields*, Automorphic Forms, Representations and
  L-Functions, Proc. Sympos. Pure Math. 33 (1979), §3.3.3.
* T. Tamagawa, *On the ζ-functions of a division algebra*, Ann. of Math. **77** (1963), 387–405.
* Adapted from `src/Lib/General/LinearAlgebra/IntegralLattices.lean` in `grh-lean`
  (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup HeckeRing.GLn

universe u

namespace ValuationSubring

/-- **Gelfand's double-coset condition for `GL_n(F)` over a valuation subring `O`.**
For every `g ∈ GL n F`, there is `k ∈ integralGL O F n` such that `gᵀ = (kᵀ)⁻¹ * g * k`
(written via `inverseTranspose g⁻¹ = inverseTranspose k * g * k`). -/
theorem exists_inverseTranspose_inv_eq {n : Type u} [Fintype n] [DecidableEq n] {F : Type*}
    [Field F] (O : ValuationSubring F) (g : GL n F) :
    ∃ k ∈ integralGL O F n, inverseTranspose g⁻¹ = inverseTranspose k * g * k := by
  obtain ⟨k, hk⟩ := O.isValuationPair_toSubring.exists_isSymm_mul_map g.val
  refine ⟨GeneralLinearGroup.map (algebraMap O F) k, ⟨k, rfl⟩, ?_⟩
  -- `hk` is about `O.toSubring.subtype`, which is `algebraMap O F` by definition (and
  -- `↥O.toSubring` is `↥O`), so it is the symmetry of the matrix of `g * k`
  have hk' : ((g * GeneralLinearGroup.map (algebraMap O F) k : GL n F) : Matrix n n F).IsSymm := by
    rw [Units.val_mul]
    exact hk
  -- `g * k` is symmetric, that is `kᵀ * gᵀ = g * k`
  have h := inverseTranspose_inv_eq_iff_isSymm.mpr hk'
  rw [_root_.mul_inv_rev, map_mul] at h
  rw [mul_assoc, ← h, ← mul_assoc, ← map_mul]
  simp

/-- For every `g ∈ GL n F`, `inverseTranspose g⁻¹` lies in the double coset
`integralGL O F n * g * integralGL O F n`. -/
theorem exists_inverseTranspose_inv_mem_doubleCoset {n : Type u} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (O : ValuationSubring F) (g : GL n F) :
    ∃ a ∈ integralGL O F n, ∃ b ∈ integralGL O F n, inverseTranspose g⁻¹ = a * g * b := by
  obtain ⟨k, hk, h⟩ := O.exists_inverseTranspose_inv_eq g
  exact ⟨inverseTranspose k, inverseTranspose_mem_integralGL_iff.2 hk, k, hk, h⟩

end ValuationSubring

section GLnValuation

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The dual `g ↦ σ (f g⁻¹)` of a Hecke function for `(GL n F, integralGL O F n)` is again a
Hecke function. -/
theorem Subgroup.IsHeckeFunction.dual_integralGL {A F : Type*} [CommSemiring A] [Field F]
    (O : ValuationSubring F) {f : GL n F → A} (hf : (integralGL O F n).IsHeckeFunction f)
    (σ : A →+* A) :
    (integralGL O F n).IsHeckeFunction (fun g ↦ σ (f g⁻¹)) :=
  hf.dual σ inverseTranspose O.exists_inverseTranspose_inv_mem_doubleCoset

/-- **Gelfand's trick (adjointness) for `GL_n(F)` over a valuation subring `O`.** -/
theorem Subgroup.IsHeckeFunction.heckeOp_adjoint_integralGL {A W W' Z F : Type*} [CommSemiring A]
    [AddCommMonoid W] [Module A W] [AddCommMonoid W'] [Module A W'] [AddCommMonoid Z] [Module A Z]
    [Field F] (O : ValuationSubring F) {f : GL n F → A}
    (hf : (integralGL O F n).IsHeckeFunction f) {σ : A →+* A}
    {π : Representation A (GL n F) W} {π' : Representation A (GL n F) W'}
    (B : W →ₛₗ[σ] W' →ₗ[A] Z) {v : W} {v' : W'}
    (hv : ∀ k ∈ integralGL O F n, π k v = v)
    (hv' : ∀ k ∈ integralGL O F n, π' k v' = v')
    (hB : ∀ (g : GL n F) (x : W) (y : W'), B (π g x) (π' g y) = B x y) :
    B (π.heckeOp (integralGL O F n) f v) v' =
      B v (π'.heckeOp (integralGL O F n) (fun g ↦ σ (f g⁻¹)) v') :=
  hf.heckeOp_adjoint inverseTranspose O.exists_inverseTranspose_inv_mem_doubleCoset B hv hv' hB

/-- **Gelfand's trick (commutativity of convolution) for `GL_n(F)` over a valuation subring `O`.**
-/
theorem Subgroup.IsHeckeFunction.heckeConv_comm_integralGL {A F : Type*} [CommSemiring A] [Field F]
    (O : ValuationSubring F) {f f' : GL n F → A}
    (hf : (integralGL O F n).IsHeckeFunction f)
    (hf' : (integralGL O F n).IsHeckeFunction f') :
    (integralGL O F n).heckeConv f f' = (integralGL O F n).heckeConv f' f :=
  hf.heckeConv_comm hf' inverseTranspose O.exists_inverseTranspose_inv_mem_doubleCoset

/-- **Gelfand's trick (commutativity) for `GL_n(F)` over a valuation subring `O`.** -/
theorem Subgroup.IsHeckeFunction.heckeOp_comm_integralGL {A W F : Type*} [CommSemiring A]
    [AddCommMonoid W] [Module A W] [Field F] (O : ValuationSubring F) {f f' : GL n F → A}
    {π : Representation A (GL n F) W} {v : W}
    (hf : (integralGL O F n).IsHeckeFunction f)
    (hf' : (integralGL O F n).IsHeckeFunction f')
    (hv : ∀ k ∈ integralGL O F n, π k v = v) :
    π.heckeOp (integralGL O F n) f (π.heckeOp (integralGL O F n) f' v) =
      π.heckeOp (integralGL O F n) f' (π.heckeOp (integralGL O F n) f v) :=
  hf.heckeOp_comm hf' hv inverseTranspose O.exists_inverseTranspose_inv_mem_doubleCoset

/-- **Gelfand's trick for double coset operators of `GL_n(F)` over a valuation subring `O`.** If
every double coset of `K = integralGL O F n` is a finite union of left cosets, then on `K`-fixed
vectors the double coset operators `[K g K]` and `[K g' K]` commute. -/
theorem Representation.doubleCosetOperator_apply_comm_integralGL {A W F : Type*} [CommSemiring A]
    [AddCommMonoid W] [Module A W] [Field F] (O : ValuationSubring F)
    [TauCeti.FiniteStabilizerOrbits (GL n F) (GL n F ⧸ integralGL O F n)]
    {π : Representation A (GL n F) W} {v : W} (hv : ∀ k ∈ integralGL O F n, π k v = v)
    (g g' : GL n F) :
    π.doubleCosetOperator (integralGL O F n) g
        (π.doubleCosetOperator (integralGL O F n) g' v) =
      π.doubleCosetOperator (integralGL O F n) g'
        (π.doubleCosetOperator (integralGL O F n) g v) := by
  have hg := (integralGL O F n).isHeckeFunction_indicator_doubleCoset (A := A) g
  have hg' := (integralGL O F n).isHeckeFunction_indicator_doubleCoset (A := A) g'
  rw [doubleCosetOperator_def, doubleCosetOperator_def,
    heckeOperator_apply_eq_heckeOp _ hg.finite_support,
    heckeOperator_apply_eq_heckeOp _ hg'.finite_support,
    heckeOperator_apply_eq_heckeOp _ hg.finite_support,
    heckeOperator_apply_eq_heckeOp _ hg'.finite_support]
  exact hg.heckeOp_comm_integralGL O hg' hv

/-- **Gelfand's trick (commutativity of the Hecke algebra) for `GL_n(F)` over a valuation subring
`O`.** The algebra of Hecke functions of `(GL n F, integralGL O F n)` over a commutative semiring
`A` is commutative. -/
instance Subgroup.HeckeFunctionAlgebra.instCommSemiringIntegralGL {A F : Type*} [CommSemiring A]
    [Field F] (O : ValuationSubring F) :
    CommSemiring ((integralGL O F n).HeckeFunctionAlgebra A) where
  mul_comm :=
    commute_of_inv_mem_doubleCoset inverseTranspose O.exists_inverseTranspose_inv_mem_doubleCoset

/-- **The Hecke algebra of level `GL_n(O)` is commutative**, for a valuation subring `O` of a
field `F` such that every double coset of `GL_n(O)` in `GL_n(F)` is a finite union of left
cosets. -/
instance ValuationSubring.isMulCommutative_heckeAlgebraLevel_integralGL {A F : Type*} [CommRing A]
    [Field F] (O : ValuationSubring F)
    [TauCeti.FiniteStabilizerOrbits (GL n F) (GL n F ⧸ integralGL O F n)] :
    IsMulCommutative (TauCeti.HeckeAlgebraLevel (GL n F) (integralGL O F n) A) :=
  (Subgroup.HeckeFunctionAlgebra.toLevelAlgEquiv
    (integralGL O F n) A).toMulEquiv.isMulCommutative.1 ⟨⟨mul_comm⟩⟩

/-- The integral points over the ring of integers `v.integer` of a valuation are the integral
points over its valuation subring, which has the same elements. -/
theorem Valuation.integralGL_integer_eq {F Γ₀ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) :
    integralGL v.integer F n = integralGL v.valuationSubring F n :=
  (rfl)

/-- **The Hecke algebra of level `GL_n(𝒪)` is commutative**, for the ring of integers
`𝒪 = v.integer` of a valuation `v` on a field `F`, such as `𝒪[F]`, when every double coset of
`GL_n(𝒪)` in `GL_n(F)` is a finite union of left cosets. -/
instance Valuation.isMulCommutative_heckeAlgebraLevel_integralGL_integer {A F Γ₀ : Type*}
    [CommRing A] [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    [h : TauCeti.FiniteStabilizerOrbits (GL n F) (GL n F ⧸ integralGL v.integer F n)] :
    IsMulCommutative (TauCeti.HeckeAlgebraLevel (GL n F) (integralGL v.integer F n) A) := by
  revert h
  rw [v.integralGL_integer_eq]
  intro _
  infer_instance

end GLnValuation

/-! ### The integral points over a compact open valuation subring -/

namespace ValuationSubring

variable {F : Type*} [Field F] (O : ValuationSubring F) (n : Type u) [Fintype n] [DecidableEq n]

/-- The integral points `integralGL O F n` are the range of the entrywise inclusion
`GL_n(O) → GL_n(F)`. -/
theorem coe_integralGL :
    (integralGL O F n : Set (GL n F)) = Set.range (GeneralLinearGroup.map (n := n) O.subtype) := by
  have h : algebraMap O F = O.subtype := RingHom.ext O.algebraMap_apply
  rw [MonoidHom.coe_range, h]

variable [TopologicalSpace F]

/-- `GL_n(O)` is open in `GL_n(F)` when `O` is an open valuation subring of `F`. -/
theorem isOpen_integralGL (hO : IsOpen (O : Set F)) :
    IsOpen (integralGL O F n : Set (GL n F)) := by
  rw [coe_integralGL]
  exact O.isOpen_range_generalLinearGroup_map n hO

variable [IsTopologicalRing F] [T2Space F] [CompactSpace O]

/-- `GL_n(O)` is a compact group when `O` is a compact open valuation subring of `F`. -/
theorem compactSpace_integralGL (hO : IsOpen (O : Set F)) : CompactSpace (integralGL O F n) := by
  refine isCompact_iff_compactSpace.1 ?_
  rw [coe_integralGL]
  exact O.isCompact_range_generalLinearGroup_map n hO

/-- `GL_n(O)` is commensurated by `GL_n(F)` when `O` is a compact open valuation subring of `F`, so
every double coset of it is a finite union of left cosets. -/
theorem isHeckeTriple_integralGL (hO : IsOpen (O : Set F)) :
    IsHeckeTriple (⊤ : Submonoid (GL n F)) (integralGL O F n) (integralGL O F n) :=
  have := O.compactSpace_integralGL n hO
  .top_of_isCompact_of_isOpen (isCompact_iff_compactSpace.2 this) (O.isOpen_integralGL n hO)

end ValuationSubring

end
