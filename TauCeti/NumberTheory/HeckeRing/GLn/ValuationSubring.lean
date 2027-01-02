/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.Algebra.GroupAction.DiagonalOrbits
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
public import TauCeti.RepresentationTheory.HeckeAlgebra.Level
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Congruence
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LeviProjection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Symmetric
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.FinTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Pair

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
* `Valuation.integralGL_integer_eq`: the integral points over the ring of integers of a
  valuation are those over its valuation subring.
* `ValuationRing.integralGL_valuationSubring_eq`,
  `ValuationRing.exists_inverseTranspose_inv_mem_doubleCoset`: the integral points over a valuation
  ring with fraction field `F` are those over a valuation subring of `F`, so
  `inverseTranspose g⁻¹ ∈ integralGL R F n * g * integralGL R F n` holds over every valuation ring.
* `Valuation.isMulCommutative_heckeAlgebraLevel_integralGL_integer`: the Hecke algebra of level
  `integralGL v.integer F n` over a commutative ring is commutative, for a valuation `v` of `F`.

For a valuation ring `R` with fraction field `K` the file also has:

* `TauCeti.exists_mem_integralGL_mul_mem_blockTriangularGroup`: the Iwasawa decomposition for a
  standard parabolic subgroup, and
  `HeckeRing.GLn.leviSubgroup_mul_unitriangularSubgroup_mul_integralGL_eq_univ`: the same
  decomposition as `GL_m(K) = M N GL_m(R)`, for the parabolic subgroup `M N`.
* `HeckeRing.GLn.range_inclusion_mul_unitriangularSubgroup_mul_integralGL_eq_univ`: the Iwasawa
  decomposition `M = M' (N' ∩ M) M(R)` of a standard Levi subgroup `M`, for a ranking `b'` with a
  finer partition, with Levi subgroup `M'` and block upper unitriangular group `N'`.

For the ring of integers of a valuation the file also has:

* `HeckeRing.GLn.mem_integralGL_integer_iff`, `HeckeRing.GLn.diagGL_mem_integralGL_integer_iff`:
  membership in `integralGL v.integer F n` in terms of the entries.
* `HeckeRing.GLn.diagGL_mul_upperRightHom_mem_center_sup_integralGL_integer_iff`: membership of an
  upper triangular matrix in `Z GL₂(𝒪)`, where `Z` is the centre of `GL₂(F)`;
  `HeckeRing.GLn.inv_mul_mul_mem_center_sup_integralGL_integer_iff` is the same for its conjugates
  by `GL₂(𝒪)`.
* `HeckeRing.GLn.mem_map_iwahori_integer_iff_of_mem_integralGL`,
  `HeckeRing.GLn.mem_center_sup_map_iwahori_integer_iff_of_mem_integralGL`: membership of an element
  of `GL_m(𝒪)` in the Iwahori subgroup `I` and in `Z I`. For `GL₂` the first is
  `HeckeRing.GLn.mem_map_iwahori_integer_fin_two_iff_of_mem_integralGL`.
* `HeckeRing.GLn.map_apply_self_eq_one_of_mem_upperTriangularGroup_of_mem_integralGL_integer`:
  the diagonal entries of an upper triangular matrix in `integralGL v.integer F n` have valuation
  `1`.
* `HeckeRing.GLn.gl2WeylElement_mul_upperRightHom_mem_integralGL_integer_iff`: the matrix
  `!![0, 1; 1, x]` lies in `integralGL v.integer F (Fin 2)` exactly when `x` is integral.
* `Valuation.exists_eq_mul_diagGL_mul_mem_integralGL`, `Valuation.map_eq_of_mul_diagGL_mul_eq`: the
  Iwasawa decomposition, and the uniqueness of the valuations of its diagonal entries.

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
open scoped Pointwise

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

/-- The integral points over a valuation ring `R` with fraction field `F` are the integral points
over the valuation subring of `F` of the valuation defined by `R`. -/
theorem ValuationRing.integralGL_valuationSubring_eq (R F : Type*) [CommRing R] [IsDomain R]
    [ValuationRing R] [Field F] [Algebra R F] [IsFractionRing R F] :
    integralGL (ValuationRing.valuation R F).valuationSubring F n = integralGL R F n :=
  (Valuation.integralGL_integer_eq _).symm.trans
    (ValuationRing.integers R F).range_map_algebraMap_integer

/-- **Gelfand's double-coset condition for `GL_n` over a valuation ring.** Let `R` be a valuation
ring with fraction field `F`. For every `g ∈ GL n F`, the transpose `inverseTranspose g⁻¹` of `g`
lies in the double coset of `g` for `integralGL R F n`. -/
theorem ValuationRing.exists_inverseTranspose_inv_mem_doubleCoset (R : Type*) {F : Type*}
    [CommRing R] [IsDomain R] [ValuationRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    (g : GL n F) :
    ∃ a ∈ integralGL R F n, ∃ b ∈ integralGL R F n, inverseTranspose g⁻¹ = a * g * b := by
  rw [← ValuationRing.integralGL_valuationSubring_eq R F]
  exact ValuationSubring.exists_inverseTranspose_inv_mem_doubleCoset _ g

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

namespace HeckeRing.GLn

open TauCeti

/-- For a valuation `v` of a field `F` with ring of integers `𝒪`, the group `GL_m(𝒪)` consists of
the matrices `g ∈ GL_m(F)` such that the entries of `g` and of `g⁻¹` are integral. -/
theorem mem_integralGL_integer_iff {m F : Type*} [Fintype m] [DecidableEq m] [Field F]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀} {g : GL m F} :
    g ∈ integralGL v.integer F m ↔
      (∀ i j, (g : Matrix m m F) i j ∈ v.integer) ∧ ∀ i j, (g⁻¹ : GL m F) i j ∈ v.integer := by
  rw [integralGL, Algebra.algebraMap_ofSubring]
  exact GeneralLinearGroup.mem_range_map_subtype_iff _

/-- A diagonal matrix lies in `GL_m(𝒪)`, for the ring of integers `𝒪` of a valuation, exactly when
its diagonal entries have valuation `1`. -/
theorem diagGL_mem_integralGL_integer_iff {m F : Type*} [Fintype m] [DecidableEq m] [Field F]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀} {t : m → Fˣ} :
    GeneralLinearGroup.diagonal t ∈ integralGL v.integer F m ↔ ∀ i, v (t i : F) = 1 := by
  have hent (r : m → Fˣ) : (∀ i j, (GeneralLinearGroup.diagonal r : Matrix m m F) i j ∈ v.integer) ↔
      ∀ i, v (r i : F) ≤ 1 := by
    refine ⟨fun h i ↦ by simpa [Valuation.mem_integer_iff] using h i i, fun h i j ↦ ?_⟩
    rw [GeneralLinearGroup.coe_diagonal_apply, diagonal_apply]
    split_ifs
    · exact h i
    · exact zero_mem _
  rw [mem_integralGL_integer_iff, ← map_inv, hent, hent, ← forall_and]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.inv_apply, Units.val_inv_eq_inv_val, map_inv₀,
    inv_le_one₀ (pos_iff_ne_zero.2 (v.ne_zero_iff.2 (t i).ne_zero)), ← le_antisymm_iff]

/-- **The Iwasawa decomposition** for a standard parabolic subgroup of `GL_m(K)`, where `K` is the
fraction field of a valuation ring `R`: every `g` is `k * p` with `k ∈ GL_m(R)` and `p` block upper
triangular. -/
theorem _root_.TauCeti.exists_mem_integralGL_mul_mem_blockTriangularGroup (R : Type*) {K : Type*}
    [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] (b : m → α) (g : GL m K) :
    ∃ k ∈ integralGL R K m, ∃ p ∈ blockTriangularGroup K b, g = k * p := by
  obtain ⟨k, hk⟩ := ValuationRing.exists_mul_map_blockTriangular R b (g⁻¹ : GL m K).val
  exact ⟨GeneralLinearGroup.map (algebraMap R K) k, ⟨k, rfl⟩,
    (g⁻¹ * GeneralLinearGroup.map (algebraMap R K) k)⁻¹,
    inv_mem (mem_blockTriangularGroup_iff.2 hk), by group⟩

/-- The determinant of a matrix in `GL_m(𝒪)`, for the ring of integers `𝒪` of a valuation, has
valuation `1`. -/
theorem valuation_det_eq_one_of_mem_integralGL_integer {m F Γ₀ : Type*} [Fintype m] [DecidableEq m]
    [Field F] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀} {g : GL m F}
    (hg : g ∈ integralGL v.integer F m) : v (g : Matrix m m F).det = 1 := by
  obtain ⟨u, hu⟩ := exists_det_eq_algebraMap_of_mem_integralGL hg
  rw [hu]
  exact (Valuation.integer.integers v).valuation_unit u

/-- For a valuation with ring of integers `𝒪`, an element of `GL_m(𝒪)` lies in the Iwahori subgroup
exactly when its entries below the diagonal lie in the maximal ideal. -/
theorem mem_map_iwahori_integer_iff_of_mem_integralGL {m F Γ₀ : Type*} [Fintype m] [LinearOrder m]
    [Field F] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀} {g : GL m F}
    (hg : g ∈ integralGL v.integer F m) :
    g ∈ (iwahori m v.integer).map (GeneralLinearGroup.map (algebraMap v.integer F)) ↔
      ∀ ⦃i j⦄, j < i → v (g i j) < 1 := by
  rw [v.mem_map_iwahori_integer_iff]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨(mem_integralGL_integer_iff.1 hg).1, h,
    valuation_det_eq_one_of_mem_integralGL_integer hg⟩⟩

/-- For a valuation with ring of integers `𝒪`, an element of `GL₂(𝒪)` lies in the Iwahori subgroup
exactly when its lower left entry lies in the maximal ideal. -/
theorem mem_map_iwahori_integer_fin_two_iff_of_mem_integralGL {F Γ₀ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀} {g : GL (Fin 2) F}
    (hg : g ∈ integralGL v.integer F (Fin 2)) :
    g ∈ (iwahori (Fin 2) v.integer).map (GeneralLinearGroup.map (algebraMap v.integer F)) ↔
      v (g 1 0) < 1 := by
  simp [mem_map_iwahori_integer_iff_of_mem_integralGL hg, Fin.forall_fin_two]

/-- The matrix `!![1, x; 0, 1]` lies in `GL₂(𝒪)`, for the ring of integers `𝒪` of a valuation,
exactly when `x ∈ 𝒪`. -/
theorem upperRightHom_mem_integralGL_integer_iff {F Γ₀ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀} {x : F} :
    (GeneralLinearGroup.upperRightHom x : GL (Fin 2) F) ∈ integralGL v.integer F (Fin 2) ↔
      v x ≤ 1 := by
  rw [mem_integralGL_integer_iff, ← AddChar.map_neg_eq_inv]
  simp [Fin.forall_fin_two, Valuation.mem_integer_iff]

/-- For a valuation `v` with ring of integers `𝒪`, the matrix `diag(1, t₁ / t₀) !![1, x; 0, 1]` lies
in `GL₂(𝒪)` if `v(t₀) = v(t₁)` and `x ∈ 𝒪`. -/
theorem diagGL_one_div_mul_upperRightHom_mem_integralGL_integer {F Γ₀ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀} {t : Fin 2 → Fˣ} {x : F}
    (ht : v (t 0) = v (t 1)) (hx : v x ≤ 1) :
    GeneralLinearGroup.diagonal ![1, t 1 / t 0] * GeneralLinearGroup.upperRightHom x ∈
      integralGL v.integer F (Fin 2) :=
  mul_mem (diagGL_mem_integralGL_integer_iff.2 (by simp [Fin.forall_fin_two, ht]))
    (upperRightHom_mem_integralGL_integer_iff.2 hx)

/-- For a valuation `v` of a field `F` with ring of integers `𝒪`, the matrix
`diag(t₀, t₁) !![1, x; 0, 1]` is a scalar multiple of a matrix in `GL₂(𝒪)` exactly when
`v(t₀) = v(t₁)` and `x ∈ 𝒪`. -/
theorem diagGL_mul_upperRightHom_mem_center_sup_integralGL_integer_iff {F Γ₀ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀} {t : Fin 2 → Fˣ} {x : F} :
    GeneralLinearGroup.diagonal t * GeneralLinearGroup.upperRightHom x ∈
        Subgroup.center (GL (Fin 2) F) ⊔ integralGL v.integer F (Fin 2) ↔
      v (t 0) = v (t 1) ∧ v x ≤ 1 := by
  constructor
  · intro h
    obtain ⟨z, hz, i, hi, h⟩ := Subgroup.mem_sup_of_normal_left.1 h
    rw [GeneralLinearGroup.center_eq_range_scalar] at hz
    obtain ⟨c, rfl⟩ := hz
    have e (a b) : (c : F) * i a b =
        (GeneralLinearGroup.diagonal t * GeneralLinearGroup.upperRightHom x :
          GL (Fin 2) F) a b := by
      rw [← h]
      simp
    have e00 : (c : F) * i 0 0 = t 0 := by simpa [Matrix.mul_apply] using e 0 0
    have e01 : (c : F) * i 0 1 = t 0 * x := by simpa [Matrix.mul_apply] using e 0 1
    have e10 : i 1 0 = 0 := by simpa [Matrix.mul_apply] using e 1 0
    have e11 : (c : F) * i 1 1 = t 1 := by simpa [Matrix.mul_apply] using e 1 1
    -- As `i` is upper triangular, it lies in the Iwahori subgroup, so `i₀₀` and `i₁₁` are units.
    obtain ⟨h0, h01, -, h1⟩ := v.mem_map_iwahori_integer_fin_two_iff.1
      ((mem_map_iwahori_integer_fin_two_iff_of_mem_integralGL hi).2 (by simp [e10]))
    have hx : x * i 0 0 = i 0 1 :=
      mul_left_cancel₀ c.ne_zero (by linear_combination x * e00 - e01)
    refine ⟨by rw [← e00, ← e11, map_mul, map_mul, h0, h1], ?_⟩
    simpa [h0] using (congr_arg v hx).trans_le h01
  · rintro ⟨ht, hx⟩
    rw [diagGL_mul_upperRightHom_eq_scalar_mul]
    exact Subgroup.mul_mem_sup (scalar_mem_center _)
      (diagGL_one_div_mul_upperRightHom_mem_integralGL_integer ht hx)

/-- For a valuation `v` with ring of integers `𝒪` and `k ∈ GL₂(𝒪)`, the conjugate
`k⁻¹ diag(t₀, t₁) !![1, x; 0, 1] k` is a scalar multiple of a matrix in `GL₂(𝒪)` exactly when
`v(t₀) = v(t₁)` and `x ∈ 𝒪`. -/
theorem inv_mul_mul_mem_center_sup_integralGL_integer_iff {F Γ₀ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀} {k : GL (Fin 2) F}
    (hk : k ∈ integralGL v.integer F (Fin 2)) {t : Fin 2 → Fˣ} {x : F} :
    k⁻¹ * (GeneralLinearGroup.diagonal t * GeneralLinearGroup.upperRightHom x) * k ∈
        Subgroup.center (GL (Fin 2) F) ⊔ integralGL v.integer F (Fin 2) ↔
      v (t 0) = v (t 1) ∧ v x ≤ 1 := by
  have hk' := Subgroup.mem_sup_right (S := Subgroup.center (GL (Fin 2) F)) hk
  rw [Subgroup.mul_mem_cancel_right _ hk', Subgroup.mul_mem_cancel_left _ (inv_mem hk'),
    diagGL_mul_upperRightHom_mem_center_sup_integralGL_integer_iff]

/-- For a valuation with ring of integers `𝒪` and the centre `Z` of `GL_m(F)`, an element of
`GL_m(𝒪)` lies in `Z I` exactly when it lies in the Iwahori subgroup `I`. -/
theorem mem_center_sup_map_iwahori_integer_iff_of_mem_integralGL {m F Γ₀ : Type*} [Fintype m]
    [LinearOrder m] [Field F] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀} {g : GL m F}
    (hg : g ∈ integralGL v.integer F m) :
    g ∈ Subgroup.center (GL m F) ⊔
        (iwahori m v.integer).map (GeneralLinearGroup.map (algebraMap v.integer F)) ↔
      g ∈ (iwahori m v.integer).map (GeneralLinearGroup.map (algebraMap v.integer F)) := by
  refine ⟨fun h ↦ ?_, (Subgroup.mem_sup_right ·)⟩
  obtain ⟨z, hz, i, hi, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 h
  have hz' := (Subgroup.mul_mem_cancel_right _ (Subgroup.map_le_range _ _ hi)).1 hg
  refine mul_mem ((mem_map_iwahori_integer_iff_of_mem_integralGL hz').2 fun a b hab ↦ ?_) hi
  obtain ⟨c, hc⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hz
  simp [← hc, hab.ne']

/-- The diagonal entries of an upper triangular matrix in `GL_m(𝒪)`, for the ring of integers `𝒪`
of a valuation, have valuation `1`. -/
theorem map_apply_self_eq_one_of_mem_upperTriangularGroup_of_mem_integralGL_integer
    {m F : Type*} [Fintype m] [LinearOrder m] [Field F] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀} {g : GL m F}
    (hg : g ∈ upperTriangularGroup m F) (hg' : g ∈ integralGL v.integer F m) (i : m) :
    v (g i i) = 1 := by
  obtain ⟨h, h'⟩ := mem_integralGL_integer_iff.1 hg'
  rw [← blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id] at hg
  have h0 := apply_self_ne_zero_of_mem_blockTriangularGroup F hg Function.injective_id i
  have hi := (Valuation.mem_integer_iff ..).1 (h' i i)
  rw [val_inv_apply_self_of_mem_blockTriangularGroup Function.injective_id hg, map_inv₀,
    inv_le_one₀ (pos_iff_ne_zero.2 (v.ne_zero_iff.2 h0))] at hi
  exact ((Valuation.mem_integer_iff ..).1 (h i i)).antisymm hi

/-- For the Weyl element `w` of `GL₂` and `n(x) = !![1, x; 0, 1]`, the matrix
`w n(x) = !![0, 1; 1, x]` lies in `GL₂(𝒪)`, for the ring of integers `𝒪` of a valuation, exactly
when `x ∈ 𝒪`. -/
theorem gl2WeylElement_mul_upperRightHom_mem_integralGL_integer_iff {F : Type*} [Field F]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀} {x : F} :
    GL2WeylElement F * GeneralLinearGroup.upperRightHom x ∈ integralGL v.integer F (Fin 2) ↔
      x ∈ v.integer := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · simpa [Matrix.mul_apply, GeneralLinearGroup.upperRightHom] using
      (mem_integralGL_integer_iff.1 h).1 1 1
  · rw [gl2WeylElement_eq_permutationGL_swap, upperRightHom_eq_transvectionUnit]
    exact mul_mem (permutationGL_mem_integralGL _)
      (transvectionUnit_algebraMap_mem_integralGL _ (⟨x, hx⟩ : v.integer))

/-- **The Iwasawa decomposition** `GL_m(F) = N T GL_m(𝒪)` for the ring of integers `𝒪` of a
valuation of a field `F`: every `g` is `u * t * k` with `u` upper unitriangular, `t` diagonal and
`k ∈ GL_m(𝒪)`. -/
theorem _root_.Valuation.exists_eq_mul_diagGL_mul_mem_integralGL {m F : Type*} [Fintype m]
    [LinearOrder m] [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    (g : GL m F) :
    ∃ u ∈ upperUnitriangularGroup m F, ∃ t : m → Fˣ, ∃ k ∈ integralGL v.integer F m,
      g = u * GeneralLinearGroup.diagonal t * k := by
  obtain ⟨u, hu, t, σ, k, ⟨k, -, rfl⟩, h⟩ :=
    exists_eq_mul_diagGL_mul_permutationGL_mul v.valuationSubring g
  refine ⟨u, hu, t, permutationGL σ * _, mul_mem (⟨permutationGL σ, map_permutationGL _ σ⟩) ?_,
    by rw [h, mul_assoc _ (permutationGL σ)]⟩
  rw [v.integralGL_integer_eq]
  exact ⟨k, rfl⟩

/-- **The Iwasawa decomposition for a standard parabolic subgroup**: `GL_m(F) = M N GL_m(R)` for a
valuation ring `R` with fraction field `F`, where `M` and `N` are the groups of block diagonal and
of block upper unitriangular matrices for a ranking `b` of the indices. -/
theorem leviSubgroup_mul_unitriangularSubgroup_mul_integralGL_eq_univ {m α F R : Type*} [Fintype m]
    [DecidableEq m] [LinearOrder α] [CommRing R] [IsDomain R] [ValuationRing R] [Field F]
    [Algebra R F] [IsFractionRing R F] (b : m → α) :
    (leviSubgroup b F : Set (GL m F)) * (unitriangularSubgroup b F : Set (GL m F)) *
      (integralGL R F m : Set (GL m F)) = Set.univ := by
  rw [← coe_blockTriangularGroup_eq_mul]
  refine Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨k, hk, p, hp, h⟩ := exists_mem_integralGL_mul_mem_blockTriangularGroup R b g⁻¹
  exact Set.mem_mul.2 ⟨p⁻¹, inv_mem hp, k⁻¹, inv_mem hk, by rw [← _root_.mul_inv_rev, ← h, inv_inv]⟩

/-- **The Iwasawa decomposition in a standard Levi subgroup**: `M = M' (N' ∩ M) M(R)` for a
valuation ring `R` with fraction field `F`, where `M` and `M'` are the groups of block diagonal
matrices for a labelling `b` of the indices and for a ranking `b'` with a finer partition, `N'` is
the group of block upper unitriangular matrices for `b'` and `M(R) = M ∩ GL_m(R)`. -/
theorem range_inclusion_mul_unitriangularSubgroup_mul_integralGL_eq_univ {m α β F R : Type*}
    [Fintype m] [DecidableEq m] [LinearOrder β] [CommRing R] [IsDomain R] [ValuationRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] {b : m → α} {b' : m → β}
    (h : ∀ i j, b' i = b' j → b i = b j) :
    Set.range (Subgroup.inclusion (leviSubgroup_le_of_eq_imp_eq (R := F) h)) *
        ((unitriangularSubgroup b' F).subgroupOf (leviSubgroup b F) : Set (leviSubgroup b F)) *
      ((integralGL R F m).subgroupOf (leviSubgroup b F) : Set (leviSubgroup b F)) = Set.univ := by
  -- Order the labels of `b`, and refine `b` to a ranking `c` with the partition of `b'`.
  let _ : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  let c : m → α ×ₗ β := fun i ↦ toLex (b i, b' i)
  have hc (i j : m) (hij : b i < b j) : c i < c j := Prod.Lex.toLex_lt_toLex.2 (.inl hij)
  have hcb' : leviSubgroup c F ≤ leviSubgroup b' F :=
    leviSubgroup_le_of_eq_imp_eq fun i j hij ↦ congrArg (fun x ↦ (ofLex x).2) hij
  refine Set.eq_univ_of_forall fun g ↦ ?_
  -- Write `g = d * n * k` for `c`, and split off the part `n₂` of `n` in the radical for `b`.
  obtain ⟨_, hdn, k, hk, hg⟩ := Set.mem_mul.1
    ((leviSubgroup_mul_unitriangularSubgroup_mul_integralGL_eq_univ (R := R) c).superset
      (Set.mem_univ (g : GL m F)))
  obtain ⟨d, hd, n, hn, rfl⟩ := Set.mem_mul.1 hdn
  obtain ⟨n₁, hn₁, n₂, hn₂, rfl⟩ := Set.mem_mul.1 ((coe_unitriangularSubgroup_eq_mul hc).subset hn)
  obtain ⟨hn₁c, hn₁M⟩ := Subgroup.mem_inf.1 hn₁
  have hdM := leviSubgroup_le_of_eq_imp_eq h (hcb' hd)
  have hn₁' : n₁ ∈ unitriangularSubgroup b' F := by
    rw [mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le] at hn₁c ⊢
    intro i j hij
    by_cases hb : b i = b j
    · exact hn₁c i j (Prod.Lex.toLex_le_toLex.2 (.inr ⟨hb.symm, hij⟩))
    · rw [(mem_leviSubgroup b).1 hn₁M i j hb, one_apply_ne (ne_of_apply_ne b hb)]
  -- As `g⁻¹ d n₁` is block diagonal and `g⁻¹ d n₁ n₂ = k⁻¹` is integral, so is `g⁻¹ d n₁`.
  have hint : (g : GL m F)⁻¹ * (d * n₁) ∈ integralGL R F m := by
    refine mem_range_generalLinearGroupMap_of_mul_mem_of_mem_leviSubgroup
      (mul_mem (inv_mem g.property) (mul_mem hdM hn₁M)) hn₂ ?_
    convert inv_mem hk using 1
    rw [← hg]
    group
  refine Set.mem_mul.2 ⟨_, Set.mul_mem_mul (Set.mem_range_self ⟨d, hcb' hd⟩)
    (show ⟨n₁, hn₁M⟩ ∈ _ from Subgroup.mem_subgroupOf.2 hn₁'), _, ?_, mul_inv_cancel_left _ g⟩
  simpa [Subgroup.mem_subgroupOf, mul_assoc] using inv_mem hint

/-- **Uniqueness in the Iwasawa decomposition** `GL_m(F) = N T GL_m(𝒪)` for the ring of integers `𝒪`
of a valuation of a field `F`: the valuations of the entries of the diagonal factor are determined
by the matrix. -/
theorem _root_.Valuation.map_eq_of_mul_diagGL_mul_eq {m F : Type*} [Fintype m] [LinearOrder m]
    [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    {u u' k k' : GL m F} {t t' : m → Fˣ} (hu : u ∈ upperUnitriangularGroup m F)
    (hu' : u' ∈ upperUnitriangularGroup m F) (hk : k ∈ integralGL v.integer F m)
    (hk' : k' ∈ integralGL v.integer F m)
    (h : u * GeneralLinearGroup.diagonal t * k = u' * GeneralLinearGroup.diagonal t' * k') (i : m) :
    v (t i : F) = v (t' i : F) := by
  wlog hle : v (t' i : F) ≤ v (t i : F) generalizing u u' k k' t t'
  · exact (this hu' hu hk' hk h.symm (le_of_not_ge hle)).symm
  refine le_antisymm ?_ hle
  -- The matrix `t'⁻¹ (u'⁻¹ u) t` lies in `GL_m(𝒪)` and has the diagonal entries `tᵢ / t'ᵢ`.
  have hmem : GeneralLinearGroup.diagonal t'⁻¹ * (u'⁻¹ * u) * GeneralLinearGroup.diagonal t ∈
      integralGL v.integer F m := by
    convert mul_mem hk' (inv_mem hk) using 1
    rw [map_inv, eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul, mul_assoc,
      inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc, h]
  have hui : ((u'⁻¹ * u : GL m F) : Matrix m m F) i i = 1 :=
    ((isUpperUnitriangular_iff _).1
      (UpperUnitriangularGroup.mem_iff.1 (mul_mem (inv_mem hu') hu))).2 i
  have hint := (Valuation.mem_integer_iff ..).1 ((mem_integralGL_integer_iff.1 hmem).1 i i)
  rwa [Units.val_mul, Units.val_mul _ (u'⁻¹ * u), GeneralLinearGroup.coe_diagonal_apply,
    GeneralLinearGroup.coe_diagonal_apply, mul_diagonal, diagonal_mul, hui, mul_one,
    Pi.inv_apply, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
    inv_mul_le_one₀ (pos_iff_ne_zero.2 (v.ne_zero_iff.2 (t' i).ne_zero))] at hint

end HeckeRing.GLn

end
