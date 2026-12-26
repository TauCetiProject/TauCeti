/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Zeta
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.EulerProduct
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles

import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.LinearAlgebra.LinearIndependent.Restrict
import TauCeti.LinearAlgebra.Matrix.CokernelIndex
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.LinearAlgebra.Matrix.VanishingForms
import TauCeti.LinearAlgebra.Pi.Map
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.EulerProduct.Bound
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.Topology.Algebra.Matrix.SpanCol
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Lattices in the finite adeles of a number field and sums over their sublattices

Let `E` be a number field, `𝔸_f` its finite adeles, `Ô` the integral ones and `κ` a finite set.
An `Ô`-submodule `L` of `𝔸_f^κ` is a *lattice of rank `r`* if it is the `Ô`-span of the columns of
`B = x a`, with `x` a `κ × r` matrix over `E` with independent columns and `a ∈ GL_r(𝔸_f)`
(`NumberField.FiniteAdeleRing.IsLatticeOfRank`).

* **Sublattices of finite index.** An `Ô`-submodule `M` of finite index of a lattice `L` of rank
  `r` is a lattice of rank `r` (`NumberField.FiniteAdeleRing.IsLatticeOfRank.of_le`). In the
  coordinates of a basis `B` of `L`, `M` is a submodule of finite index of `Ô^r`; since the ideals
  of finite index of `Ô` are principal, it is the image of a lower triangular matrix `A` with
  `[Ô^r : M] = ∏ᵢ [Ô : (A i i)] = [det A]` (`NumberField.FiniteAdeleRing.exists_span_col_mul_eq`),
  so `B A` is a basis of `M`.
* **Lattices spanned by invertible matrices.** For `w ∈ GL_n(𝔸_f)`, the `Ô`-span `w Ôⁿ` of the
  columns of `w` is open and compact in `𝔸_fⁿ`, and every submodule of finite index of it is
  `w a Ôⁿ` with `[det a]` the index
  (`NumberField.FiniteAdeleRing.exists_span_col_mul_eq_of_gl`). For integral `u`,
  `[Ôⁿ : u Ôⁿ] = [det u]` (`NumberField.FiniteAdeleRing.genIndex_det_eq_relIndex`).
* **Sums over sublattices.** `∑_{M ⊂ L} [L : M]^(-(r+μ)) ≤ ζ_Ô(μ)^r` over the submodules of finite
  index of a lattice of rank `r`, with `ζ_Ô(μ) = ∑_I [Ô : I]^(-μ)` over the ideals of finite index
  (`NumberField.FiniteAdeleRing.IsLatticeOfRank.submoduleZeta_le`). This follows from
  `Module.submoduleZeta_pi_le` together with
  `IsDedekindDomain.FiniteAdeleRing.isPrincipal_of_cardQuot_ne_zero`.
* **Sums over sublattices by the count of sublattices.** The coordinates in a basis identify `L`
  with `Ô^r` (`NumberField.FiniteAdeleRing.IsLatticeOfRank.nonempty_linearEquiv`), so
  `∑_{M ⊂ L} [L : M]^(-s)` is the Euler product over the finite places `v` of `E` of the sums over
  the submodules of finite index of `𝒪_v^r`
  (`NumberField.FiniteAdeleRing.IsLatticeOfRank.submoduleZeta_eq_iSup_prod`). Over the discrete
  valuation ring `𝒪_v` there are at most `N(v)^(e r)` submodules of colength `e` in `𝒪_v^r`, which
  bounds the Euler factors and gives `∑_{M ⊂ L} [L : M]^(-(r+μ)) ≤ ζ_Ô(μ)`
  (`NumberField.FiniteAdeleRing.IsLatticeOfRank.submoduleZeta_add_le`).
* **Forms vanishing on a sublattice.** If `det A` and `d` are units of `𝔸_f`, at most
  `[det A]·[d]^l` integral forms, pairwise incongruent modulo `d`, vanish modulo `d` on a
  sublattice with basis `m A` of a direct summand of corank `l` with basis `m`
  (`Matrix.encard_le_of_vecMul_eq_smul`,
  `NumberField.FiniteAdeleRing.finite_and_ncard_le_genIndex_of_vecMul_eq_smul`).

The discriminant of a lattice, for a CM field, is in
`TauCeti.NumberTheory.NumberField.CMField.AdelicLattice`.

## Main declarations

* `NumberField.FiniteAdeleRing.exists_range_mulVecLin_eq_and_genIndex_det_eq_cardQuot`: a
  submodule `N` of finite index of `Ô^ι` is `A Ô^ι` for a square matrix `A` over `Ô` with
  `[det A] = [Ô^ι : N]`.
* `NumberField.FiniteAdeleRing.cardQuot_range_mulVecLin_eq_genIndex_det`: `[Ô^n : C Ô^n] = [det C]`
  for a square matrix `C` over `Ô` (both sides `0` when `det C` is not a unit of `𝔸_f`).
* `NumberField.FiniteAdeleRing.relIndex_comap_mulVecLin_eq_genIndex_det`: for integral `F`, `k`,
  `L` with `F = k (L F)`, the index of `Ô^α` in `{y : F y ∈ Ô^ν}` is `[det (L F)]`.
* `NumberField.FiniteAdeleRing.exists_span_col_mul_eq`: a submodule of finite index of the span of
  the columns of `B` is spanned by the columns of `B A`, with `[det A]` its index.
* `NumberField.FiniteAdeleRing.IsLatticeOfRank`: lattices of rank `r` in `𝔸_f^κ`.
* `NumberField.FiniteAdeleRing.IsLatticeOfRank.map_mulVecLin`: a matrix over `E` with injective
  `mulVec` maps lattices of rank `r` to lattices of rank `r`.
* `NumberField.FiniteAdeleRing.IsLatticeOfRank.of_le`: sublattices of finite index.
* `NumberField.FiniteAdeleRing.IsLatticeOfRank.submoduleZeta_le`: the bound on sums over
  sublattices.
* `NumberField.FiniteAdeleRing.IsLatticeOfRank.submoduleZeta_add_le`: the sharper bound
  `∑_{M ⊂ L} [L : M]^(-(r+μ)) ≤ ζ_Ô(μ)`.
* `NumberField.FiniteAdeleRing.IsLatticeOfRank.nonempty_linearEquiv`: a lattice of rank `r` is
  isomorphic to `Ô^r`.
* `NumberField.FiniteAdeleRing.IsLatticeOfRank.submoduleZeta_eq_iSup_prod`: the Euler product of
  the sums over sublattices.
* `NumberField.FiniteAdeleRing.exists_span_col_mul_eq_of_gl`: the submodules of finite index of
  the `Ô`-span of the columns of `w ∈ GL_n(𝔸_f)` are spanned by the columns of `w a`, with
  `[det a]` the index.
* `NumberField.FiniteAdeleRing.genIndex_det_eq_relIndex`: `[det u] = [Ôⁿ : u Ôⁿ]` for an integral
  `u ∈ GL_n(𝔸_f)`; more generally
  `NumberField.FiniteAdeleRing.genIndex_det_eq_relIndex_span_col_mul`:
  `[det u] = [B Ôⁿ : B u Ôⁿ]` for `B` injective, and
  `NumberField.FiniteAdeleRing.genIndex_pow_card_eq_relIndex_span_col_smul`:
  `[d] ^ n = [B Ôⁿ : d B Ôⁿ]` for an integral idele `d`.
* `NumberField.FiniteAdeleRing.finite_and_ncard_le_genIndex_of_vecMul_eq_smul`: if `det A` and
  `d` are units of `𝔸_f`, at most `[det A] [d] ^ l` integral forms, pairwise incongruent modulo
  `d`, vanish modulo `d` on the sublattice with basis `m A` of a direct summand of corank `l` with
  basis `m`.
* `NumberField.FiniteAdeleRing.IsLatticeOfRank.relIndex_ne_zero`: a lattice of rank `r` inside a
  lattice of rank `r` has finite index.
* `NumberField.FiniteAdeleRing.IsLatticeOfRank.of_le_of_le`: an `Ô`-submodule between two lattices
  of rank `r` is a lattice of rank `r`; in particular
  (`NumberField.FiniteAdeleRing.IsLatticeOfRank.of_le_of_col_mem`) an `Ô`-submodule of a lattice
  of rank `r` that contains the columns of `x a`, with `x` over `E`.

## References

* E. Hey, *Analytische Zahlentheorie in Systemen hyperkomplexer Zahlen*, Dissertation,
  Göttingen, 1929.

## Attribution

Adapted from the file `src/New/Spanning/RemainingTerms/Discriminants.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC):

* `NumberField.FiniteAdeleRing.IsLatticeOfRank` from `New.Filling.IsLatticeOfRank`;
* `NumberField.FiniteAdeleRing.IsLatticeOfRank.of_le` from (the first half of)
  `New.Filling.IsLatticeOfRank.of_le_and_discriminant_eq_mul_index`;
* `NumberField.FiniteAdeleRing.IsLatticeOfRank.submoduleZeta_le` from
  `New.Filling.IsLatticeOfRank.tsum_submoduleIndex_inv_pow_le`.

`NumberField.FiniteAdeleRing.IsLatticeOfRank.map_mulVecLin` is adapted from
`New.Filling.IsLatticeOfRank.map_of_hasLeftInv` in the same file of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis); there `η` is square with a left
inverse, here it may be rectangular with injective `mulVec`.

`NumberField.FiniteAdeleRing.finite_and_ncard_le_genIndex_of_vecMul_eq_smul` is adapted from
`New.Filling.encard_le_of_vecMul_mem_smul` in
`src/New/Spanning/RemainingTerms/LatticesOfCorank.lean` of grh-lean (commit `72fead1`); there
the basis `m` is a primitive matrix over `𝔸_f`, here its extension `U ∈ GL_κ(Ô)` is given.

`NumberField.FiniteAdeleRing.genIndex_det_eq_relIndex_span_col_mul` and
`NumberField.FiniteAdeleRing.genIndex_pow_card_eq_relIndex_span_col_smul` are adapted from
`New.Filling.submoduleIndex_colLattice_mul` and `New.Filling.submoduleIndex_smul_saturatedLattice`
in `src/New/Spanning/RemainingTerms/FrameParts.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright
2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean); there `B` has a left
inverse and spans a saturated lattice.

`NumberField.FiniteAdeleRing.IsLatticeOfRank.relIndex_ne_zero`,
`NumberField.FiniteAdeleRing.IsLatticeOfRank.of_le_of_le` and
`NumberField.FiniteAdeleRing.IsLatticeOfRank.of_le_of_col_mem` are adapted from the finiteness
part of `New.Filling.sublatticeDiscriminant_mul_index_sq_le` in
`src/New/Spanning/RemainingTerms/SiegelLemma.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (same license and lineage); there the larger lattice is a saturated lattice and the
smaller one is spanned by the columns of `x w` with `x` over `E` in the subspace.

In grh-lean `E` is a CM field containing a primitive root of unity of order `5040`; nothing here
needs either assumption.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open Matrix
open scoped NumberField.AdeleRing

namespace NumberField.FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] {κ : Type*} {r : ℕ}

/-- The `Ô`-linear map `Ô^r → 𝔸_f^κ` sending `c` to `∑ⱼ cⱼ Bⱼ`, for the columns `Bⱼ` of `B`. -/
private abbrev colMap (B : Matrix κ (Fin r) 𝔸ᶠ[E]) :
    (Fin r → integralAdeles (𝓞 E) E) →ₗ[integralAdeles (𝓞 E) E] κ → 𝔸ᶠ[E] :=
  Fintype.linearCombination (integralAdeles (𝓞 E) E) B.col

private theorem range_colMap (B : Matrix κ (Fin r) 𝔸ᶠ[E]) :
    LinearMap.range (colMap B) =
      Submodule.span (integralAdeles (𝓞 E) E) (Set.range B.col) :=
  Fintype.range_linearCombination _ _

private theorem colMap_col (B : Matrix κ (Fin r) 𝔸ᶠ[E])
    (A : Matrix (Fin r) (Fin r) (integralAdeles (𝓞 E) E)) (j : Fin r) :
    colMap B (A.col j) = (B * A.map (algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E])).col j := by
  rw [Matrix.linearCombination_col_eq_mulVec, Matrix.col_mul_eq_mulVec_col, Matrix.col_map,
    Function.comp_def]

/-- In the coordinates of `B`, the columns of `B A` span the image of the columns of `A`. -/
private theorem map_colMap_span_col (B : Matrix κ (Fin r) 𝔸ᶠ[E])
    (A : Matrix (Fin r) (Fin r) (integralAdeles (𝓞 E) E)) :
    (LinearMap.range A.mulVecLin).map (colMap B) =
      Submodule.span (integralAdeles (𝓞 E) E)
        (Set.range (B * A.map (algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E])).col) := by
  rw [Matrix.range_mulVecLin, Submodule.map_span, ← Set.range_comp]
  congr 2
  exact funext (colMap_col B A)

/-- `exists_range_mulVecLin_eq_and_genIndex_det_eq_cardQuot` for `Fin r`, through a lower
triangular basis. -/
private theorem exists_range_mulVecLin_eq_and_genIndex_det_eq_cardQuot_fin
    {N : Submodule (integralAdeles (𝓞 E) E) (Fin r → integralAdeles (𝓞 E) E)}
    (hN : N.cardQuot ≠ 0) :
    ∃ A : Matrix (Fin r) (Fin r) (integralAdeles (𝓞 E) E), LinearMap.range A.mulVecLin = N ∧
      IsUnit (A.map (algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E])).det ∧
      genIndex E (A.map (algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E])).det = N.cardQuot := by
  obtain ⟨A, hA_tri, hA_range, hA_index⟩ :=
    Submodule.exists_isLowerTriangular_range_mulVecLin_eq
      (fun I hI ↦ isPrincipal_of_cardQuot_ne_zero hI) _ hN
  have h_entry (i : Fin r) : (Ideal.span {A i i}).cardQuot ≠ 0 :=
    Finset.prod_ne_zero_iff.1 (hA_index ▸ hN) i (Finset.mem_univ i)
  have h_det : (A.map (algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E])).det =
      ∏ i, algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E] (A i i) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_of_isLowerTriangular _ hA_tri, map_prod]
  refine ⟨A, hA_range, ?_, ?_⟩
  · rw [h_det]
    exact IsUnit.prod_univ_iff.2 fun i ↦ isUnit_coe_of_cardQuot_span_singleton_ne_zero (h_entry i)
  · rw [h_det, map_prod, hA_index, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ ↦
      genIndex_eq_cardQuot (isUnit_coe_of_cardQuot_span_singleton_ne_zero (h_entry i))

/-- **A basis of a submodule of finite index of `Ô^ι`.** For a finite type `ι`, an `Ô`-submodule
`N` of finite index of `Ô^ι` is the image of a square matrix `A` over `Ô` whose determinant is a
unit of `𝔸_f`, with `[det A] = [Ô^ι : N]`. -/
theorem exists_range_mulVecLin_eq_and_genIndex_det_eq_cardQuot {ι : Type*} [Fintype ι]
    [DecidableEq ι] {N : Submodule (integralAdeles (𝓞 E) E) (ι → integralAdeles (𝓞 E) E)}
    (hN : N.cardQuot ≠ 0) :
    ∃ A : Matrix ι ι (integralAdeles (𝓞 E) E), LinearMap.range A.mulVecLin = N ∧
      IsUnit (A.map (algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E])).det ∧
      genIndex E (A.map (algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E])).det = N.cardQuot := by
  -- transport `N` to `Ô^(Fin #ι)` along `e = Fintype.equivFin ι`, and transport the basis back
  set e := Fintype.equivFin ι
  set φ := LinearEquiv.funCongrLeft (integralAdeles (𝓞 E) E) (integralAdeles (𝓞 E) E) e.symm
  obtain ⟨A, hA_range, hA_unit, hA_index⟩ :=
    exists_range_mulVecLin_eq_and_genIndex_det_eq_cardQuot_fin (N := N.map φ.toLinearMap)
      (by rwa [Submodule.cardQuot_map_equiv])
  have h_det : ((reindex e.symm e.symm A).map
      (algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E])).det =
      (A.map (algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E])).det := by
    rw [← reindex_map, det_reindex_self]
  refine ⟨reindex e.symm e.symm A, ?_, h_det ▸ hA_unit, ?_⟩
  · rw [mulVecLin_reindex, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearEquiv.range _), hA_range, Equiv.symm_symm, ← Submodule.map_comp]
    -- `funCongrLeft e` inverts `φ = funCongrLeft e.symm`
    rw [← LinearEquiv.coe_trans, ← LinearEquiv.funCongrLeft_comp, Equiv.self_trans_symm,
      LinearEquiv.funCongrLeft_id, LinearEquiv.refl_toLinearMap, Submodule.map_id]
  · rw [h_det, hA_index, Submodule.cardQuot_map_equiv]

/-- **The index of the image of a square matrix over `Ô`.** For a square matrix `C` over the
integral finite adeles `Ô`, indexed by a finite type `n`, the index of the image `C Ô^n` in `Ô^n` is
the generalised index of `det C`; both sides are `0` when `det C` is not a unit of the finite
adeles. -/
theorem cardQuot_range_mulVecLin_eq_genIndex_det {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n (integralAdeles (𝓞 E) E)} :
    ((LinearMap.range C.mulVecLin).cardQuot : ℚ) =
      genIndex E (C.map (algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E])).det := by
  set ι := algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E]
  have hι : Function.Injective ι :=
    FaithfulSMul.algebraMap_injective (integralAdeles (𝓞 E) E) 𝔸ᶠ[E]
  have hdet : (C.map ι).det = ι C.det := by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  by_cases h0 : (LinearMap.range C.mulVecLin).cardQuot = 0
  · -- infinite index: a unit determinant would make the index finite
    rw [h0, Nat.cast_zero, eq_comm, genIndex_eq_zero_iff]
    exact fun hC ↦ Matrix.cardQuot_range_mulVecLin_ne_zero
      (cardQuot_span_singleton_ne_zero (by rwa [hdet] at hC)) h0
  obtain ⟨A, hA_range, hA_unit, hA_index⟩ :=
    exists_range_mulVecLin_eq_and_genIndex_det_eq_cardQuot h0
  -- `A = C V` and `C = A U`; `det C` is a unit as `det A` is, so `V U = 1`.
  obtain ⟨U, hU⟩ := exists_mul_eq_of_range_le fun j ↦ hA_range ▸ col_mem_range_mulVecLin C j
  obtain ⟨V, hV⟩ := exists_mul_eq_of_range_le fun j ↦ hA_range.symm ▸ col_mem_range_mulVecLin A j
  have hC : IsUnit (C.map ι).det :=
    isUnit_of_mul_isUnit_left (by rwa [← det_mul, ← Matrix.map_mul, hV])
  have hVU : V * U = 1 := by
    refine Matrix.map_injective hι ?_
    dsimp only
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero ι) (map_one ι)]
    refine ((Matrix.isUnit_iff_isUnit_det _).2 hC).mul_left_cancel ?_
    rw [Matrix.mul_one, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.mul_assoc, hV, hU]
  rw [← hA_index, ← hV, Matrix.map_mul, det_mul, map_mul, genIndex_det_map_eq_one hVU, mul_one]

/-- **The index of the integral vectors in the preimage of `Ô^ν`.** Let `F` and `k` be `ν × α`
matrices and `L` an `α × ν` matrix over `𝔸_f`, all with entries in `Ô`, with `F = k (L F)` and
`det (L F)` a unit. Then the index of the integral vectors `Ô^α` in `{y : F y ∈ Ô^ν}` is
`[det (L F)]`: that set is `{y : (L F) y ∈ Ô^α}`, and `L F` is the image of a square matrix `C`
over `Ô`, with `[Ô^α : C Ô^α] = [det C]`. -/
theorem relIndex_comap_mulVecLin_eq_genIndex_det {ν α : Type*} [Fintype ν] [Fintype α]
    [DecidableEq α] {F k : Matrix ν α 𝔸ᶠ[E]} {L : Matrix α ν 𝔸ᶠ[E]}
    (hk : ∀ i j, k i j ∈ integralAdeles (𝓞 E) E) (hL : ∀ i j, L i j ∈ integralAdeles (𝓞 E) E)
    (hF : ∀ i j, F i j ∈ integralAdeles (𝓞 E) E) (hFk : F = k * (L * F))
    (hC : IsUnit (L * F).det) :
    ((piIntegralAdeles (𝓞 E) E α).relIndex
      ((piIntegralAdeles (𝓞 E) E ν).comap F.mulVecLin.toAddMonoidHom) : ℚ) =
      genIndex E (L * F).det := by
  obtain ⟨C, hC_eq⟩ := Subalgebra.exists_map_algebraMap_eq (mul_apply_mem hL hF)
  -- `{y : F y integral} = {y : (L F) y integral}`, as `F = k (L F)` with `k` and `L` integral
  have h_Y : (LinearMap.range ((Algebra.linearMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E]).compLeft ν)).comap
      (F.mulVecLin.restrictScalars (integralAdeles (𝓞 E) E)) =
      (LinearMap.range ((Algebra.linearMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E]).compLeft α)).comap
        ((L * F).mulVecLin.restrictScalars (integralAdeles (𝓞 E) E)) := by
    ext y
    simp only [Submodule.mem_comap, LinearMap.restrictScalars_apply, mulVecLin_apply,
      Subalgebra.mem_range_compLeft_algebraLinearMap_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← mulVec_mulVec]
      exact mulVec_apply_mem hL h
    · rw [hFk, ← mulVec_mulVec]
      exact mulVec_apply_mem hk h
  -- the comap of `Ô^ν` along `F` is the underlying subgroup of the comap of the `Ô`-module `Ô^ν`
  have h_comap : (piIntegralAdeles (𝓞 E) E ν).comap F.mulVecLin.toAddMonoidHom =
      ((LinearMap.range ((Algebra.linearMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E]).compLeft ν)).comap
        (F.mulVecLin.restrictScalars (integralAdeles (𝓞 E) E))).toAddSubgroup := by
    ext y
    rw [AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
      ← Submodule.mem_toAddSubgroup, toAddSubgroup_range_compLeft_algebraLinearMap,
      LinearMap.toAddMonoidHom_coe, LinearMap.restrictScalars_apply]
  rw [h_comap, h_Y, ← toAddSubgroup_range_compLeft_algebraLinearMap, ← hC_eq,
    relIndex_comap_mulVecLin_map_eq_cardQuot
      (FaithfulSMul.algebraMap_injective (integralAdeles (𝓞 E) E) 𝔸ᶠ[E]) (hC_eq ▸ hC),
    cardQuot_range_mulVecLin_eq_genIndex_det]

/-- Let `B` be a matrix over the finite adeles, and `M` an `Ô`-submodule of finite index of the
`Ô`-span of its columns. Then `M` is spanned by the columns of `B A` for a
square matrix `A` with invertible determinant, and `[det A]` is the index of `M`. -/
theorem exists_span_col_mul_eq {B : Matrix κ (Fin r) 𝔸ᶠ[E]}
    {M : Submodule (integralAdeles (𝓞 E) E) (κ → 𝔸ᶠ[E])}
    (hM : M ≤ Submodule.span (integralAdeles (𝓞 E) E) (Set.range B.col))
    (h_index : M.toAddSubgroup.relIndex
      (Submodule.span (integralAdeles (𝓞 E) E) (Set.range B.col)).toAddSubgroup ≠ 0) :
    ∃ A : Matrix (Fin r) (Fin r) 𝔸ᶠ[E], IsUnit A.det ∧
      Submodule.span (integralAdeles (𝓞 E) E) (Set.range (B * A).col) = M ∧
      genIndex E A.det = M.toAddSubgroup.relIndex
        (Submodule.span (integralAdeles (𝓞 E) E) (Set.range B.col)).toAddSubgroup := by
  -- Pull `M` back to `Ô^r` along the coordinates of `B` and take a triangular basis there.
  have h_comap : (M.comap (colMap B)).cardQuot = M.toAddSubgroup.relIndex
      (Submodule.span (integralAdeles (𝓞 E) E) (Set.range B.col)).toAddSubgroup := by
    rw [← range_colMap]
    exact M.toAddSubgroup.index_comap (colMap B).toAddMonoidHom
  obtain ⟨A, hA_range, hA_unit, hA_index⟩ :=
    exists_range_mulVecLin_eq_and_genIndex_det_eq_cardQuot (h_comap.trans_ne h_index)
  refine ⟨A.map (algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E]), hA_unit, ?_, by rw [hA_index, h_comap]⟩
  rw [← map_colMap_span_col, hA_range, Submodule.map_comap_eq_self (range_colMap B ▸ hM)]

/-- `Ô^r` maps onto the `Ô`-span of the columns of `B`, so the sums over the submodules of finite
index of that span are at most those of `Ô^r`. -/
private theorem submoduleZeta_span_col_le (B : Matrix κ (Fin r) 𝔸ᶠ[E]) (s : ℕ) :
    Module.submoduleZeta (integralAdeles (𝓞 E) E)
        (Submodule.span (integralAdeles (𝓞 E) E) (Set.range B.col)) s ≤
      Module.submoduleZeta (integralAdeles (𝓞 E) E) (Fin r → integralAdeles (𝓞 E) E) s := by
  have h_surj : Function.Surjective ((colMap B).codRestrict _ fun c ↦
      range_colMap B ▸ LinearMap.mem_range_self (colMap B) c) := by
    rintro ⟨y, hy⟩
    obtain ⟨c, rfl⟩ := (range_colMap B ▸ hy : y ∈ LinearMap.range (colMap B))
    exact ⟨c, rfl⟩
  exact Module.submoduleZeta_le_of_surjective h_surj s

/-- An `Ô`-submodule `L` of `𝔸_f^κ` is a **lattice of rank `r`** if it is the `Ô`-span of the
columns of `x a`, where `x` is a `κ × r` matrix over the number field `E` with independent columns
(of rank `r`) and `a ∈ GL_r(𝔸_f)`. -/
def IsLatticeOfRank (r : ℕ) (L : Submodule (integralAdeles (𝓞 E) E) (κ → 𝔸ᶠ[E])) : Prop :=
  ∃ (x : Matrix κ (Fin r) E) (a : GL (Fin r) 𝔸ᶠ[E]), LinearIndependent E x.col ∧
    Submodule.span (integralAdeles (𝓞 E) E)
      (Set.range (x.map (algebraMap E 𝔸ᶠ[E]) * (a : Matrix (Fin r) (Fin r) 𝔸ᶠ[E])).col) = L

theorem isLatticeOfRank_iff {L : Submodule (integralAdeles (𝓞 E) E) (κ → 𝔸ᶠ[E])} :
    IsLatticeOfRank r L ↔ ∃ (x : Matrix κ (Fin r) E) (a : GL (Fin r) 𝔸ᶠ[E]),
      LinearIndependent E x.col ∧ Submodule.span (integralAdeles (𝓞 E) E)
        (Set.range (x.map (algebraMap E 𝔸ᶠ[E]) * (a : Matrix (Fin r) (Fin r) 𝔸ᶠ[E])).col) = L :=
  Iff.rfl

/-- The `Ô`-span of the columns of `x a`, for `x` over `E` with independent columns and
`a ∈ GL_r(𝔸_f)`, is a lattice of rank `r`. -/
theorem isLatticeOfRank_span_col {x : Matrix κ (Fin r) E} (hx : LinearIndependent E x.col)
    (a : GL (Fin r) 𝔸ᶠ[E]) :
    IsLatticeOfRank r (Submodule.span (integralAdeles (𝓞 E) E)
      (Set.range (x.map (algebraMap E 𝔸ᶠ[E]) * (a : Matrix (Fin r) (Fin r) 𝔸ᶠ[E])).col)) :=
  isLatticeOfRank_iff.2 ⟨x, a, hx, rfl⟩

/-- **Images of lattices.** A matrix `η` over `E` with injective `mulVec` maps a lattice of rank
`r` in `𝔸_f^κ` to a lattice of rank `r` in `𝔸_f^ι`. -/
theorem IsLatticeOfRank.map_mulVecLin [Fintype κ] {ι : Type*}
    {L : Submodule (integralAdeles (𝓞 E) E) (κ → 𝔸ᶠ[E])} (hL : IsLatticeOfRank r L)
    {η : Matrix ι κ E} (hη : Function.Injective η.mulVec) :
    IsLatticeOfRank r (L.map ((η.map (algebraMap E 𝔸ᶠ[E])).mulVecLin.restrictScalars
      (integralAdeles (𝓞 E) E))) := by
  obtain ⟨x, a, hx, rfl⟩ := isLatticeOfRank_iff.1 hL
  rw [← span_col_mul, ← Matrix.mul_assoc, ← Matrix.map_mul]
  exact isLatticeOfRank_span_col (linearIndependent_col_mul hx hη) a

/-- For a submodule `M` of finite index of the `Ô`-span `L` of the columns of `x a`, there is
`u ∈ GL_r(𝔸_f)` with `M = span(x (a u))` and `[det u] = [L : M]`. -/
theorem exists_span_col_mul_eq_of_le {x : Matrix κ (Fin r) E} {a : GL (Fin r) 𝔸ᶠ[E]}
    {M : Submodule (integralAdeles (𝓞 E) E) (κ → 𝔸ᶠ[E])}
    (hML : M ≤ Submodule.span (integralAdeles (𝓞 E) E)
      (Set.range (x.map (algebraMap E 𝔸ᶠ[E]) * (a : Matrix (Fin r) (Fin r) 𝔸ᶠ[E])).col))
    (h_index : M.toAddSubgroup.relIndex (Submodule.span (integralAdeles (𝓞 E) E)
      (Set.range (x.map (algebraMap E 𝔸ᶠ[E]) *
        (a : Matrix (Fin r) (Fin r) 𝔸ᶠ[E])).col)).toAddSubgroup ≠ 0) :
    ∃ u : GL (Fin r) 𝔸ᶠ[E], Submodule.span (integralAdeles (𝓞 E) E)
        (Set.range (x.map (algebraMap E 𝔸ᶠ[E]) * ((a * u : GL (Fin r) 𝔸ᶠ[E]) :
          Matrix (Fin r) (Fin r) 𝔸ᶠ[E])).col) = M ∧
      genIndex E (u : Matrix (Fin r) (Fin r) 𝔸ᶠ[E]).det = M.toAddSubgroup.relIndex
        (Submodule.span (integralAdeles (𝓞 E) E) (Set.range (x.map (algebraMap E 𝔸ᶠ[E]) *
          (a : Matrix (Fin r) (Fin r) 𝔸ᶠ[E])).col)).toAddSubgroup := by
  obtain ⟨A, hA_unit, hA_span, hA_index⟩ := exists_span_col_mul_eq hML h_index
  let u : GL (Fin r) 𝔸ᶠ[E] := ((Matrix.isUnit_iff_isUnit_det A).2 hA_unit).unit
  have hu : (u : Matrix (Fin r) (Fin r) 𝔸ᶠ[E]) = A := IsUnit.unit_spec _
  refine ⟨u, ?_, by rw [hu, hA_index]⟩
  rw [Units.val_mul, hu, ← Matrix.mul_assoc, hA_span]

/-- **Sublattices of finite index.** An `Ô`-submodule of finite index of a lattice of rank `r` is a
lattice of rank `r`. -/
theorem IsLatticeOfRank.of_le {L M : Submodule (integralAdeles (𝓞 E) E) (κ → 𝔸ᶠ[E])}
    (hL : IsLatticeOfRank r L) (hML : M ≤ L)
    (h_index : M.toAddSubgroup.relIndex L.toAddSubgroup ≠ 0) : IsLatticeOfRank r M := by
  obtain ⟨x, a, hx, rfl⟩ := isLatticeOfRank_iff.1 hL
  obtain ⟨u, hu_span, -⟩ := exists_span_col_mul_eq_of_le hML h_index
  exact hu_span ▸ isLatticeOfRank_span_col hx (a * u)

/-- **Sums over sublattices.** For a lattice `L` of rank `r` and every `μ ∈ ℕ`,
`∑_{M ⊂ L} [L : M]^(-(r+μ)) ≤ ζ_Ô(μ)^r`, the sum running over the submodules of finite index of
`L` and `ζ_Ô(μ) = ∑_I [Ô : I]^(-μ)` over the ideals of finite index of `Ô`. -/
theorem IsLatticeOfRank.submoduleZeta_le {L : Submodule (integralAdeles (𝓞 E) E) (κ → 𝔸ᶠ[E])}
    (hL : IsLatticeOfRank r L) (μ : ℕ) :
    Module.submoduleZeta (integralAdeles (𝓞 E) E) L (r + μ) ≤
      Module.submoduleZeta (integralAdeles (𝓞 E) E) (integralAdeles (𝓞 E) E) μ ^ r := by
  obtain ⟨x, a, -, rfl⟩ := isLatticeOfRank_iff.1 hL
  exact (submoduleZeta_span_col_le _ _).trans
    (Module.submoduleZeta_pi_le (fun I hI ↦ isPrincipal_of_cardQuot_ne_zero hI) r μ)

/-- **Sums over sublattices, by the count of sublattices.** For a lattice `L` of rank `r` and
every `μ ∈ ℕ`, `∑_{M ⊂ L} [L : M]^(-(r+μ)) ≤ ζ_Ô(μ)`, the sum running over the submodules of
finite index of `L` and `ζ_Ô(μ) = ∑_I [Ô : I]^(-μ)` over the ideals of finite index of `Ô`. For
`r ≥ 1` this is sharper than `NumberField.FiniteAdeleRing.IsLatticeOfRank.submoduleZeta_le`, as
`ζ_Ô(μ) ≥ 1`. -/
theorem IsLatticeOfRank.submoduleZeta_add_le
    {L : Submodule (integralAdeles (𝓞 E) E) (κ → 𝔸ᶠ[E])} (hL : IsLatticeOfRank r L) (μ : ℕ) :
    Module.submoduleZeta (integralAdeles (𝓞 E) E) L (r + μ) ≤
      Module.submoduleZeta (integralAdeles (𝓞 E) E) (integralAdeles (𝓞 E) E) μ := by
  obtain ⟨x, a, -, rfl⟩ := isLatticeOfRank_iff.1 hL
  have h := submoduleZeta_pi_integralAdeles_card_add_le (R := 𝓞 E) E (Fin r) μ
  rw [Fintype.card_fin] at h
  exact (submoduleZeta_span_col_le _ _).trans h

/-- **A lattice of rank `r` is free of rank `r`.** A lattice `L` of rank `r` in `𝔸_f^κ` is
isomorphic to `Ô^r` as an `Ô`-module. -/
theorem IsLatticeOfRank.nonempty_linearEquiv
    {L : Submodule (integralAdeles (𝓞 E) E) (κ → 𝔸ᶠ[E])} (hL : IsLatticeOfRank r L) :
    Nonempty (L ≃ₗ[integralAdeles (𝓞 E) E] (Fin r → integralAdeles (𝓞 E) E)) := by
  classical
  obtain ⟨x, a, hx, rfl⟩ := isLatticeOfRank_iff.1 hL
  -- Finitely many rows `T` of `x` already have linearly independent columns.
  obtain ⟨T, hxT⟩ := hx.exists_finset_linearIndependent_restrict
  replace hxT : LinearIndependent E (x.submatrix ((↑) : T → κ) id).col := by
    rw [funext (x.col_submatrix_eq_comp _ id)]
    exact hxT
  -- A left inverse `l` of the rows `T` of `B` recovers the coordinates in the columns of `B`.
  obtain ⟨l, hl⟩ := Matrix.exists_mul_map_mul_eq_one_of_linearIndependent_col hxT a
  set B := x.map (algebraMap E 𝔸ᶠ[E]) * (a : Matrix (Fin r) (Fin r) 𝔸ᶠ[E])
  replace hl : l * B.submatrix ((↑) : T → κ) id = 1 := by
    rwa [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_map,
      Matrix.submatrix_id_id]
  have h_inj : Function.Injective (colMap B) := by
    refine (injective_iff_map_eq_zero _).2 fun c hc ↦ funext fun j ↦ Subtype.val_injective ?_
    rw [Matrix.linearCombination_col_eq_mulVec] at hc
    have hcT : B.submatrix ((↑) : T → κ) id *ᵥ (fun i ↦ algebraMap _ 𝔸ᶠ[E] (c i)) = 0 := by
      rw [← Equiv.coe_refl, Matrix.submatrix_mulVec_equiv, Equiv.refl_symm, Equiv.coe_refl,
        Function.comp_id, hc, Pi.zero_comp]
    simpa using congrFun (Matrix.mulVec_injective_of_mul_eq_one hl
      (hcT.trans (Matrix.mulVec_zero _).symm)) j
  exact ⟨((LinearEquiv.ofInjective _ h_inj).trans (LinearEquiv.ofEq _ _ (range_colMap B))).symm⟩

/-- **The Euler product of the sums over sublattices.** For a lattice `L` of rank `r` in `𝔸_f^κ`
and every `s`, `∑_{M ⊂ L} [L : M]^(-s)`, over the submodules of finite index of `L`,
is the supremum over the finite sets `S` of finite places `v` of `E` of
`∏_{v ∈ S} ∑_{M_v} [𝒪_v^r : M_v]^(-s)`, the inner sums running over the submodules of finite
index of `𝒪_v^r`. -/
theorem IsLatticeOfRank.submoduleZeta_eq_iSup_prod
    {L : Submodule (integralAdeles (𝓞 E) E) (κ → 𝔸ᶠ[E])} (hL : IsLatticeOfRank r L) (s : ℕ) :
    Module.submoduleZeta (integralAdeles (𝓞 E) E) L s =
      ⨆ S : Finset (HeightOneSpectrum (𝓞 E)), ∏ v ∈ S,
        Module.submoduleZeta (v.adicCompletionIntegers E) (Fin r → v.adicCompletionIntegers E)
          s := by
  obtain ⟨e⟩ := hL.nonempty_linearEquiv
  rw [Module.submoduleZeta_congr e, submoduleZeta_pi_integralAdeles_eq_iSup_prod]

/-- **Few forms vanish on a sublattice.** Let `U ∈ GL_κ(Ô)`, let `e : Fin r ⊕ Fin l ≃ κ` split its
columns, and let `A` be an `r × r` matrix over `Ô` with `det A` a unit of `𝔸_f`, so that the
columns of `(columns of U indexed by e ∘ Sum.inl) * A` span a sublattice of index `[det A]` of a
direct summand of corank `l`. Let `d ∈ Ô` be a unit of `𝔸_f`. If the integral forms `Y a`,
`a ∈ B`, vanish modulo `d` on that sublattice and are pairwise incongruent modulo `d`, then `B` is
finite with at most `[det A] [d] ^ l` elements. -/
theorem finite_and_ncard_le_genIndex_of_vecMul_eq_smul [Fintype κ] [DecidableEq κ] {α : Type*}
    {l : ℕ} (e : Fin r ⊕ Fin l ≃ κ) (U : GL κ (integralAdeles (𝓞 E) E))
    {A : Matrix (Fin r) (Fin r) (integralAdeles (𝓞 E) E)}
    (hA : IsUnit (A.map (algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E])).det)
    {d : integralAdeles (𝓞 E) E} (hd : IsUnit (algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E] d))
    {B : Set α} (Y : α → κ → integralAdeles (𝓞 E) E)
    (h_kills : ∀ a ∈ B, ∃ w, Y a ᵥ* (U.val.submatrix id (e ∘ Sum.inl) * A) = d • w)
    (h_incongruent : ∀ a ∈ B, ∀ b ∈ B, (∃ z, Y a - Y b = d • z) → a = b) :
    B.Finite ∧ (B.ncard : ℚ) ≤
      genIndex E (A.map (algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E])).det *
        genIndex E (algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E] d) ^ l := by
  set ι := algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E]
  have hA_nzd : A.det ∈ nonZeroDivisors (integralAdeles (𝓞 E) E) :=
    comap_nonZeroDivisors_le_of_injective
      (FaithfulSMul.algebraMap_injective (integralAdeles (𝓞 E) E) 𝔸ᶠ[E]) (by
        rw [Submonoid.mem_comap, RingHom.map_det]
        exact hA.mem_nonZeroDivisors)
  -- Both indices are generalised indices: of `det Aᵀ` by `cardQuot_range_mulVecLin_eq_genIndex_det`
  -- and of `d` by `genIndex_eq_cardQuot`.
  have h_idxA : ((LinearMap.range A.vecMulLinear).cardQuot : ℚ) = genIndex E (A.map ι).det := by
    rw [← mulVecLin_transpose, cardQuot_range_mulVecLin_eq_genIndex_det, transpose_map,
      det_transpose]
  have h_idxd : ((Ideal.span {d}).cardQuot : ℚ) = genIndex E (ι d) := (genIndex_eq_cardQuot hd).symm
  have hA0 : (LinearMap.range A.vecMulLinear).cardQuot ≠ 0 := by
    rw [← Nat.cast_ne_zero (R := ℚ), h_idxA]
    exact (genIndex_units_pos hA.unit).ne'
  have hd0 : (Ideal.span {d}).cardQuot ≠ 0 := by
    rw [← Nat.cast_ne_zero (R := ℚ), h_idxd]
    exact (genIndex_units_pos hd.unit).ne'
  have h_le := Matrix.encard_le_of_vecMul_eq_smul e U hA_nzd d Y h_kills h_incongruent
  rw [Submodule.enatCard_quotient_eq_cardQuot hA0, Submodule.enatCard_quotient_eq_cardQuot hd0,
    ← Nat.cast_pow, ← Nat.cast_mul] at h_le
  have hB := Set.finite_of_encard_le_coe h_le
  refine ⟨hB, ?_⟩
  rw [← hB.cast_ncard_eq, Nat.cast_le] at h_le
  rw [← h_idxA, ← h_idxd]
  exact_mod_cast h_le

/-! ### Lattices spanned by invertible matrices -/

section InvertibleMatrices

open Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An `Ô`-submodule of the column span of `w ∈ GL_n(𝔸_f)` of finite index in it is spanned by the
columns of `w a`, for some `a ∈ GL_n(𝔸_f)` with `[det a]` the index. This is
`NumberField.FiniteAdeleRing.exists_span_col_mul_eq` with the columns indexed by `n`. -/
theorem exists_span_col_mul_eq_of_gl (w : GL n 𝔸ᶠ[E])
    {M : Submodule (integralAdeles (𝓞 E) E) (n → 𝔸ᶠ[E])}
    (hM : M ≤ Submodule.span (integralAdeles (𝓞 E) E) (Set.range (w : Matrix n n 𝔸ᶠ[E]).col))
    (h_index : M.toAddSubgroup.relIndex (Submodule.span (integralAdeles (𝓞 E) E)
      (Set.range (w : Matrix n n 𝔸ᶠ[E]).col)).toAddSubgroup ≠ 0) :
    ∃ a : GL n 𝔸ᶠ[E], Submodule.span (integralAdeles (𝓞 E) E)
        (Set.range ((w * a : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).col) = M ∧
      genIndex E (det a : 𝔸ᶠ[E]) = M.toAddSubgroup.relIndex (Submodule.span
        (integralAdeles (𝓞 E) E) (Set.range (w : Matrix n n 𝔸ᶠ[E]).col)).toAddSubgroup := by
  -- Index the columns of `w` by `Fin r` through `e`.
  let e := Fintype.equivFin n
  have h_range : Set.range ((w : Matrix n n 𝔸ᶠ[E]).submatrix id e.symm).col =
      Set.range (w : Matrix n n 𝔸ᶠ[E]).col :=
    e.symm.surjective.range_comp (w : Matrix n n 𝔸ᶠ[E]).col
  rw [← h_range] at hM h_index ⊢
  obtain ⟨A, hA, hA_span, hA_index⟩ := exists_span_col_mul_eq hM h_index
  have ha : IsUnit (A.submatrix e e).det := by rwa [det_submatrix_equiv_self]
  refine ⟨((isUnit_iff_isUnit_det _).2 ha).unit, ?_, ?_⟩
  · -- The columns of `w (A.submatrix e e)` are those of `(w.submatrix id e.symm) A`.
    have h_mul : (w : Matrix n n 𝔸ᶠ[E]) * A.submatrix e e =
        ((w : Matrix n n 𝔸ᶠ[E]).submatrix id e.symm * A).submatrix id e := by
      rw [submatrix_mul _ _ _ e _ e.bijective, submatrix_submatrix, Function.comp_id,
        e.symm_comp_self, submatrix_id_id]
    rw [Units.val_mul, IsUnit.unit_spec, h_mul, ← hA_span]
    exact congrArg _ (e.surjective.range_comp
      ((w : Matrix n n 𝔸ᶠ[E]).submatrix id e.symm * A).col)
  · rw [val_det_apply, IsUnit.unit_spec, det_submatrix_equiv_self, hA_index]

/-- **The index of an integral lattice.** For `u ∈ GL_n(𝔸_f)` with integral entries, the
generalised index of `det u` is the index `[Ôⁿ : u Ôⁿ]` of the span of the columns of `u`. -/
theorem genIndex_det_eq_relIndex {u : GL n 𝔸ᶠ[E]}
    (hu : (u : Matrix n n 𝔸ᶠ[E]) ∈ (integralAdeles (𝓞 E) E).matrix) :
    genIndex E (det u : 𝔸ᶠ[E]) = (Submodule.span (integralAdeles (𝓞 E) E)
      (Set.range (u : Matrix n n 𝔸ᶠ[E]).col)).toAddSubgroup.relIndex
        (Submodule.span (integralAdeles (𝓞 E) E)
          (Set.range (1 : Matrix n n 𝔸ᶠ[E]).col)).toAddSubgroup := by
  have h_le : Submodule.span (integralAdeles (𝓞 E) E) (Set.range (u : Matrix n n 𝔸ᶠ[E]).col) ≤
      Submodule.span (integralAdeles (𝓞 E) E)
        (Set.range ((1 : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).col) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact mem_span_col_one_iff.2 fun i ↦ Subalgebra.mem_matrix.1 hu i j
  obtain ⟨a, ha_span, ha_index⟩ := exists_span_col_mul_eq_of_gl 1 h_le
    (AddSubgroup.relIndex_ne_zero_of_isOpen_of_isCompact
      (isOpen_span_col (isOpen_integralAdeles (𝓞 E) E) u)
      (isCompact_span_col isCompact_integralAdeles (1 : Matrix n n 𝔸ᶠ[E])))
  rw [one_mul] at ha_span
  -- `u` differs from `a` by an element `k` of `GL_n(Ô)`, whose determinant has index `1`.
  obtain ⟨k, rfl⟩ := exists_eq_mul_map_of_span_col_eq ha_span
  rw [map_mul, Units.val_mul, map_mul, ha_index, Units.val_one, val_det_apply,
    genIndex_det_map_val_eq_one, mul_one]

/-- **The index of a sublattice given by an integral matrix.** Let `B` be a `κ × n` matrix over
`𝔸_f` with `B *ᵥ ·` injective, and let `u ∈ GL_n(𝔸_f)` have integral entries. The generalised
index of `det u` is the index of the span of the columns of `B u` in the span of the columns of
`B`. -/
theorem genIndex_det_eq_relIndex_span_col_mul {B : Matrix κ n 𝔸ᶠ[E]}
    (hB : Function.Injective B.mulVec) {u : GL n 𝔸ᶠ[E]}
    (hu : (u : Matrix n n 𝔸ᶠ[E]) ∈ (integralAdeles (𝓞 E) E).matrix) :
    genIndex E (det u : 𝔸ᶠ[E]) = (Submodule.span (integralAdeles (𝓞 E) E)
      (Set.range (B * (u : Matrix n n 𝔸ᶠ[E])).col)).toAddSubgroup.relIndex
        (Submodule.span (integralAdeles (𝓞 E) E) (Set.range B.col)).toAddSubgroup := by
  -- Both spans are the images under `B` of the spans in `genIndex_det_eq_relIndex`.
  have hB_one := span_col_mul (T := integralAdeles (𝓞 E) E) B (1 : Matrix n n 𝔸ᶠ[E])
  rw [Matrix.mul_one] at hB_one
  rw [genIndex_det_eq_relIndex hu, span_col_mul, hB_one, Submodule.map_toAddSubgroup,
    Submodule.map_toAddSubgroup, AddSubgroup.relIndex_map_map_of_injective _ _ hB]

omit [DecidableEq n] in
/-- **The index of a scaled lattice.** Let `B` be a `κ × n` matrix over `𝔸_f` with `B *ᵥ ·`
injective, and let `d` be an integral finite idele. The span of the columns of `d • B` has index
`[d] ^ #n` in the span of the columns of `B`. -/
theorem genIndex_pow_card_eq_relIndex_span_col_smul {B : Matrix κ n 𝔸ᶠ[E]}
    (hB : Function.Injective B.mulVec) {d : 𝔸ᶠ[E]ˣ}
    (hd : (d : 𝔸ᶠ[E]) ∈ integralAdeles (𝓞 E) E) :
    genIndex E (d : 𝔸ᶠ[E]) ^ Fintype.card n = (Submodule.span (integralAdeles (𝓞 E) E)
      (Set.range ((d : 𝔸ᶠ[E]) • B).col)).toAddSubgroup.relIndex
        (Submodule.span (integralAdeles (𝓞 E) E) (Set.range B.col)).toAddSubgroup := by
  classical
  have hu : ((scalar n d : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) = (d : 𝔸ᶠ[E]) • 1 := by
    rw [coe_scalar, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have h := genIndex_det_eq_relIndex_span_col_mul hB (u := scalar n d) (by
    rw [hu]
    refine Subalgebra.mem_matrix.2 fun i j ↦ ?_
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · simpa using hd
    · simp)
  rwa [hu, Matrix.mul_smul, Matrix.mul_one, val_det_apply, hu, det_smul, det_one, mul_one,
    map_pow] at h

/-- **Nested lattices of the same rank.** A lattice `M` of rank `r` inside a lattice `L` of rank
`r` has finite index in `L`. -/
theorem IsLatticeOfRank.relIndex_ne_zero [Finite κ]
    {L M : Submodule (integralAdeles (𝓞 E) E) (κ → 𝔸ᶠ[E])} (hL : IsLatticeOfRank r L)
    (hM : IsLatticeOfRank r M) (hML : M ≤ L) :
    M.toAddSubgroup.relIndex L.toAddSubgroup ≠ 0 := by
  obtain ⟨x, a, hx, rfl⟩ := isLatticeOfRank_iff.1 hL
  obtain ⟨y, b, hy, rfl⟩ := isLatticeOfRank_iff.1 hM
  have := Fintype.ofFinite κ
  obtain ⟨k, hk⟩ := exists_mul_map_mul_eq_one_of_linearIndependent_col hx a
  obtain ⟨l, hl⟩ := exists_mul_map_mul_eq_one_of_linearIndependent_col hy b
  set B := x.map (algebraMap E 𝔸ᶠ[E]) * (a : Matrix (Fin r) (Fin r) 𝔸ᶠ[E])
  -- The basis of `M` is `B U` with `U` integral, and `U` is invertible as `B U` has the left
  -- inverse `l`.
  obtain ⟨U, hU⟩ := exists_mul_map_eq_of_span_le hML
  have h_left : l * B * U.map (algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E]) = 1 := by
    rw [Matrix.mul_assoc, hU, hl]
  let u : GL (Fin r) 𝔸ᶠ[E] :=
    ⟨U.map (algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E]), l * B, mul_eq_one_comm.1 h_left, h_left⟩
  -- The underlying matrix of the unit `u` is `U`, by `Units.val_mk`.
  have hu : (u : Matrix (Fin r) (Fin r) 𝔸ᶠ[E]) =
      U.map (algebraMap (integralAdeles (𝓞 E) E) 𝔸ᶠ[E]) :=
    Units.val_mk _ _ _ _
  have h_index := genIndex_det_eq_relIndex_span_col_mul (mulVec_injective_of_mul_eq_one hk)
    (u := u) (Subalgebra.mem_matrix.2 fun i j ↦ (U i j).property)
  rw [hu, hU] at h_index
  have h_pos := genIndex_units_pos (det u)
  rw [h_index] at h_pos
  exact_mod_cast h_pos.ne'

/-- **Lattices between lattices of the same rank.** An `Ô`-submodule `N` with `M ≤ N ≤ L`, for
lattices `M` and `L` of rank `r`, is a lattice of rank `r`. -/
theorem IsLatticeOfRank.of_le_of_le [Finite κ]
    {L M N : Submodule (integralAdeles (𝓞 E) E) (κ → 𝔸ᶠ[E])} (hL : IsLatticeOfRank r L)
    (hM : IsLatticeOfRank r M) (hMN : M ≤ N) (hNL : N ≤ L) : IsLatticeOfRank r N :=
  hL.of_le hNL fun h ↦ hL.relIndex_ne_zero hM (hMN.trans hNL) <| by
    rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ (Submodule.toAddSubgroup_mono hMN)
      (Submodule.toAddSubgroup_mono hNL), h, mul_zero]

/-- **Lattices through the columns of a rational basis.** An `Ô`-submodule `N` of a lattice `L` of
rank `r` that contains the columns of `x a`, for a `κ × r` matrix `x` over `E` with independent
columns and `a ∈ GL_r(𝔸_f)`, is a lattice of rank `r`. -/
theorem IsLatticeOfRank.of_le_of_col_mem [Finite κ]
    {L N : Submodule (integralAdeles (𝓞 E) E) (κ → 𝔸ᶠ[E])} (hL : IsLatticeOfRank r L)
    (hNL : N ≤ L) {x : Matrix κ (Fin r) E} (hx : LinearIndependent E x.col) (a : GL (Fin r) 𝔸ᶠ[E])
    (hN : ∀ j, (x.map (algebraMap E 𝔸ᶠ[E]) * (a : Matrix (Fin r) (Fin r) 𝔸ᶠ[E])).col j ∈ N) :
    IsLatticeOfRank r N :=
  hL.of_le_of_le (isLatticeOfRank_span_col hx a) (Submodule.span_le.2 (Set.range_subset_iff.2 hN))
    hNL

end InvertibleMatrices

end NumberField.FiniteAdeleRing
