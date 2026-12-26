/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import TauCeti.NumberTheory.Height.LatticeOverPairs.OfLattice
public import TauCeti.NumberTheory.Height.LatticeOverPairs.SpanningCompletion
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.Int
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Analysis.SpecialFunctions.Log.ProdPowDvd
import TauCeti.NumberTheory.Padics.Basic

/-!
# Index and the lower bound on the twisted lattice of an integral lattice

Let `L ⊂ ℚ^C` be a `ℤ`-submodule on which a positive definite rational matrix `G` is integral,
and consider its twisted lattice `TauCeti.TwistedLattice.ofLattice`. Let `y` be a family whose
coordinates are rational vectors `r`, independent over `ℚ`, and let
`A = ℤ·r ∩ L` have finite index `[ℤ·r : A]` in `ℤ·r`. Then `y` has index at most
`log [ℤ·r : A]`: at every pair, the matrix expressing a `ℤ`-basis of `A` in `r` (from the Smith
normal form) makes `y` integral, and its determinant is `±[ℤ·r : A]`, whose norm at a pair over
`ℓ` is `ℓ ^ (-v_ℓ [ℤ·r : A])` (`TauCeti.norm_intCast_eq_inv_pow_factorization`).

Conversely, let `L` be the `ℤ`-span of a basis `b` of `ℚ^C`, and `R` the matrix of the
coordinates of `r` in `b`. The integer relations `∑ⱼ mⱼ rⱼ = ∑ₖ eₖ bₖ` form a direct summand of
`ℤⁿ × ℤᵏ`; a projection onto it gives an integer matrix `U` with `|det U| = [ℤ·r : A]`, whose
rows are such relations, and integer matrices `Y₁`, `Y₂` with `U (Y₁ + R Y₂) = 1`. A matrix `X`
over `𝒪_ι` that makes `y` integral at `ι` has `X R` over `𝒪_ι`, so `X = X (Y₁ + R Y₂) U` is a
matrix over `𝒪_ι` times `U`, and `|ι(det X)| ≤ ℓ ^ (-v_ℓ [ℤ·r : A])`. Hence `y` has index at
most `δ` only if `log [ℤ·r : A] ≤ δ`, and for `r` independent over `ℚ` exactly then.

When `lift` is injective and `y` is a basis of the ambient space, the lower bound for covolume
and index (`TauCeti.TwistedLattice.CovolumeLE.add_two_mul_index_nonneg_of_span_eq_top`)
applies, since the trivial twist is allowed at every prime of the twisted lattice of `L`, and
gives `0 ≤ c + 2 δ` whenever `y` has covolume at most `c` and index at most `δ`. For `y` with
rational coordinates `r`, the covolume of `y` is the Gram determinant `disc(ℤ·r) = det (rᵀ G r)`
(`TauCeti.TwistedLattice.covolumeLE_iff_det_le`), so with the index bound above this lower
bound gives `disc(ℤ·r) [ℤ·r : A] ^ 2 ≥ 1`, that is `disc(A) ≥ 1`.

## Main results

* `TauCeti.TwistedLattice.indexLe_ofLattice_log_relIndex`: a family with rational coordinates
  `r` has index at most `log [ℤ·r : ℤ·r ∩ L]`.
* `TauCeti.TwistedLattice.log_relIndex_le_of_indexLe`: conversely, when `L` is the `ℤ`-span of a
  basis of `ℚ^C`, index at most `δ` gives `log [ℤ·r : ℤ·r ∩ L] ≤ δ`.
* `TauCeti.TwistedLattice.indexLe_ofLattice_iff`: for such `L` and `r` independent over `ℚ`, the
  family has index at most `δ` exactly when `log [ℤ·r : ℤ·r ∩ L] ≤ δ`.
* `TauCeti.TwistedLattice.ofLattice_add_two_mul_index_nonneg`: for injective `lift` and a basis
  `y`, covolume at most `c` and index at most `δ` give `0 ≤ c + 2 δ`.
-/

public section

open Matrix Module

open scoped ComplexOrder InnerProductSpace

section Relations

/-- A full lattice in a `ℚ`-vector space meets the `ℤ`-span of a finite family in a subgroup of
finite index in that span. -/
theorem Submodule.IsFullLattice.relIndex_span_ne_zero {E ι : Type*} [AddCommGroup E] [Module ℚ E]
    [Finite ι] (L : Submodule ℤ E) [L.IsFullLattice ℚ] (r : ι → E) :
    L.toAddSubgroup.relIndex (span ℤ (Set.range r)).toAddSubgroup ≠ 0 :=
  have : (span ℤ (Set.range r)).IsLattice ℚ := .of_fg ℚ (fg_span (Set.finite_range r))
  AddSubgroup.IsFiniteRelIndex.relIndex_ne_zero

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The lattice of integer relations.** Let `r` be a finite family in an abelian group and `L`
a subgroup with `[ℤ·r : ℤ·r ∩ L]` finite. The integer vectors `m` with `∑ⱼ mⱼ rⱼ ∈ L` form a
subgroup of `ℤⁿ` with a basis indexed by `n` whose determinant has absolute value
`[ℤ·r : ℤ·r ∩ L]`. -/
theorem Submodule.exists_basis_comap_natAbs_det_eq_relIndex {E : Type*} [AddCommGroup E]
    (L : Submodule ℤ E) (r : n → E)
    (hfin : L.toAddSubgroup.relIndex (span ℤ (Set.range r)).toAddSubgroup ≠ 0) :
    ∃ bP : Basis n ℤ (L.comap (Fintype.linearCombination ℤ r)),
      ((Pi.basisFun ℤ n).det ((↑) ∘ bP)).natAbs =
        L.toAddSubgroup.relIndex (span ℤ (Set.range r)).toAddSubgroup := by
  -- The relations have index `[ℤ·r : ℤ·r ∩ L]`, the index of `L` in the range of the map.
  have hP : (L.comap (Fintype.linearCombination ℤ r)).toAddSubgroup.index =
      L.toAddSubgroup.relIndex (span ℤ (Set.range r)).toAddSubgroup := by
    rw [← Fintype.range_linearCombination, LinearMap.range_toAddSubgroup,
      ← AddSubgroup.index_comap]
    -- `Submodule.comap` and `AddSubgroup.comap` give the same subgroup, by definition.
    rfl
  obtain ⟨k, snf⟩ := (L.comap (Fintype.linearCombination ℤ r)).smithNormalForm (Pi.basisFun ℤ n)
  have hk : k = Fintype.card n := snf.toAddSubgroup_index_ne_zero_iff.mp (hP ▸ hfin)
  refine ⟨snf.bN.reindex (Fintype.equivFinOfCardEq hk.symm).symm, ?_⟩
  -- The index of a subgroup of `ℤⁿ` is the order of the quotient, by definition.
  rw [natAbs_det_basis_change, ← hP]
  rfl

/-- **Integer relations between two finite families.** Let `r` and `b` be finite families in a
torsion-free abelian group, with `[ℤ·r : ℤ·r ∩ ℤ·b]` finite. There are integer matrices `U` and
`F` whose rows are relations `∑ⱼ Uᵢⱼ rⱼ = ∑ₖ Fᵢₖ bₖ`, with `|det U| = [ℤ·r : ℤ·r ∩ ℤ·b]` and
`U * Y₁ + F * Y₂ = 1` for integer matrices `Y₁` and `Y₂`. -/
theorem Submodule.exists_natAbs_det_eq_relIndex_mul_add_mul_eq_one {E κ : Type*}
    [AddCommGroup E] [Module.IsTorsionFree ℤ E] [Fintype κ] (r : n → E) (b : κ → E)
    (hfin : (span ℤ (Set.range b)).toAddSubgroup.relIndex
      (span ℤ (Set.range r)).toAddSubgroup ≠ 0) :
    ∃ (U Y₁ : Matrix n n ℤ) (F : Matrix n κ ℤ) (Y₂ : Matrix κ n ℤ),
      U.det.natAbs = (span ℤ (Set.range b)).toAddSubgroup.relIndex
        (span ℤ (Set.range r)).toAddSubgroup ∧
      (∀ i, ∑ j, U i j • r j = ∑ k, F i k • b k) ∧ U * Y₁ + F * Y₂ = 1 := by
  classical
  obtain ⟨bP, hdet⟩ := (span ℤ (Set.range b)).exists_basis_comap_natAbs_det_eq_relIndex r hfin
  -- The relations `(m, e)`, with `∑ mⱼ rⱼ = ∑ eₖ bₖ`, form a direct summand of `ℤⁿ × ℤᵏ`.
  let Φ := (Fintype.linearCombination ℤ r).coprod (-Fintype.linearCombination ℤ b)
  have : Module.Free ℤ (LinearMap.range Φ) := Module.free_of_finite_type_torsion_free'
  obtain ⟨Q, hQ⟩ := LinearMap.isComplemented_ker_of_surjective Φ.rangeRestrict
    Φ.surjective_rangeRestrict
  have hker {v : (n → ℤ) × (κ → ℤ)} : v ∈ LinearMap.ker Φ.rangeRestrict ↔
      Fintype.linearCombination ℤ r v.1 = Fintype.linearCombination ℤ b v.2 := by
    rw [LinearMap.ker_rangeRestrict, LinearMap.mem_ker]
    simp [Φ, add_neg_eq_zero]
  let pr := (LinearMap.ker Φ.rangeRestrict).projectionOnto Q hQ
  have hρ (v) : (pr v : (n → ℤ) × (κ → ℤ)).1 ∈
      (span ℤ (Set.range b)).comap (Fintype.linearCombination ℤ r) := by
    rw [mem_comap, hker.mp (pr v).property, Fintype.linearCombination_apply]
    exact sum_mem fun j _ ↦ zsmul_mem (subset_span (Set.mem_range_self j)) _
  -- `c v` is the coordinate vector in `bP` of the first component of the projection of `v`.
  let ρ := LinearMap.codRestrict _ (LinearMap.fst ℤ _ _ ∘ₗ (LinearMap.ker _).subtype ∘ₗ pr) hρ
  let c := bP.equivFun.toLinearMap ∘ₗ ρ
  choose F hF using fun i ↦ (mem_span_range_iff_exists_fun ℤ).mp (bP i).property
  have hc (i : n) : c ((bP i : n → ℤ), F i) = Pi.single i 1 := by
    have hv : ((bP i : n → ℤ), F i) ∈ LinearMap.ker Φ.rangeRestrict := by
      rw [hker, ← hF i, Fintype.linearCombination_apply]
    have hpr : pr ((bP i : n → ℤ), F i) = ⟨_, hv⟩ := projectionOnto_apply_left hQ ⟨_, hv⟩
    -- `ρ v` is the first component of `pr v`, by definition of `codRestrict`.
    have h : ρ ((bP i : n → ℤ), F i) = bP i := by
      ext1
      exact congrArg (fun w : LinearMap.ker Φ.rangeRestrict ↦ (w : (n → ℤ) × (κ → ℤ)).1) hpr
    ext j
    simp [c, h, Basis.equivFun_self, Pi.single_apply, eq_comm]
  let Y₁ : Matrix n n ℤ := of fun j k ↦ c (Pi.single j 1, 0) k
  let Y₂ : Matrix κ n ℤ := of fun j k ↦ c (0, Pi.single j 1) k
  refine ⟨of fun i j ↦ (bP i : n → ℤ) j, Y₁, of F, Y₂, ?_, fun i ↦ ?_, ?_⟩
  · -- `Pi.basisFun_det` gives the determinant of the matrix with rows `bP i`, which is `U`.
    rw [← hdet, Pi.basisFun_det]
    rfl
  · simp only [Matrix.of_apply]
    rw [hF i, Fintype.linearCombination_apply]
  ext i k
  have hsplit : ((bP i : n → ℤ), F i) = ∑ j, (bP i : n → ℤ) j • ((Pi.single j 1 : n → ℤ), 0) +
      ∑ j, F i j • (0, (Pi.single j 1 : κ → ℤ)) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have h := congrFun (hc i) k
  rw [hsplit, map_add, map_sum, map_sum] at h
  simp only [map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  simpa [Matrix.mul_apply, Matrix.one_apply, Y₁, Y₂, Pi.single_apply, eq_comm] using h.symm

end Relations

namespace TauCeti

namespace TwistedLattice

open PrimePadicIso

section Index

variable {C V S n : Type*} [Fintype C] [AddCommMonoid V] [Module ℂ V] [NormedAddCommGroup S]
  [InnerProductSpace ℂ S] [Fintype n] [DecidableEq n]
  (lift : V →ₗ[ℂ] S) (coord : S →ₗ[ℂ] (C → ℂ)) (G : Matrix C C ℚ)
  (hpos : (G.map (algebraMap ℚ ℂ)).PosDef)
  (hinner : ∀ x y : S, ⟪x, y⟫_ℂ = star (coord x) ⬝ᵥ (G.map (algebraMap ℚ ℂ) *ᵥ coord y))
  (L : Submodule ℤ (C → ℚ)) (hL : ∀ v ∈ L, ∀ w ∈ L, ∃ n : ℤ, v ⬝ᵥ (G *ᵥ w) = n)

/-- **Index of a rational family.** For the twisted lattice of `L`, a family `y` whose
coordinates are rational vectors `r`, independent over `ℚ`, such that `ℤ·r ∩ L` has finite index
in `ℤ·r`, has index at most `log [ℤ·r : ℤ·r ∩ L]`. -/
theorem indexLe_ofLattice_log_relIndex {y : n → V} {r : n → C → ℚ}
    (hyr : ∀ i, coord (lift (y i)) = fun c ↦ (r i c : ℂ)) (hr : LinearIndependent ℚ r)
    (hfin : L.toAddSubgroup.relIndex (Submodule.span ℤ (Set.range r)).toAddSubgroup ≠ 0) :
    IndexLe (ofLattice lift coord G hpos hinner L hL).integralVectors y
      (Real.log (L.toAddSubgroup.relIndex (Submodule.span ℤ (Set.range r)).toAddSubgroup)) := by
  set M := Submodule.span ℤ (Set.range r)
  set D := L.toAddSubgroup.relIndex M.toAddSubgroup
  let bM : Basis n ℤ M := Basis.span (hr.restrict_scalars' ℤ)
  have : Module.Free ℤ M := Module.Free.of_basis bM
  have : Module.Finite ℤ M := Module.Finite.of_basis bM
  let N : Submodule ℤ M := L.comap M.subtype
  -- `relIndex` is the index of `L.toAddSubgroup.addSubgroupOf M.toAddSubgroup`, which is
  -- `L.toAddSubgroup.comap M.toAddSubgroup.subtype`, that is `N.toAddSubgroup`, by definition.
  have hND : N.toAddSubgroup.index = D := rfl
  obtain ⟨k, snf⟩ := N.smithNormalForm bM
  have hk : k = Fintype.card n := snf.toAddSubgroup_index_ne_zero_iff.mp (hND ▸ hfin)
  let bN : Basis n ℤ N := snf.bN.reindex (Fintype.equivFinOfCardEq hk.symm).symm
  have hdet : (bM.det ((↑) ∘ bN)).natAbs = D := by
    -- The index of `N.toAddSubgroup` is `Nat.card (M ⧸ N)` by definition.
    rw [Submodule.natAbs_det_basis_change bM N bN, ← hND]
    rfl
  -- The matrix of `bN` in the basis `r` of `M`: its rows have coordinates in `L`.
  let U : Matrix n n ℤ := (bM.toMatrix ((↑) ∘ bN))ᵀ
  have hU : U.det = bM.det ((↑) ∘ bN) := by
    rw [Matrix.det_transpose, Basis.det_apply]
  have hrow (i : n) : ∑ j, U i j • r j = ((bN i : M) : C → ℚ) := by
    have h := bM.sum_toMatrix_smul_self ((↑) ∘ bN) i
    rw [Function.comp_apply] at h
    rw [← h, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [U, bM, Matrix.transpose_apply, Submodule.coe_smul]
    rw [Basis.span_apply (hr.restrict_scalars' ℤ) j]
  refine indexLe_iff.mpr ⟨fun p ↦ (D.factorization p : ℝ), fun p _ ↦ Nat.cast_nonneg _,
    fun S _ ↦ Nat.sum_factorization_mul_log_le_log D S, fun ι ↦ ?_⟩
  refine ⟨U.map (Int.castRingHom ι.integers), ?_, fun i ↦ ?_⟩
  · have hU0 : U.det ≠ 0 := by
      rw [hU]
      exact Int.natAbs_ne_zero.mp (hdet ▸ hfin)
    have hdetC : ((U.map (Int.castRingHom ι.integers)).det : ℂ) = (U.det : ℂ) := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      simp
    rw [hdetC, map_intCast, TauCeti.norm_intCast_eq_inv_pow_factorization (p := ι.prime) hU0, hU,
      hdet, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, inv_pow]
  · rw [mem_integralVectors_ofLattice_iff]
    refine Submodule.subset_span ⟨(bN i : M), (bN i).property, ?_⟩
    rw [← hrow i, map_sum, map_sum]
    funext c
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.map_apply, Subring.smul_def,
      map_smul, hyr, smul_eq_mul, zsmul_eq_mul]
    push_cast
    simp

/-- **The determinant of a matrix that makes a rational family integral.** Let `L` be the
`ℤ`-span of a basis `b` of `ℚ^C`, and `y` a family whose coordinates are rational vectors `r`.
For the twisted lattice of `L`, a matrix `A` over `𝒪_ι` that makes `y` integral at `ι` has
`|ι(det A)| ≤ ℓ ^ (-v_ℓ [ℤ·r : ℤ·r ∩ L])`, where `ℓ` is the prime of `ι`. -/
theorem ofLattice_norm_iso_det_le {κ : Type*} (b : Basis κ ℚ (C → ℚ))
    (hb : Submodule.span ℤ (Set.range b) = L) {y : n → V} {r : n → C → ℚ}
    (hyr : ∀ i, coord (lift (y i)) = fun c ↦ (r i c : ℂ)) {ι : PrimePadicIso}
    {A : Matrix n n ι.integers}
    (hA : ∀ i, ∑ j, A i j • y j ∈ (ofLattice lift coord G hpos hinner L hL).integralVectors ι) :
    ‖ι.iso (A.det : ℂ)‖ ≤ (ι.prime : ℝ)⁻¹ ^
      (L.toAddSubgroup.relIndex (Submodule.span ℤ (Set.range r)).toAddSubgroup).factorization
        ι.prime := by
  classical
  have : Fintype κ := FiniteDimensional.fintypeBasisIndex b
  have : L.IsFullLattice ℚ := hb ▸ b.isFullLattice_span_range
  have hfin := Submodule.IsFullLattice.relIndex_span_ne_zero L r
  obtain ⟨U, Y₁, F, Y₂, hdet, hrel, hUY⟩ :=
    Submodule.exists_natAbs_det_eq_relIndex_mul_add_mul_eq_one r b (hb ▸ hfin)
  rw [hb] at hdet
  have hU0 : U.det ≠ 0 := Int.natAbs_ne_zero.mp (hdet ▸ hfin)
  let Aℂ : Matrix n n ℂ := A.map (↑)
  let R : Matrix n κ ℂ := of fun j k ↦ (b.repr (r j) k : ℂ)
  -- The coordinates in `b` of the rows of `A • y` are integral at `ι`.
  have hAR (i : n) (k : κ) : (Aℂ * R) i k ∈ ι.integers :=
    sum_mul_repr_mem_integers_of_mem_integralVectors lift coord G hpos hinner L hL b hb (hA i)
      (by simp only [map_sum, Subring.smul_def, map_smul, hyr, Aℂ, Matrix.map_apply]) k
  -- The rows of `U * R` are the coordinates in `b` of the relations `hrel`.
  have hUR : U.map (Int.castRingHom ℂ) * R = F.map (Int.castRingHom ℂ) := by
    ext i k
    have h := congrArg (fun v ↦ b.repr v k) (hrel i)
    simp only [map_sum, map_zsmul, sum_apply, _root_.smul_apply, b.repr_self] at h
    simp only [Finsupp.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, zsmul_eq_mul, mul_one] at h
    simp only [Matrix.mul_apply, Matrix.map_apply, eq_intCast, R, of_apply]
    exact_mod_cast h
  let Z := Y₁.map (Int.castRingHom ℂ) + R * Y₂.map (Int.castRingHom ℂ)
  have hZU : Z * U.map (Int.castRingHom ℂ) = 1 := by
    refine (mul_eq_one_comm_of_card_eq n n ℂ rfl).mp ?_
    -- `U Z = U Y₁ + (U R) Y₂ = U Y₁ + F Y₂`, which is `1` mapped to `ℂ`.
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hUR]
    calc _ = (U * Y₁ + F * Y₂).map (Int.castRingHom ℂ) := by
          rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul]
      _ = 1 := by simp [hUY]
  -- `A * Z = A * Y₁ + (A * R) * Y₂` has entries in `𝒪_ι`, so its determinant is in `𝒪_ι`.
  have hAZ (i k : n) : (Aℂ * Z) i k ∈ ι.integers := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.add_apply]
    refine add_mem ?_ ?_ <;> rw [Matrix.mul_apply]
    exacts [sum_mem fun j _ ↦ mul_mem (A i j).property (by simp),
      sum_mem fun j _ ↦ mul_mem (hAR i j) (by simp)]
  let W : Matrix n n ι.integers := of fun i k ↦ ⟨_, hAZ i k⟩
  have hdetA : (A.det : ℂ) = (W.det : ℂ) * (U.det : ℂ) := by
    -- The entrywise images of `A` and `W` in `ℂ` are `Aℂ` and `Aℂ * Z`, by definition.
    have h1 : (A.det : ℂ) = Aℂ.det := RingHom.map_det ι.integers.subtype A
    have h2 : (W.det : ℂ) = (Aℂ * Z).det := RingHom.map_det ι.integers.subtype W
    have h3 : (U.det : ℂ) = (U.map (Int.castRingHom ℂ)).det := (Int.castRingHom ℂ).map_det U
    rw [h1, h2, h3, ← det_mul, Matrix.mul_assoc, hZU, Matrix.mul_one]
  -- `|ι(det A)| = |ι(det W)| · |ι(det U)|`, and `|ι(det U)| = ℓ ^ (-v_ℓ |det U|)`.
  rw [hdetA, map_mul, norm_mul, map_intCast]
  rw [TauCeti.norm_intCast_eq_inv_pow_factorization (p := ι.prime) hU0, hdet]
  exact mul_le_of_le_one_left (by positivity) (mem_integers.mp W.det.property)

/-- **The converse of the index bound for a family with rational coordinates.** Let `L` be the
`ℤ`-span of a basis `b` of `ℚ^C`. If a family `y` whose coordinates are rational vectors `r` has
index at most `δ` for the twisted lattice of `L`, then `log [ℤ·r : ℤ·r ∩ L] ≤ δ`. -/
theorem log_relIndex_le_of_indexLe {κ : Type*} (b : Basis κ ℚ (C → ℚ))
    (hb : Submodule.span ℤ (Set.range b) = L) {y : n → V} {r : n → C → ℚ}
    (hyr : ∀ i, coord (lift (y i)) = fun c ↦ (r i c : ℂ)) {δ : ℝ}
    (hδ : IndexLe (ofLattice lift coord G hpos hinner L hL).integralVectors y δ) :
    Real.log (L.toAddSubgroup.relIndex (Submodule.span ℤ (Set.range r)).toAddSubgroup) ≤ δ := by
  obtain ⟨d, -, hsum, hA⟩ := indexLe_iff.mp hδ
  -- At every prime `p`, a pair over `p` shows `v_p [ℤ·r : ℤ·r ∩ L] ≤ d p`.
  have hv {p : ℕ} (hp : p.Prime) :
      ((L.toAddSubgroup.relIndex (Submodule.span ℤ (Set.range r)).toAddSubgroup).factorization p
        : ℝ) ≤ d p := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨ι, rfl⟩ := exists_prime_eq p
    obtain ⟨A, hle, hAy⟩ := hA ι
    have h := hle.trans (ofLattice_norm_iso_det_le lift coord G hpos hinner L hL b hb hyr hAy)
    -- `p ^ (-d p) ≤ p ^ (-v)` with `p > 1` gives `v ≤ d p`.
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (Nat.cast_nonneg _)] at h
    exact neg_le_neg_iff.mp ((Real.rpow_le_rpow_left_iff (by exact_mod_cast hp.one_lt)).mp h)
  rw [Real.log_nat_eq_sum_factorization]
  refine le_trans (Finset.sum_le_sum fun p hp ↦ ?_)
    (hsum _ fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
  replace hp := Nat.prime_of_mem_primeFactors hp
  exact mul_le_mul_of_nonneg_right (hv hp) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))

/-- **Index of a family with rational coordinates.** Let `L` be the `ℤ`-span of a basis `b` of
`ℚ^C`. A family `y` whose coordinates are rational vectors `r`, independent over `ℚ`, has index
at most `δ` for the twisted lattice of `L` exactly when `log [ℤ·r : ℤ·r ∩ L] ≤ δ`. -/
theorem indexLe_ofLattice_iff {κ : Type*} (b : Basis κ ℚ (C → ℚ))
    (hb : Submodule.span ℤ (Set.range b) = L) {y : n → V} {r : n → C → ℚ}
    (hyr : ∀ i, coord (lift (y i)) = fun c ↦ (r i c : ℂ)) (hr : LinearIndependent ℚ r) {δ : ℝ} :
    IndexLe (ofLattice lift coord G hpos hinner L hL).integralVectors y δ ↔
      Real.log (L.toAddSubgroup.relIndex (Submodule.span ℤ (Set.range r)).toAddSubgroup) ≤ δ := by
  refine ⟨log_relIndex_le_of_indexLe lift coord G hpos hinner L hL b hb hyr, fun h ↦ ?_⟩
  have : Finite κ := Module.Finite.finite_basis b
  have : L.IsFullLattice ℚ := hb ▸ b.isFullLattice_span_range
  exact (indexLe_ofLattice_log_relIndex lift coord G hpos hinner L hL hyr hr
    (Submodule.IsFullLattice.relIndex_span_ne_zero L r)).mono h

end Index

section Basis

variable {C V S n : Type*} [Fintype C] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] [Fintype n]
  [DecidableEq n]
  (lift : V →ₗ[ℂ] S) (coord : S →ₗ[ℂ] (C → ℂ)) (G : Matrix C C ℚ)
  (hpos : (G.map (algebraMap ℚ ℂ)).PosDef)
  (hinner : ∀ x y : S, ⟪x, y⟫_ℂ = star (coord x) ⬝ᵥ (G.map (algebraMap ℚ ℂ) *ᵥ coord y))
  (L : Submodule ℤ (C → ℚ)) (hL : ∀ v ∈ L, ∀ w ∈ L, ∃ n : ℤ, v ⬝ᵥ (G *ᵥ w) = n)

/-- **The lower bound for a basis.** For the twisted lattice of `L` with injective `lift`, a
basis `y` of `V` with covolume at most `c` and index at most `δ` has `0 ≤ c + 2 δ`: the lower
bound for covolume and index with no auxiliary vectors and the trivial twist at every pair. -/
theorem ofLattice_add_two_mul_index_nonneg (hlift : Function.Injective lift) {y : n → V}
    (hy : LinearIndependent ℂ y) (hspan : Submodule.span ℂ (Set.range y) = ⊤) {c δ : ℝ}
    (hc : (ofLattice lift coord G hpos hinner L hL).CovolumeLE y c)
    (hδ : IndexLe (ofLattice lift coord G hpos hinner L hL).integralVectors y δ) :
    0 ≤ c + 2 * δ :=
  hc.add_two_mul_index_nonneg_of_span_eq_top hδ hy hspan (fun _ ↦ ofLattice_allowed ..)
    (by rwa [ofLattice_lift])

end Basis

end TwistedLattice

end TauCeti
