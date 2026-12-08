/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TraceCoordinates
public import TauCeti.Topology.Algebra.Group.FiniteType
import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RationalDual
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis
import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# Compactness of definite quotients and finiteness of classes

Let `E` be a CM field, `V = (J, x)` a hermitian space with an adelic frame of signs
`(1, …, 1)`, `G = G_∞ × G_f` the adelic unitary group, `Γ_V` the rational points of `V` in `G`
and `Γ_{V,f}` their image in `G_f`. This file proves that `Γ_V \ G` and `Γ_{V,f} \ G_f` are
compact, and so that `(Γ_{V,f}, K)` has finite type for every compact open subgroup `K` of `G_f`:
there are finitely many classes `Γ_{V,f} g K`, each with a finite stabiliser.

The argument is one direction of the compactness criterion of Mahler and Godement. The lattice
`Λ_W` of every space `W` of signs `(1, …, 1)` contains its hermitian dual, so it has a basis of
`E^n` of vectors of bounded length, the bound depending only on `E` and `n`. The Gram matrices of
these bases have integral entries bounded at every infinite place, so they take finitely many
values. Two points of `G_f` whose moved spaces give the same Gram matrix differ by a rational
isometry, up to a compact set.

## Main results

* `TauCeti.FramedHermitianSpace.instIsFullLatticeLattice`: `Λ_V` is a full `ℤ`-lattice in `E^n`.
* `TauCeti.FramedHermitianSpace.exists_basis_mem_lattice_norm_traceCoords_sq_le`: for signs
  `(1, …, 1)`, `Λ_V` contains a basis of `E^n` with squared trace lengths at most
  `[E : ℚ] · n² · |disc E|^(2/[E : ℚ])`.
* `TauCeti.FramedHermitianSpace.exists_finite_forall_exists_gram_mem`: these bases have finitely
  many Gram matrices.
* `TauCeti.FramedHermitianSpace.exists_isCompact_finiteRationalPoints_mul_eq_univ` and
  `TauCeti.FramedHermitianSpace.exists_isCompact_rationalPoints_mul_eq_univ`: some compact set
  has `Γ_{V,f}`-translates covering `G_f`, and `Γ_V`-translates covering `G`.
* `TauCeti.FramedHermitianSpace.compactSpace_quotient_finiteRationalPoints` and
  `TauCeti.FramedHermitianSpace.compactSpace_quotient_rationalPoints`: the coset spaces are
  compact.
* `TauCeti.FramedHermitianSpace.hasFiniteType_finiteRationalPoints`: `(Γ_{V,f}, K)` has finite
  type for every compact open `K`, in particular for every level.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, §§4–5.
* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61–93, §4.

## Attribution

The statements follow `New.Space.mahler_criterion`, `New.Space.exists_isCompact_of_bounded_frame`,
`New.Space.isCocompact_of_definite`, `New.Space.isCocompact_finitePart` and
`New.Space.hasFiniteType_of_isLevel` in `src/Lib/Adelic/Reduction/DefiniteClassSums.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). The short bases come from
`TauCeti.FramedHermitianSpace.exists_basis_traceCoords_sq_le_discr_relIndex` instead of the
short bases of the first minimum used there, so only the signs `(1, …, 1)` are treated.
-/

public section

open IsDedekindDomain Matrix Module NumberField
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-! ### The lattice is a full lattice -/

/-- **The lattice of a space lies between `m 𝓞_Eⁿ` and `m⁻¹ 𝓞_Eⁿ`** for some positive integer
`m`: multiplication by `m` carries the vectors with coordinates in `𝓞_E` into `Λ_V`, and `Λ_V`
into the vectors with coordinates in `𝓞_E`. -/
theorem exists_nsmul_mem_lattice_and_nsmul_mem_range {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) :
    ∃ m : ℕ, m ≠ 0 ∧
      (∀ y : ι → E, (∀ i, y i ∈ (algebraMap (𝓞 E) E).range) → m • y ∈ V.lattice) ∧
      ∀ y ∈ V.lattice, ∀ i, (m • y) i ∈ (algebraMap (𝓞 E) E).range := by
  let O := FiniteAdeleRing.integralAdeles (𝓞 E) E
  obtain ⟨m, hm, hma⟩ := NumberField.FiniteAdeleRing.exists_natCast_mul_forall_mem_integralAdeles
    (Sum.elim (fun p : ι × ι ↦ (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) p.1 p.2)
      fun p : ι × ι ↦ (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) p.1 p.2)
  have hcomp (y : ι → E) :
      algebraMap E 𝔸ᶠ[E] ∘ (m • y) = (m : 𝔸ᶠ[E]) • (algebraMap E 𝔸ᶠ[E] ∘ y) := by
    ext i
    simp [nsmul_eq_mul]
  -- If `m A` and `z` are integral, so is `A (m z)`.
  have hmul (A : Matrix ι ι 𝔸ᶠ[E]) (hA : ∀ i j, (m : 𝔸ᶠ[E]) * A i j ∈ O) (z : ι → 𝔸ᶠ[E])
      (hz : ∀ j, z j ∈ O) (i : ι) : (A *ᵥ ((m : 𝔸ᶠ[E]) • z)) i ∈ O := by
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Finset.mul_sum]
    refine sum_mem fun j _ ↦ ?_
    rw [← mul_assoc]
    exact mul_mem (hA i j) (hz j)
  refine ⟨m, hm, fun y hy ↦ ?_, fun y hy i ↦ ?_⟩
  · rw [mem_lattice_iff]
    intro i
    rw [hcomp]
    refine hmul _ (fun i j ↦ hma (Sum.inr (i, j))) _ (fun j ↦ ?_) i
    obtain ⟨a, ha⟩ := hy j
    rw [Function.comp_apply, ← ha, ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ a
  · -- `m y = x_f (m (x_f⁻¹ y))`
    have hy' : (m : 𝔸ᶠ[E]) • (algebraMap E 𝔸ᶠ[E] ∘ y) = (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) *ᵥ
        ((m : 𝔸ᶠ[E]) • ((↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ y))) := by
      rw [mulVec_smul, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    rw [← FiniteAdeleRing.algebraMap_mem_integralAdeles_iff,
      show algebraMap E 𝔸ᶠ[E] ((m • y) i) = _ from congrFun (hcomp y) i, hy']
    exact hmul _ (fun i j ↦ hma (Sum.inl (i, j))) _ (V.mem_lattice_iff.1 hy) i

/-- **The lattice of a space is a full lattice**: `Λ_V` is a finitely generated `ℤ`-submodule of
`E^n` spanning it over `ℚ`. -/
instance instIsFullLatticeLattice {s : ι → ℤˣ} (V : FramedHermitianSpace E s) :
    (V.lattice.restrictScalars ℤ).IsFullLattice ℚ := by
  -- `𝓞_Eⁿ`, a full lattice as the coordinatewise span of an integral basis
  let Λ₀ : Submodule ℤ (ι → E) :=
    Submodule.pi Set.univ fun _ ↦ Submodule.span ℤ (Set.range (integralBasis E))
  have hΛ₀ (y : ι → E) : y ∈ Λ₀ ↔ ∀ i, y i ∈ (algebraMap (𝓞 E) E).range := by
    simp [Λ₀, Submodule.mem_pi, mem_span_integralBasis]
  obtain ⟨m, hm, hin, hout⟩ := V.exists_nsmul_mem_lattice_and_nsmul_mem_range
  let u : ℚˣ := Units.mk0 (m : ℚ) (Nat.cast_ne_zero.2 hm)
  have hle₁ : u • Λ₀ ≤ V.lattice.restrictScalars ℤ := by
    rintro _ ⟨y, hy, rfl⟩
    rw [Submodule.restrictScalars_mem, DistribSMul.toLinearMap_apply, Units.val_mk0,
      Nat.cast_smul_eq_nsmul]
    exact hin y ((hΛ₀ y).1 hy)
  have hle₂ : V.lattice.restrictScalars ℤ ≤ u⁻¹ • Λ₀ := fun y hy ↦
    ⟨m • y, (hΛ₀ _).2 (hout y hy), by
      rw [DistribSMul.toLinearMap_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hm),
        one_smul]⟩
  have : (V.lattice.restrictScalars ℤ).IsLattice ℚ := Submodule.IsLattice.mono ℚ hle₂
  exact Submodule.IsFullLattice.of_le ℚ hle₁

/-! ### Short bases and their Gram matrices -/

/-- **Short bases of definite lattices.** For a space of signs `(1, …, 1)`, `Λ_V` contains a basis
of `E^n` whose vectors have squared trace length at most `[E : ℚ] · k² · (|disc E|²)^(1/[E : ℚ])`,
`k` the rank. -/
theorem exists_basis_mem_lattice_norm_traceCoords_sq_le
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    ∃ b : Basis ι E (ι → E), ∀ i, b i ∈ V.lattice ∧ ‖V.traceCoords (b i)‖ ^ 2 ≤
      (finrank ℚ E : ℝ) * (Fintype.card ι : ℝ) ^ 2 *
        (((discr E).natAbs : ℝ) ^ 2) ^ ((finrank ℚ E : ℝ)⁻¹) := by
  -- `Λ_V` contains its hermitian dual, so the dual index is `1`.
  have h := V.exists_basis_traceCoords_sq_le_discr_relIndex V.lattice
  rwa [AddSubgroup.relIndex_eq_one.mpr (Submodule.toAddSubgroup_mono V.gramDual_lattice_le),
    Nat.cast_one, mul_one] at h

/-- **Short bases have finitely many Gram matrices.** There is a finite set `S` of matrices over
`E` such that every space `W` of signs `(1, …, 1)` has an invertible `Y` whose columns lie in
`Λ_W` and whose Gram matrix `Y* J Y` lies in `S`, `J` the matrix of `W`. -/
theorem exists_finite_forall_exists_gram_mem :
    ∃ S : Set (Matrix ι ι E), S.Finite ∧ ∀ W : FramedHermitianSpace E (1 : ι → ℤˣ),
      ∃ Y : GL ι E, (∀ j, (Y : Matrix ι ι E).col j ∈ W.lattice) ∧
        (Y : Matrix ι ι E)ᴴ * W.gram * Y ∈ S := by
  set B : ℝ := (finrank ℚ E : ℝ) * (Fintype.card ι : ℝ) ^ 2 *
    (((discr E).natAbs : ℝ) ^ 2) ^ ((finrank ℚ E : ℝ)⁻¹)
  have hB : 0 ≤ B := by positivity
  refine ⟨Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦
      {x : E | IsIntegral ℤ x ∧ ∀ φ : E →+* ℂ, ‖φ x‖ ≤ B},
    Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ Embeddings.finite_of_norm_le E ℂ B, fun W ↦ ?_⟩
  obtain ⟨b, hb⟩ := W.exists_basis_mem_lattice_norm_traceCoords_sq_le
  let Y : GL ι E := ⟨(Pi.basisFun E ι).toMatrix b, b.toMatrix (Pi.basisFun E ι),
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩
  have hcol (j : ι) : (Y : Matrix ι ι E).col j = b j :=
    funext fun i ↦ by simp [Y, Basis.toMatrix_apply]
  -- Lengths are at most trace lengths, which are `√2` times larger.
  have hlen (j : ι) : W.vectorLength (b j) ≤ √B := by
    have h2 : ‖W.traceCoords (b j)‖ ^ 2 = 2 * W.vectorLength (b j) ^ 2 := by
      rw [traceCoords_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt zero_le_two, vectorLength_def]
    exact Real.le_sqrt_of_sq_le (by nlinarith [(hb j).2, sq_nonneg (W.vectorLength (b j))])
  refine ⟨Y, fun j ↦ by rw [hcol]; exact (hb j).1, fun i _ j _ ↦ ⟨?_, fun φ ↦ ?_⟩⟩
  · rw [conjTranspose_mul_mul_apply, hcol, hcol]
    exact W.isIntegral_star_dotProduct_gram_mulVec (hb j).1 (hb i).1
  · rw [conjTranspose_mul_mul_apply, hcol, hcol, ← InfinitePlace.apply]
    calc _ ≤ ‖W.archCoordsAt _ (b i)‖ * ‖W.archCoordsAt _ (b j)‖ := W.infinitePlace_gram_le _ _ _
      _ ≤ W.vectorLength (b i) * W.vectorLength (b j) :=
        mul_le_mul (W.norm_archCoordsAt_le_vectorLength _ _)
          (W.norm_archCoordsAt_le_vectorLength _ _) (norm_nonneg _) (W.vectorLength_nonneg _)
      _ ≤ √B * √B := mul_le_mul (hlen i) (hlen j) (W.vectorLength_nonneg _) (Real.sqrt_nonneg _)
      _ = B := Real.mul_self_sqrt hB

/-! ### Compactness of the quotients -/

/-- **Mahler's criterion for definite spaces, finite part.** For a space `V` of signs
`(1, …, 1)` there is a compact set `C ⊆ G_f` whose left translates by `Γ_{V,f}` cover `G_f`. -/
theorem exists_isCompact_finiteRationalPoints_mul_eq_univ
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    ∃ C : Set (finiteAdelicUnitaryGroup E ι), IsCompact C ∧
      (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι)) * C = Set.univ := by
  obtain ⟨S, hS, hgram⟩ := exists_finite_forall_exists_gram_mem (E := E) (ι := ι)
  -- For each `h ∈ G_f` choose a short basis `Y h` of the moved space `V · h`.
  choose Y hY hYS using fun h : finiteAdelicUnitaryGroup E ι ↦
    hgram (MulOpposite.op (adelicUnitaryGroup.ofFinite E 1 h) • V)
  let T (h : finiteAdelicUnitaryGroup E ι) : Matrix ι ι E := (Y h : Matrix ι ι E)ᴴ * V.gram * Y h
  let rep : Matrix ι ι E → finiteAdelicUnitaryGroup E ι := Function.invFun T
  let F : Set (Matrix ι ι 𝔸ᶠ[E]) := (fun A ↦ ((GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E])
    (Y (rep A))⁻¹ * V.frame.2 : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])) '' S
  let K : Set (Matrix ι ι 𝔸ᶠ[E]) :=
    Set.matrix (FiniteAdeleRing.integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]) * F
  have hK : IsCompact K :=
    (FiniteAdeleRing.isCompact_integralAdeles (R := 𝓞 E) (K := E)).matrix.mul
      (hS.image _).isCompact
  let emb (g : finiteAdelicUnitaryGroup E ι) : Matrix ι ι 𝔸ᶠ[E] := (g : GL ι 𝔸ᶠ[E])
  have hemb : Topology.IsClosedEmbedding emb := by
    have hf := unitaryGroupOf.isClosedEmbedding_val (A := (1 : Matrix ι ι 𝔸ᶠ[E])) isUnit_one
    rwa [unitaryGroupOf_one] at hf
  refine ⟨(emb ⁻¹' K)⁻¹, (hemb.isCompact_preimage hK).inv, Set.eq_univ_of_forall fun h ↦ ?_⟩
  -- With `Y' = Y (rep (T h))`, of the same Gram matrix as `Y h`, the rational isometry
  -- `γ = Y' (Y h)⁻¹` has `(γ h)⁻¹ = ((x_f h)⁻¹ Y h) (Y'⁻¹ x_f)`, and `(x_f h)⁻¹ Y h` is integral.
  set Y' := Y (rep (T h))
  -- `T (rep (T h)) = T h`, with `T` unfolded
  have hT : (Y' : Matrix ι ι E)ᴴ * V.gram * Y' = (Y h : Matrix ι ι E)ᴴ * V.gram * Y h :=
    Function.invFun_eq (f := T) ⟨h, rfl⟩
  have hγ : Y' * (Y h)⁻¹ ∈ unitaryGroupOf V.gram := by
    rw [mem_unitaryGroupOf_iff, Units.val_mul, star_mul, star_eq_conjTranspose,
      star_eq_conjTranspose]
    calc _ = (↑(Y h)⁻¹ : Matrix ι ι E)ᴴ * ((Y' : Matrix ι ι E)ᴴ * V.gram * Y') * ↑(Y h)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (↑(Y h) * ↑(Y h)⁻¹ : Matrix ι ι E)ᴴ * V.gram * (↑(Y h) * ↑(Y h)⁻¹) := by
          rw [hT, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = V.gram := by rw [Units.mul_inv, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  let γ : unitaryGroupOf V.gram := ⟨_, hγ⟩
  have hγf : V.finiteRationalEmbedding γ ∈ V.finiteRationalPoints := by
    rw [finiteRationalPoints_def]
    exact ⟨γ, rfl⟩
  refine ⟨(V.finiteRationalEmbedding γ)⁻¹, inv_mem hγf, V.finiteRationalEmbedding γ * h, ?_,
    inv_mul_cancel_left _ _⟩
  have hGL : (((V.finiteRationalEmbedding γ * h)⁻¹ : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
      (V.frame.2 * h)⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (Y h) *
        (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y'⁻¹ * V.frame.2) := by
    rw [InvMemClass.coe_inv, Subgroup.coe_mul, coe_finiteRationalEmbedding]
    simp only [γ, map_mul, map_inv]
    group
  rw [Set.mem_inv, Set.mem_preimage]
  simp only [emb]
  rw [hGL, Units.val_mul, Units.val_mul]
  -- `T h ∈ S`, the moved space having the Gram matrix of `V`; its factor in `F` is the one at `T h`
  refine ⟨_, fun i j ↦ ?_, _, ⟨T h, by simpa only [gram_smul] using hYS h, rfl⟩, rfl⟩
  -- the column `j` of `(x_f h)⁻¹ Y h` is `(x_f h)⁻¹` applied to a vector of `Λ_{V · h}`
  have hj := (mem_lattice_iff _).1 (hY h j) i
  have hframe : (MulOpposite.op (adelicUnitaryGroup.ofFinite E 1 h) • V).frame.2 =
      V.frame.2 * h := by
    simp [frame_smul, adelicUnitaryGroup.coe_ofFinite]
  rw [hframe] at hj
  convert hj using 1
  simp [Matrix.mul_apply, mulVec, dotProduct, Matrix.col]

/-- **Mahler's criterion for definite spaces.** For a space `V` of signs `(1, …, 1)` there is a
compact set `C ⊆ G` whose left translates by `Γ_V` cover `G`. -/
theorem exists_isCompact_rationalPoints_mul_eq_univ (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    ∃ C : Set (adelicUnitaryGroup E (1 : ι → ℤˣ)), IsCompact C ∧
      (V.rationalPoints : Set (adelicUnitaryGroup E (1 : ι → ℤˣ))) * C = Set.univ := by
  -- Take the preimage of the compact set of the finite part, compact as `G_∞` is compact.
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_finiteRationalPoints_mul_eq_univ
  refine ⟨adelicUnitaryGroup.finitePart E 1 ⁻¹' C,
    (adelicUnitaryGroup.isProperMap_finitePart 1).isCompact_preimage hC,
    Set.eq_univ_of_forall fun g ↦ ?_⟩
  obtain ⟨_, ⟨γ, rfl⟩, c, hc, hγc⟩ :=
    (finiteRationalPoints_def V ▸ hΓC.ge (Set.mem_univ (adelicUnitaryGroup.finitePart E 1 g)) :
      adelicUnitaryGroup.finitePart E 1 g ∈
        (V.finiteRationalEmbedding.range : Set (finiteAdelicUnitaryGroup E ι)) * C)
  have hγ : V.rationalEmbedding γ ∈ V.rationalPoints := by
    rw [rationalPoints_def]
    exact ⟨γ, rfl⟩
  refine ⟨V.rationalEmbedding γ, hγ, (V.rationalEmbedding γ)⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
  rw [Set.mem_preimage, map_mul, map_inv, finitePart_rationalEmbedding, ← hγc, inv_mul_cancel_left]
  exact hc

/-- **Compactness of the definite quotient.** For a space `V` of signs `(1, …, 1)`, the coset space
`G ⧸ Γ_V` is compact. -/
instance compactSpace_quotient_rationalPoints (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    CompactSpace (adelicUnitaryGroup E (1 : ι → ℤˣ) ⧸ V.rationalPoints) := by
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_rationalPoints_mul_eq_univ
  exact V.rationalPoints.compactSpace_quotient_of_isCompact_mul_eq_univ hC hΓC

/-- **Compactness of the finite definite quotient.** For a space `V` of signs `(1, …, 1)`, the
coset space `G_f ⧸ Γ_{V,f}` is compact. -/
instance compactSpace_quotient_finiteRationalPoints (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    CompactSpace (finiteAdelicUnitaryGroup E ι ⧸ V.finiteRationalPoints) := by
  obtain ⟨C, hC, hΓC⟩ := V.exists_isCompact_finiteRationalPoints_mul_eq_univ
  exact V.finiteRationalPoints.compactSpace_quotient_of_isCompact_mul_eq_univ hC hΓC

/-- **Finiteness of classes for definite spaces.** For a space `V` of signs `(1, …, 1)` and a
compact open subgroup `K` of `G_f`, the pair `(Γ_{V,f}, K)` has finite type: there are finitely
many classes `Γ_{V,f} g K`, and every stabiliser `Γ_{V,f} ∩ g K g⁻¹` is finite. -/
theorem hasFiniteType_finiteRationalPoints (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK_open : IsOpen (K : Set (finiteAdelicUnitaryGroup E ι)))
    (hK_compact : IsCompact (K : Set (finiteAdelicUnitaryGroup E ι))) :
    HasFiniteType V.finiteRationalPoints K :=
  V.finiteRationalPoints.hasFiniteType_of_compactSpace_quotient K hK_open hK_compact

end TauCeti.FramedHermitianSpace

namespace TauCeti.IsUnitaryLevel

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- For a space `V` of signs `(1, …, 1)` and a level `K`, the pair `(Γ_{V,f}, K)` has finite
type. -/
theorem hasFiniteType_finiteRationalPoints {K : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hK : IsUnitaryLevel K) (V : FramedHermitianSpace E (1 : ι → ℤˣ)) :
    HasFiniteType V.finiteRationalPoints K :=
  V.hasFiniteType_finiteRationalPoints hK.isOpen hK.isCompact

end TauCeti.IsUnitaryLevel
