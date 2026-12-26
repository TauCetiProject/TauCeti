/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Sum.Order
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.IsotropicFlag.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.KlingenLevel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.SiegelParabolic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Borel subgroup of the symplectic similitude group

Let `l` be a finite linear order and write `e_i`, `f_i` for the standard symplectic basis of
`R^(l ⊕ l)`, indexed by `inl i` and `inr i`. The **flag order** (`TauCeti.GSp.flagRank`) lists the
`e_i` in increasing order and then the `f_i` in decreasing order. For `l = Fin m` this is the order
of `TauCeti.GLSymplecticFin.IsotropicFlag.flagOrder m`. The **Borel subgroup**
`TauCeti.GSp.borel l R` consists of the similitudes that are upper triangular in the flag order.

Write a similitude in blocks as `γ = (A B; C D)`. Then `γ` lies in the Borel subgroup exactly when
`A` is upper triangular and `C = 0` (`TauCeti.GSp.mem_borel_iff`). There is no condition on `D`,
because `A Dᵀ` is then a scalar matrix and `D` is lower triangular.

Over any commutative ring, the orbit of the `j`-th basis vector under the Borel subgroup consists
of the vectors whose coordinate at `j` is a unit and whose coordinates after `j` in flag order
vanish (`TauCeti.GSp.exists_mem_borel_mulVec_single_eq_iff`).

## Main definitions

* `TauCeti.GSp.flagRank`: the ranking of `l ⊕ l` by the flag order.
* `TauCeti.GSp.borel`: the Borel subgroup of `GSp(l ⊕ l, R)`.
* `TauCeti.GSp.borelDiag`: the diagonal of its elements, a homomorphism to `l ⊕ l → Rˣ`.

## Main results

* `TauCeti.GSp.mem_borel_iff`: the description in blocks.
* `TauCeti.GSp.borel_le_siegelParabolic`, `TauCeti.GSp.borel_le_klingenParabolic`: the Borel
  subgroup lies in the Siegel parabolic and, over a field, in the Klingen parabolic of the first
  basis vector.
* `TauCeti.GSp.map_mem_borel`, `TauCeti.GSp.comap_borel`, `TauCeti.GSp.borelDiag_map`: change of
  ring.
* `TauCeti.GSp.exists_mem_borel_mulVec_single_eq_iff`: the orbits of the basis vectors.
* `TauCeti.GSp.exists_mem_borel_mulVec_single_eq`: an element of the Borel subgroup with prescribed
  value at a basis vector that preserves the line of the paired basis vector.
* `TauCeti.GSp.inclusion_mulEquivGLSymplectic_mem_borel_iff`: for `l = Fin m`, a symplectic matrix
  lies in the Borel subgroup exactly when it lies in
  `TauCeti.GLSymplecticFin.IsotropicFlag.matrixSubgroup m`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §24.6 (symplectic groups and isotropic flags).
-/

public section

open Matrix

namespace TauCeti

namespace GSp

/-! ### The flag order -/

section FlagRank

variable (l : Type*)

/-- The **flag order** on the indices of the standard symplectic basis, as a ranking: the `e_i`
come first, in increasing order, and the `f_i` follow in decreasing order. -/
def flagRank (x : l ⊕ l) : l ⊕ₗ lᵒᵈ :=
  toLex (x.map id OrderDual.toDual)

/-- Different basis vectors have different ranks in flag order. -/
theorem flagRank_injective : Function.Injective (flagRank l) :=
  toLex.injective.comp (Sum.map_injective.2 ⟨Function.injective_id, OrderDual.toDual.injective⟩)

variable {l} [LT l]

/-- The flag order is the given order on the `e_i`. -/
@[simp]
theorem flagRank_inl_lt_inl_iff {i j : l} :
    flagRank l (Sum.inl i) < flagRank l (Sum.inl j) ↔ i < j := by
  simp [flagRank]

/-- The flag order is the reversed order on the `f_i`. -/
@[simp]
theorem flagRank_inr_lt_inr_iff {i j : l} :
    flagRank l (Sum.inr i) < flagRank l (Sum.inr j) ↔ j < i := by
  simp [flagRank]

/-- Every `e_i` comes before every `f_j` in flag order. -/
@[simp]
theorem flagRank_inl_lt_inr (i j : l) : flagRank l (Sum.inl i) < flagRank l (Sum.inr j) := by
  simp [flagRank]

/-- No `f_i` comes before an `e_j` in flag order. -/
@[simp]
theorem not_flagRank_inr_lt_inl (i j : l) : ¬flagRank l (Sum.inr i) < flagRank l (Sum.inl j) := by
  simp [flagRank]

end FlagRank

/-! ### The Borel subgroup -/

section Borel

variable (l R : Type*) [Fintype l] [LinearOrder l] [CommRing R]

/-- The **Borel subgroup** of `GSp(l ⊕ l, R)`: the similitudes that are upper triangular in flag
order. -/
def borel : Subgroup (GSp l R) :=
  (blockTriangularGroup R (flagRank l)).comap (GSp l R).subtype

variable {l R} {M : GSp l R}

/-- A similitude lies in the Borel subgroup exactly when its entries below the diagonal in flag
order vanish. -/
theorem mem_borel_iff_blockTriangular :
    M ∈ borel l R ↔
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).BlockTriangular (flagRank l) := by
  rw [borel, Subgroup.mem_comap, Subgroup.coe_subtype, mem_blockTriangularGroup_iff]

/-- **The Borel subgroup in blocks**: `(A B; C D)` lies in the Borel subgroup exactly when `A` is
upper triangular and `C = 0`. -/
@[simp]
theorem mem_borel_iff :
    M ∈ borel l R ↔
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₁.IsUpperTriangular ∧
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁ = 0 := by
  rw [mem_borel_iff_blockTriangular]
  refine ⟨fun h ↦ ⟨fun i j hij ↦ ?_, ?_⟩, ?_⟩
  · rw [toBlocks₁₁, of_apply]
    exact h (flagRank_inl_lt_inl_iff.mpr hij)
  · ext i j
    rw [toBlocks₂₁, of_apply, Matrix.zero_apply]
    exact h (flagRank_inl_lt_inr j i)
  rintro ⟨hA, hC⟩
  obtain _ | _ := isEmpty_or_nonempty l
  · exact fun i ↦ isEmptyElim i
  -- `A Dᵀ` is a scalar matrix and `A⁻¹` is upper triangular, so `D` is lower triangular.
  set A : GL l R := upperLeftHom l R ⟨M, mem_siegelParabolic_iff.2 hC⟩
  set D := ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₂
  have hAD : (A : Matrix l l R) * Dᵀ = (multiplier l R M : R) • 1 := by
    simpa [A] using toBlocks₁₁_mul_transpose_toBlocks₂₂_of_toBlocks₂₁_eq_zero hC
  have hD : Dᵀ = (multiplier l R M : R) • ((A⁻¹ : GL l R) : Matrix l l R) := by
    rw [← Matrix.one_mul Dᵀ, ← Units.inv_mul A, Matrix.mul_assoc, hAD, Matrix.mul_smul,
      Matrix.mul_one]
  have hA' : A⁻¹ ∈ upperTriangularGroup l R :=
    inv_mem (UpperTriangularGroup.mem_iff.2 (by simpa [A] using hA))
  rintro (i | i) (j | j) hij
  · have h := hA (flagRank_inl_lt_inl_iff.mp hij)
    rwa [toBlocks₁₁, of_apply] at h
  · exact absurd hij (not_flagRank_inr_lt_inl j i)
  · have h := congrFun (congrFun hC i) j
    rwa [toBlocks₂₁, of_apply, Matrix.zero_apply] at h
  · have h : Dᵀ j i = 0 := by
      rw [hD, Matrix.smul_apply,
        UpperTriangularGroup.mem_iff.1 hA' (flagRank_inr_lt_inr_iff.mp hij), smul_zero]
    simpa [D, toBlocks₂₂] using h

variable (l R) in
/-- For nonempty `l`, the Borel subgroup lies in the Siegel parabolic subgroup. -/
theorem borel_le_siegelParabolic [Nonempty l] : borel l R ≤ siegelParabolic l R :=
  fun _ hM ↦ mem_siegelParabolic_iff.2 (mem_borel_iff.1 hM).2

/-- Over a field, the Borel subgroup lies in the Klingen parabolic subgroup of the first basis
vector: it stabilises the line of `e_i` when `i` is the least index. -/
theorem borel_le_klingenParabolic {K : Type*} [Field K] {i : l} (hi : IsBot i) :
    borel l K ≤ klingenParabolic l K i := by
  intro M hM
  rw [mem_borel_iff_blockTriangular] at hM
  refine mem_klingenParabolic_iff.2 fun k hk ↦ hM ?_
  rcases k with k | k
  · exact flagRank_inl_lt_inl_iff.2 ((hi k).lt_of_ne fun h ↦ hk (congrArg Sum.inl h.symm))
  · exact flagRank_inl_lt_inr i k

variable (l R) in
/-- The **diagonal** of the elements of the Borel subgroup, as a homomorphism to `l ⊕ l → Rˣ`. It is
multiplicative because the matrices in the Borel subgroup are triangular. -/
def borelDiag : borel l R →* (l ⊕ l → Rˣ) :=
  MulEquiv.piUnits.toMonoidHom.comp <| MonoidHom.toHomUnits
    { toFun := fun b ↦ (((b : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).diag
      map_one' := by simp
      map_mul' := fun b c ↦ (mem_borel_iff_blockTriangular.1 b.property).diag_mul
        (flagRank_injective l) (mem_borel_iff_blockTriangular.1 c.property) }

/-- The coordinates of `borelDiag l R b` are the diagonal entries of `b`. -/
@[simp]
theorem coe_borelDiag_apply (b : borel l R) (j : l ⊕ l) :
    (borelDiag l R b j : R) = (((b : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) j j := by
  simp [borelDiag]

/-- The diagonal entries of an element of the Borel subgroup are units. -/
theorem isUnit_apply_self_of_mem_borel (hM : M ∈ borel l R) (j : l ⊕ l) :
    IsUnit (((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) j j) :=
  ⟨borelDiag l R ⟨M, hM⟩ j, coe_borelDiag_apply _ j⟩

section Map

variable {S : Type*} [CommRing S]

/-- A ring morphism carries the Borel subgroup into the Borel subgroup. -/
theorem map_mem_borel (f : R →+* S) (hM : M ∈ borel l R) : map l f M ∈ borel l S := by
  rw [mem_borel_iff_blockTriangular] at hM ⊢
  intro i j hij
  simp [hM hij]

/-- Along an injective ring morphism, the Borel subgroup is the preimage of the Borel subgroup. -/
theorem comap_borel {f : R →+* S} (hf : Function.Injective f) :
    (borel l S).comap (map l f) = borel l R := by
  refine le_antisymm (fun M hM ↦ ?_) fun M hM ↦ map_mem_borel f hM
  rw [Subgroup.mem_comap, mem_borel_iff_blockTriangular] at hM
  exact mem_borel_iff_blockTriangular.2 fun i j hij ↦ hf (by simpa using hM hij)

/-- The diagonal commutes with change of ring. -/
theorem borelDiag_map (f : R →+* S) (b : borel l R) :
    borelDiag l S ⟨map l f b, map_mem_borel f b.property⟩ =
      fun j ↦ Units.map f (borelDiag l R b j) := by
  ext j
  simp

/-- Let `f : R →+* S` be injective, and let `χ` be a homomorphism from `l ⊕ l → Sˣ` that is trivial
on the image of `l ⊕ l → Rˣ`. Then `χ` is trivial on the diagonals of the elements of the Borel
subgroup that come from `GSp(l ⊕ l, R)`. -/
theorem map_borelDiag_eq_one_of_mem_range {f : R →+* S} (hf : Function.Injective f) {N : Type*}
    [Monoid N] {χ : (l ⊕ l → Sˣ) →* N} (hχ : ∀ u : l ⊕ l → Rˣ, χ (fun j ↦ Units.map f (u j)) = 1)
    {b : borel l S} (hb : (b : GSp l S) ∈ (map l f).range) : χ (borelDiag l S b) = 1 := by
  obtain ⟨b, hbS⟩ := b
  obtain ⟨b₀, rfl⟩ := hb
  have hb₀ : b₀ ∈ borel l R := by rwa [← comap_borel hf, Subgroup.mem_comap]
  rw [borelDiag_map f ⟨b₀, hb₀⟩, hχ]

end Map

end Borel

/-! ### The orbits of the basis vectors -/

section Orbits

variable {l R : Type*} [Fintype l] [LinearOrder l] [CommRing R] {x : l ⊕ l → R}

/-- **Similitudes with a prescribed value at `f_a`.** If the coordinate of a vector `x` at `inr a`
is a unit `u`, then some similitude `γ` maps the basis vector `f_a` to `x` and `e_a` to `u⁻¹ e_a`.
If the coordinates of `x` after `inr a` in flag order vanish, then `γ` can be taken in the Borel
subgroup. -/
theorem exists_mulVec_single_inr_eq {a : l} (u : Rˣ) (ha : x (Sum.inr a) = u) :
    ∃ γ : GSp l R,
      ((γ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inr a) 1 = x ∧
      ((γ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inl a) 1 =
        Pi.single (Sum.inl a) (↑u⁻¹ : R) ∧
      ((∀ i, flagRank l (Sum.inr a) < flagRank l i → x i = 0) → γ ∈ borel l R) := by
  -- Take `γ = (B⁻¹, B⁻¹ S; 0, Bᵀ)` for the matrix `B`, which is `1` with its `a`-th row replaced by
  -- the lower half of `x`, and a symmetric `S` whose `a`-th column gives the upper half.
  have hdet : (updateRow 1 a (x ∘ Sum.inr)).det = u := (det_updateRow_one a _).trans ha
  set B : GL l R := GeneralLinearGroup.mk'' _ (hdet ▸ u.isUnit) with hBx
  set s : l → R := (B : Matrix l l R) *ᵥ (x ∘ Sum.inl) with hs
  set S : Matrix l l R := of fun i j ↦ if j = a then s i else if i = a then s j else 0 with hSs
  have hS : S.IsSymm := by
    ext i j
    simp only [hSs, transpose_apply, of_apply]
    split_ifs <;> simp_all
  have hcol : (((B⁻¹ : GL l R) : Matrix l l R) * S).col a = x ∘ Sum.inl := by
    rw [col_mul_eq_mulVec_col, show S.col a = s by ext i; simp [hSs], hs, mulVec_mulVec,
      Units.inv_mul, one_mulVec]
  have hBa : (B⁻¹ : GL l R).val *ᵥ Pi.single a 1 = Pi.single a (↑u⁻¹ : R) := by
    rw [show Pi.single a 1 = (B : Matrix l l R) *ᵥ Pi.single a (↑u⁻¹ : R) by
      ext i
      obtain rfl | hi := eq_or_ne i a
      · simp [hBx, ha]
      · simp [hBx, hi, Matrix.one_apply_ne hi], mulVec_mulVec, Units.inv_mul, one_mulVec]
  refine ⟨blockUpperTriangularOf l R B⁻¹ S hS, ?_, ?_, fun hx ↦ mem_borel_iff.2 ⟨?_, by simp⟩⟩
  · rw [mulVec_single_one]
    ext (i | i)
    · simpa using congrFun hcol i
    · simp [hBx]
  · rw [mulVec_single_one] at hBa ⊢
    ext (i | i)
    · simpa [Pi.single_apply] using congrFun hBa i
    · simp
  · have hB : (updateRow 1 a (x ∘ Sum.inr)).IsUpperTriangular := by
      intro i c (hci : c < i)
      obtain rfl | hi := eq_or_ne i a
      · simpa using hx (Sum.inr c) (by simpa using hci)
      · simp [hi, Matrix.one_apply_ne' hci.ne]
    simpa using UpperTriangularGroup.mem_iff.1 (inv_mem (UpperTriangularGroup.mem_iff.2 hB) :
      B⁻¹ ∈ upperTriangularGroup l R)

/-- The case `j = inl a` of `TauCeti.GSp.exists_mem_borel_mulVec_single_eq`, through the matrix
`(A 0; 0 (A⁻¹)ᵀ)` where `A` is `1` with its `a`-th column replaced by the upper half of `x`. -/
private theorem exists_mem_borel_mulVec_single_inl_eq {a : l} (u : Rˣ) (ha : x (Sum.inl a) = u)
    (hx : ∀ i, flagRank l (Sum.inl a) < flagRank l i → x i = 0) :
    ∃ b ∈ borel l R,
      ((b : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inl a) 1 = x ∧
      ((b : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single (Sum.inr a) 1 =
        Pi.single (Sum.inr a) (↑u⁻¹ : R) := by
  have hA : (updateCol 1 a (x ∘ Sum.inl)).IsUpperTriangular := by
    intro i c (hci : c < i)
    obtain rfl | hc := eq_or_ne c a
    · simpa using hx (Sum.inl i) (by simpa using hci)
    · simp [hc, Matrix.one_apply_ne' hci.ne]
  have hdet : (updateCol 1 a (x ∘ Sum.inl)).det = u := (det_one_updateCol a _).trans ha
  set A : GL l R := GeneralLinearGroup.mk'' _ (hdet ▸ u.isUnit) with hAx
  have hAa : Pi.single a 1 ᵥ* ((A⁻¹ : GL l R) : Matrix l l R) = Pi.single a (↑u⁻¹ : R) := by
    rw [show Pi.single a 1 = Pi.single a (↑u⁻¹ : R) ᵥ* (A : Matrix l l R) by
      ext i
      obtain rfl | hi := eq_or_ne i a
      · simp [hAx, ha]
      · simp [hAx, hi, Matrix.one_apply_ne' hi], vecMul_vecMul, Units.mul_inv, vecMul_one]
  refine ⟨blockUpperTriangularOf l R A 0 isSymm_zero,
    mem_borel_iff.2 ⟨by simpa [hAx] using hA, by simp⟩, ?_, ?_⟩
  · rw [mulVec_single_one]
    ext (i | i)
    · simp [hAx]
    · simpa using (hx (Sum.inr i) (by simp)).symm
  · rw [mulVec_single_one]
    rw [single_one_vecMul] at hAa
    ext (i | i)
    · simp
    · simpa [Pi.single_apply] using congrFun hAa i

/-- If the coordinate of a vector `x` at `j` is a unit `u` and the coordinates of `x` after `j` in
flag order vanish, then some element of the Borel subgroup maps the `j`-th basis vector to `x` and
the paired basis vector to its multiple by `u⁻¹`. -/
theorem exists_mem_borel_mulVec_single_eq {j : l ⊕ l} (u : Rˣ) (hj : x j = u)
    (hx : ∀ i, flagRank l j < flagRank l i → x i = 0) :
    ∃ b ∈ borel l R,
      ((b : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single j 1 = x ∧
      ((b : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single j.swap 1 =
        Pi.single j.swap (↑u⁻¹ : R) := by
  rcases j with a | a
  · exact exists_mem_borel_mulVec_single_inl_eq u hj hx
  · obtain ⟨b, h₁, h₂, h₃⟩ := exists_mulVec_single_inr_eq u hj
    exact ⟨b, h₃ hx, h₁, h₂⟩

/-- **The orbits of the basis vectors under the Borel subgroup.** The images of the `j`-th basis
vector under the Borel subgroup are the vectors whose coordinate at `j` is a unit and whose
coordinates after `j` in flag order vanish. -/
theorem exists_mem_borel_mulVec_single_eq_iff {j : l ⊕ l} :
    (∃ b ∈ borel l R, ((b : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ Pi.single j 1 = x) ↔
      IsUnit (x j) ∧ ∀ i, flagRank l j < flagRank l i → x i = 0 := by
  refine ⟨?_, fun ⟨hj, hx⟩ ↦ ?_⟩
  · rintro ⟨b, hb, rfl⟩
    rw [mulVec_single_one]
    exact ⟨isUnit_apply_self_of_mem_borel hb j, fun i hi ↦ mem_borel_iff_blockTriangular.1 hb hi⟩
  · obtain ⟨b, hb, hbx, -⟩ := exists_mem_borel_mulVec_single_eq hj.unit hj.unit_spec.symm hx
    exact ⟨b, hb, hbx⟩

end Orbits

/-! ### Comparison with the isotropic flag subgroup of the symplectic group -/

/-- For `l = Fin m`, a symplectic matrix lies in the Borel subgroup of `GSp` exactly when it lies in
the isotropic flag subgroup `TauCeti.GLSymplecticFin.IsotropicFlag.matrixSubgroup m`. -/
theorem inclusion_mulEquivGLSymplectic_mem_borel_iff {R : Type*} [CommRing R] {m : ℕ}
    {M : GLSymplecticFin m R} :
    Subgroup.inclusion (GLSymplectic_le_GSp (Fin m) R)
        (GLSymplecticFin.mulEquivGLSymplectic m R M) ∈ borel (Fin m) R ↔
      M ∈ GLSymplecticFin.IsotropicFlag.matrixSubgroup m := by
  rw [mem_borel_iff, GLSymplecticFin.IsotropicFlag.mem_matrixSubgroup_iff_castAdd]
  simp [Matrix.BlockTriangular, toBlocks₁₁, toBlocks₂₁, ← Matrix.ext_iff]

end GSp

end TauCeti
