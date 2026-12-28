/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Basic

/-!
# Dominant diagonal matrices in `GL_m(R)` for a valuation

Given a valuation `v : Valuation R Γ₀` on a ring `R` and a finite preordered index type `m`, a
diagonal matrix `GeneralLinearGroup.diagonal t` (`t : m → Rˣ`) is *dominant* if its diagonal entries
have weakly
increasing multiplicative valuations (`i ≤ j → v (t i) ≤ v (t j)`).

This file packages these matrices as the submonoid `Valuation.dominantDiagSubmonoid v m` of
`GL m R`, defined as the image of `TauCeti.dominantTorus m v` under
`Matrix.GeneralLinearGroup.diagonal`:

* `Valuation.dominantDiagSubmonoid`: the submonoid `T⁺ ⊆ GL_m(R)` of dominant diagonal matrices.
* `Valuation.mem_dominantDiagSubmonoid_iff`: existential membership characterization.
* `Valuation.diagGL_mem_dominantDiagSubmonoid_iff`:
  `GeneralLinearGroup.diagonal t ∈ v.dominantDiagSubmonoid m` iff
  `i ↦ v (t i)` is monotone.
* `Valuation.diagGL_ite_inv_mem_dominantDiagSubmonoid`: if `v (ϖ : R) ≤ 1`, then
  `GeneralLinearGroup.diagonal (fun i ↦ if a ≤ i then ϖ⁻¹ else 1)` lies in
  `v.dominantDiagSubmonoid m`.
* `Valuation.dominantDiagSubmonoid_mul_comm`: elements of `v.dominantDiagSubmonoid m` commute
  when `R` is commutative.
* `Valuation.dominantDiagEntries`: the injective monoid homomorphism sending a dominant diagonal
  matrix to its tuple of diagonal entries; its range is `TauCeti.dominantTorus m v`
  (`Valuation.range_dominantDiagEntries`).
* `ValuationSubring.unitDiag`: the monoid homomorphism embedding integral unit diagonal matrices
  `d : m → Aˣ` into `A.valuation.dominantDiagSubmonoid m`.
* `ValuationSubring.unitDiag_mul_permutationGL`: commuting `A.unitDiag d` past
  `permutationGL σ` permutes its entries to `d ∘ ⇑σ`.
* `ValuationSubring.unitDiag_mulSingle_coe`,
  `ValuationSubring.unitDiag_mulSingle_mul_permutationGL`: evaluation of `A.unitDiag` on
  `Pi.mulSingle` and its commutation with `permutationGL σ`.
* `Valuation.IsEquiv.map_diagGL_mem_dominantDiagSubmonoid_iff`: invariance of
  `dominantDiagSubmonoid` under equivalent valuations.
-/

public section

open Matrix TauCeti

namespace Valuation

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀)
  {m : Type*} [Fintype m] [DecidableEq m] [Preorder m]

/-- The submonoid of `GL_m(R)` consisting of dominant diagonal matrices
`GeneralLinearGroup.diagonal t`, where
`t : m → Rˣ` has weakly increasing multiplicative valuations (`i ≤ j → v (t i) ≤ v (t j)`). -/
def dominantDiagSubmonoid (m : Type*) [Fintype m] [DecidableEq m] [Preorder m] :
    Submonoid (GL m R) :=
  (dominantTorus m v).map GeneralLinearGroup.diagonal

/-- A matrix lies in `v.dominantDiagSubmonoid m` iff it is `GeneralLinearGroup.diagonal t` for some
`t : m → Rˣ` with
weakly increasing multiplicative valuations. -/
theorem mem_dominantDiagSubmonoid_iff {g : GL m R} :
    g ∈ v.dominantDiagSubmonoid m ↔
      ∃ t : m → Rˣ, (Monotone fun i ↦ v (t i : R)) ∧ GeneralLinearGroup.diagonal t = g := by
  simp [dominantDiagSubmonoid]

/-- A diagonal matrix `GeneralLinearGroup.diagonal t` lies in `v.dominantDiagSubmonoid m` iff its
diagonal entries have
weakly increasing multiplicative valuations. -/
@[simp]
theorem diagGL_mem_dominantDiagSubmonoid_iff {t : m → Rˣ} :
    GeneralLinearGroup.diagonal t ∈ v.dominantDiagSubmonoid m ↔ Monotone fun i ↦ v (t i : R) := by
  simpa only [dominantDiagSubmonoid, mem_dominantTorus_iff] using
    (Submonoid.mem_map_iff_mem GeneralLinearGroup.diagonal_injective (S := dominantTorus m v)
        (x := t))

/-- The homomorphism sending a dominant diagonal matrix to its tuple of diagonal entries. -/
noncomputable def dominantDiagEntries (m : Type*) [Fintype m] [DecidableEq m] [Preorder m] :
    v.dominantDiagSubmonoid m →* (m → Rˣ) :=
  (dominantTorus m v).subtype.comp (Submonoid.equivMapOfInjective (dominantTorus m v) _
    (GeneralLinearGroup.diagonal_injective (R := R) (n := m))).symm.toMonoidHom

/-- A dominant diagonal matrix is the diagonal matrix of its entries. -/
@[simp]
theorem diagGL_dominantDiagEntries (g : v.dominantDiagSubmonoid m) :
    GeneralLinearGroup.diagonal (v.dominantDiagEntries m g) = (g : GL m R) :=
  (Submonoid.coe_equivMapOfInjective_apply _ _ GeneralLinearGroup.diagonal_injective _).symm.trans
    (congrArg Subtype.val (MulEquiv.apply_symm_apply _ g))

/-- The entries of the dominant diagonal matrix `GeneralLinearGroup.diagonal t` are `t`. -/
@[simp]
theorem dominantDiagEntries_mk (t : m → Rˣ)
    (ht : GeneralLinearGroup.diagonal t ∈ v.dominantDiagSubmonoid m) :
    v.dominantDiagEntries m ⟨GeneralLinearGroup.diagonal t, ht⟩ = t :=
  GeneralLinearGroup.diagonal_injective (v.diagGL_dominantDiagEntries _)

/-- The `i`-th entry of `v.dominantDiagEntries m g` is the `i`-th diagonal entry of `g`. -/
@[simp]
theorem coe_dominantDiagEntries_apply (g : v.dominantDiagSubmonoid m) (i : m) :
    (v.dominantDiagEntries m g i : R) = ((g : GL m R) : Matrix m m R) i i := by
  rw [← v.diagGL_dominantDiagEntries g, GeneralLinearGroup.coe_diagonal_apply, diagonal_apply_eq]

/-- A dominant diagonal matrix is determined by its entries. -/
theorem dominantDiagEntries_injective : Function.Injective (v.dominantDiagEntries m) :=
  fun g h hgh ↦ Subtype.ext <| by
    rw [← v.diagGL_dominantDiagEntries g, ← v.diagGL_dominantDiagEntries h, hgh]

/-- The entries of a dominant diagonal matrix form a dominant tuple. -/
theorem dominantDiagEntries_mem_dominantTorus (g : v.dominantDiagSubmonoid m) :
    v.dominantDiagEntries m g ∈ dominantTorus m v :=
  (mem_dominantTorus_iff m v).2 <| v.diagGL_mem_dominantDiagSubmonoid_iff.1 <| by
    rw [v.diagGL_dominantDiagEntries]
    exact g.property

/-- The tuples of entries of the dominant diagonal matrices are the dominant tuples. -/
theorem range_dominantDiagEntries :
    Set.range (v.dominantDiagEntries m) = dominantTorus m v := by
  ext t
  constructor
  · rintro ⟨g, rfl⟩
    exact v.dominantDiagEntries_mem_dominantTorus g
  · intro ht
    exact ⟨⟨_, v.diagGL_mem_dominantDiagSubmonoid_iff.2
      ((mem_dominantTorus_iff m v).1 ht)⟩, v.dominantDiagEntries_mk t _⟩

/-- If `v (ϖ : R) ≤ 1`, then the step diagonal matrix
`GeneralLinearGroup.diagonal (fun i ↦ if a ≤ i then ϖ⁻¹ else 1)` lies in
`v.dominantDiagSubmonoid m`. -/
theorem diagGL_ite_inv_mem_dominantDiagSubmonoid {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀) {m : Type*} [Fintype m]
    [DecidableEq m] [Preorder m] [DecidableLE m] {ϖ : Rˣ} (hϖ : v (ϖ : R) ≤ 1) (a : m) :
    GeneralLinearGroup.diagonal (fun i ↦ if a ≤ i then ϖ⁻¹ else 1) ∈ v.dominantDiagSubmonoid m := by
  have hne : v (ϖ : R) ≠ 0 :=
    left_ne_zero_of_mul (by rw [← map_mul, Units.mul_inv, map_one]; exact one_ne_zero)
  have h1 : 1 ≤ (v (ϖ : R))⁻¹ := (one_le_inv₀ (pos_iff_ne_zero.mpr hne)).mpr hϖ
  rw [diagGL_mem_dominantDiagSubmonoid_iff]
  intro i j hij
  by_cases hi : a ≤ i
  · simp [hi, hi.trans hij]
  · by_cases hj : a ≤ j <;> simp [hi, hj, h1]

/-- Elements of `v.dominantDiagSubmonoid m` commute when `R` is a commutative ring. -/
theorem dominantDiagSubmonoid_mul_comm {R Γ₀ : Type*} [CommRing R]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀)
    {m : Type*} [Fintype m] [DecidableEq m] [Preorder m]
    (s t : v.dominantDiagSubmonoid m) : s * t = t * s := by
  obtain ⟨ds, -, hds⟩ := v.mem_dominantDiagSubmonoid_iff.mp s.property
  obtain ⟨dt, -, hdt⟩ := v.mem_dominantDiagSubmonoid_iff.mp t.property
  exact Subtype.ext <| by
    simpa only [Submonoid.coe_mul, ← hds, ← hdt] using ((Commute.all ds dt).map
        GeneralLinearGroup.diagonal).eq

end Valuation

namespace ValuationSubring

variable {K : Type*} [Field K] (A : ValuationSubring K) {m : Type*} [Fintype m] [DecidableEq m]
  [Preorder m]

/-- The monoid homomorphism embedding integral unit diagonal matrices
`GeneralLinearGroup.diagonal d` (`d : m → Aˣ`)
into the dominant diagonal submonoid `A.valuation.dominantDiagSubmonoid m` of `GL_m(K)`. -/
def unitDiag : (m → Aˣ) →* A.valuation.dominantDiagSubmonoid m where
  toFun d :=
    ⟨GeneralLinearGroup.diagonal fun i ↦ Units.map (algebraMap A K : A →* K) (d i),
      (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr fun _ _ _ ↦ by simp⟩
  map_one' := Subtype.ext <| by simp
  map_mul' d e := Subtype.ext <| by
    simp only [Submonoid.coe_mul, ← map_mul]
    rfl

/-- The underlying element of `GL_m(K)` of `A.unitDiag d` is `Matrix.GeneralLinearGroup.diagonal` of
the mapped units. -/
@[simp]
theorem unitDiag_coe (d : m → Aˣ) :
    (A.unitDiag d : GL m K) = GeneralLinearGroup.diagonal fun i ↦
        Units.map (algebraMap A K : A →* K) (d i) := by
  rfl

/-- Moving an integral unit diagonal matrix `A.unitDiag d` past `permutationGL σ` permutes its
diagonal entries to `d ∘ ⇑σ`. -/
theorem unitDiag_mul_permutationGL (d : m → Aˣ) (σ : Equiv.Perm m) :
    (A.unitDiag d : GL m K) * permutationGL σ =
      permutationGL σ * (A.unitDiag (d ∘ ⇑σ) : GL m K) := by
  rw [unitDiag_coe, unitDiag_coe]
  exact diagGL_mul_permutationGL (k := K) σ (fun i ↦ Units.map (algebraMap A K : A →* K) (d i))

/-- On a single-coordinate unit diagonal `Pi.mulSingle i ε`, `A.unitDiag` maps to the
single-coordinate diagonal matrix in `GL_m(K)`. -/
theorem unitDiag_mulSingle_coe (i : m) (ε : Aˣ) :
    (A.unitDiag (Pi.mulSingle i ε) : GL m K) =
      GeneralLinearGroup.diagonal (Pi.mulSingle i (Units.map (algebraMap A K : A →* K) ε)) := by
  rw [unitDiag_coe]
  congr 1
  exact funext fun j ↦ Pi.apply_mulSingle
    (fun _ : m ↦ (Units.map (algebraMap A K : A →* K) : Aˣ → Kˣ)) (fun _ ↦ map_one _) i ε j

/-- Moving a single-coordinate integral unit diagonal past `permutationGL σ` shifts its active
index between `i` and `σ i`. -/
theorem unitDiag_mulSingle_mul_permutationGL (σ : Equiv.Perm m) (i : m) (ε : Aˣ) :
    (A.unitDiag (Pi.mulSingle (σ i) ε) : GL m K) * permutationGL σ =
      permutationGL σ * (A.unitDiag (Pi.mulSingle i ε) : GL m K) := by
  rw [unitDiag_mulSingle_coe, unitDiag_mulSingle_coe]
  exact (permutationGL_mul_diagGL_mulSingle σ i _).symm

end ValuationSubring

namespace Valuation.IsEquiv

variable {R S Γ₀ Γ₀' m : Type*} [CommRing R] [CommRing S]
  [LinearOrderedCommMonoidWithZero Γ₀] [LinearOrderedCommMonoidWithZero Γ₀']
  [Fintype m] [DecidableEq m] [Preorder m]
  {v : Valuation R Γ₀} {w : Valuation S Γ₀'} {ι : R →+* S}

/-- Under `ι : R →+* S` with `(w.comap ι).IsEquiv v`,
`GeneralLinearGroup.map ι (GeneralLinearGroup.diagonal t)` lies
in `w.dominantDiagSubmonoid m` iff `GeneralLinearGroup.diagonal t ∈ v.dominantDiagSubmonoid m`. -/
theorem map_diagGL_mem_dominantDiagSubmonoid_iff (hι : (w.comap ι).IsEquiv v) {t : m → Rˣ} :
    Matrix.GeneralLinearGroup.map ι (GeneralLinearGroup.diagonal t) ∈ w.dominantDiagSubmonoid m ↔
      GeneralLinearGroup.diagonal t ∈ v.dominantDiagSubmonoid m := by
  rw [TauCeti.map_diagGL, Valuation.diagGL_mem_dominantDiagSubmonoid_iff,
    Valuation.diagGL_mem_dominantDiagSubmonoid_iff]
  simpa only [TauCeti.mem_dominantTorus_iff, RingHom.toMonoidHom_eq_coe] using
    hι.map_mem_dominantTorus_iff (m := m) (t := t)

end Valuation.IsEquiv
