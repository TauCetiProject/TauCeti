/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.HeckeRing.GLn.PrimeDecomposition
public import TauCeti.NumberTheory.HeckeRing.Multiplication
import TauCeti.LinearAlgebra.Matrix.ChainConjugate
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Equivalence

/-!
# The leading coefficient of a product of diagonal double cosets

For positive divisibility chains `a` and `b`, the double coset `T(a b)` occurs in the product
`T(a) · T(b)` of the integral Hecke ring of `(SL_n(ℤ), Δ)` with coefficient exactly one. For
`p`-power diagonals with monotone exponent vectors `e` and `f` this is the coefficient of the
leading term `T(p ^ (e + f))` of `T(p ^ e) · T(p ^ f)`; the companion statement that every other
coset of the product lies strictly below it in the dominance order is
`HeckeRing.GLn.exists_primePowDiag_of_diagElem_mul_apply_ne_zero`. Together they form the
triangular expansion on which Shimura's presentation of the `p`-local Hecke ring as a polynomial
ring rests (Theorem 3.20).

The coefficient is Shimura's multiplicity: the number of left cosets `σ diag(a) SL_n(ℤ)` in the
double coset `T(a)` for which `σ diag(a) τ diag(b)` lies in `diag(a b) SL_n(ℤ)` for some `τ`.
The coset of `σ = 1` is one of them, and it is the only one by
`Matrix.dvd_apply_mul_of_dvd_mul_diagonal_mul_diagonal_apply`: an equation
`σ diag(a) τ diag(b) = diag(a) diag(b) γ` with `σ`, `τ`, `γ` in `SL_n(ℤ)` forces
`diag(a)⁻¹ σ diag(a)` to be integral.

The same argument applies to `GL_n(R)` for a domain `R` contained in a commutative ring `K`, and to
diagonal matrices of units of `K` in which every entry is a multiple over `R` of the entries before
it.

## Main results

* `HeckeRing.GLn.diagElem_mul_apply_diagCoset_mul`: the coefficient of `T(a b)` in
  `T(a) · T(b)` is `1`.
* `HeckeRing.GLn.diagElem_primePowDiag_mul_apply_diagCoset_add`: the coefficient of
  `T(p ^ (e + f))` in `T(p ^ e) · T(p ^ f)` is `1`.
* `HeckeRing.GLn.multiplicity_diagonal_mul`: the double coset of `diag(a b)` occurs in the product
  of those of `diag(a)` and `diag(b)` for `GL_n(R)` with multiplicity `1`.
* `HeckeRing.GLn.multiplicity_diagonal_zpow_add`: the case of powers of one element of `R`, with
  exponents that may be negative.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.2, the proof of Theorem 3.20.
-/

public section

open Matrix HeckeRing DoubleCoset Matrix.SpecialLinearGroup TauCeti

namespace HeckeRing.GLn

variable {n : ℕ}

/-- If `a i ∣ σ i j * a j` for all `i` and `j`, then conjugating `σ ∈ SL_n(ℤ)` by `diag(a)`
stays in `SL_n(ℤ)`. -/
private lemma natDiagGL_inv_mul_mul_mem_SLnZ {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (σ : SpecialLinearGroup (Fin n) ℤ) (h : ∀ i j, (a i : ℤ) ∣ σ i j * a j) :
    (natDiagGL n a)⁻¹ * mapGL ℚ σ * natDiagGL n a ∈ SLnZ n := by
  have hdet : ((σ : Matrix (Fin n) (Fin n) ℤ) * diagonal (fun i ↦ (a i : ℤ))).det =
      ∏ i, (a i : ℤ) := by
    rw [det_mul, σ.prop, one_mul, det_diagonal]
  have hne : ∏ i, (a i : ℤ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ by exact_mod_cast (ha i).ne'
  obtain ⟨Y', hY'⟩ := (exists_eq_diagonal_mul_iff hdet (hdet ▸ IsRegular.of_ne_zero hne).left).2
    fun i j ↦ by simpa [mul_diagonal] using h i j
  refine (mem_SLnZ_iff n).2 ⟨Y', ?_⟩
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  ext i j
  have hij := congrFun (congrFun hY' i) j
  simp only [diagonal_mul, mul_diagonal] at hij
  simp only [Units.val_mul, natDiagGL_coe n a ha, diagonal_mul, mul_diagonal]
  simp only [mapGL_coe_matrix, map_apply_coe, algebraMap_int_eq,
    Int.coe_castRingHom, map_apply]
  exact_mod_cast hij.symm

/-- **A product landing in `diag(a b) SL_n(ℤ)` has a trivial first factor.** If
`σ diag(a) τ diag(b) = diag(a b) γ` in `GL_n(ℚ)` with `σ`, `τ`, `γ` in `SL_n(ℤ)`, then
`diag(a)⁻¹ σ diag(a)` lies in `SL_n(ℤ)`. -/
private lemma natDiagGL_inv_mul_mul_mem_SLnZ_of_eq {a b : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (ha' : IsDvdChain a) (hb : ∀ i, 0 < b i) (hb' : IsDvdChain b) {σ τ γ : GL (Fin n) ℚ}
    (hσ : σ ∈ SLnZ n) (hτ : τ ∈ SLnZ n) (hγ : γ ∈ SLnZ n)
    (h : σ * natDiagGL n a * τ * natDiagGL n b = natDiagGL n (a * b) * γ) :
    (natDiagGL n a)⁻¹ * σ * natDiagGL n a ∈ SLnZ n := by
  obtain ⟨σ', rfl⟩ := (mem_SLnZ_iff n).1 hσ
  obtain ⟨τ', rfl⟩ := (mem_SLnZ_iff n).1 hτ
  obtain ⟨γ', rfl⟩ := (mem_SLnZ_iff n).1 hγ
  refine natDiagGL_inv_mul_mul_mem_SLnZ ha σ' fun i j ↦ ?_
  -- read the identity in `GL_n(ℚ)` as one between integral matrices
  have hint : (σ' : Matrix (Fin n) (Fin n) ℤ) * diagonal (fun i ↦ (a i : ℤ)) *
      (τ' : Matrix (Fin n) (Fin n) ℤ) * diagonal (fun i ↦ (b i : ℤ)) =
      diagonal (fun i ↦ ((a * b) i : ℤ)) * (γ' : Matrix (Fin n) (Fin n) ℤ) := by
    refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
    have hcast : ∀ X : Matrix (Fin n) (Fin n) ℤ,
        X.map (Int.cast : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix X := fun _ ↦ (rfl)
    have hmat := congrArg (fun g : GL (Fin n) ℚ ↦ (g : Matrix (Fin n) (Fin n) ℚ)) h
    simp only [Units.val_mul, natDiagGL_coe_eq_map_intCast n _ ha,
      natDiagGL_coe_eq_map_intCast n _ hb,
      natDiagGL_coe_eq_map_intCast n (a * b) fun i ↦ Nat.mul_pos (ha i) (hb i), mapGL_coe_matrix,
      map_apply_coe, algebraMap_int_eq, Int.coe_castRingHom] at hmat
    simp only [hcast, map_mul] at hmat ⊢
    exact hmat
  refine Matrix.dvd_apply_mul_of_dvd_mul_diagonal_mul_diagonal_apply
    (fun i j hij ↦ Int.natCast_dvd_natCast.2 (isDvdChain_iff.1 ha' hij))
    (fun i j hij ↦ Int.natCast_dvd_natCast.2 (isDvdChain_iff.1 hb' hij))
    (fun i ↦ by exact_mod_cast (ha i).ne') (fun i ↦ by exact_mod_cast (hb i).ne')
    (by rw [σ'.prop]; exact isUnit_one) (by rw [τ'.prop]; exact isUnit_one)
    (fun i j ↦ ?_) i j
  rw [hint, diagonal_mul, Pi.mul_apply]
  exact ⟨γ' i j, by push_cast; ring⟩

/-- `T(a b)` occurs in `T(a) · T(b)` at most once. -/
private lemma multiplicity_diagCoset_mul_le_one {a b : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (ha' : IsDvdChain a) (hb : ∀ i, 0 < b i) (hb' : IsDvdChain b) :
    multiplicity (SLnZ n) (SLnZ n) (SLnZ n) ((diagCoset a).rep : GL (Fin n) ℚ)
      ((diagCoset b).rep : GL (Fin n) ℚ) ((diagCoset (a * b)).rep : GL (Fin n) ℚ) ≤ 1 := by
  classical
  rw [multiplicity_def, Nat.card_eq_fintype_card]
  refine Fintype.card_le_one_iff_subsingleton.mpr ⟨?_⟩
  obtain ⟨h₁, hh₁, h₂, hh₂, hδa⟩ := exists_rep_diagCoset_eq_mul_natDiagGL_mul a
  obtain ⟨h₃, hh₃, h₄, hh₄, hδb⟩ := exists_rep_diagCoset_eq_mul_natDiagGL_mul b
  obtain ⟨g₁, hg₁, g₂, hg₂, hδc⟩ := exists_rep_diagCoset_eq_mul_natDiagGL_mul (a * b)
  set δa := ((diagCoset a).rep : GL (Fin n) ℚ)
  set δb := ((diagCoset b).rep : GL (Fin n) ℚ)
  set δc := ((diagCoset (a * b)).rep : GL (Fin n) ℚ)
  -- every pair in the fibre has first component conjugated into `SL_n(ℤ)` by `diag(a)`
  have key (i : DecompQuotient (SLnZ n) (SLnZ n) δa) (j : DecompQuotient (SLnZ n) (SLnZ n) δb)
      (hp : ((i.out : GL (Fin n) ℚ) * δa * ((j.out : GL (Fin n) ℚ) * δb) :
        GL (Fin n) ℚ ⧸ SLnZ n) = (δc : GL (Fin n) ℚ ⧸ SLnZ n)) :
      (natDiagGL n a)⁻¹ * (g₁⁻¹ * i.out * h₁) * natDiagGL n a ∈ SLnZ n := by
    rw [QuotientGroup.eq] at hp
    -- forget the coset representatives, on whose types `δa` and `δb` enter
    have hu : (i.out : GL (Fin n) ℚ) ∈ SLnZ n := i.out.property
    have hv : (j.out : GL (Fin n) ℚ) ∈ SLnZ n := j.out.property
    generalize (i.out : GL (Fin n) ℚ) = u at hp hu ⊢
    generalize (j.out : GL (Fin n) ℚ) = v at hp hv
    set κ := (u * δa * (v * δb))⁻¹ * δc
    refine natDiagGL_inv_mul_mul_mem_SLnZ_of_eq ha ha' hb hb'
      ((SLnZ n).mul_mem ((SLnZ n).mul_mem ((SLnZ n).inv_mem hg₁) hu) hh₁)
      ((SLnZ n).mul_mem ((SLnZ n).mul_mem hh₂ hv) hh₃)
      (γ := g₂ * κ⁻¹ * h₄⁻¹)
      ((SLnZ n).mul_mem ((SLnZ n).mul_mem hg₂ ((SLnZ n).inv_mem hp)) ((SLnZ n).inv_mem hh₄)) ?_
    have hκ : u * δa * (v * δb) = δc * κ⁻¹ := by simp [κ]
    rw [hδa, hδb, hδc] at hκ
    calc g₁⁻¹ * u * h₁ * natDiagGL n a * (h₂ * v * h₃) * natDiagGL n b
        = g₁⁻¹ * (u * (h₁ * natDiagGL n a * h₂) * (v * (h₃ * natDiagGL n b * h₄))) * h₄⁻¹ := by
          group
      _ = natDiagGL n (a * b) * (g₂ * κ⁻¹ * h₄⁻¹) := by rw [hκ]; group
  rintro ⟨⟨i₁, j₁⟩, hp₁⟩ ⟨⟨i₂, j₂⟩, hp₂⟩
  simp only [Set.mem_ofPred_eq] at hp₁ hp₂
  obtain rfl : i₁ = i₂ := by
    refine mk_out_mul_injective (SLnZ n) (SLnZ n) δa ?_
    rw [QuotientGroup.eq]
    have hmem := (SLnZ n).mul_mem ((SLnZ n).inv_mem hh₂)
      ((SLnZ n).mul_mem ((SLnZ n).mul_mem ((SLnZ n).inv_mem (key i₁ j₁ hp₁)) (key i₂ j₂ hp₂))
        hh₂)
    generalize (i₁.out : GL (Fin n) ℚ) = u₁ at hmem ⊢
    generalize (i₂.out : GL (Fin n) ℚ) = u₂ at hmem ⊢
    convert hmem using 1
    rw [hδa]
    group
  obtain rfl : j₁ = j₂ := snd_eq_of_fst_eq hp₁ hp₂
  rfl

/-- `T(a b)` occurs in `T(a) · T(b)`. -/
private lemma multiplicity_diagCoset_mul_ne_zero {a b : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) :
    multiplicity (SLnZ n) (SLnZ n) (SLnZ n) ((diagCoset a).rep : GL (Fin n) ℚ)
      ((diagCoset b).rep : GL (Fin n) ℚ) ((diagCoset (a * b)).rep : GL (Fin n) ℚ) ≠ 0 := by
  obtain ⟨h₁, hh₁, h₂, hh₂, hδa⟩ := exists_rep_diagCoset_eq_mul_natDiagGL_mul a
  obtain ⟨h₃, hh₃, h₄, hh₄, hδb⟩ := exists_rep_diagCoset_eq_mul_natDiagGL_mul b
  obtain ⟨g₁, hg₁, g₂, hg₂, hδc⟩ := exists_rep_diagCoset_eq_mul_natDiagGL_mul (a * b)
  rw [multiplicity_ne_zero_iff, mem_doubleCoset]
  refine ⟨g₁ * h₁⁻¹ * (diagCoset a).rep * (h₂⁻¹ * h₃⁻¹), mem_doubleCoset.2
    ⟨g₁ * h₁⁻¹, (SLnZ n).mul_mem hg₁ ((SLnZ n).inv_mem hh₁), h₂⁻¹ * h₃⁻¹,
      (SLnZ n).mul_mem ((SLnZ n).inv_mem hh₂) ((SLnZ n).inv_mem hh₃), rfl⟩,
    h₄⁻¹ * g₂, (SLnZ n).mul_mem ((SLnZ n).inv_mem hh₄) hg₂, ?_⟩
  rw [hδc, hδa, hδb, ← natDiagGL_mul n a b ha hb]
  group

/-- **The leading coefficient of a product of diagonal double cosets.** For positive divisibility
chains `a` and `b`, the double coset `T(a b)` occurs in `T(a) · T(b)` with coefficient `1`. -/
theorem diagElem_mul_apply_diagCoset_mul {a b : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (ha' : IsDvdChain a) (hb : ∀ i, 0 < b i) (hb' : IsDvdChain b) :
    (diagElem a * diagElem b) (diagCoset (a * b)) = 1 := by
  rw [diagElem_def, diagElem_def, HeckeCosetModule.single_mul_single,
    HeckeCosetModule.smul_apply, HeckeCosetModule.smul_apply, one_mul, one_mul,
    HeckeCosetModule.structureConstants_apply, Nat.cast_eq_one]
  exact le_antisymm (multiplicity_diagCoset_mul_le_one ha ha' hb hb')
    (Nat.one_le_iff_ne_zero.2 (multiplicity_diagCoset_mul_ne_zero ha hb))

/-- **The leading term of a product of `p`-power diagonal cosets has coefficient one.** For
`0 < p` and monotone exponent vectors `e` and `f`, the coset `T(p ^ (e + f))` occurs in
`T(p ^ e) · T(p ^ f)` with coefficient `1`. -/
theorem diagElem_primePowDiag_mul_apply_diagCoset_add {p : ℕ} (hp : 0 < p) {e f : Fin n → ℕ}
    (he : Monotone e) (hf : Monotone f) :
    (diagElem (primePowDiag n p e) * diagElem (primePowDiag n p f))
      (diagCoset (primePowDiag n p (e + f))) = 1 := by
  rw [primePowDiag_add]
  exact diagElem_mul_apply_diagCoset_mul (primePowDiag_pos n p hp e)
    (isDvdChain_primePowDiag n p e he) (primePowDiag_pos n p hp f)
    (isDvdChain_primePowDiag n p f hf)

/-! ### General linear groups over a domain -/

section Domain

variable {R K : Type*} [CommRing R] [IsDomain R] [CommRing K] [Algebra R K] [FaithfulSMul R K]

/-- A divisibility chain of units of `K` is a unit times a divisibility chain in `R`. -/
private theorem exists_eq_mul_algebraMap {a : Fin n → Kˣ}
    (ha : ∀ i j, i ≤ j → ∃ r : R, (a j : K) = a i * algebraMap R K r) :
    ∃ (u : Kˣ) (r : Fin n → R), (∀ i, (a i : K) = u * algebraMap R K (r i)) ∧
      (∀ i j, i ≤ j → r i ∣ r j) ∧ ∀ i, r i ≠ 0 := by
  have hinj := FaithfulSMul.algebraMap_injective R K
  obtain _ | n := n
  · exact ⟨1, Fin.elim0, finZeroElim, finZeroElim, finZeroElim⟩
  choose r hr using fun i ↦ ha 0 i (Fin.zero_le i)
  refine ⟨a 0, r, hr, fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨s, hs⟩ := ha i j hij
    refine ⟨s, hinj ((a 0).isUnit.mul_left_cancel ?_)⟩
    rw [← hr, hs, hr, map_mul, mul_assoc]
  · have := hinj.nontrivial
    exact (a i).ne_zero (by rw [hr, hi, map_zero, mul_zero])

/-- **A product landing in `diag(a b) GL_n(R)` has a trivial first factor.** If
`σ diag(a) τ diag(b) = diag(a) diag(b) γ` with `σ`, `τ`, `γ` in `GL_n(R)` and divisibility chains
`a` and `b`, then `diag(a)⁻¹ σ diag(a)` lies in `GL_n(R)`. -/
private theorem diagonal_inv_mul_mul_mem {a b : Fin n → Kˣ}
    (ha : ∀ i j, i ≤ j → ∃ r : R, (a j : K) = a i * algebraMap R K r)
    (hb : ∀ i j, i ≤ j → ∃ r : R, (b j : K) = b i * algebraMap R K r) {σ τ γ : GL (Fin n) K}
    (hσ : σ ∈ integralGL R K (Fin n)) (hτ : τ ∈ integralGL R K (Fin n))
    (hγ : γ ∈ integralGL R K (Fin n))
    (h : σ * GeneralLinearGroup.diagonal a * τ * GeneralLinearGroup.diagonal b =
      GeneralLinearGroup.diagonal a * GeneralLinearGroup.diagonal b * γ) :
    (GeneralLinearGroup.diagonal a)⁻¹ * σ * GeneralLinearGroup.diagonal a ∈
      integralGL R K (Fin n) := by
  have hinj := FaithfulSMul.algebraMap_injective R K
  obtain ⟨u, r, hr, hrd, hr₀⟩ := exists_eq_mul_algebraMap ha
  obtain ⟨w, s, hs, hsd, hs₀⟩ := exists_eq_mul_algebraMap hb
  have hdiag {c : Fin n → Kˣ} {v : Kˣ} {t : Fin n → R}
      (hc : ∀ i, (c i : K) = v * algebraMap R K (t i)) :
      (GeneralLinearGroup.diagonal c).val = (v : K) • (diagonal t).map (algebraMap R K) := by
    rw [GeneralLinearGroup.coe_diagonal_apply, diagonal_map (map_zero _), ← diagonal_smul]
    exact congrArg diagonal (funext hc)
  obtain ⟨σ, rfl⟩ := hσ
  obtain ⟨τ, rfl⟩ := hτ
  obtain ⟨γ, rfl⟩ := hγ
  -- after division by `u` and `w` this is an equation of matrices over `R`
  have hR : σ.val * diagonal r * τ.val * diagonal s = diagonal r * diagonal s * γ.val := by
    refine Matrix.map_injective hinj ((u * w).isUnit.smul_left_cancel.1 ?_)
    have h' := congrArg Units.val h
    simp only [Units.val_mul, hdiag hr, hdiag hs, Matrix.mul_smul, Matrix.smul_mul, smul_smul] at h'
    simpa [Matrix.map_mul, mul_comm, GeneralLinearGroup.val_map_apply] using h'
  choose A hA using dvd_apply_mul_of_dvd_mul_diagonal_mul_diagonal_apply hrd hsd hr₀ hs₀
    (isUnits_det_units σ) (isUnits_det_units τ) fun i j ↦ by
      rw [hR, diagonal_mul_diagonal, diagonal_mul]
      exact dvd_mul_right _ _
  refine inv_mul_map_mul_mem_integralGL_of_map_eq hinj (A := Matrix.of A) ?_
  ext i j
  rw [diagGL_inv_mul_mul_apply, GeneralLinearGroup.map_apply, map_apply, of_apply, mul_assoc,
    Units.eq_inv_mul_iff_mul_eq, hr, hr, mul_left_comm, ← map_mul, hA, map_mul, mul_assoc]

/-- **The leading coefficient of a product of diagonal double cosets of `GL_n(R)`.** Let `R` be a
domain contained in a commutative ring `K`, for example `ℤ` in `ℚ`, and let `a` and `b` be
families of units of `K` in which every entry is a multiple over `R` of the entries before it. The
double coset of `diag(a b)` occurs in the product of those of `diag(a)` and `diag(b)` with
multiplicity one. -/
theorem multiplicity_diagonal_mul {a b : Fin n → Kˣ}
    (ha : ∀ i j, i ≤ j → ∃ r : R, (a j : K) = a i * algebraMap R K r)
    (hb : ∀ i j, i ≤ j → ∃ r : R, (b j : K) = b i * algebraMap R K r) :
    multiplicity (integralGL R K (Fin n)) (integralGL R K (Fin n)) (integralGL R K (Fin n))
      (GeneralLinearGroup.diagonal a) (GeneralLinearGroup.diagonal b)
      (GeneralLinearGroup.diagonal (a * b)) = 1 := by
  rw [map_mul, multiplicity_def]
  set x := GeneralLinearGroup.diagonal a
  set y := GeneralLinearGroup.diagonal b
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, nonempty_multiplicity_fiber_iff.2 <|
    mem_doubleCoset.2 ⟨x, mem_doubleCoset_self _ _ x, 1, one_mem _, (mul_one _).symm⟩⟩
  -- the first component of a pair in the fibre is the class of `1`
  have key {i : DecompQuotient (integralGL R K (Fin n)) (integralGL R K (Fin n)) x}
      {j : DecompQuotient (integralGL R K (Fin n)) (integralGL R K (Fin n)) y}
      (h : ((i.out : GL (Fin n) K) * x * ((j.out : GL (Fin n) K) * y) :
        GL (Fin n) K ⧸ integralGL R K (Fin n)) = (x * y : GL (Fin n) K)) :
      ((i.out : GL (Fin n) K) * x : GL (Fin n) K ⧸ integralGL R K (Fin n)) = x := by
    refine (QuotientGroup.eq.2 ?_).symm
    rw [← mul_assoc]
    refine diagonal_inv_mul_mul_mem ha hb i.out.property j.out.property
      (inv_mem (QuotientGroup.eq.1 h)) ?_
    simp only [x, y]
    group
  rintro ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩
  obtain rfl : i₁ = i₂ := mk_out_mul_injective _ _ _ ((key h₁).trans (key h₂).symm)
  obtain rfl : j₁ = j₂ := snd_eq_of_fst_eq h₁ h₂
  rfl

/-- **The leading coefficient for powers of one element.** Let `ϖ` be an element of `R` that is
invertible in `K`, for example a uniformizer of a discrete valuation ring `R` with fraction field
`K`. For increasing `a` and `b`, the double coset of `ϖ^(a + b)` occurs in the product of those of
`ϖ^a` and `ϖ^b` with multiplicity one. -/
theorem multiplicity_diagonal_zpow_add {ϖ : R} {π : Kˣ} (hπ : algebraMap R K ϖ = π)
    {a b : Fin n → ℤ} (ha : Monotone a) (hb : Monotone b) :
    multiplicity (integralGL R K (Fin n)) (integralGL R K (Fin n)) (integralGL R K (Fin n))
      (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) (GeneralLinearGroup.diagonal fun i ↦ π ^ b i)
      (GeneralLinearGroup.diagonal fun i ↦ π ^ (a + b) i) = 1 := by
  have hdvd {c : Fin n → ℤ} (hc : Monotone c) (i j : Fin n) (hij : i ≤ j) :
      ∃ r : R, ((π ^ c j : Kˣ) : K) = (π ^ c i : Kˣ) * algebraMap R K r := by
    refine ⟨ϖ ^ (c j - c i).toNat, ?_⟩
    rw [map_pow, hπ, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast,
      Int.toNat_of_nonneg (sub_nonneg.2 (hc hij)), ← _root_.zpow_add, add_sub_cancel]
  simpa only [Pi.mul_def, Pi.add_apply, _root_.zpow_add] using
    multiplicity_diagonal_mul (hdvd ha) (hdvd hb)

end Domain

end HeckeRing.GLn
