/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Degree
public import TauCeti.NumberTheory.HeckeRing.GLn.PrimeDecomposition
public import TauCeti.NumberTheory.HeckeRing.Map.Submonoid

/-!
# The `p`-primary Hecke ring of `GL_n`

The `p`-primary matrices are the elements of `GL_n(ℚ)` with integer entries whose determinant is a
power of `p`. They form a submonoid `Δ_p` of Shimura's `Δ`, and enlarging `Δ_p` to `Δ` embeds the
Hecke ring `𝕋(Δ_p, SL_n(ℤ))` into the integral Hecke ring of `GL_n`. For a prime `p`, the
elementary divisors of a `p`-primary matrix are powers of `p`, so its double coset is
`T(p^{e₁}, …, p^{eₙ})` for a monotone `e`, and the image of the embedding is Shimura's `p`-local
subring `R_p` (`HeckeRing.GLn.pLocalSubring`). This presents `R_p` as the Hecke ring of a Hecke
triple in its own right, which is the form in which it is compared with the local Hecke ring of
`GL_n(ℚ_p)`.

## Main definitions

* `HeckeRing.GLn.pPrimaryInt n p`: the submonoid `Δ_p` of `p`-primary matrices.
* `HeckeRing.GLn.PPrimaryHeckeRing n p`: the Hecke ring `𝕋(Δ_p, SL_n(ℤ))` over `ℤ`.
* `HeckeRing.GLn.pPrimaryToIntegral n p`: its embedding into `IntegralHeckeRing n`.
* `HeckeRing.GLn.pPrimaryEquivPLocalSubring n p`: the ring isomorphism onto `pLocalSubring n p`.

## Main results

* `HeckeRing.GLn.exists_monotone_mk_eq_diagCoset`: the double coset of a `p`-primary matrix is
  `diagCoset (primePowDiag n p e)` for a monotone `e`.
* `HeckeRing.GLn.range_pPrimaryToIntegral`: the image of `pPrimaryToIntegral n p` is `R_p`, which
  therefore contains `T(p^{e₁}, …, p^{eₙ})` for every `e`, monotone or not
  (`HeckeRing.GLn.diagElem_primePowDiag_mem_pLocalSubring_of_prime`).
* `HeckeRing.GLn.deg_pPrimaryToIntegral`: `pPrimaryToIntegral n p` preserves degrees.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.2.
-/

public section

open Matrix DoubleCoset
open scoped HeckeCosetModule

namespace HeckeRing.GLn

variable (n p : ℕ)

section Submonoid

/-- The `p`-primary matrices: the elements of `GL_n(ℚ)` with integer entries whose determinant is
a power of `p`. -/
noncomputable def pPrimaryInt : Submonoid (GL (Fin n) ℚ) where
  carrier := {g | HasIntEntries n g ∧ ∃ k : ℕ, (g : Matrix (Fin n) (Fin n) ℚ).det = (p : ℚ) ^ k}
  one_mem' := ⟨hasIntEntries_one n, 0, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, k, hk⟩ ⟨hb, l, hl⟩
    exact ⟨HasIntEntries.mul n ha hb, k + l, by rw [Units.val_mul, det_mul, hk, hl, pow_add]⟩

variable {n p} in
/-- Membership in `pPrimaryInt`: integer entries and a power of `p` as determinant. -/
@[simp]
theorem mem_pPrimaryInt_iff {g : GL (Fin n) ℚ} :
    g ∈ pPrimaryInt n p ↔
      HasIntEntries n g ∧ ∃ k : ℕ, (g : Matrix (Fin n) (Fin n) ℚ).det = (p : ℚ) ^ k :=
  Iff.rfl

/-- `p`-primary matrices have positive determinant, so they lie in Shimura's `Δ`. -/
theorem pPrimaryInt_le_posDetInt : pPrimaryInt n p ≤ posDetInt n := by
  rintro g ⟨hg, k, hk⟩
  have hne := (Matrix.isUnits_det_units g).ne_zero
  rw [hk] at hne
  exact (mem_posDetInt_iff n).mpr ⟨hg, hk ▸ lt_of_le_of_ne (by positivity) (Ne.symm hne)⟩

/-- `SL_n(ℤ)` consists of `p`-primary matrices, of determinant `p ^ 0`. -/
theorem SLnZ_le_pPrimaryInt : (SLnZ n).toSubmonoid ≤ pPrimaryInt n p :=
  fun _ hg ↦ ⟨hasIntEntries_of_mem_SLnZ n hg, 0, by rw [det_eq_one_of_mem_SLnZ n hg, pow_zero]⟩

/-- `natDiagGL n (primePowDiag n p e)` is `p`-primary. It is the diagonal matrix
`diag(p^{e₁}, …, p^{eₙ})` when every `p^{eᵢ}` is positive, and the identity, by the convention of
`natDiagGL`, when some `p^{eᵢ}` vanishes, which happens only for `p = 0`. -/
theorem natDiagGL_primePowDiag_mem_pPrimaryInt (e : Fin n → ℕ) :
    natDiagGL n (primePowDiag n p e) ∈ pPrimaryInt n p := by
  by_cases he : ∀ i, 0 < primePowDiag n p e i
  · refine ⟨hasIntEntries_natDiagGL n _, ∑ i, e i, ?_⟩
    rw [natDiagGL_det n _ he, ← Finset.prod_pow_eq_pow_sum]
    simp
  · rw [natDiagGL_of_not_pos n he]
    exact (pPrimaryInt n p).one_mem

/-- The `p`-primary Hecke triple `(SL_n(ℤ), Δ_p, SL_n(ℤ))`. -/
instance : IsHeckeTriple (pPrimaryInt n p) (SLnZ n) (SLnZ n) :=
  IsHeckeTriple.of_diagonal (SLnZ_le_pPrimaryInt n p)
    ((pPrimaryInt_le_posDetInt n p).trans (posDetInt_le_commensurator n))

end Submonoid

section ElementaryDivisors

variable {n p}

/-- **`p`-primary double cosets are diagonal with `p`-power entries.** For a prime `p`, the
double coset of a `p`-primary matrix is `T(p^{e₁}, …, p^{eₙ})` for a monotone `e`: its elementary
divisors divide the determinant, a power of `p`, and divide one another. -/
theorem exists_monotone_mk_eq_diagCoset [hp : Fact p.Prime] {g : posDetInt n}
    (hg : (g : GL (Fin n) ℚ) ∈ pPrimaryInt n p) :
    ∃ e : Fin n → ℕ, Monotone e ∧
      HeckeCoset.mk (SLnZ n) (SLnZ n) g = diagCoset (primePowDiag n p e) := by
  obtain ⟨a, ha, hchain, hD⟩ := exists_diagonal_representative (HeckeCoset.mk (SLnZ n) (SLnZ n) g)
  obtain ⟨-, k, hk⟩ := hg
  have hmem : (g : GL (Fin n) ℚ) ∈ doubleCoset (natDiagGL n a) (SLnZ n) (SLnZ n) := by
    rw [← diagCoset_toSet, ← hD, HeckeCoset.toSet_mk]
    exact mem_doubleCoset_self _ _ _
  have hprod : ∏ i, a i = p ^ k := by
    have h := (det_eq_of_mem_doubleCoset_SLnZ n hmem).symm.trans hk
    rw [natDiagGL_det n a ha] at h
    exact_mod_cast h
  have hpow (i : Fin n) : ∃ m, a i = p ^ m := by
    obtain ⟨m, -, hm⟩ :=
      (Nat.dvd_prime_pow hp.out).mp (hprod ▸ Finset.dvd_prod_of_mem a (Finset.mem_univ i))
    exact ⟨m, hm⟩
  choose e he using hpow
  refine ⟨e, fun i j hij ↦ ?_, ?_⟩
  · have hdvd := isDvdChain_iff.mp hchain hij
    rw [he i, he j] at hdvd
    exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd
  · rw [hD]
    exact congrArg diagCoset (funext fun i ↦ (he i).trans (primePowDiag_apply n p e i).symm)

end ElementaryDivisors

section Ring

/-- The `p`-primary Hecke ring `𝕋(Δ_p, SL_n(ℤ))` over `ℤ`. -/
abbrev PPrimaryHeckeRing := 𝕋 (pPrimaryInt n p) (SLnZ n) ℤ

/-- The embedding of the `p`-primary Hecke ring into the integral Hecke ring of `GL_n`, by
enlarging `Δ_p` to `Δ`. -/
noncomputable def pPrimaryToIntegral : PPrimaryHeckeRing n p →+* IntegralHeckeRing n :=
  HeckeCosetModule.mapSubmonoidRingHom ℤ (pPrimaryInt_le_posDetInt n p)

/-- `pPrimaryToIntegral` sends a basis element to the basis element of the same double coset. -/
@[simp]
theorem pPrimaryToIntegral_single (D : HeckeCoset (pPrimaryInt n p) (SLnZ n) (SLnZ n)) (b : ℤ) :
    pPrimaryToIntegral n p (HeckeCosetModule.single ℤ D b) =
      HeckeCosetModule.single ℤ (D.map (pPrimaryInt_le_posDetInt n p) le_rfl le_rfl) b :=
  HeckeCosetModule.mapSubmonoidRingHom_single ℤ _ D b

/-- `pPrimaryToIntegral` is injective. -/
theorem pPrimaryToIntegral_injective : Function.Injective (pPrimaryToIntegral n p) :=
  HeckeCosetModule.mapSubmonoidRingHom_injective ℤ _

/-- **`pPrimaryToIntegral` preserves degrees**: a double coset of `p`-primary matrices has the
same left cosets in both Hecke triples. -/
@[simp]
theorem deg_pPrimaryToIntegral (f : PPrimaryHeckeRing n p) :
    LeftCosetModule.deg (posDetInt n) (SLnZ n) ℤ (pPrimaryToIntegral n p f) =
      LeftCosetModule.deg (pPrimaryInt n p) (SLnZ n) ℤ f := by
  induction f using HeckeCosetModule.induction_linear with
  | h0 => simp only [map_zero]
  | hadd _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | hsingle D a =>
    induction D using HeckeCoset.induction with
    | h g =>
      rw [pPrimaryToIntegral_single, HeckeCoset.map_mk, LeftCosetModule.deg_single,
        LeftCosetModule.deg_single, HeckeCoset.degree_mk, HeckeCoset.degree_mk,
        Submonoid.coe_inclusion]

/-- `pPrimaryToIntegral` sends the basis element of `natDiagGL n (primePowDiag n p e)` to
`diagElem (primePowDiag n p e)`, that is the double coset of `diag(p^{e₁}, …, p^{eₙ})` to
`T(p^{e₁}, …, p^{eₙ})`. When some `p^{eᵢ}` vanishes, which happens only for `p = 0`, both sides
are the identity, by the convention of `natDiagGL`. -/
theorem pPrimaryToIntegral_single_natDiagGL (e : Fin n → ℕ) :
    pPrimaryToIntegral n p (HeckeCosetModule.single ℤ (HeckeCoset.mk (SLnZ n) (SLnZ n)
      ⟨natDiagGL n (primePowDiag n p e), natDiagGL_primePowDiag_mem_pPrimaryInt n p e⟩) 1) =
        diagElem (primePowDiag n p e) := by
  rw [pPrimaryToIntegral_single, HeckeCoset.map_mk, diagElem_def, diagCoset_def]
  exact congrArg (HeckeCosetModule.single ℤ · 1)
    (HeckeCoset.mk_congr_val (Submonoid.coe_inclusion _ _))

/-- **The `p`-primary Hecke ring is Shimura's `p`-local subring.** For a prime `p`, the image of
`pPrimaryToIntegral n p` is `R_p`: the monotone generators `T(p^{e₁}, …, p^{eₙ})` of `R_p` are
images of basis elements, and conversely every `p`-primary double coset is one of them
(`exists_monotone_mk_eq_diagCoset`). -/
theorem range_pPrimaryToIntegral [Fact p.Prime] :
    (pPrimaryToIntegral n p).range = pLocalSubring n p := by
  refine le_antisymm ?_ ((pLocalSubring_le_iff n p _).mpr fun e _ ↦
    ⟨_, pPrimaryToIntegral_single_natDiagGL n p e⟩)
  rintro _ ⟨f, rfl⟩
  induction f using HeckeCosetModule.induction_linear with
  | h0 => rw [map_zero]; exact zero_mem _
  | hadd f g hf hg => rw [map_add]; exact add_mem hf hg
  | hsingle D b =>
    induction D using HeckeCoset.induction with
    | h g =>
      obtain ⟨e, he, hD⟩ :=
        exists_monotone_mk_eq_diagCoset (g := ⟨g, pPrimaryInt_le_posDetInt n p g.property⟩)
          g.property
      rw [pPrimaryToIntegral_single, HeckeCoset.map_mk, ← HeckeCosetModule.smul_single_one]
      refine zsmul_mem ?_ b
      convert diagElem_primePowDiag_mem_pLocalSubring n p e he
      rw [diagElem_def, ← hD]
      exact congrArg (HeckeCosetModule.single ℤ · 1)
        (HeckeCoset.mk_congr_val (Submonoid.coe_inclusion _ _))

/-- For a prime `p`, `T(p^{e₁}, …, p^{eₙ})` lies in `R_p` for every exponent vector `e`, monotone
or not: it is the image under `pPrimaryToIntegral` of the basis element of
`diag(p^{e₁}, …, p^{eₙ})`. -/
theorem diagElem_primePowDiag_mem_pLocalSubring_of_prime [Fact p.Prime] (e : Fin n → ℕ) :
    diagElem (primePowDiag n p e) ∈ pLocalSubring n p := by
  rw [← range_pPrimaryToIntegral]
  exact ⟨_, pPrimaryToIntegral_single_natDiagGL n p e⟩

/-- **The `p`-primary Hecke ring as Shimura's `p`-local subring**: `pPrimaryToIntegral`
corestricted to its image `R_p`. -/
noncomputable def pPrimaryEquivPLocalSubring [Fact p.Prime] :
    PPrimaryHeckeRing n p ≃+* pLocalSubring n p :=
  (RingEquiv.ofBijective (pPrimaryToIntegral n p).rangeRestrict
    ⟨fun _ _ h ↦ pPrimaryToIntegral_injective n p (congrArg Subtype.val h),
      (pPrimaryToIntegral n p).rangeRestrict_surjective⟩).trans
    (RingEquiv.subringCongr (range_pPrimaryToIntegral n p))

/-- `pPrimaryEquivPLocalSubring` is `pPrimaryToIntegral` with values in `R_p`. -/
@[simp]
theorem coe_pPrimaryEquivPLocalSubring [Fact p.Prime] (f : PPrimaryHeckeRing n p) :
    (pPrimaryEquivPLocalSubring n p f : IntegralHeckeRing n) = pPrimaryToIntegral n p f :=
  (rfl)

end Ring

end HeckeRing.GLn
