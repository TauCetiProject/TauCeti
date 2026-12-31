/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Units
public import TauCeti.Algebra.Polynomial.Laurent.Units
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Connected.Clopen
import TauCeti.Topology.Sets.Opens

/-!
# Laurent units over connected rings

The coefficients of a Laurent unit define a disjoint open cover of the prime spectrum:
modulo each prime ideal the unit is a single monomial. Thus each coefficient's nonvanishing
locus is clopen. Over a ring with connected spectrum, one coefficient is a unit and all the
others are nilpotent. Unlike the domain case, the other coefficients need not vanish.

If moreover `R` is reduced, the nilpotent coefficients vanish, so every unit of `R[T;T⁻¹]` is a
unit monomial `C r * T m`. This gives `LaurentPolynomial.unitsMulEquiv : R[T;T⁻¹]ˣ ≃* Rˣ × ℤ`,
the Laurent case of `AddMonoidAlgebra.unitsEquiv` for rings that may have zero divisors.

This supplies the coefficient argument for finding homogeneous generators of graded free
modules of rank one.
-/

public section

open scoped LaurentPolynomial

namespace LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- Modulo a prime ideal, exactly one coefficient of a Laurent unit is nonzero. -/
theorem existsUnique_coeff_notMem_prime_of_isUnit (f : R[T;T⁻¹]) (hf : IsUnit f)
    (p : PrimeSpectrum R) : ∃! n : ℤ, f.coeff n ∉ p.asIdeal := by
  let := p.isPrime
  obtain ⟨r, hr, n, hn⟩ := isUnit_iff.mp
    (hf.map (AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk p.asIdeal)))
  have hc (i : ℤ) : Ideal.Quotient.mk p.asIdeal (f.coeff i) =
      if i = n then r else 0 := by
    have h := congrArg (fun g : (R ⧸ p.asIdeal)[T;T⁻¹] ↦ g.coeff i) hn
    simpa [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] using h.symm
  refine ⟨n, ?_, fun i hi ↦ ?_⟩
  · simpa [← Ideal.Quotient.eq_zero_iff_mem, hc] using hr.ne_zero
  · by_contra h
    exact hi (Ideal.Quotient.eq_zero_iff_mem.mp (by simp [hc, h]))

/-- The nonvanishing locus of any coefficient of a Laurent unit is clopen. -/
theorem isClopen_basicOpen_coeff_of_isUnit (f : R[T;T⁻¹]) (hf : IsUnit f) (n : ℤ) :
    IsClopen (PrimeSpectrum.basicOpen (f.coeff n) : Set (PrimeSpectrum R)) := by
  apply TauCeti.TopologicalSpace.Opens.isClopen_of_pairwiseDisjoint_iSup_eq_top
    (fun i : ℤ ↦ PrimeSpectrum.basicOpen (f.coeff i)) ?_ ?_ n
  · apply top_unique
    intro p _
    obtain ⟨i, hi, -⟩ := f.existsUnique_coeff_notMem_prime_of_isUnit hf p
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, (PrimeSpectrum.mem_basicOpen _ _).mpr hi⟩
  · intro i j hij
    apply disjoint_iff.mpr
    apply bot_unique
    intro p hp
    obtain ⟨_, _, huniq⟩ := f.existsUnique_coeff_notMem_prime_of_isUnit hf p
    exact (hij ((huniq i ((PrimeSpectrum.mem_basicOpen _ _).mp hp.1)).trans
      (huniq _ ((PrimeSpectrum.mem_basicOpen _ _).mp hp.2)).symm)).elim

/-- Over a ring with preconnected spectrum, a Laurent unit has a unit coefficient and all
other coefficients are nilpotent. No nontriviality or reducedness assumption is needed. -/
theorem exists_isUnit_coeff_of_isUnit [PreconnectedSpace (PrimeSpectrum R)]
    (f : R[T;T⁻¹]) (hf : IsUnit f) :
    ∃ n : ℤ, IsUnit (f.coeff n) ∧ ∀ i ≠ n, IsNilpotent (f.coeff i) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨0, isUnit_of_subsingleton _, fun i _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩
  · obtain ⟨p⟩ := (PrimeSpectrum.nonempty_iff_nontrivial (R := R)).mpr inferInstance
    obtain ⟨n, hn, -⟩ := f.existsUnique_coeff_notMem_prime_of_isUnit hf p
    have htop := (f.isClopen_basicOpen_coeff_of_isUnit hf n).eq_univ
      ⟨p, (PrimeSpectrum.mem_basicOpen _ _).mpr hn⟩
    have hall (q : PrimeSpectrum R) : f.coeff n ∉ q.asIdeal := by
      apply (PrimeSpectrum.mem_basicOpen _ _).mp
      rw [← SetLike.mem_coe, htop]
      exact Set.mem_univ q
    refine ⟨n, ?_, fun i hi ↦ ?_⟩
    · rw [← Ideal.span_singleton_eq_top, ← PrimeSpectrum.zeroLocus_empty_iff_eq_top,
        PrimeSpectrum.zeroLocus_span]
      exact Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦ hall q (hq (by simp))
    · rw [nilpotent_iff_mem_prime]
      intro I hI
      let q : PrimeSpectrum R := ⟨I, hI⟩
      by_contra h
      obtain ⟨j, _, huniq⟩ := f.existsUnique_coeff_notMem_prime_of_isUnit hf q
      exact hi ((huniq i h).trans (huniq n (hall q)).symm)

section Units

variable (R) [IsReduced R] [ConnectedSpace (PrimeSpectrum R)]

private theorem unitsSingle_bijective :
    Function.Bijective (AddMonoidAlgebra.unitsSingle (R := R) (M := ℤ)) := by
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.1 inferInstance
  refine ⟨AddMonoidAlgebra.unitsSingle_injective, fun u ↦ ?_⟩
  obtain ⟨m, hm, hnil⟩ := exists_isUnit_coeff_of_isUnit (u : R[T;T⁻¹]) u.isUnit
  refine ⟨(hm.unit, .ofAdd (toAddUnits m)), Units.ext ?_⟩
  rw [AddMonoidAlgebra.coe_unitsSingle, IsUnit.unit_spec, toAdd_ofAdd, val_toAddUnits_apply]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · rw [h]
  · exact ((hnil i h).eq_zero).symm

/-- **The units of a Laurent polynomial ring over a reduced ring with connected spectrum** are the
unit monomials: every unit of `R[T;T⁻¹]` is `C r * T m` for exactly one pair of a unit `r` of `R`
and an exponent `m` (`C_mul_T_unitsMulEquiv`). This is `AddMonoidAlgebra.unitsEquiv` for `ℤ`,
without assuming that `R` has no zero divisors. -/
noncomputable def unitsMulEquiv : (R[T;T⁻¹])ˣ ≃* Rˣ × Multiplicative ℤ :=
  (MulEquiv.ofBijective _ (unitsSingle_bijective R)).symm.trans
    (MulEquiv.prodCongr (.refl _) (AddEquiv.toMultiplicative toAddUnits.symm))

/-- The unit attached to `(r, m)` is the monomial `C r * T m`. -/
@[simp]
theorem val_unitsMulEquiv_symm_apply (x : Rˣ × Multiplicative ℤ) :
    ((unitsMulEquiv R).symm x : R[T;T⁻¹]) = C (x.1 : R) * T x.2.toAdd := by
  rw [unitsMulEquiv, MulEquiv.symm_trans_apply, MulEquiv.symm_symm, MulEquiv.ofBijective_apply,
    AddMonoidAlgebra.coe_unitsSingle]
  -- `MulEquiv.prodCongr` has no evaluation lemma, so unfold it to `Equiv.prodCongr`.
  simp only [MulEquiv.prodCongr, MulEquiv.toEquiv_eq_coe, MulEquiv.symm_mk, Equiv.prodCongr_symm,
    MulEquiv.coe_mk, Equiv.prodCongr_apply, MulEquiv.coe_toEquiv_symm, MulEquiv.refl_symm,
    MulEquiv.coe_refl, Prod.map_fst, Prod.map_snd, id_eq,
    AddEquiv.toMultiplicative_apply_symm_apply, AddEquiv.symm_symm, toAdd_ofAdd,
    val_toAddUnits_apply, single_eq_C_mul_T]

/-- The unit attached to `(1, m)` is the `m`-th power of the generic unit `T`. -/
@[simp]
theorem unitsMulEquiv_symm_one_ofAdd (m : ℤ) :
    (unitsMulEquiv R).symm (1, .ofAdd m) = genericUnit R ^ m :=
  Units.ext (by rw [val_unitsMulEquiv_symm_apply, genericUnit_zpow_val, Units.val_one, map_one,
    one_mul, toAdd_ofAdd])

/-- A unit equal to the monomial `C r * T m` is attached to the pair `(r, m)`. -/
theorem unitsMulEquiv_apply_of_val_eq {u : (R[T;T⁻¹])ˣ} {r : Rˣ} {m : ℤ}
    (h : (u : R[T;T⁻¹]) = C (r : R) * T m) : unitsMulEquiv R u = (r, .ofAdd m) :=
  (MulEquiv.eq_symm_apply _).1 <| Units.ext <| by
    rw [h, val_unitsMulEquiv_symm_apply, toAdd_ofAdd]

/-- The generic unit `T` is attached to the pair `(1, 1)`. -/
@[simp]
theorem unitsMulEquiv_genericUnit : unitsMulEquiv R (genericUnit R) = (1, .ofAdd 1) :=
  unitsMulEquiv_apply_of_val_eq R <| by rw [genericUnit_val, Units.val_one, map_one, one_mul]

/-- The constant unit `C r` is attached to the pair `(r, 1)`. -/
@[simp]
theorem unitsMulEquiv_map_C (r : Rˣ) :
    unitsMulEquiv R (Units.map ((C : R →+* R[T;T⁻¹]) : R →* R[T;T⁻¹]) r) = (r, 1) := by
  rw [unitsMulEquiv_apply_of_val_eq R (m := 0) (by rw [Units.coe_map, MonoidHom.coe_ofClass, T_zero,
    mul_one]), ofAdd_zero]

/-- A unit of `R[T;T⁻¹]` is the monomial attached to its pair. -/
@[simp]
theorem C_mul_T_unitsMulEquiv (u : (R[T;T⁻¹])ˣ) :
    (C ((unitsMulEquiv R u).1 : R) * T (unitsMulEquiv R u).2.toAdd : R[T;T⁻¹]) = u := by
  rw [← val_unitsMulEquiv_symm_apply, MulEquiv.symm_apply_apply]

end Units

end LaurentPolynomial
