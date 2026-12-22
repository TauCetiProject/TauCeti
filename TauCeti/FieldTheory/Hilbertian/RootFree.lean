/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Hilbertian.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.Data.Multiset.Map

/-!
# Hilbert sets through rational roots

Irreducibility of the specializations `f(t, Y)` of an irreducible polynomial `f ∈ K(T)[Y]` is
controlled by finitely many conditions of a simpler kind: that certain irreducible polynomials
`p(t, Y)` of degree at least two have no root in `K`. This file proves that the Hilbert set of
every irreducible separable polynomial contains such a root-free set, up to finitely many
parameters, so a field is Hilbertian exactly
when the root-free sets of finite families of irreducible separable polynomials of degree at
least two are nonempty after removing any finite set. This is the form in which Hilbert's
irreducibility theorem over `ℚ` is proved, by counting the integers `t` at which `p(t, Y)` has a
rational root.

## Main results

* `TauCeti.RationalSpecialization.exists_setOf_forall_eval_ne_zero_diff_subset_hilbertSet`: for
  irreducible separable `f ∈ K(T)[Y]` there are finitely many irreducible separable polynomials
  `p ∈ K(T)[Y]` of degree at least two and a finite set `A ⊆ K` such that every `t ∉ A` at which
  no `p(t, Y)` has a root in `K` lies in the Hilbert set of `f`.
* `TauCeti.isHilbertian_iff_forall_exists_notMem_forall_eval_ne_zero`: `K` is Hilbertian exactly
  when, for every finite family of irreducible separable polynomials of degree at least two in
  `K(T)[Y]` and every finite set `A ⊆ K`, some `t ∉ A` makes every specialization root-free.

## Implementation notes

The polynomials `p` are the minimal polynomials over `K(T)` of the coefficients outside `K(T)` of
the monic factors `∏_{y ∈ J} (Y - y)` of `f` over its splitting field `L`, for submultisets `J` of
the roots. To specialize them, the valuation ring of the place `T = t` of `K(T)` is dominated by a
valuation ring `𝒪` of `L`. When the coefficients of `f` are regular at `t` and its degree is kept,
the roots of `f` lie in `𝒪`, and over the residue field `f(t, Y)` is a constant times the product
of the `Y - r` over the residues `r` of the roots. A proper monic factor of `f(t, Y)` over `K` is
then the reduction of some `∏_{y ∈ J} (Y - y)`. This product does not lie in `K(T)[Y]` because `f`
is irreducible, so one of its coefficients `c ∉ K(T)` reduces to a coefficient of the factor,
which lies in `K` and is a root of the specialization of the minimal polynomial of `c`.

## References

* M. Fried, M. Jarden, *Field Arithmetic*, 3rd ed., §12.1.
* J.-P. Serre, *Topics in Galois Theory*, §3.1.
* P. Dèbes, *Arithmétique des revêtements de la droite*, §5.2.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

namespace RationalSpecialization

variable {K : Type*} [Field K]

variable {L : Type*} [Field L] [Algebra (RatFunc K) L]

/-- Specialization at `t` through a valuation ring `𝒪` of `L` and an embedding `ι` of `K` into its
residue field: every polynomial over `K(T)` with coefficients regular at `t` lifts to `𝒪[Y]`, and
the residue map sends the lift to the specialization at `t`, read in the residue field through
`ι`. -/
private def LiftsResidue (t : K) (A : ValuationSubring L) (ι : K →+* IsLocalRing.ResidueField A) :
    Prop :=
  ∀ p : (RatFunc K)[X], (∀ n, (p.coeff n).denom.eval t ≠ 0) → ∃ q : A[X],
    q.map (algebraMap A L) = p.map (algebraMap (RatFunc K) L) ∧
      q.map (IsLocalRing.residue A) = (specialize t p).map ι

variable (L) in
/-- A valuation ring of `L` dominating the place `T = t` of `K(T)` specializes at `t`. -/
private theorem exists_liftsResidue (t : K) :
    ∃ (A : ValuationSubring L) (ι : K →+* IsLocalRing.ResidueField A), LiftsResidue t A ι := by
  set P := Place.adicOfIrreducible (irreducible_X_sub_C t)
  obtain ⟨A, hA, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap (RatFunc K) L).comp P.integers.subtype)
  let g : P.integers →+* A :=
    ((algebraMap (RatFunc K) L).comp P.integers.subtype).codRestrict A.toSubring hA
  have : IsLocalHom g := hloc
  set ι := (IsLocalRing.ResidueField.map g).comp (algebraMap K P.ResidueField)
  let gₜ : regularSubring t →+* A :=
    ((algebraMap (RatFunc K) L).comp (regularSubring t).subtype).codRestrict A.toSubring
      fun x ↦ hA ⟨x, mem_regularSubring_iff_mem_integers.mp x.property⟩
  -- `regularSubring t` is `P.integers` as a subring, so `gₜ` is `g` on the same elements, and
  -- both are the inclusion into `L` with the codomain restricted to `𝒪`.
  have hg (x : regularSubring t) :
      gₜ x = g ⟨x, mem_regularSubring_iff_mem_integers.mp x.property⟩ := rfl
  have hgₜ : (algebraMap A L).comp gₜ =
      (algebraMap (RatFunc K) L).comp (regularSubring t).subtype := RingHom.ext fun _ ↦ rfl
  -- The residue of a function regular at `t` is its value at `t`.
  have hres (x : regularSubring t) : IsLocalRing.residue A (gₜ x) = ι (regularEval t x) := by
    rw [hg, RingHom.comp_apply, algebraMap_regularEval, IsLocalRing.ResidueField.map_residue]
  refine ⟨A, ι, fun p hp ↦ ?_⟩
  obtain ⟨q, rfl⟩ := exists_map_subtype_eq_of_eval_denom_coeff_ne_zero hp
  refine ⟨q.map gₜ, by rw [Polynomial.map_map, Polynomial.map_map, hgₜ], ?_⟩
  rw [specialize_eq_map_regularEval rfl]
  ext n
  simp [hres]

/-- Let `fA ∈ 𝒪[Y]` lift `f ∈ K(T)[Y]` to a valuation ring `𝒪` of `L` and reduce to `f(t, Y)`
through an embedding `ι` of `K` into the residue field. If specialization keeps the degree of `f`,
the leading coefficient of `fA` is a unit, so every root of `f` in `L` lies in `𝒪`. -/
private theorem mem_of_mem_roots {A : ValuationSubring L} {ι : K →+* IsLocalRing.ResidueField A}
    {t : K} {f : (RatFunc K)[X]} {fA : A[X]} (hfA : fA.map (algebraMap A L) =
      f.map (algebraMap (RatFunc K) L)) (hres : fA.map (IsLocalRing.residue A) =
      (specialize t f).map ι) (hdeg : (specialize t f).natDegree = f.natDegree)
    {y : L} (hy : y ∈ (f.map (algebraMap (RatFunc K) L)).roots) : y ∈ A := by
  have hinj := FaithfulSMul.algebraMap_injective A L
  have hfAdeg : fA.natDegree = f.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj, hfA, natDegree_map]
  have hpos : 0 < f.natDegree := by
    have := (Multiset.card_pos_iff_exists_mem.mpr ⟨y, hy⟩).trans_le (card_roots' _)
    rwa [natDegree_map] at this
  -- The leading coefficient of `fA` reduces to that of `f(t, Y)`, so it is a unit of `𝒪`.
  have hunit : IsUnit fA.leadingCoeff := by
    refine (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_
    have h := congrArg (fun p ↦ p.coeff fA.natDegree) hres
    rw [coeff_map, coeff_map, coeff_natDegree, hfAdeg, ← hdeg, coeff_natDegree] at h
    rw [h, map_ne_zero_iff _ ι.injective, leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt (hdeg ▸ hpos)
  -- `lc(fA) • y` is integral over `𝒪`, hence lies in `𝒪`.
  have hy0 : aeval y fA = 0 := by
    rw [← eval_map_algebraMap, hfA]
    exact (mem_roots'.mp hy).2
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_leadingCoeff_smul fA y hy0)
  have : y = algebraMap A L (↑hunit.unit⁻¹ * z) := by
    -- `u⁻¹ • (lc(fA) • y) = (u⁻¹ * lc(fA)) • y = y` for the unit `u = lc(fA)`.
    rw [map_mul, hz, ← Algebra.smul_def, smul_smul, IsUnit.val_inv_mul, one_smul]
  rw [this, ValuationSubring.algebraMap_apply]
  exact SetLike.coe_mem _

/-- If `f` splits in `L`, has coefficients regular at `t` and keeps its degree, its roots in `L`
lift to a multiset `RA` over `𝒪` whose residues are the roots of `f(t, Y)` in the residue field,
counted with multiplicity. -/
private theorem exists_map_eq_roots_and_roots_map_eq {t : K} {A : ValuationSubring L}
    {ι : K →+* IsLocalRing.ResidueField A} (hA : LiftsResidue t A ι) {f : (RatFunc K)[X]}
    (hsplit : (f.map (algebraMap (RatFunc K) L)).Splits)
    (hreg : ∀ n, (f.coeff n).denom.eval t ≠ 0) (hdeg : (specialize t f).natDegree = f.natDegree)
    (hft0 : specialize t f ≠ 0) :
    ∃ RA : Multiset A, RA.map (algebraMap A L) = (f.map (algebraMap (RatFunc K) L)).roots ∧
      ((specialize t f).map ι).roots = RA.map (IsLocalRing.residue A) := by
  set φ := algebraMap (RatFunc K) L
  have hinj := FaithfulSMul.algebraMap_injective A L
  obtain ⟨fA, hfA, hfres⟩ := hA f hreg
  have hRA : ∀ y ∈ (f.map φ).roots, y ∈ A := fun y hy ↦ mem_of_mem_roots hfA hfres hdeg hy
  set RA : Multiset A := (f.map φ).roots.pmap (fun y hy ↦ ⟨y, hy⟩) hRA
  have hRAmap : RA.map (algebraMap A L) = (f.map φ).roots := by
    simp [RA, Multiset.map_pmap, Multiset.pmap_eq_map]
  refine ⟨RA, hRAmap, ?_⟩
  -- Over `𝒪`, `fA` is `lc(fA) ∏ (Y - y)`, so `f(t, Y)` splits over the residue field.
  have hfAprod : fA = C fA.leadingCoeff * (RA.map fun z ↦ X - C z).prod := by
    refine map_injective _ hinj ?_
    have hlc : algebraMap A L fA.leadingCoeff = (f.map φ).leadingCoeff := by
      rw [← leadingCoeff_map_of_injective hinj, hfA]
    rw [hfA, hsplit.eq_prod_roots, ← hRAmap]
    simp [Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def, hlc]
  have hft : (specialize t f).map ι = C (IsLocalRing.residue A fA.leadingCoeff) *
      ((RA.map (IsLocalRing.residue A)).map fun z ↦ X - C z).prod := by
    rw [← hfres]
    conv_lhs => rw [hfAprod]
    simp [Polynomial.map_multiset_prod, Multiset.map_map]
  have hne : IsLocalRing.residue A fA.leadingCoeff ≠ 0 := fun h ↦ by
    rw [h, C_0, zero_mul, Polynomial.map_eq_zero] at hft
    exact hft0 hft
  rw [hft, roots_C_mul _ hne, roots_multiset_prod_X_sub_C]

/-- With the roots of `f` lifted to `RA` over `𝒪` as in `exists_map_eq_roots_and_roots_map_eq`,
every monic factor `h` of `f(t, Y)` is, over the residue field, the reduction of
`∏_{y ∈ J} (Y - y)` for a submultiset `J` of the roots of `f` with `h.natDegree` elements. -/
private theorem exists_le_roots_map_prod_eq {t : K} {A : ValuationSubring L}
    {ι : K →+* IsLocalRing.ResidueField A} {f : (RatFunc K)[X]} {RA : Multiset A}
    (hRA : RA.map (algebraMap A L) = (f.map (algebraMap (RatFunc K) L)).roots)
    (hroots : ((specialize t f).map ι).roots = RA.map (IsLocalRing.residue A))
    (hsplit : ((specialize t f).map ι).Splits) (hft0 : specialize t f ≠ 0) {h : K[X]}
    (hmon : h.Monic) (hdvd : h ∣ specialize t f) :
    ∃ J ≤ (f.map (algebraMap (RatFunc K) L)).roots, Multiset.card J = h.natDegree ∧
      ∃ QA : A[X], QA.map (algebraMap A L) = (J.map fun y ↦ X - C y).prod ∧
        QA.map (IsLocalRing.residue A) = h.map ι := by
  have hhsplit := hsplit.of_dvd (Polynomial.map_ne_zero hft0) (Polynomial.map_dvd ι hdvd)
  obtain ⟨JA, hJA, hJAeq⟩ := Multiset.le_map_iff.mp
    (hroots ▸ roots.le_of_dvd (Polynomial.map_ne_zero hft0) (Polynomial.map_dvd ι hdvd))
  refine ⟨JA.map (algebraMap A L), hRA ▸ Multiset.map_le_map hJA, ?_,
    (JA.map fun z ↦ X - C z).prod, ?_, ?_⟩
  · rw [Multiset.card_map, ← Multiset.card_map (IsLocalRing.residue A), ← hJAeq,
      ← hhsplit.natDegree_eq_card_roots, natDegree_map]
  · simp [Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def]
  · rw [hhsplit.eq_prod_roots_of_monic (hmon.map ι), hJAeq]
    simp [Polynomial.map_multiset_prod, Multiset.map_map]

/-- The specialization `f(t, Y)` of an irreducible `f` with coefficients regular at `t` and the
same degree is irreducible if, for every submultiset `J` of the roots of `f` in its splitting field
and every coefficient `c ∉ K(T)` of `∏_{y ∈ J} (Y - y)`, the minimal polynomial of `c` over `K(T)`
has coefficients regular at `t` and its specialization has no root in `K`. -/
private theorem irreducible_specialize_of_forall_eval_minpoly_ne_zero {f : (RatFunc K)[X]}
    (hf : Irreducible f) {t : K} (hreg : ∀ n, (f.coeff n).denom.eval t ≠ 0)
    (hdeg : (specialize t f).natDegree = f.natDegree)
    (hc : ∀ J ≤ (f.map (algebraMap (RatFunc K) f.SplittingField)).roots, ∀ k,
      (J.map fun y ↦ X - C y).prod.coeff k ∉ (algebraMap (RatFunc K) f.SplittingField).range →
      (∀ n, ((minpoly (RatFunc K) ((J.map fun y ↦ X - C y).prod.coeff k)).coeff n).denom.eval t ≠
        0) ∧ ∀ y : K,
        (specialize t (minpoly (RatFunc K) ((J.map fun y ↦ X - C y).prod.coeff k))).eval y ≠ 0) :
    Irreducible (specialize t f) := by
  set L := f.SplittingField
  set φ := algebraMap (RatFunc K) L
  obtain ⟨A, ι, hA⟩ := exists_liftsResidue L t
  have hn : 0 < f.natDegree := hf.natDegree_pos
  have hft0 : specialize t f ≠ 0 := ne_zero_of_natDegree_gt (hdeg ▸ hn)
  have hfsplit := IsSplittingField.splits L f
  obtain ⟨RA, hRA, hroots⟩ := exists_map_eq_roots_and_roots_map_eq hA hfsplit hreg hdeg hft0
  have hcard : Multiset.card RA = f.natDegree := by
    rw [← Multiset.card_map (algebraMap A L), hRA, ← hfsplit.natDegree_eq_card_roots,
      natDegree_map]
  have hsplit : ((specialize t f).map ι).Splits := splits_iff_card_roots.mpr (by
    rw [hroots, Multiset.card_map, hcard, natDegree_map, hdeg])
  -- A proper monic factor `h` of `f(t, Y)` comes from a proper monic factor `Q` of `f` over `L`.
  rw [irreducible_iff_lt_natDegree_lt hft0 (not_isUnit_of_natDegree_pos _ (hdeg ▸ hn))]
  intro h hmon hhdeg hdvd
  rw [Finset.mem_Ioc, hdeg] at hhdeg
  obtain ⟨J, hJ, hcardJ, QA, hQA, hQres⟩ :=
    exists_le_roots_map_prod_eq hRA hroots hsplit hft0 hmon hdvd
  -- Some coefficient of `Q` lies outside `K(T)`, since `f` is irreducible.
  obtain ⟨k, hk⟩ : ∃ k, (J.map fun y ↦ X - C y).prod.coeff k ∉ φ.range := by
    by_contra! hall
    obtain ⟨P, hP⟩ := (lifts_iff_coeff_lifts _).mpr fun k ↦ RingHom.mem_range.mp (hall k)
    rw [coe_mapRingHom] at hP
    have hPdeg : P.natDegree = h.natDegree := by
      rw [← natDegree_map φ, hP, natDegree_multiset_prod_X_sub_C_eq_card, hcardJ]
    obtain ⟨u, hu⟩ : P ∣ f := by
      rw [← map_dvd_map' φ, hP, hfsplit.eq_prod_roots]
      exact (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hJ)).mul_left _
    have hfdeg : f.natDegree = P.natDegree + u.natDegree :=
      hu ▸ natDegree_mul (left_ne_zero_of_mul (hu ▸ hf.ne_zero))
        (right_ne_zero_of_mul (hu ▸ hf.ne_zero))
    rcases hf.isUnit_or_isUnit hu with hunit | hunit <;>
    · have := natDegree_eq_zero_of_isUnit hunit
      omega
  -- The specialized minimal polynomial of the coefficient `Q_k` has the root `h_k ∈ K`.
  obtain ⟨hpreg, hproot⟩ := hc J hJ k hk
  obtain ⟨pA, hpA, hpres⟩ := hA _ hpreg
  -- Transport `minpoly.aeval` from `L` to `𝒪` and then to the residue field.
  have h0 : (pA.map (algebraMap A L)).eval ((QA.map (algebraMap A L)).coeff k) = 0 := by
    rw [hpA, hQA, eval_map_algebraMap, minpoly.aeval]
  rw [coeff_map, eval_map_apply, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A L)] at h0
  have h1 : (pA.map (IsLocalRing.residue A)).eval ((QA.map (IsLocalRing.residue A)).coeff k) =
      0 := by
    rw [coeff_map, eval_map_apply, h0, map_zero]
  rw [hpres, hQres, coeff_map, eval_map_apply, map_eq_zero_iff _ ι.injective] at h1
  exact hproot _ h1

/-- **Hilbert sets contain root-free sets.** For an irreducible separable `f ∈ K(T)[Y]` there
are finitely many irreducible separable polynomials `p ∈ K(T)[Y]` of degree at least two and a
finite set `A ⊆ K` such that every parameter `t ∉ A` at which no specialization `p(t, Y)` has a
root in `K` lies in the Hilbert set of `f`. -/
theorem exists_setOf_forall_eval_ne_zero_diff_subset_hilbertSet {f : (RatFunc K)[X]}
    (hf : Irreducible f) (hfs : f.Separable) :
    ∃ (s : Finset (RatFunc K)[X]) (A : Set K), A.Finite ∧
      (∀ p ∈ s, Irreducible p ∧ p.Separable ∧ 2 ≤ p.natDegree) ∧
      {t | ∀ p ∈ s, ∀ y, (specialize t p).eval y ≠ 0} \ A ⊆ hilbertSet {f} := by
  classical
  set L := f.SplittingField
  set φ := algebraMap (RatFunc K) L
  have : IsGalois (RatFunc K) L := IsGalois.of_separable_splitting_field hfs
  -- The coefficients outside `K(T)` of the products `∏_{y ∈ J} (Y - y)` over submultisets `J`
  -- of the roots of `f`, and their minimal polynomials.
  set cs : Finset L := ((f.map φ).roots.powerset.toFinset.biUnion fun J ↦
    (J.map fun y ↦ X - C y).prod.support.image (J.map fun y ↦ X - C y).prod.coeff).filter
      (· ∉ φ.range)
  set s := cs.image (minpoly (RatFunc K))
  set B : Set K := ⋃ p ∈ insert f s,
    {t | (∃ n, (p.coeff n).denom.eval t = 0) ∨ (specialize t p).natDegree ≠ p.natDegree}
  refine ⟨s, B, (insert f s).finite_toSet.biUnion fun p _ ↦
    finite_setOf_exists_eval_denom_coeff_eq_zero_or_natDegree_ne p, ?_, ?_⟩
  · simp only [s, Finset.mem_image]
    rintro _ ⟨c, hc, rfl⟩
    have hcK : c ∉ φ.range := (Finset.mem_filter.mp hc).2
    have hint : IsIntegral (RatFunc K) c := Algebra.IsIntegral.isIntegral c
    refine ⟨minpoly.irreducible hint, Algebra.IsSeparable.isSeparable _ c, ?_⟩
    have h0 := minpoly.natDegree_pos hint
    have h1 : (minpoly (RatFunc K) c).natDegree ≠ 1 :=
      fun h ↦ hcK (minpoly.natDegree_eq_one_iff.mp h)
    omega
  · rintro t ⟨hroot, htB⟩
    have hgood (p) (hp : p ∈ insert f s) : (∀ n, (p.coeff n).denom.eval t ≠ 0) ∧
        (specialize t p).natDegree = p.natDegree := by
      have h := not_or.mp fun h ↦ htB (Set.mem_biUnion hp h)
      exact ⟨not_exists.mp h.1, not_ne_iff.mp h.2⟩
    obtain ⟨hreg, hdeg⟩ := hgood f (Finset.mem_insert_self _ _)
    refine mem_hilbertSet.mpr fun p hp ↦ ?_
    rw [Set.mem_singleton_iff.mp hp]
    refine ⟨hreg, hdeg, irreducible_specialize_of_forall_eval_minpoly_ne_zero hf hreg hdeg
      fun J hJ k hk ↦ ?_⟩
    have hmem : minpoly (RatFunc K) ((J.map fun y ↦ X - C y).prod.coeff k) ∈ s :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨J, Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr hJ), Finset.mem_image_of_mem _
          (mem_support_iff.mpr fun h0 ↦ hk (h0 ▸ zero_mem _))⟩, hk⟩)
    exact ⟨(hgood _ (Finset.mem_insert_of_mem hmem)).1, hroot _ hmem⟩

end RationalSpecialization

open RationalSpecialization

variable {K : Type*} [Field K]

/-- **Hilbertian fields through rational roots.** A field `K` is Hilbertian exactly when, for every
finite family of irreducible separable polynomials of degree at least two in `K(T)[Y]` and every
finite set `A ⊆ K`, some parameter `t ∉ A` makes every specialization `p(t, Y)` free of roots in
`K`. -/
theorem isHilbertian_iff_forall_exists_notMem_forall_eval_ne_zero : IsHilbertian K ↔
    ∀ s : Finset (RatFunc K)[X], (∀ p ∈ s, Irreducible p ∧ p.Separable ∧ 2 ≤ p.natDegree) →
      ∀ A : Set K, A.Finite → ∃ t ∉ A, ∀ p ∈ s, ∀ y : K, (specialize t p).eval y ≠ 0 := by
  classical
  refine ⟨fun hK s hs A hA ↦ ?_, fun h ↦ isHilbertian_iff.mpr fun s hs ↦ ?_⟩
  · -- An irreducible specialization of degree at least two has no root.
    obtain ⟨t, htA, -, ht⟩ := hK.exists_notMem_eval_ne_zero_mem_hilbertSet
      (fun p hp ↦ ⟨(hs p hp).1, (hs p hp).2.1⟩) one_ne_zero hA
    refine ⟨t, htA, fun p hp y hy ↦ ?_⟩
    obtain ⟨-, hdeg, hirr⟩ := mem_hilbertSet.mp ht p hp
    have h1 := degree_eq_one_of_irreducible_of_root hirr hy
    rw [degree_eq_natDegree hirr.ne_zero, hdeg] at h1
    have h2 := (hs p hp).2.2
    norm_cast at h1
    omega
  · -- Combine the root-free sets contained in the Hilbert sets of the members of `s`.
    choose! g B hB hg hsub using fun p (hp : p ∈ s) ↦
      exists_setOf_forall_eval_ne_zero_diff_subset_hilbertSet (hs p hp).1 (hs p hp).2
    obtain ⟨t, htB, ht⟩ := h (s.biUnion g) (fun p hp ↦ by
        obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.mp hp
        exact hg q hq p hpq) (⋃ p ∈ s, B p) (s.finite_toSet.biUnion hB)
    refine ⟨t, mem_hilbertSet.mpr fun p hp ↦ ?_⟩
    have := hsub p hp ⟨fun q hq ↦ ht q (Finset.mem_biUnion.mpr ⟨p, hp, hq⟩),
      fun htp ↦ htB (Set.mem_biUnion hp htp)⟩
    exact mem_hilbertSet.mp this p rfl

end TauCeti
