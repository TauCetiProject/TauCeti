/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.IntegralLattice.ProperClassNumber
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# The mass and the proper mass of a genus

For an integral lattice `L` in a rational space `V`, the **mass** of its genus is

  `m(L) = ∑_{cls M ∈ gen L} 1 / |O(M)|`,

the sum over the classes in the genus of `L` (`TauCeti.IntegralLattice.genusClasses`), and the
**proper mass** is

  `m⁺(L) = ∑_{cls⁺ M ∈ gen L} 1 / |SO(M)|`,

the sum over the proper classes of the lattices in the genus
(`TauCeti.IntegralLattice.genusProperClasses`). Both are sums over finite sets when
the genus contains finitely many classes, which holds for definite lattices
(`TauCeti.IntegralLattice.IsPosDef.finite_genusClasses`) and in rank at most one. They are defined
for every lattice, through `finsum`. Some of the comparison theorems, for example
`properMass_eq_two_mul_mass` and `sum_inv_natCard_isometry_le_mass`, assume a finite genus,
while the mass-check criterion `sum_inv_natCard_isometry_eq_mass_iff` does not. A class with
infinite isometry group contributes `0`, because `Nat.card` of an infinite type is `0` and
`0⁻¹ = 0`. This happens for every degenerate lattice of rank at least two, whose shears along the
radical are isometries, and for many indefinite lattices, although some indefinite lattices (such
as the hyperbolic plane `xy`, with four isometries) have finite isometry
groups. So the masses have their classical meaning only for definite lattices, where the isometry
groups are always finite.

In positive rank the two masses are related by `m⁺ = 2m`
(`TauCeti.IntegralLattice.properMass_eq_two_mul_mass`). A class `cls M` of the genus either is a
single proper class, when `M` has an improper automorphism and `|O(M)| = 2 |SO(M)|`, or splits
into two proper classes, when `O(M) = SO(M)`; in both cases it contributes `2 / |O(M)|` to the
proper mass. The relation fails in rank zero, where the only lattice is the zero lattice and
`m⁺ = m = 1`. In rank one the genus of `L` is the class of `L` and `O(L) = {±1}`, so `m = 1/2` and
`m⁺ = 1`.

Scaling the form by a nonzero integer `n` changes neither the mass nor the proper mass
(`TauCeti.IntegralLattice.mass_smul`, `TauCeti.IntegralLattice.properMass_smul`). The lattices in
the genus of `n • L` are exactly the scalings by `n` of the lattices in the genus of `L`, because
the genus fixes the scale ideal, and a lattice and its scaling have the same isometries, proper
and improper. In particular the twist `L(a)` of `L` by an integer `a > 0` has the masses of `L`;
for `a < 0` the twist exchanges positive and negative definite genera, and the equalities persist.

There is no product formula for the mass of an orthogonal sum: the genus of `L ⊕ M` can contain
classes that are not orthogonal sums of classes from the genera of `L` and `M`, such as `D₁₆⁺` in
the genus of `E₈ ⊕ E₈`.

## Main definitions

* `TauCeti.IntegralLattice.mass`: the mass `m(L)` of the genus of `L`.
* `TauCeti.IntegralLattice.properMass`: the proper mass `m⁺(L)` of the genus of `L`.

## Main results

* `TauCeti.IntegralLattice.two_mul_mass_le_classNumber`: in positive rank with finitely many
  classes in the genus, twice the mass is at most the class number.
* `TauCeti.IntegralLattice.properMass_eq_two_mul_mass`: in positive rank, `m⁺ = 2m`.
* `TauCeti.IntegralLattice.mass_smul` and `TauCeti.IntegralLattice.properMass_smul`: the twist
  `n • L` by a nonzero integer has the mass and the proper mass of `L`.
* `TauCeti.IntegralLattice.sum_inv_natCard_isometry_le_mass` and
  `TauCeti.IntegralLattice.sum_inv_natCard_isometry_eq_mass_iff`: pairwise non-isometric lattices
  in a genus carry at most its mass, and, when every class has a finite isometry group, they carry
  all of it exactly when their number is the class number, that is, in a genus with finitely many
  classes, exactly when they represent every class.
* `TauCeti.IntegralLattice.mass_eq_one_of_finrank_eq_zero` and
  `TauCeti.IntegralLattice.properMass_eq_one_of_finrank_eq_zero`: in rank zero, `m = m⁺ = 1`.
* `TauCeti.IntegralLattice.mass_eq_inv_two_of_finrank_eq_one` and
  `TauCeti.IntegralLattice.properMass_eq_one_of_finrank_eq_one`: in rank one, `m = 1/2` and
  `m⁺ = 1`.

## References

* J. H. Conway and N. J. A. Sloane, *Low-dimensional lattices. IV. The mass formula*,
  Proc. R. Soc. Lond. A 419 (1988), §2, equation (1), and §§3, 6, for the low-rank values.
* O. T. O'Meara, *Introduction to Quadratic Forms*, §102A.
-/

public section

open Module

namespace TauCeti.IntegralLattice

universe u

variable {V : Type u} {W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {L M : IntegralLattice V}

section Mass

/-- The **mass** of the genus of `L`: the sum of `1 / |O(M)|` over the classes `cls M` in the genus
of `L`. It is a finite sum when the genus contains finitely many classes.

Since `Nat.card` of an infinite type is `0` and `0⁻¹ = 0`, a class whose isometry group is infinite
contributes `0`, and `finsum` makes the mass of a genus with infinitely many classes `0`. The mass
therefore has its classical meaning only for definite lattices, where `O(M)` is finite. -/
noncomputable def mass (L : IntegralLattice V) : ℚ :=
  ∑ᶠ c ∈ L.genusClasses, ((Nat.card (Isometry c.out c.out) : ℚ))⁻¹

/-- The **proper mass** of the genus of `L`: the sum of `1 / |SO(M)|` over the proper classes
`cls⁺ M` of the lattices `M` in the genus of `L`.

As for `TauCeti.IntegralLattice.mass`, a proper class whose special isometry group is infinite
contributes `0`, and a genus with infinitely many proper classes has proper mass `0`, so the
proper mass has its classical meaning only for definite lattices. -/
noncomputable def properMass (L : IntegralLattice V) : ℚ :=
  ∑ᶠ c ∈ L.genusProperClasses, ((Nat.card (specialOrthogonalGroup c.out) : ℚ))⁻¹

theorem mass_def (L : IntegralLattice V) :
    L.mass = ∑ᶠ c ∈ L.genusClasses, ((Nat.card (Isometry c.out c.out) : ℚ))⁻¹ :=
  (rfl)

theorem properMass_def (L : IntegralLattice V) :
    L.properMass =
      ∑ᶠ c ∈ L.genusProperClasses, ((Nat.card (specialOrthogonalGroup c.out) : ℚ))⁻¹ :=
  (rfl)

/-- **The mass is an invariant of the genus.** Lattices of the same genus have the same mass, even
when they live in different ambient spaces. -/
theorem SameGenus.mass_eq {M : IntegralLattice W} (h : L.SameGenus M) : L.mass = M.mass := by
  obtain ⟨f⟩ := h.nonempty_linearEquiv
  refine finsum_mem_eq_of_bijOn (isometryQuotientEquiv f)
    ((Equiv.image_eq_iff_bijOn _).mp <| Set.ext fun c ↦ by
      rw [Set.mem_image_equiv, ← isometryQuotientEquiv_mem_genusClasses_iff f h,
        Equiv.apply_symm_apply]) fun c _ ↦ ?_
  obtain ⟨e⟩ := c.nonempty_isometry_transport_out f
  rw [((c.out.transportIsometry f).trans e).natCard_isometry_eq]

/-- **The proper mass is an invariant of the genus.** Lattices of the same genus have the same
proper mass, even when they live in different ambient spaces. -/
theorem SameGenus.properMass_eq {M : IntegralLattice W} (h : L.SameGenus M) :
    L.properMass = M.properMass := by
  obtain ⟨f⟩ := h.nonempty_linearEquiv
  refine finsum_mem_eq_of_bijOn (properIsometryQuotientEquiv f)
    ((Equiv.image_eq_iff_bijOn _).mp <| Set.ext fun d ↦ ?_) fun d _ ↦ ?_
  · rw [Set.mem_image_equiv, ← properIsometryQuotientEquiv_mem_genusProperClasses_iff f h,
      Equiv.apply_symm_apply]
  · obtain ⟨e, -⟩ := d.exists_isProper_transport_out f
    rw [((d.out.transportIsometry f).trans e).natCard_specialOrthogonalGroup_eq]

open scoped Pointwise in
/-- **The mass of a twist.** Scaling the form by a nonzero integer does not change the mass: the
classes in the genus of `n • L` are the scalings of the classes in the genus of `L`, and a lattice
and its scaling have the same isometries. -/
@[simp]
theorem mass_smul {n : ℤ} (hn : n ≠ 0) (L : IntegralLattice V) : (n • L).mass = L.mass := by
  rw [mass_def, mass_def, genusClasses_smul hn, ← Set.image_smul,
    finsum_mem_image (smul_isometryQuotient_injective hn).injOn]
  refine finsum_mem_congr rfl fun c _ ↦ ?_
  have hc : n • c = (n • c.out).isometryClass := by
    rw [← smul_isometryClass, isometryClass_out]
  obtain ⟨e⟩ := isometryClass_eq_isometryClass_iff.mp ((isometryClass_out (n • c)).trans hc)
  rw [e.natCard_isometry_eq, natCard_isometry_smul hn]

open scoped Pointwise in
/-- **The proper mass of a twist.** Scaling the form by a nonzero integer does not change the
proper mass: the proper classes in the genus of `n • L` are the scalings of the proper classes in
the genus of `L`, and a lattice and its scaling have the same proper isometries. -/
@[simp]
theorem properMass_smul {n : ℤ} (hn : n ≠ 0) (L : IntegralLattice V) :
    (n • L).properMass = L.properMass := by
  rw [properMass_def, properMass_def, genusProperClasses_smul hn, ← Set.image_smul,
    finsum_mem_image (smul_properIsometryQuotient_injective hn).injOn]
  refine finsum_mem_congr rfl fun d _ ↦ ?_
  have hd : n • d = (n • d.out).properIsometryClass := by
    rw [← smul_properIsometryClass, properIsometryClass_out]
  obtain ⟨e, -⟩ := properIsometryClass_eq_properIsometryClass_iff.mp
    ((properIsometryClass_out (n • d)).trans hd)
  rw [e.natCard_specialOrthogonalGroup_eq, natCard_specialOrthogonalGroup_smul hn]

/-- A class of the genus contributes `2 / |O(M)|` to the proper mass: it splits into
`2 / [O(M) : SO(M)]` proper classes, each contributing `1 / |SO(M)|`. -/
private theorem ncard_mul_inv_natCard_specialOrthogonalGroup (hV : 0 < finrank ℚ V)
    (c : IsometryQuotient V) :
    ((ProperIsometryQuotient.toIsometryQuotient ⁻¹' {c}).ncard : ℚ) *
        ((Nat.card (specialOrthogonalGroup c.out) : ℚ))⁻¹ =
      2 * ((Nat.card (Isometry c.out c.out) : ℚ))⁻¹ := by
  have h := natCard_preimage_toIsometryQuotient_mul_index c.out hV
  rw [isometryClass_out, Nat.card_coe_set_eq] at h
  have hi : ((specialOrthogonalGroup c.out).index : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr fun h₀ ↦ by rw [h₀, mul_zero] at h; omega
  have h' : ((ProperIsometryQuotient.toIsometryQuotient ⁻¹' {c}).ncard : ℚ) *
      (specialOrthogonalGroup c.out).index = 2 := by
    exact_mod_cast h
  rw [← (specialOrthogonalGroup c.out).card_mul_index, Nat.cast_mul, ← h']
  field_simp

/-- **The proper mass is twice the mass** in positive rank, for a genus with finitely many
classes. -/
theorem properMass_eq_two_mul_mass (hL : L.genusClasses.Finite) (hn : 0 < finrank ℤ L) :
    L.properMass = 2 * L.mass := by
  classical
  have hV : 0 < finrank ℚ V := L.finrank_carrier ▸ hn
  have hP := finite_genusProperClasses_iff.mpr hL
  rw [properMass_def, mass_def, finsum_mem_eq_finite_toFinset_sum _ hP,
    finsum_mem_eq_finite_toFinset_sum _ hL, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := ProperIsometryQuotient.toIsometryQuotient)
      (t := hL.toFinset) fun d hd ↦ by simpa [mem_genusProperClasses_iff] using hd]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  -- Every proper class over `c` has a special isometry group of the same order as `c.out`.
  have hfib : ∀ d ∈ {d ∈ hP.toFinset | d.toIsometryQuotient = c},
      ((Nat.card (specialOrthogonalGroup d.out) : ℚ))⁻¹ =
        ((Nat.card (specialOrthogonalGroup c.out) : ℚ))⁻¹ := by
    intro d hd
    obtain ⟨e⟩ := d.nonempty_isometry_out
    rw [(Finset.mem_filter.mp hd).2] at e
    rw [e.natCard_specialOrthogonalGroup_eq]
  have hcard : (({d ∈ hP.toFinset | d.toIsometryQuotient = c} : Finset _) :
      Set (ProperIsometryQuotient V)) = ProperIsometryQuotient.toIsometryQuotient ⁻¹' {c} := by
    ext d
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_preimage,
      Set.mem_singleton_iff]
    refine ⟨fun hd ↦ hd.2, fun hd ↦ ⟨mem_genusProperClasses_iff.mpr ?_, hd⟩⟩
    rw [hd]
    exact hL.mem_toFinset.mp hc
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset, hcard,
    ncard_mul_inv_natCard_specialOrthogonalGroup hV c]

/-- Twice the mass of a positive-rank lattice with finitely many classes in its genus is at most
its class number: each class has distinct isometries `id` and `-id`. -/
theorem two_mul_mass_le_classNumber (hgen : L.genusClasses.Finite) (hn : 0 < finrank ℤ L) :
    2 * L.mass ≤ (L.classNumber : ℚ) := by
  classical
  have : FiniteDimensional ℚ V := L.finiteDimensional
  have : Nontrivial V := finrank_pos_iff.mp (L.finrank_carrier ▸ hn)
  simp only [mass_def, finsum_mem_eq_finite_toFinset_sum _ hgen, classNumber_def,
    Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hgen]
  calc
    _ = ∑ c ∈ hgen.toFinset, 2 * (Nat.card (Isometry c.out c.out) : ℚ)⁻¹ := Finset.mul_sum ..
    _ ≤ ∑ _c ∈ hgen.toFinset, (1 : ℚ) := by
      refine Finset.sum_le_sum fun c _ ↦ ?_
      cases finite_or_infinite (Isometry c.out c.out) with
      | inl hf =>
        have : Nontrivial (Isometry c.out c.out) :=
          ⟨⟨Isometry.neg _, Isometry.refl _, Isometry.neg_ne_refl _⟩⟩
        have hcard : (2 : ℚ) ≤ Nat.card (Isometry c.out c.out) := by
          exact_mod_cast (Finite.one_lt_card : 2 ≤ Nat.card (Isometry c.out c.out))
        rw [← div_eq_mul_inv]
        exact (div_le_one (by positivity)).mpr hcard
      | inr hi => simp
    _ = _ := by simp

end Mass

section Family

variable {ι : Type*} [Fintype ι] {f : ι → IntegralLattice V}

/-- The reciprocal isometry group orders of pairwise non-isometric lattices sum to the mass terms
of their classes. -/
private theorem sum_inv_natCard_isometry_eq_sum_image [DecidableEq (IsometryQuotient V)]
    (hf : Pairwise fun i j ↦ IsEmpty (Isometry (f i) (f j))) :
    ∑ i, ((Nat.card (Isometry (f i) (f i)) : ℚ))⁻¹ =
      ∑ c ∈ Finset.univ.image (isometryClass ∘ f), ((Nat.card (Isometry c.out c.out) : ℚ))⁻¹ := by
  rw [Finset.sum_image fun i _ j _ hij ↦ injective_isometryClass_comp hf hij]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨e⟩ := isometryClass_eq_isometryClass_iff.mp (isometryClass_out (f i).isometryClass)
  rw [Function.comp_apply, e.natCard_isometry_eq]

/-- The classes of a family of lattices in the genus of `L` are classes in the genus of `L`. -/
private theorem image_isometryClass_comp_subset [DecidableEq (IsometryQuotient V)]
    (hL : L.genusClasses.Finite) (hgen : ∀ i, L.SameGenus (f i)) :
    Finset.univ.image (isometryClass ∘ f) ⊆ hL.toFinset := fun _ hc ↦ by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
  exact hL.mem_toFinset.mpr (range_isometryClass_comp_subset hgen ⟨i, rfl⟩)

/-- **Pairwise non-isometric lattices in a genus carry at most its mass**: the reciprocal orders
of their isometry groups sum to at most the mass, for a genus with finitely many classes. -/
theorem sum_inv_natCard_isometry_le_mass (hL : L.genusClasses.Finite)
    (hgen : ∀ i, L.SameGenus (f i)) (hf : Pairwise fun i j ↦ IsEmpty (Isometry (f i) (f j))) :
    ∑ i, ((Nat.card (Isometry (f i) (f i)) : ℚ))⁻¹ ≤ L.mass := by
  classical
  rw [sum_inv_natCard_isometry_eq_sum_image hf, mass_def, finsum_mem_eq_finite_toFinset_sum _ hL]
  exact Finset.sum_le_sum_of_subset_of_nonneg (image_isometryClass_comp_subset hL hgen)
    fun _ _ _ ↦ by positivity

/-- A positive reciprocal isometry group order: the isometry group of a lattice in the genus of
`L` is finite and nonempty, so its order contributes a positive term. -/
private theorem inv_natCard_isometry_pos
    (hO : ∀ M : IntegralLattice V, L.SameGenus M → Finite (Isometry M M))
    {M : IntegralLattice V} (hM : L.SameGenus M) :
    0 < ((Nat.card (Isometry M M) : ℚ))⁻¹ :=
  inv_pos.mpr (Nat.cast_pos.mpr (Nat.card_pos_iff.mpr ⟨⟨Isometry.refl _⟩, hO _ hM⟩))

/-- In a genus with infinitely many classes, each with a finite isometry group, a family of
lattices in the genus has reciprocal isometry group orders summing to the mass (which is `0` by
the `finsum` convention) exactly when the family is empty, and the class number is `0`. -/
private theorem sum_inv_natCard_isometry_eq_mass_iff_of_infinite (hL : ¬ L.genusClasses.Finite)
    (hO : ∀ M : IntegralLattice V, L.SameGenus M → Finite (Isometry M M))
    (hgen : ∀ i, L.SameGenus (f i)) :
    ∑ i, ((Nat.card (Isometry (f i) (f i)) : ℚ))⁻¹ = L.mass ↔ Nat.card ι = L.classNumber := by
  have hinf : L.genusClasses.Infinite := hL
  have hclass : L.classNumber = 0 := Nat.eq_zero_of_not_pos (classNumber_pos_iff.not.mpr hL)
  have hmass : L.mass = 0 := by
    rw [mass_def]
    refine finsum_mem_eq_zero_of_infinite <| hinf.mono fun c hc ↦ ⟨hc, ?_⟩
    have := inv_natCard_isometry_pos hO (M := c.out) (mem_genusClasses_iff.mp hc)
    exact this.ne'
  rw [hclass, hmass, Nat.card_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity]
  refine ⟨fun h ↦ Or.inl ⟨fun i ↦ ?_⟩, ?_⟩
  · exact (inv_natCard_isometry_pos hO (hgen i)).ne' (h i (Finset.mem_univ i)) |>.elim
  · rintro (⟨h⟩ | h) i -
    · exact h.false i |>.elim
    · exact (@not_finite ι h _).elim

/-- **A mass check certifies a complete set of classes.** Let each lattice in the genus of `L` have
a finite isometry group, as for a definite lattice. Then, for pairwise non-isometric lattices in
the genus, the reciprocal orders of their isometry groups sum to the mass exactly when their
number is the class number. In a genus with finitely many classes this says that they represent
every class: a missing class would contribute a positive term. For a genus with infinitely many
classes the mass and the class number are `0` by convention and both sides say that the family is
empty. -/
theorem sum_inv_natCard_isometry_eq_mass_iff
    (hO : ∀ M : IntegralLattice V, L.SameGenus M → Finite (Isometry M M))
    (hgen : ∀ i, L.SameGenus (f i)) (hf : Pairwise fun i j ↦ IsEmpty (Isometry (f i) (f j))) :
    ∑ i, ((Nat.card (Isometry (f i) (f i)) : ℚ))⁻¹ = L.mass ↔ Nat.card ι = L.classNumber := by
  classical
  by_cases hL : L.genusClasses.Finite
  swap
  · exact sum_inv_natCard_isometry_eq_mass_iff_of_infinite hL hO hgen
  rw [card_eq_classNumber_iff_of_pairwise_isEmpty_isometry hL hgen hf,
    sum_inv_natCard_isometry_eq_sum_image hf, mass_def, finsum_mem_eq_finite_toFinset_sum _ hL]
  have hsub := image_isometryClass_comp_subset hL hgen
  refine ⟨fun h M hM ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    push Not at hne
    have hM' : M.isometryClass ∉ Finset.univ.image (isometryClass ∘ f) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
        isometryClass_eq_isometryClass_iff, not_exists, not_nonempty_iff]
      exact fun i ↦ ⟨fun e ↦ (hne i).false e⟩
    refine h.not_lt (Finset.sum_lt_sum_of_subset hsub
      (hL.mem_toFinset.mpr (isometryClass_mem_genusClasses_iff.mpr hM)) hM' ?_
      fun _ _ _ ↦ by positivity)
    exact inv_natCard_isometry_pos hO
      (mem_genusClasses_iff.mp (isometryClass_mem_genusClasses_iff.mpr hM))
  · refine congrArg (Finset.sum · _) (hsub.antisymm fun c hc ↦ ?_)
    obtain ⟨i, ⟨e⟩⟩ := h c.out (mem_genusClasses_iff.mp (hL.mem_toFinset.mp hc))
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_univ i, e.isometryClass_eq.trans (isometryClass_out c)⟩

end Family

section LowRank

/-- In rank zero the mass is `1`: the genus is the single class of the zero lattice, whose
isometry group is trivial. -/
theorem mass_eq_one_of_finrank_eq_zero (h : finrank ℤ L = 0) : L.mass = 1 := by
  have := subsingleton_of_finrank_eq_zero h
  rw [mass_def, genusClasses_eq_singleton_of_finrank_le_one (h.trans_le zero_le_one),
    finsum_mem_singleton, Nat.card_unique, Nat.cast_one, inv_one]

/-- In rank zero the proper mass is `1`, so `m⁺ = 2m` fails there. -/
theorem properMass_eq_one_of_finrank_eq_zero (h : finrank ℤ L = 0) : L.properMass = 1 := by
  have := subsingleton_of_finrank_eq_zero h
  rw [properMass_def, genusProperClasses_eq_singleton_of_finrank_le_one (h.trans_le zero_le_one),
    finsum_mem_singleton, Nat.card_unique, Nat.cast_one, inv_one]

/-- In rank one the mass is `1/2`: the genus is the single class of `L`, and `O(L) = {±1}`. -/
theorem mass_eq_inv_two_of_finrank_eq_one (h : finrank ℤ L = 1) : L.mass = 2⁻¹ := by
  obtain ⟨e⟩ := isometryClass_eq_isometryClass_iff.mp (isometryClass_out L.isometryClass)
  rw [mass_def, genusClasses_eq_singleton_of_finrank_le_one h.le, finsum_mem_singleton,
    e.natCard_isometry_eq, natCard_isometry_of_finrank_eq_one h, Nat.cast_ofNat]

/-- In rank one the proper mass is `1`. -/
theorem properMass_eq_one_of_finrank_eq_one (h : finrank ℤ L = 1) : L.properMass = 1 := by
  rw [properMass_eq_two_mul_mass ((genusClasses_eq_singleton_of_finrank_le_one h.le) ▸
      Set.finite_singleton _) (h ▸ one_pos), mass_eq_inv_two_of_finrank_eq_one h,
    mul_inv_cancel₀ two_ne_zero]

end LowRank

end TauCeti.IntegralLattice
