/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Symplectic.Basic
public import TauCeti.AlgebraicGeometry.Schubert.AffineFlag.Total.Pairing

/-!
# The Lagrangian total-lattice embedding of a standard symplectic lattice chain

Let `a : Fin r → Fin (2m)` be a standard periodic lattice chain over a commutative ring `R` with a
chosen element `π`, and let `Q` be the antidiagonal alternating form `TauCeti.JAntidiag m R`. The
incidence scheme `TauCeti.AlgebraicGeometry.standardSymplecticChainScheme R π m a` classifies the
families of submodules `F_j ⊆ A^(2m)` of quotient rank `m` that are compatible with the inclusions
of the chain and for which `F_i` and `F_j` are orthogonal for `Q` if `a j = -a i`, that is, if
`Λ_{a j}` represents the dual of `Λ_{a i}`.

Following Kisin and Pappas, choose a finite list of lattices of the chain that contains every
lattice up to periodicity and is stable under duality: a surjection `e : Fin n → Fin r` and an
involution `σ` of `Fin n` with `a (e (σ i)) = -a (e i)`. In the coordinates of the standard bases,
the perfect pairing of the `i`th lattice of the list with its dual, the `σ i`th one, has Gram matrix
`Q` for every `i`, so all scalings of the pairings are already absorbed in the bases. The total
lattice `R^(2m) ^ n` carries the form `∑ i, Q (x i) (y (σ i))`, which is alternating and perfect.
The direct sum of the `F_{e i}` has quotient rank `n m`, half the rank of the total lattice, and is
Lagrangian for the total form. This gives a closed immersion of the symplectic incidence scheme in
the Lagrangian Grassmannian of the total lattice
(`TauCeti.AlgebraicGeometry.isClosedImmersion_standardSymplecticChainTotalHom`).

The lists of Kisin and Pappas are the segments of the periodic chain that are symmetric for the
duality. Number the lattices of the periodic chain by the integers, starting with `Λ_{a 0}`. For a
strictly increasing self-dual chain, the dual of the `i`th lattice is the `(-i)`th one if `a 0 = 0`,
and the `(-i-1)`st one otherwise. With `δ = 0` in the first case and `δ = 1` in the second, the
lattices numbered `-k-δ, …, k` form a segment of `2k + 1 + δ` terms on which the duality is the
order reversal `Fin.rev` (`TauCeti.AlgebraicGeometry.apply_standardChainSegment_rev`). It contains
every lattice up to periodicity as soon as `r ≤ 2k + 1 + δ`.

## Main definitions

* `TauCeti.AlgebraicGeometry.standardSymplecticChainTotalHom`: the morphism from the symplectic
  incidence scheme to the Lagrangian Grassmannian of the total lattice.
* `TauCeti.AlgebraicGeometry.standardChainSegment`: the symmetric segments of a periodic chain.

## Main results

* `TauCeti.AlgebraicGeometry.isAlt_twistedPi_JAntidiag`: the total form is alternating.
* `TauCeti.AlgebraicGeometry.isClosedImmersion_standardSymplecticChainTotalHom`: the morphism to the
  Lagrangian Grassmannian of the total lattice is a closed immersion.
* `TauCeti.AlgebraicGeometry.piBaseChange_standardSymplecticChain_eq_orthogonal`: the direct sum of
  the summands is its own orthogonal for the total form.
* `TauCeti.AlgebraicGeometry.ker_standardSymplecticChainTotalHom_subschemeι`: the image in the
  Grassmannian of the total lattice.
* `TauCeti.AlgebraicGeometry.isClosedImmersion_standardSymplecticChainTotalHom_segment`: the case of
  the symmetric segments.

## References

* M. Kisin and G. Pappas, *Integral models of Shimura varieties with parahoric level structure*,
  Publ. Math. IHÉS 128 (2018), §2.3.15.
* U. Görtz, *On the flatness of local models for the symplectic group*, Adv. Math. 176 (2003), §2,
  for the standard self-dual lattice chains.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry Matrix Module.Grassmannian TensorProduct
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {m n r : ℕ} {a : Fin r → Fin (m + m)} {e : Fin n → Fin r}
  {σ : Fin n → Fin n}

/-! ### The total form -/

variable (R m) in
/-- The total form `∑ i, Q (x i) (y (σ i))` of an involution `σ` is alternating. -/
theorem isAlt_twistedPi_JAntidiag (hσ : σ.Involutive) :
    (LinearMap.BilinForm.twistedPi (fun _ ↦ toBilin' (JAntidiag m R)) σ).IsAlt :=
  LinearMap.BilinForm.isAlt_twistedPi hσ (fun _ ↦ isAlt_toBilin'_JAntidiag R) fun _ ↦ rfl

/-! ### The embedding in the Lagrangian Grassmannian -/

variable (R) in
/-- If `σ` is the duality of the list `e`, the lattices `e i` and `e (σ i)` satisfy an annihilator
condition of the chain. -/
private theorem range_subset_range_pairing (hσ : ∀ i, a (e (σ i)) = -a (e i)) :
    Set.range (fun i ↦ (e i, e (σ i), toBilin' (JAntidiag m R))) ⊆
      Set.range fun p : {p : Fin r × Fin r // a p.2 = -a p.1} ↦
        (p.val.1, p.val.2, toBilin' (JAntidiag m R)) := by
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨(e i, e (σ i)), hσ i⟩, rfl⟩

variable (R) in
/-- If moreover the list `e` contains every lattice of the chain and the chain has no repetitions,
every annihilator condition is of this form. -/
private theorem range_pairing_subset_range (ha : Function.Injective a)
    (he : Function.Surjective e) (hσ : ∀ i, a (e (σ i)) = -a (e i)) :
    Set.range (fun p : {p : Fin r × Fin r // a p.2 = -a p.1} ↦
        (p.val.1, p.val.2, toBilin' (JAntidiag m R))) ⊆
      Set.range fun i ↦ (e i, e (σ i), toBilin' (JAntidiag m R)) := by
  rintro _ ⟨⟨⟨j, j'⟩, hj⟩, rfl⟩
  obtain ⟨i, rfl⟩ := he j
  obtain rfl : e (σ i) = j' := ha ((hσ i).trans hj.symm)
  exact ⟨i, rfl⟩

variable (R) (π : R) (hσ : ∀ i, a (e (σ i)) = -a (e i))

/-- **The total-lattice morphism of a standard symplectic lattice chain**, for a list `e` of its
lattices on which the duality is `σ`. It sends a family of summands `F_j` to the direct sum of the
`F_{e i}`, a point of the isotropic Grassmannian of quotient rank `n m` of the total form
`∑ i, Q (x i) (y (σ i))` on the total lattice, whose rank is `2 n m`. -/
noncomputable def standardSymplecticChainTotalHom :
    (standardSymplecticChainScheme R π m a).left ⟶
      (schemeIsotropicLocus (∑ _ : Fin n, m)
        (LinearMap.BilinForm.twistedPi (fun _ ↦ toBilin' (JAntidiag m R)) σ)).subscheme :=
  pairingSchemeTotalHom (fun _ ↦ m) (finRotate r) id (standardChainTransition R π a)
    (range_subset_range_pairing R hσ)

/-- The total-lattice morphism of the symplectic chain is the restriction of the total-lattice
morphism of the lattice chain. -/
@[reassoc (attr := simp)]
theorem standardSymplecticChainTotalHom_subschemeι :
    standardSymplecticChainTotalHom R π hσ ≫ (schemeIsotropicLocus (∑ _ : Fin n, m)
        (LinearMap.BilinForm.twistedPi (fun _ ↦ toBilin' (JAntidiag m R)) σ)).subschemeι =
      (pairingSchemeι R (Fin (m + m) → R) (fun _ ↦ m) (finRotate r) id
        (standardChainTransition R π a) _ _ _).left ≫
        transitionSchemeTotalHom R (Fin (m + m) → R) (fun _ ↦ m) (finRotate r) id
          (standardChainTransition R π a) e :=
  pairingSchemeTotalHom_subschemeι _

/-- **The total-lattice morphism on points.** The point `g` of the symplectic incidence scheme is
sent to the direct sum of the summands `F_{e i}` of the family classified by `g`. -/
theorem comp_standardSymplecticChainTotalHom_subschemeι {A : Type u} [CommRing A] [Algebra R A]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      standardSymplecticChainScheme R π m a) :
    g.left ≫ standardSymplecticChainTotalHom R π hσ ≫
        (schemeIsotropicLocus (∑ _ : Fin n, m)
          (LinearMap.BilinForm.twistedPi (fun _ ↦ toBilin' (JAntidiag m R)) σ)).subschemeι =
      toSchemeHom (piBaseChange (k := fun _ : Fin n ↦ m)
        fun i ↦ (pairingSchemeHomEquiv g).val (e i)) :=
  comp_pairingSchemeTotalHom_subschemeι _ g

/-- **The Lagrangian total-lattice embedding.** The symplectic incidence scheme of a standard
lattice chain is a closed subscheme of the Lagrangian Grassmannian of the total lattice of a list of
its lattices that is stable under duality and contains every lattice of the chain. The total form is
alternating and perfect if `σ` is an involution. -/
theorem isClosedImmersion_standardSymplecticChainTotalHom (he : Function.Surjective e) :
    IsClosedImmersion (standardSymplecticChainTotalHom R π hσ) :=
  isClosedImmersion_pairingSchemeTotalHom _ he

/-- **The image of the Lagrangian total-lattice embedding** in the Grassmannian of the total lattice
is the intersection of the isotropic Grassmannian of the total form and the total transition locus
of the chain. -/
theorem ker_standardSymplecticChainTotalHom_subschemeι (ha : Function.Injective a)
    (he : Function.Surjective e) :
    (standardSymplecticChainTotalHom R π hσ ≫ (schemeIsotropicLocus (∑ _ : Fin n, m)
        (LinearMap.BilinForm.twistedPi (fun _ ↦ toBilin' (JAntidiag m R)) σ)).subschemeι).ker =
      schemeIsotropicLocus (∑ _ : Fin n, m)
          (LinearMap.BilinForm.twistedPi (fun _ ↦ toBilin' (JAntidiag m R)) σ) ⊔
        transitionSchemeTotalLocus R (Fin (m + m) → R) (fun _ ↦ m) (finRotate r) id
          (standardChainTransition R π a) e :=
  ker_pairingSchemeTotalHom_subschemeι _ (range_pairing_subset_range R ha he hσ) he

variable {R π}

include hσ in
/-- **The total summand is Lagrangian.** For a list `e` of lattices of the chain on which the
duality is a permutation `σ`, the direct sum of the summands `F_{e i}` of a point of the symplectic
incidence scheme is its own orthogonal for the total form `∑ i, Q (x i) (y (σ i))`. -/
theorem piBaseChange_standardSymplecticChain_eq_orthogonal (hinj : Function.Injective σ)
    {A : Type u} [CommRing A] [Algebra R A]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
      standardSymplecticChainScheme R π m a) :
    (piBaseChange (k := fun _ : Fin n ↦ m)
        fun i ↦ (pairingSchemeHomEquiv g).val (e i)).toSubmodule =
      ((LinearMap.BilinForm.twistedPi (fun _ ↦ toBilin' (JAntidiag m R)) σ).baseChange A).orthogonal
        (piBaseChange (k := fun _ : Fin n ↦ m)
          fun i ↦ (pairingSchemeHomEquiv g).val (e i)).toSubmodule := by
  have : (LinearMap.BilinForm.twistedPi (fun _ ↦ toBilin' (JAntidiag m R)) σ).IsPerfPair :=
    LinearMap.BilinForm.isPerfPair_twistedPi _
      (Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj))
  -- the base change of the total lattice is free of rank `n (m + m)`
  have hrank (p : PrimeSpectrum A) :
      Module.rankAtStalk (R := A) (A ⊗[R] (Fin n → Fin (m + m) → R)) p =
        ∑ _ : Fin n, m + ∑ _ : Fin n, m := by
    have := p.nontrivial
    have := (algebraMap R A).domain_nontrivial
    rw [Module.rankAtStalk_baseChange, Module.rankAtStalk_eq_finrank_of_free]
    simp [Module.finrank_pi_fintype, mul_add]
  refine (le_orthogonal_iff_eq hrank _ _).1 ((isotropicLocus_eq_bot_iff _ _).1 ?_)
  rw [isotropicLocus_piBaseChange_twistedPi, iSup_eq_bot]
  exact fun i ↦ (pairingLocus_eq_bot_iff _ _ _).2
    ((pairingSchemeHomEquiv g).property.2 ⟨(e i, e (σ i)), hσ i⟩)

/-! ### The symmetric segments of a self-dual chain -/

variable [NeZero r]

variable (r) in
/-- The **symmetric segment** of a chain of period `r`: the lattices numbered `-k-δ, …, k` of the
periodic chain, as a list of `2k + 1 + δ` indices modulo `r`. -/
def standardChainSegment (k δ : ℕ) (i : Fin (2 * k + 1 + δ)) : Fin r :=
  Fin.ofNat r i - Fin.ofNat r (k + δ)

private theorem ofNat_add_ofNat (x y : ℕ) : Fin.ofNat r x + Fin.ofNat r y = Fin.ofNat r (x + y) :=
  Fin.ext (by simp [Fin.val_add])

/-- Reversing a symmetric segment is the reflection `j ↦ -j - δ` of the periodic chain. -/
theorem standardChainSegment_rev (k δ : ℕ) (i : Fin (2 * k + 1 + δ)) :
    standardChainSegment r k δ i.rev = -standardChainSegment r k δ i - Fin.ofNat r δ := by
  have h : Fin.ofNat r i.rev + Fin.ofNat r i = Fin.ofNat r k + Fin.ofNat r δ + Fin.ofNat r k := by
    simp only [ofNat_add_ofNat, Fin.val_rev]
    congr 1
    omega
  rw [standardChainSegment, standardChainSegment, eq_sub_of_add_eq h, ← ofNat_add_ofNat]
  abel

/-- A symmetric segment with at least `r` terms contains every lattice up to periodicity. -/
theorem standardChainSegment_surjective {k δ : ℕ} (h : r ≤ 2 * k + 1 + δ) :
    Function.Surjective (standardChainSegment r k δ) := fun j ↦
  ⟨⟨(j + Fin.ofNat r (k + δ)).val, (Fin.is_lt _).trans_le h⟩, by
    simp [standardChainSegment]⟩

private theorem neg_sub_ofNat_one (j : Fin r) : -j - Fin.ofNat r 1 = j.rev := by
  have h : Fin.ofNat r j.rev + (Fin.ofNat r j + Fin.ofNat r 1) = 0 := by
    rw [ofNat_add_ofNat, ofNat_add_ofNat, Fin.val_rev,
      show r - (j.val + 1) + (j.val + 1) = r by omega]
    exact Fin.ext (by simp)
  rw [Fin.ofNat_val_eq_self, Fin.ofNat_val_eq_self] at h
  rw [eq_neg_of_add_eq_zero_left h]
  abel

/-- Negation in `Fin h` reverses the order of the nonzero elements. -/
private theorem neg_lt_neg_of_val_ne_zero {h : ℕ} {x y : Fin h} (hx : x.val ≠ 0) (hxy : x < y) :
    -y < -x := by
  have := y.neZero
  simp only [Fin.lt_def, Fin.val_neg, Fin.ext_iff, Fin.val_zero] at *
  split_ifs <;> omega

variable {h : ℕ} {b : Fin r → Fin h}

/-- For a strictly increasing `b`, the map `j ↦ -b (-j - δ)` is strictly increasing, where `δ = 0`
if `b 0 = 0` and `δ = 1` otherwise. -/
private theorem strictMono_neg_apply_neg_sub (hb : StrictMono b) : StrictMono fun j ↦
    -b (-j - Fin.ofNat r (if (b 0).val = 0 then 0 else 1)) := by
  intro j j' hj
  have : NeZero h := (b 0).neZero
  by_cases h0 : (b 0).val = 0
  · have hpos {i : Fin r} (hi : i ≠ 0) : (b i).val ≠ 0 := by
      have := Fin.lt_def.1 (hb (Fin.pos_iff_ne_zero.2 hi))
      omega
    have hj' : -j' ≠ 0 := neg_ne_zero.2 (Fin.pos_iff_ne_zero.1 ((Fin.zero_le j).trans_lt hj))
    have hc : Fin.ofNat r 0 = 0 := Fin.ext (by simp)
    simp only [h0, ite_true, hc, sub_zero]
    by_cases hj0 : j = 0
    · have hb0 : b 0 = 0 := Fin.ext (by simpa using h0)
      rw [hj0, neg_zero, hb0, neg_zero, Fin.pos_iff_ne_zero, neg_ne_zero]
      exact fun h ↦ hpos hj' (by simp [h])
    · exact neg_lt_neg_of_val_ne_zero (hpos hj')
        (hb (neg_lt_neg_of_val_ne_zero (fun h ↦ hj0 (Fin.ext (by simpa using h))) hj))
  · simp only [h0, ite_false, neg_sub_ofNat_one]
    have := Fin.le_def.1 (hb.monotone (Fin.zero_le j'.rev))
    exact neg_lt_neg_of_val_ne_zero (by omega) (hb (Fin.rev_lt_rev.2 hj))

/-- **The duality of a self-dual standard chain.** If the lattice indices of a strictly increasing
chain `b` are stable under `j ↦ -j`, the dual of the `i`th lattice is the `(-i)`th one if `b 0 = 0`,
and the `(-i-1)`st one otherwise. -/
theorem standardChain_apply_neg_sub_eq_neg (hb : StrictMono b) (hdual : ∀ i, ∃ j, b j = -b i)
    (i : Fin r) : b (-i - Fin.ofNat r (if (b 0).val = 0 then 0 else 1)) = -b i := by
  have : NeZero h := (b 0).neZero
  -- `j ↦ -b (-j - c)` is another strictly increasing enumeration of the lattice indices
  have hf := strictMono_neg_apply_neg_sub hb
  set c := Fin.ofNat r (if (b 0).val = 0 then 0 else 1)
  have hrange : Set.range (fun j ↦ -b (-j - c)) = Set.range b := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun j ↦ hdual _)
      (Set.range_subset_iff.2 fun j ↦ ?_)
    obtain ⟨j', hj'⟩ := hdual j
    exact ⟨-j' - c, by simp [hj']⟩
  rw [← neg_eq_iff_eq_neg]
  exact congrFun ((hf.range_inj_of_wellFoundedLT hb).1 hrange) i

/-- **The duality on a symmetric segment is the order reversal.** For a strictly increasing
self-dual chain `b`, let `δ = 0` if `b 0 = 0` and `δ = 1` otherwise. In the segment of the lattices
numbered `-k-δ, …, k`, the dual of the `i`th term from the left is the `i`th term from the right. -/
theorem apply_standardChainSegment_rev (hb : StrictMono b) (hdual : ∀ i, ∃ j, b j = -b i)
    {k δ : ℕ} (hδ : δ = if (b 0).val = 0 then 0 else 1) (i : Fin (2 * k + 1 + δ)) :
    b (standardChainSegment r k δ i.rev) = -b (standardChainSegment r k δ i) := by
  subst hδ
  rw [standardChainSegment_rev, standardChain_apply_neg_sub_eq_neg hb hdual]

variable (R π) in
/-- **The Lagrangian total-lattice embedding of a symmetric segment.** Let `a` be a strictly
increasing self-dual standard chain of period `r`, and let `δ = 0` if `a 0 = 0` and `δ = 1`
otherwise. If `r ≤ 2k + 1 + δ`, the direct sum of the summands of the lattices numbered `-k-δ, …, k`
embeds the symplectic incidence scheme as a closed subscheme of the Lagrangian Grassmannian of the
form `∑ i, Q (x i) (y (rev i))` on the direct sum of these `2k + 1 + δ` lattices. -/
theorem isClosedImmersion_standardSymplecticChainTotalHom_segment (ha : StrictMono a)
    (hdual : ∀ i, ∃ j, a j = -a i) {k δ : ℕ} (hδ : δ = if (a 0).val = 0 then 0 else 1)
    (hk : r ≤ 2 * k + 1 + δ) :
    IsClosedImmersion (standardSymplecticChainTotalHom R π
      (apply_standardChainSegment_rev (k := k) ha hdual hδ)) :=
  isClosedImmersion_standardSymplecticChainTotalHom R π _ (standardChainSegment_surjective hk)

end TauCeti.AlgebraicGeometry
