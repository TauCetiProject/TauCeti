/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Algebra.Polynomial.Smeval.Minpoly
public import TauCeti.RingTheory.Idempotents.CompleteSystem

/-!
# The spectral resolution of an element of a power-associative algebra

Let `S` be a power-associative, possibly non-associative, algebra over a field `K`, and `x : S`
an element whose minimal polynomial `m` splits over `K` with simple roots. Then `x` is a
combination `x = ∑ μ, μ • p μ` of a complete system of idempotents indexed by the roots of `m`,
and this decomposition is unique.

The roots of `m` are the *eigenvalues* of `x` (`TauCeti.NatPowAssoc.eigenvalues`), and the
*spectral idempotent* of `x` at an eigenvalue `μ` is the value at `x` of the Lagrange basis
polynomial `∏_{ν ≠ μ} (X - ν) / (μ - ν)` on the eigenvalues
(`TauCeti.NatPowAssoc.spectralIdempotent`). Since `m = ∏ μ, (X - μ)`, two polynomials take the same
value at `x` exactly when they agree on the eigenvalues
(`TauCeti.NatPowAssoc.smevalRingHom_eq_smevalRingHom_iff`). This gives:

* `TauCeti.NatPowAssoc.isCompleteSystem_spectralIdempotent`: the spectral idempotents form a
  complete system;
* `TauCeti.NatPowAssoc.smevalRingHom_eq_sum`: `f(x) = ∑ μ, f(μ) • p μ` for every polynomial `f`;
* `TauCeti.NatPowAssoc.sum_smul_spectralIdempotent`: `∑ μ, μ • p μ = x`.

A unital multiplicative linear map `f`, such as a unital Jordan homomorphism, sends the spectral
idempotents of `x` to those of `f x` (`TauCeti.NatPowAssoc.map_spectralIdempotent`), and the
eigenvalues of `f x` are those of `x` whose spectral idempotents `f` does not kill
(`TauCeti.NatPowAssoc.mem_eigenvalues_map_iff`).

Conversely, for a complete system `e` and coefficients `c`, polynomials are evaluated at
`∑ i, c i • e i` coordinatewise (`TauCeti.IsCompleteSystem.smevalRingHom_sum_smul`), and:

* `TauCeti.IsCompleteSystem.minpoly_sum_smul`: the minimal polynomial of `∑ i, c i • e i` is
  the product of the `X - μ` over the distinct values `μ` of `c`, so it splits with simple roots;
* `TauCeti.IsCompleteSystem.eigenvalues_sum_smul`: its eigenvalues are the values of `c`;
* `TauCeti.IsCompleteSystem.spectralIdempotent_sum_smul_of_injective`: when the coefficients are
  distinct, its spectral idempotents are the members of `e`. Hence the decomposition of `x` above
  is unique.

The idempotents `p μ` lie in the span of the powers of `x`, which is an associative commutative
algebra (`TauCeti.NatPowAssoc.quotientAnnIdealEquivSpan`), but the statements are about the product
of `S` itself. The motivating case is a Euclidean Jordan algebra, with the powers of
`TauCeti.Jordan.natPowAssoc`: there the minimal polynomial of every element splits over `ℝ` with
simple roots, by `TauCeti.NatPowAssoc.splits_minpoly` and `TauCeti.NatPowAssoc.separable_minpoly`.

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Theorem III.1.1.
-/

public section

open Polynomial TauCeti.NatPowAssoc

namespace TauCeti

namespace IsCompleteSystem

section Semiring

variable {S ι K : Type*} [NonAssocSemiring S] [Pow S ℕ] [NatPowAssoc S] [Fintype ι] [Semiring K]
  [Module K S] [SMulCommClass K S S] [IsScalarTower K S S] {e : ι → S}

/-- The powers of a combination of a complete system are computed coordinatewise. -/
theorem sum_smul_npow (he : IsCompleteSystem e) (c : ι → K) (n : ℕ) :
    (∑ i, c i • e i) ^ n = ∑ i, c i ^ n • e i := by
  induction n with
  | zero => simp [he.complete]
  | succ n ih => simp only [npow_add, ih, npow_one, he.sum_smul_mul_sum_smul, pow_succ]

/-- A polynomial is evaluated at a combination of a complete system coordinatewise. -/
theorem smevalRingHom_sum_smul (he : IsCompleteSystem e) (c : ι → K) (f : K[X]) :
    smevalRingHom K (∑ i, c i • e i) f = ∑ i, f.eval (c i) • e i := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg, add_smul, Finset.sum_add_distrib]
  | monomial n a => simp [he.sum_smul_npow, Finset.smul_sum, smul_smul]

end Semiring

variable {S ι K : Type*} [NonAssocRing S] [Pow S ℕ] [NatPowAssoc S] [Fintype ι] [Field K]
  [Module K S] [SMulCommClass K S S] [IsScalarTower K S S] {e : ι → S}

/-- A polynomial vanishes at a combination of a complete system exactly when it vanishes at every
coefficient. -/
theorem smevalRingHom_sum_smul_eq_zero_iff (he : IsCompleteSystem e) (c : ι → K) {f : K[X]} :
    smevalRingHom K (∑ i, c i • e i) f = 0 ↔ ∀ i, f.eval (c i) = 0 := by
  rw [he.smevalRingHom_sum_smul]
  exact ⟨fun h => Fintype.linearIndependent_iff.mp he.linearIndependent _ h,
    fun h => by simp [h]⟩

variable [DecidableEq K]

/-- The minimal polynomial of a combination of a complete system is the product of the
`X - μ` over the distinct coefficients `μ`. -/
theorem minpoly_sum_smul (he : IsCompleteSystem e) (c : ι → K) :
    minpoly K (∑ i, c i • e i) = ∏ μ ∈ Finset.univ.image c, (X - C μ) := by
  refine (eq_minpoly_of_monic _ (monic_prod_of_monic _ _ fun μ _ => monic_X_sub_C μ) ?_).symm
  ext f
  rw [mem_annIdeal, he.smevalRingHom_sum_smul_eq_zero_iff, Ideal.mem_span_singleton]
  refine ⟨fun h => Finset.prod_dvd_of_coprime
    ((pairwise_coprime_X_sub_C Function.injective_id).set_pairwise _) fun μ hμ => ?_,
    fun h i => eval_eq_zero_of_dvd_of_eval_eq_zero h ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hμ
    exact dvd_iff_isRoot.mpr (h i)
  · rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem c (Finset.mem_univ i)) (by simp)

end IsCompleteSystem

/-- The Lagrange basis polynomial of a node takes the value `1` there: `Lagrange.eval_basis_self`
for the identity node map, stated at `μ` rather than `id μ` so that it rewrites. -/
private theorem eval_basis_id_self {K : Type*} [Field K] [DecidableEq K] {s : Finset K} {μ : K}
    (hμ : μ ∈ s) : (Lagrange.basis s id μ).eval μ = 1 :=
  Lagrange.eval_basis_self (Set.injOn_id _) hμ

/-- The Lagrange basis polynomial of a node vanishes at the other nodes: `Lagrange.eval_basis_of_ne`
for the identity node map, stated at `ν` rather than `id ν` so that it rewrites. -/
private theorem eval_basis_id_of_ne {K : Type*} [Field K] [DecidableEq K] {s : Finset K}
    {μ ν : K} (h : μ ≠ ν) (hν : ν ∈ s) : (Lagrange.basis s id μ).eval ν = 0 :=
  Lagrange.eval_basis_of_ne (v := id) h hν

namespace NatPowAssoc

variable {S K : Type*} [NonAssocRing S] [Pow S ℕ] [NatPowAssoc S] [Field K] [DecidableEq K]
  [Module K S] [SMulCommClass K S S] [IsScalarTower K S S] (x : S)

variable (K) in
/-- The eigenvalues of `x`: the distinct roots in `K` of its minimal polynomial. -/
noncomputable def eigenvalues : Finset K :=
  (minpoly K x).roots.toFinset

/-- The eigenvalues of `x` are the roots of a nonzero minimal polynomial. -/
theorem mem_eigenvalues {μ : K} :
    μ ∈ eigenvalues K x ↔ minpoly K x ≠ 0 ∧ (minpoly K x).IsRoot μ := by
  rw [eigenvalues, Multiset.mem_toFinset, mem_roots']

variable (K) in
/-- The spectral idempotent of `x` at `μ`: the value at `x` of the Lagrange basis polynomial
`∏_{ν ≠ μ} (X - ν) / (μ - ν)`, the product over the eigenvalues `ν` of `x` other than `μ`. When
the minimal polynomial of `x` splits with simple roots, the spectral idempotents at the eigenvalues
form a complete system (`TauCeti.NatPowAssoc.isCompleteSystem_spectralIdempotent`),
`x = ∑ μ, μ • spectralIdempotent K x μ`, and the spectral idempotent vanishes exactly at the scalars
that are not eigenvalues (`TauCeti.NatPowAssoc.spectralIdempotent_eq_zero_iff`). -/
noncomputable def spectralIdempotent (μ : K) : S :=
  smevalRingHom K x (Lagrange.basis (eigenvalues K x) id μ)

/-- The spectral idempotent of `x` at `μ` is the value at `x` of a Lagrange basis polynomial. -/
theorem spectralIdempotent_def (μ : K) :
    spectralIdempotent K x μ = smevalRingHom K x (Lagrange.basis (eigenvalues K x) id μ) :=
  (rfl)

variable {x}

/-- A minimal polynomial that splits with simple roots is the product of the `X - μ` over the
eigenvalues `μ`. -/
theorem minpoly_eq_prod_eigenvalues (hs : (minpoly K x).Splits) (hsep : (minpoly K x).Separable) :
    minpoly K x = ∏ μ ∈ eigenvalues K x, (X - C μ) := by
  rw [eigenvalues, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (nodup_roots hsep)]
  exact hs.eq_prod_roots_of_monic (monic_minpoly_of_ne_zero x hsep.ne_zero)

/-- When the minimal polynomial of `x` splits with simple roots, it divides exactly the
polynomials vanishing at every eigenvalue of `x`. -/
theorem minpoly_dvd_iff_forall_eval_eq_zero (hs : (minpoly K x).Splits)
    (hsep : (minpoly K x).Separable) {f : K[X]} :
    minpoly K x ∣ f ↔ ∀ μ ∈ eigenvalues K x, f.eval μ = 0 := by
  refine ⟨fun h μ hμ => eval_eq_zero_of_dvd_of_eval_eq_zero h ((mem_eigenvalues x).mp hμ).2,
    fun h => ?_⟩
  rw [minpoly_eq_prod_eigenvalues hs hsep]
  exact Finset.prod_dvd_of_coprime
    ((pairwise_coprime_X_sub_C Function.injective_id).set_pairwise _)
    fun μ hμ => dvd_iff_isRoot.mpr (h μ hμ)

/-- When the minimal polynomial of `x` splits with simple roots, two polynomials take the same
value at `x` exactly when they agree on the eigenvalues of `x`. -/
theorem smevalRingHom_eq_smevalRingHom_iff (hs : (minpoly K x).Splits)
    (hsep : (minpoly K x).Separable) {f g : K[X]} :
    smevalRingHom K x f = smevalRingHom K x g ↔ ∀ μ ∈ eigenvalues K x, f.eval μ = g.eval μ := by
  rw [← sub_eq_zero, ← map_sub, ← minpoly_dvd_iff, minpoly_dvd_iff_forall_eval_eq_zero hs hsep]
  simp only [eval_sub, sub_eq_zero]

/-- **Polynomial functional calculus**: when the minimal polynomial of `x` splits with simple
roots, `f(x) = ∑ μ, f(μ) • p μ`, the sum over the eigenvalues `μ` of `x` with spectral idempotents
`p μ`. -/
theorem smevalRingHom_eq_sum (hs : (minpoly K x).Splits) (hsep : (minpoly K x).Separable)
    (f : K[X]) :
    smevalRingHom K x f = ∑ μ ∈ eigenvalues K x, f.eval μ • spectralIdempotent K x μ := by
  have h : ∑ μ ∈ eigenvalues K x, f.eval μ • spectralIdempotent K x μ =
      smevalRingHom K x (Lagrange.interpolate (eigenvalues K x) id fun μ => f.eval μ) := by
    simp [Lagrange.interpolate_apply, C_mul', spectralIdempotent_def]
  rw [h, smevalRingHom_eq_smevalRingHom_iff hs hsep]
  intro μ hμ
  rw [← id_eq μ, Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) hμ, id_eq]

/-- **The spectral theorem for one element**: when the minimal polynomial of `x` splits with
simple roots, the spectral idempotents of `x` at its eigenvalues form a complete system. -/
theorem isCompleteSystem_spectralIdempotent (hs : (minpoly K x).Splits)
    (hsep : (minpoly K x).Separable) :
    IsCompleteSystem fun μ : eigenvalues K x => spectralIdempotent K x μ where
  idem μ := by
    rw [IsIdempotentElem, spectralIdempotent_def, ← map_mul,
      smevalRingHom_eq_smevalRingHom_iff hs hsep]
    intro ν hν
    rw [eval_mul]
    by_cases h : (μ : K) = ν
    · rw [h, eval_basis_id_self hν, one_mul]
    · rw [eval_basis_id_of_ne h hν, zero_mul]
  ortho μ ν hμν := by
    dsimp only
    rw [spectralIdempotent_def, spectralIdempotent_def, ← map_mul,
      ← map_zero (smevalRingHom K x), smevalRingHom_eq_smevalRingHom_iff hs hsep]
    intro ρ hρ
    rw [eval_mul, eval_zero]
    by_cases h : (ν : K) = ρ
    · rw [eval_basis_id_of_ne (fun h' => hμν (Subtype.ext (h'.trans h.symm))) hρ, zero_mul]
    · rw [eval_basis_id_of_ne h hρ, mul_zero]
  complete := by
    rw [Finset.sum_coe_sort (eigenvalues K x) (spectralIdempotent K x)]
    simpa using (smevalRingHom_eq_sum hs hsep 1).symm
  ne_zero μ h := by
    rw [spectralIdempotent_def, ← map_zero (smevalRingHom K x),
      smevalRingHom_eq_smevalRingHom_iff hs hsep] at h
    have h1 := h μ μ.property
    rw [eval_basis_id_self μ.property, eval_zero] at h1
    exact one_ne_zero h1

/-- When the minimal polynomial of `x` splits with simple roots, the spectral idempotent of `x` at
`μ` vanishes exactly when `μ` is not an eigenvalue of `x`. -/
theorem spectralIdempotent_eq_zero_iff (hs : (minpoly K x).Splits)
    (hsep : (minpoly K x).Separable) {μ : K} :
    spectralIdempotent K x μ = 0 ↔ μ ∉ eigenvalues K x := by
  refine ⟨fun h hμ => (isCompleteSystem_spectralIdempotent hs hsep).ne_zero ⟨μ, hμ⟩ h,
    fun hμ => ?_⟩
  rw [spectralIdempotent_def, ← map_zero (smevalRingHom K x),
    smevalRingHom_eq_smevalRingHom_iff hs hsep]
  intro ν hν
  rw [eval_zero, eval_basis_id_of_ne (fun h : μ = ν => hμ (h ▸ hν)) hν]

/-- When the minimal polynomial of `x` splits with simple roots, `x` is the combination of its
spectral idempotents with its eigenvalues as coefficients. -/
theorem sum_smul_spectralIdempotent (hs : (minpoly K x).Splits)
    (hsep : (minpoly K x).Separable) :
    ∑ μ ∈ eigenvalues K x, μ • spectralIdempotent K x μ = x := by
  simpa using (smevalRingHom_eq_sum hs hsep X).symm

section Map

variable {S' F : Type*} [NonAssocRing S'] [Pow S' ℕ] [NatPowAssoc S'] [Module K S']
  [SMulCommClass K S' S'] [IsScalarTower K S' S'] [FunLike F S S'] [RingHomClass F S S']
  [MulActionHomClass F K S S'] (f : F)

/-- The eigenvalues of the image of `x` under a unital multiplicative `K`-linear map are
eigenvalues of `x`. -/
theorem eigenvalues_map_subset (h : minpoly K x ≠ 0) : eigenvalues K (f x) ⊆ eigenvalues K x :=
  fun _ hμ => (mem_eigenvalues x).mpr ⟨h, eval_eq_zero_of_dvd_of_eval_eq_zero
    (minpoly_map_dvd x f) ((mem_eigenvalues (f x)).mp hμ).2⟩

/-- A unital multiplicative `K`-linear map sends the spectral idempotents of `x` to those of its
image, at the eigenvalues of the image. -/
theorem map_spectralIdempotent (hs : (minpoly K x).Splits) (hsep : (minpoly K x).Separable)
    {μ : K} (hμ : μ ∈ eigenvalues K (f x)) :
    f (spectralIdempotent K x μ) = spectralIdempotent K (f x) μ := by
  have hts := eigenvalues_map_subset f hsep.ne_zero
  rw [spectralIdempotent_def, map_smevalRingHom, spectralIdempotent_def,
    smevalRingHom_eq_smevalRingHom_iff (hs.of_dvd hsep.ne_zero (minpoly_map_dvd x f))
      (hsep.of_dvd (minpoly_map_dvd x f))]
  intro ν hν
  by_cases h : μ = ν
  · rw [← h, eval_basis_id_self (hts hμ), eval_basis_id_self hμ]
  · rw [eval_basis_id_of_ne h (hts hν), eval_basis_id_of_ne h hν]

/-- The eigenvalues of the image of `x` under a unital multiplicative `K`-linear map are the
eigenvalues of `x` whose spectral idempotents have nonzero image: the map sends the spectral
resolution of `x` to that of its image, dropping the idempotents it kills. -/
theorem mem_eigenvalues_map_iff (hs : (minpoly K x).Splits) (hsep : (minpoly K x).Separable)
    {μ : K} : μ ∈ eigenvalues K (f x) ↔ f (spectralIdempotent K x μ) ≠ 0 := by
  have hs' := hs.of_dvd hsep.ne_zero (minpoly_map_dvd x f)
  have hsep' := hsep.of_dvd (minpoly_map_dvd x f)
  have hts := eigenvalues_map_subset f hsep.ne_zero
  refine ⟨fun hμ => ?_, fun hne => by_contra fun hμ => hne ?_⟩
  · rw [map_spectralIdempotent f hs hsep hμ]
    exact (isCompleteSystem_spectralIdempotent hs' hsep').ne_zero ⟨μ, hμ⟩
  · rw [spectralIdempotent_def, map_smevalRingHom, ← map_zero (smevalRingHom K (f x)),
      smevalRingHom_eq_smevalRingHom_iff hs' hsep']
    intro ν hν
    rw [eval_zero, eval_basis_id_of_ne (fun h : μ = ν => hμ (h ▸ hν)) (hts hν)]

end Map

end NatPowAssoc

namespace IsCompleteSystem

variable {S ι K : Type*} [NonAssocRing S] [Pow S ℕ] [NatPowAssoc S] [Fintype ι] [Field K]
  [DecidableEq K] [Module K S] [SMulCommClass K S S] [IsScalarTower K S S] {e : ι → S}

/-- The eigenvalues of a combination of a complete system are its coefficients. -/
theorem eigenvalues_sum_smul (he : IsCompleteSystem e) (c : ι → K) :
    eigenvalues K (∑ i, c i • e i) = Finset.univ.image c := by
  rw [eigenvalues, he.minpoly_sum_smul, roots_prod_X_sub_C, Finset.val_toFinset]

/-- The spectral idempotent of a combination of a complete system at one of its coefficients is
the sum of the members carrying that coefficient. -/
theorem spectralIdempotent_sum_smul (he : IsCompleteSystem e) (c : ι → K) (i : ι) :
    spectralIdempotent K (∑ j, c j • e j) (c i) = ∑ j with c j = c i, e j := by
  rw [spectralIdempotent_def, he.smevalRingHom_sum_smul, he.eigenvalues_sum_smul,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := Finset.mem_image_of_mem c (Finset.mem_univ j)
  split_ifs with h
  · rw [← h, eval_basis_id_self hj, one_smul]
  · rw [eval_basis_id_of_ne (Ne.symm h) hj, zero_smul]

/-- When the coefficients are distinct, the spectral idempotents of a combination of a complete
system are its members: the decomposition of an element as such a combination is unique. -/
theorem spectralIdempotent_sum_smul_of_injective (he : IsCompleteSystem e) {c : ι → K}
    (hc : Function.Injective c) (i : ι) : spectralIdempotent K (∑ j, c j • e j) (c i) = e i := by
  rw [he.spectralIdempotent_sum_smul, Finset.sum_filter,
    Finset.sum_eq_single i (fun j _ hj => ite_eq_right (hc.ne hj)) (by simp), ite_eq_left rfl]

end IsCompleteSystem

end TauCeti
