/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.ProjectiveImage
public import TauCeti.NumberTheory.GaloisRepresentation.GoodDihedral.Basic
public import TauCeti.RepresentationTheory.Irreducible.ConjugatePow
public import TauCeti.RepresentationTheory.Irreducible.Spanning
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.OrderOf

/-!
# The image of a representation at a good-dihedral prime

Let `q` be a good-dihedral prime for `ρ : G →* GL₂(K)`, so that on the inertia group `I_q` the
representation is conjugate to `diag(ψ, ψ^q)` for a character `ψ` of order `t^a`, where `a > 0`
and `t > max(Q(N/q²), 5, p)` is a prime dividing `q + 1`. Since `t` divides neither `q` nor
`q - 1`, this local datum already forces the image of `ρ` to be large, in two ways.

* For `x` in inertia, the class of `ρ(x)` in `PGL₂(K)` has the order of the eigenvalue ratio
  `ψ(x)^(q-1)`, and since `ψ^(q-1) ≠ 1` some such ratio has order a positive power of `t`. So the
  projective image of inertia, hence that of `ρ`, contains an element whose order is divisible
  by `t`. In particular the projective image is none of the exceptional groups `A₄`, `S₄` and
  `A₅` of Dickson's classification, whose orders `12`, `24` and `60` have no prime factor
  above `5`.
* A Frobenius element `φ` at `q` normalises inertia and acts on its tame quotient by `x ↦ x^q`,
  so `ρ(φ x φ⁻¹) = ρ(x)^q` on inertia. For `x` with `ψ(x)^q ≠ ψ(x)`, the eigenvalue `ψ(x)` of
  `ρ(x)` and its `q`-th power are the two distinct eigenvalues of `ρ(x)`, so by the criterion
  `MonoidHom.span_range_eq_top_of_map_conj_eq_pow` the values of `ρ` on any subgroup containing
  inertia and `φ`, such as the decomposition group `D_q`, span `M₂(K)`. Hence `ρ|_{D_q}`, and so
  `ρ`, is absolutely irreducible.

These are the first steps of Khare and Wintenberger's proof (Lemma 6.3(i)) that a locally
good-dihedral residual representation has non-solvable image with projective image other than
`A₅`. The rest of that proof, which uses Dickson's classification of finite subgroups of `PGL₂`
over an algebraic closure of `𝔽_p` and the arithmetic of the quadratic fields unramified outside
the ramification of `ρ`, is not done here.

## Main statements

* `MonoidHom.IsGoodDihedralAt.exists_orderOf_mk_eq_pow`: some element of inertia has image in
  `PGL₂(K)` of order a positive power of the prime `t > max(Q(N/q²), 5, p)`.
* `MonoidHom.IsGoodDihedralAt.not_nonempty_mulEquiv_projectiveImage`: the projective image is
  not isomorphic to a group whose order has all its prime factors at most `max(Q(N/q²), 5, p)`.
* `MonoidHom.IsGoodDihedralAt.not_nonempty_mulEquiv_alternatingGroup_four`,
  `MonoidHom.IsGoodDihedralAt.not_nonempty_mulEquiv_perm_four`,
  `MonoidHom.IsGoodDihedralAt.not_nonempty_mulEquiv_alternatingGroup_five`: the projective image
  is not `A₄`, `S₄` or `A₅`.
* `MonoidHom.IsGoodDihedralAt.span_range_comp_subtype_eq_top`: given an element `φ` acting on
  inertia by the `q`-th power, the values of `ρ` on any subgroup containing inertia and `φ` span
  `M₂(K)`.
* `MonoidHom.IsGoodDihedralAt.isIrreducible_ofGL_map_comp_subtype`,
  `MonoidHom.IsGoodDihedralAt.isIrreducible_ofGL_map`: under the same hypothesis, the restriction
  of `ρ` to such a subgroup, and `ρ` itself, stay irreducible after every extension of scalars.

## References

* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (I)*, Invent. Math. 178
  (2009), Definition 2.1 and the proof of Lemma 6.3(i).
-/

public section

open Matrix Polynomial

namespace MonoidHom.IsGoodDihedralAt

variable {G K : Type*} [Group G] {I : ℕ → Type*} [∀ q, Group (I q)] {ι : ∀ q, I q →* G}
  {p N q : ℕ}

/-- An element of order `t ^ a`, with `a > 0` and `t > 2` a prime dividing `q + 1` for a prime
`q`, has order not dividing `q (q - 1)`: `t` divides neither `q` nor `q - 1`. -/
private theorem not_orderOf_dvd_mul_sub_one {M : Type*} [Monoid M] {ψ : M} {t a : ℕ}
    (hq : q.Prime) (ht : t.Prime) (htq : t ∣ q + 1) (h2 : 2 < t) (ha : 0 < a)
    (hψ : orderOf ψ = t ^ a) : ¬ orderOf ψ ∣ q * (q - 1) := by
  intro hdvd
  rcases ht.dvd_mul.1 ((dvd_pow_self t ha.ne').trans (hψ ▸ hdvd)) with h | h
  · -- `t ∣ q` and `t ∣ q + 1` give `t ∣ 1`.
    exact ht.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h).1 htq))
  · -- `t ∣ q - 1` and `t ∣ q + 1` give `t ∣ 2`.
    have h2' := Nat.dvd_sub htq h
    rw [show q + 1 - (q - 1) = 2 by have := hq.one_le; omega] at h2'
    have := Nat.le_of_dvd two_pos h2'
    omega

/-- **The projective image of inertia at a good-dihedral prime has an element of large order.**
If `q` is good-dihedral for `ρ`, then for the prime `t > max(Q(N/q²), 5, p)` of the definition,
some element `x` of the inertia group at `q` has `ρ(ι_q x)` of order `t ^ j`, with `j > 0`, in
`PGL₂(K)`. -/
theorem exists_orderOf_mk_eq_pow [CommRing K] {ρ : G →* GL (Fin 2) K}
    (h : ρ.IsGoodDihedralAt ι p N q) :
    ∃ t : ℕ, t.Prime ∧ max (max (N / q ^ 2).maxPrimeFac 5) p < t ∧
      ∃ x, ∃ j, 0 < j ∧ orderOf (Matrix.ProjGenLinGroup.mk (ρ (ι q x))) = t ^ j := by
  obtain ⟨t, a, ψ, ht, htq, hlt, ha, hψ, B, hB⟩ := h.inertia
  refine ⟨t, ht, hlt, ?_⟩
  have h5 : 5 < t := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hlt
  -- Some value `ψ x ^ (q - 1)` is nontrivial, since `ψ ^ (q - 1) ≠ 1`.
  obtain ⟨x, hx⟩ : ∃ x, ψ x ^ (q - 1) ≠ 1 := by
    by_contra! hall
    refine not_orderOf_dvd_mul_sub_one h.prime ht htq (by omega) ha hψ
      ((orderOf_dvd_of_pow_eq_one ?_).trans (dvd_mul_left _ _))
    ext1 x
    simp [hall x]
  -- The class of `ρ(ι_q x)` in `PGL₂(K)` has the order of the eigenvalue ratio `ψ x ^ (q - 1)`.
  have hord : orderOf (Matrix.ProjGenLinGroup.mk (ρ (ι q x))) = orderOf (ψ x ^ (q - 1)) := by
    rw [Matrix.ProjGenLinGroup.orderOf_mk_of_conj_eq_diagonal (a := ψ x) (b := ψ x ^ q)
      (by rw [hB, Units.val_pow_eq_pow_val]), pow_sub _ h.prime.one_le, pow_one]
  -- Its order is a nontrivial divisor of `t ^ a`, the order of `ψ`.
  have hdvd : orderOf (ψ x ^ (q - 1)) ∣ t ^ a := by
    refine (orderOf_pow_dvd _).trans (orderOf_dvd_of_pow_eq_one ?_)
    rw [← hψ, ← MonoidHom.pow_apply, pow_orderOf_eq_one, MonoidHom.one_apply]
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow ht).1 hdvd
  refine ⟨x, j, Nat.pos_of_ne_zero fun hj0 ↦ hx ?_, hord.trans hj⟩
  exact orderOf_eq_one_iff.1 (by rw [hj, hj0, pow_zero])

/-- **The projective image at a good-dihedral prime is not small.** If `q` is good-dihedral for
`ρ`, the projective image of `ρ` is not isomorphic to any group whose order has all its prime
factors at most `max(Q(N/q²), 5, p)`: it contains an element whose order is divisible by the
prime `t` of the definition. -/
theorem not_nonempty_mulEquiv_projectiveImage [CommRing K] {ρ : G →* GL (Fin 2) K}
    (h : ρ.IsGoodDihedralAt ι p N q) {H : Type*} [Group H]
    (hH : ∀ r : ℕ, r.Prime → r ∣ Nat.card H → r ≤ max (max (N / q ^ 2).maxPrimeFac 5) p) :
    ¬ Nonempty (ρ.projectiveImage ≃* H) := by
  rintro ⟨e⟩
  obtain ⟨t, ht, hlt, x, j, hj, hx⟩ := h.exists_orderOf_mk_eq_pow
  have hdvd : t ∣ Nat.card H := by
    refine (dvd_pow_self t hj.ne').trans (hx ▸ ?_)
    rw [← Subgroup.orderOf_mk _ (ρ.mk_mem_projectiveImage (ι q x)), ← e.orderOf_eq]
    exact orderOf_dvd_natCard _
  exact (hH t ht hdvd).not_gt hlt

/-- Every prime factor of a divisor of `120 = 2³ · 3 · 5` is at most `5`. -/
private theorem le_five_of_dvd_of_dvd_one_hundred_twenty {r n : ℕ} (hr : r.Prime) (hrn : r ∣ n)
    (hn : n ∣ 120) : r ≤ 5 := by
  have h120 : r ∣ 2 ^ 3 * 3 * 5 := hrn.trans hn
  rcases hr.dvd_mul.1 h120 with h | h
  · rcases hr.dvd_mul.1 h with h | h
    · exact (Nat.le_of_dvd two_pos (hr.dvd_of_dvd_pow h)).trans (by norm_num)
    · exact (Nat.le_of_dvd three_pos h).trans (by norm_num)
  · exact Nat.le_of_dvd (by norm_num) h

/-- The projective image at a good-dihedral prime is not isomorphic to a group whose order
divides `120`. -/
private theorem not_nonempty_mulEquiv_of_natCard_dvd [CommRing K] {ρ : G →* GL (Fin 2) K}
    (h : ρ.IsGoodDihedralAt ι p N q) {H : Type*} [Group H] (hH : Nat.card H ∣ 120) :
    ¬ Nonempty (ρ.projectiveImage ≃* H) :=
  h.not_nonempty_mulEquiv_projectiveImage fun _ hr hrH ↦
    (le_five_of_dvd_of_dvd_one_hundred_twenty hr hrH hH).trans
      ((le_max_right _ _).trans (le_max_left _ _))

/-- At a good-dihedral prime, the projective image is not the tetrahedral group `A₄`. -/
theorem not_nonempty_mulEquiv_alternatingGroup_four [CommRing K] {ρ : G →* GL (Fin 2) K}
    (h : ρ.IsGoodDihedralAt ι p N q) :
    ¬ Nonempty (ρ.projectiveImage ≃* alternatingGroup (Fin 4)) :=
  h.not_nonempty_mulEquiv_of_natCard_dvd (by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]
    decide)

/-- At a good-dihedral prime, the projective image is not the octahedral group `S₄`. -/
theorem not_nonempty_mulEquiv_perm_four [CommRing K] {ρ : G →* GL (Fin 2) K}
    (h : ρ.IsGoodDihedralAt ι p N q) :
    ¬ Nonempty (ρ.projectiveImage ≃* Equiv.Perm (Fin 4)) :=
  h.not_nonempty_mulEquiv_of_natCard_dvd (by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide)

/-- At a good-dihedral prime, the projective image is not the icosahedral group `A₅`. -/
theorem not_nonempty_mulEquiv_alternatingGroup_five [CommRing K] {ρ : G →* GL (Fin 2) K}
    (h : ρ.IsGoodDihedralAt ι p N q) :
    ¬ Nonempty (ρ.projectiveImage ≃* alternatingGroup (Fin 5)) :=
  h.not_nonempty_mulEquiv_of_natCard_dvd (by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]
    decide)

section Irreducible

variable [Field K] {ρ : G →* GL (Fin 2) K} {φ : G}

/-- **The image at a good-dihedral prime spans `M₂(K)`.** Let `q` be good-dihedral for `ρ` and let
`φ` act on the inertia group at `q` through the `q`-th power, `ρ(φ x φ⁻¹) = ρ(x)^q`, as a
Frobenius element at `q` acts on tame inertia. Then the values of `ρ` on any subgroup `H`
containing inertia and `φ`, such as the decomposition group at `q`, span `M₂(K)`. -/
theorem span_range_comp_subtype_eq_top (h : ρ.IsGoodDihedralAt ι p N q)
    (hφ : ∀ x, ρ (φ * ι q x * φ⁻¹) = ρ (ι q x) ^ q) {H : Subgroup G} (hι : ∀ x, ι q x ∈ H)
    (hφH : φ ∈ H) :
    Submodule.span K (Set.range fun g : H ↦ (ρ g : Matrix (Fin 2) (Fin 2) K)) = ⊤ := by
  obtain ⟨ψ, hψq, B, hB⟩ := h.exists_pow_ne_self
  -- Some `ψ x` differs from `ψ x ^ q`, since `ψ ^ q ≠ ψ`.
  obtain ⟨x, hx⟩ : ∃ x, ψ x ^ q ≠ ψ x := by
    contrapose! hψq
    ext1 x
    simp [hψq x]
  -- `ρ(ι_q x)` has the eigenvalue `ψ x`, whose `q`-th power is the other eigenvalue `ψ x ^ q`.
  refine MonoidHom.span_range_eq_top_of_map_conj_eq_pow
    (u := (Units.coeHom (Matrix (Fin 2) (Fin 2) K)).comp (ρ.comp H.subtype))
    (τ := ⟨ι q x, hι x⟩) (φ := ⟨φ, hφH⟩) (q := q) (μ := IsLocalRing.residue K (ψ x)) ?_ ?_ ?_
  · simp [hφ]
  · have hchar : (ρ (ι q x) : Matrix (Fin 2) (Fin 2) K).charpoly =
        (X - C (ψ x : K)) * (X - C ((ψ x : K) ^ q)) := by
      rw [← charpoly_units_conj' B, ← coe_units_inv, ← Units.val_mul, ← Units.val_mul, hB,
        charpoly_diagonal, Fin.prod_univ_two]
      simp
    simp [charpoly_map, hchar]
  · intro i j hij
    have hne : IsLocalRing.residue K (ψ x) ≠ IsLocalRing.residue K (ψ x) ^ q := by
      rw [← map_pow]
      exact (IsLocalRing.residue K).injective.ne (Units.val_injective.ne hx.symm)
    fin_cases i <;> fin_cases j <;> first | rfl | simp [hne, hne.symm] at hij

/-- **Irreducibility at a good-dihedral prime.** Let `q` be good-dihedral for `ρ` and let `φ` act
on the inertia group at `q` through the `q`-th power, `ρ(φ x φ⁻¹) = ρ(x)^q`. Then for every field
`k` with a ring homomorphism `f : K →+* k`, the restriction of `ρ` to any subgroup `H` containing
inertia and `φ`, such as the decomposition group at `q`, is irreducible after extending scalars
along `f`. Since this holds for every `f`, `ρ|_H` is absolutely irreducible; for `f` the identity
it is irreducible over `K`. -/
theorem isIrreducible_ofGL_map_comp_subtype (h : ρ.IsGoodDihedralAt ι p N q)
    (hφ : ∀ x, ρ (φ * ι q x * φ⁻¹) = ρ (ι q x) ^ q) {H : Subgroup G} (hι : ∀ x, ι q x ∈ H)
    (hφH : φ ∈ H) {k : Type*} [Field k] (f : K →+* k) :
    (Representation.ofGL ((GeneralLinearGroup.map f).comp (ρ.comp H.subtype))).IsIrreducible :=
  MonoidHom.isIrreducible_ofGL_map_of_span_range_eq_top _
    (h.span_range_comp_subtype_eq_top hφ hι hφH) f

/-- **Irreducibility at a good-dihedral prime.** If `q` is good-dihedral for `ρ` and some `φ` acts
on the inertia group at `q` through the `q`-th power, `ρ(φ x φ⁻¹) = ρ(x)^q`, then `ρ` stays
irreducible after extending scalars along any `f : K →+* k` to a field. -/
theorem isIrreducible_ofGL_map (h : ρ.IsGoodDihedralAt ι p N q)
    (hφ : ∀ x, ρ (φ * ι q x * φ⁻¹) = ρ (ι q x) ^ q) {k : Type*} [Field k] (f : K →+* k) :
    (Representation.ofGL ((GeneralLinearGroup.map f).comp ρ)).IsIrreducible := by
  refine MonoidHom.isIrreducible_ofGL_map_of_span_range_eq_top ρ (eq_top_mono
    (Submodule.span_mono ?_) (h.span_range_comp_subtype_eq_top hφ (H := ⊤)
      (fun _ ↦ Subgroup.mem_top _) (Subgroup.mem_top _))) f
  rintro _ ⟨g, rfl⟩
  exact ⟨g, rfl⟩

end Irreducible

end MonoidHom.IsGoodDihedralAt
