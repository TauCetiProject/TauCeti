/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Solvable
public import TauCeti.NumberTheory.GaloisRepresentation.GoodDihedral.Image
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RepresentationTheory.Irreducible.Absolute.OfGL

/-!
# Solvable image at a good-dihedral prime

Let `q` be a good-dihedral prime for `ρ : G →* GL₂(K)`, and let `φ` act on the inertia group at
`q` through the `q`-th power, as a Frobenius element at `q` does on tame inertia. Khare and
Wintenberger prove that a locally good-dihedral residual Galois representation has non-solvable
image. Their argument has a group-theoretic part and an arithmetic part, and this file proves the
group-theoretic part: if the image of `ρ` is solvable, then `ρ` is induced from the kernel of a
quadratic character `ε : G →* ℤˣ` with `ε φ ≠ 1`. For a residual representation of `G_ℚ` this is
a quadratic field, cut out by `ρ`, in which `q` is inert. The arithmetic part, which this file
does not prove, shows that the congruence conditions on `q` make it split in every such field.

The argument runs as follows.

* Over an algebraically closed field, Dickson's classification
  (`MonoidHom.exists_conj_mem_normalizer_diagonalTorus_of_prime_dvd_orderOf`) applies: the
  projective image is solvable, `ρ` has no invariant line, and some element of inertia has
  projective order divisible by the prime `t > 5` of the definition, so after a change of basis
  `ρ` takes values in the normalizer of the diagonal torus. The coordinate permutation of
  `ρ g`, read as a sign, is the quadratic character `ε`, and `ρ` is diagonal on its kernel.
* Every quadratic character `ε` with `ker ρ ≤ ker ε` is trivial on the inertia at `q`, since the
  values of `ρ` there have order dividing the odd number `t ^ a`. In the Galois setting: `q` does
  not ramify in a quadratic field cut out by `ρ`.
* If moreover `ε φ = 1`, the kernel of `ε` contains inertia and `φ`, so the restriction of `ρ`
  to it is irreducible (`MonoidHom.IsGoodDihedralAt.isIrreducible_ofGL_map_comp_subtype`); but
  `ρ` is diagonal there. Hence `ε φ ≠ 1`.

Over an arbitrary field one passes to an algebraic closure, which changes neither the kernel nor
the image of `ρ` up to isomorphism.

## Main statements

* `MonoidHom.IsGoodDihedralAt.not_hasInvariantLine`: a representation with a good-dihedral prime
  and an element acting on inertia through the `q`-th power has no invariant line.
* `MonoidHom.IsGoodDihedralAt.apply_eq_one_of_ker_le`: every quadratic character `ε` with
  `ker ρ ≤ ker ε` is trivial on the inertia at a good-dihedral prime.
* `MonoidHom.IsGoodDihedralAt.exists_ker_le_ker_of_isSolvable_projectiveImage`: over an
  algebraically closed field, a solvable projective image gives a quadratic character `ε` with
  `ker ρ ≤ ker ε` and `ε φ ≠ 1`, on whose kernel `ρ` is diagonal after a change of basis.
* `MonoidHom.IsGoodDihedralAt.exists_ker_le_ker_of_isSolvable_range`: over any field, a solvable
  image gives such a quadratic character.
* `MonoidHom.IsGoodDihedralAt.not_isSolvable_range`: if every quadratic character `ε` with
  `ker ρ ≤ ker ε` that is trivial on the inertia at `q` is trivial on `φ`, the image of `ρ` is
  not solvable.

## References

* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (I)*, Invent. Math. 178
  (2009), Lemma 6.3(i) and its proof.
-/

public section

open Matrix TauCeti

namespace MonoidHom.IsGoodDihedralAt

variable {G K : Type*} [Group G] {I : ℕ → Type*} [∀ q, Group (I q)] {ι : ∀ q, I q →* G}
  {p N q : ℕ} {φ : G}

/-- **Quadratic characters are unramified at a good-dihedral prime.** If `q` is good-dihedral for
`ρ`, every homomorphism `ε : G →* ℤˣ` whose kernel contains that of `ρ` is trivial on the inertia
at `q`: the values of `ρ` on inertia have order dividing the odd number `t ^ a`. -/
theorem apply_eq_one_of_ker_le [CommSemiring K] {ρ : G →* GL (Fin 2) K}
    (h : ρ.IsGoodDihedralAt ι p N q) {ε : G →* ℤˣ} (hε : ρ.ker ≤ ε.ker) (x : I q) :
    ε (ι q x) = 1 := by
  obtain ⟨t, a, ψ, ht, -, hlt, -, hψ, B, hB⟩ := h.inertia
  have hodd : Odd (t ^ a) :=
    (ht.odd_of_ne_two (by omega)).pow
  -- `ρ` kills `x ^ (t ^ a)`, since it acts there by `diag(ψ, ψ^q)` and `ψ ^ (t ^ a) = 1`.
  have hψx : ψ (x ^ t ^ a) = 1 := by
    rw [map_pow, ← hψ, ← MonoidHom.pow_apply, pow_orderOf_eq_one, MonoidHom.one_apply]
  have hρx : ρ (ι q (x ^ t ^ a)) = 1 := by
    have hconj : B⁻¹ * ρ (ι q (x ^ t ^ a)) * B = 1 := by
      ext i j
      rw [hB, hψx]
      fin_cases i <;> fin_cases j <;> simp
    calc ρ (ι q (x ^ t ^ a)) = B * (B⁻¹ * ρ (ι q (x ^ t ^ a)) * B) * B⁻¹ := by group
      _ = 1 := by rw [hconj]; group
  -- So `ε x ^ (t ^ a) = 1` in `ℤˣ = {±1}`, which forces `ε x = 1` as `t ^ a` is odd.
  have hpow : ε (ι q x) ^ t ^ a = 1 := by
    rw [← map_pow, ← map_pow]
    exact hε hρx
  rwa [Int.units_pow_eq_pow_mod_two, Nat.odd_iff.1 hodd, pow_one] at hpow

variable [Field K] {ρ : G →* GL (Fin 2) K}

/-- **No invariant line at a good-dihedral prime.** If `q` is good-dihedral for `ρ` and some `φ`
acts on the inertia group at `q` through the `q`-th power, `ρ(φ x φ⁻¹) = ρ(x)^q`, then `ρ` has
no invariant line. -/
theorem not_hasInvariantLine (h : ρ.IsGoodDihedralAt ι p N q)
    (hφ : ∀ x, ρ (φ * ι q x * φ⁻¹) = ρ (ι q x) ^ q) : ¬ ρ.HasInvariantLine := fun hρ ↦
  (hρ.map (RingHom.id K)).not_isIrreducible_ofGL (by simp) (h.isIrreducible_ofGL_map hφ _)

/-- **A solvable image at a good-dihedral prime is induced from a quadratic character.** Let `K`
be algebraically closed, let `q` be good-dihedral for `ρ` and let `φ` act on the inertia group at
`q` through the `q`-th power, `ρ(φ x φ⁻¹) = ρ(x)^q`. If the projective image of `ρ` is solvable,
there is a quadratic character `ε : G →* ℤˣ` with `ker ρ ≤ ker ε` and `ε φ ≠ 1`, and a basis
change `B` making `ρ` diagonal on the kernel of `ε`. For a Galois representation with `φ` a
Frobenius element at `q`, the kernel of `ε` is cut out by a quadratic field in which `q` is inert,
since `ε` is trivial on inertia by `MonoidHom.IsGoodDihedralAt.apply_eq_one_of_ker_le`. -/
theorem exists_ker_le_ker_of_isSolvable_projectiveImage [IsAlgClosed K]
    (h : ρ.IsGoodDihedralAt ι p N q) (hφ : ∀ x, ρ (φ * ι q x * φ⁻¹) = ρ (ι q x) ^ q)
    [Group.IsSolvable ρ.projectiveImage] :
    ∃ ε : G →* ℤˣ, ρ.ker ≤ ε.ker ∧ ε φ ≠ 1 ∧
      ∃ B : GL (Fin 2) K, ∀ g, ε g = 1 → B⁻¹ * ρ g * B ∈ diagonalTorus K 2 := by
  -- Dickson: `ρ` is monomial, since inertia has projective order divisible by `t > 5`.
  obtain ⟨t, ht, hlt, x₀, j, hj, hx₀⟩ := h.exists_orderOf_mk_eq_pow
  obtain ⟨B, hB⟩ := exists_conj_mem_normalizer_diagonalTorus_of_prime_dvd_orderOf
    (h.not_hasInvariantLine hφ) ht (by omega) (hx₀ ▸ dvd_pow_self t hj.ne')
  -- The inertia character takes two distinct values `ψ x ^ q ≠ ψ x`, so `Kˣ` is nontrivial.
  have : Nontrivial Kˣ := by
    obtain ⟨ψ, hψq, -⟩ := h.exists_pow_ne_self
    obtain ⟨x, hx⟩ : ∃ x, ψ x ^ q ≠ ψ x := by
      contrapose! hψq
      ext1 x
      simp [hψq x]
    exact ⟨⟨_, _, hx⟩⟩
  -- The conjugate `ρ' = B⁻¹ ρ B` lands in the normalizer; `ε` is the sign of its permutation.
  set ρ' : G →* GL (Fin 2) K := (MulAut.conj B⁻¹ : GL (Fin 2) K →* GL (Fin 2) K).comp ρ with hρ'
  have hρ'g (g : G) : ρ' g = B⁻¹ * ρ g * B := by simp [hρ']
  set ε : G →* ℤˣ := Equiv.Perm.sign.comp ((diagonalNormalizerPerm (k := K) (n := 2)).comp
    (ρ'.codRestrict _ fun g ↦ hρ'g g ▸ hB g))
  have hε (g : G) : ε g = 1 ↔ ρ' g ∈ diagonalTorus K 2 := by
    -- The sign is injective on `Equiv.Perm (Fin 2)`: its kernel, `A₂`, is trivial.
    rw [MonoidHom.comp_apply, ← Equiv.Perm.mem_alternatingGroup,
      alternatingGroup.eq_bot_of_card_le_two (by simp), Subgroup.mem_bot, MonoidHom.comp_apply,
      diagonalNormalizerPerm_eq_one_iff, MonoidHom.codRestrict_apply]
  have hker : ρ.ker ≤ ε.ker := fun g hg ↦ by
    rw [mem_ker, hε, hρ'g, mem_ker.1 hg, mul_one, inv_mul_cancel]
    exact one_mem _
  refine ⟨ε, hker, fun hφε ↦ ?_, B, fun g hg ↦ hρ'g g ▸ (hε g).1 hg⟩
  -- On the kernel of `ε`, which contains inertia and `φ`, `ρ'` is diagonal yet irreducible.
  have hdiag : (ρ'.comp ε.ker.subtype).HasInvariantLine :=
    hasInvariantLine_of_forall_isDiag fun g ↦ mem_diagonalTorus_iff.1 ((hε g).1 g.property)
  have hφ' (x : I q) : ρ' (φ * ι q x * φ⁻¹) = ρ' (ι q x) ^ q := by
    simp only [hρ', MonoidHom.comp_apply, hφ, map_pow]
  exact (hdiag.map (RingHom.id K)).not_isIrreducible_ofGL (by simp)
    ((h.conj B⁻¹).isIrreducible_ofGL_map_comp_subtype hφ'
      (fun x ↦ h.apply_eq_one_of_ker_le hker x) hφε _)

/-- **A solvable image at a good-dihedral prime gives a quadratic character.** Let `q` be
good-dihedral for `ρ : G →* GL₂(K)` and let `φ` act on the inertia group at `q` through the
`q`-th power, `ρ(φ x φ⁻¹) = ρ(x)^q`. If the image of `ρ` is solvable, there is a quadratic
character `ε : G →* ℤˣ` with `ker ρ ≤ ker ε` and `ε φ ≠ 1`. -/
theorem exists_ker_le_ker_of_isSolvable_range (h : ρ.IsGoodDihedralAt ι p N q)
    (hφ : ∀ x, ρ (φ * ι q x * φ⁻¹) = ρ (ι q x) ^ q) [Group.IsSolvable ρ.range] :
    ∃ ε : G →* ℤˣ, ρ.ker ≤ ε.ker ∧ ε φ ≠ 1 := by
  -- Pass to an algebraic closure, which changes neither the kernel nor, up to isomorphism, the
  -- image of `ρ`.
  set f := algebraMap K (AlgebraicClosure K)
  set ρ' := (GeneralLinearGroup.map f).comp ρ
  have hker : ρ'.ker = ρ.ker := by
    rw [← comap_ker, (ker_eq_bot_iff _).2 (GeneralLinearGroup.map_injective f.injective),
      MonoidHom.comap_bot]
  have : Group.IsSolvable ρ'.range :=
    Group.isSolvable_of_surjective (f := (ρ.rangeEquivRange ρ' hker.symm).toMonoidHom)
      (MulEquiv.surjective _)
  have : Group.IsSolvable ρ'.projectiveImage := by
    rw [projectiveImage_eq_map_range]
    exact Group.isSolvable_of_surjective (subgroupMap_surjective _ _)
  obtain ⟨ε, hε, hφε, -⟩ := (h.map f.injective).exists_ker_le_ker_of_isSolvable_projectiveImage
    (φ := φ) fun x ↦ by simp only [MonoidHom.comp_apply, hφ, map_pow]
  exact ⟨ε, hker ▸ hε, hφε⟩

/-- **Non-solvable image at a good-dihedral prime.** Let `q` be good-dihedral for
`ρ : G →* GL₂(K)` and let `φ` act on the inertia group at `q` through the `q`-th power,
`ρ(φ x φ⁻¹) = ρ(x)^q`. If every quadratic character `ε : G →* ℤˣ` with `ker ρ ≤ ker ε` that is
trivial on the inertia at `q` is trivial on `φ`, then the image of `ρ` is not solvable. For a
Galois representation with `φ` a Frobenius element at `q`, the hypothesis says that `q` splits in
every quadratic field cut out by `ρ` in which it does not ramify. -/
theorem not_isSolvable_range (h : ρ.IsGoodDihedralAt ι p N q)
    (hφ : ∀ x, ρ (φ * ι q x * φ⁻¹) = ρ (ι q x) ^ q)
    (hε : ∀ ε : G →* ℤˣ, ρ.ker ≤ ε.ker → (∀ x, ε (ι q x) = 1) → ε φ = 1) :
    ¬ Group.IsSolvable ρ.range := fun _ ↦ by
  obtain ⟨ε, hker, hφε⟩ := h.exists_ker_le_ker_of_isSolvable_range hφ
  exact hφε (hε ε hker (h.apply_eq_one_of_ker_le hker))

end MonoidHom.IsGoodDihedralAt
