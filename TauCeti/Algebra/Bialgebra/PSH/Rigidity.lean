/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.PSH.Equiv
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.Bialgebra.PSH.PolynomialGenerators

/-!
# Rigidity of universal PSH-algebras

A PSH-algebra is universal if it has exactly one primitive basis element `ρ`. The ring of symmetric
functions is the basic example, with `ρ = h₁ = e₁`. This file proves Zelevinsky's theorem that a
universal PSH-algebra is determined up to isomorphism by the degree of `ρ`, and that the
isomorphism is almost unique: between two universal PSH-algebras whose primitive basis elements
have the same degree there are exactly two isomorphisms. In particular a universal PSH-algebra has
exactly one automorphism besides the identity. It is an involution, which exchanges the two
canonical sequences over `ρ`; for symmetric functions this is the involution `ω` that exchanges the
complete homogeneous with the elementary symmetric functions.

## Construction

Let `x` and `x'` be canonical sequences over the primitive basis elements of `H` and `H'`. Since
`H = ℤ[x₁, x₂, …]` and `H' = ℤ[x'₁, x'₂, …]` are polynomial rings, there is a unique ring
isomorphism `f : H ≃ H'` with `f xₙ = x'ₙ`, and it is compatible with the comultiplications because
`Δ xₙ = ∑ xᵢ ⊗ xₙ₋ᵢ`. The operators `xₙ*` are determined by their values on the generators and by
the Leibniz rule, so `f` intertwines the adjoint operators. As `⟪a, b⟫ = ε (a* b)`, it is an
isometry, and hence an isomorphism of PSH-algebras by `TauCeti.PSHEquiv.ofInner`. Conversely, an
isomorphism carries `x` to one of the two canonical sequences of `H'`, which determines it.

## Main declarations

* `TauCeti.PSHAlgebra.IsCanonicalSequence.pshEquiv`: the isomorphism between two universal
  PSH-algebras that carries a given canonical sequence to a given canonical sequence.
* `TauCeti.PSHEquiv.eq_of_basisEquiv_apply`: an isomorphism from a universal PSH-algebra is
  determined by the image of a canonical sequence.
* `TauCeti.PSHAlgebra.natCard_pshEquiv`: there are exactly two isomorphisms between two universal
  PSH-algebras whose primitive basis elements have the same degree.
* `TauCeti.PSHAlgebra.involution`: the nontrivial automorphism of a universal PSH-algebra.
* `TauCeti.PSHEquiv.eq_or_eq_involution_trans`, `TauCeti.PSHEquiv.trans_involution`: the two
  isomorphisms differ by composition with the involution, on either side.
* `TauCeti.PSHAlgebra.nonempty_mulEquiv_multiplicative_zmod_two`: the automorphism group of a
  universal PSH-algebra is cyclic of order two.

## References

* A. V. Zelevinsky, *Representations of Finite Classical Groups: A Hopf Algebra Approach*,
  Lecture Notes in Mathematics 869, Springer, 1981, §3.
* D. Grinberg and V. Reiner, *Hopf Algebras in Combinatorics*, arXiv:1409.8356, §3.3.
-/

public section

open Finset
open scoped TensorProduct

namespace TauCeti

variable {H H' Ω Ω' : Type*} [CommSemiring H] [Bialgebra ℤ H] [CommSemiring H'] [Bialgebra ℤ H']
  {P : PSHAlgebra H Ω} {P' : PSHAlgebra H' Ω'} {ρ : Ω} {ρ' : Ω'} {x y : ℕ → Ω} {x' : ℕ → Ω'}

namespace PSHAlgebra

namespace IsCanonicalSequence

/-! ### The isomorphism matching two canonical sequences -/

/-- The counit vanishes on the terms of positive index of a canonical sequence. -/
private theorem counit_basis_apply_succ (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hx : P.IsCanonicalSequence ρ x) (n : ℕ) :
    Coalgebra.counit (R := ℤ) (P.basis (x (n + 1))) = 0 :=
  P.counit_basis_of_ne <| P.deg_pos_iff.1 <| by
    simp [hx.deg_apply, (P.isPrimitiveElem_basis_iff.1 hρ).1]

/-- The bialgebra isomorphism between two universal PSH-algebras that carries a canonical sequence
`x` to a canonical sequence `x'`, together with its values. -/
private theorem exists_bialgEquiv (h : P.primitives = {ρ}) (hx : P.IsCanonicalSequence ρ x)
    (h' : P'.primitives = {ρ'}) (hx' : P'.IsCanonicalSequence ρ' x') :
    ∃ f : H ≃ₐc[ℤ] H', ∀ n, f (P.basis (x n)) = P'.basis (x' n) := by
  let f : H ≃ₐ[ℤ] H' := (hx.mvPolynomialEquiv h).symm.trans (hx'.mvPolynomialEquiv h')
  have hf (n : ℕ) : f (P.basis (x n)) = P'.basis (x' n) := by
    cases n with
    | zero => rw [hx.apply_zero, hx'.apply_zero, P.basis_one, P'.basis_one, map_one]
    | succ n => simp [f]
  refine ⟨.ofAlgEquiv f ?_ ?_, hf⟩ <;>
    refine AlgHom.ext_of_adjoin_eq_top (hx.adjoin_eq_top h) ?_ <;> rintro _ ⟨n, rfl⟩
  · simp [hf, hx.counit_basis_apply_succ (P.isPrimitiveElem_basis_of_primitives_eq h),
      hx'.counit_basis_apply_succ (P'.isPrimitiveElem_basis_of_primitives_eq h')]
  · simp [hf, hx.comul_basis_apply (P.isPrimitiveElem_basis_of_primitives_eq h),
      hx'.comul_basis_apply (P'.isPrimitiveElem_basis_of_primitives_eq h')]

/-- A bialgebra isomorphism that carries a canonical sequence `x` to a canonical sequence `x'`
intertwines the operators `xₙ*` and `x'ₙ*`. -/
private theorem map_adjoint_basis_apply (h : P.primitives = {ρ}) (hx : P.IsCanonicalSequence ρ x)
    (hρ' : Bialgebra.IsPrimitiveElem ℤ (P'.basis ρ')) (hx' : P'.IsCanonicalSequence ρ' x')
    (f : H ≃ₐc[ℤ] H') (hf : ∀ n, f (P.basis (x n)) = P'.basis (x' n)) (n : ℕ) (z : H) :
    f (P.adjoint (P.basis (x n)) z) = P'.adjoint (P'.basis (x' n)) (f z) := by
  have hρ := P.isPrimitiveElem_basis_of_primitives_eq h
  have hz : z ∈ Algebra.adjoin ℤ (Set.range fun i => P.basis (x (i + 1))) :=
    hx.adjoin_eq_top h ▸ Algebra.mem_top
  induction hz using Algebra.adjoin_induction generalizing n with
  | mem _ hz =>
    obtain ⟨m, rfl⟩ := hz
    dsimp only
    rcases lt_or_ge (m + 1) n with hmn | hmn
    · rw [hx.adjoint_apply_eq_zero_of_lt (P.isPrimitiveElem_basis_iff.1 hρ).1 hmn, hf,
        hx'.adjoint_apply_eq_zero_of_lt (P'.isPrimitiveElem_basis_iff.1 hρ').1 hmn, map_zero]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmn
      rw [hk, hx.adjoint_apply_add, hf, hf, hx'.adjoint_apply_add]
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one, ← hf]
  | add a b _ _ ha hb => simp [ha, hb]
  | mul a b _ _ ha hb =>
    rw [P.adjoint_apply_mul (hx.comul_basis_apply hρ n), map_mul,
      P'.adjoint_apply_mul (hx'.comul_basis_apply hρ' n), map_sum]
    simp [ha, hb]

/-- A bialgebra isomorphism that carries a canonical sequence of a universal PSH-algebra to a
canonical sequence is an isometry. -/
private theorem inner_map_map (h : P.primitives = {ρ}) (hx : P.IsCanonicalSequence ρ x)
    (hρ' : Bialgebra.IsPrimitiveElem ℤ (P'.basis ρ')) (hx' : P'.IsCanonicalSequence ρ' x')
    (f : H ≃ₐc[ℤ] H') (hf : ∀ n, f (P.basis (x n)) = P'.basis (x' n)) (a b : H) :
    P'.inner (f a) (f b) = P.inner a b := by
  -- The elements `a` with `f (a* z) = (f a)* (f z)` for all `z` form a subalgebra.
  have key (z : H) : f (P.adjoint a z) = P'.adjoint (f a) (f z) := by
    have ha : a ∈ Algebra.adjoin ℤ (Set.range fun i => P.basis (x (i + 1))) :=
      hx.adjoin_eq_top h ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction generalizing z with
    | mem _ ha =>
      obtain ⟨m, rfl⟩ := ha
      dsimp only
      rw [hx.map_adjoint_basis_apply h hρ' hx' f hf, hf]
    | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
    | add a b _ _ ha hb => simp [ha, hb]
    | mul a b _ _ ha hb => simp [adjoint_mul, ha, hb]
  rw [inner_eq_counit_adjoint, ← key, CoalgHomClass.counit_comp_apply, inner_eq_counit_adjoint]

/-- **Existence of isomorphisms between universal PSH-algebras.** If `ρ` and `ρ'` are the only
primitive basis elements of two PSH-algebras and have the same degree, then there is an isomorphism
that carries a given canonical sequence over `ρ` to a given canonical sequence over `ρ'`. It is
unique by `TauCeti.PSHEquiv.eq_of_basisEquiv_apply`. -/
noncomputable def pshEquiv (h : P.primitives = {ρ}) (hx : P.IsCanonicalSequence ρ x)
    (h' : P'.primitives = {ρ'}) (hx' : P'.IsCanonicalSequence ρ' x') (hdeg : P'.deg ρ' = P.deg ρ) :
    PSHEquiv P P' :=
  .ofInner (hx.exists_bialgEquiv h h' hx').choose
    (hx.inner_map_map h (P'.isPrimitiveElem_basis_of_primitives_eq h') hx' _
      (hx.exists_bialgEquiv h h' hx').choose_spec) fun σ hσ => by
    obtain rfl : σ = ρ := by simpa [h] using hσ
    refine ⟨ρ', ?_, hdeg⟩
    simpa [hx.apply_one, hx'.apply_one] using (hx.exists_bialgEquiv h h' hx').choose_spec 1

@[simp]
theorem basisEquiv_pshEquiv_apply (h : P.primitives = {ρ}) (hx : P.IsCanonicalSequence ρ x)
    (h' : P'.primitives = {ρ'}) (hx' : P'.IsCanonicalSequence ρ' x') (hdeg : P'.deg ρ' = P.deg ρ)
    (n : ℕ) : (hx.pshEquiv h h' hx' hdeg).basisEquiv (x n) = x' n := by
  apply P'.basis.injective
  rw [← PSHEquiv.map_basis, pshEquiv, PSHEquiv.ofInner_apply]
  exact (hx.exists_bialgEquiv h h' hx').choose_spec n

end IsCanonicalSequence

end PSHAlgebra

/-! ### Uniqueness -/

namespace PSHEquiv

/-- An isomorphism between universal PSH-algebras maps the primitive basis element to the primitive
basis element. -/
theorem basisEquiv_eq_of_primitives_eq (e : PSHEquiv P P') (h : P.primitives = {ρ})
    (h' : P'.primitives = {ρ'}) : e.basisEquiv ρ = ρ' := by
  have := e.basisEquiv_mem_primitives_iff.2 (h ▸ Set.mem_singleton ρ : ρ ∈ P.primitives)
  rwa [h', Set.mem_singleton_iff] at this

/-- An isomorphism from a universal PSH-algebra is determined by the image of a canonical
sequence. -/
theorem eq_of_basisEquiv_apply (h : P.primitives = {ρ}) (hx : P.IsCanonicalSequence ρ x)
    {e₁ e₂ : PSHEquiv P P'} (he : ∀ n, e₁.basisEquiv (x n) = e₂.basisEquiv (x n)) : e₁ = e₂ := by
  have key : (e₁.toBialgEquiv.toAlgEquiv : H →ₐ[ℤ] H') = e₂.toBialgEquiv.toAlgEquiv :=
    AlgHom.ext_of_adjoin_eq_top (hx.adjoin_eq_top h) <| by
      rintro _ ⟨n, rfl⟩
      simp [he]
  exact ext fun z => by simpa using DFunLike.congr_fun key z

end PSHEquiv

namespace PSHAlgebra

/-- **Rigidity of universal PSH-algebras.** If `ρ` and `ρ'` are the only primitive basis elements of
two PSH-algebras and have the same degree, then there are exactly two isomorphisms between these
PSH-algebras. -/
theorem natCard_pshEquiv (h : P.primitives = {ρ}) (h' : P'.primitives = {ρ'})
    (hdeg : P'.deg ρ' = P.deg ρ) : Nat.card (PSHEquiv P P') = 2 := by
  have hρ' := P'.isPrimitiveElem_basis_of_primitives_eq h'
  obtain ⟨x, -, -, hx, -⟩ :=
    P.exists_isCanonicalSequence_pair (P.isPrimitiveElem_basis_of_primitives_eq h)
  obtain ⟨x', y', hxy', hx', hy', -⟩ := P'.exists_isCanonicalSequence_pair hρ'
  refine Nat.card_eq_two_iff.2 ⟨hx.pshEquiv h h' hx' hdeg, hx.pshEquiv h h' hy' hdeg,
    fun he => hxy' (funext fun n => ?_), Set.eq_univ_of_forall fun e => ?_⟩
  · rw [← hx.basisEquiv_pshEquiv_apply h h' hx' hdeg, he, hx.basisEquiv_pshEquiv_apply]
  · have he : P'.IsCanonicalSequence ρ' (e.basisEquiv ∘ x) :=
      e.basisEquiv_eq_of_primitives_eq h h' ▸ e.isCanonicalSequence_comp_iff.2 hx
    refine (hx'.eq_or_eq hρ' hy' hxy' he).imp ?_ ?_ <;> intro hex <;>
      refine PSHEquiv.eq_of_basisEquiv_apply h hx fun n => ?_ <;>
      rw [hx.basisEquiv_pshEquiv_apply] <;> exact congrFun hex n

/-! ### The involution of a universal PSH-algebra -/

/-- A universal PSH-algebra has an automorphism that maps each of the two canonical sequences over
the primitive basis element to the other one. -/
private theorem exists_basisEquiv_apply_eq (h : P.primitives = {ρ}) :
    ∃ ω : PSHEquiv P P, ∀ ⦃x y : ℕ → Ω⦄, P.IsCanonicalSequence ρ x → P.IsCanonicalSequence ρ y →
      x ≠ y → ∀ n, ω.basisEquiv (x n) = y n := by
  obtain ⟨a, b, hne, ha, hb, hall⟩ :=
    P.exists_isCanonicalSequence_pair (P.isPrimitiveElem_basis_of_primitives_eq h)
  -- Let `ω` be the automorphism with `ω aₙ = bₙ`.
  obtain ⟨ω, hω⟩ : ∃ ω : PSHEquiv P P, ∀ n, ω.basisEquiv (a n) = b n :=
    ⟨ha.pshEquiv h h hb rfl, ha.basisEquiv_pshEquiv_apply h h hb rfl⟩
  refine ⟨ω, fun x y hx hy hxy n => ?_⟩
  rcases hall x hx with rfl | rfl
  · obtain rfl := (hall y hy).resolve_left hxy.symm
    exact hω n
  · obtain rfl := (hall y hy).resolve_right hxy.symm
    -- `ω ∘ b` is a canonical sequence different from `ω ∘ a = b`, so it is `a`.
    have hωb : P.IsCanonicalSequence ρ (ω.basisEquiv ∘ x) := by
      simpa [ω.basisEquiv_eq_of_primitives_eq h h] using ω.isCanonicalSequence_comp_iff.2 hb
    refine congrFun ((hall _ hωb).resolve_right fun hωb => hne (funext fun m => ?_)) n
    exact ω.basisEquiv.injective ((hω m).trans (congrFun hωb m).symm)

/-- The involution `ω` of a universal PSH-algebra: the automorphism that exchanges the two canonical
sequences over the primitive basis element (`TauCeti.PSHAlgebra.basisEquiv_involution_apply`). -/
noncomputable def involution (h : P.primitives = {ρ}) : PSHEquiv P P :=
  (exists_basisEquiv_apply_eq h).choose

/-- The involution of a universal PSH-algebra maps each canonical sequence to the other one. -/
theorem basisEquiv_involution_apply (h : P.primitives = {ρ}) (hx : P.IsCanonicalSequence ρ x)
    (hy : P.IsCanonicalSequence ρ y) (hxy : x ≠ y) (n : ℕ) :
    (involution h).basisEquiv (x n) = y n := by
  rw [involution]
  exact (exists_basisEquiv_apply_eq h).choose_spec hx hy hxy n

theorem involution_ne_refl (h : P.primitives = {ρ}) : involution h ≠ .refl P := by
  obtain ⟨x, y, hxy, hx, hy, -⟩ :=
    P.exists_isCanonicalSequence_pair (P.isPrimitiveElem_basis_of_primitives_eq h)
  refine fun he => hxy (funext fun n => ?_)
  rw [← basisEquiv_involution_apply h hx hy hxy, he, PSHEquiv.basisEquiv_refl, Equiv.refl_apply]

/-- The involution of a universal PSH-algebra is an involution. -/
@[simp]
theorem involution_trans_involution (h : P.primitives = {ρ}) :
    (involution h).trans (involution h) = .refl P := by
  obtain ⟨x, y, hxy, hx, hy, -⟩ :=
    P.exists_isCanonicalSequence_pair (P.isPrimitiveElem_basis_of_primitives_eq h)
  refine PSHEquiv.eq_of_basisEquiv_apply h hx fun n => ?_
  simp [basisEquiv_involution_apply h hx hy hxy, basisEquiv_involution_apply h hy hx hxy.symm]

@[simp]
theorem involution_involution_apply (h : P.primitives = {ρ}) (z : H) :
    involution h (involution h z) = z := by
  rw [← PSHEquiv.trans_apply, involution_trans_involution, PSHEquiv.refl_apply]

@[simp]
theorem symm_involution (h : P.primitives = {ρ}) : (involution h).symm = involution h :=
  PSHEquiv.ext fun z => EquivLike.injective (involution h) (by simp)

/-- **The automorphism group of a universal PSH-algebra is cyclic of order two.** Its nontrivial
element is `TauCeti.PSHAlgebra.involution`. -/
theorem nonempty_mulEquiv_multiplicative_zmod_two (h : P.primitives = {ρ}) :
    Nonempty (PSHEquiv P P ≃* Multiplicative (ZMod 2)) :=
  ⟨mulEquivOfPrimeCardEq (p := 2) (natCard_pshEquiv h h rfl) (Nat.card_zmod 2)⟩

end PSHAlgebra

namespace PSHEquiv

/-- **The isomorphisms between two universal PSH-algebras differ by the involution**: if `e` is one
of them, then the other one is `e ∘ ω`. By `TauCeti.PSHEquiv.trans_involution` it is also
`ω' ∘ e`. -/
theorem eq_or_eq_involution_trans (h : P.primitives = {ρ}) (e e' : PSHEquiv P P') :
    e' = e ∨ e' = (PSHAlgebra.involution h).trans e := by
  have h' : P'.primitives = {e.basisEquiv ρ} := by
    ext σ
    obtain ⟨σ, rfl⟩ := e.basisEquiv.surjective σ
    simp only [basisEquiv_mem_primitives_iff, h, Set.mem_singleton_iff,
      EmbeddingLike.apply_eq_iff_eq]
  refine or_iff_not_imp_left.2 fun hne => ?_
  refine ((Nat.card_eq_two_iff' e).1
    (PSHAlgebra.natCard_pshEquiv h h' (e.deg_basisEquiv ρ))).unique hne fun he => ?_
  refine PSHAlgebra.involution_ne_refl h (ext fun z => EquivLike.injective e ?_)
  simpa using DFunLike.congr_fun he z

/-- An automorphism of a universal PSH-algebra is the identity or the involution. -/
theorem eq_refl_or_eq_involution (h : P.primitives = {ρ}) (e : PSHEquiv P P) :
    e = refl P ∨ e = PSHAlgebra.involution h := by
  simpa using eq_or_eq_involution_trans h (refl P) e

/-- Isomorphisms between universal PSH-algebras commute with the involutions. -/
theorem trans_involution (h : P.primitives = {ρ}) (h' : P'.primitives = {ρ'})
    (e : PSHEquiv P P') :
    e.trans (PSHAlgebra.involution h') = (PSHAlgebra.involution h).trans e := by
  refine (eq_or_eq_involution_trans h e _).resolve_left fun he => ?_
  refine PSHAlgebra.involution_ne_refl h' (ext fun z => ?_)
  obtain ⟨z, rfl⟩ := EquivLike.surjective e z
  simpa using DFunLike.congr_fun he z

end PSHEquiv

end TauCeti
