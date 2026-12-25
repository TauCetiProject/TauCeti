/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.IsAlgClosed.Embedding
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Cardinal
import TauCeti.FieldTheory.AlgebraicClosure

/-!
# Field embeddings into `ℂ` extending a given embedding

Let `k` be a countable commutative ring with an injective ring homomorphism `σ : k →+* ℂ`,
viewed as the `k`-algebra structure `σ.toAlgebra` on `ℂ`, and let `E` be a domain containing `k`.

* If `#E ≤ 𝔠`, then `σ` extends to `E`: there is an injective `k`-algebra homomorphism
  `E →ₐ[k] ℂ`.
* If moreover `E` is algebraically closed with `#E = 𝔠`, then `σ` extends to a field
  isomorphism `E ≃ₐ[k] ℂ`.
* In both cases a prescribed element `α ∈ E` transcendental over `k` may be sent to any
  prescribed `z ∈ ℂ` transcendental over `k`.
* If `k` and `E` are fields, `#E ≤ 𝔠` and `α ∈ E` is algebraic over `k`, then `α` may be sent to
  any complex root of its minimal polynomial over `k`: the embeddings of `E` see every conjugate
  of `α`.

The proofs extend a transcendence basis: `ℂ` has transcendence degree `𝔠` over every countable
subring, while `E` has transcendence degree at most `#E`. These embeddings are the
non-canonical and discontinuous complex embeddings of coefficient fields, such as algebraic
closures of `ℚ_[p]`, through which `ℓ`-adic Frobenius eigenvalues are compared with complex
absolute values.

## Main results

* `TauCeti.Complex.trdeg_eq_continuum`: `ℂ` has transcendence degree `𝔠` over a countable
  commutative ring acting faithfully.
* `TauCeti.Complex.exists_algHom_injective`, `TauCeti.Complex.nonempty_algEquiv`: extension of a
  complex embedding of a countable commutative ring to an injective homomorphism, respectively
  an isomorphism.
* `TauCeti.Complex.exists_algHom_apply_eq`, `TauCeti.Complex.exists_algEquiv_apply_eq`: the same
  over a countable commutative ring, with a transcendental element sent to a prescribed
  transcendental complex number.
* `TauCeti.Complex.exists_algHom_apply_eq_of_isAlgebraic`: over a countable field, an algebraic
  element sent to a prescribed complex root of its minimal polynomial.

* `TauCeti.Complex.range_ringEquiv_apply_eq_range_embedding`: the automorphic orbit of one
  scalar equals the set of all its complex embedding values.

## References

* Pierre Deligne, *La conjecture de Weil. II*, Publications Mathématiques de l'IHÉS 52 (1980),
  Remarque (1.2.11).
-/

public section

universe u

open Cardinal Algebra

namespace TauCeti.Complex

/-- `ℂ` has transcendence degree `𝔠` over every countable commutative ring `k` acting faithfully
on `ℂ`. -/
@[simp]
theorem trdeg_eq_continuum {k : Type*} [CommRing k] [Countable k] [Algebra k ℂ]
    [FaithfulSMul k ℂ] : trdeg k ℂ = 𝔠 := by
  rw [trdeg_eq_cardinalMk (by rw [mk_complex]; exact aleph0_lt_continuum),
    mk_complex]

/-- A domain of cardinality `𝔠` has the same transcendence degree as `ℂ` over a
countable commutative ring acting faithfully on both. -/
private theorem lift_trdeg_eq {k : Type*} {E : Type u} [CommRing k] [Countable k]
    [Algebra k ℂ] [FaithfulSMul k ℂ] [CommRing E] [IsDomain E] [Algebra k E]
    [FaithfulSMul k E] (hE : #E = 𝔠) :
    Cardinal.lift.{0} (trdeg k E) = Cardinal.lift.{u} (trdeg k ℂ) := by
  simp [trdeg_eq_continuum, trdeg_eq_cardinalMk (hE ▸ aleph0_lt_continuum), hE]

section CommRing

variable {k : Type*} {E : Type u} [CommRing k] [Countable k] [Algebra k ℂ] [FaithfulSMul k ℂ]

/-- A commutative algebra of cardinality at most `𝔠` has transcendence degree at most that of
`ℂ` over a countable commutative ring acting faithfully on `ℂ`. -/
private theorem lift_trdeg_le [CommRing E] [Algebra k E] (hE : #E ≤ 𝔠) :
    Cardinal.lift.{0} (trdeg k E) ≤ Cardinal.lift.{u} (trdeg k ℂ) := by
  rw [trdeg_eq_continuum, lift_continuum, lift_le_continuum]
  exact (trdeg_le_cardinalMk k E).trans hE

/-- Every complex embedding of a countable commutative ring `k`, given as a faithful `k`-algebra
structure on `ℂ`, extends to an injective homomorphism on every domain `E` containing `k`
with `#E ≤ 𝔠`. -/
theorem exists_algHom_injective [CommRing E] [IsDomain E] [Algebra k E] [FaithfulSMul k E]
    (hE : #E ≤ 𝔠) :
    ∃ φ : E →ₐ[k] ℂ, Function.Injective φ :=
  IsAlgClosed.exists_algHom_injective_of_lift_trdeg_le (lift_trdeg_le hE)

/-- Every complex embedding of a countable commutative ring `k`, given as a faithful `k`-algebra
structure on `ℂ`, extends to an isomorphism with `ℂ` of every algebraically closed field `E`
containing `k` with `#E = 𝔠`. -/
theorem nonempty_algEquiv [Field E] [IsAlgClosed E] [Algebra k E] [FaithfulSMul k E]
    (hE : #E = 𝔠) :
    Nonempty (E ≃ₐ[k] ℂ) :=
  IsAlgClosed.nonempty_algEquiv_of_lift_trdeg_eq (lift_trdeg_eq hE)

omit [FaithfulSMul k ℂ] in
/-- For a domain `E` over a countable commutative ring `k` with `#E ≤ 𝔠`, an element `α ∈ E`
transcendental over `k` and a complex number `z` transcendental over `k`, some injective `k`-algebra
homomorphism `E →ₐ[k] ℂ` sends `α` to `z`. -/
theorem exists_algHom_apply_eq [CommRing E] [IsDomain E] [Algebra k E] (hE : #E ≤ 𝔠) {α : E}
    {z : ℂ} (hα : Transcendental k α) (hz : Transcendental k z) :
    ∃ φ : E →ₐ[k] ℂ, Function.Injective φ ∧ φ α = z := by
  have := hz.faithfulSMul
  exact hα.exists_algHom_apply_eq hz (lift_trdeg_le hE)

omit [FaithfulSMul k ℂ] in
/-- For an algebraically closed field `E` over a countable commutative ring `k` with `#E = 𝔠`,
an element `α ∈ E` transcendental over `k` and a complex number `z` transcendental over `k`, some
isomorphism `E ≃ₐ[k] ℂ` sends `α` to `z`. -/
theorem exists_algEquiv_apply_eq [Field E] [IsAlgClosed E] [Algebra k E] (hE : #E = 𝔠) {α : E}
    {z : ℂ} (hα : Transcendental k α) (hz : Transcendental k z) : ∃ φ : E ≃ₐ[k] ℂ, φ α = z := by
  have := hα.faithfulSMul
  have := hz.faithfulSMul
  exact hα.exists_algEquiv_apply_eq hz (lift_trdeg_eq hE)

end CommRing

/-- For a field `E` over a countable field `k` with `#E ≤ 𝔠`, an element `α ∈ E` algebraic over `k`
and a complex root `z` of its minimal polynomial over `k`, some `k`-algebra homomorphism
`E →ₐ[k] ℂ` sends `α` to `z`. -/
theorem exists_algHom_apply_eq_of_isAlgebraic {k : Type*} {E : Type u} [Field k] [Countable k]
    [Algebra k ℂ] [Field E] [Algebra k E] (hE : #E ≤ 𝔠) {α : E} (hα : IsAlgebraic k α) {z : ℂ}
    (hz : Polynomial.aeval z (minpoly k α) = 0) : ∃ φ : E →ₐ[k] ℂ, φ α = z := by
  -- First send `α` to `z` on the countable algebraic closure of `k` in `E`, then extend.
  let A := algebraicClosure k E
  have hαA : α ∈ A := mem_algebraicClosure_iff.mpr hα
  obtain ⟨σ, hσ⟩ : z ∈ Set.range fun σ : A →ₐ[k] ℂ ↦ σ ⟨α, hαA⟩ := by
    rw [Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly, IntermediateField.minpoly_eq,
      Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hα.isIntegral, hz⟩
  obtain ⟨ψ, -, hψ⟩ := IsAlgClosed.exists_ringHom_extend_of_cardinal_le
    (by rw [mk_complex]; exact aleph0_lt_continuum) A.val.injective σ.injective
    (by simpa using hE)
  refine ⟨{ ψ with commutes' := fun c ↦ ?_ }, ?_⟩
  · simpa using (RingHom.congr_fun hψ (algebraMap k A c)).trans (σ.commutes c)
  · simpa [← hσ] using RingHom.congr_fun hψ ⟨α, hαA⟩

/-- The orbit of a single field element under complex automorphisms is the set of all its
complex embedding values. The subring generated by the element is countable, so Steinitz
extension applies to the restrictions of any two embeddings. -/
theorem range_ringEquiv_apply_eq_range_embedding {K : Type*} [Field K] (f : K →+* ℂ) (x : K) :
    (Set.range fun σ : ℂ ≃+* ℂ ↦ σ (f x)) = Set.range fun η : K →+* ℂ ↦ η x := by
  apply Set.Subset.antisymm
  · rintro _ ⟨σ, rfl⟩
    exact ⟨σ.toRingHom.comp f, rfl⟩
  rintro _ ⟨η, rfl⟩
  let φ := Polynomial.eval₂RingHom (Int.castRingHom K) x
  let : Countable (Polynomial ℤ) := mk_le_aleph0_iff.mp (by simp [Polynomial.cardinalMk_eq_max])
  let : Countable φ.range := φ.rangeRestrict_surjective.countable
  have hx : x ∈ φ.range := ⟨Polynomial.X, Polynomial.eval₂_X ..⟩
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_ringEquiv_extend
    (E := ℂ) (L := ℂ) (by rw [mk_complex]; exact aleph0_lt_continuum) rfl
    (f.comp φ.range.subtype) (η.comp φ.range.subtype)
    (f.injective.comp Subtype.val_injective) (η.injective.comp Subtype.val_injective)
  exact ⟨σ, hσ ⟨x, hx⟩⟩

end TauCeti.Complex
