/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Product
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
public import TauCeti.LinearAlgebra.BilinearMap.Gram.CrossDiscriminant
public import TauCeti.RingTheory.Discriminant.Regular
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Torsion
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Hom
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
import TauCeti.RingTheory.Discriminant.Peirce

/-!
# Hom cross-discriminants and the discriminant of `End (A × B)`

For abelian varieties `A` and `B`, composition pairs `Hom(B, A)` with `Hom(A, B)` into `End A`.
Taking the regular trace, the trace over `ℤ` of left multiplication on the whole of `End A`, gives
the **composition trace pairing** `(u, v) ↦ tr (u ∘ v)` (`AbelianVariety.compTracePairing`). The
cross-discriminant of this pairing on `ℤ`-bases of the two homomorphism groups, the square of the
determinant of the pairing matrix (`LinearMap.crossDiscr`), is the invariant
`c(Hom(B, A), Hom(A, B))` of Masser and Wüstholz. Since it is a square, it does not depend on the
bases (`LinearMap.crossDiscr_eq_crossDiscr`).

An endomorphism of `A × B` is a matrix `[[a, u], [v, d]]` with `a ∈ End A`, `d ∈ End B`,
`u : B ⟶ A` and `v : A ⟶ B` (`AbelianVariety.prod.endLinearEquiv`, in
`TauCeti.AlgebraicGeometry.AbelianVariety.End.Product`), and composition is matrix
multiplication (`AbelianVariety.prod.endLinearEquiv_mul`). When `A` and `B` are isogenous, the
regular trace of `End (A × B)` restricts on the block `End A` to twice the regular trace of
`End A`: left multiplication by `a` acts on the blocks `End A` and `Hom(B, A)`, and composing with
an isogeny and a quasi-inverse of it, whose composites are multiplication by its degree, shows
that it has the same trace on both (`AbelianVariety.trace_rightComp_eq_trace_mulLeft`). With the
regular discriminant of a family adapted to the idempotents of the two factors
(`Algebra.regularDiscr_peirce`), this computes the discriminant of `End (A × B)` in terms of those
of `End A` and `End B` and the cross-discriminant.

The homomorphism groups of abelian varieties are finitely generated free `ℤ`-modules; this is not
yet available, so the results take bases of them, or assume `End A` finitely generated; for
isogenous `A` and `B` the other homomorphism groups are then finitely generated too
(`TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Hom`), and freeness follows from
torsion-freeness.

## Main definitions

* `AbelianVariety.compTracePairing A B`: the composition trace pairing.

## Main results

* `AbelianVariety.regularDiscr_end_prod`: for isogenous `A` and `B` with `End A` of rank `m`, the
  regular discriminant of `End (A × B)` is
  `(-1) ^ m * 2 ^ (4 * m) * c(Hom(B, A), Hom(A, B)) * disc (End A) * disc (End B)`.
* `AbelianVariety.compTracePairing_flip` and `AbelianVariety.crossDiscr_compTracePairing_comm`:
  for isogenous `A` and `B`, the trace of `v ∘ u` in `End B` is the trace of `u ∘ v` in `End A`, so
  the cross-discriminant is the same with the roles of `A` and `B` exchanged.
* `AbelianVariety.crossDiscr_compTracePairing_self`: for `B = A` the cross-discriminant of a family
  with itself is the square of its regular discriminant.

The formula for the endomorphism ring of a power `Aⁿ` is
`AbelianVariety.regularDiscr_end_pi`, in
`TauCeti.AlgebraicGeometry.AbelianVariety.End.Discriminant`.

## References

* D. W. Masser and G. Wüstholz, *Factorization estimates for abelian varieties*, Publ. Math.
  IHÉS 81 (1995): §4, definition of the cross-discriminant before Lemma 4.2, and Lemma 5.1, the
  discriminant of the endomorphism ring of `A × B`.
-/

public section

open CategoryTheory Module Algebra

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K]

noncomputable section

/-! ### The composition trace pairing -/

variable {A B : AbelianVariety K}

variable (A B) in
/-- The **composition trace pairing** `Hom(B, A) × Hom(A, B) → ℤ`, sending `(u, v)` to the regular
trace of `u ∘ v` in `End A`: the trace over `ℤ` of left multiplication by `u ∘ v` on the whole
endomorphism ring. Its cross-discriminant on bases of the two homomorphism groups is the
Masser–Wüstholz cross-discriminant `c(Hom(B, A), Hom(A, B))`. -/
def compTracePairing : Additive (B ⟶ A) →ₗ[ℤ] Additive (A ⟶ B) →ₗ[ℤ] ℤ :=
  (compEnd A B).compr₂ ((LinearMap.trace ℤ (End A)).comp (Algebra.lmul ℤ (End A)).toLinearMap)

lemma compTracePairing_apply (u : Additive (B ⟶ A)) (v : Additive (A ⟶ B)) :
    compTracePairing A B u v = LinearMap.trace ℤ (End A) (LinearMap.mulLeft ℤ (compEnd A B u v)) :=
  (rfl)

/-! ### Traces on `End (A × B)` -/

section Trace

open LinearMap (mulLeft trace)

variable {X Y : AbelianVariety K}

/-- Postcomposition `u ↦ u ≫ a` by an endomorphism `a` of `X`, on the homomorphisms `Y ⟶ X`. -/
private def postcomp (Y : AbelianVariety K) (a : End X) :
    Additive (Y ⟶ X) →ₗ[ℤ] Additive (Y ⟶ X) :=
  (MonoidHom.toAdditive (Hom.rightComp Y a.toHom)).toIntLinearMap

private lemma postcomp_apply (a : End X) (u : Additive (Y ⟶ X)) :
    postcomp Y a u = Additive.ofMul (u.toMul ≫ a.toHom) := by
  simp [postcomp]

@[simp]
private lemma postcomp_zero : postcomp Y (0 : End X) = 0 :=
  LinearMap.ext fun u ↦ by simp [postcomp_apply]

variable [Module.Finite ℤ (End A)] [Module.Finite ℤ (End B)] [Module.Finite ℤ (Additive (B ⟶ A))]
  [Module.Finite ℤ (Additive (A ⟶ B))]

/-- Left multiplication on `End (A × B)` by a diagonal element with blocks `a ∈ End A` and
`d ∈ End B` acts by `a` on the components `A → A` and `B → A` and by `d` on the components
`B → B` and `A → B`. -/
private lemma trace_mulLeft_endLinearEquiv_symm_diag (a : End A) (d : End B) :
    trace ℤ (End (prod A B)) (mulLeft ℤ ((prod.endLinearEquiv A B).symm ((a, d), (0, 0)))) =
      trace ℤ (End A) (mulLeft ℤ a) + trace ℤ (End B) (mulLeft ℤ d) +
        (trace ℤ _ (postcomp B a) + trace ℤ _ (postcomp A d)) := by
  rw [← LinearMap.trace_conj' _ (prod.endLinearEquiv A B)]
  have h : (prod.endLinearEquiv A B).conj
      (mulLeft ℤ ((prod.endLinearEquiv A B).symm ((a, d), (0, 0)))) =
      ((mulLeft ℤ a).prodMap (mulLeft ℤ d)).prodMap ((postcomp B a).prodMap (postcomp A d)) := by
    refine LinearMap.ext fun w ↦ ?_
    simp [LinearEquiv.conj_apply, prod.endLinearEquiv_mul, postcomp_apply]
  rw [h, LinearMap.trace_prodMap', LinearMap.trace_prodMap', LinearMap.trace_prodMap']

/-- Left multiplication on `End (A × B)` by the endomorphism `a` of the factor `A` acts by `a` on
the components `A → A` and `B → A`, and kills the others. -/
private lemma trace_mulLeft_endLinearEquiv_symm_fst (a : End A) :
    trace ℤ (End (prod A B)) (mulLeft ℤ ((prod.endLinearEquiv A B).symm ((a, 0), (0, 0)))) =
      trace ℤ (End A) (mulLeft ℤ a) + trace ℤ _ (postcomp B a) := by
  simpa using trace_mulLeft_endLinearEquiv_symm_diag (B := B) a 0

/-- Left multiplication on `End (A × B)` by the endomorphism `d` of the factor `B` acts by `d` on
the components `B → B` and `A → B`, and kills the others. -/
private lemma trace_mulLeft_endLinearEquiv_symm_snd (d : End B) :
    trace ℤ (End (prod A B)) (mulLeft ℤ ((prod.endLinearEquiv A B).symm ((0, d), (0, 0)))) =
      trace ℤ (End B) (mulLeft ℤ d) + trace ℤ _ (postcomp A d) := by
  simpa using trace_mulLeft_endLinearEquiv_symm_diag (A := A) 0 d

omit [Module.Finite ℤ (End A)] [Module.Finite ℤ (End B)] [Module.Finite ℤ (Additive (B ⟶ A))]
  [Module.Finite ℤ (Additive (A ⟶ B))] in
/-- A product of two elements of `End (A × B)` given by their blocks, as the element given by
the blocks of the product. -/
private lemma symm_mul_symm (x y : (End A × End B) × (Additive (B ⟶ A) × Additive (A ⟶ B))) :
    (prod.endLinearEquiv A B).symm x * (prod.endLinearEquiv A B).symm y =
      (prod.endLinearEquiv A B).symm (prod.endLinearEquiv A B
        ((prod.endLinearEquiv A B).symm x * (prod.endLinearEquiv A B).symm y)) :=
  ((prod.endLinearEquiv A B).symm_apply_apply _).symm

section QuasiInverse

variable {φ : A ⟶ B} {ψ : B ⟶ A} {n : ℤ} (hn : n ≠ 0) (hφψ : φ ≫ ψ = mulBy A n)
  (hψφ : ψ ≫ φ = mulBy B n)

include hn hφψ hψφ in
/-- For isogenous `A` and `B`, left multiplication on `End (A × B)` by `a ∈ End A` has twice the
regular trace of `a` in `End A`. -/
private lemma trace_mulLeft_corner_fst (a : End A) :
    trace ℤ (End (prod A B)) (mulLeft ℤ ((prod.endLinearEquiv A B).symm ((a, 0), (0, 0)))) =
      2 * trace ℤ (End A) (mulLeft ℤ a) := by
  rw [trace_mulLeft_endLinearEquiv_symm_fst, postcomp,
    trace_rightComp_eq_trace_mulLeft hφψ hψφ hn, two_mul]

include hn hφψ hψφ in
/-- For isogenous `A` and `B`, left multiplication on `End (A × B)` by `d ∈ End B` has twice the
regular trace of `d` in `End B`. -/
private lemma trace_mulLeft_corner_snd (d : End B) :
    trace ℤ (End (prod A B)) (mulLeft ℤ ((prod.endLinearEquiv A B).symm ((0, d), (0, 0)))) =
      2 * trace ℤ (End B) (mulLeft ℤ d) := by
  rw [trace_mulLeft_endLinearEquiv_symm_snd, postcomp,
    trace_rightComp_eq_trace_mulLeft hψφ hφψ hn, two_mul]

include hn hφψ hψφ in
/-- On the block `End A` of `End (A × B)`, the regular trace form is twice that of `End A`. -/
private lemma regularTraceForm_corner_fst (x y : End A) :
    regularTraceForm ℤ (End (prod A B)) ((prod.endLinearEquiv A B).symm ((x, 0), (0, 0)))
      ((prod.endLinearEquiv A B).symm ((y, 0), (0, 0))) = 2 * regularTraceForm ℤ (End A) x y := by
  rw [regularTraceForm_apply_eq_trace_mulLeft, regularTraceForm_apply_eq_trace_mulLeft,
    symm_mul_symm, prod.endLinearEquiv_mul]
  simpa using trace_mulLeft_corner_fst hn hφψ hψφ (x * y)

include hn hφψ hψφ in
/-- On the block `End B` of `End (A × B)`, the regular trace form is twice that of `End B`. -/
private lemma regularTraceForm_corner_snd (x y : End B) :
    regularTraceForm ℤ (End (prod A B)) ((prod.endLinearEquiv A B).symm ((0, x), (0, 0)))
      ((prod.endLinearEquiv A B).symm ((0, y), (0, 0))) = 2 * regularTraceForm ℤ (End B) x y := by
  rw [regularTraceForm_apply_eq_trace_mulLeft, regularTraceForm_apply_eq_trace_mulLeft,
    symm_mul_symm, prod.endLinearEquiv_mul]
  simpa using trace_mulLeft_corner_snd hn hφψ hψφ (x * y)

include hn hφψ hψφ in
/-- The regular trace form of `End (A × B)` pairs the blocks `Hom(B, A)` and `Hom(A, B)` by twice
the composition trace pairing in `End A`. -/
private lemma regularTraceForm_corner_hom (u : Additive (B ⟶ A)) (v : Additive (A ⟶ B)) :
    regularTraceForm ℤ (End (prod A B)) ((prod.endLinearEquiv A B).symm ((0, 0), (u, 0)))
      ((prod.endLinearEquiv A B).symm ((0, 0), (0, v))) = 2 * compTracePairing A B u v := by
  rw [regularTraceForm_apply_eq_trace_mulLeft, compTracePairing_apply, symm_mul_symm,
    prod.endLinearEquiv_mul]
  simpa using trace_mulLeft_corner_fst hn hφψ hψφ (compEnd A B u v)

include hn hφψ hψφ in
/-- The regular trace form of `End (A × B)` pairs the blocks `Hom(A, B)` and `Hom(B, A)` by twice
the composition trace pairing in `End B`. -/
private lemma regularTraceForm_corner_hom' (u : Additive (B ⟶ A)) (v : Additive (A ⟶ B)) :
    regularTraceForm ℤ (End (prod A B)) ((prod.endLinearEquiv A B).symm ((0, 0), (0, v)))
      ((prod.endLinearEquiv A B).symm ((0, 0), (u, 0))) = 2 * compTracePairing B A v u := by
  rw [regularTraceForm_apply_eq_trace_mulLeft, compTracePairing_apply, symm_mul_symm,
    prod.endLinearEquiv_mul]
  simpa using trace_mulLeft_corner_snd hn hφψ hψφ (compEnd B A v u)

end QuasiInverse

end Trace

/-! ### The discriminant of `End (A × B)` -/

section Discriminant

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
  [DecidableEq μ]

/-- The concatenation of families in the four blocks of `End (A × B)`. -/
private abbrev blockFamily (a : ι → End A) (d : κ → End B) (u : μ → Additive (B ⟶ A))
    (v : μ → Additive (A ⟶ B)) : (ι ⊕ κ) ⊕ (μ ⊕ μ) → End (prod A B) :=
  Sum.elim (Sum.elim (fun i ↦ (prod.endLinearEquiv A B).symm ((a i, 0), (0, 0)))
      (fun i ↦ (prod.endLinearEquiv A B).symm ((0, d i), (0, 0))))
    (Sum.elim (fun i ↦ (prod.endLinearEquiv A B).symm ((0, 0), (u i, 0)))
      (fun i ↦ (prod.endLinearEquiv A B).symm ((0, 0), (0, v i))))

/-- The Peirce block formula for families in the four blocks of `End (A × B)`, with respect to the
idempotents projecting onto the two factors. All traces are taken on `End (A × B)`. -/
private lemma regularDiscr_blockFamily (a : ι → End A) (d : κ → End B)
    (u : μ → Additive (B ⟶ A)) (v : μ → Additive (A ⟶ B)) :
    regularDiscr ℤ (blockFamily a d u v) = (-1) ^ Fintype.card μ *
      regularDiscr ℤ (fun i ↦ (prod.endLinearEquiv A B).symm ((a i, 0), (0, 0))) *
      regularDiscr ℤ (fun i ↦ (prod.endLinearEquiv A B).symm ((0, d i), (0, 0))) *
      (Matrix.of fun i j ↦ regularTraceForm ℤ (End (prod A B))
        ((prod.endLinearEquiv A B).symm ((0, 0), (u i, 0)))
        ((prod.endLinearEquiv A B).symm ((0, 0), (0, v j)))).det ^ 2 :=
  regularDiscr_peirce (e := (prod.endLinearEquiv A B).symm ((1, 0), (0, 0)))
    (f := (prod.endLinearEquiv A B).symm ((0, 1), (0, 0)))
    ((prod.endLinearEquiv A B).injective (by simp [prod.endLinearEquiv_mul]))
    ((prod.endLinearEquiv A B).injective (by simp [prod.endLinearEquiv_mul])) _ _ _ _
    (fun _ ↦ (prod.endLinearEquiv A B).injective (by simp [prod.endLinearEquiv_mul]))
    (fun _ ↦ (prod.endLinearEquiv A B).injective (by simp [prod.endLinearEquiv_mul]))
    (fun _ ↦ (prod.endLinearEquiv A B).injective (by simp [prod.endLinearEquiv_mul]))
    (fun _ ↦ (prod.endLinearEquiv A B).injective (by simp [prod.endLinearEquiv_mul]))

/-- Suppose homomorphisms `φ : A ⟶ B` and `ψ : B ⟶ A` compose both ways to multiplication by
`n ≠ 0`. Then the regular discriminant of a family concatenated from families `a`, `d`, `u` and `v`
in the four blocks `End A`, `End B`, `Hom(B, A)` and `Hom(A, B)` of `End (A × B)` is, up to a sign
and a power of `2`, the product of the regular discriminants of `a` and `d` and the
cross-discriminant of `u` and `v`. -/
private lemma regularDiscr_basis_blockFamily [Module.Finite ℤ (Additive (B ⟶ A))]
    [Module.Finite ℤ (Additive (A ⟶ B))] {φ : A ⟶ B} {ψ : B ⟶ A} {n : ℤ} (hn : n ≠ 0)
    (hφψ : φ ≫ ψ = mulBy A n) (hψφ : ψ ≫ φ = mulBy B n) (a : ι → End A) (d : κ → End B)
    (u : μ → Additive (B ⟶ A)) (v : μ → Additive (A ⟶ B)) :
    regularDiscr ℤ (blockFamily a d u v) = (-1) ^ Fintype.card μ * 2 ^ Fintype.card ι *
      2 ^ Fintype.card κ * 2 ^ (2 * Fintype.card μ) * (compTracePairing A B).crossDiscr u v *
      regularDiscr ℤ a * regularDiscr ℤ d := by
  have := finite_end_of_finite_hom hφψ hn
  have := finite_end_of_finite_hom hψφ hn
  have hdiscA : regularDiscr ℤ (fun i ↦ (prod.endLinearEquiv A B).symm ((a i, 0), (0, 0))) =
      2 ^ Fintype.card ι * regularDiscr ℤ a := by
    rw [regularDiscr_def, regularDiscr_eq_gramDet, ← LinearMap.BilinForm.gramDet_smul_left,
      LinearMap.BilinForm.gramDet_def]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ by
      simp [regularTraceForm_corner_fst hn hφψ hψφ])
  have hdiscD : regularDiscr ℤ (fun i ↦ (prod.endLinearEquiv A B).symm ((0, d i), (0, 0))) =
      2 ^ Fintype.card κ * regularDiscr ℤ d := by
    rw [regularDiscr_def, regularDiscr_eq_gramDet, ← LinearMap.BilinForm.gramDet_smul_left,
      LinearMap.BilinForm.gramDet_def]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ by
      simp [regularTraceForm_corner_snd hn hφψ hψφ])
  have hdetP : (Matrix.of fun i j ↦ regularTraceForm ℤ (End (prod A B))
      ((prod.endLinearEquiv A B).symm ((0, 0), (u i, 0)))
      ((prod.endLinearEquiv A B).symm ((0, 0), (0, v j)))).det ^ 2 =
      2 ^ (2 * Fintype.card μ) * (compTracePairing A B).crossDiscr u v := by
    rw [← LinearMap.crossDiscr_smul, LinearMap.crossDiscr_def]
    exact congrArg (fun M : Matrix μ μ ℤ ↦ M.det ^ 2) (Matrix.ext fun i j ↦ by
      simp [regularTraceForm_corner_hom hn hφψ hψφ])
  rw [regularDiscr_blockFamily, hdiscA, hdiscD, hdetP]
  ring

/-- **The discriminant of the endomorphism ring of a product of isogenous abelian varieties.**
Let `A` and `B` be isogenous abelian varieties, `m` the rank of `End A`, and take `ℤ`-bases of
`End A`, `End B`, `Hom(B, A)` and `Hom(A, B)`, the last two indexed by the same type. Then the
regular discriminant of every `ℤ`-basis of `End (A × B)` is
`(-1) ^ m * 2 ^ (4 * m) * c * disc (End A) * disc (End B)`, where `c` is the cross-discriminant of
the composition trace pairing `Hom(B, A) × Hom(A, B) → ℤ` on the bases of the homomorphism
groups. All discriminants use the trace of left multiplication on the whole endomorphism ring in
question. -/
theorem regularDiscr_end_prod {φ : A ⟶ B} (hφ : IsIsogeny φ) {ν : Type*} [Fintype ν]
    [DecidableEq ν] (a : Basis ι ℤ (End A)) (d : Basis κ ℤ (End B))
    (u : Basis μ ℤ (Additive (B ⟶ A))) (v : Basis μ ℤ (Additive (A ⟶ B)))
    (c : Basis ν ℤ (End (prod A B))) :
    regularDiscr ℤ c =
      (-1) ^ Fintype.card ι * 2 ^ (4 * Fintype.card ι) * (compTracePairing A B).crossDiscr u v *
        regularDiscr ℤ a * regularDiscr ℤ d := by
  obtain ⟨ψ, hφψ, hψφ⟩ := hφ.exists_comp_eq_mulBy_deg
  have hn : ((deg φ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (deg_pos hφ).ne'
  have := Module.Finite.of_basis u
  have := Module.Finite.of_basis v
  have := finite_end_of_finite_hom hφψ hn
  have := finite_end_of_finite_hom hψφ hn
  -- All four blocks have the same rank.
  have hμι : Fintype.card μ = Fintype.card ι := by
    rw [← finrank_eq_card_basis u, ← finrank_eq_card_basis a]
    exact finrank_hom_eq_finrank_end hφψ hψφ hn
  have hμκ : Fintype.card μ = Fintype.card κ := by
    rw [← finrank_eq_card_basis v, ← finrank_eq_card_basis d]
    exact finrank_hom_eq_finrank_end hψφ hφψ hn
  -- The bases of the four blocks give a basis `w` of `End (A × B)`; any two `ℤ`-bases have the
  -- same regular discriminant.
  let w := ((a.prod d).prod (u.prod v)).map (prod.endLinearEquiv A B).symm
  have hw : ⇑w = blockFamily a d u v := by
    funext x
    rcases x with (i | i) | (i | i) <;> simp [w, Prod.mk_zero_zero]
  rw [← regularDiscr_eq_regularDiscr (w.reindex (w.indexEquiv c)) c, Basis.coe_reindex,
    regularDiscr_reindex, hw, regularDiscr_basis_blockFamily hn hφψ hψφ, ← hμκ, hμι]
  ring

end Discriminant

/-! ### Symmetry and the self-pairing -/

section Symmetry

open LinearMap (mulLeft trace)

/-- **Reversing the composition trace pairing.** Let `A` and `B` be isogenous abelian varieties,
with `End A` finitely generated. For `u : B ⟶ A` and `v : A ⟶ B`, the regular trace
of `v ∘ u` in `End B` equals the regular trace of `u ∘ v` in `End A`. -/
theorem compTracePairing_flip [Module.Finite ℤ (End A)] {φ : A ⟶ B} (hφ : IsIsogeny φ) :
    (compTracePairing B A).flip = compTracePairing A B := by
  obtain ⟨ψ, hφψ, hψφ⟩ := hφ.exists_comp_eq_mulBy_deg
  have hn : ((deg φ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (deg_pos hφ).ne'
  have := finite_hom_of_finite_end hψφ hn
  have := finite_hom_of_finite_end' hψφ hn
  have := finite_end_of_finite_hom hψφ hn
  -- Both sides are half the regular trace on `End (A × B)` of the two products of the
  -- off-diagonal blocks, which agree by symmetry of the regular trace form.
  refine LinearMap.ext₂ fun u v ↦ mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  rw [LinearMap.flip_apply, ← regularTraceForm_corner_hom' hn hφψ hψφ,
    ← regularTraceForm_corner_hom hn hφψ hψφ]
  exact (regularTraceForm_isSymm ℤ _).eq _ _

/-- **The cross-discriminant is symmetric in `A` and `B`.** For isogenous abelian varieties `A`
and `B` with `End A` finitely generated, the cross-discriminant of families `u` in `Hom(B, A)` and
`v` in `Hom(A, B)` is the same whether the traces are taken in `End A` or in `End B`. -/
theorem crossDiscr_compTracePairing_comm [Module.Finite ℤ (End A)] {φ : A ⟶ B}
    (hφ : IsIsogeny φ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (u : ι → Additive (B ⟶ A)) (v : ι → Additive (A ⟶ B)) :
    (compTracePairing B A).crossDiscr v u = (compTracePairing A B).crossDiscr u v := by
  rw [← compTracePairing_flip hφ, LinearMap.crossDiscr_flip]

/-- On endomorphisms, the composition trace pairing is the regular trace form of `End A`. -/
lemma compTracePairing_self_apply (u v : Additive (A ⟶ A)) :
    compTracePairing A A u v =
      regularTraceForm ℤ (End A) (End.ofHom u.toMul) (End.ofHom v.toMul) := by
  rw [compTracePairing_apply, regularTraceForm_apply_eq_trace_mulLeft]
  congr 2
  exact End.ext (by simp)

/-- **The self cross-discriminant.** The cross-discriminant of the composition trace pairing of
`A` with itself, on a family `b` of endomorphisms used on both sides, is the square of the regular
discriminant of `b`. -/
theorem crossDiscr_compTracePairing_self {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → End A) :
    (compTracePairing A A).crossDiscr (fun i ↦ Additive.ofMul (b i).toHom)
      (fun i ↦ Additive.ofMul (b i).toHom) = regularDiscr ℤ b ^ 2 := by
  rw [LinearMap.crossDiscr_def, regularDiscr_def]
  simp only [compTracePairing_self_apply, toMul_ofMul, End.ofHom_toHom]

end Symmetry

end

end TauCeti.AlgebraicGeometry.AbelianVariety
