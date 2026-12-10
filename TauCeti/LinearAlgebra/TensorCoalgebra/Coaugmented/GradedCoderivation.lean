/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.Algebra.Ring.NegOnePow
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Basic
public import TauCeti.LinearAlgebra.TensorCoalgebra.GradedCoderivation

/-!
# Graded coderivations of the coaugmented tensor coalgebra

`TauCeti.LinearAlgebra.TensorCoalgebra.GradedCoderivation` packages the `q`-twisted co-Leibniz
rule for the reduced tensor coalgebra `T = ⨁_{n ≥ 1} M^{⊗ n}`.  The coaugmented tensor coalgebra
`TauCeti.TensorWords = ⨆_{n ≥ 0} M^{⊗ n}` adds the empty word, and the module and bimodule theories
need `b` there as well, because a coderivation over `b` of a cofree comodule cuts a word at its two
ends as well.  This file provides the coaugmented counterpart: the total-letter-degree pieces, the
compatibility of the letterwise maps of both presentations, and the `q`-twisted co-Leibniz identity
of an endomorphism of tensor words.

As in the reduced case the sign is carried by the letterwise extension of the Koszul twist, which
on the degree-`D` piece is scalar multiplication by `(-1)^(q * D)` and fixes the empty word, so the
identity takes the sign-free shape

`Δ ∘ b = (b ⊗ 1) ∘ Δ + (1 ⊗ b) ∘ (τ ⊗ 1) ∘ Δ`

in which `τ = TensorWords.map (InternalGrading.koszulTwist G q)` acts on the left half of every cut;
the letterwise maps themselves are in `TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Basic`,
which also shows that this `τ` restricts to the reduced twist on the words of positive length.
Homogeneity of `b` in the total letter degree is a separate condition, recorded by
`TauCeti.TensorWords.gradedPiece`; the predicate `TensorWords.IsGradedCoderivation G q` is the
`q`-twisted co-Leibniz condition alone, and it depends only on the parity of `q`.

## Main definitions

* `TauCeti.TensorWords.gradedPiece`: the words whose letters have total degree `D`.
* `TauCeti.TensorWords.IsGradedCoderivation`: the `q`-twisted co-Leibniz identity of an endomorphism
  of tensor words.

## Main results

* `TauCeti.TensorWords.iSup_gradedPiece_eq_top`: the total-degree pieces span the coaugmented
  tensor coalgebra, so an identity of linear maps out of tensor words may be checked piecewise.
* `TauCeti.TensorWords.mem_gradedPiece_of_reducedInclusion`: the total-degree pieces of the
  reduced tensor coalgebra embed into the coaugmented ones.
* `TauCeti.TensorWords.map_koszulTwist_apply_of_mem`: on the degree-`D` piece the letterwise Koszul
  twist is scalar multiplication by `(-1) ^ (q * D)`.

Getzler--Jones, Sections 1--2, and Keller, Section 3.6, supply the suspended bar convention these
identities encode.
-/

public section

open scoped BigOperators DirectSum TensorProduct

universe uR uM

namespace TauCeti

namespace TensorWords

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommGroup M] [Module R M]

/-! ### The grading by total letter degree -/

/-- The words of total degree `D`: the span of the pure tensor words whose letters lie in
homogeneous pieces the degrees of which add up to `D`. -/
noncomputable def gradedPiece (G : InternalGrading R M ℤ) (D : ℤ) :
    Submodule R (TensorWords R M) :=
  Submodule.span R {z | ∃ (n : ℕ) (𝒟 : Fin n → ℤ) (x : Fin n → M),
    (∀ i, x i ∈ G.piece (𝒟 i)) ∧ (∑ i, 𝒟 i) = D ∧
      z = of R M n (PiTensorProduct.tprod R x)}

/-- Induction on membership in `gradedPiece`: a consumer may apply this in place of
`Submodule.span_induction`, whose span is sealed behind the definition. -/
theorem gradedPiece_induction {G : InternalGrading R M ℤ} {D : ℤ}
    {motive : TensorWords R M → Prop} {z : TensorWords R M}
    (hz : z ∈ gradedPiece G D)
    (mem : ∀ (n : ℕ) (𝒟 : Fin n → ℤ) (x : Fin n → M),
      (∀ i, x i ∈ G.piece (𝒟 i)) → (∑ i, 𝒟 i) = D →
        motive (of R M n (PiTensorProduct.tprod R x)))
    (zero : motive 0)
    (add : ∀ u v, u ∈ gradedPiece G D → v ∈ gradedPiece G D → motive u → motive v →
      motive (u + v))
    (smul : ∀ (a : R) u, u ∈ gradedPiece G D → motive u → motive (a • u)) :
    motive z := by
  induction hz using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨n, 𝒟, x, hx, hD, rfl⟩ := hw
    exact mem n 𝒟 x hx hD
  | zero => exact zero
  | add u v hu hv ihu ihv => exact add u v hu hv ihu ihv
  | smul a u hu ih => exact smul a u hu ih

/-- A pure tensor word of homogeneous letters of degrees `𝒟 i` lies in the graded piece of total
degree `∑ i, 𝒟 i`. -/
theorem mem_gradedPiece_of_tprod (G : InternalGrading R M ℤ) {n : ℕ}
    (x : Fin n → M) (𝒟 : Fin n → ℤ) (h𝒟 : ∀ i, x i ∈ G.piece (𝒟 i)) :
    of R M n (PiTensorProduct.tprod R x) ∈ gradedPiece G (∑ i, 𝒟 i) :=
  Submodule.subset_span ⟨n, 𝒟, x, h𝒟, rfl, rfl⟩

/-- The total-degree pieces span the coaugmented tensor words.  In particular, an equality of
linear maps out of tensor words may be checked separately on these pieces. -/
theorem iSup_gradedPiece_eq_top (G : InternalGrading R M ℤ) :
    ⨆ D : ℤ, gradedPiece G D = ⊤ := by
  classical
  apply le_antisymm le_top
  rw [← iSup_range_of R M]
  refine iSup_le fun n ↦ ?_
  rintro z ⟨z, rfl⟩
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r x =>
      rw [map_smul]
      apply Submodule.smul_mem
      let support : Fin n → Finset ℤ := fun i ↦ (DirectSum.decompose G.piece (x i)).support
      let component : (i : Fin n) → ℤ → M :=
        fun i p ↦ DirectSum.decompose G.piece (x i) p
      have hx (i : Fin n) : ∑ p ∈ support i, component i p = x i := by
        exact DirectSum.sum_support_decompose G.piece (x i)
      have htuple :
          PiTensorProduct.tprod R x =
            ∑ degree ∈ Fintype.piFinset support,
              PiTensorProduct.tprod R (fun i ↦ component i (degree i)) := by
        rw [← (PiTensorProduct.tprod R).map_sum_finset]
        congr 1
        funext i
        exact (hx i).symm
      rw [htuple, map_sum]
      refine Submodule.sum_mem _ fun degree _hdegree ↦ ?_
      refine Submodule.mem_iSup_of_mem (∑ i, degree i) ?_
      apply mem_gradedPiece_of_tprod G
      intro i
      exact (DirectSum.decompose G.piece (x i) (degree i)).property
  | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy

/-- On the total-degree-`D` piece of tensor words, applying the Koszul twist to every letter is
scalar multiplication by `(-1) ^ (q * D)`. -/
theorem map_koszulTwist_apply_of_mem (G : InternalGrading R M ℤ) {D : ℤ}
    {z : TensorWords R M} (hz : z ∈ gradedPiece G D) (q : ℤ) :
    map (G.koszulTwist q) z = (((q * D).negOnePow : ℤ) : R) • z := by
  refine gradedPiece_induction
    (motive := fun z ↦ map (G.koszulTwist q) z = (((q * D).negOnePow : ℤ) : R) • z) hz
    ?_ (by simp) ?_ ?_
  · intro n degree x hx hD
    rw [map_of_tprod]
    have htuple : (fun i ↦ G.koszulTwist q (x i)) =
        fun i ↦ ((((q * degree i).negOnePow : ℤ) : R) • x i) := by
      funext i
      exact G.koszulTwist_apply_of_mem (hx i) q
    have hsign :
        (((q * ∑ i, degree i).negOnePow : ℤ) : R) =
          ∏ i, (((q * degree i).negOnePow : ℤ) : R) := by
      simp only [← negOnePowCast_eq_intCast, Finset.mul_sum, negOnePowCast_sum]
    rw [htuple, (PiTensorProduct.tprod R).map_smul_univ]
    simp only [RingHom.id_apply]
    rw [map_smul, ← hD, ← hsign]
  · intro u v _ _ hu hv
    simp only [map_add, hu, hv, smul_add]
  · intro c u _ hu
    simp only [map_smul, hu, smul_smul, mul_comm]

/-- A word of the reduced tensor coalgebra is a coaugmented word of the same total degree, so the
reduced degree pieces embed into the coaugmented ones. -/
theorem mem_gradedPiece_of_reducedInclusion {G : InternalGrading R M ℤ} {D : ℤ}
    {w : ReducedTensorWords R M} (hw : w ∈ ReducedTensorWords.gradedPiece G D) :
    reducedInclusion R M w ∈ gradedPiece G D := by
  refine ReducedTensorWords.gradedPiece_induction
    (motive := fun w ↦ reducedInclusion R M w ∈ gradedPiece G D) hw ?_ ?_ ?_
  · intro n hn 𝒟 x hx hD
    rw [reducedInclusion_of]
    rw [← hD]
    exact mem_gradedPiece_of_tprod G x 𝒟 hx
  · intro u v _ _ hu hv
    rw [map_add]
    exact add_mem hu hv
  · intro c u _ hu
    rw [map_smul]
    exact Submodule.smul_mem _ _ hu

/-- The first `n` letters of a natural-indexed family of homogeneous letters form a coaugmented
word in the graded piece of their total degree. -/
theorem reducedInclusion_of_tprod_mem_gradedPiece (G : InternalGrading R M ℤ) {n : ℕ} (hn : 0 < n)
    (x : ℕ → M) (𝒟 : ℕ → ℤ) (hx : ∀ i < n, x i ∈ G.piece (𝒟 i)) :
    reducedInclusion R M (ReducedTensorWords.of R M ⟨n, hn⟩
      (PiTensorProduct.tprod R fun j : Fin n ↦ x j)) ∈
        gradedPiece G (∑ i ∈ Finset.range n, 𝒟 i) := by
  rw [reducedInclusion_of, ← Fin.sum_univ_eq_sum_range]
  exact mem_gradedPiece_of_tprod G _ (fun j : Fin n ↦ 𝒟 j) fun j ↦ hx j j.isLt

/-- Deleting the empty word preserves total letter degree. -/
theorem isHomogeneous_reducedProjection (G : InternalGrading R M ℤ) :
    LinearMap.IsHomogeneous (reducedProjection R M) (gradedPiece G)
      (ReducedTensorWords.gradedPiece G) 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro D w hw
  rw [add_zero]
  refine gradedPiece_induction
    (motive := fun w ↦ reducedProjection R M w ∈ ReducedTensorWords.gradedPiece G D)
    hw ?_ ?_ ?_ ?_
  · intro n d x hx hd
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [reducedProjection_of_of_pos, ← hd]
      exact ReducedTensorWords.mem_gradedPiece_of_tprod G hn x d hx
  · simp
  · intro x y _ _ hx hy
    simpa only [map_add] using add_mem hx hy
  · intro r x _ hx
    simpa only [map_smul] using Submodule.smul_mem _ r hx

/-! ### The `q`-twisted co-Leibniz identity -/

/-- A `q`-twisted co-Leibniz condition on an endomorphism `b` of the coaugmented tensor coalgebra:
the co-Leibniz rule with the Koszul sign of the left cut half,

`Δ ∘ b = (b ⊗ 1) ∘ Δ + (1 ⊗ b) ∘ (τ ⊗ 1) ∘ Δ`,

in which `τ = TensorWords.map (InternalGrading.koszulTwist G q)` is the letterwise extension of the
Koszul twist and acts on the left half of every cut, exactly as in
`TauCeti.ReducedTensorWords.IsGradedCoderivation`.  This is only the twisted co-Leibniz condition,
not a homogeneity requirement on `b`; degree-`q` homogeneity in the total letter degree is separate
and is recorded by `TauCeti.TensorWords.gradedPiece`.  Nor does the condition itself require `b` to
annihilate the empty word: the extensions by zero on the empty word of *reduced* coderivations,
such as `TauCeti.AInfinityAlgebra.coaugmentedBarDifferential`, satisfy it, by
`TauCeti.TensorWords.isGradedCoderivation_extendReduced`. -/
def IsGradedCoderivation (G : InternalGrading R M ℤ) (q : ℤ)
    (b : TensorWords R M →ₗ[R] TensorWords R M) : Prop :=
  deconcatenation R M ∘ₗ b =
    LinearMap.rTensor (TensorWords R M) b ∘ₗ deconcatenation R M +
      (LinearMap.lTensor (TensorWords R M) b ∘ₗ
          LinearMap.rTensor (TensorWords R M)
            (map (InternalGrading.koszulTwist G q))) ∘ₗ
        deconcatenation R M

variable {G : InternalGrading R M ℤ} {q : ℤ} {b : TensorWords R M →ₗ[R] TensorWords R M}

/-- The co-Leibniz identity of a graded coderivation, as a reusable `Iff`: this exposes the body of
the predicate to consumers in other modules, for which the definition's body is not exposed. -/
theorem isGradedCoderivation_iff :
    IsGradedCoderivation G q b ↔
      (deconcatenation R M ∘ₗ b =
        LinearMap.rTensor (TensorWords R M) b ∘ₗ deconcatenation R M +
          (LinearMap.lTensor (TensorWords R M) b ∘ₗ
              LinearMap.rTensor (TensorWords R M)
                (map (InternalGrading.koszulTwist G q))) ∘ₗ
            deconcatenation R M) :=
  Iff.rfl

/-- The co-Leibniz identity of a graded coderivation, applied to an element. -/
theorem IsGradedCoderivation.deconcatenation_apply (hb : IsGradedCoderivation G q b)
    (z : TensorWords R M) :
    deconcatenation R M (b z) =
      LinearMap.rTensor (TensorWords R M) b (deconcatenation R M z) +
        LinearMap.lTensor (TensorWords R M) b
          (LinearMap.rTensor (TensorWords R M)
            (map (InternalGrading.koszulTwist G q)) (deconcatenation R M z)) := by
  have h := congrArg (fun f : _ →ₗ[_] _ => f z) (isGradedCoderivation_iff.mp hb)
  simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply] using h

/-- The counit vanishes on every value of a signed coderivation. -/
theorem IsGradedCoderivation.counit_apply (hb : IsGradedCoderivation G q b)
    (w : TensorWords R M) : counit R M (b w) = 0 := by
  let e := counit R M
  let E := TensorProduct.map e e
  let repr := Coalgebra.Repr.arbitrary R w
  have he (z : TensorWords R M) :
      E (deconcatenation R M z) = e z ⊗ₜ[R] (1 : R) := by
    have h := Coalgebra.sum_map_tmul_counit_eq e z
      (repr := Coalgebra.Repr.arbitrary R z)
    rw [← comul_eq_deconcatenation,
      ← (Coalgebra.Repr.arbitrary R z).eq]
    simpa only [E, e, map_sum, TensorProduct.map_tmul, counit_eq_counit] using h
  have hl : E (LinearMap.rTensor (TensorWords R M) b (deconcatenation R M w)) =
      e (b w) ⊗ₜ[R] (1 : R) := by
    have h := Coalgebra.sum_map_tmul_counit_eq (e ∘ₗ b) w (repr := repr)
    rw [← comul_eq_deconcatenation, ← repr.eq]
    simpa only [E, e, map_sum, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
      LinearMap.comp_apply, counit_eq_counit] using h
  have ht (z : TensorWords R M) : e (map (G.koszulTwist q) z) = e z :=
    LinearMap.congr_fun (counit_comp_map (G.koszulTwist q)) z
  have hr : E (LinearMap.lTensor (TensorWords R M) b
      (LinearMap.rTensor (TensorWords R M) (map (G.koszulTwist q))
        (deconcatenation R M w))) = (1 : R) ⊗ₜ[R] e (b w) := by
    have h := Coalgebra.sum_counit_tmul_map_eq (e ∘ₗ b) w (repr := repr)
    rw [← comul_eq_deconcatenation, ← repr.eq]
    simpa only [E, map_sum, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, ht, e, counit_eq_counit, LinearMap.comp_apply] using h
  have h := congrArg (fun z ↦ TensorProduct.lid R R (E z))
    (hb.deconcatenation_apply w)
  simp only [map_add, he, hl, hr, TensorProduct.lid_tmul, smul_eq_mul,
    mul_one, one_mul] at h
  exact (add_eq_left.mp h.symm)

/-- The counit composed with a signed coderivation is zero. -/
theorem IsGradedCoderivation.counit_comp (hb : IsGradedCoderivation G q b) :
    counit R M ∘ₗ b = 0 :=
  LinearMap.ext hb.counit_apply

/-- The zero endomorphism is a signed coderivation. -/
theorem isGradedCoderivation_zero :
    IsGradedCoderivation G q (0 : TensorWords R M →ₗ[R] TensorWords R M) :=
  isGradedCoderivation_iff.2 (by simp)

/-- A sum of signed coderivations is a signed coderivation. -/
theorem IsGradedCoderivation.add {b' : TensorWords R M →ₗ[R] TensorWords R M}
    (hb : IsGradedCoderivation G q b) (hb' : IsGradedCoderivation G q b') :
    IsGradedCoderivation G q (b + b') := by
  rw [isGradedCoderivation_iff] at hb hb' ⊢
  rw [LinearMap.comp_add, hb, hb', LinearMap.rTensor_add, LinearMap.lTensor_add,
    LinearMap.add_comp, LinearMap.add_comp, LinearMap.add_comp]
  abel

/-- A difference of signed coderivations is a signed coderivation. -/
theorem IsGradedCoderivation.sub {b' : TensorWords R M →ₗ[R] TensorWords R M}
    (hb : IsGradedCoderivation G q b) (hb' : IsGradedCoderivation G q b') :
    IsGradedCoderivation G q (b - b') := by
  -- Subtraction does not unify on the tensor square, so add the rule for `b'` to both sides and
  -- recombine `(b - b') + b' = b`.
  have hbb : b - b' + b' = b := sub_add_cancel b b'
  rw [isGradedCoderivation_iff]
  refine LinearMap.ext fun w ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply]
  rw [LinearMap.sub_apply, map_sub, sub_eq_iff_eq_add, hb.deconcatenation_apply,
    hb'.deconcatenation_apply, add_add_add_comm, ← LinearMap.add_apply, ← LinearMap.add_apply,
    ← LinearMap.rTensor_add, ← LinearMap.lTensor_add, hbb]

end TensorWords

end TauCeti
