/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Bimodule.ForgetGrading
public import TauCeti.Algebra.Homology.AInfinity.Bimodule.Taylor
public import TauCeti.Algebra.Homology.AInfinity.Module.Right.OfUngraded

/-!
# Integer gradings of ungraded `A∞` bimodules in characteristic two

Over a ring of characteristic two, a `ℤ`-graded `A∞` bimodule over nonunital DG algebras
`(A, dA)` on the left and `(B, dB)` on the right forgets to an ungraded `A∞` bimodule, a type `AA`
bimodule, with the same operations (`TauCeti.AInfinityBimodule.toUngradedAInfinityBimodule`). This
file constructs the converse. An ungraded `A∞` bimodule `Mm` is **integer graded** by a family
`ℳ : ℤ → Submodule R M` over gradings `𝒜` of `A` and `ℬ` of `B`
(`TauCeti.UngradedAInfinityBimodule.IsIntGraded`) when its operation `m_{i,1,j}` has cohomological
degree `1 - i - j`: for `aₖ` of degrees `dₖ`, `x` of degree `p` and `bₖ` of degrees `eₖ`,
`m_{i,1,j}(a₁, …, aᵢ, x, b₁, …, bⱼ)` has degree `d₁ + ⋯ + dᵢ + p + e₁ + ⋯ + eⱼ + 1 - i - j`.
When `ℳ` is the family of pieces of an internal grading `G` of `M`, the same operations are then
those of a `ℤ`-graded `A∞` bimodule of Tau Ceti's general theory
(`TauCeti.UngradedAInfinityBimodule.toAInfinityBimodule`).

The bimodule is built from its Taylor map (`TauCeti.AInfinityBimodule.ofTaylor`), the operation
`m_{i,1,j}` on the summand `A^{⊗ i} ⊗ M ⊗ B^{⊗ j}` of the bar bicomodule. In characteristic two
every Koszul twist of the suspension is the identity, so the integer grading says that this map has
degree one (`TauCeti.AInfinityBimodule.isHomogeneous_of_tmul_of_tprod_mem`), and on pure words the
coderivation it generates, followed by the Taylor map, gives exactly the terms of the ungraded
relation (`TauCeti.AInfinityBimodule.apply_gradedCoderiv_tmul_of_tprod_of_charTwo`): the
square-zero law is the ungraded relation.

The two constructions are inverse to each other
(`TauCeti.UngradedAInfinityBimodule.toUngradedAInfinityBimodule_toAInfinityBimodule` and
`TauCeti.AInfinityBimodule.toAInfinityBimodule_toUngradedAInfinityBimodule`), and the operations of
a `ℤ`-graded bimodule are integer graded by its grading
(`TauCeti.AInfinityBimodule.isIntGraded_toUngradedAInfinityBimodule`). So in characteristic two the
`ℤ`-graded `A∞` bimodules over `(A, dA)` and `(B, dB)` with a fixed grading `G` are exactly the type
`AA` bimodules over them which are integer graded by `G`
(`TauCeti.AInfinityBimodule.ungradedEquiv`).
This is the two-sided counterpart of `TauCeti.AInfinityRightModule.ungradedEquiv`, to which it
restricts on the operations with no left input
(`TauCeti.UngradedAInfinityBimodule.IsIntGraded.toRightModule`). Through it, a type `AA` bimodule
of bordered Floer theory carrying an integer grading becomes a bimodule of the general theory, to
which its Taylor maps, bar constructions and morphism complexes then apply.

## Main definitions

* `TauCeti.UngradedAInfinityBimodule.IsIntGraded`: the operation `m_{i,1,j}` of an ungraded `A∞`
  bimodule has cohomological degree `1 - i - j` for integer gradings of the bimodule and of the two
  algebras.
* `TauCeti.UngradedAInfinityBimodule.toAInfinityBimodule`: in characteristic two, an ungraded `A∞`
  bimodule integer graded by an internal grading, as a `ℤ`-graded `A∞` bimodule.
* `TauCeti.AInfinityBimodule.ungradedEquiv`: in characteristic two, the `ℤ`-graded `A∞` bimodules
  with a fixed grading are the ungraded bimodules integer graded by it.

## Main results

* `TauCeti.UngradedAInfinityBimodule.toAInfinityBimodule_m`: the operations of the graded bimodule
  are those of the ungraded bimodule.
* `TauCeti.UngradedAInfinityBimodule.toUngradedAInfinityBimodule_toAInfinityBimodule` and
  `TauCeti.AInfinityBimodule.toAInfinityBimodule_toUngradedAInfinityBimodule`: the two
  constructions are inverse to each other.
* `TauCeti.AInfinityBimodule.isIntGraded_toUngradedAInfinityBimodule`: the operations of a
  `ℤ`-graded bimodule are integer graded by its grading.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2 (type `AA` bimodules over `𝔽₂`, with
  and without gradings).
* B. Keller, *Introduction to A-infinity algebras and modules*, Homology Homotopy Appl. **3**
  (2001), 1–35, Sections 4–5 (`ℤ`-graded `A∞` modules and bimodules and their sign conventions).
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M]

namespace UngradedAInfinityBimodule

/-! ### Integer gradings -/

section IsIntGraded

variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}

/-- An ungraded `A∞` bimodule, left over `A` and right over `B`, is **integer graded** by
`ℳ : ℤ → Submodule R M` over the gradings `𝒜` of `A` and `ℬ` of `B` when its operation
`m_{i,1,j}` has cohomological degree `1 - i - j`: for left inputs `aₖ` of degrees `dₖ`, `x` of
degree `p` and right inputs `bₖ` of degrees `eₖ`, `m_{i,1,j}(a₁, …, aᵢ, x, b₁, …, bⱼ)` has degree
`d₁ + ⋯ + dᵢ + p + e₁ + ⋯ + eⱼ + 1 - i - j`. So `m_{0,1,0}` raises the degree by one and `m_{1,1,0}`
and `m_{0,1,1}` are graded actions. This is the two-sided counterpart of
`TauCeti.UngradedAInfinityRightModule.IsIntGraded`. -/
def IsIntGraded (Mm : UngradedAInfinityBimodule dA dB M) (𝒜 : ℤ → Submodule R A)
    (ℬ : ℤ → Submodule R B) (ℳ : ℤ → Submodule R M) : Prop :=
  ∀ (i j : ℕ) (d : Fin i → ℤ) (a : Fin i → A) (p : ℤ) (x : M) (e : Fin j → ℤ) (b : Fin j → B),
    (∀ k, a k ∈ 𝒜 (d k)) → x ∈ ℳ p → (∀ k, b k ∈ ℬ (e k)) →
      Mm.act i j a b x ∈ ℳ ((∑ k, d k) + p + (∑ k, e k) + (1 - i - j))

variable {Mm : UngradedAInfinityBimodule dA dB M} {𝒜 : ℤ → Submodule R A}
  {ℬ : ℤ → Submodule R B} {ℳ : ℤ → Submodule R M}

/-- The definition of an integer graded `A∞` bimodule, unfolded. -/
theorem isIntGraded_iff : Mm.IsIntGraded 𝒜 ℬ ℳ ↔
    ∀ (i j : ℕ) (d : Fin i → ℤ) (a : Fin i → A) (p : ℤ) (x : M) (e : Fin j → ℤ) (b : Fin j → B),
      (∀ k, a k ∈ 𝒜 (d k)) → x ∈ ℳ p → (∀ k, b k ∈ ℬ (e k)) →
        Mm.act i j a b x ∈ ℳ ((∑ k, d k) + p + (∑ k, e k) + (1 - i - j)) :=
  Iff.rfl

/-- The operation `m_{i,1,j}` of an integer graded `A∞` bimodule has degree `1 - i - j`. -/
theorem IsIntGraded.act_mem (hMm : Mm.IsIntGraded 𝒜 ℬ ℳ) {i j : ℕ} {d : Fin i → ℤ}
    {a : Fin i → A} {p : ℤ} {x : M} {e : Fin j → ℤ} {b : Fin j → B} (ha : ∀ k, a k ∈ 𝒜 (d k))
    (hx : x ∈ ℳ p) (hb : ∀ k, b k ∈ ℬ (e k)) :
    Mm.act i j a b x ∈ ℳ ((∑ k, d k) + p + (∑ k, e k) + (1 - i - j)) :=
  hMm i j d a p x e b ha hx hb

/-- An integer grading over gradings `𝒜` and `ℬ` of the algebras is an integer grading over any
smaller gradings `𝒜'` and `ℬ'`. -/
theorem IsIntGraded.of_le {𝒜' : ℤ → Submodule R A} {ℬ' : ℤ → Submodule R B}
    (hMm : Mm.IsIntGraded 𝒜 ℬ ℳ) (h𝒜 : ∀ k, 𝒜' k ≤ 𝒜 k) (hℬ : ∀ k, ℬ' k ≤ ℬ k) :
    Mm.IsIntGraded 𝒜' ℬ' ℳ :=
  fun _ _ _ _ _ _ _ _ ha hx hb ↦
    hMm.act_mem (fun k ↦ h𝒜 _ (ha k)) hx (fun k ↦ hℬ _ (hb k))

/-- The differential `m_{0,1,0}` of an integer graded `A∞` bimodule raises the degree by one. -/
theorem IsIntGraded.act_zero_zero_mem (hMm : Mm.IsIntGraded 𝒜 ℬ ℳ) (a : Fin 0 → A)
    (b : Fin 0 → B) {p : ℤ} {x : M} (hx : x ∈ ℳ p) : Mm.act 0 0 a b x ∈ ℳ (p + 1) := by
  simpa using hMm.act_mem (d := Fin.elim0) (e := Fin.elim0) (fun k ↦ k.elim0) hx
    (fun k ↦ k.elim0)

/-- The operation `m_{1,1,0}` of an integer graded `A∞` bimodule is a graded left action. -/
theorem IsIntGraded.act_one_zero_mem (hMm : Mm.IsIntGraded 𝒜 ℬ ℳ) {a : Fin 1 → A} {q : ℤ}
    (ha : a 0 ∈ 𝒜 q) (b : Fin 0 → B) {p : ℤ} {x : M} (hx : x ∈ ℳ p) :
    Mm.act 1 0 a b x ∈ ℳ (q + p) := by
  simpa using hMm.act_mem (i := 1) (d := fun _ ↦ q) (e := Fin.elim0)
    (fun k ↦ by rwa [Subsingleton.elim k 0]) hx (fun k ↦ k.elim0)

/-- The operation `m_{0,1,1}` of an integer graded `A∞` bimodule is a graded right action. -/
theorem IsIntGraded.act_zero_one_mem (hMm : Mm.IsIntGraded 𝒜 ℬ ℳ) (a : Fin 0 → A)
    {b : Fin 1 → B} {q : ℤ} (hb : b 0 ∈ ℬ q) {p : ℤ} {x : M} (hx : x ∈ ℳ p) :
    Mm.act 0 1 a b x ∈ ℳ (p + q) := by
  simpa using hMm.act_mem (j := 1) (d := Fin.elim0) (e := fun _ ↦ q) (fun k ↦ k.elim0) hx
    (fun k ↦ by rwa [Subsingleton.elim k 0])

/-- The underlying right module of an integer graded `A∞` bimodule, its operations with no left
input, is integer graded. -/
theorem IsIntGraded.toRightModule (hMm : Mm.IsIntGraded 𝒜 ℬ ℳ) :
    Mm.toRightModule.IsIntGraded ℬ ℳ := by
  refine UngradedAInfinityRightModule.isIntGraded_iff.2 fun n e b p x hb hx ↦ ?_
  have h := hMm.act_mem (d := Fin.elim0) (a := Fin.elim0) (fun k ↦ k.elim0) hx hb
  rw [toRightModule_act]
  simpa [sub_eq_add_neg, add_assoc] using h

end IsIntGraded

/-! ### The `ℤ`-graded bimodule -/

section ToAInfinityBimodule

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {ℬ : ℤ → Submodule R B} [SetLike.GradedMul ℬ] [DirectSum.Decomposition ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} (Mm : UngradedAInfinityBimodule dA dB M)

/-- For fixed left inputs, the operations with all numbers of right inputs, as one linear map out
of the right tensor words. -/
private noncomputable def rightWordsAct :
    (∀ j, MultilinearMap (RingHom.id R) (fun _ : Fin j ↦ B) (M →ₗ[R] M)) →ₗ[R]
      TensorWords R B →ₗ[R] M →ₗ[R] M :=
  (DFinsupp.lsum R).toLinearMap ∘ₗ
    LinearMap.pi fun j ↦ PiTensorProduct.lift.toLinearMap ∘ₗ LinearMap.proj j

/-- The operations of an ungraded bimodule as a Taylor map on `Tᶜ(A) ⊗ M ⊗ Tᶜ(B)`: on the summand
`A^{⊗ i} ⊗ M ⊗ B^{⊗ j}`, the operation `m_{i,1,j}`. -/
private noncomputable def ungradedTaylor : (TensorWords R A ⊗[R] M) ⊗[R] TensorWords R B →ₗ[R] M :=
  TensorProduct.lift (TensorProduct.lift (LinearMap.lflip.toLinearMap ∘ₗ
    DirectSum.toModule R ℕ _ fun i ↦
      rightWordsAct ∘ₗ PiTensorProduct.lift (MultilinearMap.pi fun j ↦ Mm.act i j)))

private theorem ungradedTaylor_tmul_of_tprod (i j : ℕ) (a : Fin i → A) (b : Fin j → B) (x : M) :
    ungradedTaylor Mm ((TensorWords.of R A i (PiTensorProduct.tprod R a) ⊗ₜ x) ⊗ₜ
      TensorWords.of R B j (PiTensorProduct.tprod R b)) = Mm.act i j a b x := by
  simp only [ungradedTaylor, rightWordsAct, TensorWords.of_def, TensorProduct.lift.tmul,
    LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, DirectSum.toModule_lof,
    PiTensorProduct.lift.tprod, LinearMap.lflip_apply, LinearMap.flip_apply]
  rw [DirectSum.lof, DFinsupp.lsingle_apply, DFinsupp.lsum_single]
  simp

/-- The Taylor map of an integer graded bimodule has degree one in the suspended gradings. -/
private theorem isHomogeneous_ungradedTaylor (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA)
    (hℬ : IsNonUnitalDGAlgebra ℬ dB) (G : InternalGrading R M ℤ)
    (hG : Mm.IsIntGraded 𝒜 ℬ G.piece) :
    LinearMap.IsHomogeneous (ungradedTaylor Mm)
      (AInfinityBimodule.barGrading h𝒜.toAInfinityAlgebra hℬ.toAInfinityAlgebra G).piece
      (G.shift 1).piece 1 := by
  refine AInfinityBimodule.isHomogeneous_of_tmul_of_tprod_mem _ _ G
    fun i j a d ha x p hx b e hb ↦ ?_
  simp only [InternalGrading.shift_piece, h𝒜.mem_toAInfinityAlgebra_grading_piece,
    hℬ.mem_toAInfinityAlgebra_grading_piece] at ha hb hx ⊢
  rw [ungradedTaylor_tmul_of_tprod]
  have h := hG.act_mem ha hx hb
  -- The suspension raises each of the `i + 1 + j` input degrees by one and the output degree by
  -- one, which the operation of degree `1 - i - j` compensates.
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  convert h using 2
  ring

variable [CharP R 2]

/-- The Taylor map of an ungraded bimodule vanishes after the coderivation it generates: on pure
words this is the ungraded relation. -/
private theorem ungradedTaylor_comp_gradedCoderiv (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA)
    (hℬ : IsNonUnitalDGAlgebra ℬ dB) (G : InternalGrading R M ℤ) :
    ungradedTaylor Mm ∘ₗ AInfinityBimodule.gradedCoderiv h𝒜.toAInfinityAlgebra
      hℬ.toAInfinityAlgebra G (ungradedTaylor Mm) = 0 :=
  TensorWords.linearMap_ext_threefold R A fun i j a x b ↦ by
    rw [LinearMap.comp_apply, LinearMap.zero_apply,
      AInfinityBimodule.apply_gradedCoderiv_tmul_of_tprod_of_charTwo G
        (ungradedTaylor_tmul_of_tprod Mm) (ungradedTaylor_tmul_of_tprod Mm)]
    exact Mm.stasheff i j a b x

/-- **An integer graded ungraded `A∞` bimodule is a `ℤ`-graded `A∞` bimodule, in characteristic
two.** Over a ring of characteristic two, an ungraded `A∞` bimodule over nonunital DG algebras
`(A, dA)` and `(B, dB)` which is integer graded by the pieces of an internal grading `G` of `M` is
a `ℤ`-graded `A∞` bimodule over the `A∞` algebras of `(A, dA)` and `(B, dB)`, with grading `G` and
the same operations (`TauCeti.UngradedAInfinityBimodule.toAInfinityBimodule_m`). -/
noncomputable def toAInfinityBimodule (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA)
    (hℬ : IsNonUnitalDGAlgebra ℬ dB) (G : InternalGrading R M ℤ)
    (hG : Mm.IsIntGraded 𝒜 ℬ G.piece) :
    AInfinityBimodule h𝒜.toAInfinityAlgebra hℬ.toAInfinityAlgebra M :=
  AInfinityBimodule.ofTaylor G (ungradedTaylor Mm) (isHomogeneous_ungradedTaylor Mm h𝒜 hℬ G hG)
    (ungradedTaylor_comp_gradedCoderiv Mm h𝒜 hℬ G)

variable {Mm} (h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA) (hℬ : IsNonUnitalDGAlgebra ℬ dB)
  (G : InternalGrading R M ℤ) (hG : Mm.IsIntGraded 𝒜 ℬ G.piece)

/-- The grading of the `ℤ`-graded bimodule built from an integer graded bimodule is the given
grading. -/
@[simp]
theorem toAInfinityBimodule_grading : (Mm.toAInfinityBimodule h𝒜 hℬ G hG).grading = G :=
  AInfinityBimodule.ofTaylor_grading ..

/-- The operation `m_{i,1,j}` of the `ℤ`-graded bimodule built from an integer graded bimodule is
the operation `m_{i,1,j}` of the ungraded bimodule. -/
@[simp]
theorem toAInfinityBimodule_m (i j : ℕ) (x : M) (a : Fin i → A) (b : Fin j → B) :
    (Mm.toAInfinityBimodule h𝒜 hℬ G hG).m i j x a b = Mm.act i j a b x := by
  rw [← AInfinityBimodule.ungradedAct_apply,
    ← AInfinityBimodule.taylor_tmul_of_tprod_of_charTwo, toAInfinityBimodule,
    AInfinityBimodule.ofTaylor_taylor, ungradedTaylor_tmul_of_tprod]

/-- **Forgetting the grading of the bimodule built from an integer graded bimodule gives it
back.** -/
@[simp]
theorem toUngradedAInfinityBimodule_toAInfinityBimodule :
    (Mm.toAInfinityBimodule h𝒜 hℬ G hG).toUngradedAInfinityBimodule = Mm := by
  ext i j a b x
  rw [AInfinityBimodule.toUngradedAInfinityBimodule_act, toAInfinityBimodule_m]

end ToAInfinityBimodule

end UngradedAInfinityBimodule

namespace AInfinityBimodule

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {ℬ : ℤ → Submodule R B} [SetLike.GradedMul ℬ] [DirectSum.Decomposition ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {h𝒜 : IsNonUnitalDGAlgebra 𝒜 dA}
  {hℬ : IsNonUnitalDGAlgebra ℬ dB} [CharP R 2]
  (MM : AInfinityBimodule h𝒜.toAInfinityAlgebra hℬ.toAInfinityAlgebra M)

/-- **The operations of a `ℤ`-graded bimodule are integer graded.** In characteristic two, the
ungraded `A∞` bimodule of a `ℤ`-graded `A∞` bimodule over nonunital DG algebras is integer graded
by the grading of the bimodule: `m_{i,1,j}` has cohomological degree `1 - i - j`. -/
theorem isIntGraded_toUngradedAInfinityBimodule :
    MM.toUngradedAInfinityBimodule.IsIntGraded 𝒜 ℬ MM.grading.piece := by
  refine UngradedAInfinityBimodule.isIntGraded_iff.2 fun i j d a p x e b ha hx hb ↦ ?_
  rw [toUngradedAInfinityBimodule_act]
  exact MM.m_mem_piece i j hx a d (fun k ↦ h𝒜.mem_toAInfinityAlgebra_grading_piece.2 (ha k)) b e
    fun k ↦ hℬ.mem_toAInfinityAlgebra_grading_piece.2 (hb k)

/-- **A `ℤ`-graded bimodule is rebuilt from its ungraded bimodule and its grading**, in
characteristic two. -/
@[simp]
theorem toAInfinityBimodule_toUngradedAInfinityBimodule :
    MM.toUngradedAInfinityBimodule.toAInfinityBimodule h𝒜 hℬ MM.grading
        MM.isIntGraded_toUngradedAInfinityBimodule = MM :=
  ext_m (UngradedAInfinityBimodule.toAInfinityBimodule_grading ..) fun i j ↦ by
    ext x a b
    rw [UngradedAInfinityBimodule.toAInfinityBimodule_m, toUngradedAInfinityBimodule_act]

variable (h𝒜 hℬ) in
/-- **`ℤ`-graded `A∞` bimodules in characteristic two are the integer graded ungraded
bimodules.** Over a ring of characteristic two, forgetting the grading identifies the `A∞`
bimodules over the `A∞` algebras of nonunital DG algebras `(A, dA)` and `(B, dB)` with a given
internal grading `G` with the ungraded `A∞` bimodules over `(A, dA)` and `(B, dB)` which are
integer graded by `G`. -/
noncomputable def ungradedEquiv (G : InternalGrading R M ℤ) :
    {MM : AInfinityBimodule h𝒜.toAInfinityAlgebra hℬ.toAInfinityAlgebra M // MM.grading = G} ≃
      {Mm : UngradedAInfinityBimodule dA dB M // Mm.IsIntGraded 𝒜 ℬ G.piece} where
  toFun MM := ⟨MM.val.toUngradedAInfinityBimodule, by
    obtain ⟨MM, rfl⟩ := MM
    exact MM.isIntGraded_toUngradedAInfinityBimodule⟩
  invFun Mm := ⟨Mm.val.toAInfinityBimodule h𝒜 hℬ G Mm.property,
    UngradedAInfinityBimodule.toAInfinityBimodule_grading ..⟩
  left_inv MM := by
    obtain ⟨MM, rfl⟩ := MM
    exact Subtype.ext MM.toAInfinityBimodule_toUngradedAInfinityBimodule
  right_inv Mm := Subtype.ext
    (UngradedAInfinityBimodule.toUngradedAInfinityBimodule_toAInfinityBimodule h𝒜 hℬ G
      Mm.property)

@[simp]
theorem ungradedEquiv_apply_coe (G : InternalGrading R M ℤ)
    (MM : {MM : AInfinityBimodule h𝒜.toAInfinityAlgebra hℬ.toAInfinityAlgebra M //
      MM.grading = G}) :
    (ungradedEquiv h𝒜 hℬ G MM : UngradedAInfinityBimodule dA dB M) =
      MM.val.toUngradedAInfinityBimodule := by
  simp [ungradedEquiv]

@[simp]
theorem ungradedEquiv_symm_apply_coe (G : InternalGrading R M ℤ)
    (Mm : {Mm : UngradedAInfinityBimodule dA dB M // Mm.IsIntGraded 𝒜 ℬ G.piece}) :
    ((ungradedEquiv h𝒜 hℬ G).symm Mm :
        AInfinityBimodule h𝒜.toAInfinityAlgebra hℬ.toAInfinityAlgebra M) =
      Mm.val.toAInfinityBimodule h𝒜 hℬ G Mm.property := by
  simp [ungradedEquiv]

end AInfinityBimodule

end TauCeti
