/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.ForgetGrading
import TauCeti.Algebra.CharP.NegOnePow
import TauCeti.LinearAlgebra.Multilinear.Flip

/-!
# Integer gradings of ungraded `A∞` modules in characteristic two

Over a ring of characteristic two, a `ℤ`-graded right `A∞` module over a nonunital DG algebra
`(A, d)` forgets to an ungraded `A∞` module with the same operations
(`TauCeti.AInfinityRightModule.toUngradedAInfinityRightModule`). This file constructs the converse.
An ungraded `A∞` module `Mm` over `(A, d)` is **integer graded** by a family `ℳ : ℤ → Submodule R M`
over the grading `𝒜` of `A` (`TauCeti.UngradedAInfinityRightModule.IsIntGraded`) when its operation
`m_{n+1}` has cohomological degree `1 - n`: for `x` of degree `p` and `aᵢ` of degrees `eᵢ`,
`m_{n+1}(x, a₁, …, aₙ)` has degree `p + e₁ + ⋯ + eₙ + 1 - n`. When `ℳ` is the family of pieces
of an internal grading `G` of `M`, the same operations are then the operations of a `ℤ`-graded right
`A∞` module over the `A∞` algebra of `(A, d)`
(`TauCeti.UngradedAInfinityRightModule.toAInfinityRightModule`): in characteristic two the Koszul
signs of the graded Stasheff relations are `1`, and the graded relations are the ungraded ones
(`TauCeti.AInfinityRightModule.stasheffSum_eq_ungradedStasheff_of_apply_eq`).

The two constructions are inverse to each other: forgetting the grading of the module built from
`Mm` gives back `Mm`
(`TauCeti.UngradedAInfinityRightModule.toUngradedAInfinityRightModule_toAInfinityRightModule`), and
the operations of a `ℤ`-graded module are integer graded by its own grading
(`TauCeti.AInfinityRightModule.isIntGraded_toUngradedAInfinityRightModule`), the graded module being
rebuilt from them
(`TauCeti.AInfinityRightModule.toAInfinityRightModule_toUngradedAInfinityRightModule`).
So in characteristic two, the `ℤ`-graded right `A∞` modules over `(A, d)` with a fixed grading
`G` are exactly the ungraded `A∞` modules over `(A, d)` which are integer graded by `G`
(`TauCeti.AInfinityRightModule.ungradedEquiv`).

This is the comparison of the ungraded `A∞` modules of bordered Floer theory with the `ℤ`-graded
`A∞` modules of Tau Ceti's general theory: when the noncommutative grading of a bordered type `A`
module admits an integer lift, the lifted grading is an integer grading in this sense, and the
module becomes a module of the general theory, with its suspensions, Taylor maps and bar
constructions (`TauCeti.LowDimTopology.Bordered.Grading.TypeA.IntegerLift`).

## Main definitions

* `TauCeti.UngradedAInfinityRightModule.IsIntGraded`: the operation `m_{n+1}` of an ungraded `A∞`
  module has cohomological degree `1 - n` for an integer grading of the module and of the algebra.
* `TauCeti.UngradedAInfinityRightModule.toAInfinityRightModule`: in characteristic two, an
  ungraded `A∞` module integer graded by an internal grading, as a `ℤ`-graded right `A∞` module.
* `TauCeti.AInfinityRightModule.ungradedEquiv`: in characteristic two, the `ℤ`-graded right `A∞`
  modules with a fixed grading are the ungraded modules integer graded by it.
* `TauCeti.ungradedTaylorMap`: the Taylor map on `M ⊗ Tᶜ(A)` of a family of multilinear maps, which
  supplies the Taylor maps of the graded modules built here and of their morphisms and homotopies.

## Main results

* `TauCeti.UngradedAInfinityRightModule.toAInfinityRightModule_m`: the operations of the graded
  module are those of the ungraded module.
* `TauCeti.UngradedAInfinityRightModule.toUngradedAInfinityRightModule_toAInfinityRightModule` and
  `TauCeti.AInfinityRightModule.toAInfinityRightModule_toUngradedAInfinityRightModule`: the two
  constructions are inverse to each other.
* `TauCeti.AInfinityRightModule.isIntGraded_toUngradedAInfinityRightModule`: the operations of a
  `ℤ`-graded module are integer graded by its grading.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Section 2.1 (`A∞` modules over `𝔽₂`, with and without gradings).
* B. Keller, *Introduction to A-infinity algebras and modules*, Homology Homotopy Appl. **3**
  (2001), 1–35, Section 4 (`ℤ`-graded `A∞` modules and their sign conventions).
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]

/-! ### Taylor maps of families of multilinear maps -/

section UngradedTaylorMap

variable {N : Type*} [AddCommGroup N] [Module R N]

/-- The Taylor map on `M ⊗ Tᶜ(A)` of a family `F n : A^{⊗ n} → Hom(M, N)` of multilinear maps,
such as the operations of an ungraded `A∞` module or the components of a morphism or of a homotopy
of ungraded modules: on the summand `M ⊗ A^{⊗ n}` it is `x ⊗ a ↦ F n a x`
(`TauCeti.ungradedTaylorMap_tmul_of_tprod`). In characteristic two, where Koszul twists are the
identity, it is the Taylor map of the corresponding `ℤ`-graded structure. -/
noncomputable def ungradedTaylorMap
    (F : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) (M →ₗ[R] N)) :
    (M ⊗[R] TensorWords R A) →ₗ[R] N :=
  TensorProduct.lift (DirectSum.toModule R ℕ (M →ₗ[R] N) fun n ↦ PiTensorProduct.lift (F n)).flip

/-- On a pure word, the Taylor map of a family evaluates its member with that many inputs. -/
@[simp]
theorem ungradedTaylorMap_tmul_of_tprod
    (F : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) (M →ₗ[R] N)) (n : ℕ)
    (x : M) (a : Fin n → A) :
    ungradedTaylorMap F (x ⊗ₜ[R] TensorWords.of R A n (PiTensorProduct.tprod R a)) = F n a x := by
  simp [ungradedTaylorMap, TensorWords.of_def]

end UngradedTaylorMap

namespace UngradedAInfinityRightModule

/-! ### Integer gradings -/

section IsIntGraded

variable {d : A →ₗ[R] A}

/-- An ungraded `A∞` right module is **integer graded** by `ℳ : ℤ → Submodule R M` over the grading
`𝒜` of the algebra when its operation `m_{n+1}` has cohomological degree `1 - n`: for `x` of degree
`p` and inputs `aᵢ` of degrees `eᵢ`, `m_{n+1}(x, a₁, …, aₙ)` has degree
`p + e₁ + ⋯ + eₙ + 1 - n`. So `m₁` raises the degree by one and `m₂` is a graded right action.
This is the cohomological `ℤ`-graded counterpart of the gradings of type `A` modules by `G`-sets,
`TauCeti.UngradedAInfinityRightModule.IsGraded`, whose operations have homological degree
`λ^{n-1}`. -/
def IsIntGraded (Mm : UngradedAInfinityRightModule d M) (𝒜 : ℤ → Submodule R A)
    (ℳ : ℤ → Submodule R M) : Prop :=
  ∀ (n : ℕ) (e : Fin n → ℤ) (a : Fin n → A) (p : ℤ) (x : M), (∀ i, a i ∈ 𝒜 (e i)) →
    x ∈ ℳ p → Mm.act n a x ∈ ℳ (p + ∑ i, e i + (1 - n))

variable {Mm : UngradedAInfinityRightModule d M} {𝒜 : ℤ → Submodule R A} {ℳ : ℤ → Submodule R M}

/-- The definition of an integer graded `A∞` module, unfolded. -/
theorem isIntGraded_iff : Mm.IsIntGraded 𝒜 ℳ ↔
    ∀ (n : ℕ) (e : Fin n → ℤ) (a : Fin n → A) (p : ℤ) (x : M), (∀ i, a i ∈ 𝒜 (e i)) →
      x ∈ ℳ p → Mm.act n a x ∈ ℳ (p + ∑ i, e i + (1 - n)) :=
  Iff.rfl

/-- The operation `m_{n+1}` of an integer graded `A∞` module has degree `1 - n`. -/
theorem IsIntGraded.act_mem (hMm : Mm.IsIntGraded 𝒜 ℳ) {n : ℕ} {e : Fin n → ℤ} {a : Fin n → A}
    {p : ℤ} {x : M} (ha : ∀ i, a i ∈ 𝒜 (e i)) (hx : x ∈ ℳ p) :
    Mm.act n a x ∈ ℳ (p + ∑ i, e i + (1 - n)) :=
  hMm n e a p x ha hx

/-- An integer grading over a grading `𝒜` of the algebra is an integer grading over any smaller
grading `𝒜'`. -/
theorem IsIntGraded.of_le {𝒜' : ℤ → Submodule R A} (hMm : Mm.IsIntGraded 𝒜 ℳ)
    (h𝒜 : ∀ k, 𝒜' k ≤ 𝒜 k) : Mm.IsIntGraded 𝒜' ℳ :=
  fun _ _ _ _ _ ha hx ↦ hMm.act_mem (fun i ↦ h𝒜 _ (ha i)) hx

/-- The differential `m₁` of an integer graded `A∞` module raises the degree by one. -/
theorem IsIntGraded.act_zero_mem (hMm : Mm.IsIntGraded 𝒜 ℳ) (a : Fin 0 → A) {p : ℤ} {x : M}
    (hx : x ∈ ℳ p) : Mm.act 0 a x ∈ ℳ (p + 1) := by
  simpa using hMm.act_mem (e := Fin.elim0) (fun i ↦ i.elim0) hx

/-- The operation `m₂` of an integer graded `A∞` module is a graded right action. -/
theorem IsIntGraded.act_one_mem (hMm : Mm.IsIntGraded 𝒜 ℳ) {a : Fin 1 → A} {q : ℤ}
    (ha : a 0 ∈ 𝒜 q) {p : ℤ} {x : M} (hx : x ∈ ℳ p) : Mm.act 1 a x ∈ ℳ (p + q) := by
  simpa using hMm.act_mem (n := 1) (e := fun _ ↦ q) (fun i ↦ by rwa [Subsingleton.elim i 0]) hx

end IsIntGraded

/-! ### The `ℤ`-graded module -/

section ToAInfinityRightModule

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {d : A →ₗ[R] A} (Mm : UngradedAInfinityRightModule d M)

/-- The operations of an ungraded module as the unsuspended operations of a right `A∞` module:
`m_{n+1}` with the module input first, and the junk value `0` in arity zero. -/
private noncomputable def unsuspendedAct :
    (n : ℕ) → M →ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin (n - 1) ↦ A) M
  | 0 => 0
  | n + 1 => (Mm.act n).flipLinear

private theorem unsuspendedAct_succ_apply (n : ℕ) (x : M) (a : Fin n → A) :
    unsuspendedAct Mm (n + 1) x a = Mm.act n a x := by
  simp [unsuspendedAct]

variable [CharP R 2]

/-- **An integer graded ungraded `A∞` module is a `ℤ`-graded `A∞` module, in characteristic two.**
Over a ring of characteristic two, an ungraded `A∞` module over a nonunital DG algebra `(A, d)`
which is integer graded by the pieces of an internal grading `G` of `M` is a `ℤ`-graded right `A∞`
module over the `A∞` algebra of `(A, d)`, with grading `G` and the same operations
(`TauCeti.UngradedAInfinityRightModule.toAInfinityRightModule_m`). -/
noncomputable def toAInfinityRightModule (h : IsNonUnitalDGAlgebra 𝒜 d)
    (G : InternalGrading R M ℤ) (hG : Mm.IsIntGraded 𝒜 G.piece) :
    AInfinityRightModule h.toAInfinityAlgebra M :=
  AInfinityRightModule.ofStasheff G (unsuspendedAct Mm)
    (fun n _ _ hx a e ha ↦ by
      rw [unsuspendedAct_succ_apply]
      exact hG.act_mem (fun i ↦ h.mem_toAInfinityAlgebra_grading_piece.1 (ha i)) hx)
    (ungradedTaylorMap Mm.act)
    (fun n x a ↦ by
      simp only [InternalGrading.koszulTwist_eq_id_of_charTwo, LinearMap.id_apply]
      rw [ungradedTaylorMap_tmul_of_tprod, unsuspendedAct_succ_apply])
    (fun n x _ _ deg b _ ↦ by
      rw [AInfinityRightModule.stasheffSum_eq_ungradedStasheff_of_apply_eq h
        (fun k a x ↦ (unsuspendedAct_succ_apply Mm k x a).symm)]
      exact Mm.stasheff n _ x)

variable {Mm} (h : IsNonUnitalDGAlgebra 𝒜 d) (G : InternalGrading R M ℤ)
  (hG : Mm.IsIntGraded 𝒜 G.piece)

/-- The grading of the `ℤ`-graded module built from an integer graded module is the given
grading. -/
@[simp]
theorem toAInfinityRightModule_grading : (Mm.toAInfinityRightModule h G hG).grading = G :=
  AInfinityRightModule.ofStasheff_grading ..

/-- The operation `m_{n+1}` of the `ℤ`-graded module built from an integer graded module is the
operation `m_{n+1}` of the ungraded module. -/
theorem toAInfinityRightModule_m (n : ℕ) (x : M) (a : Fin n → A) :
    (Mm.toAInfinityRightModule h G hG).m (n + 1) x a = Mm.act n a x := by
  unfold toAInfinityRightModule
  rw [AInfinityRightModule.ofStasheff_m _ _ _ _ _ _ rfl]
  rw [unsuspendedAct_succ_apply]

/-- **Forgetting the grading of the module built from an integer graded module gives it back.** -/
@[simp]
theorem toUngradedAInfinityRightModule_toAInfinityRightModule :
    (Mm.toAInfinityRightModule h G hG).toUngradedAInfinityRightModule = Mm := by
  ext n a x
  rw [AInfinityRightModule.toUngradedAInfinityRightModule_act, toAInfinityRightModule_m]

end ToAInfinityRightModule

end UngradedAInfinityRightModule

namespace AInfinityRightModule

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {d : A →ₗ[R] A} {h : IsNonUnitalDGAlgebra 𝒜 d} [CharP R 2]
  (MM : AInfinityRightModule h.toAInfinityAlgebra M)

/-- **The operations of a `ℤ`-graded module are integer graded.** In characteristic two, the
ungraded `A∞` module of a `ℤ`-graded right `A∞` module over a nonunital DG algebra is integer
graded by the grading of the module: `m_{n+1}` has cohomological degree `1 - n`. -/
theorem isIntGraded_toUngradedAInfinityRightModule :
    MM.toUngradedAInfinityRightModule.IsIntGraded 𝒜 MM.grading.piece := by
  intro n e a p x ha hx
  rw [toUngradedAInfinityRightModule_act]
  exact MM.m_mem_piece n hx a e fun i ↦ h.mem_toAInfinityAlgebra_grading_piece.2 (ha i)

/-- **A `ℤ`-graded module is rebuilt from its ungraded module and its grading**, in characteristic
two. -/
@[simp]
theorem toAInfinityRightModule_toUngradedAInfinityRightModule :
    MM.toUngradedAInfinityRightModule.toAInfinityRightModule h MM.grading
        MM.isIntGraded_toUngradedAInfinityRightModule = MM := by
  refine ext_m (UngradedAInfinityRightModule.toAInfinityRightModule_grading ..) fun n ↦ ?_
  obtain _ | n := n
  · simp
  · ext x a
    exact (UngradedAInfinityRightModule.toAInfinityRightModule_m ..).trans
      (toUngradedAInfinityRightModule_act ..)

variable (h) in
/-- **`ℤ`-graded `A∞` modules in characteristic two are the integer graded ungraded modules.**
Over a ring of characteristic two, forgetting the grading identifies the right `A∞` modules over
the `A∞` algebra of a nonunital DG algebra `(A, d)` with a given internal grading `G` with the
ungraded `A∞` modules over `(A, d)` which are integer graded by `G`. -/
noncomputable def ungradedEquiv (G : InternalGrading R M ℤ) :
    {MM : AInfinityRightModule h.toAInfinityAlgebra M // MM.grading = G} ≃
      {Mm : UngradedAInfinityRightModule d M // Mm.IsIntGraded 𝒜 G.piece} where
  toFun MM := ⟨MM.val.toUngradedAInfinityRightModule, by
    obtain ⟨MM, rfl⟩ := MM
    exact MM.isIntGraded_toUngradedAInfinityRightModule⟩
  invFun Mm := ⟨Mm.val.toAInfinityRightModule h G Mm.property,
    UngradedAInfinityRightModule.toAInfinityRightModule_grading ..⟩
  left_inv MM := by
    obtain ⟨MM, rfl⟩ := MM
    exact Subtype.ext MM.toAInfinityRightModule_toUngradedAInfinityRightModule
  right_inv Mm := Subtype.ext
    (UngradedAInfinityRightModule.toUngradedAInfinityRightModule_toAInfinityRightModule h G
      Mm.property)

@[simp]
theorem ungradedEquiv_apply_coe (G : InternalGrading R M ℤ)
    (MM : {MM : AInfinityRightModule h.toAInfinityAlgebra M // MM.grading = G}) :
    (ungradedEquiv h G MM : UngradedAInfinityRightModule d M) =
      MM.val.toUngradedAInfinityRightModule := by
  simp [ungradedEquiv]

@[simp]
theorem ungradedEquiv_symm_apply_coe (G : InternalGrading R M ℤ)
    (Mm : {Mm : UngradedAInfinityRightModule d M // Mm.IsIntGraded 𝒜 G.piece}) :
    ((ungradedEquiv h G).symm Mm : AInfinityRightModule h.toAInfinityAlgebra M) =
      Mm.val.toAInfinityRightModule h G Mm.property := by
  simp [ungradedEquiv]

end AInfinityRightModule

end TauCeti
