/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# The Shalika subgroup of `GL₂ₙ` and its character

Let `R` be a ring and `n` a finite type, and write `GL₂ₙ(R)` for `GL (n ⊕ n) R`. The
**Shalika subgroup** `S ⊆ GL₂ₙ(R)` consists of the products `u(X) diag(g, g)` of the block
unipotent matrix `u(X) = !![1, X; 0, 1]` (`Matrix.upperBlockGL`) and the diagonal block matrix
`diag(g, g)` (`TauCeti.fromBlocksGL`), for `X` an `n × n` matrix and `g ∈ GLₙ(R)`. Block
multiplication gives

  `u(X) diag(g, g) · u(Y) diag(h, h) = u(X + g Y g⁻¹) diag(g h, g h)`,

so `S` is the semidirect product `Mₙ(R) ⋊ GLₙ(R)` of the additive group of matrices by the
conjugation action of `GLₙ(R)` (`TauCeti.matrixConjMulAut`). This file constructs the
homomorphism `(X, g) ↦ u(X) diag(g, g)` from that semidirect product (`TauCeti.shalikaHom`), proves
that it is injective, defines `S` as its range (`TauCeti.shalikaSubgroup`), and characterizes `S`
inside `GL₂ₙ(R)` as the invertible matrices of block form `!![A, B; 0, A]`
(`TauCeti.mem_shalikaSubgroup_iff`). The projection `u(X) diag(g, g) ↦ g` is a homomorphism
`TauCeti.shalikaLevi : S →* GLₙ(R)`, and the centre of `GL₂ₙ(R)` lies in `S`.

Over a commutative ring, for a character `η` of `Rˣ` and an additive character `ψ` of `R` with
values in a commutative group, the **Shalika character** (`TauCeti.shalikaCharacter`) is

  `u(X) diag(g, g) ↦ η(det g) ψ(tr X)`.

It is a homomorphism because the trace is invariant under conjugation. The local Shalika
functionals of a representation of `GL₂ₙ` are the functionals transforming under `S` by this
character. Two of its values constrain the representations admitting such functionals:

* on the centre, `z ↦ η(z) ^ n` with `n` the cardinality of the index type
  (`TauCeti.shalikaCharacter_scalar`), so a representation with a nonzero Shalika functional has
  central character `η ^ n`;
* the determinant restricts to `S` as `det (u(X) diag(g, g)) = (det g) ^ 2`
  (`TauCeti.det_coe_shalikaSubgroup`), so twisting by `μ ∘ det` changes `η` into `η μ ^ 2`
  (`TauCeti.shalikaCharacter_mul_pow_two`).

## Main definitions

* `TauCeti.matrixConjMulAut`: the conjugation action `X ↦ g X g⁻¹` of `GLₙ(R)` on the additive
  group of `n × n` matrices.
* `TauCeti.shalikaHom`: the injective homomorphism `(X, g) ↦ u(X) diag(g, g)` from
  `Mₙ(R) ⋊ GLₙ(R)` to `GL₂ₙ(R)`.
* `TauCeti.shalikaSubgroup`: the Shalika subgroup `S`, the range of `TauCeti.shalikaHom`.
* `TauCeti.shalikaEquiv`: the isomorphism `Mₙ(R) ⋊ GLₙ(R) ≃* S`.
* `TauCeti.shalikaLevi`: the projection `S →* GLₙ(R)`, `u(X) diag(g, g) ↦ g`.
* `TauCeti.shalikaCharacter`: the character `u(X) diag(g, g) ↦ η(det g) ψ(tr X)` of `S`.

## Main results

* `TauCeti.mem_shalikaSubgroup_iff`: an invertible matrix lies in `S` exactly when its lower-left
  block vanishes and its two diagonal blocks agree.
* `TauCeti.coe_shalikaLevi`: the projection to `GLₙ(R)` is the upper-left block.
* `TauCeti.shalikaCharacter_apply`: the Shalika character of `!![A, B; 0, A] ∈ S` is
  `η(det A) ψ(tr (B A⁻¹))`.
* `TauCeti.shalikaCharacter_scalar`, `TauCeti.shalikaCharacter_mul_pow_two`: the values on the
  centre and the effect of a twist by a character of the determinant.

## References

* H. Jacquet and J. Shalika, *Exterior square L-functions*, in *Automorphic Forms, Shimura
  Varieties, and L-Functions*, vol. II, Academic Press, 1990, 143–226, §1.
* H. Grobner and A. Raghuram, *On the arithmetic of Shalika models and the critical values of
  L-functions for GL(2n)*, Amer. J. Math. 136 (2014), 675–728, §3.1.
-/

public section

open Matrix Multiplicative

namespace TauCeti

variable (n R : Type*) [Fintype n] [DecidableEq n]

section Ring

variable [Ring R]

/-- The conjugation action `X ↦ g X g⁻¹` of `GLₙ(R)` on the additive group of `n × n` matrices,
as multiplicative automorphisms of `Multiplicative (Matrix n n R)`. This is Mathlib's conjugation
action of the units `(Matrix n n R)ˣ` on the ring `Matrix n n R`. -/
def matrixConjMulAut : GL n R →* MulAut (Multiplicative (Matrix n n R)) :=
  (MulAutMultiplicative (Matrix n n R)).symm.toMonoidHom.comp
    ((DistribMulAction.toAddAut (ConjAct (GL n R)) (Matrix n n R)).comp
      ConjAct.toConjAct.toMonoidHom)

/-- `GLₙ(R)` acts on matrices by conjugation. -/
@[simp]
theorem toAdd_matrixConjMulAut_apply (g : GL n R) (X : Multiplicative (Matrix n n R)) :
    toAdd (matrixConjMulAut n R g X) =
      (g : Matrix n n R) * toAdd X * ((g⁻¹ : GL n R) : Matrix n n R) :=
  ConjAct.units_smul_def _ _

/-- The **Shalika homomorphism** `(X, g) ↦ u(X) diag(g, g)` from the semidirect product
`Mₙ(R) ⋊ GLₙ(R)` to `GL₂ₙ(R)`, where `u(X) = !![1, X; 0, 1]`. -/
def shalikaHom :
    Multiplicative (Matrix n n R) ⋊[matrixConjMulAut n R] GL n R →* GL (n ⊕ n) R :=
  SemidirectProduct.lift upperBlockGLHom
    (fromBlocksGL.comp ((MonoidHom.id (GL n R)).prod (MonoidHom.id (GL n R))))
    fun g ↦ MonoidHom.ext fun X ↦ Units.ext <| by
      simp [MulAut.conj_apply, ← map_inv, fromBlocks_multiply, Matrix.mul_assoc]

variable {n R}

/-- The Shalika homomorphism sends `(X, g)` to the product `u(X) diag(g, g)`. -/
theorem shalikaHom_apply (x : Multiplicative (Matrix n n R) ⋊[matrixConjMulAut n R] GL n R) :
    shalikaHom n R x = upperBlockGL (toAdd x.left) * fromBlocksGL (x.right, x.right) := by
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right x, map_mul]
  simp only [shalikaHom, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr,
    upperBlockGLHom_apply, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.prod_apply,
    MonoidHom.id_apply]

/-- The Shalika homomorphism sends `(X, g)` to the block matrix `!![g, X g; 0, g]`. -/
@[simp]
theorem coe_shalikaHom (x : Multiplicative (Matrix n n R) ⋊[matrixConjMulAut n R] GL n R) :
    (shalikaHom n R x : Matrix (n ⊕ n) (n ⊕ n) R) =
      fromBlocks (x.right : Matrix n n R) (toAdd x.left * (x.right : Matrix n n R)) 0 x.right := by
  rw [shalikaHom_apply, Units.val_mul, coe_upperBlockGL, coe_fromBlocksGL, fromBlocks_multiply]
  simp

variable (n R) in
/-- The Shalika homomorphism is injective. -/
theorem shalikaHom_injective : Function.Injective (shalikaHom n R) := by
  intro x y hxy
  have h := congrArg Units.val hxy
  rw [coe_shalikaHom, coe_shalikaHom] at h
  obtain ⟨hr, hl, -, -⟩ := fromBlocks_inj.1 h
  have hright : x.right = y.right := Units.ext hr
  refine SemidirectProduct.ext ?_ hright
  apply toAdd.injective
  rw [hright] at hl
  simpa using congrArg (· * ((y.right⁻¹ : GL n R) : Matrix n n R)) hl

variable (n R) in
/-- The **Shalika subgroup** `S ⊆ GL₂ₙ(R)` of the products `u(X) diag(g, g)`, the range of the
Shalika homomorphism. -/
def shalikaSubgroup : Subgroup (GL (n ⊕ n) R) :=
  (shalikaHom n R).range

variable (n R) in
/-- The Shalika subgroup is the range of the Shalika homomorphism. -/
theorem range_shalikaHom : (shalikaHom n R).range = shalikaSubgroup n R :=
  (rfl)

/-- `u(X) diag(g, g)` lies in the Shalika subgroup. -/
theorem shalikaHom_mem_shalikaSubgroup
    (x : Multiplicative (Matrix n n R) ⋊[matrixConjMulAut n R] GL n R) :
    shalikaHom n R x ∈ shalikaSubgroup n R :=
  ⟨x, rfl⟩

/-- **Membership in the Shalika subgroup.** An invertible `2n × 2n` matrix lies in the Shalika
subgroup exactly when its lower-left block vanishes and its two diagonal blocks agree, that is,
when it has the block form `!![A, B; 0, A]`. -/
theorem mem_shalikaSubgroup_iff {s : GL (n ⊕ n) R} :
    s ∈ shalikaSubgroup n R ↔
      (s : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₁ = 0 ∧
        (s : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁ = (s : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₂ := by
  refine ⟨?_, fun ⟨h₂₁, h₂₂⟩ ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    simp
  set A := (s : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁
  set N : Matrix (n ⊕ n) (n ⊕ n) R := ↑s⁻¹
  have hs : (s : Matrix (n ⊕ n) (n ⊕ n) R) =
      fromBlocks A (s : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂ 0 A := by
    conv_lhs => rw [← fromBlocks_toBlocks (s : Matrix (n ⊕ n) (n ⊕ n) R)]
    rw [h₂₁, ← h₂₂]
  -- The diagonal block `A` has the left inverse `N₁₁` and the right inverse `N₂₂`.
  have hsN : (s : Matrix (n ⊕ n) (n ⊕ n) R) * N = 1 := s.mul_inv
  have hNs : N * (s : Matrix (n ⊕ n) (n ⊕ n) R) = 1 := s.inv_mul
  rw [hs, ← fromBlocks_toBlocks N, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
    at hsN hNs
  simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero] at hsN hNs
  have hright : A * N.toBlocks₂₂ = 1 := hsN.2.2.2
  have hleft : N.toBlocks₁₁ * A = 1 := hNs.1
  have hN : N.toBlocks₁₁ = N.toBlocks₂₂ := by
    calc N.toBlocks₁₁ = N.toBlocks₁₁ * (A * N.toBlocks₂₂) := by rw [hright, Matrix.mul_one]
      _ = N.toBlocks₂₂ := by rw [← Matrix.mul_assoc, hleft, Matrix.one_mul]
  have hinv : N.toBlocks₂₂ * A = 1 := hN ▸ hleft
  let g : GL n R := ⟨A, N.toBlocks₂₂, hright, hinv⟩
  refine ⟨⟨ofAdd ((s : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂ * N.toBlocks₂₂), g⟩, Units.ext ?_⟩
  rw [coe_shalikaHom, hs]
  simp [g, Matrix.mul_assoc, hinv]

/-- The block unipotent matrix `u(X) = !![1, X; 0, 1]` lies in the Shalika subgroup. -/
theorem upperBlockGL_mem_shalikaSubgroup (X : Matrix n n R) :
    upperBlockGL X ∈ shalikaSubgroup n R :=
  mem_shalikaSubgroup_iff.2 ⟨by simp, by simp⟩

/-- The diagonal block matrix `diag(g, g)` lies in the Shalika subgroup. -/
theorem fromBlocksGL_mem_shalikaSubgroup (g : GL n R) :
    fromBlocksGL (g, g) ∈ shalikaSubgroup n R :=
  mem_shalikaSubgroup_iff.2 ⟨by simp, by simp⟩

/-- The scalar matrices, the centre of `GL₂ₙ(R)` over a commutative ring, lie in the Shalika
subgroup. -/
theorem scalar_mem_shalikaSubgroup (z : Rˣ) :
    GeneralLinearGroup.scalar (n ⊕ n) z ∈ shalikaSubgroup n R :=
  fromBlocksGL_scalar (m := n) (k := n) z ▸ fromBlocksGL_mem_shalikaSubgroup _

variable (n R) in
/-- The isomorphism `Mₙ(R) ⋊ GLₙ(R) ≃* S`, `(X, g) ↦ u(X) diag(g, g)`. -/
noncomputable def shalikaEquiv :
    Multiplicative (Matrix n n R) ⋊[matrixConjMulAut n R] GL n R ≃* shalikaSubgroup n R :=
  MonoidHom.ofInjective (shalikaHom_injective n R)

/-- The isomorphism onto the Shalika subgroup is the Shalika homomorphism. -/
@[simp]
theorem coe_shalikaEquiv_apply
    (x : Multiplicative (Matrix n n R) ⋊[matrixConjMulAut n R] GL n R) :
    (shalikaEquiv n R x : GL (n ⊕ n) R) = shalikaHom n R x :=
  (rfl)

/-- The Shalika homomorphism inverts the isomorphism onto the Shalika subgroup. -/
@[simp]
theorem shalikaHom_shalikaEquiv_symm_apply (s : shalikaSubgroup n R) :
    shalikaHom n R ((shalikaEquiv n R).symm s) = s := by
  rw [← coe_shalikaEquiv_apply, MulEquiv.apply_symm_apply]

variable (n R) in
/-- The projection `S →* GLₙ(R)`, `u(X) diag(g, g) ↦ g`, from the Shalika subgroup to the
diagonally embedded `GLₙ(R)`. -/
noncomputable def shalikaLevi : shalikaSubgroup n R →* GL n R :=
  SemidirectProduct.rightHom.comp (shalikaEquiv n R).symm.toMonoidHom

/-- The projection of `u(X) diag(g, g)` to `GLₙ(R)` is `g`. -/
@[simp]
theorem shalikaLevi_shalikaEquiv
    (x : Multiplicative (Matrix n n R) ⋊[matrixConjMulAut n R] GL n R) :
    shalikaLevi n R (shalikaEquiv n R x) = x.right := by
  simp [shalikaLevi]

/-- The projection of the Shalika subgroup to `GLₙ(R)` is the upper-left block. -/
theorem coe_shalikaLevi (s : shalikaSubgroup n R) :
    (shalikaLevi n R s : Matrix n n R) =
      ((s : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁ := by
  obtain ⟨x, rfl⟩ := (shalikaEquiv n R).surjective s
  simp

/-- The `GLₙ(R)`-component of the preimage of `s` in `Mₙ(R) ⋊ GLₙ(R)` is the projection of `s`. -/
@[simp]
theorem shalikaEquiv_symm_apply_right (s : shalikaSubgroup n R) :
    ((shalikaEquiv n R).symm s).right = shalikaLevi n R s :=
  (rfl)

/-- The upper-right block of `u(X) diag(g, g)` recovers `X` as `X = B g⁻¹`. -/
theorem toAdd_shalikaEquiv_symm_left (s : shalikaSubgroup n R) :
    toAdd ((shalikaEquiv n R).symm s).left =
      ((s : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂ *
        (((shalikaLevi n R s)⁻¹ : GL n R) : Matrix n n R) := by
  obtain ⟨x, rfl⟩ := (shalikaEquiv n R).surjective s
  simp

/-- The projection of `u(X)` to `GLₙ(R)` is trivial. -/
@[simp]
theorem shalikaLevi_upperBlockGL (X : Matrix n n R) :
    shalikaLevi n R ⟨upperBlockGL X, upperBlockGL_mem_shalikaSubgroup X⟩ = 1 :=
  Units.ext (by simp [coe_shalikaLevi])

/-- The projection of `diag(g, g)` to `GLₙ(R)` is `g`. -/
@[simp]
theorem shalikaLevi_fromBlocksGL (g : GL n R) :
    shalikaLevi n R ⟨fromBlocksGL (g, g), fromBlocksGL_mem_shalikaSubgroup g⟩ = g :=
  Units.ext (by simp [coe_shalikaLevi])

/-- The projection of the scalar matrix `z` to `GLₙ(R)` is the scalar matrix `z`. -/
@[simp]
theorem shalikaLevi_scalar (z : Rˣ) :
    shalikaLevi n R ⟨GeneralLinearGroup.scalar (n ⊕ n) z, scalar_mem_shalikaSubgroup z⟩ =
      GeneralLinearGroup.scalar n z := by
  simp [← fromBlocksGL_scalar]

end Ring

section CommRing

variable {n R} [CommRing R]

/-- The determinant of `u(X) diag(g, g)` is `(det g) ^ 2`. -/
@[simp]
theorem det_shalikaHom (x : Multiplicative (Matrix n n R) ⋊[matrixConjMulAut n R] GL n R) :
    GeneralLinearGroup.det (shalikaHom n R x) = GeneralLinearGroup.det x.right ^ 2 :=
  Units.ext (by simp [det_fromBlocks_zero₂₁, sq])

/-- On the Shalika subgroup, the determinant is the square of the determinant of the projection to
`GLₙ(R)`. -/
theorem det_coe_shalikaSubgroup (s : shalikaSubgroup n R) :
    GeneralLinearGroup.det (s : GL (n ⊕ n) R) = GeneralLinearGroup.det (shalikaLevi n R s) ^ 2 := by
  obtain ⟨x, rfl⟩ := (shalikaEquiv n R).surjective s
  simp

variable {M : Type*} [CommGroup M] (η : Rˣ →* M) (ψ : AddChar R M)

variable (n) in
/-- The **Shalika character** `u(X) diag(g, g) ↦ η(det g) ψ(tr X)` of the Shalika subgroup, for a
character `η` of `Rˣ` and an additive character `ψ` of `R`. It is a homomorphism because the trace
is invariant under conjugation. -/
noncomputable def shalikaCharacter : shalikaSubgroup n R →* M :=
  (SemidirectProduct.lift (ψ.toMonoidHom.comp (traceAddMonoidHom n R).toMultiplicative)
      (η.comp GeneralLinearGroup.det) fun g ↦ by
        refine MonoidHom.ext fun X ↦ ?_
        simpa [MulAut.conj_apply] using congrArg ψ (trace_units_conj g (toAdd X))).comp
    (shalikaEquiv n R).symm.toMonoidHom

/-- The Shalika character takes the value `η(det g) ψ(tr X)` at `u(X) diag(g, g)`. -/
@[simp]
theorem shalikaCharacter_shalikaEquiv
    (x : Multiplicative (Matrix n n R) ⋊[matrixConjMulAut n R] GL n R) :
    shalikaCharacter n η ψ (shalikaEquiv n R x) =
      η (GeneralLinearGroup.det x.right) * ψ (trace (toAdd x.left)) := by
  simp only [shalikaCharacter, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right x, map_mul]
  simp [mul_comm]

/-- **The Shalika character in block coordinates.** At `s = !![A, B; 0, A]` in the Shalika
subgroup, with `g ∈ GLₙ(R)` the projection of `s`, whose matrix is `A`, the Shalika character is
`η(det g) ψ(tr (B g⁻¹))`. -/
theorem shalikaCharacter_apply (s : shalikaSubgroup n R) :
    shalikaCharacter n η ψ s =
      η (GeneralLinearGroup.det (shalikaLevi n R s)) *
        ψ (trace (((s : GL (n ⊕ n) R) : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂ *
          (((shalikaLevi n R s)⁻¹ : GL n R) : Matrix n n R))) := by
  obtain ⟨x, rfl⟩ := (shalikaEquiv n R).surjective s
  simp [Matrix.mul_assoc]

/-- The Shalika character of `u(X)` is `ψ(tr X)`. -/
@[simp]
theorem shalikaCharacter_upperBlockGL (X : Matrix n n R) :
    shalikaCharacter n η ψ ⟨upperBlockGL X, upperBlockGL_mem_shalikaSubgroup X⟩ = ψ (trace X) := by
  simp [shalikaCharacter_apply]

/-- The Shalika character of `diag(g, g)` is `η(det g)`. -/
@[simp]
theorem shalikaCharacter_fromBlocksGL (g : GL n R) :
    shalikaCharacter n η ψ ⟨fromBlocksGL (g, g), fromBlocksGL_mem_shalikaSubgroup g⟩ =
      η (GeneralLinearGroup.det g) := by
  simp [shalikaCharacter_apply]

/-- **The Shalika character on the centre.** At the scalar matrix `z`, the Shalika character is
`η(z) ^ n`, where `n` is the cardinality of the index type. -/
@[simp]
theorem shalikaCharacter_scalar (z : Rˣ) :
    shalikaCharacter n η ψ ⟨GeneralLinearGroup.scalar (n ⊕ n) z, scalar_mem_shalikaSubgroup z⟩ =
      η z ^ Fintype.card n := by
  simp [shalikaCharacter_apply, ← fromBlocksGL_scalar, GeneralLinearGroup.det_scalar]

/-- **Twisting the Shalika character by a character of the determinant.** On the Shalika subgroup,
the `(η μ²)`-Shalika character is the product of the `η`-Shalika character and `μ ∘ det`. -/
theorem shalikaCharacter_mul_pow_two (μ : Rˣ →* M) (s : shalikaSubgroup n R) :
    shalikaCharacter n (η * μ ^ 2) ψ s =
      shalikaCharacter n η ψ s * μ (GeneralLinearGroup.det (s : GL (n ⊕ n) R)) := by
  rw [shalikaCharacter_apply, shalikaCharacter_apply, det_coe_shalikaSubgroup]
  simp only [mul_apply, pow_apply, map_pow]
  exact mul_right_comm _ _ _

end CommRing

end TauCeti
