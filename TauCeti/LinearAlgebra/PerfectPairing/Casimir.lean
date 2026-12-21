/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Coevaluation
public import TauCeti.LinearAlgebra.BilinearForm.BasisToDual
public import TauCeti.LinearAlgebra.PerfectPairing.TrilinearProduct

/-!
# The Casimir of a perfect pairing

Let `p : M × N → R` be a perfect pairing over a commutative semiring `R`, with `N` finite and free.
For a finite basis `e` of `N` with left dual basis `e^i` of `M`, characterised by
`p (e^i) (e_j) = δ_ij` (`LinearMap.leftDualBasis`), the **Casimir** of `p` is the tensor

`∑ᵢ eᵢ ⊗ eⁱ ∈ N ⊗ M`

(`LinearMap.casimir`). It does not depend on the basis
(`LinearMap.casimir_eq_sum_tmul_leftDualBasis`). It is the copairing of `p`: contracting its `N`
factor against `p x` gives back `x`, and contracting its `M` factor against `p (·) y` gives back
`y` (`LinearMap.lid_rTensor_casimir`, `LinearMap.rid_lTensor_casimir`). The first of these
identities characterises it (`LinearMap.eq_casimir_iff`). For the evaluation pairing of a
finite-dimensional vector space with its dual, the Casimir is Mathlib's canonical tensor
`coevaluation K V 1` (`LinearMap.casimir_id_eq_coevaluation`); a general perfect pairing
transports it along the identification of `M` with the dual of `N`.

The Casimir detects dual families and adjoint maps. Families `v` of `N` and `u` of `M`, indexed by
the same finite type as a basis of `N`, have `∑ᵢ vᵢ ⊗ uᵢ` equal to the Casimir exactly when
`p (uᵢ) (vⱼ) = δ_ij` (`LinearMap.sum_tmul_eq_casimir_iff`). For a second perfect pairing `p'` of
`M'` and `N'`, maps `f : M' → M` and `g : N → N'` are adjoint, `p (f x) y = p' x (g y)`, exactly
when `g ⊗ id` applied to the Casimir of `p` agrees with `id ⊗ f` applied to that of `p'`
(`LinearMap.rTensor_casimir_eq_lTensor_casimir_iff`). For the form of a module `M` in which the
vectors of a finite basis `b` are orthogonal with `⟨b i, b i⟩ = w i` invertible, the Casimir is
`∑ᵢ (w i)⁻¹ b i ⊗ b i` (`Module.Basis.casimir_weightedToDual`).

**The Gram-matrix form.** For a pairing `g : M × M → R` of a module with itself and a finite
basis `Δ` of `M`, write `g_ab = g (Δ_a) (Δ_b)` for its Gram matrix and `g^ab` for the inverse
matrix, which exists because `g` is perfect. The left dual basis is `Δ^a = ∑_b g^ab Δ_b`
(`LinearMap.leftDualBasis_apply_eq_sum_inv_toMatrix₂_smul`), so the Casimir is

`∑_(a, b) g^ab Δ_a ⊗ Δ_b`

(`LinearMap.casimir_eq_sum_sum_inv_toMatrix₂_smul_tmul`), the order of the two factors being that
of the indices of `g^ab`. For the Poincaré pairing `g(x, y) = ∫_X x ⌣ y` on the rational cohomology
of a closed oriented manifold this is the ordered Casimir which, by the Künneth theorem and
Poincaré duality, represents the class of the diagonal in `H^*(X × X)`; through it the splitting
axiom of Gromov–Witten theory contracts the two branches at a node (Kontsevich–Manin, 2.2.6).
Only the algebra of the Casimir is developed here. For the anti-diagonal pairing of a basis
`1, H, …, Hⁿ` with `g(Hⁱ, Hʲ) = 1` exactly when `i + j = n`, as for the cohomology of `ℂPⁿ`, the
Casimir is `∑ᵢ Hⁱ ⊗ Hⁿ⁻ⁱ` (`LinearMap.casimir_eq_sum_tmul_rev`).

**The contraction of the Casimir.** Evaluating `g` on its own Casimir gives `∑_(a, b) g^ab g_ab`.
If exchanging the arguments of `g` on basis vectors multiplies by a factor depending on the first
index, `g (Δ_b) (Δ_a) = s_a g (Δ_a) (Δ_b)`, then this contraction is `∑_a s_a`
(`LinearMap.lift_casimir_eq_sum`). For a graded-symmetric pairing, with `Δ_a` of degree `d_a`,
`g (Δ_b) (Δ_a) = (-1)^(d_a d_b) g (Δ_a) (Δ_b)` and `g_ab = 0` unless `d_a + d_b` is even, as for the
Poincaré pairing of an even-dimensional manifold, it is the alternating count `∑_a (-1)^(d_a)`,
the Euler characteristic (`LinearMap.lift_casimir_eq_sum_neg_one_pow`). On the two-torus, with basis
`1, α, β, pt` of degrees `0, 1, 1, 2`, it is `1 + 1 - 1 - 1 = 0`, while the unsigned count of basis
vectors is `4`.

**Products from trilinear forms.** The product `a ⋆ b` defined by a trilinear form `I` through `p`
(`LinearMap.trilinearProduct`) is the contraction of the Casimir against `I(a, b, ·)`
(`LinearMap.trilinearProduct_apply_eq_lid_rTensor_casimir`). For the Gromov–Witten three-point
correlator this is the quantum product `a ⋆ b = ∑_j ⟨a, b, e_j⟩ e^j`: the product is the
three-point correlator with its third insertion joined to the output by the diagonal.

## Main definitions

* `LinearMap.casimir`: the Casimir `∑ᵢ eᵢ ⊗ eⁱ ∈ N ⊗ M` of a perfect pairing `p : M × N → R`.

## Main results

* `LinearMap.casimir_eq_sum_tmul_leftDualBasis`: the Casimir in any finite basis.
* `LinearMap.lid_rTensor_casimir`, `LinearMap.rid_lTensor_casimir`, `LinearMap.eq_casimir_iff`:
  the Casimir is the copairing of `p`, and is characterised by this.
* `LinearMap.equivFinsuppOfBasisLeft_apply_eq_lid_rTensor`: the coordinates of a tensor along a
  basis of `N` are its contractions against the left dual basis.
* `LinearMap.eq_of_forall_lid_rTensor_eq`: a tensor in `N ⊗ P` is determined by its contractions
  against the functionals `p x`.
* `LinearMap.sum_tmul_eq_casimir_iff`: `∑ᵢ vᵢ ⊗ uᵢ` is the Casimir exactly when `u` and `v` are dual
  families for `p`.
* `LinearMap.rTensor_casimir_eq_lTensor_casimir_iff`: maps `f` and `g` are adjoint for two perfect
  pairings exactly when `g ⊗ id` and `id ⊗ f` agree on their Casimirs.
* `Module.Basis.casimir_weightedToDual`: the Casimir of the weighted form of a finite basis with
  invertible weights.
* `LinearMap.casimir_flip`: the Casimir of the flipped pairing is the swapped Casimir.
* `LinearMap.casimir_id_eq_coevaluation`: for the evaluation pairing it is `coevaluation K V 1`.
* `LinearMap.casimir_eq_sum_sum_inv_toMatrix₂_smul_tmul`: the Gram-matrix form, in bases of `M`
  and `N`; for one basis of a module paired with itself this is the ordered Casimir.
* `LinearMap.lift_casimir_eq_sum`, `LinearMap.lift_casimir_eq_sum_neg_one_pow`: the contraction of
  a pairing with its Casimir, and the Euler characteristic of a graded-symmetric pairing.

## References

* M. Kontsevich and Yu. Manin, *Gromov–Witten classes, quantum cohomology, and enumerative
  geometry*, Comm. Math. Phys. 164 (1994), 525–562, §2.2.6 (the Casimir and the splitting axiom).
-/

public section

open Module TensorProduct

namespace LinearMap

section CommSemiring

variable {ι κ R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair]

/-- The tensor `∑ᵢ eᵢ ⊗ eⁱ` of a finite basis `e` and its left dual basis does not depend on `e`. -/
private theorem sum_tmul_leftDualBasis_eq [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : Basis ι R N) (f : Basis κ R N) :
    ∑ i, e i ⊗ₜ[R] p.leftDualBasis e i = ∑ j, f j ⊗ₜ[R] p.leftDualBasis f j := by
  calc ∑ i, e i ⊗ₜ[R] p.leftDualBasis e i
      = ∑ i, (∑ j, f.repr (e i) j • f j) ⊗ₜ[R] p.leftDualBasis e i := by
        simp only [f.sum_repr]
    _ = ∑ j, f j ⊗ₜ[R] ∑ i, p (p.leftDualBasis f j) (e i) • p.leftDualBasis e i := by
        simp only [sum_tmul, tmul_sum, smul_tmul, apply_leftDualBasis_eq_repr]
        exact Finset.sum_comm
    _ = ∑ j, f j ⊗ₜ[R] p.leftDualBasis f j := by
        simp only [sum_apply_smul_leftDualBasis]

/-- **The coordinates of a tensor along a basis are its contractions with the left dual basis.**
The `i`-th coordinate in `P` of `u ∈ N ⊗ P` along the basis `e` of `N` is the contraction of its
`N` factor against `p (eⁱ)`. -/
theorem equivFinsuppOfBasisLeft_apply_eq_lid_rTensor {P : Type*} [AddCommMonoid P] [Module R P]
    [DecidableEq ι] [Finite ι] (e : Basis ι R N) (u : N ⊗[R] P) (i : ι) :
    equivFinsuppOfBasisLeft e u i =
      TensorProduct.lid R P ((p (p.leftDualBasis e i)).rTensor P u) := by
  have : FunLike.evalLinearMap _ _ i ∘ₗ (equivFinsuppOfBasisLeft e).toLinearMap =
      (TensorProduct.lid R P).toLinearMap ∘ₗ (p (p.leftDualBasis e i)).rTensor P :=
    TensorProduct.ext' fun y m ↦ by simp [apply_leftDualBasis_eq_repr]
  exact LinearMap.congr_fun this u

variable [Module.Free R N] [Module.Finite R N]

/-- The **Casimir** of a perfect pairing `p : M × N → R` on a finite free module `N`: the tensor
`∑ᵢ eᵢ ⊗ eⁱ ∈ N ⊗ M` of a finite basis `e` of `N` and its left dual basis `eⁱ` of `M`, with
`p (eⁱ) (eⱼ) = δᵢⱼ`. It does not depend on `e` (`LinearMap.casimir_eq_sum_tmul_leftDualBasis`). -/
noncomputable def casimir : N ⊗[R] M :=
  ∑ i, Free.chooseBasis R N i ⊗ₜ[R] p.leftDualBasis (Free.chooseBasis R N) i

/-- **The Casimir in a basis.** For every finite basis `e` of `N`, the Casimir of `p` is
`∑ᵢ eᵢ ⊗ eⁱ`, for the left dual basis `eⁱ` of `e`. -/
theorem casimir_eq_sum_tmul_leftDualBasis [Fintype ι] [DecidableEq ι] (e : Basis ι R N) :
    p.casimir = ∑ i, e i ⊗ₜ[R] p.leftDualBasis e i :=
  sum_tmul_leftDualBasis_eq p _ e

/-- **The Casimir is a copairing**: contracting its `N` factor against `p x` gives back `x`. -/
@[simp]
theorem lid_rTensor_casimir (x : M) : TensorProduct.lid R M ((p x).rTensor M p.casimir) = x := by
  simp [casimir_eq_sum_tmul_leftDualBasis p (Free.chooseBasis R N),
    sum_apply_smul_leftDualBasis]

/-- **The Casimir is a copairing**: contracting its `M` factor against `p (·) y` gives back `y`. -/
@[simp]
theorem rid_lTensor_casimir (y : N) :
    TensorProduct.rid R N ((p.flip y).lTensor N p.casimir) = y := by
  simp [casimir_eq_sum_tmul_leftDualBasis p (Free.chooseBasis R N), apply_leftDualBasis_eq_repr,
    Basis.sum_repr]

/-- **Contractions against a perfect pairing separate tensors**: two tensors in `N ⊗ P`, for any
module `P`, are equal when all contractions of their `N` factors against the functionals `p x`
agree. -/
theorem eq_of_forall_lid_rTensor_eq {P : Type*} [AddCommMonoid P] [Module R P] {s t : N ⊗[R] P}
    (h : ∀ x, TensorProduct.lid R P ((p x).rTensor P s) =
      TensorProduct.lid R P ((p x).rTensor P t)) : s = t := by
  let e := Free.chooseBasis R N
  refine (equivFinsuppOfBasisLeft e).injective (Finsupp.ext fun i ↦ ?_)
  rw [p.equivFinsuppOfBasisLeft_apply_eq_lid_rTensor,
    p.equivFinsuppOfBasisLeft_apply_eq_lid_rTensor, h]

/-- **The Casimir is the only copairing of `p`**: a tensor `t ∈ N ⊗ M` is the Casimir exactly when
contracting its `N` factor against `p x` gives back `x` for every `x`. -/
theorem eq_casimir_iff {t : N ⊗[R] M} :
    t = p.casimir ↔ ∀ x, TensorProduct.lid R M ((p x).rTensor M t) = x :=
  ⟨fun h x ↦ h ▸ p.lid_rTensor_casimir x, fun h ↦
    p.eq_of_forall_lid_rTensor_eq fun x ↦ by rw [h, lid_rTensor_casimir]⟩

/-- **The dual-basis criterion for the Casimir**: for families `v` of `N` and `u` of `M` indexed by
the same finite type as a basis of `N`, the tensor `∑ᵢ vᵢ ⊗ uᵢ` is the Casimir of `p` exactly when
`p (uᵢ) (vⱼ) = δ_ij`. Neither family is assumed to be a basis. -/
theorem sum_tmul_eq_casimir_iff [Fintype ι] [DecidableEq ι] (e : Basis ι R N) (v : ι → N)
    (u : ι → M) :
    ∑ i, v i ⊗ₜ[R] u i = p.casimir ↔ ∀ i j, p (u i) (v j) = if i = j then 1 else 0 := by
  -- the identification `φ : M ≃ N` with `φ (eⁱ) = eᵢ` turns `p` into the form `e.toDual`
  let φ : M ≃ₗ[R] N := (p.leftDualBasis e).equiv e (.refl ι)
  have hφ (x : M) (y : N) : e.toDual (φ x) y = p x y := by
    have h : e.toDual ∘ₗ φ.toLinearMap = p :=
      (p.leftDualBasis e).ext fun i ↦ e.ext fun j ↦ by
        simp [φ, Basis.toDual_apply, eq_comm (a := i)]
    exact LinearMap.congr_fun₂ h x y
  have hcas : φ.toLinearMap.lTensor N p.casimir = ∑ i, e i ⊗ₜ[R] e i := by
    simp [p.casimir_eq_sum_tmul_leftDualBasis e, φ]
  rw [← (φ.lTensor N).injective.eq_iff, ← LinearEquiv.coe_toLinearMap, LinearEquiv.coe_lTensor,
    hcas, map_sum]
  simp only [lTensor_tmul, LinearEquiv.coe_toLinearMap, e.sum_tmul_eq_sum_tmul_self_iff,
    e.toDual_comm (v _), hφ]
  rw [forall_comm]
  simp only [eq_comm]

/-- **The Casimir detects adjoint maps**: for perfect pairings `p` of `M` and `N` and `p'` of `M'`
and `N'`, linear maps `f : M' → M` and `g : N → N'` satisfy `p (f x) y = p' x (g y)` for all `x`
and `y` exactly when `g ⊗ id` sends the Casimir of `p` to the image of the Casimir of `p'` under
`id ⊗ f`. For `p = p'` this characterises the adjoint endomorphisms. -/
theorem rTensor_casimir_eq_lTensor_casimir_iff {M' N' : Type*} [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N'] [Module R N'] [Module.Free R N'] [Module.Finite R N']
    (p' : M' →ₗ[R] N' →ₗ[R] R) [p'.IsPerfPair] (g : N →ₗ[R] N') (f : M' →ₗ[R] M) :
    g.rTensor M p.casimir = f.lTensor N' p'.casimir ↔ ∀ x y, p (f x) y = p' x (g y) := by
  -- contracted against `p' x`, the right side is `f x` and the left side is the `z` which
  -- represents the functional `p' x ∘ g`
  have hr (x : M') : TensorProduct.lid R M ((p' x).rTensor M (f.lTensor N' p'.casimir)) = f x := by
    have h : (TensorProduct.lid R M).toLinearMap ∘ₗ (p' x).rTensor M ∘ₗ f.lTensor N' =
        f ∘ₗ (TensorProduct.lid R M').toLinearMap ∘ₗ (p' x).rTensor M' :=
      TensorProduct.ext' fun y m ↦ by simp
    simpa only [comp_apply, LinearEquiv.coe_toLinearMap, lid_rTensor_casimir] using
      LinearMap.congr_fun h p'.casimir
  have hl (x : M') (z : M) (hz : p z = p' x ∘ₗ g) :
      TensorProduct.lid R M ((p' x).rTensor M (g.rTensor M p.casimir)) = z := by
    rw [← rTensor_comp_apply, ← hz, lid_rTensor_casimir]
  refine ⟨fun h x y ↦ ?_, fun h ↦ p'.eq_of_forall_lid_rTensor_eq fun x ↦ ?_⟩
  · obtain ⟨z, hz⟩ := (IsPerfPair.bijective_left p).surjective (p' x ∘ₗ g)
    rw [← hr x, ← h, hl x z hz, hz, comp_apply]
  · rw [hr, hl x (f x) (LinearMap.ext (h x))]

/-- **The Casimir of the flipped pairing is the swapped Casimir.** -/
theorem casimir_flip [Module.Free R M] [Module.Finite R M] :
    p.flip.casimir = TensorProduct.comm R N M p.casimir := by
  let e := Free.chooseBasis R N
  simp [p.flip.casimir_eq_sum_tmul_leftDualBasis (p.leftDualBasis e),
    p.casimir_eq_sum_tmul_leftDualBasis e]

/-- **The Casimir of an anti-diagonal pairing.** If `p (fᵢ) (eⱼ)` is `1` when `i + j = n` and `0`
otherwise, then the Casimir of `p` is `∑ᵢ eᵢ ⊗ fₙ₋ᵢ`. For the basis `1, H, …, Hⁿ` of the
cohomology of `ℂPⁿ` and the Poincaré pairing, this is `∑ᵢ Hⁱ ⊗ Hⁿ⁻ⁱ`. -/
theorem casimir_eq_sum_tmul_rev {n : ℕ} (e : Basis (Fin (n + 1)) R N) {f : Fin (n + 1) → M}
    (h : ∀ i j : Fin (n + 1), p (f i) (e j) = if (i : ℕ) + j = n then 1 else 0) :
    p.casimir = ∑ i, e i ⊗ₜ[R] f i.rev := by
  simp only [p.casimir_eq_sum_tmul_leftDualBasis e, p.coe_leftDualBasis_eq_comp_rev e h,
    Function.comp_apply]

/-- **Products from trilinear forms contract the Casimir.** The product `a ⋆ b` that a trilinear
form `I` defines through `p` is the contraction of the Casimir against `I(a, b, ·)`. -/
theorem trilinearProduct_apply_eq_lid_rTensor_casimir {V W : Type*} [AddCommMonoid V]
    [Module R V] [AddCommMonoid W] [Module R W] (I : V →ₗ[R] W →ₗ[R] N →ₗ[R] R) (a : V) (b : W) :
    p.trilinearProduct I a b = TensorProduct.lid R M ((I a b).rTensor M p.casimir) := by
  simp [casimir_eq_sum_tmul_leftDualBasis p (Free.chooseBasis R N),
    p.trilinearProduct_apply_eq_sum (Free.chooseBasis R N)]

end CommSemiring

/-- **The Casimir of the evaluation pairing is the coevaluation.** For a finite-dimensional vector
space `V`, the Casimir of the evaluation pairing `V* × V → K` is Mathlib's canonical tensor
`∑ᵢ bᵢ ⊗ bᵢ* = coevaluation K V 1`. -/
theorem casimir_id_eq_coevaluation (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    (LinearMap.id : Dual K V →ₗ[K] V →ₗ[K] K).casimir = coevaluation K V 1 := by
  classical
  set b := Basis.ofVectorSpace K V
  have hb : ⇑(LinearMap.id.leftDualBasis b) = fun i ↦ b.coord i :=
    ((LinearMap.id.eq_leftDualBasis_iff b).2 fun i j ↦ by
      simp [Finsupp.single_apply, eq_comm]).symm
  rw [casimir_eq_sum_tmul_leftDualBasis _ b, coevaluation_apply_one, hb]

section CommRing

variable {ι R M N : Type*} [Fintype ι] [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (p : M →ₗ[R] N →ₗ[R] R)
  [p.IsPerfPair]

/-- **The Casimir through the inverse Gram matrix.** For finite bases `b` of `M` and `e` of `N`
indexed by the same type, with Gram matrix `G_ij = p (bᵢ) (eⱼ)`, the Casimir of `p` is
`∑_(i, j) (G⁻¹)ᵢⱼ eᵢ ⊗ bⱼ`. For a pairing `g` of `M` with itself and one basis `Δ` of `M`, with
Gram matrix `g_ab = g (Δ_a) (Δ_b)` and inverse matrix `g^ab`, this is the ordered Casimir
`∑_(a, b) g^ab Δ_a ⊗ Δ_b`. -/
theorem casimir_eq_sum_sum_inv_toMatrix₂_smul_tmul [DecidableEq ι] [Module.Free R N]
    [Module.Finite R N] (b : Basis ι R M) (e : Basis ι R N) :
    p.casimir = ∑ i, ∑ j, (toMatrix₂ b e p)⁻¹ i j • (e i ⊗ₜ[R] b j) := by
  simp only [p.casimir_eq_sum_tmul_leftDualBasis e,
    p.leftDualBasis_apply_eq_sum_inv_toMatrix₂_smul b e, tmul_sum, tmul_smul]

/-- **The contraction of a pairing with its Casimir.** Let `g` be a perfect pairing of `M` with
itself and `Δ` a finite basis of `M`. If exchanging the arguments of `g` on basis vectors
multiplies by `s`, `g (Δ_b) (Δ_a) = s_a g (Δ_a) (Δ_b)`, then evaluating `g` on its Casimir,
`∑_(a, b) g^ab g_ab`, gives `∑_a s_a`. For a symmetric pairing it is the rank of `M`. -/
theorem lift_casimir_eq_sum [Module.Free R M] [Module.Finite R M] (g : M →ₗ[R] M →ₗ[R] R)
    [g.IsPerfPair] (Δ : Basis ι R M) (s : ι → R)
    (h : ∀ a b, g (Δ b) (Δ a) = s a * g (Δ a) (Δ b)) :
    TensorProduct.lift g g.casimir = ∑ a, s a := by
  classical
  set G := toMatrix₂ Δ Δ g
  have hG : G * G⁻¹ = 1 := G.mul_nonsing_inv (Basis.isUnit_det_of_isPerfPair Δ Δ g ‹_›)
  -- In matrix form the contraction is the trace of `G⁻¹ diag(s) G`, since `Gᵀ = diag(s) G`.
  calc TensorProduct.lift g g.casimir = (G⁻¹ * Matrix.diagonal s * G).trace := by
        simp only [g.casimir_eq_sum_sum_inv_toMatrix₂_smul_tmul Δ Δ, map_sum, map_smul, lift.tmul,
          Matrix.trace, Matrix.diag, Matrix.mul_apply (M := G⁻¹ * Matrix.diagonal s),
          Matrix.mul_diagonal, smul_eq_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [G, toMatrix₂_apply, h b a]
        ring
    _ = ∑ a, s a := by
        rw [Matrix.trace_mul_cycle, hG, one_mul, Matrix.trace_diagonal]

/-- **The Casimir contraction of a graded-symmetric pairing is the Euler characteristic.** Let `g`
be a perfect pairing of `M` with itself and `Δ` a finite basis of `M`, with `Δ_a` of degree `d_a`.
If `g` is graded symmetric, `g (Δ_b) (Δ_a) = (-1)^(d_a d_b) g (Δ_a) (Δ_b)`, and pairs basis vectors
trivially unless the sum of their degrees is even, as the Poincaré pairing of a closed
even-dimensional manifold does, then evaluating `g` on its Casimir gives `∑_a (-1)^(d_a)`. -/
theorem lift_casimir_eq_sum_neg_one_pow [Module.Free R M] [Module.Finite R M]
    (g : M →ₗ[R] M →ₗ[R] R) [g.IsPerfPair] (Δ : Basis ι R M) (d : ι → ℕ)
    (hsymm : ∀ a b, g (Δ b) (Δ a) = (-1) ^ (d a * d b) * g (Δ a) (Δ b))
    (heven : ∀ a b, g (Δ a) (Δ b) ≠ 0 → Even (d a + d b)) :
    TensorProduct.lift g g.casimir = ∑ a, (-1) ^ d a :=
  lift_casimir_eq_sum g Δ _ fun a b ↦ by
    rw [hsymm]
    by_cases h0 : g (Δ a) (Δ b) = 0
    · simp [h0]
    · congr 1
      rcases Nat.even_or_odd (d a) with ha | ha
      · rw [ha.neg_one_pow, (ha.mul_right _).neg_one_pow]
      · have hb : Odd (d b) := Nat.not_even_iff_odd.1 fun hb ↦
          Nat.not_even_iff_odd.2 ha ((Nat.even_add.1 (heven a b h0)).2 hb)
        rw [ha.neg_one_pow, (ha.mul hb).neg_one_pow]

end CommRing

end LinearMap

/-! ### The weighted form of a basis -/

namespace Module.Basis

variable {ι R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [DecidableEq ι] (b : Basis ι R M) {w w' : ι → R}

/-- **The Casimir of the weighted form of a finite basis**: if the weights `w` and `w'` are inverse
to each other, the Casimir of `b.weightedToDual w` is `∑ᵢ w' i • b i ⊗ b i`. -/
theorem casimir_weightedToDual [Fintype ι] [Module.Free R M] [Module.Finite R M]
    [(b.weightedToDual w).IsPerfPair] (hw : ∀ i, w i * w' i = 1) :
    (b.weightedToDual w).casimir = ∑ i, w' i • (b i ⊗ₜ[R] b i) := by
  have h : (fun i ↦ w' i • b i) = (b.weightedToDual w).leftDualBasis b :=
    ((b.weightedToDual w).eq_leftDualBasis_iff b).2 fun i j ↦ by
      rw [b.weightedToDual_smul_apply hw]
      exact if_congr eq_comm rfl rfl
  simp [(b.weightedToDual w).casimir_eq_sum_tmul_leftDualBasis b, ← h]

end Module.Basis
