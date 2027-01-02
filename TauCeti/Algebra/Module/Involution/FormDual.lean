/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Involution
public import TauCeti.LinearAlgebra.Dual.FiniteProjective
import TauCeti.Logic.Function.Basic

/-!
# Duality with coefficients in a module with involution

For a module with involution `J` on `M`, the coefficient dual of a left module `P` is
`D P = Hom_R(P, M)`. The first action on `M` defines linearity of a functional and the
second defines scalar multiplication on `D P`. Evaluation into `D (D P)` therefore applies
`J` to the value of a functional.

When the second action identifies `R` with `End_R(M)`, `formDualEvalEquiv` identifies a
finite projective with its coefficient bidual, using `TauCeti.exists_sum_dual_smul_eq`.
The transpose `formTranspose` exchanges the arguments of a pairing and applies `J`;
its fixed points are the symmetric pairings `symmetricPairings`. On free modules,
`pairingBasisEquiv` describes the pairings by their values on basis vectors.
These constructions allow comparison with duality over the opposite ring. For an involution of a
commutative semiring whose second action is multiplication, such as the identity involution, the
coefficient dual is the ordinary dual (`formDualEquivDual`).

A nonsingular pairing `b : P ≃ D P` has an inverse form `inverseForm` on `D P`, which is symmetric
and nonsingular when `b` is symmetric, and corresponds to `b` under `b`. The orthogonal sum of two
nonsingular pairings is `prodForm`.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups
  of rings*, Definition R.1 and Remark R.11.
-/

public section

namespace TauCeti.ModuleWithInvolution

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  (J : ModuleWithInvolution R M)

-- The compiler needs the type synonym exposed to reuse the linear map instances.
-- The index selects the scalar action even though the underlying additive monoid ignores it.
/-- The coefficient dual `Hom_R(P, M)`, a left module via the second action on `M`. -/
@[expose] def FormDual (_J : ModuleWithInvolution R M) (P : Type*) [AddCommMonoid P] [Module R P] :=
  P →ₗ[R] M

variable {P Q U : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
  [AddCommMonoid U] [Module R U]

namespace FormDual

instance : AddCommMonoid (J.FormDual P) := inferInstanceAs (AddCommMonoid (P →ₗ[R] M))

instance {N : Type*} [AddCommGroup N] [Module R N] (K : ModuleWithInvolution R N) :
    AddCommGroup (K.FormDual P) := inferInstanceAs (AddCommGroup (P →ₗ[R] N))

instance : Module R (J.FormDual P) :=
  Module.compHom (P →ₗ[R] M) J.secondAction

instance : FunLike (J.FormDual P) P M := inferInstanceAs (FunLike (P →ₗ[R] M) P M)

instance : LinearMapClass (J.FormDual P) R P M :=
  inferInstanceAs (LinearMapClass (P →ₗ[R] M) R P M)

variable {J}

@[ext]
theorem ext {f g : J.FormDual P} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

variable (J) in
/-- Regard an ordinary linear map into `M` as a member of the coefficient dual. -/
def ofLinearMap : (P →ₗ[R] M) ≃+ J.FormDual P := AddEquiv.refl _

@[simp]
theorem ofLinearMap_apply (f : P →ₗ[R] M) (x : P) : ofLinearMap J f x = f x :=
  (rfl)

@[simp]
theorem ofLinearMap_symm_apply (f : J.FormDual P) (x : P) : (ofLinearMap J).symm f x = f x :=
  (rfl)

instance : IsZeroApply (J.FormDual P) where
instance : IsAddApply (J.FormDual P) where

instance {N : Type*} [AddCommGroup N] [Module R N] (K : ModuleWithInvolution R N) :
    IsNegApply (K.FormDual P) where

instance {N : Type*} [AddCommGroup N] [Module R N] (K : ModuleWithInvolution R N) :
    IsSubApply (K.FormDual P) where

instance {N : Type*} [AddCommGroup N] [Module R N] (K : ModuleWithInvolution R N) :
    IsSMulApply ℤ (K.FormDual P) where

@[simp]
theorem smul_apply (r : R) (f : J.FormDual P) (x : P) :
    (r • f) x = J.secondAction r (f x) := (rfl)

end FormDual

open FormDual

/-- Precomposition on the coefficient dual. -/
def formDualMap (u : P →ₗ[R] Q) : J.FormDual Q →ₗ[R] J.FormDual P where
  toFun f := ofLinearMap J (((ofLinearMap J).symm f).comp u)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem formDualMap_apply (u : P →ₗ[R] Q) (f : J.FormDual Q) (x : P) :
    J.formDualMap u f x = f (u x) := (rfl)

@[simp]
theorem formDualMap_id : J.formDualMap (LinearMap.id : P →ₗ[R] P) = LinearMap.id := by
  ext; simp

@[simp]
theorem formDualMap_comp (v : Q →ₗ[R] U) (u : P →ₗ[R] Q) :
    J.formDualMap (v ∘ₗ u) = J.formDualMap u ∘ₗ J.formDualMap v := by
  ext; simp

@[simp]
theorem formDualMap_zero : J.formDualMap (0 : P →ₗ[R] Q) = 0 := by
  ext; simp

@[simp]
theorem formDualMap_add (u v : P →ₗ[R] Q) :
    J.formDualMap (u + v) = J.formDualMap u + J.formDualMap v := by
  ext; simp

@[simp]
theorem formDualMap_neg {N Q : Type*} [AddCommGroup N] [Module R N] [AddCommGroup Q]
    [Module R Q] (K : ModuleWithInvolution R N) (u : P →ₗ[R] Q) :
    K.formDualMap (-u) = -K.formDualMap u := by
  ext; simp

@[simp]
theorem formDualMap_sub {N Q : Type*} [AddCommGroup N] [Module R N] [AddCommGroup Q]
    [Module R Q] (K : ModuleWithInvolution R N) (u v : P →ₗ[R] Q) :
    K.formDualMap (u - v) = K.formDualMap u - K.formDualMap v := by
  ext; simp

/-- Evaluation into the coefficient bidual, with the involution interchanging the actions. -/
def formDualEval (P : Type*) [AddCommMonoid P] [Module R P] :
    P →ₗ[R] J.FormDual (J.FormDual P) where
  toFun x := ofLinearMap J
    { toFun f := J (f x)
      map_add' _ _ := by simp
      map_smul' _ _ := by simp }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem formDualEval_apply (x : P) (f : J.FormDual P) :
    J.formDualEval P x f = J (f x) := (rfl)

/-- Evaluation commutes with dualizing twice. -/
theorem formDualEval_naturality (u : P →ₗ[R] Q) :
    J.formDualEval Q ∘ₗ u = J.formDualMap (J.formDualMap u) ∘ₗ J.formDualEval P := by
  ext; simp

/-- The triangle identity for coefficient duality. -/
@[simp]
theorem formDualMap_formDualEval_comp_formDualEval :
    J.formDualMap (J.formDualEval P) ∘ₗ J.formDualEval (J.FormDual P) = LinearMap.id := by
  ext; simp

/-- An ordinary functional `ψ` gives a linear family of rank-one coefficient functionals
`m ↦ (x ↦ ψ x • J m)`. -/
def formDualRankOne (ψ : Module.Dual R P) : M →ₗ[R] J.FormDual P where
  toFun m := ofLinearMap J (ψ.smulRight (J m))
  map_add' _ _ := by ext; simp [smul_add]
  map_smul' _ _ := by ext; simp

@[simp]
theorem formDualRankOne_apply (ψ : Module.Dual R P) (m : M) (x : P) :
    J.formDualRankOne ψ m x = ψ x • J m := (rfl)

@[simp]
theorem formDualRankOne_add (ψ χ : Module.Dual R P) :
    J.formDualRankOne (ψ + χ) = J.formDualRankOne ψ + J.formDualRankOne χ := by
  ext; simp [add_smul]

open MulOpposite in
/-- Scaling the ordinary functional on the right acts on the input by the second action. -/
theorem formDualRankOne_smul (r : Rᵐᵒᵖ) (ψ : Module.Dual R P) :
    J.formDualRankOne (r • ψ) = J.formDualRankOne ψ ∘ₗ J.secondAction r.unop := by
  ext
  simp [smul_eq_mul_unop, mul_smul]

@[simp]
theorem formDualMap_comp_formDualRankOne (u : P →ₗ[R] Q) (ψ : Module.Dual R Q) :
    J.formDualMap u ∘ₗ J.formDualRankOne ψ = J.formDualRankOne (ψ ∘ₗ u) := by
  ext; simp

section FiniteProjective

variable {ι : Type*} [Fintype ι] {b : ι → P} {ψ : ι → Module.Dual R P}

/-- A dual basis for `P` expands every coefficient functional into rank-one terms. -/
theorem sum_formDualRankOne_eq (hb : ∀ x, ∑ i, ψ i x • b i = x) (f : J.FormDual P) :
    ∑ i, J.formDualRankOne (ψ i) (J (f (b i))) = f := by
  ext x
  simpa using congrArg f (hb x)

variable [Module.Finite R P] [Module.Projective R P]

/-- Linear maps out of a finite projective module's coefficient dual are determined on
rank-one functionals. -/
theorem formDual_hom_ext {u v : J.FormDual P →ₗ[R] Q}
    (h : ∀ (φ : Module.Dual R P) (m : M), u (J.formDualRankOne φ m) = v (J.formDualRankOne φ m)) :
    u = v := by
  obtain ⟨_, _, _, hb⟩ := exists_sum_dual_smul_eq (R := R) (M := P)
  ext f
  conv_lhs => rw [← J.sum_formDualRankOne_eq hb f, map_sum]
  simp_rw [h, ← map_sum, J.sum_formDualRankOne_eq hb]

private theorem exists_formDual_retract :
    ∃ (n : ℕ) (i : J.FormDual P →ₗ[R] (Fin n → M)) (p : (Fin n → M) →ₗ[R] J.FormDual P),
      p ∘ₗ i = LinearMap.id := by
  obtain ⟨n, b, ψ, hb⟩ := exists_sum_dual_smul_eq (R := R) (M := P)
  refine ⟨n, LinearMap.pi fun j ↦ (ofLinearMap J).symm (J.formDualEval P (b j)),
    ∑ j, J.formDualRankOne (ψ j) ∘ₗ LinearMap.proj j, ?_⟩
  apply LinearMap.ext
  intro f
  simpa using J.sum_formDualRankOne_eq hb f

/-- The coefficient dual of a finite projective is finite for any finite coefficient. -/
instance FormDual.finite [Module.Finite R M] : Module.Finite R (J.FormDual P) :=
  have ⟨_, i, p, hp⟩ := J.exists_formDual_retract (P := P)
  .of_surjective p (LinearMap.surjective_of_comp_eq_id i p hp)

/-- The coefficient dual of a finite projective is projective for any projective coefficient. -/
instance FormDual.projective [Module.Projective R M] : Module.Projective R (J.FormDual P) :=
  have ⟨_, i, p, hp⟩ := J.exists_formDual_retract (P := P)
  .of_split i p hp

/-- **Coefficient biduality.** For finite projective `P`, evaluation into the coefficient
bidual is bijective as soon as the second action identifies `R` with `End_R(M)`. -/
theorem formDualEval_bijective (h : Function.Bijective J.secondAction) :
    Function.Bijective (J.formDualEval P) := by
  obtain ⟨n, b, ψ, hb⟩ := exists_sum_dual_smul_eq (R := R) (M := P)
  constructor
  · intro x y e
    have he (i : Fin n) : ψ i x = ψ i y := by
      apply h.injective
      ext m
      simpa using DFunLike.congr_fun e (J.formDualRankOne (ψ i) m)
    rw [← hb x, ← hb y]
    simp_rw [he]
  · intro F
    choose r hr using fun i ↦ h.surjective
      ((ofLinearMap J).symm F ∘ₗ J.formDualRankOne (ψ i))
    refine ⟨∑ i, r i • b i, ?_⟩
    ext f
    have hf := congrArg F (J.sum_formDualRankOne_eq hb f)
    simp only [map_sum] at hf
    rw [← hf]
    simp [hr]

/-- Evaluation identifies a finite projective with its coefficient bidual. -/
noncomputable def formDualEvalEquiv (h : Function.Bijective J.secondAction) :
    P ≃ₗ[R] J.FormDual (J.FormDual P) :=
  LinearEquiv.ofBijective (J.formDualEval P) (J.formDualEval_bijective h)

@[simp]
theorem formDualEvalEquiv_apply (h : Function.Bijective J.secondAction) (x : P) :
    J.formDualEvalEquiv h x = J.formDualEval P x := (rfl)

@[simp]
theorem formDualEval_formDualEvalEquiv_symm (h : Function.Bijective J.secondAction)
    (F : J.FormDual (J.FormDual P)) :
    J.formDualEval P ((J.formDualEvalEquiv h).symm F) = F :=
  (J.formDualEvalEquiv h).apply_symm_apply F

/-- Restriction to the rank-one family of `φ` recovers the second action of the value of
`φ` on the vector represented by `F`. -/
@[simp]
theorem secondAction_apply_formDualEvalEquiv_symm (h : Function.Bijective J.secondAction)
    (F : J.FormDual (J.FormDual P)) (φ : Module.Dual R P) :
    J.secondAction (φ ((J.formDualEvalEquiv h).symm F)) =
      (ofLinearMap J).symm F ∘ₗ J.formDualRankOne φ := by
  ext m
  have he := DFunLike.congr_fun (J.formDualEval_formDualEvalEquiv_symm h F)
    (J.formDualRankOne φ m)
  rw [formDualEval_apply] at he
  simpa using he

end FiniteProjective

section Prod

variable (P Q)

/-- The coefficient dual of a direct sum is the direct sum of the coefficient duals. -/
def formDualProdEquiv : (J.FormDual P × J.FormDual Q) ≃ₗ[R] J.FormDual (P × Q) where
  toFun f := J.formDualMap (LinearMap.fst R P Q) f.1 + J.formDualMap (LinearMap.snd R P Q) f.2
  invFun f := (J.formDualMap (LinearMap.inl R P Q) f, J.formDualMap (LinearMap.inr R P Q) f)
  map_add' f g := by ext; simp [add_add_add_comm]
  map_smul' r f := by ext; simp
  left_inv f := by ext <;> simp
  right_inv f := by ext x; simp [← map_add]

variable {P Q}

/-- A pair of functionals on `P` and `Q` is applied to `P × Q` by adding the values. -/
@[simp]
theorem formDualProdEquiv_apply (f : J.FormDual P × J.FormDual Q) (x : P × Q) :
    J.formDualProdEquiv P Q f x = f.1 x.1 + f.2 x.2 := (rfl)

/-- A functional on `P × Q` corresponds to its restrictions to `P` and `Q`. -/
@[simp]
theorem formDualProdEquiv_symm_apply (f : J.FormDual (P × Q)) :
    (J.formDualProdEquiv P Q).symm f =
      (J.formDualMap (LinearMap.inl R P Q) f, J.formDualMap (LinearMap.inr R P Q) f) := (rfl)

end Prod

/-- Transpose a coefficient pairing by exchanging its arguments and applying the involution. -/
def formTranspose : (P →ₗ[R] J.FormDual Q) ≃+ (Q →ₗ[R] J.FormDual P) where
  toFun B := J.formDualMap B ∘ₗ J.formDualEval Q
  invFun B := J.formDualMap B ∘ₗ J.formDualEval P
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_add' _ _ := by ext; simp

theorem formTranspose_def (B : P →ₗ[R] J.FormDual Q) :
    J.formTranspose B = J.formDualMap B ∘ₗ J.formDualEval Q := (rfl)

@[simp]
theorem formTranspose_apply (B : P →ₗ[R] J.FormDual Q) (y : Q) (x : P) :
    J.formTranspose B y x = J (B x y) := (rfl)

@[simp]
theorem formTranspose_symm :
    (J.formTranspose (P := P) (Q := Q)).symm = J.formTranspose := (rfl)

@[simp]
theorem formTranspose_formTranspose (B : P →ₗ[R] J.FormDual Q) :
    J.formTranspose (J.formTranspose B) = B := by
  ext; simp

/-- The symmetrization `B + Bᵗ` of a pairing of `P` with itself is symmetric. -/
theorem formTranspose_add_formTranspose_self (B : P →ₗ[R] J.FormDual P) :
    J.formTranspose (B + J.formTranspose B) = B + J.formTranspose B := by
  rw [map_add, formTranspose_formTranspose, add_comm]

/-- The transpose of the pullback of a pairing along `u` and `v` is the pullback of the transpose
along `v` and `u`. -/
@[simp]
theorem formTranspose_formDualMap_comp_comp {P' Q' : Type*} [AddCommMonoid P'] [Module R P']
    [AddCommMonoid Q'] [Module R Q'] (B : P →ₗ[R] J.FormDual Q) (u : P' →ₗ[R] P) (v : Q' →ₗ[R] Q) :
    J.formTranspose (J.formDualMap v ∘ₗ B ∘ₗ u) = J.formDualMap u ∘ₗ J.formTranspose B ∘ₗ v := by
  ext; simp

/-- The group of symmetric pairings on `P`: those equal to their transpose. -/
def symmetricPairings {N : Type*} [AddCommGroup N] [Module R N] (K : ModuleWithInvolution R N)
    (P : Type*) [AddCommMonoid P] [Module R P] : AddSubgroup (P →ₗ[R] K.FormDual P) :=
  (K.formTranspose (P := P) (Q := P)).toAddMonoidHom.eqLocus (AddMonoidHom.id _)

@[simp]
theorem mem_symmetricPairings {N : Type*} [AddCommGroup N] [Module R N]
    {K : ModuleWithInvolution R N} {B : P →ₗ[R] K.FormDual P} :
    B ∈ K.symmetricPairings P ↔ K.formTranspose B = B :=
  Iff.rfl

/-- A pairing is freely determined by its values on pairs of basis vectors. -/
noncomputable def pairingBasisEquiv {ι κ : Type*} (b : Module.Basis ι R P)
    (c : Module.Basis κ R Q) : (ι → κ → M) ≃+ (P →ₗ[R] J.FormDual Q) :=
  (AddEquiv.piCongrRight fun _ ↦ (c.constr ℕ).toAddEquiv.trans (ofLinearMap J)).trans
    (b.constr ℕ).toAddEquiv

@[simp]
theorem pairingBasisEquiv_basis {ι κ : Type*} (b : Module.Basis ι R P) (c : Module.Basis κ R Q)
    (m : ι → κ → M) (i : ι) (j : κ) : J.pairingBasisEquiv b c m (b i) (c j) = m i j := by
  simp [pairingBasisEquiv]

/-- The inverse of `pairingBasisEquiv` reads off the values on pairs of basis vectors. -/
@[simp]
theorem pairingBasisEquiv_symm_apply {ι κ : Type*} (b : Module.Basis ι R P)
    (c : Module.Basis κ R Q) (φ : P →ₗ[R] J.FormDual Q) (i : ι) (j : κ) :
    (J.pairingBasisEquiv b c).symm φ i j = φ (b i) (c j) := by
  obtain ⟨m, rfl⟩ := (J.pairingBasisEquiv b c).surjective φ
  simp

/-- Two pairings which agree on pairs of basis vectors are equal. -/
theorem pairing_ext_basis {ι κ : Type*} (b : Module.Basis ι R P) (c : Module.Basis κ R Q)
    {φ ψ : P →ₗ[R] J.FormDual Q} (h : ∀ i j, φ (b i) (c j) = ψ (b i) (c j)) : φ = ψ :=
  b.ext fun i ↦ (ofLinearMap J).symm.injective <| c.ext fun j ↦ by simpa using h i j

/-- The pairings of `R` with itself are the elements of the coefficient: `m` corresponds to the
pairing `(r, s) ↦ s • (r ⋆ m)`, where `⋆` is the second action, and a pairing to its value at
`(1, 1)`. -/
def pairingSelfEquiv : M ≃+ (R →ₗ[R] J.FormDual R) :=
  ((LinearMap.ringLmapEquivSelf R ℕ M).symm.toAddEquiv.trans (ofLinearMap J)).trans
    (LinearMap.ringLmapEquivSelf R ℕ (J.FormDual R)).symm.toAddEquiv

@[simp]
theorem pairingSelfEquiv_apply (m : M) (r s : R) :
    J.pairingSelfEquiv m r s = s • J.secondAction r m := by
  simp [pairingSelfEquiv]

@[simp]
theorem pairingSelfEquiv_symm_apply (φ : R →ₗ[R] J.FormDual R) :
    J.pairingSelfEquiv.symm φ = φ 1 1 :=
  (rfl)

variable {J} in
/-- A pairing of `R` with itself is determined by its value at `(1, 1)`. -/
theorem pairing_self_apply (φ : R →ₗ[R] J.FormDual R) (r s : R) :
    φ r s = s • J.secondAction r (φ 1 1) := by
  rw [← pairingSelfEquiv_symm_apply, ← pairingSelfEquiv_apply, AddEquiv.apply_symm_apply]

/-- The pullback of a pairing `φ` along the maps `r ↦ r • v` and `r ↦ r • w` from `R` is the pairing
of `R` with itself given by `φ (v, w)`. -/
@[simp]
theorem formDualMap_toSpanSingleton_comp_comp_toSpanSingleton (φ : P →ₗ[R] J.FormDual Q) (v : P)
    (w : Q) : J.formDualMap (LinearMap.toSpanSingleton R Q w) ∘ₗ φ ∘ₗ
      LinearMap.toSpanSingleton R P v = J.pairingSelfEquiv (φ v w) :=
  LinearMap.ext_ring (FormDual.ext fun r ↦ by simp)

/-- The transpose of the pairing of `R` with itself given by `m` is the one given by `J m`. -/
@[simp]
theorem formTranspose_pairingSelfEquiv (m : M) :
    J.formTranspose (J.pairingSelfEquiv m) = J.pairingSelfEquiv (J m) :=
  LinearMap.ext fun r ↦ FormDual.ext fun s ↦ by simp

/-- Full faithfulness of coefficient duality on maps into a reflexive module. -/
theorem formDualMap_bijective (he : Function.Bijective (J.formDualEval Q)) :
    Function.Bijective (J.formDualMap (P := P) (Q := Q)) := by
  let e := LinearEquiv.ofBijective _ he
  let a : (P →ₗ[R] Q) ≃+ (P →ₗ[R] J.FormDual (J.FormDual Q)) :=
    (LinearEquiv.refl R P).arrowCongrAddEquiv e
  have ha (u : P →ₗ[R] Q) : J.formDualMap u = J.formTranspose (a u) := by
    ext
    simp [a, e]
  rw [funext ha]
  exact J.formTranspose.bijective.comp a.bijective

/-- A retract `P` of a reflexive module `Q` is reflexive. -/
theorem formDualEval_bijective_of_comp_eq_id (i : P →ₗ[R] Q) (p : Q →ₗ[R] P)
    (h : p ∘ₗ i = LinearMap.id) (hQ : Function.Bijective (J.formDualEval Q)) :
    Function.Bijective (J.formDualEval P) := by
  have hd : J.formDualMap (J.formDualMap p) ∘ₗ J.formDualMap (J.formDualMap i) = LinearMap.id := by
    rw [← formDualMap_comp, ← formDualMap_comp, h, formDualMap_id, formDualMap_id]
  exact Function.bijective_of_retract (a := i) (c := p) (b := J.formDualMap (J.formDualMap i))
    (d := J.formDualMap (J.formDualMap p)) hQ (LinearMap.congr_fun (J.formDualEval_naturality i))
    (LinearMap.congr_fun (J.formDualEval_naturality p)) (LinearMap.congr_fun h)
    (LinearMap.congr_fun hd)

/-- Dualizing an isomorphism gives an isomorphism, for any coefficient. -/
theorem formDualMap_bijective_of_bijective {u : P →ₗ[R] Q} (hu : Function.Bijective u) :
    Function.Bijective (J.formDualMap u) := by
  let e := (LinearEquiv.ofBijective u hu).symm.congrLeft M ℕ
  have he : ⇑(J.formDualMap u) = ofLinearMap J ∘ e ∘ (ofLinearMap J).symm := by
    ext
    simp [e]
  rw [he, EquivLike.comp_bijective, EquivLike.bijective_comp]
  exact e.bijective

/-- A nonsingular symmetric pairing makes its module reflexive: if `B` is bijective and equal to its
transpose, then evaluation into the coefficient bidual is bijective. -/
theorem formDualEval_bijective_of_formTranspose_eq {B : P →ₗ[R] J.FormDual P}
    (hB : J.formTranspose B = B) (hb : Function.Bijective B) :
    Function.Bijective (J.formDualEval P) := by
  rw [← (J.formDualMap_bijective_of_bijective hb).of_comp_iff', ← LinearMap.coe_comp,
    ← formTranspose_def, hB]
  exact hb

section Nonsingular

variable {P Q : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]

variable {J}

variable (J) in
/-- The **inverse form** of a nonsingular pairing `b : P ≃ DP`: the pairing on `DP` which
corresponds to `b` under `b` when `b` is symmetric (`inverseForm_apply_apply`). It sends `(f, g)` to
`J (g (b⁻¹ f))`. -/
def inverseForm (b : P ≃ₗ[R] J.FormDual P) : J.FormDual P →ₗ[R] J.FormDual (J.FormDual P) :=
  J.formDualEval P ∘ₗ b.symm.toLinearMap

@[simp]
theorem inverseForm_apply (b : P ≃ₗ[R] J.FormDual P) (f g : J.FormDual P) :
    J.inverseForm b f g = J (g (b.symm f)) := (rfl)

/-- A symmetric pairing satisfies `J (b x y) = b y x`. -/
theorem apply_eq_apply_swap_of_formTranspose_eq {b : P →ₗ[R] J.FormDual P}
    (hb : J.formTranspose b = b) (x y : P) : J (b x y) = b y x := by
  conv_rhs => rw [← hb, formTranspose_apply]

/-- The inverse form of a nonsingular symmetric pairing `b` corresponds to `b` under `b`. -/
theorem inverseForm_apply_apply {b : P ≃ₗ[R] J.FormDual P}
    (hb : J.formTranspose b.toLinearMap = b.toLinearMap) (x y : P) :
    J.inverseForm b (b x) (b y) = b x y := by
  simpa using apply_eq_apply_swap_of_formTranspose_eq hb y x

/-- The inverse form of a nonsingular symmetric pairing is symmetric. -/
theorem formTranspose_inverseForm {b : P ≃ₗ[R] J.FormDual P}
    (hb : J.formTranspose b.toLinearMap = b.toLinearMap) :
    J.formTranspose (J.inverseForm b) = J.inverseForm b := by
  ext f g
  obtain ⟨x, rfl⟩ := b.surjective f
  obtain ⟨y, rfl⟩ := b.surjective g
  rw [formTranspose_apply, inverseForm_apply_apply hb, inverseForm_apply_apply hb]
  exact apply_eq_apply_swap_of_formTranspose_eq hb y x

/-- The inverse form of a nonsingular symmetric pairing is nonsingular. -/
theorem inverseForm_bijective {b : P ≃ₗ[R] J.FormDual P}
    (hb : J.formTranspose b.toLinearMap = b.toLinearMap) :
    Function.Bijective (J.inverseForm b) :=
  (J.formDualEval_bijective_of_formTranspose_eq hb b.bijective).comp b.symm.bijective

/-- The inverse form of a nonsingular symmetric pairing `b` is the dual `f ↦ f ∘ b⁻¹` of the
inverse of `b`. -/
theorem formDualMap_symm_eq_inverseForm {b : P ≃ₗ[R] J.FormDual P}
    (hb : J.formTranspose b.toLinearMap = b.toLinearMap) :
    J.formDualMap b.symm.toLinearMap = J.inverseForm b := by
  ext f g
  obtain ⟨x, rfl⟩ := b.surjective f
  obtain ⟨y, rfl⟩ := b.surjective g
  rw [inverseForm_apply_apply hb, formDualMap_apply, LinearEquiv.coe_toLinearMap,
    b.symm_apply_apply]

/-- A nonsingular symmetrization `b + bᵗ`, as an equivalence, is symmetric. -/
theorem formTranspose_ofBijective_add_formTranspose_self {b : P →ₗ[R] J.FormDual P}
    (hb : Function.Bijective (b + J.formTranspose b)) :
    J.formTranspose (LinearEquiv.ofBijective _ hb).toLinearMap =
      (LinearEquiv.ofBijective _ hb).toLinearMap :=
  J.formTranspose_add_formTranspose_self b

/-- **Quadratic forms on the dual.** Let `b` be a form on `P` with nonsingular symmetrization
`e = b + bᵗ`. The pullback `c` of `b` along `e⁻¹ : DP → P` is a form on `DP` whose symmetrization
`c + cᵗ` is the dual `f ↦ f ∘ e⁻¹` of `e⁻¹`. -/
theorem formDualMap_comp_comp_add_formTranspose_self {b : P →ₗ[R] J.FormDual P}
    (hb : Function.Bijective (b + J.formTranspose b)) :
    J.formDualMap (LinearEquiv.ofBijective _ hb).symm.toLinearMap ∘ₗ b ∘ₗ
        (LinearEquiv.ofBijective _ hb).symm.toLinearMap +
      J.formTranspose (J.formDualMap (LinearEquiv.ofBijective _ hb).symm.toLinearMap ∘ₗ b ∘ₗ
        (LinearEquiv.ofBijective _ hb).symm.toLinearMap) =
      J.formDualMap (LinearEquiv.ofBijective _ hb).symm.toLinearMap := by
  rw [formTranspose_formDualMap_comp_comp, ← LinearMap.comp_add, ← LinearMap.add_comp]
  ext f : 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  exact congrArg (J.formDualMap _) ((LinearEquiv.ofBijective _ hb).apply_symm_apply f)

/-- The inverse form of `-b` is the negative of the inverse form of `b`. -/
@[simp]
theorem inverseForm_trans_neg {N P : Type*} [AddCommGroup N] [Module R N] [AddCommGroup P]
    [Module R P] {K : ModuleWithInvolution R N} (b : P ≃ₗ[R] K.FormDual P) :
    K.inverseForm (b.trans (LinearEquiv.neg R)) = -K.inverseForm b := by
  ext
  simp

variable (J) in
/-- The **orthogonal sum** of two nonsingular pairings `b : P ≃ DP` and `b' : Q ≃ DQ`, a nonsingular
pairing on `P × Q`. -/
def prodForm (b : P ≃ₗ[R] J.FormDual P) (b' : Q ≃ₗ[R] J.FormDual Q) :
    (P × Q) ≃ₗ[R] J.FormDual (P × Q) :=
  (b.prodCongr b').trans (J.formDualProdEquiv P Q)

@[simp]
theorem prodForm_apply (b : P ≃ₗ[R] J.FormDual P) (b' : Q ≃ₗ[R] J.FormDual Q) (x y : P × Q) :
    J.prodForm b b' x y = b x.1 y.1 + b' x.2 y.2 := (rfl)

/-- The transpose of the orthogonal sum `(x, y) ↦ B x.1 y.1 + B' x.2 y.2` of two pairings is the
orthogonal sum of their transposes. -/
theorem formTranspose_formDualProdEquiv_comp_prodMap {P' Q' : Type*}
    [AddCommMonoid P'] [Module R P'] [AddCommMonoid Q'] [Module R Q']
    (B : P →ₗ[R] J.FormDual P') (B' : Q →ₗ[R] J.FormDual Q') :
    J.formTranspose ((J.formDualProdEquiv P' Q').toLinearMap ∘ₗ B.prodMap B') =
      (J.formDualProdEquiv P Q).toLinearMap ∘ₗ (J.formTranspose B).prodMap (J.formTranspose B') :=
  LinearMap.ext fun _ ↦ FormDual.ext fun _ ↦ by simp

/-- The orthogonal sum of symmetric pairings is symmetric. -/
theorem formTranspose_prodForm {b : P ≃ₗ[R] J.FormDual P} {b' : Q ≃ₗ[R] J.FormDual Q}
    (hb : J.formTranspose b.toLinearMap = b.toLinearMap)
    (hb' : J.formTranspose b'.toLinearMap = b'.toLinearMap) :
    J.formTranspose (J.prodForm b b').toLinearMap = (J.prodForm b b').toLinearMap := by
  have h := J.formTranspose_formDualProdEquiv_comp_prodMap b.toLinearMap b'.toLinearMap
  rwa [hb, hb'] at h

/-- The orthogonal sum `C` of two forms `B` and `B'` with nonsingular symmetrizations `B + Bᵗ` and
`B' + B'ᵗ` has nonsingular symmetrization `C + Cᵗ`. -/
theorem formDualProdEquiv_comp_prodMap_add_formTranspose_self_bijective
    {B : P →ₗ[R] J.FormDual P} {B' : Q →ₗ[R] J.FormDual Q}
    (hB : Function.Bijective (B + J.formTranspose B))
    (hB' : Function.Bijective (B' + J.formTranspose B')) :
    Function.Bijective ((J.formDualProdEquiv P Q).toLinearMap ∘ₗ B.prodMap B' +
      J.formTranspose ((J.formDualProdEquiv P Q).toLinearMap ∘ₗ B.prodMap B')) := by
  rw [formTranspose_formDualProdEquiv_comp_prodMap, ← LinearMap.comp_add, ← LinearMap.prodMap_add,
    LinearMap.coe_comp, LinearMap.coe_prodMap]
  exact (J.formDualProdEquiv P Q).bijective.comp (hB.prodMap hB')

/-- The inverse form of an orthogonal sum is the orthogonal sum of the inverse forms, under the
restrictions `D(P × Q) → DP` and `D(P × Q) → DQ`. -/
theorem inverseForm_prodForm (b : P ≃ₗ[R] J.FormDual P) (b' : Q ≃ₗ[R] J.FormDual Q)
    (f g : J.FormDual (P × Q)) :
    J.inverseForm (J.prodForm b b') f g =
      J.inverseForm b (J.formDualMap (LinearMap.inl R P Q) f)
          (J.formDualMap (LinearMap.inl R P Q) g) +
        J.inverseForm b' (J.formDualMap (LinearMap.inr R P Q) f)
          (J.formDualMap (LinearMap.inr R P Q) g) := by
  simp [prodForm, ← map_add]

end Nonsingular

section OrdinaryDual

variable {S : Type*} [CommSemiring S] (P : Type*) [AddCommMonoid P] [Module S P]
  {J : ModuleWithInvolution S S}

/-- For an involution `J` of a commutative semiring `S` whose second action is multiplication, the
coefficient dual of `P` is the ordinary dual `Module.Dual S P`. This applies to the identity
involution, by `secondAction_trivial`. -/
def formDualEquivDual (hJ : J.secondAction = Module.toModuleEnd S S) :
    J.FormDual P ≃ₗ[S] Module.Dual S P where
  toFun f := (ofLinearMap _).symm f
  invFun f := ofLinearMap _ f
  left_inv := (ofLinearMap _).apply_symm_apply
  right_inv := (ofLinearMap _).symm_apply_apply
  map_add' := map_add _
  map_smul' r f := by
    ext x
    simp [hJ]

variable {P}

@[simp]
theorem formDualEquivDual_apply (hJ : J.secondAction = Module.toModuleEnd S S) (f : J.FormDual P)
    (x : P) : formDualEquivDual P hJ f x = f x :=
  ofLinearMap_symm_apply f x

@[simp]
theorem formDualEquivDual_symm_apply (hJ : J.secondAction = Module.toModuleEnd S S)
    (f : Module.Dual S P) (x : P) : (formDualEquivDual P hJ).symm f x = f x :=
  ofLinearMap_apply f x

end OrdinaryDual

end TauCeti.ModuleWithInvolution
