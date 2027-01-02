/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.Algebra.Module.Involution
import TauCeti.LinearAlgebra.Dual.FiniteProjective

/-!
# The duality `Hom_R(-, M)` of a module with involution

A module with involution `M` over a ring `R` defines a duality on left `R`-modules,
`D P = Hom_R(P, M)`. The maps are linear for the first action of `R` on `M`, and `D P` is again a
left `R`-module through the second action on the values, `(s • f) p = s ⋆ f p`
(`TauCeti.ModuleWithInvolution.DualModule`). This is the duality from which the dual complex
`DC = Hom_R(C, M)` of a chain complex of projectives, and so Ranicki's symmetric Poincaré complexes
and the Poincaré structures on perfect complexes with coefficients in `M`, are built.

The involution `J` of `M` makes `D` an involutive duality. Evaluation `p ↦ (f ↦ J (f p))` is an
`R`-linear map `P → D D P` (`TauCeti.ModuleWithInvolution.dualDualEval`): `J` converts the second
action on the values of `f` back into the first. Evaluation is natural and satisfies the triangle
identity `D(ev_P) ∘ ev_{D P} = id`. It is injective for projective `P` when the second action
`R → End_R(M)` is injective, and surjective for finitely generated projective `P` when the second
action is surjective. So for an invertible `M` every finitely generated projective module is
canonically its own double dual (`TauCeti.ModuleWithInvolution.dualDualEquiv`), and its dual is
again finitely generated projective.

The duality gives two involutions, which are the `C₂`-actions whose homotopy fixed points define
symmetric structures. On maps `φ : P → D Q`, equivalently `M`-valued pairings of `P` and `Q`,
transposition `(transpose φ) q p = J (φ p q)` needs no hypothesis
(`TauCeti.ModuleWithInvolution.transpose`). On maps `φ : D P → Q`, the form in which Ranicki
writes `Hom_R(DC, C)`, transposition is `ev_P⁻¹ ∘ D φ`, defined when the evaluations are
bijective (`TauCeti.ModuleWithInvolution.dualTranspose`).

This duality is not the coefficient `M^∨ = Hom_R(M, R)` of
`TauCeti.Algebra.Module.Involution.Dual`, which is a module with involution over `Rᵐᵒᵖ`; here the
coefficient `M` stays fixed and the modules being dualized vary.

## Main definitions

* `TauCeti.ModuleWithInvolution.DualModule`: the dual `D P = Hom_R(P, M)`, a left `R`-module
  through the second action.
* `TauCeti.ModuleWithInvolution.dualModuleMap`: the dual `D g : D Q → D P` of a linear map
  `g : P → Q`, by precomposition.
* `TauCeti.ModuleWithInvolution.dualDualEval`: evaluation `P → D D P`, `p ↦ (f ↦ J (f p))`.
* `TauCeti.ModuleWithInvolution.dualDualEquiv`: evaluation as an equivalence, for `P` finitely
  generated projective and `R → End_R(M)` bijective.
* `TauCeti.ModuleWithInvolution.dualModuleSelfEquiv`: the dual of `R` is `M`.
* `TauCeti.ModuleWithInvolution.transpose`: the transposition `Hom_R(P, D Q) ≃ Hom_R(Q, D P)`.
* `TauCeti.ModuleWithInvolution.dualTranspose`: the transposition
  `Hom_R(D P, Q) ≃ Hom_R(D Q, P)` of finitely generated projective modules.

## Main results

* `TauCeti.ModuleWithInvolution.dualModuleMap_comp_dualDualEval`: naturality of evaluation.
* `TauCeti.ModuleWithInvolution.dualModuleMap_dualDualEval_comp_dualDualEval`: the triangle
  identity.
* `TauCeti.ModuleWithInvolution.dualDualEval_injective`,
  `TauCeti.ModuleWithInvolution.dualDualEval_surjective`: evaluation is injective on projective
  modules and surjective on finitely generated projective modules.
* `TauCeti.ModuleWithInvolution.DualModule.instFinite`,
  `TauCeti.ModuleWithInvolution.DualModule.instProjective`: the dual of a finitely generated
  projective module is finitely generated projective when `M` is.
* `TauCeti.ModuleWithInvolution.transpose_transpose`,
  `TauCeti.ModuleWithInvolution.dualTranspose_dualTranspose`: both transpositions are involutive.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §1, pp. 96–104 (the duality `C ↦ C^*` and the transposition `T`).
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories I: Foundations*, Definitions 4.2.2 and
  4.2.4 and Lemma 4.2.3.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, Definitions R.1 and 1.2.19.
-/

public section

namespace TauCeti.ModuleWithInvolution

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (J : ModuleWithInvolution R M)
  {P Q P' Q' : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
  [AddCommMonoid P'] [Module R P'] [AddCommMonoid Q'] [Module R Q']

/-! ### The dual module -/

variable (P) in
/-- The dual `D P = Hom_R(P, M)` of a left `R`-module `P` with respect to a module with
involution `M`: the maps `P → M` linear for the first action of `R`, a left `R`-module through the
second action on the values, `(s • f) p = J.secondAction s (f p)`
(`TauCeti.ModuleWithInvolution.DualModule.smul_apply`). -/
@[expose]
def DualModule (_J : ModuleWithInvolution R M) : Type _ :=
  P →ₗ[R] M

namespace DualModule

instance : AddCommMonoid (J.DualModule P) :=
  inferInstanceAs (AddCommMonoid (P →ₗ[R] M))

instance : FunLike (J.DualModule P) P M :=
  inferInstanceAs (FunLike (P →ₗ[R] M) P M)

instance : LinearMapClass (J.DualModule P) R P M :=
  inferInstanceAs (LinearMapClass (P →ₗ[R] M) R P M)

/-- The dual is a left `R`-module through the second action on the values. -/
instance : Module R (J.DualModule P) :=
  letI : Module (Module.End R M) (J.DualModule P) :=
    inferInstanceAs (Module (Module.End R M) (P →ₗ[R] M))
  Module.compHom _ J.secondAction

@[ext]
theorem ext {f g : J.DualModule P} (h : ∀ p, f p = g p) : f = g :=
  DFunLike.ext _ _ h

@[simp]
theorem add_apply (f g : J.DualModule P) (p : P) : (f + g) p = f p + g p :=
  (rfl)

@[simp]
theorem zero_apply (p : P) : (0 : J.DualModule P) p = 0 :=
  (rfl)

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → J.DualModule P) (p : P) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p :=
  LinearMap.sum_apply s f p

/-- Scalars act on the dual through the second action on the values. -/
@[simp]
theorem smul_apply (s : R) (f : J.DualModule P) (p : P) : (s • f) p = J.secondAction s (f p) :=
  (rfl)

variable (P) in
/-- The elements of the dual are the linear maps `P → M`. -/
def ofLinearMap : (P →ₗ[R] M) ≃+ J.DualModule P :=
  AddEquiv.refl _

@[simp]
theorem ofLinearMap_apply (f : P →ₗ[R] M) (p : P) : ofLinearMap J P f p = f p :=
  (rfl)

@[simp]
theorem ofLinearMap_symm_apply (f : J.DualModule P) (p : P) :
    (ofLinearMap J P).symm f p = f p :=
  (rfl)

end DualModule

open DualModule

/-! ### Functoriality and evaluation -/

/-- The dual `D g : D Q → D P` of a linear map `g : P → Q`, precomposition with `g`. -/
def dualModuleMap (g : P →ₗ[R] Q) : J.DualModule Q →ₗ[R] J.DualModule P where
  toFun f := ofLinearMap J P ((ofLinearMap J Q).symm f ∘ₗ g)
  map_add' f f' := by ext; simp
  map_smul' s f := by ext; simp

@[simp]
theorem dualModuleMap_apply (g : P →ₗ[R] Q) (f : J.DualModule Q) (p : P) :
    J.dualModuleMap g f p = f (g p) :=
  (rfl)

@[simp]
theorem dualModuleMap_id : J.dualModuleMap (LinearMap.id : P →ₗ[R] P) = LinearMap.id :=
  (rfl)

theorem dualModuleMap_comp (g : Q →ₗ[R] Q') (h : P →ₗ[R] Q) :
    J.dualModuleMap (g ∘ₗ h) = J.dualModuleMap h ∘ₗ J.dualModuleMap g :=
  (rfl)

@[simp]
theorem dualModuleMap_add (g h : P →ₗ[R] Q) :
    J.dualModuleMap (g + h) = J.dualModuleMap g + J.dualModuleMap h := by
  ext; simp

@[simp]
theorem dualModuleMap_zero : J.dualModuleMap (0 : P →ₗ[R] Q) = 0 := by
  ext; simp

variable (P) in
/-- Evaluation `P → D D P`, `p ↦ (f ↦ J (f p))`. The involution converts the second action on the
values of `f`, which is the action on `D P`, into the first action, so that `J (f p)` is linear
in `f`; and it converts the first action into the second, so that evaluation is linear in `p`. -/
def dualDualEval : P →ₗ[R] J.DualModule (J.DualModule P) where
  toFun p := ofLinearMap J _
    { toFun f := J (f p)
      map_add' f f' := by simp
      map_smul' s f := by simp }
  map_add' p p' := by ext; simp
  map_smul' r p := by ext; simp

@[simp]
theorem dualDualEval_apply (p : P) (f : J.DualModule P) : J.dualDualEval P p f = J (f p) :=
  (rfl)

/-- **Naturality of evaluation**: `D D g ∘ ev_P = ev_Q ∘ g`. -/
theorem dualModuleMap_comp_dualDualEval (g : P →ₗ[R] Q) :
    J.dualModuleMap (J.dualModuleMap g) ∘ₗ J.dualDualEval P = J.dualDualEval Q ∘ₗ g :=
  (rfl)

variable (P) in
/-- **The triangle identity**: `D(ev_P) ∘ ev_{D P}` is the identity of `D P`, since `J` is an
involution. -/
@[simp]
theorem dualModuleMap_dualDualEval_comp_dualDualEval :
    J.dualModuleMap (J.dualDualEval P) ∘ₗ J.dualDualEval (J.DualModule P) = LinearMap.id := by
  ext; simp

/-- Scalars act on the form `x ↦ φ x • m` through the second action on `m`. -/
private theorem smul_smulRight (φ : Module.Dual R P) (s : R) (m : M) :
    s • ofLinearMap J P (φ.smulRight m) = ofLinearMap J P (φ.smulRight (J.secondAction s m)) := by
  ext; simp

/-- A form `f` expands along a dual basis `x = ∑ i, φ i x • b i` of `P` as
`f = ∑ i, (x ↦ φ i x • f (b i))`. -/
theorem DualModule.eq_sum_smulRight {ι : Type*} [Fintype ι] {b : ι → P}
    {φ : ι → Module.Dual R P} (hsum : ∀ x, ∑ i, φ i x • b i = x) (f : J.DualModule P) :
    f = ∑ i, ofLinearMap J P ((φ i).smulRight (f (b i))) := by
  simpa only [map_sum, AddEquiv.apply_symm_apply, ofLinearMap_symm_apply] using
    congrArg (ofLinearMap J P) (((ofLinearMap J P).symm f).eq_sum_smulRight hsum)

/-- **Evaluation is injective on projective modules** when the second action `R → End_R(M)` is
injective, for instance when `M` is invertible. -/
theorem dualDualEval_injective (h : Function.Injective J.secondAction) [Module.Projective R P] :
    Function.Injective (J.dualDualEval P) := by
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective R P›
  -- Each coordinate of the splitting `s` of `R^(P) → P` is determined by evaluation.
  have hcoord {x y : P} (hxy : J.dualDualEval P x = J.dualDualEval P y) (p : P) :
      s x p = s y p := by
    refine h (LinearMap.ext fun m ↦ ?_)
    have :=
      congr($hxy (ofLinearMap J P ((FunLike.evalLinearMap R (P →₀ R) p ∘ₗ s).smulRight (J m))))
    simpa using this
  intro x y hxy
  have hx := LinearMap.congr_fun hs x
  have hy := LinearMap.congr_fun hs y
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
  rw [← hx, ← hy, Finsupp.ext (hcoord hxy)]

/-- **Evaluation is surjective on finitely generated projective modules** when the second action
`R → End_R(M)` is surjective, for instance when `M` is invertible. -/
theorem dualDualEval_surjective (h : Function.Surjective J.secondAction) [Module.Finite R P]
    [Module.Projective R P] : Function.Surjective (J.dualDualEval P) := by
  obtain ⟨n, b, φ, hsum⟩ := exists_sum_dual_smul_eq (R := R) (M := P)
  intro F
  -- Each `m ↦ F (x ↦ φ i x • J m)` is an endomorphism of `M`, hence the second action of some
  -- scalar `a i`; the preimage of `F` is `∑ i, a i • b i`.
  have hend (i : Fin n) : ∃ a : R, ∀ m, J.secondAction a m =
      F (ofLinearMap J P ((φ i).smulRight (J m))) := by
    obtain ⟨a, ha⟩ := h
      { toFun m := F (ofLinearMap J P ((φ i).smulRight (J m)))
        map_add' m m' := by
          rw [← map_add]
          congr 1
          ext; simp
        map_smul' r m := by
          simp only [apply_smul, ← smul_smulRight, map_smul, RingHom.id_apply] }
    exact ⟨a, fun m ↦ congr($ha m)⟩
  choose a ha using hend
  refine ⟨∑ i, a i • b i, ?_⟩
  ext f
  conv_rhs => rw [DualModule.eq_sum_smulRight J hsum f]
  simp [map_sum, ha]

/-- Evaluation is bijective on finitely generated projective modules when the second action
`R → End_R(M)` is bijective, as it is for an invertible `M`. -/
theorem dualDualEval_bijective (h : Function.Bijective J.secondAction) [Module.Finite R P]
    [Module.Projective R P] : Function.Bijective (J.dualDualEval P) :=
  ⟨J.dualDualEval_injective h.1, J.dualDualEval_surjective h.2⟩

variable (P) in
/-- **A finitely generated projective module is its own double dual.** Evaluation
`P ≃ D D P`, when the second action `R → End_R(M)` is bijective, as it is for an invertible `M`. -/
noncomputable def dualDualEquiv (h : Function.Bijective J.secondAction) [Module.Finite R P]
    [Module.Projective R P] : P ≃ₗ[R] J.DualModule (J.DualModule P) :=
  LinearEquiv.ofBijective (J.dualDualEval P) (J.dualDualEval_bijective h)

@[simp]
theorem dualDualEquiv_apply (h : Function.Bijective J.secondAction) [Module.Finite R P]
    [Module.Projective R P] (p : P) : J.dualDualEquiv P h p = J.dualDualEval P p :=
  (rfl)

@[simp]
theorem dualDualEquiv_toLinearMap (h : Function.Bijective J.secondAction) [Module.Finite R P]
    [Module.Projective R P] : (J.dualDualEquiv P h).toLinearMap = J.dualDualEval P :=
  (rfl)

/-- A form takes the value `J (F f)` at the element of `P` whose evaluation is `F`. -/
@[simp]
theorem apply_dualDualEquiv_symm (h : Function.Bijective J.secondAction) [Module.Finite R P]
    [Module.Projective R P] (F : J.DualModule (J.DualModule P)) (f : J.DualModule P) :
    f ((J.dualDualEquiv P h).symm F) = J (F f) := by
  obtain ⟨p, rfl⟩ := (J.dualDualEquiv P h).surjective F
  rw [LinearEquiv.symm_apply_apply]
  simp

/-! ### The dual of `R` and of finitely generated projective modules -/

/-- The dual of the regular module is `M`: a map `f : R → M` corresponds to `J (f 1)`. -/
def dualModuleSelfEquiv : J.DualModule R ≃ₗ[R] M where
  toFun f := J (f 1)
  invFun m := ofLinearMap J R (LinearMap.toSpanSingleton R M (J m))
  map_add' f f' := by simp
  map_smul' s f := by simp
  left_inv f := by ext; simp [← map_smul]
  right_inv m := by simp

@[simp]
theorem dualModuleSelfEquiv_apply (f : J.DualModule R) : J.dualModuleSelfEquiv f = J (f 1) :=
  (rfl)

@[simp]
theorem dualModuleSelfEquiv_symm_apply (m : M) (r : R) :
    J.dualModuleSelfEquiv.symm m r = r • J m :=
  (rfl)

/-- The dual of a finitely generated projective module is a retract of a finite power of `M`. -/
private theorem exists_dualModule_retract [Module.Finite R P] [Module.Projective R P] :
    ∃ (n : ℕ) (i : J.DualModule P →ₗ[R] (Fin n → M)) (s : (Fin n → M) →ₗ[R] J.DualModule P),
      s ∘ₗ i = LinearMap.id := by
  obtain ⟨n, b, φ, hsum⟩ := exists_sum_dual_smul_eq (R := R) (M := P)
  refine ⟨n, LinearMap.pi fun j ↦ J.dualModuleSelfEquiv.toLinearMap ∘ₗ
      J.dualModuleMap (LinearMap.toSpanSingleton R P (b j)),
    { toFun m := ofLinearMap J P (∑ j, (φ j).smulRight (J (m j)))
      map_add' m m' := by ext; simp [smul_add, Finset.sum_add_distrib]
      map_smul' r m := by ext; simp [map_sum] }, ?_⟩
  ext f : 1
  conv_rhs => rw [DualModule.eq_sum_smulRight J hsum f]
  ext; simp

namespace DualModule

/-- The dual of a finitely generated projective module is finitely generated when `M` is. -/
instance instFinite [Module.Finite R M] [Module.Finite R P] [Module.Projective R P] :
    Module.Finite R (J.DualModule P) :=
  have ⟨_, i, s, hsi⟩ := J.exists_dualModule_retract (P := P)
  .of_surjective s fun f ↦ ⟨i f, congr($hsi f)⟩

/-- The dual of a finitely generated projective module is projective when `M` is projective. -/
instance instProjective [Module.Projective R M] [Module.Finite R P] [Module.Projective R P] :
    Module.Projective R (J.DualModule P) :=
  have ⟨_, i, s, hsi⟩ := J.exists_dualModule_retract (P := P)
  .of_split i s hsi

end DualModule

/-! ### Transposition of pairings -/

/-- The transpose of a map `φ : P → D Q`, a pairing of `P` and `Q` with values in `M`:
`(transpose φ) q p = J (φ p q)` (`TauCeti.ModuleWithInvolution.transpose_apply_apply`). It is
`D φ ∘ ev_Q` (`TauCeti.ModuleWithInvolution.transpose_apply`) and needs no finiteness. For
`Q = P` it is the action of `C₂` whose fixed points are the symmetric `M`-valued forms on `P`. -/
def transpose : (P →ₗ[R] J.DualModule Q) ≃+ (Q →ₗ[R] J.DualModule P) where
  toFun φ := J.dualModuleMap φ ∘ₗ J.dualDualEval Q
  invFun ψ := J.dualModuleMap ψ ∘ₗ J.dualDualEval P
  left_inv φ := by ext; simp
  right_inv ψ := by ext; simp
  map_add' φ ψ := by ext; simp

theorem transpose_apply (φ : P →ₗ[R] J.DualModule Q) :
    J.transpose φ = J.dualModuleMap φ ∘ₗ J.dualDualEval Q :=
  (rfl)

@[simp]
theorem transpose_apply_apply (φ : P →ₗ[R] J.DualModule Q) (q : Q) (p : P) :
    J.transpose φ q p = J (φ p q) :=
  (rfl)

@[simp]
theorem transpose_symm :
    (J.transpose : (P →ₗ[R] J.DualModule Q) ≃+ _).symm = J.transpose :=
  (rfl)

/-- Transposition is an involution. -/
@[simp]
theorem transpose_transpose (φ : P →ₗ[R] J.DualModule Q) : J.transpose (J.transpose φ) = φ :=
  J.transpose.symm_apply_apply φ

/-- Transposition is natural: `(D g ∘ φ ∘ h)ᵗ = D h ∘ φᵗ ∘ g`. -/
theorem transpose_dualModuleMap_comp_comp (g : Q' →ₗ[R] Q) (φ : P →ₗ[R] J.DualModule Q)
    (h : P' →ₗ[R] P) :
    J.transpose (J.dualModuleMap g ∘ₗ φ ∘ₗ h) = J.dualModuleMap h ∘ₗ J.transpose φ ∘ₗ g :=
  (rfl)

variable (P) in
/-- The transpose of the identity of `D P` is evaluation `P → D D P`. -/
@[simp]
theorem transpose_id :
    J.transpose (LinearMap.id : J.DualModule P →ₗ[R] J.DualModule P) = J.dualDualEval P := by
  ext; simp

variable (P) in
/-- The transpose of evaluation `P → D D P` is the identity of `D P`. -/
@[simp]
theorem transpose_dualDualEval :
    J.transpose (J.dualDualEval P) = LinearMap.id := by
  rw [← transpose_id, transpose_transpose]

/-! ### Transposition of maps out of the dual -/

/-- The transpose `ev_P⁻¹ ∘ D φ : D Q → P` of a map `φ : D P → Q` of finitely generated projective
modules, when the second action `R → End_R(M)` is bijective. This is the action of `C₂` on
`Hom_R(D P, P)` used by Ranicki; it corresponds to `TauCeti.ModuleWithInvolution.transpose` under
evaluation `Q ≃ D D Q` (`TauCeti.ModuleWithInvolution.dualTranspose_eq_transpose`). -/
noncomputable def dualTranspose (h : Function.Bijective J.secondAction) [Module.Finite R P]
    [Module.Projective R P] [Module.Finite R Q] [Module.Projective R Q] :
    (J.DualModule P →ₗ[R] Q) ≃+ (J.DualModule Q →ₗ[R] P) where
  toFun φ := (J.dualDualEquiv P h).symm.toLinearMap ∘ₗ J.dualModuleMap φ
  invFun ψ := (J.dualDualEquiv Q h).symm.toLinearMap ∘ₗ J.dualModuleMap ψ
  left_inv φ := by
    ext f
    apply (J.dualDualEquiv Q h).injective
    ext g
    simp
  right_inv ψ := by
    ext f
    apply (J.dualDualEquiv P h).injective
    ext g
    simp
  map_add' φ ψ := by ext; simp

theorem dualTranspose_apply (h : Function.Bijective J.secondAction) [Module.Finite R P]
    [Module.Projective R P] [Module.Finite R Q] [Module.Projective R Q]
    (φ : J.DualModule P →ₗ[R] Q) :
    J.dualTranspose h φ = (J.dualDualEquiv P h).symm.toLinearMap ∘ₗ J.dualModuleMap φ :=
  (rfl)

/-- The transpose of `φ : D P → Q` is characterized by `J (f (φᵗ g)) = g (φ f)` for `f ∈ D P` and
`g ∈ D Q`. -/
@[simp]
theorem apply_dualTranspose_apply (h : Function.Bijective J.secondAction) [Module.Finite R P]
    [Module.Projective R P] [Module.Finite R Q] [Module.Projective R Q]
    (φ : J.DualModule P →ₗ[R] Q) (g : J.DualModule Q) (f : J.DualModule P) :
    J (f (J.dualTranspose h φ g)) = g (φ f) := by
  simp [dualTranspose_apply]

@[simp]
theorem dualTranspose_symm (h : Function.Bijective J.secondAction) [Module.Finite R P]
    [Module.Projective R P] [Module.Finite R Q] [Module.Projective R Q] :
    (J.dualTranspose h : (J.DualModule P →ₗ[R] Q) ≃+ _).symm = J.dualTranspose h :=
  (rfl)

/-- Transposition of maps out of the dual is an involution. -/
@[simp]
theorem dualTranspose_dualTranspose (h : Function.Bijective J.secondAction) [Module.Finite R P]
    [Module.Projective R P] [Module.Finite R Q] [Module.Projective R Q]
    (φ : J.DualModule P →ₗ[R] Q) : J.dualTranspose h (J.dualTranspose h φ) = φ :=
  (J.dualTranspose h).symm_apply_apply φ

/-- Transposition of maps out of the dual is natural: `(g ∘ φ ∘ D k)ᵗ = k ∘ φᵗ ∘ D g`. -/
theorem dualTranspose_comp_comp_dualModuleMap (h : Function.Bijective J.secondAction)
    [Module.Finite R P] [Module.Projective R P] [Module.Finite R Q] [Module.Projective R Q]
    [Module.Finite R P'] [Module.Projective R P'] [Module.Finite R Q'] [Module.Projective R Q']
    (g : Q →ₗ[R] Q') (φ : J.DualModule P →ₗ[R] Q) (k : P →ₗ[R] P') :
    J.dualTranspose h (g ∘ₗ φ ∘ₗ J.dualModuleMap k) =
      k ∘ₗ J.dualTranspose h φ ∘ₗ J.dualModuleMap g := by
  ext x
  apply (J.dualDualEquiv P' h).injective
  ext f
  have hφ := J.apply_dualTranspose_apply h φ (J.dualModuleMap g x) (J.dualModuleMap k f)
  simp only [dualModuleMap_apply] at hφ
  simp [hφ]

/-- Under evaluation `Q ≃ D D Q`, the transpose of `φ : D P → Q` is the transpose of the pairing
`ev_Q ∘ φ : D P → D (D Q)`, followed by the inverse of evaluation on `P`. -/
theorem dualTranspose_eq_transpose (h : Function.Bijective J.secondAction) [Module.Finite R P]
    [Module.Projective R P] [Module.Finite R Q] [Module.Projective R Q]
    (φ : J.DualModule P →ₗ[R] Q) :
    J.dualTranspose h φ = (J.dualDualEquiv P h).symm.toLinearMap ∘ₗ
      J.transpose (J.dualDualEval Q ∘ₗ φ) := by
  ext g
  apply (J.dualDualEquiv P h).injective
  ext f
  simp

end Semiring

section AddCommGroup

variable {R M P Q : Type*} [Semiring R] [AddCommGroup M] [Module R M] (J : ModuleWithInvolution R M)
  [AddCommMonoid P] [Module R P] [AddCommGroup Q] [Module R Q]

instance DualModule.instAddCommGroup : AddCommGroup (J.DualModule P) :=
  inferInstanceAs (AddCommGroup (P →ₗ[R] M))

@[simp]
theorem DualModule.neg_apply (f : J.DualModule P) (p : P) : (-f) p = -f p :=
  (rfl)

@[simp]
theorem DualModule.sub_apply (f g : J.DualModule P) (p : P) : (f - g) p = f p - g p :=
  (rfl)

@[simp]
theorem dualModuleMap_neg (g : P →ₗ[R] Q) : J.dualModuleMap (-g) = -J.dualModuleMap g := by
  ext; simp

@[simp]
theorem dualModuleMap_sub (g h : P →ₗ[R] Q) :
    J.dualModuleMap (g - h) = J.dualModuleMap g - J.dualModuleMap h := by
  ext; simp

end AddCommGroup

end TauCeti.ModuleWithInvolution
