/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.ModifiedQConnection.Category
public import TauCeti.Algebra.MvPolynomial.Laurent.ModifiedQConnection.Dual
public import TauCeti.LinearAlgebra.Dual.BaseChange
import TauCeti.Algebra.MonoidAlgebra.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-!
# Base change of modified `q`-connections

Let `C = B[x_i^{±1} : i ∈ K]` and `C' = B'[x_i^{±1} : i ∈ K]` be Laurent rings with parameters
`q` and `q'`, and let `C → C'` be a ring homomorphism that intertwines the coordinate `q`-shifts
`σ_i` of `C` with the coordinate `q'`-shifts `σ'_i` of `C'`. The main example is the change of
coefficients along `B → B'`, where `q'` is the image of `q`
(`TauCeti.LaurentRing.qShift_algebraMap_of_algebraMap_eq`); another is the identity of `C`.

A modified `q`-connection `Γ` on a `C`-module `M` then extends to a modified `q'`-connection on
`C' ⊗_C M` (`TauCeti.LaurentRing.ModifiedQConnection.baseChange`), with operators

`Γ'_i (c ⊗ m) = σ'_i c ⊗ Γ_i m`.

It is the only one for which `m ↦ 1 ⊗ m` intertwines the operators, and a `C'`-linear map out of
`C' ⊗_C M` is horizontal as soon as its restriction along `m ↦ 1 ⊗ m` is. The canonical
isomorphisms of extension of scalars are horizontal: those for the identity of `C` and for a
composite `C → C' → C''`, those for the unit and for tensor products, and, for `M` finite
projective, `C' ⊗_C M^∨ ≃ (C' ⊗_C M)^∨`.

## Main definitions

* `TauCeti.LaurentRing.ModifiedQConnection.baseChange`: the base change of a modified
  `q`-connection.
* `TauCeti.LaurentRing.ModifiedQConnectionCat.baseChange`: base change as a functor.

## Main results

* `TauCeti.LaurentRing.qShift_algebraMap_of_algebraMap_eq`,
  `TauCeti.LaurentRing.qShift_algebraMap_trans`: change of coefficients intertwines the coordinate
  shifts, and so do composites.
* `TauCeti.LaurentRing.ModifiedQConnection.eq_baseChange_iff`: the characterization of the base
  change by its values on the elements `1 ⊗ m`.
* `TauCeti.LaurentRing.ModifiedQConnection.map_baseChange_gamma_iff`: horizontal maps out of a base
  change.
* `TauCeti.LaurentRing.ModifiedQConnection.baseChange_nabla_tmul`: the modified derivatives of the
  base change, `∇'_i (c ⊗ m) = ∇'_i c ⊗ Γ_i m + c ⊗ ∇'_i m`.
* `TauCeti.LaurentRing.ModifiedQConnection.lid_baseChange_gamma`,
  `TauCeti.LaurentRing.ModifiedQConnection.cancelBaseChange_baseChange_gamma`: base change along
  the identity and along a composite.
* `TauCeti.LaurentRing.ModifiedQConnection.rid_baseChange_unit_gamma`,
  `TauCeti.LaurentRing.ModifiedQConnection.distribBaseChange_baseChange_tensor_gamma`,
  `TauCeti.LaurentRing.ModifiedQConnection.baseChangeEvaluation_baseChange_dual_gamma`: base change
  of the unit, of tensor products and of duals.

## References

* P. Scholze, *Canonical q-deformations in arithmetic geometry*, Ann. Fac. Sci. Toulouse Math.
  (6) 26 (2017), no. 5, Definition 7.3 and §8.
-/

public section

noncomputable section

open TensorProduct AddMonoidAlgebra

namespace TauCeti

namespace LaurentRing

section Coefficients

open scoped AlgebraMonoidAlgebra

variable {B B' K : Type*} [DecidableEq K] [CommSemiring B] [CommSemiring B'] [Algebra B B']
  {q : Bˣ} {q' : B'ˣ}

/-- Change of coefficients along `B → B'` intertwines the coordinate `q`-shifts with the coordinate
`q'`-shifts, where `q'` is the image of `q`. -/
theorem qShift_algebraMap_of_algebraMap_eq (hq : algebraMap B B' q = q') (i : K)
    (f : LaurentRing B K) :
    qShift q' i (algebraMap (LaurentRing B K) (LaurentRing B' K) f) =
      algebraMap (LaurentRing B K) (LaurentRing B' K) (qShift q i f) := by
  obtain rfl : Units.map (algebraMap B B' : B →* B') q = q' := Units.ext hq
  exact (mapRingHom_qShift _ q i f).symm

end Coefficients

/-- If `C → C'` and `C' → C''` intertwine the coordinate shifts, then so does the composite
`C → C''`. -/
theorem qShift_algebraMap_trans {B B' B'' K : Type*} [DecidableEq K] [CommSemiring B]
    [CommSemiring B'] [CommSemiring B''] {q : Bˣ} {q' : B'ˣ} {q'' : B''ˣ}
    [Algebra (LaurentRing B K) (LaurentRing B' K)] [Algebra (LaurentRing B K) (LaurentRing B'' K)]
    [Algebra (LaurentRing B' K) (LaurentRing B'' K)]
    [IsScalarTower (LaurentRing B K) (LaurentRing B' K) (LaurentRing B'' K)]
    (hσ : ∀ (i : K) (f : LaurentRing B K),
      qShift q' i (algebraMap (LaurentRing B K) (LaurentRing B' K) f) =
        algebraMap (LaurentRing B K) (LaurentRing B' K) (qShift q i f))
    (hσ' : ∀ (i : K) (f : LaurentRing B' K),
      qShift q'' i (algebraMap (LaurentRing B' K) (LaurentRing B'' K) f) =
        algebraMap (LaurentRing B' K) (LaurentRing B'' K) (qShift q' i f))
    (i : K) (f : LaurentRing B K) :
    qShift q'' i (algebraMap (LaurentRing B K) (LaurentRing B'' K) f) =
      algebraMap (LaurentRing B K) (LaurentRing B'' K) (qShift q i f) := by
  simp only [IsScalarTower.algebraMap_apply (LaurentRing B K) (LaurentRing B' K)
    (LaurentRing B'' K), hσ', hσ]

namespace ModifiedQConnection

variable {B B' B'' K : Type*} [DecidableEq K] [CommRing B] [CommRing B'] [CommRing B'']
  {q : Bˣ} {q' : B'ˣ} {q'' : B''ˣ}
  [Algebra (LaurentRing B K) (LaurentRing B' K)]
  {M N : Type*} [AddCommGroup M] [Module (LaurentRing B K) M] [AddCommGroup N]
  [Module (LaurentRing B K) N]
  (Γ : ModifiedQConnection K q M) (Γ' : ModifiedQConnection K q N)
  (hσ : ∀ (i : K) (f : LaurentRing B K),
    qShift q' i (algebraMap (LaurentRing B K) (LaurentRing B' K) f) =
      algebraMap (LaurentRing B K) (LaurentRing B' K) (qShift q i f))

/-- The **base change** of a modified `q`-connection on a `C`-module `M` along a homomorphism
`C → C'` of Laurent rings intertwining the coordinate shifts `σ_i` and `σ'_i`: the module
`C' ⊗_C M` with the operators `Γ'_i (c ⊗ m) = σ'_i c ⊗ Γ_i m`. For a change of coefficients
`B → B'`, the hypothesis is `TauCeti.LaurentRing.qShift_algebraMap_of_algebraMap_eq`. -/
def baseChange : ModifiedQConnection K q' (LaurentRing B' K ⊗[LaurentRing B K] M) where
  gamma i := (Γ.gamma i).baseChangeₛₗ fun f ↦ by simpa using hσ i f
  gamma_comm i j x := by
    induction x using TensorProduct.inductionOn with
    | tmul c m => simp [qShift_qShift_comm q' i j, Γ.gamma_comm i j]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The operators of the base change: `Γ'_i (c ⊗ m) = σ'_i c ⊗ Γ_i m`. -/
@[simp]
theorem baseChange_gamma_tmul (i : K) (c : LaurentRing B' K) (m : M) :
    (Γ.baseChange hσ).gamma i (c ⊗ₜ m) = qShift q' i c ⊗ₜ Γ.gamma i m :=
  LinearEquiv.baseChangeₛₗ_tmul _ _ c m

/-- The inverse operators of the base change: `Γ'_i⁻¹ (c ⊗ m) = σ'_i⁻¹ c ⊗ Γ_i⁻¹ m`. -/
@[simp]
theorem baseChange_gamma_symm_tmul (i : K) (c : LaurentRing B' K) (m : M) :
    ((Γ.baseChange hσ).gamma i).symm (c ⊗ₜ m) = qShift q'⁻¹ i c ⊗ₜ (Γ.gamma i).symm m := by
  rw [← qShift_symm]
  exact LinearEquiv.baseChangeₛₗ_symm_tmul _ _ c m

/-- A `C'`-linear map out of a base change intertwines the operators exactly when its restriction
along `m ↦ 1 ⊗ m` does. -/
theorem map_baseChange_gamma_iff {P : Type*} [AddCommGroup P] [Module (LaurentRing B' K) P]
    {Δ : ModifiedQConnection K q' P} {i : K}
    {g : LaurentRing B' K ⊗[LaurentRing B K] M →ₗ[LaurentRing B' K] P} :
    (∀ x, g ((Γ.baseChange hσ).gamma i x) = Δ.gamma i (g x)) ↔
      ∀ m, g (1 ⊗ₜ Γ.gamma i m) = Δ.gamma i (g (1 ⊗ₜ m)) := by
  refine ⟨fun h m ↦ by simpa using h (1 ⊗ₜ m), fun h x ↦ ?_⟩
  induction x using TensorProduct.inductionOn with
  | tmul c m =>
    rw [baseChange_gamma_tmul, tmul_eq_smul_one_tmul, map_smul, h, tmul_eq_smul_one_tmul c m,
      map_smul, gamma_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The base change is the only modified `q'`-connection on `C' ⊗_C M` for which `m ↦ 1 ⊗ m`
intertwines the operators. -/
theorem eq_baseChange_iff
    {Δ : ModifiedQConnection K q' (LaurentRing B' K ⊗[LaurentRing B K] M)} :
    Δ = Γ.baseChange hσ ↔ ∀ i m, Δ.gamma i (1 ⊗ₜ m) = 1 ⊗ₜ Γ.gamma i m := by
  refine ⟨fun h i m ↦ by simp [h], fun h ↦ ModifiedQConnection.ext fun i x ↦ ?_⟩
  exact ((Γ.map_baseChange_gamma_iff hσ (g := LinearMap.id)).2 (fun m ↦ (h i m).symm) x).symm

/-- **The modified derivatives of a base change**: if `C → C'` sends the variable `x_i` to `x_i`,
as a change of coefficients does, then `∇'_i (c ⊗ m) = ∇'_i c ⊗ Γ_i m + c ⊗ ∇'_i m`. -/
theorem baseChange_nabla_tmul [Module B M] [IsScalarTower B (LaurentRing B K) M] {i : K}
    (hX : algebraMap (LaurentRing B K) (LaurentRing B' K) (X i) = X i) (c : LaurentRing B' K)
    (m : M) :
    (Γ.baseChange hσ).nabla i (c ⊗ₜ m) =
      (unit K q').nabla i c ⊗ₜ Γ.gamma i m + c ⊗ₜ Γ.nabla i m := by
  -- After multiplication by `x_i`, both sides are `σ'_i c ⊗ Γ_i m - c ⊗ m`.
  have h : (X i : LaurentRing B' K) • (c ⊗ₜ[LaurentRing B K] Γ.nabla i m) =
      c ⊗ₜ Γ.gamma i m - c ⊗ₜ m := by
    rw [← hX, algebraMap_smul, ← tmul_smul, X_smul_nabla, tmul_sub]
  rw [nabla_eq_iff, smul_add, h, smul_tmul', X_smul_nabla, unit_gamma, baseChange_gamma_tmul,
    sub_tmul, sub_add_sub_cancel]

variable {Γ Γ'} in
/-- The base change of a horizontal map is horizontal. -/
theorem linearMap_baseChange_gamma {i : K} {f : M →ₗ[LaurentRing B K] N}
    (hf : ∀ m, f (Γ.gamma i m) = Γ'.gamma i (f m))
    (x : LaurentRing B' K ⊗[LaurentRing B K] M) :
    f.baseChange (LaurentRing B' K) ((Γ.baseChange hσ).gamma i x) =
      (Γ'.baseChange hσ).gamma i (f.baseChange (LaurentRing B' K) x) :=
  (Γ.map_baseChange_gamma_iff hσ).2 (fun m ↦ by simp [hf]) x

/-! ### Identity and composition -/

/-- Base change along the identity of `C`: the isomorphism `C ⊗_C M ≃ M` is horizontal. -/
theorem lid_baseChange_gamma (i : K) (x : LaurentRing B K ⊗[LaurentRing B K] M) :
    TensorProduct.lid (LaurentRing B K) M ((Γ.baseChange fun _ _ ↦ rfl).gamma i x) =
      Γ.gamma i (TensorProduct.lid (LaurentRing B K) M x) :=
  (Γ.map_baseChange_gamma_iff _ (g := (TensorProduct.lid (LaurentRing B K) M).toLinearMap)).2
    (fun m ↦ by simp) x

/-- Base change along a composite `C → C' → C''`: the isomorphism
`C'' ⊗_{C'} (C' ⊗_C M) ≃ C'' ⊗_C M` is horizontal. -/
theorem cancelBaseChange_baseChange_gamma [Algebra (LaurentRing B K) (LaurentRing B'' K)]
    [Algebra (LaurentRing B' K) (LaurentRing B'' K)]
    [IsScalarTower (LaurentRing B K) (LaurentRing B' K) (LaurentRing B'' K)]
    (hσ' : ∀ (i : K) (f : LaurentRing B' K),
      qShift q'' i (algebraMap (LaurentRing B' K) (LaurentRing B'' K) f) =
        algebraMap (LaurentRing B' K) (LaurentRing B'' K) (qShift q' i f))
    (i : K)
    (x : LaurentRing B'' K ⊗[LaurentRing B' K] (LaurentRing B' K ⊗[LaurentRing B K] M)) :
    AlgebraTensorModule.cancelBaseChange (LaurentRing B K) (LaurentRing B' K) (LaurentRing B'' K)
        (LaurentRing B'' K) M (((Γ.baseChange hσ).baseChange hσ').gamma i x) =
      (Γ.baseChange (qShift_algebraMap_trans hσ hσ')).gamma i
        (AlgebraTensorModule.cancelBaseChange (LaurentRing B K) (LaurentRing B' K)
          (LaurentRing B'' K) (LaurentRing B'' K) M x) := by
  refine (map_baseChange_gamma_iff _ hσ' (g := (AlgebraTensorModule.cancelBaseChange _ _ _ _
    M).toLinearMap)).2 (fun y ↦ ?_) x
  induction y using TensorProduct.inductionOn with
  | tmul c m => simp [Algebra.smul_def, hσ']
  | add y z hy hz => simp only [map_add, tmul_add, hy, hz]

/-! ### Unit, tensor products and duals -/

/-- Base change preserves the unit: the isomorphism `C' ⊗_C C ≃ C'` is horizontal. -/
theorem rid_baseChange_unit_gamma (i : K)
    (x : LaurentRing B' K ⊗[LaurentRing B K] LaurentRing B K) :
    AlgebraTensorModule.rid (LaurentRing B K) (LaurentRing B' K) (LaurentRing B' K)
        (((unit K q).baseChange hσ).gamma i x) =
      (unit K q').gamma i
        (AlgebraTensorModule.rid (LaurentRing B K) (LaurentRing B' K) (LaurentRing B' K) x) :=
  ((unit K q).map_baseChange_gamma_iff hσ
    (g := (AlgebraTensorModule.rid (LaurentRing B K) (LaurentRing B' K)
      (LaurentRing B' K)).toLinearMap)).2 (fun f ↦ by simp [Algebra.smul_def, hσ]) x

/-- Base change preserves tensor products: the isomorphism
`C' ⊗_C (M ⊗_C N) ≃ (C' ⊗_C M) ⊗_{C'} (C' ⊗_C N)` is horizontal. -/
theorem distribBaseChange_baseChange_tensor_gamma (i : K)
    (x : LaurentRing B' K ⊗[LaurentRing B K] (M ⊗[LaurentRing B K] N)) :
    AlgebraTensorModule.distribBaseChange (LaurentRing B K) (LaurentRing B' K) M N
        (((Γ.tensor Γ').baseChange hσ).gamma i x) =
      ((Γ.baseChange hσ).tensor (Γ'.baseChange hσ)).gamma i
        (AlgebraTensorModule.distribBaseChange (LaurentRing B K) (LaurentRing B' K) M N x) := by
  refine ((Γ.tensor Γ').map_baseChange_gamma_iff hσ
    (Δ := (Γ.baseChange hσ).tensor (Γ'.baseChange hσ))
    (g := (AlgebraTensorModule.distribBaseChange (LaurentRing B K) (LaurentRing B' K) M
      N).toLinearMap)).2 (fun y ↦ ?_) x
  induction y using TensorProduct.inductionOn with
  | tmul m n => simp
  | add y z hy hz => simp only [map_add, tmul_add, hy, hz]

/-- Base change is compatible with duals: the canonical map `C' ⊗_C M^∨ → (C' ⊗_C M)^∨` is
horizontal. For `M` finite projective it is the isomorphism
`TauCeti.Module.Dual.baseChangeEvaluationEquiv`. -/
theorem baseChangeEvaluation_baseChange_dual_gamma (i : K)
    (x : LaurentRing B' K ⊗[LaurentRing B K] Module.Dual (LaurentRing B K) M) :
    Module.Dual.baseChangeEvaluation ((Γ.dual.baseChange hσ).gamma i x) =
      (Γ.baseChange hσ).dual.gamma i (Module.Dual.baseChangeEvaluation x) := by
  refine (Γ.dual.map_baseChange_gamma_iff hσ).2 (fun φ ↦ ?_) x
  ext m
  simp [hσ]

/-! ### Checks -/

section Checks

open scoped AlgebraMonoidAlgebra

variable {B B' B'' K : Type*} [DecidableEq K] [CommRing B] [CommRing B'] [CommRing B'']
  [Algebra B B'] {q : Bˣ} {q' : B'ˣ} {q'' : B''ˣ} {M : Type*} [AddCommGroup M]
  [Module (LaurentRing B K) M] (Γ : ModifiedQConnection K q M)

/-- Change of coefficients along `B → B'` on monomials:
`Γ'_i (b x^n ⊗ m) = q' ^ n_i b x^n ⊗ Γ_i m`. -/
example (hq : algebraMap B B' q = q') (i : K) (n : K →₀ ℤ) (b : B') (m : M) :
    (Γ.baseChange (qShift_algebraMap_of_algebraMap_eq hq)).gamma i (single n b ⊗ₜ m) =
      single n (((q' ^ n i : B'ˣ) : B') * b) ⊗ₜ Γ.gamma i m := by
  simp

/-- The modified derivatives after change of coefficients, on the elements `1 ⊗ m`. -/
example [Module B M] [IsScalarTower B (LaurentRing B K) M] (hq : algebraMap B B' q = q') (i : K)
    (m : M) :
    (Γ.baseChange (qShift_algebraMap_of_algebraMap_eq hq)).nabla i (1 ⊗ₜ m) =
      1 ⊗ₜ Γ.nabla i m := by
  simp [Γ.baseChange_nabla_tmul _ (mapRingHom_X (algebraMap B B') i), unit_nabla]

/-- Change of coefficients along `B → B' → B''` in two steps or in one. -/
example [Algebra B B''] [Algebra B' B''] [IsScalarTower B B' B''] (hq : algebraMap B B' q = q')
    (hq' : algebraMap B' B'' q' = q'') (hq'' : algebraMap B B'' q = q'') (i : K)
    (x : LaurentRing B'' K ⊗[LaurentRing B' K] (LaurentRing B' K ⊗[LaurentRing B K] M)) :
    haveI : IsScalarTower (LaurentRing B K) (LaurentRing B' K) (LaurentRing B'' K) :=
      isScalarTower_coefficients
    AlgebraTensorModule.cancelBaseChange (LaurentRing B K) (LaurentRing B' K) (LaurentRing B'' K)
        (LaurentRing B'' K) M (((Γ.baseChange (qShift_algebraMap_of_algebraMap_eq hq)).baseChange
          (qShift_algebraMap_of_algebraMap_eq hq')).gamma i x) =
      (Γ.baseChange (qShift_algebraMap_of_algebraMap_eq hq'')).gamma i
        (AlgebraTensorModule.cancelBaseChange (LaurentRing B K) (LaurentRing B' K)
          (LaurentRing B'' K) (LaurentRing B'' K) M x) :=
  haveI : IsScalarTower (LaurentRing B K) (LaurentRing B' K) (LaurentRing B'' K) :=
    isScalarTower_coefficients
  Γ.cancelBaseChange_baseChange_gamma _ _ i x

end Checks

end ModifiedQConnection

/-! ### Base change as a functor -/

namespace ModifiedQConnectionCat

universe v u u' w

variable {B : Type u} {B' : Type u'} {K : Type w} [DecidableEq K] [CommRing B] [CommRing B']
  {q : Bˣ} {q' : B'ˣ} [Algebra (LaurentRing B K) (LaurentRing B' K)]
  (hσ : ∀ (i : K) (f : LaurentRing B K),
    qShift q' i (algebraMap (LaurentRing B K) (LaurentRing B' K) f) =
      algebraMap (LaurentRing B K) (LaurentRing B' K) (qShift q i f))

open CategoryTheory

-- Exposed so that the base change has `C' ⊗_C X` as its underlying type.
/-- **Base change of modified `q`-connections** along a homomorphism `C → C'` of Laurent rings
intertwining the coordinate shifts, as a functor: it sends `X` to `C' ⊗_C X` with the operators
`c ⊗ x ↦ σ'_i c ⊗ Γ_i x`, and a horizontal map to its extension of scalars. -/
@[expose]
def baseChange : ModifiedQConnectionCat.{v} K q ⥤ ModifiedQConnectionCat.{max u' w v} K q' where
  obj X := of K q' (LaurentRing B' K ⊗[LaurentRing B K] X) (X.conn.baseChange hσ)
  map f := homMk (f.hom.baseChange (LaurentRing B' K)) fun i ↦
    ModifiedQConnection.linearMap_baseChange_gamma hσ (f.comm i)
  map_id X := hom_ext <| by simp
  map_comp f g := hom_ext <| by simp [LinearMap.baseChange_comp]

@[simp]
theorem baseChange_obj (X : ModifiedQConnectionCat.{v} K q) :
    (baseChange hσ).obj X =
      of K q' (LaurentRing B' K ⊗[LaurentRing B K] X) (X.conn.baseChange hσ) :=
  (rfl)

@[simp]
theorem baseChange_map_hom {X Y : ModifiedQConnectionCat.{v} K q} (f : X ⟶ Y) :
    ((baseChange hσ).map f).hom = f.hom.baseChange (LaurentRing B' K) :=
  (rfl)

end ModifiedQConnectionCat

end LaurentRing

end TauCeti
