/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.ModifiedQConnection.Basic
public import TauCeti.LinearAlgebra.Coevaluation

/-!
# Internal homs and duals of modified `q`-connections

Let `C = B[x_i^{±1} : i ∈ K]` be a Laurent ring with its coordinate `q`-shifts `σ_i`, and let `M`
and `N` be `C`-modules with modified `q`-connections `Γ` and `Γ'`
(`TauCeti.LaurentRing.ModifiedQConnection`). The module of `C`-linear maps `M → N` carries the
modified `q`-connection `f ↦ Γ'_i ∘ f ∘ Γ_i⁻¹`
(`TauCeti.LaurentRing.ModifiedQConnection.linearHom`). A linear map is fixed by all of these
operators exactly when it is horizontal, that is, intertwines `Γ_i` with `Γ'_i` for every `i`.

For `N = C` with `Γ'_i = σ_i` this is the **dual** modified `q`-connection
`f ↦ σ_i ∘ f ∘ Γ_i⁻¹` on `Module.Dual C M` (`TauCeti.LaurentRing.ModifiedQConnection.dual`). The
following maps are horizontal:

* the evaluation `M^∨ ⊗ M → C`, and more generally the contraction `M^∨ ⊗ N → Hom_C(M, N)`;
* the map `M → M^∨^∨` to the double dual;
* for `M` finite projective, the coevaluation `C → M ⊗ M^∨`, which sends `1` to the tensor
  corresponding to the identity of `M` (`TauCeti.coevaluationTensor`).

So a finite projective module with a modified `q`-connection is dualizable, with the evaluation and
the coevaluation of its underlying module.

## Main definitions

* `TauCeti.LaurentRing.ModifiedQConnection.linearHom`: the modified `q`-connection
  `f ↦ Γ'_i ∘ f ∘ Γ_i⁻¹` on `C`-linear maps.
* `TauCeti.LaurentRing.ModifiedQConnection.dual`: the dual modified `q`-connection.

## Main results

* `TauCeti.LaurentRing.ModifiedQConnection.linearHom_gamma_eq_self_iff`: the fixed vectors of
  `linearHom` are the horizontal maps.
* `TauCeti.LaurentRing.ModifiedQConnection.linearHom_nabla_apply_gamma`: the Leibniz rule
  `(∇'_i f)(Γ_i m) = ∇'_i (f m) - f (∇'_i m)`.
* `TauCeti.LaurentRing.ModifiedQConnection.contractLeft_dual_tensor_gamma`,
  `TauCeti.LaurentRing.ModifiedQConnection.dualTensorHom_dual_tensor_gamma`: evaluation and
  contraction are horizontal.
* `TauCeti.LaurentRing.ModifiedQConnection.tensor_dual_gamma_coevaluationTensor`: the coevaluation
  tensor is fixed by `Γ_i ⊗ Γ_i^∨`, so coevaluation is horizontal
  (`TauCeti.LaurentRing.ModifiedQConnection.tensor_dual_gamma_smul_coevaluationTensor`).

## References

* P. Scholze, *Canonical q-deformations in arithmetic geometry*, Ann. Fac. Sci. Toulouse Math.
  (6) 26 (2017), no. 5, Definition 7.3 and §8.
* J. Lurie, *Derived Algebraic Geometry VIII: Quasi-Coherent Sheaves and Tannaka Duality
  Theorems*, §2.7, for quasi-coherent sheaves on a quotient by a group action as descent data.
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti

namespace LaurentRing

namespace ModifiedQConnection

variable {B K : Type*} [DecidableEq K] [CommRing B] {q : Bˣ}
  {M N : Type*} [AddCommGroup M] [Module (LaurentRing B K) M] [AddCommGroup N]
  [Module (LaurentRing B K) N]
  (Γ : ModifiedQConnection K q M) (Γ' : ModifiedQConnection K q N)

/-! ### The modified `q`-connection on linear maps -/

/-- The modified `q`-connection on the module of `C`-linear maps `M → N` between modules with
modified `q`-connections: the operators are the conjugations `f ↦ Γ'_i ∘ f ∘ Γ_i⁻¹`. -/
def linearHom : ModifiedQConnection K q (M →ₗ[LaurentRing B K] N) where
  gamma i := LinearEquiv.arrowCongr (Γ.gamma i) (Γ'.gamma i)
  gamma_comm i j f := by
    have h (m : M) : (Γ.gamma j).symm ((Γ.gamma i).symm m) =
        (Γ.gamma i).symm ((Γ.gamma j).symm m) := by
      simp [LinearEquiv.symm_apply_eq, Γ.gamma_comm i j]
    ext m
    simp [h, Γ'.gamma_comm i j]

/-- The operators on linear maps are the conjugations: `(Γ_i f)(m) = Γ'_i (f (Γ_i⁻¹ m))`. -/
@[simp]
theorem linearHom_gamma_apply (i : K) (f : M →ₗ[LaurentRing B K] N) (m : M) :
    (Γ.linearHom Γ').gamma i f m = Γ'.gamma i (f ((Γ.gamma i).symm m)) :=
  (rfl)

/-- The inverse operators on linear maps: `(Γ_i⁻¹ f)(m) = Γ'_i⁻¹ (f (Γ_i m))`. -/
@[simp]
theorem linearHom_gamma_symm_apply (i : K) (f : M →ₗ[LaurentRing B K] N) (m : M) :
    ((Γ.linearHom Γ').gamma i).symm f m = (Γ'.gamma i).symm (f (Γ.gamma i m)) :=
  (rfl)

/-- A linear map is fixed by the `i`-th operator on linear maps exactly when it intertwines the
operators `Γ_i` and `Γ'_i`. So the linear maps fixed by all the operators are the horizontal
maps. -/
theorem linearHom_gamma_eq_self_iff {i : K} {f : M →ₗ[LaurentRing B K] N} :
    (Γ.linearHom Γ').gamma i f = f ↔ ∀ m, f (Γ.gamma i m) = Γ'.gamma i (f m) := by
  rw [LinearMap.ext_iff, (Γ.gamma i).surjective.forall]
  simp only [linearHom_gamma_apply, LinearEquiv.symm_apply_apply, eq_comm]

/-- **The Leibniz rule for linear maps**: `(∇'_i f)(Γ_i m) = ∇'_i (f m) - f (∇'_i m)`. -/
theorem linearHom_nabla_apply_gamma [Module B M] [IsScalarTower B (LaurentRing B K) M]
    [Module B N] [IsScalarTower B (LaurentRing B K) N] (i : K) (f : M →ₗ[LaurentRing B K] N)
    (m : M) :
    (Γ.linearHom Γ').nabla i f (Γ.gamma i m) = Γ'.nabla i (f m) - f (Γ.nabla i m) := by
  simp only [nabla_apply, LinearMap.smul_apply, LinearMap.sub_apply, linearHom_gamma_apply,
    LinearEquiv.symm_apply_apply, map_smul, map_sub]
  module

/-! ### The dual -/

/-- The **dual** modified `q`-connection on the linear forms `M → C`: the operators are
`f ↦ σ_i ∘ f ∘ Γ_i⁻¹`. It is the modified `q`-connection on linear maps from `M` to the unit. -/
def dual : ModifiedQConnection K q (Module.Dual (LaurentRing B K) M) :=
  Γ.linearHom (unit K q)

/-- The dual is the modified `q`-connection on linear maps to the unit. -/
theorem dual_def : Γ.dual = Γ.linearHom (unit K q) :=
  (rfl)

/-- The operators of the dual: `(Γ_i^∨ f)(m) = σ_i (f (Γ_i⁻¹ m))`. -/
@[simp]
theorem dual_gamma_apply (i : K) (f : Module.Dual (LaurentRing B K) M) (m : M) :
    Γ.dual.gamma i f m = qShift q i (f ((Γ.gamma i).symm m)) := by
  rw [dual_def, linearHom_gamma_apply, unit_gamma]

/-- The inverse operators of the dual: `((Γ_i^∨)⁻¹ f)(m) = σ_i⁻¹ (f (Γ_i m))`. -/
@[simp]
theorem dual_gamma_symm_apply (i : K) (f : Module.Dual (LaurentRing B K) M) (m : M) :
    (Γ.dual.gamma i).symm f m = qShift q⁻¹ i (f (Γ.gamma i m)) := by
  rw [dual_def, linearHom_gamma_symm_apply, unit_gamma_symm]

variable {Γ Γ'} in
/-- The transpose of a horizontal map is horizontal for the dual modified `q`-connections. -/
theorem dualMap_dual_gamma {i : K} {f : M →ₗ[LaurentRing B K] N}
    (hf : ∀ m, f (Γ.gamma i m) = Γ'.gamma i (f m)) (φ : Module.Dual (LaurentRing B K) N) :
    f.dualMap (Γ'.dual.gamma i φ) = Γ.dual.gamma i (f.dualMap φ) := by
  ext m
  obtain ⟨m, rfl⟩ := (Γ.gamma i).surjective m
  simp [hf]

/-- The canonical map from a module to its double dual is horizontal. -/
theorem dual_dual_gamma_eval (i : K) (m : M) :
    Γ.dual.dual.gamma i (Module.Dual.eval (LaurentRing B K) M m) =
      Module.Dual.eval (LaurentRing B K) M (Γ.gamma i m) := by
  ext f
  obtain ⟨f, rfl⟩ := (Γ.dual.gamma i).surjective f
  simp

/-! ### Evaluation, contraction and coevaluation -/

/-- **Evaluation is horizontal**: the pairing `M^∨ ⊗ M → C` intertwines `Γ_i^∨ ⊗ Γ_i` with
`σ_i`. -/
theorem contractLeft_dual_tensor_gamma (i : K)
    (x : Module.Dual (LaurentRing B K) M ⊗[LaurentRing B K] M) :
    contractLeft (LaurentRing B K) M ((Γ.dual.tensor Γ).gamma i x) =
      qShift q i (contractLeft (LaurentRing B K) M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul f m => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The contraction `M^∨ ⊗ N → Hom_C(M, N)` is horizontal. -/
theorem dualTensorHom_dual_tensor_gamma (i : K)
    (x : Module.Dual (LaurentRing B K) M ⊗[LaurentRing B K] N) :
    dualTensorHom (LaurentRing B K) M N ((Γ.dual.tensor Γ').gamma i x) =
      (Γ.linearHom Γ').gamma i (dualTensorHom (LaurentRing B K) M N x) := by
  induction x using TensorProduct.inductionOn with
  | tmul f n => ext m; simp [gamma_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The symmetry `M ⊗ N ≃ N ⊗ M` is horizontal. -/
theorem comm_tensor_gamma (i : K) (x : M ⊗[LaurentRing B K] N) :
    TensorProduct.comm (LaurentRing B K) M N ((Γ.tensor Γ').gamma i x) =
      (Γ'.tensor Γ).gamma i (TensorProduct.comm (LaurentRing B K) M N x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m n => simp
  | add x y hx hy => simp only [map_add, hx, hy]

section FiniteProjective

variable [Module.Finite (LaurentRing B K) M] [Module.Projective (LaurentRing B K) M]

/-- The coevaluation tensor of a finite projective module, which corresponds to the identity under
`M ⊗ M^∨ ≃ Hom_C(M, M)`, is fixed by the operators `Γ_i ⊗ Γ_i^∨`. -/
@[simp]
theorem tensor_dual_gamma_coevaluationTensor (i : K) :
    (Γ.tensor Γ.dual).gamma i (coevaluationTensor (LaurentRing B K) M) =
      coevaluationTensor (LaurentRing B K) M := by
  apply (TensorProduct.comm (LaurentRing B K) M (Module.Dual (LaurentRing B K) M)).injective
  apply dualTensorHom_bijective.1
  rw [comm_tensor_gamma, dualTensorHom_dual_tensor_gamma, dualTensorHom_comm_coevaluationTensor,
    linearHom_gamma_eq_self_iff]
  exact fun _ ↦ rfl

/-- **Coevaluation is horizontal**: the map `C → M ⊗ M^∨` sending `f` to `f` times the coevaluation
tensor intertwines `σ_i` with `Γ_i ⊗ Γ_i^∨`. -/
theorem tensor_dual_gamma_smul_coevaluationTensor (i : K) (f : LaurentRing B K) :
    (Γ.tensor Γ.dual).gamma i (f • coevaluationTensor (LaurentRing B K) M) =
      qShift q i f • coevaluationTensor (LaurentRing B K) M := by
  rw [gamma_smul, tensor_dual_gamma_coevaluationTensor]

end FiniteProjective

end ModifiedQConnection

end LaurentRing

end TauCeti
