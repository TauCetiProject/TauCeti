/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.Decomposition
public import TauCeti.LinearAlgebra.JordanChevalley.Matrix
public import TauCeti.RingTheory.Nilpotent.Exp.Basic
public import TauCeti.RingTheory.Nilpotent.Log
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Fundamental solutions of constant difference systems

For `C : GL ι K` over an algebraically closed field `K` of characteristic zero and a commutative
`K`-algebra `M` with character map `e : Kˣ → Mˣ` and logarithm `ℓ : M`, we form the
multiplicative Jordan decomposition `C = Cₛ C_u` and define
`constantFundamental e ℓ C = semisimpleFundamental e C * unipotentFundamental ℓ C` in `GL ι M`,
acting by `e c` on the `c`-eigenspace of `Cₛ` and by `exp (ℓ • log C_u)` on the unipotent part.

When `σ : M →ₐ[K] M` satisfies `σ (e c) = c • e c` and `σ ℓ = ℓ + 1`, we obtain
`σ (constantFundamental e ℓ C) = C * constantFundamental e ℓ C`, along with compatibility under
conjugacy and block-diagonal direct sums and `σ`-invariance of solution ratios.

## References

* J. Sauloy, *Systèmes aux q-différences singuliers réguliers : classification, matrice de
  connexion et monodromie*, Ann. Inst. Fourier **50** (2000), §1.1.2.
* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. ÉNS **36** (2003),
  §1.2.
-/

public section

namespace TauCeti

open Matrix Matrix.GeneralLinearGroup

private theorem val_glMap {ι R S : Type*} [DecidableEq ι] [Fintype ι] [CommRing R] [CommRing S]
    (f : R →+* S) (g : GL ι R) :
    (Matrix.GeneralLinearGroup.map f g : Matrix ι ι S) = (g : Matrix ι ι R).map f :=
  (rfl)

section SpectralEval

variable {K M : Type*} [Field K] [IsAlgClosed K] [CommRing M] [Algebra K M]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- Evaluate `f : K → M` on each eigenspace of an endomorphism `S` of `ι → K`. -/
noncomputable def semisimpleEval (f : K → M) (S : Module.End K (ι → K)) : Matrix ι ι M :=
  ∑ α ∈ (minpoly K S).roots.toFinset,
    f α • (LinearMap.toMatrix' (Module.End.scalarOn S (Pi.single α 1))).map (algebraMap K M)

omit [IsAlgClosed K] [DecidableEq ι] [Fintype ι] [Algebra K M] in
private theorem map_mulVec_comp {κ' : Type*} [Fintype κ'] (A : Matrix ι κ' K) (φ : K →+* M)
    (v : κ' → K) : A.map φ *ᵥ (φ ∘ v) = φ ∘ (A *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

/-- On an `α`-eigenvector of a semisimple `S`, `semisimpleEval f S` scales by `f α`. -/
theorem semisimpleEval_mulVec_of_mem_eigenspace {S : Module.End K (ι → K)} (hS : S.IsSemisimple)
    (f : K → M) {α : K} {v : ι → K} (hv : v ∈ S.eigenspace α) :
    semisimpleEval f S *ᵥ (algebraMap K M ∘ v) = f α • (algebraMap K M ∘ v) := by
  classical
  rcases eq_or_ne v 0 with rfl | hv₀
  · ext i; simp
  have hα : α ∈ (minpoly K S).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (minpoly.ne_zero (.of_finite K S))]
    exact Module.End.hasEigenvalue_iff_isRoot.mp
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨hv, hv₀⟩)
  have hspan : ⨆ μ, S.maxGenEigenspace μ = ⊤ := top_le_iff.mp <|
    hS.iSup_eigenspace_eq_top.symm.le.trans <|
      iSup_mono fun _ ↦ Module.End.eigenspace_le_maxGenEigenspace
  rw [semisimpleEval, Matrix.sum_mulVec]
  refine (Finset.sum_eq_single α (fun β _ hβα ↦ ?_) (fun h ↦ absurd hα h)).trans ?_
  · rw [Matrix.smul_mulVec, map_mulVec_comp, LinearMap.toMatrix'_mulVec, Module.End.scalarOn_apply
      hspan _ (Module.End.eigenspace_le_maxGenEigenspace hv), Pi.single_apply]; simp [hβα.symm]
  · rw [Matrix.smul_mulVec, map_mulVec_comp, LinearMap.toMatrix'_mulVec, Module.End.scalarOn_apply
      hspan _ (Module.End.eigenspace_le_maxGenEigenspace hv), Pi.single_eq_same, one_smul]

omit [DecidableEq ι] in
private theorem eq_of_mulVec_eigenspace {κ' : Type*} {S : Module.End K (ι → K)}
    (hS : S.IsSemisimple) {A B : Matrix κ' ι M}
    (h : ∀ α (v : ι → K), v ∈ S.eigenspace α →
      A *ᵥ (algebraMap K M ∘ v) = B *ᵥ (algebraMap K M ∘ v)) :
    A = B := by
  classical
  ext i j
  have key : A *ᵥ (algebraMap K M ∘ Pi.single j (1 : K)) =
      B *ᵥ (algebraMap K M ∘ Pi.single j (1 : K)) :=
    Submodule.iSup_induction (fun α ↦ S.eigenspace α)
      (motive := fun x ↦ A *ᵥ (algebraMap K M ∘ x) = B *ᵥ (algebraMap K M ∘ x))
      (by rw [hS.iSup_eigenspace_eq_top]; trivial) h (by ext k; simp) fun u v hu hv ↦ by
      rw [show algebraMap K M ∘ (u + v) = algebraMap K M ∘ u + algebraMap K M ∘ v from
        funext fun _ ↦ map_add _ _ _, Matrix.mulVec_add, Matrix.mulVec_add, hu, hv]
  simpa only [Matrix.mulVec, dotProduct, Function.comp_apply, Pi.single_apply,
    apply_ite (algebraMap K M), map_one, map_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using congrFun key i

/-- Characterization of `semisimpleEval f S` by its action on eigenvectors of `S`. -/
theorem eq_semisimpleEval_of_mulVec_eigenspace {S : Module.End K (ι → K)} (hS : S.IsSemisimple)
    (f : K → M) {A : Matrix ι ι M} :
    A = semisimpleEval f S ↔ ∀ α (v : ι → K), v ∈ S.eigenspace α →
      A *ᵥ (algebraMap K M ∘ v) = f α • (algebraMap K M ∘ v) :=
  ⟨fun h _ _ hv ↦ h ▸ semisimpleEval_mulVec_of_mem_eigenspace hS f hv, fun h ↦
    eq_of_mulVec_eigenspace hS fun α v hv ↦
      (h α v hv).trans (semisimpleEval_mulVec_of_mem_eigenspace hS f hv).symm⟩

theorem semisimpleEval_one {S : Module.End K (ι → K)} (hS : S.IsSemisimple) :
    semisimpleEval (fun _ ↦ (1 : M)) S = 1 :=
  ((eq_semisimpleEval_of_mulVec_eigenspace hS _).mpr fun _ _ _ ↦ by simp).symm

theorem semisimpleEval_mul {S : Module.End K (ι → K)} (hS : S.IsSemisimple) (f g : K → M) :
    semisimpleEval f S * semisimpleEval g S = semisimpleEval (fun α ↦ f α * g α) S :=
  (eq_semisimpleEval_of_mulVec_eigenspace hS _).mpr fun _ _ hv ↦ by
    rw [← Matrix.mulVec_mulVec, semisimpleEval_mulVec_of_mem_eigenspace hS g hv,
      Matrix.mulVec_smul, semisimpleEval_mulVec_of_mem_eigenspace hS f hv, smul_smul, mul_comm]

omit [IsAlgClosed K] in
theorem map_semisimpleEval {M' : Type*} [CommRing M'] [Algebra K M'] (σ : M →ₐ[K] M')
    (f : K → M) (S : Module.End K (ι → K)) :
    (semisimpleEval f S).map σ = semisimpleEval (σ ∘ f) S := by
  ext i j; classical
  simp only [Matrix.map_apply, semisimpleEval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    map_sum, map_mul, AlgHom.commutes, Function.comp_apply]

theorem semisimpleEval_intertwine [Fintype κ] [DecidableEq κ] {S₁ : Module.End K (ι → K)}
    {S₂ : Module.End K (κ → K)} (hS₁ : S₁.IsSemisimple) (hS₂ : S₂.IsSemisimple) (f : K → M)
    {H : Matrix κ ι K} (hH : H * LinearMap.toMatrix' S₁ = LinearMap.toMatrix' S₂ * H) :
    H.map (algebraMap K M) * semisimpleEval f S₁ =
      semisimpleEval f S₂ * H.map (algebraMap K M) :=
  eq_of_mulVec_eigenspace hS₁ fun α v hv ↦ by
    have hv₂ : H *ᵥ v ∈ S₂.eigenspace α := by
      rw [Module.End.mem_eigenspace_iff, ← LinearMap.toMatrix'_mulVec, Matrix.mulVec_mulVec, ← hH,
        ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, Module.End.mem_eigenspace_iff.mp hv,
        Matrix.mulVec_smul]
    rw [← Matrix.mulVec_mulVec, semisimpleEval_mulVec_of_mem_eigenspace hS₁ f hv,
      Matrix.mulVec_smul, map_mulVec_comp, ← Matrix.mulVec_mulVec, map_mulVec_comp,
      semisimpleEval_mulVec_of_mem_eigenspace hS₂ f hv₂]

theorem semisimpleEval_fromBlocks [Fintype κ] [DecidableEq κ] (f : K → M)
    {S₁ : Module.End K (ι → K)} {S₂ : Module.End K (κ → K)} {S : Module.End K (ι ⊕ κ → K)}
    (hS₁ : S₁.IsSemisimple) (hS₂ : S₂.IsSemisimple) (hS : S.IsSemisimple)
    (hmat : LinearMap.toMatrix' S =
      fromBlocks (LinearMap.toMatrix' S₁) 0 0 (LinearMap.toMatrix' S₂)) :
    fromBlocks (semisimpleEval f S₁) 0 0 (semisimpleEval f S₂) = semisimpleEval f S :=
  (eq_semisimpleEval_of_mulVec_eigenspace hS f).mpr fun α u hu ↦ by
    have hSu : fromBlocks (LinearMap.toMatrix' S₁) 0 0 (LinearMap.toMatrix' S₂) *ᵥ u = α • u := by
      rw [← hmat, LinearMap.toMatrix'_mulVec, Module.End.mem_eigenspace_iff.mp hu]
    rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add] at hSu
    have hu₁ : u ∘ Sum.inl ∈ S₁.eigenspace α := by
      rw [Module.End.mem_eigenspace_iff, ← LinearMap.toMatrix'_mulVec]
      ext i; simpa using congrFun hSu (Sum.inl i)
    have hu₂ : u ∘ Sum.inr ∈ S₂.eigenspace α := by
      rw [Module.End.mem_eigenspace_iff, ← LinearMap.toMatrix'_mulVec]
      ext k; simpa using congrFun hSu (Sum.inr k)
    rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    ext (i | k) <;> simpa [Function.comp_def] using
      congrFun (semisimpleEval_mulVec_of_mem_eigenspace (by assumption) f (by assumption)) _

end SpectralEval

section Fundamental

variable {K M : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing M] [Algebra K M]
  [Algebra ℚ M]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

omit [IsAlgClosed K] [CharZero K] [Algebra K M] [Algebra ℚ M] [Fintype ι] [DecidableEq ι] in
open Classical in
private noncomputable def extendUnitFun (e : Kˣ → Mˣ) (α : K) : M :=
  if h : α = 0 then 1 else (e (Units.mk0 α h) : M)

omit [IsAlgClosed K] [Algebra K M] [Algebra ℚ M] in
private theorem isSemisimple_toLin_semisimplePart' (C : GL ι K) :
    Module.End.IsSemisimple (toLin C.semisimplePart : Module.End K (ι → K)) :=
  (LinearMap.GeneralLinearGroup.isSemisimple_def _).mp (isSemisimple_toLin_semisimplePart C)

omit [Algebra ℚ M] in
private theorem semisimpleEval_extendUnitFun_inv (e₁ e₂ : Kˣ → Mˣ) (C : GL ι K)
    (h : ∀ c, e₁ c * e₂ c = 1) :
    semisimpleEval (extendUnitFun e₁) (toLin C.semisimplePart : Module.End K (ι → K)) *
      semisimpleEval (extendUnitFun e₂) (toLin C.semisimplePart : Module.End K (ι → K)) = 1 := by
  classical
  have hS := isSemisimple_toLin_semisimplePart' C
  rw [semisimpleEval_mul hS, ← semisimpleEval_one hS]
  exact congrArg (semisimpleEval · _) <| funext fun α ↦ by
    by_cases hα : α = 0 <;> simp [extendUnitFun, hα, ← Units.val_mul, h]

/-- The semisimple factor of the fundamental solution, acting by `e c` on the `c`-eigenspace of
`C.semisimplePart`. -/
noncomputable def semisimpleFundamental (e : Kˣ → Mˣ) (C : GL ι K) : GL ι M where
  val := semisimpleEval (extendUnitFun e) (toLin C.semisimplePart : Module.End K (ι → K))
  inv := semisimpleEval (extendUnitFun fun c ↦ (e c)⁻¹)
    (toLin C.semisimplePart : Module.End K (ι → K))
  val_inv := semisimpleEval_extendUnitFun_inv e _ C (fun c ↦ mul_inv_cancel (e c))
  inv_val := semisimpleEval_extendUnitFun_inv _ e C (fun c ↦ inv_mul_cancel (e c))

omit [IsAlgClosed K] in
private theorem isNilpotent_unipotentLog (C : GL ι K) :
    IsNilpotent (IsNilpotent.log (C.unipotentPart : Matrix ι ι K)) :=
  IsNilpotent.isNilpotent_log C.isNilpotent_unipotentPart_sub_one

/-- The unipotent factor of the fundamental solution: `exp (ℓ • log C_u)`. -/
noncomputable def unipotentFundamental (ℓ : M) (C : GL ι K) : GL ι M :=
  expSMulHom M ((isNilpotent_unipotentLog C).map (RingHom.mapMatrix (algebraMap K M)))
    (Multiplicative.ofAdd ℓ)

omit [IsAlgClosed K] in
@[simp] theorem coe_unipotentFundamental (ℓ : M) (C : GL ι K) :
    (unipotentFundamental ℓ C : Matrix ι ι M) =
      IsNilpotent.exp (ℓ • (IsNilpotent.log (C.unipotentPart : Matrix ι ι K)).map
        (algebraMap K M)) := by
  rw [unipotentFundamental, coe_expSMulHom, toAdd_ofAdd, RingHom.mapMatrix_apply]

omit [Algebra ℚ M] in
private theorem commute_semisimpleEval_of_commute (e : Kˣ → Mˣ) (C : GL ι K)
    {A : Matrix ι ι K} (hA : A * (C.semisimplePart : Matrix ι ι K) =
      (C.semisimplePart : Matrix ι ι K) * A) :
    A.map (algebraMap K M) * (semisimpleFundamental e C : Matrix ι ι M) =
      (semisimpleFundamental e C : Matrix ι ι M) * A.map (algebraMap K M) :=
  semisimpleEval_intertwine (isSemisimple_toLin_semisimplePart' C)
    (isSemisimple_toLin_semisimplePart' C)
    (extendUnitFun e) (by rw [coe_toLin, Matrix.toMatrix'_mulVecLin, hA])

/-- The semisimple and unipotent factors of the fundamental solution commute. -/
theorem commute_semisimpleFundamental_unipotentFundamental (e : Kˣ → Mˣ) (ℓ : M) (C : GL ι K) :
    Commute (semisimpleFundamental e C) (unipotentFundamental ℓ C) := by
  have hsub : Commute (C.semisimplePart : Matrix ι ι K) ((C.unipotentPart : Matrix ι ι K) - 1) :=
    (show Commute (C.semisimplePart : Matrix ι ι K) (C.unipotentPart : Matrix ι ι K) from
      congrArg Units.val (commute_semisimplePart_unipotentPart C)).sub_right (Commute.one_right _)
  have hlog : IsNilpotent.log (C.unipotentPart : Matrix ι ι K) *
      (C.semisimplePart : Matrix ι ι K) =
      (C.semisimplePart : Matrix ι ι K) * IsNilpotent.log (C.unipotentPart : Matrix ι ι K) := by
    rw [IsNilpotent.log_def, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.smul_mul, Matrix.mul_smul, (hsub.pow_right i).eq.symm]
  have hint := commute_semisimpleEval_of_commute e C hlog
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, coe_unipotentFundamental]
  obtain ⟨k, hk⟩ := ((isNilpotent_unipotentLog C).map (RingHom.mapMatrix (algebraMap K M))).smul ℓ
  rw [RingHom.mapMatrix_apply] at hk
  rw [IsNilpotent.exp_eq_sum hk, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    exact ((Commute.smul_right (by simpa [Commute, SemiconjBy] using hint.symm) ℓ).pow_right i).eq

/-- The fundamental solution `E_C = semisimpleFundamental e C * unipotentFundamental ℓ C`
attached to an invertible constant matrix `C` via its multiplicative Jordan decomposition. -/
noncomputable def constantFundamental (e : Kˣ → Mˣ) (ℓ : M) (C : GL ι K) : GL ι M :=
  semisimpleFundamental e C * unipotentFundamental ℓ C

theorem constantFundamental_def (e : Kˣ → Mˣ) (ℓ : M) (C : GL ι K) :
    constantFundamental e ℓ C = semisimpleFundamental e C * unipotentFundamental ℓ C :=
  (rfl)

omit [Algebra ℚ M] in
theorem semisimpleFundamental_mulVec_of_mem_eigenspace (e : Kˣ → Mˣ) (C : GL ι K) (c : Kˣ)
    {v : ι → K}
    (hv : v ∈ Module.End.eigenspace (toLin C.semisimplePart : Module.End K (ι → K)) (c : K)) :
    (semisimpleFundamental e C : Matrix ι ι M) *ᵥ (algebraMap K M ∘ v) =
      (e c : M) • (algebraMap K M ∘ v) := by
  classical
  rw [show (semisimpleFundamental e C : Matrix ι ι M) =
      semisimpleEval (extendUnitFun e) _ from rfl,
    semisimpleEval_mulVec_of_mem_eigenspace (isSemisimple_toLin_semisimplePart' C) _ hv]
  simp [extendUnitFun, c.ne_zero, show Units.mk0 (c : K) c.ne_zero = c from Units.ext rfl]

theorem constantFundamental_of_isSemisimple (e : Kˣ → Mˣ) (ℓ : M) {C : GL ι K}
    (hC : LinearMap.GeneralLinearGroup.IsSemisimple (toLin C)) :
    constantFundamental e ℓ C = semisimpleFundamental e C := by
  suffices hu : unipotentFundamental ℓ C = 1 by rw [constantFundamental_def, hu, mul_one]
  exact Units.ext <| by rw [coe_unipotentFundamental, unipotentPart_eq_one_of_isSemisimple hC]; simp

theorem constantFundamental_of_isUnipotent {e : Kˣ → Mˣ} (he1 : e 1 = 1) (ℓ : M) {C : GL ι K}
    (hC : LinearMap.GeneralLinearGroup.IsUnipotent (toLin C)) :
    constantFundamental e ℓ C = unipotentFundamental ℓ C := by
  suffices hs : semisimpleFundamental e C = 1 by rw [constantFundamental_def, hs, one_mul]
  apply Units.ext
  rw [show (semisimpleFundamental e C : Matrix ι ι M) =
      semisimpleEval (extendUnitFun e) (toLin C.semisimplePart : Module.End K (ι → K)) from rfl,
    semisimplePart_eq_one_of_isUnipotent hC, map_one]
  refine ((eq_semisimpleEval_of_mulVec_eigenspace Module.End.isSemisimple_id _).mpr
    fun α v hv ↦ ?_).symm
  rcases eq_or_ne v 0 with rfl | hv₀
  · ext i; simp
  have hα : α = 1 := by_contra fun h ↦ hv₀ <| (smul_eq_zero.mp (by
    rw [sub_smul, one_smul, ← show v = α • v by simpa [Module.End.mem_eigenspace_iff] using hv,
      sub_self])).resolve_left (sub_ne_zero.mpr h)
  subst hα; ext i; simp [extendUnitFun, he1]

@[simp]
theorem constantFundamental_one {e : Kˣ → Mˣ} (he1 : e 1 = 1) (ℓ : M) :
    constantFundamental e ℓ (1 : GL ι K) = 1 := by
  rw [constantFundamental_of_isUnipotent he1 ℓ
    (by simpa only [map_one] using LinearMap.GeneralLinearGroup.isUnipotent_one)]
  exact Units.ext <| by
    rw [coe_unipotentFundamental, unipotentPart_eq_one_of_isSemisimple
      (by simpa only [map_one] using LinearMap.GeneralLinearGroup.isSemisimple_one)]
    simp

section DifferenceEquation

variable (σ : M →ₐ[K] M)

omit [Algebra ℚ M] in
private theorem map_semisimpleFundamental
    (he : ∀ c : Kˣ, σ (e c : M) = algebraMap K M c * (e c : M)) (C : GL ι K) :
    Matrix.GeneralLinearGroup.map σ.toRingHom (semisimpleFundamental e C) =
      Matrix.GeneralLinearGroup.map (algebraMap K M) C.semisimplePart *
        semisimpleFundamental e C := by
  have hS := isSemisimple_toLin_semisimplePart' C
  apply Units.ext
  rw [val_glMap, Units.val_mul, val_glMap]
  change (semisimpleEval (extendUnitFun e)
    (toLin C.semisimplePart : Module.End K (ι → K))).map σ =
      (C.semisimplePart : Matrix ι ι K).map (algebraMap K M) *
        semisimpleEval (extendUnitFun e) (toLin C.semisimplePart : Module.End K (ι → K))
  rw [map_semisimpleEval σ]
  refine eq_of_mulVec_eigenspace hS fun α v hv ↦ ?_
  rw [semisimpleEval_mulVec_of_mem_eigenspace hS _ hv, ← Matrix.mulVec_mulVec,
    semisimpleEval_mulVec_of_mem_eigenspace hS _ hv, Matrix.mulVec_smul, map_mulVec_comp]
  rcases eq_or_ne v 0 with rfl | hv₀
  · ext i; simp
  have hSv : (C.semisimplePart : Matrix ι ι K) *ᵥ v = α • v := by
    simpa only [Module.End.mem_eigenspace_iff, coe_toLin, Matrix.mulVecLin_apply] using hv
  have hα₀ : α ≠ 0 := by
    rintro rfl; rw [zero_smul] at hSv
    have hv' := congrArg ((C.semisimplePart⁻¹ : GL ι K) : Matrix ι ι K).mulVec hSv
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hv'
    exact hv₀ hv'
  set c := Units.mk0 α hα₀
  rw [hSv, show α = (c : K) from rfl]; ext i; classical
  simp only [Pi.smul_apply, Function.comp_apply, extendUnitFun, c.ne_zero, ↓reduceDIte,
    Units.mk0_val, he c, smul_eq_mul, map_mul]; ring

omit [IsAlgClosed K] in
private theorem map_unipotentFundamental (hℓ : σ ℓ = ℓ + 1) (C : GL ι K) :
    Matrix.GeneralLinearGroup.map σ.toRingHom (unipotentFundamental ℓ C) =
      Matrix.GeneralLinearGroup.map (algebraMap K M) C.unipotentPart *
        unipotentFundamental ℓ C := by
  let hL := (isNilpotent_unipotentLog C).map (RingHom.mapMatrix (algebraMap K M))
  have hmap : Matrix.GeneralLinearGroup.map σ.toRingHom (unipotentFundamental ℓ C) =
      expSMulHom M hL (Multiplicative.ofAdd (σ ℓ)) := Units.ext <| by
    have h := congrArg Units.val (map_expSMulHom M hL (RingHom.mapMatrix σ.toRingHom) σ.toRingHom
      (fun _ _ ↦ by ext i j; simp) (Multiplicative.ofAdd ℓ))
    simp only [Units.coe_map, coe_expSMulHom, toAdd_ofAdd, RingHom.mapMatrix_apply] at h
    change (IsNilpotent.exp (ℓ • (IsNilpotent.log (C.unipotentPart : Matrix ι ι K)).map
        (algebraMap K M))).map σ.toRingHom =
      IsNilpotent.exp (σ ℓ • ((IsNilpotent.log (C.unipotentPart : Matrix ι ι K)).map
        (algebraMap K M)).map σ.toRingHom) at h
    rw [val_glMap, coe_unipotentFundamental, coe_expSMulHom, toAdd_ofAdd,
      RingHom.mapMatrix_apply, h]
    congr 2; ext i j; simp [AlgHom.commutes]
  rw [hmap, hℓ, add_comm,
    show Multiplicative.ofAdd (1 + ℓ) = Multiplicative.ofAdd (1 : M) * Multiplicative.ofAdd ℓ
      from rfl, map_mul, expSMulHom_ofAdd_one]
  refine congrArg (· * unipotentFundamental ℓ C) <| Units.ext ?_
  rw [coe_nilpotentExpUnit, val_glMap, ← RingHom.mapMatrix_apply (algebraMap K M),
    ← IsNilpotent.map_exp (isNilpotent_unipotentLog C) (RingHom.mapMatrix (algebraMap K M)),
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    IsNilpotent.exp_log C.isNilpotent_unipotentPart_sub_one]

/-- **Difference equation for `constantFundamental`**: `σ (E_C) = C E_C`. -/
theorem map_constantFundamental
    (he : ∀ c : Kˣ, σ (e c : M) = algebraMap K M c * (e c : M)) (hℓ : σ ℓ = ℓ + 1)
    (C : GL ι K) :
    Matrix.GeneralLinearGroup.map σ.toRingHom (constantFundamental e ℓ C) =
      Matrix.GeneralLinearGroup.map (algebraMap K M) C * constantFundamental e ℓ C := by
  rw [constantFundamental_def, map_mul, map_semisimpleFundamental σ he C,
    map_unipotentFundamental σ hℓ C]
  have hcomm : Commute (semisimpleFundamental e C)
      (Matrix.GeneralLinearGroup.map (algebraMap K M) C.unipotentPart) :=
    Units.ext (commute_semisimpleEval_of_commute e C
      (congrArg Units.val (commute_semisimplePart_unipotentPart C).symm)).symm
  rw [mul_assoc, ← mul_assoc (semisimpleFundamental e C), hcomm.eq, mul_assoc, ← mul_assoc,
    ← map_mul, semisimplePart_mul_unipotentPart]

omit [IsAlgClosed K] [CharZero K] [Algebra ℚ M] in
/-- Any two solutions of `σ (Y) = C Y` differ on the right by a `σ`-invariant matrix. -/
theorem map_inv_mul_eq_self_of_map_eq_mul {C : GL ι K} {Y₁ Y₂ : GL ι M}
    (h₁ : Matrix.GeneralLinearGroup.map σ.toRingHom Y₁ =
      Matrix.GeneralLinearGroup.map (algebraMap K M) C * Y₁)
    (h₂ : Matrix.GeneralLinearGroup.map σ.toRingHom Y₂ =
      Matrix.GeneralLinearGroup.map (algebraMap K M) C * Y₂) :
    Matrix.GeneralLinearGroup.map σ.toRingHom (Y₁⁻¹ * Y₂) = Y₁⁻¹ * Y₂ := by
  rw [map_mul, map_inv, h₁, h₂, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]

end DifferenceEquation

section ConjugacyAndDirectSum

omit [IsAlgClosed K] [CharZero K] [Algebra ℚ M] in
private def conjRingHom {R : Type*} [CommRing R] (P : GL ι R) : Matrix ι ι R →+* Matrix ι ι R where
  toFun A := (P : Matrix ι ι R) * A * ((P⁻¹ : GL ι R) : Matrix ι ι R)
  map_one' := by simp
  map_mul' _ _ := by simp [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul]

omit [Algebra ℚ M] in
private theorem semisimpleFundamental_conj (e : Kˣ → Mˣ) (P C : GL ι K) :
    semisimpleFundamental e (P * C * P⁻¹) =
      Matrix.GeneralLinearGroup.map (algebraMap K M) P * semisimpleFundamental e C *
        (Matrix.GeneralLinearGroup.map (algebraMap K M) P)⁻¹ :=
  eq_mul_inv_iff_mul_eq.mpr <| Units.ext <| by
    have hH : (P : Matrix ι ι K) * (C.semisimplePart : Matrix ι ι K) =
        ((P * C * P⁻¹).semisimplePart : Matrix ι ι K) * (P : Matrix ι ι K) := by
      simp [semisimplePart_conj, Matrix.mul_assoc]
    rw [Units.val_mul, Units.val_mul, val_glMap]
    exact (semisimpleEval_intertwine (isSemisimple_toLin_semisimplePart' C)
      (isSemisimple_toLin_semisimplePart' (P * C * P⁻¹)) (extendUnitFun e)
      (by rw [coe_toLin, coe_toLin, Matrix.toMatrix'_mulVecLin,
        Matrix.toMatrix'_mulVecLin, hH])).symm

omit [IsAlgClosed K] in
private theorem unipotentFundamental_conj (ℓ : M) (P C : GL ι K) :
    unipotentFundamental ℓ (P * C * P⁻¹) =
      Matrix.GeneralLinearGroup.map (algebraMap K M) P * unipotentFundamental ℓ C *
        (Matrix.GeneralLinearGroup.map (algebraMap K M) P)⁻¹ := Units.ext <| by
  rw [Units.val_mul, Units.val_mul, coe_unipotentFundamental, coe_unipotentFundamental,
    unipotentPart_conj]
  have hlog := (IsNilpotent.map_log C.isNilpotent_unipotentPart_sub_one (conjRingHom P)).symm
  have hnil := ((isNilpotent_unipotentLog C).map (RingHom.mapMatrix (algebraMap K M))).smul ℓ
  rw [RingHom.mapMatrix_apply] at hnil
  have hexp := IsNilpotent.map_exp hnil
    (conjRingHom (Matrix.GeneralLinearGroup.map (algebraMap K M) P))
  have hPinv : (((Matrix.GeneralLinearGroup.map (algebraMap K M) P)⁻¹ : GL ι M) : Matrix ι ι M) =
      ((P⁻¹ : GL ι K) : Matrix ι ι K).map (algebraMap K M) := by rw [← map_inv, val_glMap]
  rw [show ((P * C.unipotentPart * P⁻¹ : GL ι K) : Matrix ι ι K) =
      conjRingHom P (C.unipotentPart : Matrix ι ι K) from rfl, hlog,
    show ℓ • (conjRingHom P (IsNilpotent.log (C.unipotentPart : Matrix ι ι K))).map
      (algebraMap K M) = conjRingHom (Matrix.GeneralLinearGroup.map (algebraMap K M) P)
      (ℓ • (IsNilpotent.log (C.unipotentPart : Matrix ι ι K)).map (algebraMap K M)) from by
    simp only [conjRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.map_mul, val_glMap, hPinv, Matrix.mul_smul, Matrix.smul_mul], ← hexp]
  rfl

/-- Conjugating a constant system conjugates its fundamental solution. -/
theorem constantFundamental_conj (e : Kˣ → Mˣ) (ℓ : M) (P C : GL ι K) :
    constantFundamental e ℓ (P * C * P⁻¹) =
      Matrix.GeneralLinearGroup.map (algebraMap K M) P * constantFundamental e ℓ C *
        (Matrix.GeneralLinearGroup.map (algebraMap K M) P)⁻¹ := by
  rw [constantFundamental_def, semisimpleFundamental_conj, unipotentFundamental_conj,
    constantFundamental_def]; group

omit [IsAlgClosed K] [CharZero K] [Algebra K M] [Algebra ℚ M] in
private def fromBlocksRingHom (R : Type*) [CommRing R] [Fintype κ] [DecidableEq κ] :
    Matrix ι ι R × Matrix κ κ R →+* Matrix (ι ⊕ κ) (ι ⊕ κ) R where
  toFun p := fromBlocks p.1 0 0 p.2
  map_one' := by simp [fromBlocks_one]
  map_mul' _ _ := by simp [fromBlocks_multiply]
  map_zero' := by simp
  map_add' _ _ := by ext (i | k) (j | l) <;> simp

omit [Field K] [IsAlgClosed K] [CharZero K] [Algebra K M] [Algebra ℚ M]
  [Fintype ι] [DecidableEq ι] in
private theorem isNilpotent_prod {A B : Type*} [Ring A] [Ring B] {a : A} {b : B}
    (ha : IsNilpotent a) (hb : IsNilpotent b) : IsNilpotent (a, b) :=
  ⟨max (nilpotencyClass a) (nilpotencyClass b), Prod.ext
    (pow_eq_zero_of_le (le_max_left _ _) (pow_nilpotencyClass ha))
    (pow_eq_zero_of_le (le_max_right _ _) (pow_nilpotencyClass hb))⟩

omit [Algebra ℚ M] in
private theorem semisimpleFundamental_fromBlocksGL [Fintype κ] [DecidableEq κ]
    (e : Kˣ → Mˣ) (C : GL ι K) (D : GL κ K) :
    semisimpleFundamental e (fromBlocksGL (C, D)) =
      fromBlocksGL (semisimpleFundamental e C, semisimpleFundamental e D) := by
  apply Units.ext
  rw [coe_fromBlocksGL]
  exact (semisimpleEval_fromBlocks (extendUnitFun e)
    (isSemisimple_toLin_semisimplePart' C) (isSemisimple_toLin_semisimplePart' D)
    (isSemisimple_toLin_semisimplePart' (fromBlocksGL (C, D)))
    (by rw [semisimplePart_fromBlocksGL, coe_toLin, coe_toLin, coe_toLin,
      Matrix.toMatrix'_mulVecLin, Matrix.toMatrix'_mulVecLin, Matrix.toMatrix'_mulVecLin,
      coe_fromBlocksGL])).symm

omit [IsAlgClosed K] in
private theorem unipotentFundamental_fromBlocksGL [Fintype κ] [DecidableEq κ]
    (ℓ : M) (C : GL ι K) (D : GL κ K) :
    unipotentFundamental ℓ (fromBlocksGL (C, D)) =
      fromBlocksGL (unipotentFundamental ℓ C, unipotentFundamental ℓ D) := Units.ext <| by
  rw [coe_fromBlocksGL, coe_unipotentFundamental, coe_unipotentFundamental,
    coe_unipotentFundamental, unipotentPart_fromBlocksGL, coe_fromBlocksGL]
  have hn : IsNilpotent
      (((C.unipotentPart : Matrix ι ι K), (D.unipotentPart : Matrix κ κ K)) - 1) :=
    isNilpotent_prod C.isNilpotent_unipotentPart_sub_one D.isNilpotent_unipotentPart_sub_one
  have h1 := IsNilpotent.map_log hn (fromBlocksRingHom K)
  have h2 := IsNilpotent.map_log hn (RingHom.fst (Matrix ι ι K) (Matrix κ κ K))
  have h3 := IsNilpotent.map_log hn (RingHom.snd (Matrix ι ι K) (Matrix κ κ K))
  have hnilC := ((isNilpotent_unipotentLog C).map (RingHom.mapMatrix (algebraMap K M))).smul ℓ
  have hnilD := ((isNilpotent_unipotentLog D).map (RingHom.mapMatrix (algebraMap K M))).smul ℓ
  rw [RingHom.mapMatrix_apply] at hnilC hnilD
  have hpair := isNilpotent_prod hnilC hnilD
  have hexp := IsNilpotent.map_exp hpair (fromBlocksRingHom M)
  have hf := IsNilpotent.map_exp hpair (RingHom.fst _ _)
  have hsnd := IsNilpotent.map_exp hpair (RingHom.snd _ _)
  simp only [fromBlocksRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    RingHom.coe_fst, RingHom.coe_snd] at h1 h2 h3 hexp hf hsnd
  rw [← h1, h2, h3, fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.map_zero _ (map_zero _), fromBlocks_smul, smul_zero, smul_zero, ← hf, ← hsnd]
  exact hexp.symm

/-- The fundamental solution of a block diagonal system is block diagonal. -/
theorem constantFundamental_fromBlocksGL [Fintype κ] [DecidableEq κ] (e : Kˣ → Mˣ) (ℓ : M)
    (C : GL ι K) (D : GL κ K) :
    constantFundamental e ℓ (fromBlocksGL (C, D)) =
      fromBlocksGL (constantFundamental e ℓ C, constantFundamental e ℓ D) := by
  simp only [constantFundamental_def, semisimpleFundamental_fromBlocksGL,
    unipotentFundamental_fromBlocksGL, ← map_mul, Prod.mk_mul_mk]

end ConjugacyAndDirectSum
end Fundamental
end TauCeti
