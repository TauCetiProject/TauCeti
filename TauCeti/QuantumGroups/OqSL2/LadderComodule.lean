/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.OqSL2.Sym2Comodule
public import TauCeti.QuantumGroups.UqSl2.ComulPow

/-!
# Every positive ladder module `L_m⁺` is a finite `O_q(SL₂)`-comodule

Let `q` be a generic parameter (nonzero and not a root of unity), `hq : q - q⁻¹ ≠ 0` and `β` a
unit, and give comodules of `O_q(SL₂)` the `U_q(sl₂)`-action obtained from the Hopf pairing
`TauCeti.UqSl2.hopfPairing hq β`. This file realizes every positive ladder module `L_m⁺` as a
finite comodule (`TauCeti.UqSl2.nonempty_ladderComodule`), and identifies the matrix coefficients
of `L_m⁺` inside `O_q(SL₂)` (`TauCeti.UqSl2.LadderComodule.hopfPairing_coefficientMatrix`).

The construction is inductive. Given realizations `N ≅ L_m⁺` and `M ≅ L_{m+1}⁺` and a comodule map
`j : M → N ⊗ ℂ²` sending the highest vector `v₀` of `M` to `w₀ ⊗ e₀`, the **contraction**
`M ⊗ ℂ² → N ⊗ ℂ` (apply `j`, reassociate, contract the two fundamental factors with the
`q`-antisymmetric comodule map `TauCeti.OqSL2.cupHom`) is a comodule map
(`TauCeti.UqSl2.contraction`), and
* it is surjective, because it hits `w₀ ⊗ 1` and `L_m⁺` is simple
  (`TauCeti.UqSl2.contraction_surjective`);
* its kernel, a subcomodule of dimension `2(m + 2) - (m + 1) = m + 3`, contains `v₀ ⊗ e₀`, a
  vector of weight `q^(m+2)` killed by `E` and `F^(m+3)`, hence is `L_{m+2}⁺` through the
  highest-weight lift (`TauCeti.UqSl2.exists_ladderEquiv`,
  `TauCeti.UqSl2.exists_ladderEquiv_ker_contraction`).

The induction starts from the fundamental comodule (`L₁⁺`) and the kernel of the
`q`-antisymmetric map on `ℂ² ⊗ ℂ²` (`L₂⁺`, `TauCeti.UqSl2.sym2Equiv`); `L₀⁺` is the trivial
comodule.

Genericity of `q` is used for the simplicity of `L_m⁺` and the injectivity of the highest-weight
lift; at roots of unity the statement is not claimed. No unitary or C*-structure is used.

This is a step of QuantumGroups §8.6 (finite coefficients of the positive ladder modules).
-/

public section

open TensorProduct TauCeti Module

namespace TauCeti.UqSl2

open OqSL2

attribute [local instance] Comodule.tensor Comodule.trivial

variable {q : ℂ} (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) [Fact (q ≠ 0)]

section Tensor

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [Comodule ℂ (OqSL2 q) M]
  [AddCommGroup N] [Module ℂ N] [Comodule ℂ (OqSL2 q) N]

/-- The paired action of `F^r` on a tensor product of comodules, from the `q`-binomial expansion
`TauCeti.UqSl2.comul_f_pow`. -/
theorem pairedAction_f_pow_tmul (r : ℕ) (x : M) (y : N) :
    pairedAction hq β (f q ^ r) (x ⊗ₜ[ℂ] y) = ∑ s ∈ Finset.range (r + 1),
      (q ^ (s * (r - s)) * quantumBinomial q r s) •
        (pairedAction hq β (f q ^ (r - s)) x ⊗ₜ[ℂ]
          pairedAction hq β (f q ^ s * kInv q ^ (r - s)) y) := by
  rw [pairedAction_tensor, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    comul_f_pow]
  simp only [map_sum, map_smul, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.AlgebraTensorModule.map_tmul]

end Tensor

/-- The associator as a comodule morphism. -/
noncomputable def assocHom (M N P : Type*) [AddCommGroup M] [Module ℂ M] [Comodule ℂ (OqSL2 q) M]
    [AddCommGroup N] [Module ℂ N] [Comodule ℂ (OqSL2 q) N]
    [AddCommGroup P] [Module ℂ P] [Comodule ℂ (OqSL2 q) P] :
    Comodule.Hom ℂ (OqSL2 q) ((M ⊗[ℂ] N) ⊗[ℂ] P) (M ⊗[ℂ] (N ⊗[ℂ] P)) where
  toLinearMap := (TensorProduct.assoc ℂ M N P).toLinearMap
  map_coact := by
    apply TensorProduct.ext_threefold
    intro m n p
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.assoc_tmul, Comodule.tensor_coact, Comodule.tensorCoact_tmul]
    exact Comodule.tensorCombine_assoc (R := ℂ) (C := OqSL2 q)
      (Comodule.coact (R := ℂ) (C := OqSL2 q) (M := M) m)
      (Comodule.coact (R := ℂ) (C := OqSL2 q) (M := N) n)
      (Comodule.coact (R := ℂ) (C := OqSL2 q) (M := P) p)

section Lift

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [Comodule ℂ (OqSL2 q) X]
  [FiniteDimensional ℂ X]

/-- **Recognizing `L_n⁺` inside a comodule.** At a generic parameter, a finite comodule of
dimension `n + 1` whose paired action has a nonzero vector `v` of weight `qⁿ` killed by `E` and by
`F^(n+1)` is `L_n⁺`: the highest-weight lift `v₀ ↦ v` is a linear isomorphism intertwining the
ladder action with the paired action. -/
theorem exists_ladderEquiv (hgen : IsGenericQuantumParameter q) (n : ℕ) {v : X} (hv : v ≠ 0)
    (hk : pairedAction hq β (k q) v = q ^ n • v) (he : pairedAction hq β (e q) v = 0)
    (hf : pairedAction hq β (f q ^ (n + 1)) v = 0) (hdim : finrank ℂ X = n + 1) :
    ∃ ψ : LadderModule q n 1 ≃ₗ[ℂ] X, ψ (LadderModule.vec q n 1 0) = v ∧
      ∀ x w, ψ (x • w) = pairedAction hq β x (ψ w) := by
  let _ : Module (UqSl2 q) X :=
    Module.compHom X (pairedAction hq β (M := X) : UqSl2 q →+* Module.End ℂ X)
  have : IsScalarTower ℂ (UqSl2 q) X := ⟨fun c a x => by
    change pairedAction hq β (c • a) x = c • pairedAction hq β a x
    rw [map_smul, LinearMap.smul_apply]⟩
  have hv' : v ∈ weightSpace q X (((1 : ℤˣ) : ℂ) * q ^ n) := by
    rw [weightSpace_def, Module.End.mem_eigenspace_iff]
    simp only [Units.val_one, Int.cast_one, one_mul]
    exact hk
  let φ := LadderModule.lift hgen hv' he hf
  have hinj : Function.Injective φ := LadderModule.lift_injective hgen hv' he hf hv
  have hbij : Function.Bijective (φ.restrictScalars ℂ) := by
    refine ⟨hinj, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [LadderModule.finrank_eq, hdim])).mp hinj
  refine ⟨LinearEquiv.ofBijective (φ.restrictScalars ℂ) hbij, ?_, fun x w => ?_⟩
  · exact LadderModule.lift_vec_zero hgen hv' he hf
  · exact φ.map_smul x w

end Lift

section Contraction

attribute [local instance] fundamentalComodule

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [Comodule ℂ (OqSL2 q) M]
  [AddCommGroup N] [Module ℂ N] [Comodule ℂ (OqSL2 q) N]

variable (q) in
/-- **The contraction** `M ⊗ ℂ² → N ⊗ ℂ` of a comodule map `j : M → N ⊗ ℂ²`: apply `j`,
reassociate, and contract the last two fundamental factors with the `q`-antisymmetric comodule map
`cupHom`. It is a comodule map. -/
noncomputable def contraction (j : Comodule.Hom ℂ (OqSL2 q) M (N ⊗[ℂ] (Fin 2 → ℂ))) :
    Comodule.Hom ℂ (OqSL2 q) (M ⊗[ℂ] (Fin 2 → ℂ)) (N ⊗[ℂ] ℂ) :=
  (Comodule.Hom.tensorMap (Comodule.Hom.id ℂ (OqSL2 q) N) (cupHom q)).comp
    ((assocHom N (Fin 2 → ℂ) (Fin 2 → ℂ)).comp
      (Comodule.Hom.tensorMap j (Comodule.Hom.id ℂ (OqSL2 q) (Fin 2 → ℂ))))

theorem contraction_tmul_of_eq (j : Comodule.Hom ℂ (OqSL2 q) M (N ⊗[ℂ] (Fin 2 → ℂ))) {x : M}
    {n : N} {a : Fin 2} (hx : j x = n ⊗ₜ[ℂ] Pi.single a 1) (b : Fin 2) :
    contraction q j (x ⊗ₜ[ℂ] Pi.single b 1) = n ⊗ₜ[ℂ] cupMatrix q a b := by
  simp [contraction, hx, assocHom, cupFunctional_single]

end Contraction

section FundamentalVectors

attribute [local instance] fundamentalComodule

theorem pairedAction_k_e₀ : pairedAction hq β (k q) (Pi.single 0 1 : Fin 2 → ℂ) =
    q • (Pi.single 0 1 : Fin 2 → ℂ) := by
  rw [pairedAction_fundamentalComodule, Matrix.mulVecLin_apply, rep_k_e₀]

theorem pairedAction_e_e₀ : pairedAction hq β (e q) (Pi.single 0 1 : Fin 2 → ℂ) = 0 := by
  rw [pairedAction_fundamentalComodule, Matrix.mulVecLin_apply, rep_e_e₀]

theorem pairedAction_kInv_pow_e₀ (t : ℕ) :
    pairedAction hq β (kInv q ^ t) (Pi.single 0 1 : Fin 2 → ℂ) =
      q⁻¹ ^ t • (Pi.single 0 1 : Fin 2 → ℂ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, map_mul, mul_apply_eq_comp, pairedAction_fundamentalComodule (x := kInv q),
      Matrix.mulVecLin_apply, rep_kInv_e₀, map_smul, ih, smul_smul, pow_succ, mul_comm]

theorem pairedAction_f_pow_e₀ {s : ℕ} (hs : 2 ≤ s) :
    pairedAction hq β (f q ^ s) (Pi.single 0 1 : Fin 2 → ℂ) = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [add_comm, pow_add, map_mul, mul_apply_eq_comp, sq, map_mul, mul_apply_eq_comp,
    pairedAction_fundamentalComodule (x := f q)]
  simp only [Matrix.mulVecLin_apply, rep_f_e₀, Matrix.mulVec_smul, rep_f_e₁, smul_zero, map_zero]

end FundamentalVectors

section Step

attribute [local instance] fundamentalComodule

variable (hgen : IsGenericQuantumParameter q)
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [Comodule ℂ (OqSL2 q) M]
  [FiniteDimensional ℂ M] [AddCommGroup N] [Module ℂ N] [Comodule ℂ (OqSL2 q) N]
  [FiniteDimensional ℂ N]

omit [FiniteDimensional ℂ M] [FiniteDimensional ℂ N] in
include hgen in
/-- **The contraction is surjective.** If `N` is `L_m⁺` and `j` sends some vector to `w₀ ⊗ e₀`, with
`w₀` the highest vector of `N`, then the contraction hits `w₀ ⊗ 1`, and the simplicity of `L_m⁺`
(generic `q`) spreads this to all of `N ⊗ ℂ`. -/
theorem contraction_surjective {m : ℕ} (ψN : LadderModule q m 1 ≃ₗ[ℂ] N)
    (hψN : ∀ x w, ψN (x • w) = pairedAction hq β x (ψN w))
    (j : Comodule.Hom ℂ (OqSL2 q) M (N ⊗[ℂ] (Fin 2 → ℂ))) {x₀ : M}
    (hx₀ : j x₀ = ψN (LadderModule.vec q m 1 0) ⊗ₜ[ℂ] Pi.single 0 1) :
    Function.Surjective (contraction q j) := by
  intro y
  have hsimple := (isSimpleModule_iff_toSpanSingleton_surjective.mp
    (LadderModule.isSimpleModule (ε := 1) (quantumFactorial_ne_zero hgen m))).2
  obtain ⟨a, ha⟩ := hsimple (LadderModule.vec q m 1 0) (by simp)
    (ψN.symm (TensorProduct.rid ℂ N y))
  rw [LinearMap.toSpanSingleton_apply] at ha
  refine ⟨pairedAction hq β a (x₀ ⊗ₜ[ℂ] Pi.single 1 1), ?_⟩
  rw [Comodule.Hom.map_pairedAction, contraction_tmul_of_eq j hx₀]
  have h01 : cupMatrix q 0 1 = 1 := rfl
  rw [h01, ← Comodule.Hom.ridSymm_apply (R := ℂ) (C := OqSL2 q), ← Comodule.Hom.map_pairedAction,
    ← hψN, ha,
    LinearEquiv.apply_symm_apply, Comodule.Hom.ridSymm_apply (R := ℂ) (C := OqSL2 q)]
  exact (TensorProduct.rid ℂ N).injective (by simp)

section Highest

variable {m : ℕ} (ψM : LadderModule q (m + 1) 1 ≃ₗ[ℂ] M)
  (hψM : ∀ x w, ψM (x • w) = pairedAction hq β x (ψM w))
include hψM

omit [FiniteDimensional ℂ M] [FiniteDimensional ℂ N] in
/-- `v₀ ⊗ e₀` has weight `q^(m+2)`. -/
theorem pairedAction_k_highest_tmul :
    pairedAction hq β (k q)
        (ψM (LadderModule.vec q (m + 1) 1 0) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) =
      q ^ (m + 2) • (ψM (LadderModule.vec q (m + 1) 1 0) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) := by
  rw [pairedAction_k_tmul, pairedAction_k_e₀, ← hψM, LadderModule.k_smul_vec]
  simp only [Units.val_one, Int.cast_one, one_mul, map_smul, mul_zero, sub_zero, zpow_natCast,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  rw [← pow_succ']

omit [FiniteDimensional ℂ M] [FiniteDimensional ℂ N] in
/-- `v₀ ⊗ e₀` is killed by `E`. -/
theorem pairedAction_e_highest_tmul :
    pairedAction hq β (e q)
      (ψM (LadderModule.vec q (m + 1) 1 0) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) = 0 := by
  rw [pairedAction_e_tmul, pairedAction_e_e₀, TensorProduct.tmul_zero, add_zero, ← hψM,
    LadderModule.e_smul_vec, LadderModule.vec_eq_zero_of_neg (by norm_num), smul_zero, map_zero,
    TensorProduct.zero_tmul]

omit [FiniteDimensional ℂ M] [FiniteDimensional ℂ N] in
/-- `v₀ ⊗ e₀` is killed by `F^(m+3)`. -/
theorem pairedAction_f_pow_highest_tmul :
    pairedAction hq β (f q ^ (m + 2 + 1))
      (ψM (LadderModule.vec q (m + 1) 1 0) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) = 0 := by
  rw [pairedAction_f_pow_tmul]
  refine Finset.sum_eq_zero fun s _ => ?_
  rcases Nat.lt_or_ge s 2 with hs2 | hs2
  · have hF : pairedAction hq β (f q ^ (m + 2 + 1 - s)) (ψM (LadderModule.vec q (m + 1) 1 0)) =
        0 := by
      rw [← hψM, LadderModule.f_pow_smul_vec_zero, LadderModule.vec_eq_zero_of_lt (by omega),
        smul_zero, map_zero]
    rw [hF, TensorProduct.zero_tmul, smul_zero]
  · rw [map_mul, mul_apply_eq_comp, pairedAction_kInv_pow_e₀, map_smul,
      pairedAction_f_pow_e₀ hq β hs2, smul_zero, TensorProduct.tmul_zero, smul_zero]

end Highest

include hgen in
/-- The kernel of a surjective contraction from `L_{m+1}⁺ ⊗ ℂ²` onto `L_m⁺ ⊗ ℂ` has dimension
`2(m + 2) - (m + 1) = m + 3`. -/
theorem finrank_ker_contraction {m : ℕ} (ψN : LadderModule q m 1 ≃ₗ[ℂ] N)
    (hψN : ∀ x w, ψN (x • w) = pairedAction hq β x (ψN w))
    (ψM : LadderModule q (m + 1) 1 ≃ₗ[ℂ] M) (j : Comodule.Hom ℂ (OqSL2 q) M (N ⊗[ℂ] (Fin 2 → ℂ)))
    {x₀ : M} (hx₀ : j x₀ = ψN (LadderModule.vec q m 1 0) ⊗ₜ[ℂ] Pi.single 0 1) :
    finrank ℂ (Comodule.Hom.ker (contraction q j)) = m + 3 := by
  have hdimM : finrank ℂ M = m + 2 := by rw [← ψM.finrank_eq, LadderModule.finrank_eq]
  have hdimN : finrank ℂ N = m + 1 := by rw [← ψN.finrank_eq, LadderModule.finrank_eq]
  rw [(Subcomodule.toSubmoduleEquiv _).finrank_eq, Comodule.Hom.ker_toSubmodule]
  have hrn := LinearMap.finrank_range_add_finrank_ker (contraction q j).toLinearMap
  rw [LinearMap.range_eq_top.mpr (contraction_surjective hq β hgen ψN hψN j hx₀), finrank_top,
    Module.finrank_tensorProduct, Module.finrank_self, mul_one, hdimN,
    Module.finrank_tensorProduct, hdimM, Module.finrank_fin_fun] at hrn
  omega

include hgen in
/-- **The inductive step.** Let `N ≅ L_m⁺` and `M ≅ L_{m+1}⁺` be finite comodules (through their
paired actions) and `j : M → N ⊗ ℂ²` a comodule map sending the highest vector of `M` to
`w₀ ⊗ e₀`, `w₀` the highest vector of `N`. Then the kernel of the contraction of `j`, a subcomodule
of `M ⊗ ℂ²`, is `L_{m+2}⁺`, with highest vector `v₀ ⊗ e₀`. Generic `q` is used. -/
theorem exists_ladderEquiv_ker_contraction {m : ℕ}
    (ψN : LadderModule q m 1 ≃ₗ[ℂ] N) (hψN : ∀ x w, ψN (x • w) = pairedAction hq β x (ψN w))
    (ψM : LadderModule q (m + 1) 1 ≃ₗ[ℂ] M) (hψM : ∀ x w, ψM (x • w) = pairedAction hq β x (ψM w))
    (j : Comodule.Hom ℂ (OqSL2 q) M (N ⊗[ℂ] (Fin 2 → ℂ)))
    (hj : j (ψM (LadderModule.vec q (m + 1) 1 0)) =
      ψN (LadderModule.vec q m 1 0) ⊗ₜ[ℂ] Pi.single 0 1) :
    ∃ ψ : LadderModule q (m + 2) 1 ≃ₗ[ℂ] Comodule.Hom.ker (contraction q j),
      ((ψ (LadderModule.vec q (m + 2) 1 0) : Comodule.Hom.ker (contraction q j)) :
          M ⊗[ℂ] (Fin 2 → ℂ)) =
        ψM (LadderModule.vec q (m + 1) 1 0) ⊗ₜ[ℂ] Pi.single 0 1 ∧
      ∀ x w, ψ (x • w) = pairedAction hq β x (ψ w) := by
  set K := Comodule.Hom.ker (contraction q j)
  set v := ψM (LadderModule.vec q (m + 1) 1 0) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)
  have hvK : v ∈ K := by
    rw [Comodule.Hom.mem_ker, contraction_tmul_of_eq j hj]
    rw [show cupMatrix q 0 0 = 0 from rfl, TensorProduct.tmul_zero]
  have hsub (x : UqSl2 q) (w : K) :
      ((pairedAction hq β x w : K) : M ⊗[ℂ] (Fin 2 → ℂ)) = pairedAction hq β x (w : M ⊗[ℂ] _) := by
    rw [← Subcomodule.subtype_apply K, Comodule.Hom.map_pairedAction, Subcomodule.subtype_apply]
  have hvne : v ≠ 0 := by
    intro h
    have hx0 : ψM (LadderModule.vec q (m + 1) 1 0) ≠ 0 := by
      rw [ne_eq, LinearEquiv.map_eq_zero_iff, LadderModule.vec_eq_zero_iff]
      omega
    apply hx0
    have := congrArg (fun t => TensorProduct.rid ℂ M
      (TensorProduct.map LinearMap.id (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) t)) h
    simpa [v] using this
  obtain ⟨ψ, hψ0, hψ⟩ := exists_ladderEquiv hq β (X := K) hgen (m + 2)
    (v := ⟨v, hvK⟩) (fun h => hvne (congrArg Subtype.val h))
    (Subtype.ext (by rw [hsub, pairedAction_k_highest_tmul hq β ψM hψM]; rfl))
    (Subtype.ext (by rw [hsub, pairedAction_e_highest_tmul hq β ψM hψM]; rfl))
    (Subtype.ext (by rw [hsub, pairedAction_f_pow_highest_tmul hq β ψM hψM]; rfl))
    (finrank_ker_contraction hq β hgen ψN hψN ψM j hj)
  exact ⟨ψ, by rw [hψ0], hψ⟩

end Step

section Realization

attribute [local instance] fundamentalComodule

variable (q) in
/-- **A realization of `L_m⁺` as a finite `O_q(SL₂)`-comodule**: a finite-dimensional comodule with
a linear isomorphism from `L_m⁺` intertwining the ladder action and the paired action. -/
structure LadderComodule (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) (m : ℕ) where
  /-- The comodule. -/
  carrier : Type
  [instAddCommGroup : AddCommGroup carrier]
  [instModule : Module ℂ carrier]
  [instComodule : Comodule ℂ (OqSL2 q) carrier]
  [instFiniteDimensional : FiniteDimensional ℂ carrier]
  /-- The identification with `L_m⁺`. -/
  equiv : LadderModule q m 1 ≃ₗ[ℂ] carrier
  /-- The identification intertwines the ladder action with the paired action. -/
  equiv_smul : ∀ x w, equiv (x • w) = pairedAction hq β x (equiv w)

attribute [instance] LadderComodule.instAddCommGroup LadderComodule.instModule
  LadderComodule.instComodule LadderComodule.instFiniteDimensional

variable (q) in
/-- Two consecutive realizations `L_m⁺` and `L_{m+1}⁺` with a comodule map
`L_{m+1}⁺ → L_m⁺ ⊗ ℂ²` matching the highest vectors. -/
structure LadderComodulePair (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) (m : ℕ) where
  /-- The realization of `L_m⁺`. -/
  low : LadderComodule q hq β m
  /-- The realization of `L_{m+1}⁺`. -/
  high : LadderComodule q hq β (m + 1)
  /-- The comodule map `L_{m+1}⁺ → L_m⁺ ⊗ ℂ²`. -/
  incl : Comodule.Hom ℂ (OqSL2 q) high.carrier (low.carrier ⊗[ℂ] (Fin 2 → ℂ))
  /-- It sends the highest vector to the highest vector tensor `e₀`. -/
  incl_vec : incl (high.equiv (LadderModule.vec q (m + 1) 1 0)) =
    low.equiv (LadderModule.vec q m 1 0) ⊗ₜ[ℂ] Pi.single 0 1

variable (hgen : IsGenericQuantumParameter q)

include hgen in
theorem exists_fundamental_ladderEquiv :
    ∃ ψ : LadderModule q 1 1 ≃ₗ[ℂ] (Fin 2 → ℂ), ψ (LadderModule.vec q 1 1 0) = Pi.single 0 1 ∧
      ∀ x w, ψ (x • w) = pairedAction hq β x (ψ w) :=
  exists_ladderEquiv hq β hgen 1 (by simp) (by rw [pairedAction_k_e₀, pow_one])
    (pairedAction_e_e₀ hq β) (pairedAction_f_pow_e₀ hq β le_rfl) (Module.finrank_fin_fun ℂ)

/-- The fundamental comodule realizes `L₁⁺`. -/
noncomputable def fundamentalLadderComodule : LadderComodule q hq β 1 where
  carrier := Fin 2 → ℂ
  equiv := (exists_fundamental_ladderEquiv hq β hgen).choose
  equiv_smul := (exists_fundamental_ladderEquiv hq β hgen).choose_spec.2

/-- The subcomodule `sym2Subcomodule q` realizes `L₂⁺`. -/
noncomputable def sym2LadderComodule : LadderComodule q hq β 2 where
  carrier := sym2Subcomodule q
  equiv := sym2Equiv (q := q) β
  equiv_smul := sym2Equiv_smul hq β

/-- The base pair `(L₁⁺, L₂⁺) = (ℂ², sym2Subcomodule q)` with the inclusion. -/
noncomputable def baseLadderComodulePair : LadderComodulePair q hq β 1 where
  low := fundamentalLadderComodule hq β hgen
  high := sym2LadderComodule hq β
  incl := Subcomodule.subtype (sym2Subcomodule q)
  incl_vec := by
    refine (Subcomodule.subtype_apply (sym2Subcomodule q)
      (sym2Equiv (q := q) β (LadderModule.vec q 2 1 0))).trans ?_
    rw [coe_sym2Equiv_apply, sym2Embed_vec₀]
    exact congrArg (· ⊗ₜ[ℂ] _) (exists_fundamental_ladderEquiv hq β hgen).choose_spec.1.symm

/-- **The inductive step on pairs**: `(L_m⁺, L_{m+1}⁺) ↦ (L_{m+1}⁺, L_{m+2}⁺)`, with `L_{m+2}⁺` the
kernel of the contraction. -/
noncomputable def LadderComodulePair.succ (P : LadderComodulePair q hq β m) :
    LadderComodulePair q hq β (m + 1) :=
  have h := exists_ladderEquiv_ker_contraction hq β hgen P.low.equiv P.low.equiv_smul
    P.high.equiv P.high.equiv_smul P.incl P.incl_vec
  { low := P.high
    high :=
      { carrier := Comodule.Hom.ker (contraction q P.incl)
        equiv := h.choose
        equiv_smul := h.choose_spec.2 }
    incl := Subcomodule.subtype _
    incl_vec := by
      rw [Subcomodule.subtype_apply]
      exact h.choose_spec.1 }

/-- The pairs `(L_{m+1}⁺, L_{m+2}⁺)` built from the base pair by the inductive step. -/
noncomputable def ladderComodulePair : (m : ℕ) → LadderComodulePair q hq β (m + 1)
  | 0 => baseLadderComodulePair hq β hgen
  | m + 1 => (ladderComodulePair m).succ hq β hgen

include hgen in
/-- **Every positive ladder module `L_m⁺` is a finite `O_q(SL₂)`-comodule** at a generic parameter:
`L₀⁺` is the trivial comodule, `L₁⁺` the fundamental comodule, `L₂⁺` the kernel of the
`q`-antisymmetric map on `ℂ² ⊗ ℂ²`, and `L_{m+2}⁺` the kernel of the contraction
`L_{m+1}⁺ ⊗ ℂ² → L_m⁺`. -/
theorem nonempty_ladderComodule : ∀ m : ℕ, Nonempty (LadderComodule q hq β m)
  | 0 => by
    let : Comodule ℂ (OqSL2 q) ℂ := Comodule.trivial
    obtain ⟨ψ, -, hψ⟩ := exists_ladderEquiv hq β (X := ℂ) hgen 0 one_ne_zero
      (by simp [pairedAction_trivial]) (by simp [pairedAction_trivial])
      (by simp [pairedAction_trivial]) (Module.finrank_self ℂ)
    exact ⟨⟨ℂ, ψ, hψ⟩⟩
  | m + 1 => ⟨(ladderComodulePair hq β hgen m).low⟩

/-- The basis of a realization transported from the ladder basis. -/
noncomputable def LadderComodule.basis (R : LadderComodule q hq β m) :
    Module.Basis (Fin (m + 1)) ℂ R.carrier :=
  (LadderModule.basis q m 1).map R.equiv

/-- **The matrix coefficients of `L_m⁺` in `O_q(SL₂)`.** For a realization of `L_m⁺`, the
coefficient matrix in the transported ladder basis pairs with `x` to the matrix of `x` on
`L_m⁺`. -/
theorem LadderComodule.hopfPairing_coefficientMatrix (R : LadderComodule q hq β m)
    (x : UqSl2 q) :
    (Comodule.coefficientMatrix (C := OqSL2 q) R.basis).map (hopfPairing hq β x) =
      LinearMap.toMatrix (LadderModule.basis q m 1) (LadderModule.basis q m 1)
        (LadderModule.rep q m 1 x) := by
  rw [← toMatrix_pairedAction]
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LadderComodule.basis,
    Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply, ← R.equiv_smul,
    LinearEquiv.symm_apply_apply, LadderModule.smul_def]

end Realization

end TauCeti.UqSl2
