/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.OqSL2.Cap
public import TauCeti.QuantumGroups.UqSl2.LadderModule.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
public import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
public import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Every positive ladder module `L_m⁺` is a finite `O_q(SL₂)`-comodule

Let `q` be a generic parameter (nonzero and not a root of unity), `hq : q - q⁻¹ ≠ 0` and `β` a
unit, and give comodules of `O_q(SL₂)` the `U_q(sl₂)`-action obtained from the Hopf pairing
`TauCeti.UqSl2.hopfPairing hq β`. This file realizes every positive ladder module `L_m⁺` as a
finite comodule (`TauCeti.UqSl2.nonempty_ladderComodule`), and computes Hopf pairing values on its
coefficient matrix (`TauCeti.UqSl2.LadderComodule.hopfPairing_coefficientMatrix`).

The construction is inductive. Given realizations `N ≅ L_m⁺` and `M ≅ L_{m+1}⁺` and a comodule map
`j : M → N ⊗ ℂ²` sending the highest vector `v₀` of `M` to `w₀ ⊗ e₀`, the **contraction**
`M ⊗ ℂ² → N ⊗ ℂ` (apply `j`, reassociate, contract the two fundamental factors with the
`q`-antisymmetric comodule map `TauCeti.OqSL2.capHom`) is a comodule map
(`TauCeti.OqSL2.contraction`), and
* it is surjective, because it hits `w₀ ⊗ 1` and `L_m⁺` is simple
  (`TauCeti.UqSl2.contraction_surjective`);
* its kernel, a subcomodule of dimension `2(m + 2) - (m + 1) = m + 3`, contains `v₀ ⊗ e₀`, a
  vector of weight `q^(m+2)` killed by `E` and `F^(m+3)`, hence is `L_{m+2}⁺` through the
  highest-weight lift (`TauCeti.UqSl2.exists_ladderEquiv`,
  `TauCeti.UqSl2.exists_ladderEquiv_ker_contraction`).

The induction starts from the trivial and fundamental comodules (`L₀⁺` and `L₁⁺`),
using the inverse left unitor for the base inclusion.

Genericity of `q` is used for the simplicity of `L_m⁺` and the injectivity of the highest-weight
lift; at roots of unity the statement is not claimed. No unitary or C*-structure is used.

For background, see Christian Kassel, *Quantum Groups*, Springer, 1995,
III.6, pp. 62–63, and VII.5–7, pp. 154–157. His coproduct and left-coaction
conventions differ from the right-coaction conventions used here.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct TauCeti Module

namespace TauCeti.UqSl2

open OqSL2

attribute [local instance] Comodule.tensor Comodule.trivial

variable {q : ℂ} (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) [Fact (q ≠ 0)]

section Lift

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [Comodule ℂ (OqSL2 q) X]

/-- **Recognizing `L_n⁺` inside a comodule.** At a generic parameter, a finite comodule of
dimension `n + 1` whose paired action has a nonzero vector `v` of weight `qⁿ` killed by `E` and by
`F^(n+1)` is `L_n⁺`: the highest-weight lift `v₀ ↦ v` is a linear isomorphism intertwining the
ladder action with the paired action. -/
theorem exists_ladderEquiv (hgen : IsGenericQuantumParameter q) (n : ℕ) {v : X} (hv : v ≠ 0)
    (hk : pairedAction hq β (k q) v = q ^ n • v) (he : pairedAction hq β (e q) v = 0)
    (hf : pairedAction hq β (f q ^ (n + 1)) v = 0) (hdim : finrank ℂ X = n + 1) :
    ∃ ψ : LadderModule q n 1 ≃ₗ[ℂ] X, ψ (LadderModule.vec q n 1 0) = v ∧
      ∀ x w, ψ (x • w) = pairedAction hq β x (ψ w) := by
  let := pairedActionModule hq β (M := X)
  let := isScalarTower_pairedActionModule hq β (M := X)
  have hv' : v ∈ weightSpace q X (((1 : ℤˣ) : ℂ) * q ^ n) := by
    rw [weightSpace_def, Module.End.mem_eigenspace_iff]
    simp only [Units.val_one, Int.cast_one, one_mul]
    simpa only [Algebra.lsmul_apply, pairedActionModule_smul] using hk
  let ψ := LadderModule.liftEquiv hgen hv'
    (by simpa only [pairedActionModule_smul] using he)
    (by simpa only [pairedActionModule_smul] using hf) hv hdim
  exact ⟨ψ.restrictScalars ℂ, LadderModule.liftEquiv_vec_zero _ _ _ _ _ _,
    fun x w => by
      simpa only [LinearEquiv.restrictScalars_apply, pairedActionModule_smul]
        using ψ.map_smul x w⟩

end Lift

end TauCeti.UqSl2

namespace TauCeti.OqSL2

section Contraction

attribute [local instance] Comodule.tensor Comodule.trivial fundamentalComodule

variable {q : ℂ} [Fact (q ≠ 0)]

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [Comodule ℂ (OqSL2 q) M]
   [AddCommGroup N] [Module ℂ N] [Comodule ℂ (OqSL2 q) N]

variable (q) in
/-- **The contraction** `M ⊗ ℂ² → N ⊗ ℂ` of a comodule map `j : M → N ⊗ ℂ²`: apply `j`,
reassociate, and contract the last two fundamental factors with the `q`-antisymmetric comodule map
`capHom`. It is a comodule map. -/
noncomputable def contraction (j : Comodule.Hom ℂ (OqSL2 q) M (N ⊗[ℂ] (Fin 2 → ℂ))) :
    Comodule.Hom ℂ (OqSL2 q) (M ⊗[ℂ] (Fin 2 → ℂ)) (N ⊗[ℂ] ℂ) :=
  (Comodule.Hom.tensorMap (Comodule.Hom.id ℂ (OqSL2 q) N) (capHom q)).comp
    ((Comodule.Hom.assoc N (Fin 2 → ℂ) (Fin 2 → ℂ)).comp
      (Comodule.Hom.tensorMap j (Comodule.Hom.id ℂ (OqSL2 q) (Fin 2 → ℂ))))

/-- Evaluation of contraction on an arbitrary simple tensor. -/
theorem contraction_tmul (j : Comodule.Hom ℂ (OqSL2 q) M (N ⊗[ℂ] (Fin 2 → ℂ)))
    (x : M) (w : Fin 2 → ℂ) :
    contraction q j (x ⊗ₜ[ℂ] w) = (capFunctional q).lTensor N
      (TensorProduct.assoc ℂ N (Fin 2 → ℂ) (Fin 2 → ℂ) (j x ⊗ₜ[ℂ] w)) := by
  simp only [contraction, Comodule.Hom.comp_apply, Comodule.Hom.tensorMap_apply,
    TensorProduct.map_tmul, Comodule.Hom.id_toLinearMap, LinearMap.id_apply]
  rw [← Comodule.Hom.coe_toLinearMap, Comodule.Hom.assoc_toLinearMap, capHom_toLinearMap,
    LinearMap.lTensor_def]
  simp only [Comodule.Hom.coe_toLinearMap, LinearEquiv.coe_toLinearMap]

theorem contraction_tmul_of_eq (j : Comodule.Hom ℂ (OqSL2 q) M (N ⊗[ℂ] (Fin 2 → ℂ))) {x : M}
    {n : N} {a : Fin 2} (hx : j x = n ⊗ₜ[ℂ] Pi.single a 1) (b : Fin 2) :
    contraction q j (x ⊗ₜ[ℂ] Pi.single b 1) = n ⊗ₜ[ℂ] capMatrix q a b := by
  rw [contraction_tmul, hx, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
    capFunctional_single]

end Contraction

end TauCeti.OqSL2

namespace TauCeti.UqSl2

open OqSL2

variable {q : ℂ} (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) [Fact (q ≠ 0)]

attribute [local instance] Comodule.tensor Comodule.trivial

section Step

attribute [local instance] fundamentalComodule

variable (hgen : IsGenericQuantumParameter q)
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [Comodule ℂ (OqSL2 q) M]
  [AddCommGroup N] [Module ℂ N] [Comodule ℂ (OqSL2 q) N]

/-- **The contraction is surjective.** If `N` is `L_m⁺` and `j` sends some vector to `w₀ ⊗ e₀`, with
`w₀` the highest vector of `N`, then the contraction hits `w₀ ⊗ 1`, and the simplicity of `L_m⁺`
(when its quantum factorial is nonzero) spreads this to all of `N ⊗ ℂ`. -/
theorem contraction_surjective {m : ℕ} (hm : quantumFactorial q m ≠ 0)
    (ψN : LadderModule q m 1 ≃ₗ[ℂ] N)
    (hψN : ∀ x w, ψN (x • w) = pairedAction hq β x (ψN w))
    (j : Comodule.Hom ℂ (OqSL2 q) M (N ⊗[ℂ] (Fin 2 → ℂ))) {x₀ : M}
    (hx₀ : j x₀ = ψN (LadderModule.vec q m 1 0) ⊗ₜ[ℂ] Pi.single 0 1) :
    Function.Surjective (contraction q j) := by
  intro y
  have hsimple := (isSimpleModule_iff_toSpanSingleton_surjective.mp
    (LadderModule.isSimpleModule (ε := 1) hm)).2
  obtain ⟨a, ha⟩ := hsimple (LadderModule.vec q m 1 0) (by simp)
    (ψN.symm (TensorProduct.rid ℂ N y))
  rw [LinearMap.toSpanSingleton_apply] at ha
  refine ⟨pairedAction hq β a (x₀ ⊗ₜ[ℂ] Pi.single 1 1), ?_⟩
  rw [Comodule.Hom.map_pairedAction, contraction_tmul_of_eq j hx₀]
  have h01 := capMatrix_zero_one q
  rw [h01, ← Comodule.Hom.ridSymm_apply (R := ℂ) (C := OqSL2 q), ← Comodule.Hom.map_pairedAction,
    ← hψN, ha,
    LinearEquiv.apply_symm_apply, Comodule.Hom.ridSymm_apply (R := ℂ) (C := OqSL2 q)]
  exact (TensorProduct.rid ℂ N).injective (by simp)

section Highest

variable {m : ℕ} (ψM : LadderModule q (m + 1) 1 ≃ₗ[ℂ] M)
  (hψM : ∀ x w, ψM (x • w) = pairedAction hq β x (ψM w))
include hψM

/-- `v₀ ⊗ e₀` has weight `q^(m+2)`. -/
private theorem pairedAction_k_highest_tmul :
    pairedAction hq β (k q)
        (ψM (LadderModule.vec q (m + 1) 1 0) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) =
      q ^ (m + 2) • (ψM (LadderModule.vec q (m + 1) 1 0) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) := by
  rw [pairedAction_k_tmul, pairedAction_k_single_zero, ← hψM, LadderModule.k_smul_vec]
  simp only [Units.val_one, Int.cast_one, one_mul, map_smul, mul_zero, sub_zero, zpow_natCast,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  rw [← pow_succ']

/-- `v₀ ⊗ e₀` is killed by `E`. -/
private theorem pairedAction_e_highest_tmul :
    pairedAction hq β (e q)
      (ψM (LadderModule.vec q (m + 1) 1 0) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) = 0 := by
  rw [pairedAction_e_tmul, pairedAction_e_single_zero, TensorProduct.tmul_zero, add_zero, ← hψM,
    LadderModule.e_smul_vec, LadderModule.vec_eq_zero_of_neg (by norm_num), smul_zero, map_zero,
    TensorProduct.zero_tmul]

/-- `v₀ ⊗ e₀` is killed by `F^(m+3)`. -/
private theorem pairedAction_f_pow_highest_tmul :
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
  · rw [map_mul, mul_apply_eq_comp, pairedAction_kInv_pow_single_zero, map_smul,
      pairedAction_f_pow_single_zero hq β hs2, smul_zero, TensorProduct.tmul_zero, smul_zero]

end Highest

/-- The kernel of a surjective contraction from `L_{m+1}⁺ ⊗ ℂ²` onto `L_m⁺ ⊗ ℂ` has dimension
`2(m + 2) - (m + 1) = m + 3`. -/
theorem finrank_ker_contraction {m : ℕ} (hm : quantumFactorial q m ≠ 0)
    (ψN : LadderModule q m 1 ≃ₗ[ℂ] N)
    (hψN : ∀ x w, ψN (x • w) = pairedAction hq β x (ψN w))
    (ψM : LadderModule q (m + 1) 1 ≃ₗ[ℂ] M) (j : Comodule.Hom ℂ (OqSL2 q) M (N ⊗[ℂ] (Fin 2 → ℂ)))
    {x₀ : M} (hx₀ : j x₀ = ψN (LadderModule.vec q m 1 0) ⊗ₜ[ℂ] Pi.single 0 1) :
    finrank ℂ (Comodule.Hom.ker (contraction q j)) = m + 3 := by
  let : Module.Finite ℂ M := Module.Finite.equiv ψM
  let : Module.Finite ℂ N := Module.Finite.equiv ψN
  have hdimM : finrank ℂ M = m + 2 := by rw [← ψM.finrank_eq, LadderModule.finrank_eq]
  have hdimN : finrank ℂ N = m + 1 := by rw [← ψN.finrank_eq, LadderModule.finrank_eq]
  rw [(Subcomodule.toSubmoduleEquiv _).finrank_eq, Comodule.Hom.ker_toSubmodule]
  have hrn := LinearMap.finrank_range_add_finrank_ker (contraction q j).toLinearMap
  rw [LinearMap.range_eq_top.mpr (contraction_surjective hq β hm ψN hψN j hx₀), finrank_top,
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
    rw [capMatrix_zero_zero q, TensorProduct.tmul_zero]
  have hsub (x : UqSl2 q) (w : K) :
      ((pairedAction hq β x w : K) : M ⊗[ℂ] (Fin 2 → ℂ)) = pairedAction hq β x (w : M ⊗[ℂ] _) := by
    rw [← Subcomodule.subtype_apply K, Comodule.Hom.map_pairedAction, Subcomodule.subtype_apply]
  have hx0 : ψM (LadderModule.vec q (m + 1) 1 0) ≠ 0 := by
    rw [ne_eq, LinearEquiv.map_eq_zero_iff, LadderModule.vec_eq_zero_iff]
    omega
  have hvne : v ≠ 0 := TauCeti.tmul_ne_zero hx0 (by simp)
  obtain ⟨ψ, hψ0, hψ⟩ := exists_ladderEquiv hq β (X := K) hgen (m + 2)
    (v := ⟨v, hvK⟩) (fun h => hvne (congrArg Subtype.val h))
    (Subtype.ext (by rw [hsub, pairedAction_k_highest_tmul hq β ψM hψM, SetLike.val_smul]))
    (Subtype.ext (by rw [hsub, pairedAction_e_highest_tmul hq β ψM hψM, ZeroMemClass.coe_zero]))
    (Subtype.ext (by rw [hsub, pairedAction_f_pow_highest_tmul hq β ψM hψM, ZeroMemClass.coe_zero]))
    (finrank_ker_contraction hq β (quantumFactorial_ne_zero hgen m) ψN hψN ψM j hj)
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
  /-- The identification with `L_m⁺`. -/
  equiv : LadderModule q m 1 ≃ₗ[ℂ] carrier
  /-- The identification intertwines the ladder action with the paired action. -/
  equiv_smul : ∀ x w, equiv (x • w) = pairedAction hq β x (equiv w)

attribute [instance] LadderComodule.instAddCommGroup LadderComodule.instModule
  LadderComodule.instComodule

/-- Every realization is finite, because its carrier is equivalent to a ladder module. -/
instance (R : LadderComodule q hq β m) : Module.Finite ℂ R.carrier :=
  Module.Finite.equiv R.equiv

variable (q) in
/-- Two consecutive realizations `L_m⁺` and `L_{m+1}⁺` with a comodule map
`L_{m+1}⁺ → L_m⁺ ⊗ ℂ²` matching the highest vectors. -/
private structure LadderComodulePair (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) (m : ℕ) where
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
private theorem exists_fundamentalLadderEquiv :
    ∃ ψ : LadderModule q 1 1 ≃ₗ[ℂ] (Fin 2 → ℂ),
      ψ (LadderModule.vec q 1 1 0) = Pi.single 0 1 ∧
        ∀ x w, ψ (x • w) = pairedAction hq β x (ψ w) :=
  exists_ladderEquiv hq β hgen 1 (by simp) (by rw [pairedAction_k_single_zero, pow_one])
    (pairedAction_e_single_zero hq β) (pairedAction_f_pow_single_zero hq β le_rfl)
    (Module.finrank_fin_fun ℂ)

private noncomputable def chosenFundamentalLadderEquiv :
    LadderModule q 1 1 ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  (exists_fundamentalLadderEquiv (hq := hq) (β := β) (hgen := hgen)).choose

private theorem chosenFundamentalLadderEquiv_vec_zero :
    chosenFundamentalLadderEquiv (hq := hq) (β := β) (hgen := hgen)
      (LadderModule.vec q 1 1 0) =
      Pi.single 0 1 :=
  (exists_fundamentalLadderEquiv (hq := hq) (β := β) (hgen := hgen)).choose_spec.1

include hgen in
private noncomputable def fundamentalLadderComodule : LadderComodule q hq β 1 :=
  { carrier := Fin 2 → ℂ
    equiv := chosenFundamentalLadderEquiv (hq := hq) (β := β) (hgen := hgen)
    equiv_smul :=
      (exists_fundamentalLadderEquiv (hq := hq) (β := β) (hgen := hgen)).choose_spec.2 }

private theorem fundamentalLadderComodule_equiv_vec_zero :
    (fundamentalLadderComodule (hq := hq) (β := β) (hgen := hgen)).equiv
      (LadderModule.vec q 1 1 0) = Pi.single 0 1 := by
  change chosenFundamentalLadderEquiv (hq := hq) (β := β) (hgen := hgen)
    (LadderModule.vec q 1 1 0) = Pi.single 0 1
  exact chosenFundamentalLadderEquiv_vec_zero (hq := hq) (β := β) (hgen := hgen)

include hgen in
private theorem exists_trivialLadderEquiv :
    ∃ ψ : LadderModule q 0 1 ≃ₗ[ℂ] ℂ,
      ψ (LadderModule.vec q 0 1 0) = 1 ∧
        ∀ x w, ψ (x • w) = pairedAction hq β x (ψ w) :=
  exists_ladderEquiv hq β (X := ℂ) hgen 0 one_ne_zero
    (by simp [pairedAction_trivial]) (by simp [pairedAction_trivial])
    (by simp [pairedAction_trivial]) (Module.finrank_self ℂ)

private noncomputable def chosenTrivialLadderEquiv : LadderModule q 0 1 ≃ₗ[ℂ] ℂ :=
  (exists_trivialLadderEquiv (hq := hq) (β := β) (hgen := hgen)).choose

private theorem chosenTrivialLadderEquiv_vec_zero :
    chosenTrivialLadderEquiv (hq := hq) (β := β) (hgen := hgen)
      (LadderModule.vec q 0 1 0) = 1 :=
  (exists_trivialLadderEquiv (hq := hq) (β := β) (hgen := hgen)).choose_spec.1

include hgen in
private noncomputable def trivialLadderComodule : LadderComodule q hq β 0 :=
  { carrier := ℂ
    equiv := chosenTrivialLadderEquiv (hq := hq) (β := β) (hgen := hgen)
    equiv_smul :=
      (exists_trivialLadderEquiv (hq := hq) (β := β) (hgen := hgen)).choose_spec.2 }

private theorem trivialLadderComodule_equiv_vec_zero :
    (show ℂ from (trivialLadderComodule (hq := hq) (β := β) (hgen := hgen)).equiv
      (LadderModule.vec q 0 1 0)) = 1 := by
  change chosenTrivialLadderEquiv (hq := hq) (β := β) (hgen := hgen)
    (LadderModule.vec q 0 1 0) = 1
  exact chosenTrivialLadderEquiv_vec_zero (hq := hq) (β := β) (hgen := hgen)

/-- The base pair is the trivial and fundamental comodules; its inclusion is the inverse
left unitor already supplied by the finite comodule category. -/
private noncomputable def baseLadderComodulePair : LadderComodulePair q hq β 0 where
  low := trivialLadderComodule (hq := hq) (β := β) (hgen := hgen)
  high := fundamentalLadderComodule (hq := hq) (β := β) (hgen := hgen)
  incl := by
    change Comodule.Hom ℂ (OqSL2 q) (Fin 2 → ℂ) (ℂ ⊗[ℂ] (Fin 2 → ℂ))
    exact (λ_ (FGComoduleCat.of (R := ℂ) (C := OqSL2 q) (Fin 2 → ℂ))).inv.hom
  incl_vec := by
    change (id (λ_ (FGComoduleCat.of (R := ℂ) (C := OqSL2 q) (Fin 2 → ℂ))).inv.hom)
        ((fundamentalLadderComodule (hq := hq) (β := β) (hgen := hgen)).equiv
          (LadderModule.vec q 1 1 0)) =
      (show ℂ from (trivialLadderComodule (hq := hq) (β := β) (hgen := hgen)).equiv
        (LadderModule.vec q 0 1 0)) ⊗ₜ[ℂ] Pi.single 0 1
    rw [fundamentalLadderComodule_equiv_vec_zero,
      trivialLadderComodule_equiv_vec_zero]
    change (show ℂ ⊗[ℂ] (Fin 2 → ℂ) from
      (λ_ (FGComoduleCat.of (R := ℂ) (C := OqSL2 q) (Fin 2 → ℂ))).inv
        (Pi.single 0 1 : Fin 2 → ℂ)) = (1 : ℂ) ⊗ₜ[ℂ] Pi.single 0 1
    exact FGComoduleCat.leftUnitor_inv_apply (R := ℂ) (C := OqSL2 q)
      (M := FGComoduleCat.of (R := ℂ) (C := OqSL2 q) (Fin 2 → ℂ))
      (Pi.single 0 1 : Fin 2 → ℂ)

/-- **The inductive step on pairs**: `(L_m⁺, L_{m+1}⁺) ↦ (L_{m+1}⁺, L_{m+2}⁺)`, with `L_{m+2}⁺` the
kernel of the contraction. -/
private noncomputable def LadderComodulePair.succ (P : LadderComodulePair q hq β m) :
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

/-- The pairs `(L_m⁺, L_{m+1}⁺)` built from the base pair by the inductive step. -/
private noncomputable def ladderComodulePair : (m : ℕ) → LadderComodulePair q hq β m
  | 0 => baseLadderComodulePair hq β hgen
  | m + 1 => (ladderComodulePair m).succ hq β hgen

include hgen in
/-- Every positive ladder module admits a finite comodule realization at a generic parameter. -/
theorem nonempty_ladderComodule (m : ℕ) : Nonempty (LadderComodule q hq β m) :=
  ⟨(ladderComodulePair hq β hgen m).low⟩

variable {hq β}

/-- The basis of a realization transported from the ladder basis. -/
noncomputable def LadderComodule.basis (R : LadderComodule q hq β m) :
    Module.Basis (Fin (m + 1)) ℂ R.carrier :=
  (LadderModule.basis q m 1).map R.equiv

/-- The transported basis agrees with the realization equivalence. -/
@[simp]
theorem LadderComodule.basis_apply (R : LadderComodule q hq β m) (i : Fin (m + 1)) :
    R.basis i = R.equiv (LadderModule.basis q m 1 i) := by simp [LadderComodule.basis]

/-- Coordinates in a realization are ladder coordinates after the inverse equivalence. -/
@[simp]
theorem LadderComodule.basis_repr (R : LadderComodule q hq β m) (v : R.carrier) :
    R.basis.repr v = (LadderModule.basis q m 1).repr (R.equiv.symm v) := by
  simp [LadderComodule.basis]

/-- **Hopf pairing values of the coefficient matrix.** For a realization of `L_m⁺`, the
coefficient matrix in the transported ladder basis pairs with `x` to the matrix of `x` on
`L_m⁺`. -/
theorem LadderComodule.hopfPairing_coefficientMatrix (R : LadderComodule q hq β m)
    (x : UqSl2 q) :
    (Comodule.coefficientMatrix (C := OqSL2 q) R.basis).map (hopfPairing hq β x) =
      LinearMap.toMatrix (LadderModule.basis q m 1) (LadderModule.basis q m 1)
        (LadderModule.rep q m 1 x) := by
  rw [← toMatrix_pairedAction]
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LadderComodule.basis_apply,
    LadderComodule.basis_repr, ← R.equiv_smul,
    LinearEquiv.symm_apply_apply, LadderModule.smul_def]

end Realization

end TauCeti.UqSl2
