/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Differential
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
public import TauCeti.Algebra.Lie.Filtration.Eigenvalue
import Mathlib.Algebra.DirectSum.Decomposition
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Differential
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.Order.SupIndep

/-!
# Adjoint weights of dynamic tangent spaces

For a cocharacter, the Lie algebra of its dynamic parabolic is the sum of the
nonnegative adjoint weight spaces, that of its dynamic unipotent subgroup is the
sum of the strictly positive weight spaces, and that of its dynamic Levi subgroup is the
zero adjoint weight space. The coefficient of infinitesimal conjugation extracts the
corresponding weight component.

Over an arbitrary, not necessarily flat, coefficient algebra `B` the Lie algebras of the dynamic
parabolic and unipotent subgroups are the scalar extensions of the corresponding steps of the weight
filtration of the adjoint representation
(`BialgHom.tangentScalarExtensionEquiv_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff`,
`BialgHom.tangentScalarExtensionEquiv_mem_lieSubalgebra_unipotentDefiningHopfIdeal_iff`). It
follows that the cotangent space of the dynamic unipotent subgroup is projective
(`BialgHom.projective_cotangentSpace_quotient_unipotentDefiningHopfIdeal`).

Consequently the dynamic parabolic has the full Lie algebra exactly when the cocharacter has no
negative adjoint weights (`BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_eq_top_iff`). The
dynamic Levi subgroup is the centralizer of the cocharacter
(`BialgHom.leviDefiningHopfIdeal_eq_centralizerHopfIdeal`), so it has the full Lie algebra exactly
when the cocharacter has no nontrivial adjoint weights
(`BialgHom.lieSubalgebra_centralizerHopfIdeal_eq_top_iff`). Dually, the dynamic unipotent subgroup
has zero Lie algebra exactly when the cocharacter has no positive adjoint weights
(`BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_eq_bot_iff`). The opposite
cocharacter has the opposite adjoint weights (`BialgHom.adjointWeightSpace_oppositeCocharacter`),
so the Lie algebras of the dynamic unipotent subgroup and the opposite dynamic parabolic are
complementary (`BialgHom.isCompl_lieSubalgebra_unipotent_parabolic_oppositeCocharacter`).

A homomorphism whose differential is injective detects membership in the Lie algebras of the
dynamic parabolic and unipotent subgroups
(`BialgHom.derivationComp_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff`,
`BialgHom.derivationComp_mem_lieSubalgebra_unipotentDefiningHopfIdeal_iff`).

These statements use the existing adjoint comodule and its internal weight decomposition.
They assume finite projectivity of the augmentation cotangent module, but impose no field,
characteristic, reducedness or smoothness assumption. Over a characteristic-zero domain `R`,
characters of `𝔾ₘ` are separated by the unit tangent vector
(`BialgHom.cocharacterWeightSpace_eq_eigenspace` in `MultiplicativeGroup.Differential`),
identifying each `m`-adjoint weight space on `Lie(G)` with the `(m : R)`-eigenspace of the
cocharacter's unit tangent differential (`BialgHom.adjointWeightSpace_cocharacter_eq_eigenspace`,
`BialgHom.lieSubalgebra_parabolicDefiningHopfIdeal_eq_iSup_eigenspace`,
`BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_eq_iSup_eigenspace`,
`BialgHom.lieSubalgebra_leviDefiningHopfIdeal_eq_eigenspace`), and the weight filtration of `𝔤` with
its filtration by the integer eigenvalues of this differential
(`BialgHom.weightFiltration_dual_cotangentSpace_eq_ofEigenspaceAd_layer`).

Over an arbitrary base ring each weight space still lies in the eigenspace
(`BialgHom.map_cotangentLinearEquiv_adjointWeightSpace_cocharacter_le`), and `Lie(G)` is the sum of
the eigenspaces for the integers (`BialgHom.iSup_eigenspace_ad_derivationComp_eq_top`).

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), §§10 and 13.
-/

public section

open LieAlgebra TauCeti TauCeti.Cocharacter WithConv
open scoped TensorProduct DirectSum LaurentPolynomial

namespace BialgHom

universe u

variable {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

attribute [local instance] Derivation.adjointComodule Classical.decEq

private theorem adDerivation_genericPoint_of_mem_adjointWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R) (m : ℤ)
    (x : Module.Dual R (Bialgebra.CotangentSpace R H))
    (hx : x ∈ Derivation.adjointWeightSpace
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)
      (Multiplicative.ofAdd m)) :
    Derivation.adDerivation (LaurentPolynomial R)
        (Derivation.pointInCounitAlgebra (LaurentPolynomial R) (genericPoint R l))
        (Derivation.mapValue (Algebra.ofId R (LaurentPolynomial R))
          (Derivation.cotangentLinearEquiv (B := R) x)) =
      (LaurentPolynomial.T m : LaurentPolynomial R) •
        Derivation.mapValue (Algebra.ofId R (LaurentPolynomial R))
          (Derivation.cotangentLinearEquiv (B := R) x) := by
  rw [l.adjointWeightSpace_eq_cocharacterWeightSpace] at hx
  have ha := l.endOfPoint_genericPoint_tmul_of_mem_cocharacterWeightSpace
    (1 : LaurentPolynomial R) hx
  rw [one_mul] at ha
  have hd := congrArg (Derivation.tangentScalarExtensionEquiv
    (R := R) (A := H) (B := LaurentPolynomial R)) ha
  rw [Derivation.tangentScalarExtensionEquiv_adjointComodule_endOfPoint
      (CommAlgCat.of R (LaurentPolynomial R)),
    Derivation.tangentScalarExtensionEquiv_tmul,
    Derivation.tangentScalarExtensionEquiv_tmul, one_smul] at hd
  exact hd

/-- On an adjoint weight vector of weight `m`, differentiation of the `n`th universal
conjugation coefficient is zero unless `n = m`, when it recovers the vector. -/
theorem cotangentLinearEquiv_coeff_conjugationAlgHom_of_mem_adjointWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R) {m : ℤ}
    {x : Module.Dual R (Bialgebra.CotangentSpace R H)}
    (hx : x ∈ Derivation.adjointWeightSpace
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)
      (Multiplicative.ofAdd m)) (h : H) (n : ℤ) :
    Derivation.cotangentLinearEquiv (B := R) x ((Cocharacter.conjugationAlgHom l h).coeff n) =
      if n = m then Derivation.cotangentLinearEquiv (B := R) x h else 0 := by
  have he := adDerivation_genericPoint_of_mem_adjointWeightSpace l m x hx
  have hc := congrArg (fun D : Derivation R H
      (Bialgebra.CounitAlgebra R H (LaurentPolynomial R)) =>
    (Bialgebra.CounitAlgebra.algEquivSelf R H (LaurentPolynomial R) (D h)).coeff n) he
  have hm : IsScalarTower.toAlgHom R R (LaurentPolynomial R) =
      Algebra.ofId R (LaurentPolynomial R) := by ext
  rw [← hm, Derivation.coeff_adDerivation_genericPoint] at hc
  rw [TauCeti.algEquivSelf_derivation_smul_apply, Derivation.mapValue_apply,
    Bialgebra.CounitAlgebra.algEquivSelf_map] at hc
  simp only [hm, Algebra.ofId_apply, ← LaurentPolynomial.C_eq_algebraMap,
    ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_mul_single_zero,
    LaurentPolynomial.T_apply] at hc
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H R).injective
  simpa only [eq_comm (a := m) (b := n), ite_mul, one_mul, zero_mul,
    apply_ite, map_zero] using hc

private theorem cotangentLinearEquiv_decompose_adjointWeightSpace_apply
    (l : H →ₐc[R] LaurentPolynomial R)
    (y : Module.Dual R (Bialgebra.CotangentSpace R H)) (n : ℤ) (h : H) :
    let : DecidableEq (Multiplicative ℤ) := Classical.decEq _
    let W := Derivation.adjointWeightSpace
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)
    let : DirectSum.Decomposition W :=
      (Derivation.isInternal_adjointWeightSpace _).chooseDecomposition
    Derivation.cotangentLinearEquiv (B := R) y
        ((Cocharacter.conjugationAlgHom l h).coeff n) =
      Derivation.cotangentLinearEquiv (B := R)
        (DirectSum.decompose W y (Multiplicative.ofAdd n) :
          Module.Dual R (Bialgebra.CotangentSpace R H)) h := by
  dsimp only
  classical
  let : DecidableEq (Multiplicative ℤ) := Classical.decEq _
  let π := (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l
  let W := Derivation.adjointWeightSpace π
  let : DirectSum.Decomposition W :=
    (Derivation.isInternal_adjointWeightSpace π).chooseDecomposition
  have hy : y ∈ ⨆ α, W α := by
    rw [(Derivation.isInternal_adjointWeightSpace π).submodule_iSup_eq_top]
    trivial
  induction hy using Submodule.iSup_induction' with
  | mem α y hy =>
    rw [cotangentLinearEquiv_coeff_conjugationAlgHom_of_mem_adjointWeightSpace
      l (m := α.toAdd) hy]
    by_cases hα : α = Multiplicative.ofAdd n
    · subst α
      rw [DirectSum.decompose_of_mem_same W hy]
      exact ite_eq_left rfl
    · rw [DirectSum.decompose_of_mem_ne W hy hα]
      simp only [map_zero, _root_.zero_apply, ite_eq_right_iff]
      intro hn
      exact (hα (congrArg Multiplicative.ofAdd hn.symm)).elim
  | zero =>
    simp only [map_zero, DirectSum.decompose_zero, DirectSum.zero_apply,
      Submodule.coe_zero, _root_.zero_apply]
  | add y z _ _ hy hz =>
    simpa only [map_add, _root_.add_apply, DirectSum.decompose_add,
      DirectSum.add_apply, Submodule.coe_add] using congrArg₂ (· + ·) hy hz

section ScalarExtension

variable {B : Type*} [CommRing B] [Algebra R B]

/-- Differentiating the `n`th universal conjugation coefficient along a `B`-valued tangent vector
extracts its component of weight `n`. -/
theorem tangentScalarExtensionEquiv_coeff_conjugationAlgHom (l : H →ₐc[R] LaurentPolynomial R)
    (x : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)) (h : H) (n : ℤ) :
    Derivation.tangentScalarExtensionEquiv x ((Cocharacter.conjugationAlgHom l h).coeff n) =
      Derivation.tangentScalarExtensionEquiv ((l.cocharacterWeightProj
        (Module.Dual R (Bialgebra.CotangentSpace R H)) n).baseChange B x) h := by
  induction x using TensorProduct.inductionOn_iSup (l.iSup_cocharacterWeightSpace_eq_top
    (Module.Dual R (Bialgebra.CotangentSpace R H))) with
  | zero => simp
  | add x y hx hy => simp only [map_add, _root_.add_apply, hx, hy]
  | tmul m c v hv =>
    have hc := cotangentLinearEquiv_coeff_conjugationAlgHom_of_mem_adjointWeightSpace l
      (l.adjointWeightSpace_eq_cocharacterWeightSpace m ▸ hv) h n
    apply (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
    simp only [LinearMap.baseChange_tmul, Derivation.tangentScalarExtensionEquiv_tmul,
      TauCeti.algEquivSelf_derivation_smul_apply, Derivation.mapValue_apply, hc]
    split_ifs with hnm
    · rw [hnm, l.cocharacterWeightProj_of_mem hv]
    · rw [l.cocharacterWeightProj_of_mem_of_ne hnm hv, map_zero, _root_.zero_apply]

/-- The `n`th conjugation coefficients of a `B`-valued tangent vector all vanish exactly when its
component of weight `n` does. -/
private theorem forall_tangentScalarExtensionEquiv_coeff_conjugationAlgHom_eq_zero_iff
    (l : H →ₐc[R] LaurentPolynomial R)
    {x : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)} {n : ℤ} :
    (∀ h, Derivation.tangentScalarExtensionEquiv x
        ((Cocharacter.conjugationAlgHom l h).coeff n) = 0) ↔
      (l.cocharacterWeightProj (Module.Dual R (Bialgebra.CotangentSpace R H)) n).baseChange B x =
        0 := by
  simp only [tangentScalarExtensionEquiv_coeff_conjugationAlgHom]
  refine ⟨fun h ↦ Derivation.tangentScalarExtensionEquiv.injective (Derivation.ext fun y ↦ ?_),
    fun h y ↦ by rw [h, map_zero, _root_.zero_apply]⟩
  rw [h y, map_zero, _root_.zero_apply]

/-- **The Lie algebra of the dynamic parabolic subgroup over any coefficient algebra** `B` is the
scalar extension to `B` of the filtration step of nonnegative weights of the adjoint
representation. No flatness of `B` is assumed. -/
theorem tangentScalarExtensionEquiv_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff
    (l : H →ₐc[R] LaurentPolynomial R)
    {x : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)} :
    Derivation.tangentScalarExtensionEquiv x ∈
        (parabolicDefiningHopfIdeal l).lieSubalgebra (B := B) ↔
      x ∈ (l.weightFiltration (Module.Dual R (Bialgebra.CotangentSpace R H)) 0).baseChange B := by
  rw [mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff, mem_baseChange_weightFiltration_iff,
    forall_comm]
  simp only [forall_comm (α := H),
    forall_tangentScalarExtensionEquiv_coeff_conjugationAlgHom_eq_zero_iff]

/-- **The Lie algebra of the dynamic unipotent subgroup over any coefficient algebra** `B` is the
scalar extension to `B` of the filtration step of positive weights of the adjoint representation.
No flatness of `B` is assumed. -/
theorem tangentScalarExtensionEquiv_mem_lieSubalgebra_unipotentDefiningHopfIdeal_iff
    (l : H →ₐc[R] LaurentPolynomial R)
    {x : B ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H)} :
    Derivation.tangentScalarExtensionEquiv x ∈
        l.unipotentDefiningHopfIdeal.lieSubalgebra (B := B) ↔
      x ∈ (l.weightFiltration (Module.Dual R (Bialgebra.CotangentSpace R H)) 1).baseChange B := by
  have hlt (n : ℤ) : n < 1 ↔ n ≤ 0 := Int.lt_add_one_iff (b := 0)
  rw [mem_lieSubalgebra_unipotentDefiningHopfIdeal_iff, mem_baseChange_weightFiltration_iff,
    forall_comm]
  simp only [forall_comm (α := H), hlt,
    forall_tangentScalarExtensionEquiv_coeff_conjugationAlgHom_eq_zero_iff]

/-- **The cotangent space of the dynamic unipotent subgroup is projective**, because the formation
of its Lie algebra commutes with every extension of scalars. No smoothness is assumed. -/
instance projective_cotangentSpace_quotient_unipotentDefiningHopfIdeal
    (l : H →ₐc[R] LaurentPolynomial R) :
    Module.Projective R
      (Bialgebra.CotangentSpace R (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)) :=
  HopfIdeal.projective_cotangentSpace_quotient_of_forall_mem_iff _ _ fun _ _ _ _ ↦
    l.tangentScalarExtensionEquiv_mem_lieSubalgebra_unipotentDefiningHopfIdeal_iff

/-- A homomorphism with injective differential detects the vanishing of a weight component of a
tangent vector. -/
private theorem forall_derivationComp_coeff_conjugationAlgHom_eq_zero_iff {H' : Type*}
    [CommRing H'] [HopfAlgebra R H'] {φ : H' →ₐc[R] H}
    (hφ : Function.Injective (derivationComp (B := B) φ))
    (l : H →ₐc[R] LaurentPolynomial R) {A : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    {n : ℤ} :
    (∀ h, derivationComp (B := B) φ A ((conjugationAlgHom (l.comp φ) h).coeff n) = 0) ↔
      ∀ h, A ((conjugationAlgHom l h).coeff n) = 0 := by
  have hA (k : H') : Bialgebra.CounitAlgebra.algEquivSelf R H' B
      (derivationComp (B := B) φ A ((conjugationAlgHom (l.comp φ) k).coeff n)) =
        Bialgebra.CounitAlgebra.algEquivSelf R H B
          (A ((conjugationAlgHom l (φ k)).coeff n)) := by
    rw [algEquivSelf_derivationComp_apply, φ.coeff_conjugationAlgHom_map, BialgHom.coe_toAlgHom]
  refine ⟨fun h ↦ ?_, fun h k ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Derivation.tangentScalarExtensionEquiv.surjective A
    -- The component `y` of weight `n` is a tangent vector killed by the differential.
    let y := (l.cocharacterWeightProj
      (Module.Dual R (Bialgebra.CotangentSpace R H)) n).baseChange B x
    have hy : Derivation.tangentScalarExtensionEquiv (A := H) y = 0 := by
      refine hφ (Derivation.ext fun k ↦ ?_)
      apply (Bialgebra.CounitAlgebra.algEquivSelf R H' B).injective
      rw [map_zero (derivationComp (B := B) φ), _root_.zero_apply, ← h k, hA,
        algEquivSelf_derivationComp_apply, tangentScalarExtensionEquiv_coeff_conjugationAlgHom,
        BialgHom.coe_toAlgHom]
    intro k
    rw [tangentScalarExtensionEquiv_coeff_conjugationAlgHom, hy, _root_.zero_apply]
  · apply (Bialgebra.CounitAlgebra.algEquivSelf R H' B).injective
    rw [hA, h, map_zero, map_zero]

/-- **A homomorphism with injective differential detects the Lie algebra of a dynamic parabolic**:
let `l` be a cocharacter of `Spec H`, and let `φ : H' →ₐc[R] H` represent a homomorphism
`Spec H → Spec H'` whose differential is injective on `B`-valued tangent vectors. Then `A` lies in
the Lie algebra of the dynamic parabolic of `l` exactly when its image lies in that of the dynamic
parabolic of the image of `l`. -/
theorem derivationComp_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff {H' : Type*}
    [CommRing H'] [HopfAlgebra R H'] {φ : H' →ₐc[R] H}
    (hφ : Function.Injective (derivationComp (B := B) φ))
    (l : H →ₐc[R] LaurentPolynomial R) {A : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    derivationComp (B := B) φ A ∈
        (parabolicDefiningHopfIdeal (l.comp φ)).lieSubalgebra (B := B) ↔
      A ∈ (parabolicDefiningHopfIdeal l).lieSubalgebra (B := B) := by
  rw [mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff,
    mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff]
  have hiff (n : ℤ) :=
    forall_derivationComp_coeff_conjugationAlgHom_eq_zero_iff hφ l (A := A) (n := n)
  exact ⟨fun h k n hn ↦ (hiff n).mp (fun k ↦ h k n hn) k,
    fun h k n hn ↦ (hiff n).mpr (fun k ↦ h k n hn) k⟩

/-- A homomorphism with injective differential detects the Lie algebra of the dynamic unipotent
subgroup of a cocharacter. -/
theorem derivationComp_mem_lieSubalgebra_unipotentDefiningHopfIdeal_iff {H' : Type*}
    [CommRing H'] [HopfAlgebra R H'] {φ : H' →ₐc[R] H}
    (hφ : Function.Injective (derivationComp (B := B) φ))
    (l : H →ₐc[R] LaurentPolynomial R) {A : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    derivationComp (B := B) φ A ∈
        (l.comp φ).unipotentDefiningHopfIdeal.lieSubalgebra (B := B) ↔
      A ∈ l.unipotentDefiningHopfIdeal.lieSubalgebra (B := B) := by
  rw [mem_lieSubalgebra_unipotentDefiningHopfIdeal_iff,
    mem_lieSubalgebra_unipotentDefiningHopfIdeal_iff]
  have hiff (n : ℤ) :=
    forall_derivationComp_coeff_conjugationAlgHom_eq_zero_iff hφ l (A := A) (n := n)
  exact ⟨fun h k n hn ↦ (hiff n).mp (fun k ↦ h k n hn) k,
    fun h k n hn ↦ (hiff n).mpr (fun k ↦ h k n hn) k⟩

end ScalarExtension

/-- The sum of a set of adjoint weight spaces is characterized by vanishing of the
infinitesimal conjugation coefficients at all weights outside that set. -/
theorem mem_iSup_adjointWeightSpace_iff_coeff_conjugationAlgHom
    (l : H →ₐc[R] LaurentPolynomial R) (s : Set ℤ)
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    x ∈ (⨆ n ∈ s, Derivation.adjointWeightSpace
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)
      (Multiplicative.ofAdd n)) ↔
      ∀ h : H, ∀ n : ℤ, n ∉ s →
        Derivation.cotangentLinearEquiv (B := R) x
          ((Cocharacter.conjugationAlgHom l h).coeff n) = 0 := by
  classical
  let : DecidableEq (Multiplicative ℤ) := Classical.decEq _
  let π := (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l
  let W := Derivation.adjointWeightSpace π
  let : DirectSum.Decomposition W :=
    (Derivation.isInternal_adjointWeightSpace π).chooseDecomposition
  constructor
  · intro hx h n hn
    induction hx using Submodule.iSup_induction' with
    | mem m y hy =>
      induction hy using Submodule.iSup_induction' with
      | mem hm y hy =>
        rw [cotangentLinearEquiv_coeff_conjugationAlgHom_of_mem_adjointWeightSpace l hy]
        simp only [ite_eq_right_iff]
        intro hnm
        subst m
        exact (hn hm).elim
      | zero => simp
      | add y z _ _ hy hz =>
          simpa only [map_add, _root_.add_apply, add_zero] using congrArg₂ (· + ·) hy hz
    | zero => simp
    | add y z _ _ hy hz =>
        simpa only [map_add, _root_.add_apply, add_zero] using congrArg₂ (· + ·) hy hz
  · intro hx
    have hzero (n : ℤ) (hn : n ∉ s) :
        (DirectSum.decompose W x (Multiplicative.ofAdd n) :
          Module.Dual R (Bialgebra.CotangentSpace R H)) = 0 := by
      apply (Derivation.cotangentLinearEquiv (B := R)).injective
      ext h
      rw [← cotangentLinearEquiv_decompose_adjointWeightSpace_apply l,
        hx h n hn, map_zero, _root_.zero_apply]
    rw [← DirectSum.sum_support_decompose W x]
    apply Submodule.sum_mem
    intro α _
    by_cases hα : α.toAdd ∈ s
    · exact Submodule.mem_iSup_of_mem α.toAdd
        (Submodule.mem_iSup_of_mem hα (DirectSum.decompose W x α).property)
    · exact (hzero α.toAdd hα) ▸ Submodule.zero_mem _

/-- The tangent Lie algebra of the dynamic parabolic is the sum of the nonnegative
adjoint weight spaces, transported from the cotangent-dual model of the ambient Lie algebra. -/
theorem lieSubalgebra_parabolicDefiningHopfIdeal_toSubmodule
    (l : H →ₐc[R] LaurentPolynomial R) :
    ((parabolicDefiningHopfIdeal l).lieSubalgebra (B := R)).toSubmodule =
      (⨆ n : ℤ, ⨆ (_ : 0 ≤ n), Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)
        (Multiplicative.ofAdd n)).map
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap := by
  ext d
  obtain ⟨x, rfl⟩ := (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).surjective d
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    LieSubalgebra.mem_toSubmodule, mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff]
  simpa only [Set.mem_Ici, not_le] using
    (mem_iSup_adjointWeightSpace_iff_coeff_conjugationAlgHom l (Set.Ici 0) x).symm

/-- The tangent Lie algebra of the dynamic unipotent subgroup is the sum of the strictly
positive adjoint weight spaces, transported from the cotangent-dual model. -/
theorem lieSubalgebra_unipotentDefiningHopfIdeal_toSubmodule
    (l : H →ₐc[R] LaurentPolynomial R) :
    (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R)).toSubmodule =
      (⨆ n : ℤ, ⨆ (_ : 0 < n), Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)
        (Multiplicative.ofAdd n)).map
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap := by
  ext d
  obtain ⟨x, rfl⟩ := (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).surjective d
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    LieSubalgebra.mem_toSubmodule, mem_lieSubalgebra_unipotentDefiningHopfIdeal_iff]
  simpa only [Set.mem_Ioi, not_lt] using
    (mem_iSup_adjointWeightSpace_iff_coeff_conjugationAlgHom l (Set.Ioi 0) x).symm

/-- The tangent Lie algebra of the dynamic Levi subgroup is the zero adjoint weight space,
transported from the cotangent-dual model of the ambient Lie algebra. -/
theorem lieSubalgebra_leviDefiningHopfIdeal_toSubmodule
    (l : H →ₐc[R] LaurentPolynomial R) :
    ((leviDefiningHopfIdeal l).lieSubalgebra (B := R)).toSubmodule =
      (Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)
        (Multiplicative.ofAdd (0 : ℤ))).map
        (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).toLinearMap := by
  ext d
  obtain ⟨x, rfl⟩ := (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).surjective d
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LieSubalgebra.mem_toSubmodule,
    leviDefiningHopfIdeal_def, HopfIdeal.mem_lieSubalgebra_sup_iff,
    mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff,
    mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff]
  have hsing := mem_iSup_adjointWeightSpace_iff_coeff_conjugationAlgHom l {0} x
  rw [iSup_singleton] at hsing
  rw [hsing]
  constructor
  · rintro ⟨h₁, h₂⟩ h n hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact h₁ h n hlt
    · simpa only [coeff_conjugationAlgHom_oppositeCocharacter, neg_neg] using
        h₂ h (-n) (neg_neg_of_pos hgt)
  · intro h
    refine ⟨fun a n hn ↦ h a n hn.ne, fun a n hn ↦ ?_⟩
    rw [coeff_conjugationAlgHom_oppositeCocharacter]
    exact h a (-n) (neg_pos.mpr hn).ne'

/-- **The dynamic parabolic has the full Lie algebra exactly when the cocharacter has no negative
adjoint weights.** -/
theorem lieSubalgebra_parabolicDefiningHopfIdeal_eq_top_iff (l : H →ₐc[R] LaurentPolynomial R) :
    (parabolicDefiningHopfIdeal l).lieSubalgebra (B := R) = ⊤ ↔
      ∀ n : ℤ, n < 0 → Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)
        (Multiplicative.ofAdd n) = ⊥ := by
  set π := (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l
  -- Index the nonnegative weight spaces by the characters of `𝔾ₘ` instead of the integers.
  have hsup : (⨆ n : ℤ, ⨆ (_ : 0 ≤ n), Derivation.adjointWeightSpace π
      (Multiplicative.ofAdd n)) =
      ⨆ (α : Multiplicative ℤ) (_ : 0 ≤ α.toAdd), Derivation.adjointWeightSpace π α :=
    le_antisymm (iSup₂_le fun n hn ↦ le_iSup₂_of_le (Multiplicative.ofAdd n) hn le_rfl)
      (iSup₂_le fun α hα ↦ le_iSup₂_of_le α.toAdd hα le_rfl)
  rw [← LieSubalgebra.toSubmodule_inj, lieSubalgebra_parabolicDefiningHopfIdeal_toSubmodule,
    LieSubalgebra.top_toSubmodule, Submodule.map_eq_top_iff, hsup,
    Derivation.iSup_adjointWeightSpace_eq_top_iff]
  exact ⟨fun h n hn ↦ h (Multiplicative.ofAdd n) (not_le.mpr hn),
    fun h α hα ↦ h α.toAdd (not_le.mp hα)⟩

/-- **The dynamic unipotent subgroup has zero Lie algebra exactly when the cocharacter has no
positive adjoint weights.** -/
theorem lieSubalgebra_unipotentDefiningHopfIdeal_eq_bot_iff (l : H →ₐc[R] LaurentPolynomial R) :
    l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R) = ⊥ ↔
      ∀ n : ℤ, 0 < n → Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)
        (Multiplicative.ofAdd n) = ⊥ := by
  rw [← LieSubalgebra.toSubmodule_eq_bot, lieSubalgebra_unipotentDefiningHopfIdeal_toSubmodule,
    Submodule.map_eq_bot_iff, iSup₂_eq_bot]

/-- **The opposite cocharacter has the opposite adjoint weights.** -/
@[simp]
theorem adjointWeightSpace_oppositeCocharacter (l : H →ₐc[R] LaurentPolynomial R) (n : ℤ) :
    Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp
          l.oppositeCocharacter) (Multiplicative.ofAdd n) =
      Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)
        (Multiplicative.ofAdd (-n)) := by
  rw [oppositeCocharacter_eq_comp_domCongrBialgEquiv_neg, ← BialgHom.comp_assoc,
    AddMonoidAlgebra.toMultiplicativeBialgEquiv_comp_domCongrBialgEquiv, BialgHom.comp_assoc,
    ← Derivation.adjointWeightSpace_domCongr (AddEquiv.toMultiplicative (AddEquiv.neg ℤ)) _
      (Multiplicative.ofAdd (-n))]
  simp only [AddEquiv.toMultiplicative_apply_apply, toAdd_ofAdd, AddEquiv.neg_apply, neg_neg]

/-- The Lie algebras of the dynamic unipotent subgroup and the opposite dynamic parabolic
are complementary submodules of the ambient Lie algebra. -/
theorem isCompl_lieSubalgebra_unipotent_parabolic_oppositeCocharacter
    (l : H →ₐc[R] LaurentPolynomial R) :
    IsCompl (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R)).toSubmodule
      ((parabolicDefiningHopfIdeal l.oppositeCocharacter).lieSubalgebra (B := R)).toSubmodule := by
  rw [lieSubalgebra_unipotentDefiningHopfIdeal_toSubmodule,
    lieSubalgebra_parabolicDefiningHopfIdeal_toSubmodule]
  apply Submodule.isCompl_map
  simp only [adjointWeightSpace_oppositeCocharacter]
  -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
  let : DecidableEq (Multiplicative ℤ) := Classical.decEq _
  have hW := Derivation.isInternal_adjointWeightSpace
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)
  -- Index the positive weights by `ℤ` and the nonpositive ones by their negatives.
  convert hW.submodule_iSupIndep.isCompl_biSup_biSup_compl hW.submodule_iSup_eq_top
    {α : Multiplicative ℤ | 0 < α.toAdd} using 1
  · exact Multiplicative.ofAdd.iSup_congr fun n ↦ rfl
  · exact ((Equiv.neg ℤ).trans Multiplicative.ofAdd).iSup_congr fun n ↦ by simp

/-- Over a characteristic-zero domain `R`, the `m`-adjoint weight space of a cocharacter
`l : H →ₐc[R] R[T;T⁻¹]` coincides with the `(m : R)`-eigenspace of `ad` of its unit tangent
differential in the cotangent-dual Lie algebra. -/
theorem adjointWeightSpace_cocharacter_eq_eigenspace [IsDomain R] [CharZero R]
    (l : H →ₐc[R] LaurentPolynomial R) (m : ℤ) :
    Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)
        (Multiplicative.ofAdd m) =
      Module.End.eigenspace (ad R (Module.Dual R (Bialgebra.CotangentSpace R H))
        ((Derivation.cotangentDualLieEquiv (R := R) (H := H)).symm (derivationComp (B := R) l
          ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1)))) (m : R) := by
  rw [l.adjointWeightSpace_eq_cocharacterWeightSpace,
    l.cocharacterWeightSpace_eq_eigenspace (Module.Dual R (Bialgebra.CotangentSpace R H)) m]
  exact congrArg (Module.End.eigenspace · (m : R))
    (LinearMap.ext fun x ↦ Derivation.differential_adjointComodule _ x)

/-- **The weight filtration of the adjoint representation as an eigenvalue filtration.** For a
cocharacter `l`, step `n` of the weight filtration of `𝔤` is layer `n` of the filtration by the
integer eigenvalues of `ad h`, where `h` is the unit tangent differential of `l`. -/
theorem weightFiltration_dual_cotangentSpace_eq_ofEigenspaceAd_layer [IsDomain R] [CharZero R]
    (l : H →ₐc[R] LaurentPolynomial R) (n : ℤ) :
    l.weightFiltration (Module.Dual R (Bialgebra.CotangentSpace R H)) n =
      (LieFiltration.ofEigenspaceAd R ((Derivation.cotangentDualLieEquiv (R := R) (H := H)).symm
        (derivationComp (B := R) l
          ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1)))).layer n := by
  simp only [weightFiltration_def, LieFiltration.ofEigenspaceAd_layer,
    ← l.adjointWeightSpace_cocharacter_eq_eigenspace,
    l.adjointWeightSpace_eq_cocharacterWeightSpace, ge_iff_le]

/-- Across `Derivation.cotangentLinearEquiv`, the `n`-adjoint weight space of a cocharacter lies in
the `(n : R)`-eigenspace of `ad` of its unit tangent differential. The base ring `R` is arbitrary.
Over a domain of characteristic zero the two are equal, see
`BialgHom.map_cotangentLinearEquiv_adjointWeightSpace_cocharacter`. -/
theorem map_cotangentLinearEquiv_adjointWeightSpace_cocharacter_le
    (l : H →ₐc[R] LaurentPolynomial R) (n : ℤ) :
    Submodule.map (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R) : _ →ₗ[R] _)
        (Derivation.adjointWeightSpace
          ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)
          (Multiplicative.ofAdd n)) ≤
      Module.End.eigenspace (ad R (Derivation R H (Bialgebra.CounitAlgebra R H R))
        (derivationComp (B := R) l
          ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1))) (n : R) := by
  refine Submodule.map_le_iff_le_comap.mpr fun x hx ↦ ?_
  let π := (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l
  -- The cocharacter `l` of `G` is that of the identity character of `𝔾ₘ`.
  have hl : π.cocharacter (.id _) = l := by
    have h := toMultiplicativeBialgEquiv_comp_cocharacter π (.id _)
    rw [MonoidAlgebra.mapDomainBialgHom_id, BialgHom.id_comp] at h
    exact BialgHom.ext fun a ↦ EquivLike.injective
      (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ) (DFunLike.congr_fun h a)
  have h := Derivation.lie_derivationComp_cotangentLinearEquiv_of_mem_adjointWeightSpace
    (derivationComp (B := R) ((BialgHom.id R (MonoidAlgebra R (Multiplicative ℤ))).cocharacter
      (.id _)) ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1)) hx
  rw [algEquivSelf_derivationComp_cocharacter _ _ _ (BialgHom.id_apply ..), ← LinearMap.comp_apply,
    ← derivationComp_comp, cocharacter_id_comp, hl, DiagonalizableGroup.pairing_def,
    MonoidHom.id_apply, toAdd_ofAdd, zsmul_one] at h
  exact Module.End.mem_eigenspace_iff.mpr h

/-- Transporting the `n`-adjoint weight space of `l : H →ₐc[R] R[T;T⁻¹]` across
`Derivation.cotangentLinearEquiv` yields the `(n : R)`-eigenspace of `ad` of its unit tangent
differential on `Der_R(H, R)`. -/
theorem map_cotangentLinearEquiv_adjointWeightSpace_cocharacter [IsDomain R] [CharZero R]
    (l : H →ₐc[R] LaurentPolynomial R) (n : ℤ) :
    Submodule.map (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R) : _ →ₗ[R] _)
        (Derivation.adjointWeightSpace
          ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)
          (Multiplicative.ofAdd n)) =
      Module.End.eigenspace (ad R (Derivation R H (Bialgebra.CounitAlgebra R H R))
        (derivationComp (B := R) l
          ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1))) (n : R) := by
  rw [l.adjointWeightSpace_cocharacter_eq_eigenspace]; ext d
  obtain ⟨x, rfl⟩ := (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).surjective d
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, ad_apply, ad_apply]
  simp only [← (Derivation.cotangentDualLieEquiv (R := R) (H := H)).injective.eq_iff,
    LieEquiv.coe_toLieHom, LieEquiv.map_lie, LieEquiv.apply_symm_apply,
    Derivation.cotangentDualLieEquiv_apply]
  rw [map_smul]
  exact Iff.rfl

/-- The Lie algebra is the sum of the `(n : R)`-eigenspaces of `ad` of the unit tangent differential
of a cocharacter, for all integers `n`. The base ring `R` is arbitrary. -/
theorem iSup_eigenspace_ad_derivationComp_eq_top (l : H →ₐc[R] LaurentPolynomial R) :
    ⨆ n : ℤ, Module.End.eigenspace (ad R (Derivation R H (Bialgebra.CounitAlgebra R H R))
      (derivationComp (B := R) l
        ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1))) (n : R) = ⊤ := by
  -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
  let : DecidableEq (Multiplicative ℤ) := Classical.decEq _
  rw [eq_top_iff, ← (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R)).range,
    LinearMap.range_eq_map, ← (Derivation.isInternal_adjointWeightSpace
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp
        l)).submodule_iSup_eq_top, Submodule.map_iSup]
  exact iSup_le fun α ↦ (l.map_cotangentLinearEquiv_adjointWeightSpace_cocharacter_le
    α.toAdd).trans (le_iSup_of_le α.toAdd le_rfl)

/-- Over a characteristic-zero domain `R`, the underlying submodule of `Lie(P_G(l))` is the
supremum of the `(n : R)`-eigenspaces of `ad` of its unit tangent differential for `0 ≤ n`. -/
theorem lieSubalgebra_parabolicDefiningHopfIdeal_eq_iSup_eigenspace [IsDomain R] [CharZero R]
    (l : H →ₐc[R] LaurentPolynomial R) :
    ((parabolicDefiningHopfIdeal l).lieSubalgebra (B := R)).toSubmodule =
      ⨆ (n : ℤ) (_ : 0 ≤ n), Module.End.eigenspace
        (ad R (Derivation R H (Bialgebra.CounitAlgebra R H R)) (derivationComp (B := R) l
          ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1))) (n : R) := by
  rw [l.lieSubalgebra_parabolicDefiningHopfIdeal_toSubmodule]
  simp_rw [Submodule.map_iSup, l.map_cotangentLinearEquiv_adjointWeightSpace_cocharacter]

/-- Over a characteristic-zero domain `R`, the underlying submodule of `Lie(U_G(l))` is the
supremum of the `(n : R)`-eigenspaces of `ad` of its unit tangent differential for `0 < n`. -/
theorem lieSubalgebra_unipotentDefiningHopfIdeal_eq_iSup_eigenspace [IsDomain R] [CharZero R]
    (l : H →ₐc[R] LaurentPolynomial R) :
    (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := R)).toSubmodule =
      ⨆ (n : ℤ) (_ : 0 < n), Module.End.eigenspace
        (ad R (Derivation R H (Bialgebra.CounitAlgebra R H R)) (derivationComp (B := R) l
          ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1))) (n : R) := by
  rw [l.lieSubalgebra_unipotentDefiningHopfIdeal_toSubmodule]
  simp_rw [Submodule.map_iSup, l.map_cotangentLinearEquiv_adjointWeightSpace_cocharacter]

/-- Over a characteristic-zero domain `R`, the underlying submodule of `Lie(Z_G(l))` is the
zero eigenspace of `ad` of its unit tangent differential. -/
theorem lieSubalgebra_leviDefiningHopfIdeal_eq_eigenspace [IsDomain R] [CharZero R]
    (l : H →ₐc[R] LaurentPolynomial R) :
    ((leviDefiningHopfIdeal l).lieSubalgebra (B := R)).toSubmodule =
      Module.End.eigenspace
        (ad R (Derivation R H (Bialgebra.CounitAlgebra R H R)) (derivationComp (B := R) l
          ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := R)).symm 1))) 0 := by
  rw [l.lieSubalgebra_leviDefiningHopfIdeal_toSubmodule]
  simpa only [Int.cast_zero] using l.map_cotangentLinearEquiv_adjointWeightSpace_cocharacter 0

end BialgHom
