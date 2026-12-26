/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.HopfAlgebra.Form
public import TauCeti.RingTheory.TensorProduct.BaseChange.TensorPower
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.RingTheory.Flat.TorsionFree

/-!
# Base change of a form of a Hopf algebra

Let `H` be a Hopf algebra over `K`, let `K` be an `R`-algebra, and let `A` be an `R`-subalgebra of
`H` stable under the Hopf operations (`Subalgebra.IsStableUnderHopfOps`). The comultiplication of
`H` maps `A` into the image of `A ⊗[R] A` in `H ⊗[K] H`. When `K` is a localization of the domain
`R` and `A` is flat over `R`, this image is `A ⊗[R] A`, and `A` is a Hopf algebra over `R`. This
file constructs the Hopf algebra `S ⊗[R] A` over a commutative `R`-algebra `S` without assuming that
`A` is flat or that `K` is a localization of `R`. It suffices that
the kernel of `A ⊗[R] A ⊗[R] A → H ⊗[K] H ⊗[K] H` vanishes after base change to `S`
(`Subalgebra.IsTensorSeparated`). Then the comultiplication of `1 ⊗ a` is the image of any lift of
the comultiplication of `a` to `A ⊗[R] A` (`baseChangeComul_one_tmul`), so the structure involves
no choice.

The condition passes to every `S`-algebra. When `K` is a localization of `R` and `A` spans `H` over
`K`, that kernel is torsion, so the condition holds as soon as `S ⊗[R] A` is flat over `S` and the
denominators of `K` are nonzerodivisors in `S`. If `S` is a localization of the domain `R` which is
a Dedekind domain, flatness is automatic for torsion-free `H`
(`Subalgebra.IsTensorSeparated.of_isDedekindDomain`). So `S' ⊗[R] A` is a Hopf algebra for
every algebra `S'` over a Dedekind localization of `R`, although `A` need not be flat over `R`.

## Main definitions

* `Subalgebra.IsTensorSeparated K A S`: the kernel of the tensor cube of `A` over that of `H`
  vanishes in `S ⊗[R] (A ⊗[R] (A ⊗[R] A))`.
* `Subalgebra.IsStableUnderHopfOps.baseChangeHopfAlgebra`: the Hopf algebra `S ⊗[R] A` over `S`.
* `Subalgebra.IsStableUnderHopfOps.baseChangeCancelBialgEquiv`: for an `S`-algebra `S'`, the
  isomorphism of bialgebras `S' ⊗[S] (S ⊗[R] A) ≃ S' ⊗[R] A`.

## Main results

* `Subalgebra.IsTensorSeparated.of_isScalarTower`, `Subalgebra.IsTensorSeparated.of_flat`,
  `Subalgebra.IsTensorSeparated.of_isDedekindDomain`: the criteria.
* `comul_baseChangeBialgebra`, `counit_baseChangeBialgebra`, `antipode_baseChangeHopfAlgebra` in
  the namespace `Subalgebra.IsStableUnderHopfOps`: the structure maps of `S ⊗[R] A`.
-/

public section

open scoped TensorProduct

namespace Subalgebra

variable {R K H : Type*} [CommRing R] [CommRing K] [Algebra R K] [Ring H]

section Defs

variable [Algebra K H] [Algebra R H] [IsScalarTower R K H]

variable (K) in
/-- The kernel of `A ⊗[R] (A ⊗[R] A) → H ⊗[K] (H ⊗[K] H)` vanishes after base change to `S`. This is
what the Hopf operations of `H` need in order to descend to `S ⊗[R] A`. -/
class IsTensorSeparated (A : Subalgebra R H) (S : Type*) [CommRing S] [Algebra R S] : Prop where
  /-- An element of the kernel of `tensorCubeMap` has zero image in the base change. -/
  one_tmul_eq_zero (t : A ⊗[R] (A ⊗[R] A)) : tensorCubeMap K A t = 0 → (1 : S) ⊗ₜ[R] t = 0

variable {A : Subalgebra R H} {S : Type*} [CommRing S] [Algebra R S]

/-- Elements of the tensor cube of `A` with the same image over `H` agree after base change. -/
theorem baseChangeCube_eq_of_tensorCubeMap_eq
    [IsTensorSeparated K A S] {t u : A ⊗[R] (A ⊗[R] A)}
    (h : tensorCubeMap K A t = tensorCubeMap K A u) :
    TensorProduct.baseChangeCube R S A t =
      TensorProduct.baseChangeCube R S A u := by
  have := IsTensorSeparated.one_tmul_eq_zero (K := K) (S := S) (t - u)
    (by rw [map_sub, h, sub_self])
  rw [TensorProduct.tmul_sub, sub_eq_zero] at this
  exact TensorProduct.baseChangeCube_eq_of_one_tmul_eq R this

/-- Elements of the tensor square of `A` with the same image over `H` have the same image in the
base change. -/
theorem one_tmul_eq_of_tensorSquareMap_eq [IsTensorSeparated K A S]
    {t u : A ⊗[R] A} (h : tensorSquareMap K A t = tensorSquareMap K A u) :
    (1 : S) ⊗ₜ[R] t = 1 ⊗ₜ u := by
  have h1 := IsTensorSeparated.one_tmul_eq_zero (K := K) (S := S) ((1 : A) ⊗ₜ[R] (t - u))
    (by rw [tensorCubeMap_tmul, map_sub, h, sub_self, TensorProduct.tmul_zero])
  -- Multiplying the first two factors is a retraction of `x ↦ 1 ⊗ x`.
  let m : A ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] A :=
    (LinearMap.mul' R A).rTensor A ∘ₗ (TensorProduct.assoc R A A A).symm.toLinearMap
  have hm (x : A ⊗[R] A) : m (1 ⊗ₜ x) = x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul a b => simp [m]
  have h3 : (1 : S) ⊗ₜ[R] (t - u) = 0 := by simpa [hm] using congrArg (m.lTensor S) h1
  rwa [TensorProduct.tmul_sub, sub_eq_zero] at h3

/-- Elements of the tensor square of `A` with the same image over `H` agree after base change. -/
theorem baseChangeSquare_eq_of_tensorSquareMap_eq [IsTensorSeparated K A S] {t u : A ⊗[R] A}
    (h : tensorSquareMap K A t = tensorSquareMap K A u) :
    Algebra.TensorProduct.baseChangeSquare R S A t =
      Algebra.TensorProduct.baseChangeSquare R S A u := by
  rw [Algebra.TensorProduct.baseChangeSquare_eq_distribBaseChange,
    Algebra.TensorProduct.baseChangeSquare_eq_distribBaseChange,
    one_tmul_eq_of_tensorSquareMap_eq h]

/-- The condition passes from `S` to every `S`-algebra. -/
theorem IsTensorSeparated.of_isScalarTower (S' : Type*) [CommRing S'] [Algebra R S'] [Algebra S S']
    [IsScalarTower R S S'] [IsTensorSeparated K A S] : IsTensorSeparated K A S' where
  one_tmul_eq_zero t ht := by
    simpa using congrArg (LinearMap.rTensor (A ⊗[R] (A ⊗[R] A))
      (IsScalarTower.toAlgHom R S S').toLinearMap)
      (IsTensorSeparated.one_tmul_eq_zero (K := K) (S := S) t ht)

/-- When `K` is the localization of `R` at `M` and `A` spans `H` over `K`, the kernel of
`A ⊗[R] (A ⊗[R] A) → H ⊗[K] (H ⊗[K] H)` is `M`-torsion. -/
theorem exists_smul_eq_zero_of_tensorCubeMap_eq_zero (M : Submonoid R) [IsLocalization M K]
    (hspan : Submodule.span K (A : Set H) = ⊤) {t : A ⊗[R] (A ⊗[R] A)}
    (ht : tensorCubeMap K A t = 0) : ∃ c ∈ M, c • t = 0 := by
  have : IsLocalizedModule M A.val.toLinearMap :=
    A.toSubmodule.isLocalizedModule_subtype_of_span_eq_top M hspan
  have := IsLocalization.tensorProduct_compatibleSMul M K H H
  have := IsLocalization.tensorProduct_compatibleSMul M K H (H ⊗[K] H)
  let φ : H ⊗[K] (H ⊗[K] H) →ₗ[R] H ⊗[R] (H ⊗[R] H) :=
    LinearMap.lTensor H (TensorProduct.mapOfCompatibleSMul R K R H H) ∘ₗ
      TensorProduct.mapOfCompatibleSMul R K R H (H ⊗[K] H)
  have hsq (u : A ⊗[R] A) : TensorProduct.mapOfCompatibleSMul R K R H H (tensorSquareMap K A u) =
      TensorProduct.map A.val.toLinearMap A.val.toLinearMap u := by
    induction u using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y => simp
  have hφ : φ ∘ₗ tensorCubeMap K A = TensorProduct.map A.val.toLinearMap
      (TensorProduct.map A.val.toLinearMap A.val.toLinearMap) :=
    TensorProduct.ext' fun x u ↦ by simp [φ, hsq]
  have h0 : TensorProduct.map A.val.toLinearMap
      (TensorProduct.map A.val.toLinearMap A.val.toLinearMap) t = 0 := by
    rw [← hφ, LinearMap.comp_apply, ht, map_zero]
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff M _).1 h0
  exact ⟨c, c.property, hc⟩

/-- The condition holds when `K` is the localization of `R` at `M`, `A` spans `H` over `K`,
`S ⊗[R] A` is flat over `S`, and `M` maps into the nonzerodivisors of `S`. -/
theorem IsTensorSeparated.of_flat (M : Submonoid R) [IsLocalization M K]
    (hspan : Submodule.span K (A : Set H) = ⊤) [Module.Flat S (S ⊗[R] A)]
    (hM : M ≤ (nonZeroDivisors S).comap (algebraMap R S)) : IsTensorSeparated K A S where
  one_tmul_eq_zero t ht := by
    obtain ⟨c, hc, h⟩ := exists_smul_eq_zero_of_tensorCubeMap_eq_zero M hspan ht
    have : Module.Flat S (S ⊗[R] (A ⊗[R] A)) := Module.Flat.of_linearEquiv
      (TensorProduct.AlgebraTensorModule.distribBaseChange R S A A)
    have : Module.Flat S (S ⊗[R] (A ⊗[R] (A ⊗[R] A))) := Module.Flat.of_linearEquiv
      (TensorProduct.AlgebraTensorModule.distribBaseChange R S A (A ⊗[R] A))
    refine Module.Flat.isSMulRegular_of_nonZeroDivisors (hM hc) ?_
    simp only [algebraMap_smul]
    rw [← TensorProduct.tmul_smul, h, TensorProduct.tmul_zero, smul_zero]

/-- The condition holds when `K` is the localization of the domain `R` at a submonoid of
nonzerodivisors, `A` spans `H` over `K`, `H` is torsion-free over `R`, and `S` is a localization of
`R` which is a Dedekind domain. Here `A` need not be flat over `R`. -/
theorem IsTensorSeparated.of_isDedekindDomain [IsDomain R] (M : Submonoid R) [IsLocalization M K]
    (hM : M ≤ nonZeroDivisors R) (hspan : Submodule.span K (A : Set H) = ⊤)
    [Module.IsTorsionFree R H] (N : Submonoid R) [IsLocalization N S] [IsDedekindDomain S] :
    IsTensorSeparated K A S := by
  have hN : N ≤ nonZeroDivisors R := le_nonZeroDivisors_of_noZeroDivisors fun h0 =>
    not_isUnit_zero (M₀ := S) (by simpa using IsLocalization.map_units S (⟨0, h0⟩ : N))
  have : Module.IsTorsionFree R A :=
    Subtype.val_injective.moduleIsTorsionFree A.val.toLinearMap (map_smul A.val.toLinearMap)
  have := Module.Flat.baseChange_of_isDedekindDomain S A N
  exact .of_flat M hspan (hM.trans
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (IsLocalization.injective S hN)))

end Defs

namespace IsStableUnderHopfOps

variable [HopfAlgebra K H] [Algebra R H] [IsScalarTower R K H]
  {A : Subalgebra R H} (hA : A.IsStableUnderHopfOps K) (S : Type*) [CommRing S] [Algebra R S]
include hA

/-- The comultiplication of an element of `A` lifts to `A ⊗[R] A`. -/
private theorem exists_tensorSquareMap_eq_comul (a : A) :
    ∃ t, tensorSquareMap K A t = Coalgebra.comul (R := K) (a : H) :=
  hA.comul_mem a.property

variable [IsTensorSeparated K A S]

/-- The comultiplication on `A`, computed on any lift to `A ⊗[R] A`. -/
private noncomputable def comulAux : A →ₐ[R] (S ⊗[R] A) ⊗[S] (S ⊗[R] A) :=
  have key (x : A) := (hA.exists_tensorSquareMap_eq_comul x).choose_spec
  { toFun x := Algebra.TensorProduct.baseChangeSquare R S A
      (hA.exists_tensorSquareMap_eq_comul x).choose
    map_one' := by
      refine (baseChangeSquare_eq_of_tensorSquareMap_eq (u := 1) ((key 1).trans ?_)).trans
        (Algebra.TensorProduct.baseChangeSquare R S A).toRingHom.map_one
      rw [map_one, OneMemClass.coe_one, Bialgebra.comul_one]
    map_mul' x y := by
      rw [← map_mul (Algebra.TensorProduct.baseChangeSquare R S A)]
      refine baseChangeSquare_eq_of_tensorSquareMap_eq ((key (x * y)).trans ?_)
      rw [map_mul, MulMemClass.coe_mul, Bialgebra.comul_mul]
      exact congrArg₂ (· * ·) (key x).symm (key y).symm
    map_zero' := by
      rw [← map_zero (Algebra.TensorProduct.baseChangeSquare R S A)]
      refine baseChangeSquare_eq_of_tensorSquareMap_eq ((key 0).trans ?_)
      rw [map_zero, ZeroMemClass.coe_zero, map_zero]
    map_add' x y := by
      rw [← map_add (Algebra.TensorProduct.baseChangeSquare R S A)]
      refine baseChangeSquare_eq_of_tensorSquareMap_eq ((key (x + y)).trans ?_)
      rw [map_add, AddMemClass.coe_add, map_add]
      exact congrArg₂ (· + ·) (key x).symm (key y).symm
    commutes' r := by
      rw [← AlgHom.commutes (Algebra.TensorProduct.baseChangeSquare R S A) r]
      refine baseChangeSquare_eq_of_tensorSquareMap_eq ((key _).trans ?_)
      rw [AlgHom.commutes, Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply R K H,
        Bialgebra.comul_algebraMap, ← IsScalarTower.algebraMap_apply] }

private theorem comulAux_eq (a : A) (t : A ⊗[R] A)
    (h : tensorSquareMap K A t = Coalgebra.comul (R := K) (a : H)) :
    hA.comulAux S a = Algebra.TensorProduct.baseChangeSquare R S A t :=
  baseChangeSquare_eq_of_tensorSquareMap_eq
    ((hA.exists_tensorSquareMap_eq_comul a).choose_spec.trans h.symm)

/-- The comultiplication of `S ⊗[R] A`. -/
noncomputable def baseChangeComul : S ⊗[R] A →ₐ[S] (S ⊗[R] A) ⊗[S] (S ⊗[R] A) :=
  Algebra.TensorProduct.lift (Algebra.ofId S _) (hA.comulAux S) fun s _ => Algebra.commutes s _

/-- The comultiplication of `1 ⊗ a` is the image of any lift to `A ⊗[R] A` of the comultiplication
of `a` in `H`. -/
theorem baseChangeComul_one_tmul (a : A) (t : A ⊗[R] A)
    (h : tensorSquareMap K A t = Coalgebra.comul (R := K) (a : H)) :
    hA.baseChangeComul S (1 ⊗ₜ a) = Algebra.TensorProduct.baseChangeSquare R S A t := by
  rw [← hA.comulAux_eq S a t h]
  exact DFunLike.congr_fun (Algebra.TensorProduct.lift_comp_includeRight (Algebra.ofId S _)
    (hA.comulAux S) fun s _ => Algebra.commutes s _) a

variable [FaithfulSMul R K]

/-- The counit of `S ⊗[R] A`. -/
noncomputable def baseChangeCounit : S ⊗[R] A →ₐ[S] S :=
  (Algebra.TensorProduct.rid R S S).toAlgHom.comp
    (Algebra.TensorProduct.map (.id S S) hA.counitAlgHom)

omit [IsTensorSeparated K A S] in
/-- The counit of `S ⊗[R] A` on pure tensors. -/
@[simp]
theorem baseChangeCounit_tmul (s : S) (a : A) :
    hA.baseChangeCounit S (s ⊗ₜ a) = hA.counitAlgHom a • s := by
  simp [baseChangeCounit]

omit [FaithfulSMul R K] in
private theorem exists_assoc_comul (t : A ⊗[R] A) :
    ∃ w, tensorCubeMap K A w = TensorProduct.assoc K H H H
        ((Coalgebra.comul (R := K) (A := H)).rTensor H (tensorSquareMap K A t)) ∧
      TensorProduct.baseChangeCube R S A w = Algebra.TensorProduct.assoc S S S _ _ _
        (Algebra.TensorProduct.map (hA.baseChangeComul S) (.id S (S ⊗[R] A))
          (Algebra.TensorProduct.baseChangeSquare R S A t)) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht =>
    obtain ⟨w, h1, h2⟩ := hs
    obtain ⟨w', h1', h2'⟩ := ht
    exact ⟨w + w', by simp only [map_add, h1, h1'], by simp only [map_add, h2, h2']⟩
  | tmul x y =>
    obtain ⟨u, hu⟩ := hA.exists_tensorSquareMap_eq_comul x
    refine ⟨Algebra.TensorProduct.assoc R R R A A A (u ⊗ₜ y), ?_, ?_⟩
    · rw [tensorCubeMap_assoc_tmul, tensorSquareMap_tmul, LinearMap.rTensor_tmul]
      exact congrArg (fun z => TensorProduct.assoc K H H H (z ⊗ₜ[K] (y : H))) hu
    · rw [TensorProduct.baseChangeCube_algebraAssoc_tmul,
        Algebra.TensorProduct.baseChangeSquare_tmul, Algebra.TensorProduct.map_tmul,
        hA.baseChangeComul_one_tmul S x u hu, AlgHom.id_apply]

omit [FaithfulSMul R K] in
private theorem exists_comul (t : A ⊗[R] A) :
    ∃ w, tensorCubeMap K A w =
        (Coalgebra.comul (R := K) (A := H)).lTensor H (tensorSquareMap K A t) ∧
      TensorProduct.baseChangeCube R S A w =
        Algebra.TensorProduct.map (.id S (S ⊗[R] A)) (hA.baseChangeComul S)
          (Algebra.TensorProduct.baseChangeSquare R S A t) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht =>
    obtain ⟨w, h1, h2⟩ := hs
    obtain ⟨w', h1', h2'⟩ := ht
    exact ⟨w + w', by simp only [map_add, h1, h1'], by simp only [map_add, h2, h2']⟩
  | tmul x y =>
    obtain ⟨u, hu⟩ := hA.exists_tensorSquareMap_eq_comul y
    refine ⟨x ⊗ₜ u, ?_, ?_⟩
    · rw [tensorCubeMap_tmul, tensorSquareMap_tmul, LinearMap.lTensor_tmul]
      exact congrArg (fun z => (x : H) ⊗ₜ[K] z) hu
    · rw [TensorProduct.baseChangeCube_tmul,
        ← Algebra.TensorProduct.baseChangeSquare_eq_distribBaseChange,
        Algebra.TensorProduct.baseChangeSquare_tmul, Algebra.TensorProduct.map_tmul,
        hA.baseChangeComul_one_tmul S y u hu, AlgHom.id_apply]

omit [IsTensorSeparated K A S] in
private theorem lid_counit_square (t : A ⊗[R] A) :
    Algebra.TensorProduct.lid S (S ⊗[R] A)
      (Algebra.TensorProduct.map (hA.baseChangeCounit S) (.id S (S ⊗[R] A))
        (Algebra.TensorProduct.baseChangeSquare R S A t)) =
      1 ⊗ₜ Algebra.TensorProduct.lid R A
        (Algebra.TensorProduct.map hA.counitAlgHom (.id R A) t) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
  | tmul x y => simp

omit [IsTensorSeparated K A S] in
private theorem rid_counit_square (t : A ⊗[R] A) :
    Algebra.TensorProduct.rid S S (S ⊗[R] A)
      (Algebra.TensorProduct.map (.id S (S ⊗[R] A)) (hA.baseChangeCounit S)
        (Algebra.TensorProduct.baseChangeSquare R S A t)) =
      1 ⊗ₜ Algebra.TensorProduct.rid R R A
        (Algebra.TensorProduct.map (.id R A) hA.counitAlgHom t) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
  | tmul x y =>
    rw [Algebra.TensorProduct.baseChangeSquare_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.rid_tmul, baseChangeCounit_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.rid_tmul]
    simp

/-- The bialgebra structure on `S ⊗[R] A`, for a subalgebra `A` of `H` stable under the Hopf
operations, under the condition `IsTensorSeparated K A S`. This is not an instance because it
depends on the proof `hA`. -/
@[expose, instance_reducible]
noncomputable def baseChangeBialgebra : Bialgebra S (S ⊗[R] A) :=
  Bialgebra.ofAlgHom (hA.baseChangeComul S) (hA.baseChangeCounit S)
    (by
      refine Algebra.TensorProduct.ext (by ext) ?_
      ext a
      obtain ⟨t, ht⟩ := hA.exists_tensorSquareMap_eq_comul a
      obtain ⟨w, h1, h2⟩ := hA.exists_assoc_comul S t
      obtain ⟨w', h1', h2'⟩ := hA.exists_comul S t
      have hw : tensorCubeMap K A w = tensorCubeMap K A w' := by
        rw [h1, h1']
        rw [ht]
        exact Coalgebra.coassoc_apply (R := K) (a : H)
      have := baseChangeCube_eq_of_tensorCubeMap_eq (S := S) hw
      rw [h2, h2'] at this
      simpa [hA.baseChangeComul_one_tmul S a t ht] using this)
    (by
      refine Algebra.TensorProduct.ext (by ext) ?_
      ext a
      obtain ⟨t, ht⟩ := hA.exists_tensorSquareMap_eq_comul a
      have h := hA.coe_lid_counit_rTensor t
      rw [ht] at h
      rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at h
      apply (Algebra.TensorProduct.lid S (S ⊗[R] A)).injective
      simpa [hA.baseChangeComul_one_tmul S a t ht, Subtype.ext h] using hA.lid_counit_square S t)
    (by
      refine Algebra.TensorProduct.ext (by ext) ?_
      ext a
      obtain ⟨t, ht⟩ := hA.exists_tensorSquareMap_eq_comul a
      have h := hA.coe_rid_counit_lTensor t
      rw [ht] at h
      rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at h
      apply (Algebra.TensorProduct.rid S S (S ⊗[R] A)).injective
      simpa [hA.baseChangeComul_one_tmul S a t ht, Subtype.ext h] using hA.rid_counit_square S t)

-- The lemmas which unfold the structure maps are not `simp` lemmas: they would apply to every
-- instance defined by `baseChangeHopfAlgebra` and hide the values of its operations on generators.
/-- The comultiplication of the base-changed bialgebra structure is `baseChangeComul`. -/
theorem comul_baseChangeBialgebra (x : S ⊗[R] A) :
    letI := hA.baseChangeBialgebra S
    Coalgebra.comul (R := S) x = hA.baseChangeComul S x :=
  rfl

/-- The counit of the base-changed bialgebra structure is `baseChangeCounit`. -/
theorem counit_baseChangeBialgebra (x : S ⊗[R] A) :
    letI := hA.baseChangeBialgebra S
    Coalgebra.counit (R := S) x = hA.baseChangeCounit S x :=
  rfl

omit [FaithfulSMul R K] [IsTensorSeparated K A S] in
private theorem mul_antipode_rTensor_square (t : A ⊗[R] A) :
    LinearMap.mul' S (S ⊗[R] A) ((hA.antipode.baseChange S).rTensor _
        (Algebra.TensorProduct.baseChangeSquare R S A t)) =
      1 ⊗ₜ LinearMap.mul' R A (hA.antipode.rTensor A t) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
  | tmul x y => simp

omit [FaithfulSMul R K] [IsTensorSeparated K A S] in
private theorem mul_antipode_lTensor_square (t : A ⊗[R] A) :
    LinearMap.mul' S (S ⊗[R] A) ((hA.antipode.baseChange S).lTensor _
        (Algebra.TensorProduct.baseChangeSquare R S A t)) =
      1 ⊗ₜ LinearMap.mul' R A (hA.antipode.lTensor A t) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
  | tmul x y => simp

/-- **Base change of a form of a Hopf algebra.** The Hopf algebra structure over `S` on
`S ⊗[R] A`, for a subalgebra `A` of `H` stable under the Hopf operations, under the condition
`IsTensorSeparated K A S`. This is not an instance because it depends on the proof `hA`. -/
@[expose, instance_reducible]
noncomputable def baseChangeHopfAlgebra : HopfAlgebra S (S ⊗[R] A) :=
  letI := hA.baseChangeBialgebra S
  { antipode := hA.antipode.baseChange S
    mul_antipode_rTensor_comul := by
      ext a
      obtain ⟨t, ht⟩ := hA.exists_tensorSquareMap_eq_comul a
      have h : LinearMap.mul' R A (hA.antipode.rTensor A t) =
          algebraMap R A (hA.counitAlgHom a) := Subtype.ext <| by
        rw [hA.coe_mul_antipode_rTensor, hA.coe_algebraMap_counitAlgHom]
        rw [ht]
        rw [HopfAlgebra.mul_antipode_rTensor_comul_apply]
      have h2 := hA.mul_antipode_rTensor_square S t
      rw [h, ← hA.baseChangeComul_one_tmul S a t ht] at h2
      simp [h2, hA.comul_baseChangeBialgebra, hA.counit_baseChangeBialgebra,
        Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
    mul_antipode_lTensor_comul := by
      ext a
      obtain ⟨t, ht⟩ := hA.exists_tensorSquareMap_eq_comul a
      have h : LinearMap.mul' R A (hA.antipode.lTensor A t) =
          algebraMap R A (hA.counitAlgHom a) := Subtype.ext <| by
        rw [hA.coe_mul_antipode_lTensor, hA.coe_algebraMap_counitAlgHom]
        rw [ht]
        rw [HopfAlgebra.mul_antipode_lTensor_comul_apply]
      have h2 := hA.mul_antipode_lTensor_square S t
      rw [h, ← hA.baseChangeComul_one_tmul S a t ht] at h2
      simp [h2, hA.comul_baseChangeBialgebra, hA.counit_baseChangeBialgebra,
        Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def] }

/-- The antipode of the base-changed Hopf algebra structure is the base change of the restricted
antipode. -/
theorem antipode_baseChangeHopfAlgebra :
    letI := hA.baseChangeHopfAlgebra S
    HopfAlgebra.antipode S (A := S ⊗[R] A) = hA.antipode.baseChange S :=
  rfl

/-! ### Functoriality -/

section Tower

open TauCeti.Algebra.TensorProduct (baseChangeTowerAlgEquiv baseChangeTowerAlgEquiv_tmul
  baseChangeTowerAlgEquiv_symm_tmul)

variable (S' : Type*) [CommRing S'] [Algebra R S'] [Algebra S S'] [IsScalarTower R S S']
  [IsTensorSeparated K A S']

omit [IsTensorSeparated K A S] [IsTensorSeparated K A S'] in
private theorem baseChangeCounit_cancel (z : S' ⊗[S] (S ⊗[R] A)) :
    hA.baseChangeCounit S' (baseChangeTowerAlgEquiv R S A S' z) =
      Algebra.TensorProduct.rid S S' S'
        (Algebra.TensorProduct.map (.id S' S') (hA.baseChangeCounit S) z) := by
  induction z using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul s' w =>
    induction w using TensorProduct.inductionOn with
    | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
    | tmul s a =>
      rw [baseChangeTowerAlgEquiv_tmul, baseChangeCounit_tmul,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.rid_tmul, baseChangeCounit_tmul,
        smul_assoc, AlgHom.id_apply]

omit [FaithfulSMul R K] in
private theorem baseChangeComul_cancel (z : S' ⊗[S] (S ⊗[R] A)) :
    Algebra.TensorProduct.map (baseChangeTowerAlgEquiv R S A S').toAlgHom
        (baseChangeTowerAlgEquiv R S A S').toAlgHom
      (Algebra.TensorProduct.tensorTensorTensorComm S S' S S' S' S' (S ⊗[R] A) (S ⊗[R] A)
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom S' S') (hA.baseChangeComul S) z)) =
      hA.baseChangeComul S' (baseChangeTowerAlgEquiv R S A S' z) := by
  induction z using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul s' w =>
    induction w using TensorProduct.inductionOn with
    | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
    | tmul s a =>
      obtain ⟨t, ht⟩ := hA.exists_tensorSquareMap_eq_comul a
      have h : s' ⊗ₜ[S] (s ⊗ₜ[R] a) = (s • s') • ((1 : S') ⊗ₜ[S] ((1 : S) ⊗ₜ[R] a)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h]
      simp only [map_smul]
      congr 1
      rw [Algebra.TensorProduct.map_tmul, hA.baseChangeComul_one_tmul S a t ht,
        baseChangeTowerAlgEquiv_tmul, one_smul,
        hA.baseChangeComul_one_tmul S' a t ht]
      exact Algebra.TensorProduct.baseChangeSquare_baseChangeTowerAlgEquiv R S S' t

/-- The isomorphism `S' ⊗[S] (S ⊗[R] A) ≃ S' ⊗[R] A` for an `S`-algebra `S'` respects the
bialgebra structures: the Hopf algebras `S ⊗[R] A` are functorial in `S`. -/
noncomputable def baseChangeCancelBialgEquiv :
    letI := hA.baseChangeHopfAlgebra S
    letI := hA.baseChangeHopfAlgebra S'
    S' ⊗[S] (S ⊗[R] A) ≃ₐc[S'] S' ⊗[R] A :=
  letI := hA.baseChangeHopfAlgebra S
  letI := hA.baseChangeHopfAlgebra S'
  BialgEquiv.ofAlgEquiv (R := S') (A := S' ⊗[S] (S ⊗[R] A)) (B := S' ⊗[R] A)
    (baseChangeTowerAlgEquiv R S A S')
    (AlgHom.ext fun z => hA.baseChangeCounit_cancel S S' z)
    (AlgHom.ext fun z => hA.baseChangeComul_cancel S S' z)

/-- The base-change isomorphism sends `s' ⊗ (s ⊗ a)` to `(s • s') ⊗ a`. -/
@[simp]
theorem baseChangeCancelBialgEquiv_tmul (s' : S') (s : S) (a : A) :
    letI := hA.baseChangeHopfAlgebra S
    letI := hA.baseChangeHopfAlgebra S'
    hA.baseChangeCancelBialgEquiv S S' (s' ⊗ₜ (s ⊗ₜ a)) = (s • s') ⊗ₜ a :=
  baseChangeTowerAlgEquiv_tmul R S A S' s' s a

/-- The inverse of the base-change isomorphism sends `s' ⊗ a` to `s' ⊗ (1 ⊗ a)`. -/
@[simp]
theorem baseChangeCancelBialgEquiv_symm_tmul (s' : S') (a : A) :
    letI := hA.baseChangeHopfAlgebra S
    letI := hA.baseChangeHopfAlgebra S'
    (hA.baseChangeCancelBialgEquiv S S').symm (s' ⊗ₜ a) = s' ⊗ₜ (1 ⊗ₜ a) :=
  baseChangeTowerAlgEquiv_symm_tmul R S A S' s' a

end Tower

end IsStableUnderHopfOps

end Subalgebra
