/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
public import TauCeti.NumberTheory.LocalField.Henselian
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Smooth.AdicCompletion
import TauCeti.Algebra.Group.Pow
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Ideal.Maps

/-!
# Successive quotients of congruence subgroups

Let `H` be a commutative Hopf algebra over `k`, `R` a commutative `k`-algebra and `J ≤ I` ideals of
`R` with `I * I ≤ J`. A point `x` of the congruence subgroup `G(R)_I` is `ε + D` with `D` valued in
`I`; on the augmentation ideal `ker ε` it is just `D`, and modulo `J` it vanishes on products of
two elements of `ker ε`. So `x` defines a `k`-linear map from the cotangent space
`ker ε / (ker ε)²` at the identity to `I / J`, viewed as the ideal `I.map (R → R ⧸ J)` of `R ⧸ J`.
Because `I * I ≤ J`, convolution of points adds these linear maps, and a point gives zero exactly
when it lies in `G(R)_J`. Conversely every such linear map `f` comes from the point `ε + f`
of `G(R ⧸ J)`, which lifts to `G(R)` whenever points lift along `R → R ⧸ J`, for instance when `H`
is formally smooth and `R` is `J`-adically complete. Hence

  `G(R)_I / G(R)_J ≅ Hom_k(ker ε / (ker ε)², I / J)`.

For a smooth affine group `𝒢 = Spec H` over a complete discrete valuation ring `O` with maximal
ideal `m` and residue field `κ`, the cotangent space is free of some rank `d` (the dimension of the
Lie algebra of `𝒢`) and `m ^ n / m ^ (n + 1) ≅ κ`, so for `n ≥ 1`

  `|𝒢(O)_n / 𝒢(O)_{n+1}| = |κ| ^ d`.

Over the valuation ring of a nonarchimedean local field with residue field of order `q`, this is
`q ^ d`. These indices compute the volumes of congruence subgroups for Haar measure on `𝒢(O)`.

## Main declarations

* `TauCeti.HopfAlgebra.congruenceCotangentHom`: the homomorphism
  `G(R)_I → Hom_k(ker ε / (ker ε)², I / J)` for `I * I ≤ J`.
* `TauCeti.HopfAlgebra.ker_congruenceCotangentHom`: its kernel is `G(R)_J`.
* `TauCeti.HopfAlgebra.congruenceCotangentHom_surjective`: it is onto when `J ≤ I` and points lift
  along `R → R ⧸ J`; `congruenceCotangentHom_surjective_of_formallySmooth` supplies the lifting
  for formally smooth `H` and `J`-adically complete `R`.
* `TauCeti.HopfAlgebra.congruenceSubgroupEquivCotangentHom`: for `I * I = ⊥`, the isomorphism
  `G(R)_I ≃* Hom_k(ker ε / (ker ε)², I)`.
* `TauCeti.HopfAlgebra.toConv_eq_one_add_congruenceSubgroupEquivCotangentHom`: for `I * I = ⊥`, a
  point `x` of `G(R)_I` is `1 + D` in the convolution algebra, where `D` is its linear map.
* `TauCeti.HopfAlgebra.congruenceSubgroupEquivCotangentHom_conjNormal`: conjugation by a point `g`
  of `G(R)` sends `D` to the convolution product `g * D * g⁻¹`.
* `TauCeti.HopfAlgebra.bijective_pow_congruenceSubgroup_of_isUnit`: for `I * I = ⊥`, the power map
  of an invertible exponent is bijective on `G(R)_I`.
* `TauCeti.HopfAlgebra.congruenceTangentVector`: for `I * I = ⊥`, the `R`-valued tangent vector
  `h ↦ x(h) - ε(h)` of a point `x` of `G(R)_I`.
* `TauCeti.HopfAlgebra.congruenceSubgroupMapOfCotangent`: for `I * I = ⊥`, the homomorphism
  `G'(R)_I → G(R)_I` given by a linear map from the cotangent space of `G` to that of `G'`. On the
  linear maps from the cotangent spaces it is composition with the given map
  (`congruenceSubgroupEquivCotangentHom_congruenceSubgroupMapOfCotangent`). It is natural in `R`
  (`congruenceSubgroupMapOfCotangent_mapValue`), and for a section of the cotangent map of `G → G'`
  it is a retraction of the map of points (`congruenceSubgroupMapOfCotangent_mapDomain`).
* `TauCeti.HopfAlgebra.congruenceQuotientEquiv`: the resulting isomorphism
  `G(R)_I / G(R)_J ≃* Hom_k(ker ε / (ker ε)², I / J)`.
* `TauCeti.HopfAlgebra.natCard_quotient_congruenceSubgroup_pow_succ`: over a complete discrete
  valuation ring, `|𝒢(O)_n / 𝒢(O)_{n+1}| = |κ| ^ d` for `n ≥ 1`.
* `TauCeti.HopfAlgebra.natCard_quotient_congruenceSubgroup_pow_succ_integer`: the same over the
  valuation ring of a nonarchimedean local field.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge Stud. Adv. Math. 170 (2017), 12.5, pp. 184–185.
* V. Platonov, A. Rapinchuk, I. Rapinchuk, *Algebraic groups and number theory*, vol. 1,
  2nd ed. (2023), §3.1, p. 126, and Lemma 3.38, p. 160.
-/

public section

open Coalgebra WithConv IsLocalRing TauCeti.Bialgebra

namespace TauCeti

namespace HopfAlgebra

variable {k H R : Type*} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H]
  [CommRing R] [Algebra k R] {I J : Ideal R}

/-- A point of `G(R)_I` takes values in `I` on the augmentation ideal. -/
private theorem apply_mem_of_mem_augmentationIdeal {x : WithConv (H →ₐ[k] R)}
    (hx : x ∈ congruenceSubgroup k H I) (a : AugmentationIdeal k H) : x.ofConv a ∈ I := by
  have ha : counit (R := k) (a : H) = 0 := a.prop
  simpa [ha] using mem_congruenceSubgroup_iff.1 hx a

variable (k H) in
/-- The value modulo `J` of a point of `G(R)_I` on the augmentation ideal, as a `k`-linear map to
`I / J`. -/
private noncomputable def augmentationValue (x : congruenceSubgroup k H I) :
    AugmentationIdeal k H →ₗ[k] I.map (Ideal.Quotient.mk J) where
  toFun a := ⟨Ideal.Quotient.mk J (x.val.ofConv a),
    Ideal.mem_map_of_mem _ (apply_mem_of_mem_augmentationIdeal x.property a)⟩
  map_add' a b := by ext; simp
  map_smul' c a := by ext; simp [Algebra.smul_def]

variable (k H) in
/-- The linear map `ker ε / (ker ε)² → I / J` of a point of `G(R)_I`, for `I * I ≤ J`. -/
private noncomputable def cotangentValue (hIJ : I * I ≤ J) (x : congruenceSubgroup k H I) :
    CotangentSpace k H →ₗ[k] I.map (Ideal.Quotient.mk J) :=
  Ideal.Cotangent.lift (augmentationValue k H x) fun a b ↦ by
    ext
    simpa [augmentationValue, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] using
      hIJ (Ideal.mul_mem_mul (apply_mem_of_mem_augmentationIdeal x.property a)
        (apply_mem_of_mem_augmentationIdeal x.property b))

private theorem coe_cotangentValue_cotangentMap (hIJ : I * I ≤ J) (x : congruenceSubgroup k H I)
    (h : H) :
    (cotangentValue k H hIJ x (cotangentMap k H h) : R ⧸ J) =
      Ideal.Quotient.mk J (x.val.ofConv h - algebraMap k R (counit h)) := by
  rw [cotangentMap_apply, cotangentValue, Ideal.Cotangent.lift_toCotangent]
  simp [augmentationValue]

variable (k H) in
/-- **The graded pieces of the congruence filtration.** For ideals with `I * I ≤ J`, a point
`x ∈ G(R)_I` gives the `k`-linear map `ker ε / (ker ε)² → I / J` sending the class of `h - ε(h)`
to `x(h) - ε(h)` modulo `J`; convolution of points adds these maps. Here `I / J` is the ideal
`I.map (R → R ⧸ J)` of `R ⧸ J`. -/
noncomputable def congruenceCotangentHom (hIJ : I * I ≤ J) :
    congruenceSubgroup k H I →*
      Multiplicative (CotangentSpace k H →ₗ[k] I.map (Ideal.Quotient.mk J)) where
  toFun x := .ofAdd (cotangentValue k H hIJ x)
  map_one' := by
    refine Multiplicative.toAdd.injective (LinearMap.ext fun c ↦ ?_)
    obtain ⟨h, rfl⟩ := (cotangentMap_surjective k H) c
    ext
    simp [coe_cotangentValue_cotangentMap]
  map_mul' x y := by
    refine Multiplicative.toAdd.injective (LinearMap.ext fun c ↦ ?_)
    obtain ⟨h, rfl⟩ := (cotangentMap_surjective k H) c
    ext
    simp only [toAdd_ofAdd, toAdd_mul, LinearMap.add_apply, Submodule.coe_add,
      coe_cotangentValue_cotangentMap, Subgroup.coe_mul, ← map_add]
    rw [Ideal.Quotient.eq]
    convert hIJ (mul_apply_sub_mem x.property y.property h) using 1
    ring

/-- The linear map of a point `x ∈ G(R)_I` sends the cotangent class of `h` to `x(h) - ε(h)`
modulo `J`. -/
@[simp]
theorem coe_congruenceCotangentHom_apply_cotangentMap (hIJ : I * I ≤ J)
    (x : congruenceSubgroup k H I) (h : H) :
    ((congruenceCotangentHom k H hIJ x).toAdd (cotangentMap k H h) : R ⧸ J) =
      Ideal.Quotient.mk J (x.val.ofConv h - algebraMap k R (counit h)) :=
  coe_cotangentValue_cotangentMap hIJ x h

/-- A point of `G(R)_I` gives the zero linear map exactly when it lies in `G(R)_J`. -/
theorem ker_congruenceCotangentHom (hIJ : I * I ≤ J) :
    (congruenceCotangentHom k H hIJ).ker =
      (congruenceSubgroup k H J).subgroupOf (congruenceSubgroup k H I) := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_congruenceSubgroup_iff,
    ← Multiplicative.toAdd.injective.eq_iff, toAdd_one, LinearMap.ext_iff,
    (cotangentMap_surjective k H).forall]
  refine forall_congr' fun h ↦ ?_
  rw [LinearMap.zero_apply, ← Subtype.coe_inj, coe_congruenceCotangentHom_apply_cotangentMap,
    ZeroMemClass.coe_zero, Ideal.Quotient.eq_zero_iff_mem]

variable (k H) in
/-- The derivation `h ↦ f (cotangentMap h)` of `H` into `I / J`, where `H` acts on `R ⧸ J`
through the counit (`Bialgebra.CounitAlgebra`). -/
private noncomputable def cotangentDerivation
    (f : CotangentSpace k H →ₗ[k] I.map (Ideal.Quotient.mk J)) :
    Derivation k H
      ((I.map (Ideal.Quotient.mk J)).comap
        (CounitAlgebra.algEquivSelf k H (R ⧸ J) : CounitAlgebra k H (R ⧸ J) →+* R ⧸ J)) :=
  Derivation.mk'
    { toFun h := ⟨(CounitAlgebra.algEquivSelf k H (R ⧸ J)).symm (f (cotangentMap k H h)), by
        rw [Ideal.mem_comap, RingHom.coe_coe, AlgEquiv.apply_symm_apply]
        exact (f _).property⟩
      map_add' a b := by ext; simp [-CounitAlgebra.algEquivSelf_symm_apply]
      map_smul' c a := by ext; simp [-CounitAlgebra.algEquivSelf_symm_apply] }
    fun a b ↦ by
      ext
      apply (CounitAlgebra.algEquivSelf k H (R ⧸ J)).injective
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Submodule.coe_smul_of_tower,
        map_add, CounitAlgebra.algEquivSelf_smul, AlgEquiv.apply_symm_apply, cotangentMap_mul,
        map_smul]
      simp only [Algebra.smul_def]

private theorem algEquivSelf_cotangentDerivation_apply
    (f : CotangentSpace k H →ₗ[k] I.map (Ideal.Quotient.mk J)) (h : H) :
    CounitAlgebra.algEquivSelf k H (R ⧸ J) (cotangentDerivation k H f h) =
      f (cotangentMap k H h) :=
  AlgEquiv.apply_symm_apply _ _

variable (k H) in
/-- The point `ε + f` of `G(R ⧸ J)` attached to a linear map `f : ker ε / (ker ε)² → I / J`: the
square-zero lift of `cotangentDerivation f`, since products of two elements of `I / J` vanish when
`I * I ≤ J`. -/
private noncomputable def cotangentPoint (hIJ : I * I ≤ J)
    (f : CotangentSpace k H →ₗ[k] I.map (Ideal.Quotient.mk J)) : H →ₐ[k] R ⧸ J :=
  (CounitAlgebra.algEquivSelf k H (R ⧸ J)).toAlgHom.comp <|
    liftOfDerivationToSquareZero _ (by
      refine eq_bot_iff.2 <| (pow_two _).trans_le <| Ideal.mul_le.2 fun u hu v hv ↦ ?_
      have huv := Ideal.map_mono (f := Ideal.Quotient.mk J) hIJ
        (Ideal.map_mul (Ideal.Quotient.mk J) I I ▸
          Ideal.mul_mem_mul (Ideal.mem_comap.1 hu) (Ideal.mem_comap.1 hv))
      rw [Ideal.map_quotient_self, Ideal.mem_bot, ← map_mul] at huv
      rw [Ideal.mem_bot, ← map_eq_zero_iff _ (CounitAlgebra.algEquivSelf k H (R ⧸ J)).injective]
      exact huv) (cotangentDerivation k H f)

private theorem cotangentPoint_apply (hIJ : I * I ≤ J)
    (f : CotangentSpace k H →ₗ[k] I.map (Ideal.Quotient.mk J)) (h : H) :
    cotangentPoint k H hIJ f h = algebraMap k (R ⧸ J) (counit h) + f (cotangentMap k H h) := by
  rw [cotangentPoint, AlgHom.comp_apply, liftOfDerivationToSquareZero_apply, AlgEquiv.coe_toAlgHom,
    map_add, add_comm, algEquivSelf_cotangentDerivation_apply, CounitAlgebra.algebraMap_apply]
  exact congrArg (· + _) (CounitAlgebra.algEquivSelf_apply k H (R ⧸ J) _)

/-- **Every graded piece is attained.** If `J ≤ I`, `I * I ≤ J` and every point of `G(R ⧸ J)` lifts
to `G(R)`, then every linear map `ker ε / (ker ε)² → I / J` comes from a point of `G(R)_I`: lift
the point `ε + f` of `G(R ⧸ J)`. -/
theorem congruenceCotangentHom_surjective (hIJ : I * I ≤ J) (hJI : J ≤ I)
    (hlift : Function.Surjective
      ((Ideal.Quotient.mkₐ k J).comp : (H →ₐ[k] R) → H →ₐ[k] R ⧸ J)) :
    Function.Surjective (congruenceCotangentHom k H hIJ) := by
  intro f
  obtain ⟨x, hx⟩ := hlift (cotangentPoint k H hIJ f.toAdd)
  have hval (h : H) : Ideal.Quotient.mk J (x h - algebraMap k R (counit h)) =
      f.toAdd (cotangentMap k H h) := by
    have hxh := congrArg (· h) hx
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, cotangentPoint_apply] at hxh
    rw [map_sub, hxh, Ideal.Quotient.mk_algebraMap, add_sub_cancel_left]
  have hmem : toConv x ∈ congruenceSubgroup k H I := by
    refine mem_congruenceSubgroup_iff.2 fun h ↦ ?_
    have hf := (f.toAdd (cotangentMap k H h)).property
    rwa [← hval, Ideal.mem_quotient_iff_mem_sup, sup_eq_left.2 hJI] at hf
  refine ⟨⟨toConv x, hmem⟩, Multiplicative.toAdd.injective (LinearMap.ext fun c ↦ ?_)⟩
  obtain ⟨h, rfl⟩ := (cotangentMap_surjective k H) c
  ext
  rw [coe_congruenceCotangentHom_apply_cotangentMap]
  exact hval h

/-- For formally smooth `H` and `J`-adically complete `R`, every linear map
`ker ε / (ker ε)² → I / J` comes from a point of `G(R)_I`, when `J ≤ I` and `I * I ≤ J`. -/
theorem congruenceCotangentHom_surjective_of_formallySmooth [Algebra.FormallySmooth k H]
    [IsAdicComplete J R] (hIJ : I * I ≤ J) (hJI : J ≤ I) :
    Function.Surjective (congruenceCotangentHom k H hIJ) :=
  congruenceCotangentHom_surjective hIJ hJI
    Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete

/-- For `I * I = ⊥`, the points of `G(R)` over the identity of `G(R ⧸ I)` are the `k`-linear maps
from the cotangent space at the identity to `I`, which is written here as an ideal of `R ⧸ ⊥`. See
`TauCeti.HopfAlgebra.congruenceSubgroupEquivCotangentHom` for maps to `I`. -/
theorem congruenceCotangentHom_bijective (hI : I * I ≤ ⊥) :
    Function.Bijective (congruenceCotangentHom k H hI) := by
  refine ⟨(MonoidHom.ker_eq_bot_iff _).1 ?_, congruenceCotangentHom_surjective hI bot_le ?_⟩
  · rw [ker_congruenceCotangentHom, congruenceSubgroup_bot, Subgroup.bot_subgroupOf]
  · intro f
    refine ⟨(AlgEquiv.quotientBot k R).toAlgHom.comp f, ?_⟩
    ext h
    exact (AlgEquiv.quotientBot k R).symm_apply_apply (f h)

variable (k H) in
/-- **The kernel of reduction modulo an ideal of square zero.** For `I * I = ⊥`, the points of
`G(R)` over the identity of `G(R ⧸ I)` are the `k`-linear maps from the cotangent space at the
identity to `I`. -/
noncomputable def congruenceSubgroupEquivCotangentHom (hI : I * I ≤ ⊥) :
    congruenceSubgroup k H I ≃* Multiplicative (CotangentSpace k H →ₗ[k] I) :=
  (MulEquiv.ofBijective _ (congruenceCotangentHom_bijective hI)).trans
    (((AlgEquiv.quotientBot k R).symm.idealMapEquiv I).symm.congrRight.toAddEquiv.toMultiplicative)

/-- The linear map of a point `x` sends the cotangent class of `h` to `x(h) - ε(h)`. -/
@[simp]
theorem coe_congruenceSubgroupEquivCotangentHom_apply_cotangentMap (hI : I * I ≤ ⊥)
    (x : congruenceSubgroup k H I) (h : H) :
    ((congruenceSubgroupEquivCotangentHom k H hI x).toAdd (cotangentMap k H h) : R) =
      x.val.ofConv h - algebraMap k R (counit h) := by
  let e := (AlgEquiv.quotientBot k R).symm.idealMapEquiv I
  let z := cotangentMap k H h
  have he : (congruenceSubgroupEquivCotangentHom k H hI x).toAdd z =
      e.symm ((congruenceCotangentHom k H hI x).toAdd z) := by
    -- ofBijective retains the original forward map. The additive and multiplicative
    -- wrappers retain its values, and congrRight acts by postcomposition with e.symm.
    exact congrArg (fun y : Multiplicative (CotangentSpace k H →ₗ[k] I) ↦ y.toAdd z)
      (MulEquiv.trans_apply (MulEquiv.ofBijective _ (congruenceCotangentHom_bijective hI))
        e.symm.congrRight.toAddEquiv.toMultiplicative x)
  refine (congrArg (fun y : I ↦ (y : R)) he).trans ?_
  refine (AlgEquiv.coe_idealMapEquiv_symm_apply (AlgEquiv.quotientBot k R).symm I _).trans ?_
  exact (congrArg _ (coe_congruenceCotangentHom_apply_cotangentMap hI x h)).trans
    (AlgEquiv.quotientBot_mk _)

/-- The point `x` is `1 + D` in the convolution algebra of linear maps `H → R`, where `D` is the
linear map with values in `I` attached to `x`. -/
theorem toConv_eq_one_add_congruenceSubgroupEquivCotangentHom (hI : I * I ≤ ⊥)
    (x : congruenceSubgroup k H I) :
    toConv x.val.ofConv.toLinearMap = 1 + toConv ((I.restrictScalars k).subtype ∘ₗ
      (congruenceSubgroupEquivCotangentHom k H hI x).toAdd ∘ₗ cotangentMap k H) := by
  ext h
  simp only [ofConv_add, LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.convOne_apply]
  -- `I.restrictScalars k` has the same elements as `I`, so its inclusion is the coercion of `I`.
  exact eq_add_of_sub_eq'
    (coe_congruenceSubgroupEquivCotangentHom_apply_cotangentMap hI x h).symm

/-- The linear map with values in `I` attached to a conjugate `g * x * g⁻¹` is the convolution
product of `g`, the linear map attached to `x`, and `g⁻¹`. -/
theorem congruenceSubgroupEquivCotangentHom_conjNormal (hI : I * I ≤ ⊥)
    (g : WithConv (H →ₐ[k] R)) (x : congruenceSubgroup k H I) :
    (I.restrictScalars k).subtype ∘ₗ
        (congruenceSubgroupEquivCotangentHom k H hI (MulAut.conjNormal g x)).toAdd ∘ₗ
          cotangentMap k H =
      (toConv g.ofConv.toLinearMap * toConv ((I.restrictScalars k).subtype ∘ₗ
        (congruenceSubgroupEquivCotangentHom k H hI x).toAdd ∘ₗ cotangentMap k H) *
          toConv (g⁻¹).ofConv.toLinearMap).ofConv := by
  have h1 : toConv (MulAut.conjNormal g x).val.ofConv.toLinearMap =
      toConv g.ofConv.toLinearMap * toConv x.val.ofConv.toLinearMap *
        toConv (g⁻¹).ofConv.toLinearMap := by
    simp only [MulAut.conjNormal_apply, AlgHom.toLinearMap_convMul]
  simp only [toConv_eq_one_add_congruenceSubgroupEquivCotangentHom hI, mul_add, add_mul, mul_one,
    WithConv.algHom_toConv_mul_toConv_inv g] at h1
  exact congrArg ofConv (add_left_cancel h1)

/-- If `I * I = ⊥` and `n` is a unit in `R`, then each point of `G(R)` over the identity of
`G(R ⧸ I)` has exactly one `n`-th root among these points. -/
theorem bijective_pow_congruenceSubgroup_of_isUnit (hI : I * I ≤ ⊥) {n : ℕ}
    (hn : IsUnit (n : R)) : Function.Bijective fun x : congruenceSubgroup k H I ↦ x ^ n := by
  refine (congruenceSubgroupEquivCotangentHom k H hI).bijective.bijective_pow_iff.mpr ?_
  have h := hn.smul_bijective (β := CotangentSpace k H →ₗ[k] I)
  simp only [Nat.cast_smul_eq_nsmul] at h
  simpa [Function.comp_def, ofAdd_nsmul] using
    (Multiplicative.ofAdd.bijective.comp h).comp Multiplicative.toAdd.bijective

section TangentVector

open Derivation

variable (hI : I * I ≤ ⊥)

/-- For `I * I = ⊥`, the `R`-valued tangent vector `h ↦ x(h) - ε(h)` of a point `x` of `G(R)` over
the identity of `G(R ⧸ I)`. -/
noncomputable def congruenceTangentVector (x : congruenceSubgroup k H I) :
    Derivation k H (CounitAlgebra k H R) :=
  cotangentLinearEquiv
    ((I.subtype.restrictScalars k) ∘ₗ (congruenceSubgroupEquivCotangentHom k H hI x).toAdd)

/-- The tangent vector of `x` corresponds to the linear map of `x` on the cotangent space. -/
theorem congruenceTangentVector_def (x : congruenceSubgroup k H I) :
    congruenceTangentVector hI x = cotangentLinearEquiv
      ((I.subtype.restrictScalars k) ∘ₗ (congruenceSubgroupEquivCotangentHom k H hI x).toAdd) :=
  (rfl)

/-- The tangent vector of a point `x` has the value `x(h) - ε(h)` at `h`. -/
@[simp]
theorem congruenceTangentVector_apply (x : congruenceSubgroup k H I) (h : H) :
    congruenceTangentVector hI x h = x.val.ofConv h - algebraMap k R (counit h) := by
  rw [congruenceTangentVector_def, cotangentLinearEquiv_apply_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, Submodule.subtype_apply]
  -- The coefficient synonym `CounitAlgebra k H R` has the values of `R`.
  exact coe_congruenceSubgroupEquivCotangentHom_apply_cotangentMap hI x h

/-- The tangent vector of the identity point is zero. -/
@[simp]
theorem congruenceTangentVector_one :
    congruenceTangentVector (k := k) (H := H) hI 1 = 0 := by
  rw [congruenceTangentVector_def, map_one, toAdd_one, LinearMap.comp_zero, map_zero]

/-- The tangent vector of a product is the sum of the tangent vectors. -/
@[simp]
theorem congruenceTangentVector_mul (x y : congruenceSubgroup k H I) :
    congruenceTangentVector hI (x * y) =
      congruenceTangentVector hI x + congruenceTangentVector hI y := by
  rw [congruenceTangentVector_def, map_mul, toAdd_mul, LinearMap.comp_add, map_add,
    ← congruenceTangentVector_def, ← congruenceTangentVector_def]

/-- A point over the identity is determined by its tangent vector. -/
theorem congruenceTangentVector_injective :
    Function.Injective (congruenceTangentVector (k := k) (H := H) hI) := by
  intro x y hxy
  refine Subtype.ext (ofConv_injective (AlgHom.ext fun h ↦ ?_))
  have h' := DFunLike.congr_fun hxy h
  rw [congruenceTangentVector_apply, congruenceTangentVector_apply] at h'
  exact sub_left_injective h'

variable {H' : Type*} [CommRing H'] [_root_.HopfAlgebra k H']
  (s : CotangentSpace k H →ₗ[k] CotangentSpace k H')

/-- For `I * I = ⊥`, a linear map `s` from the cotangent space of `G` to that of `G'` gives a
homomorphism `G'(R)_I → G(R)_I` between the kernels of reduction. On the linear maps from the
cotangent spaces to `I`, it is composition with `s`. -/
noncomputable def congruenceSubgroupMapOfCotangent :
    congruenceSubgroup k H' I →* congruenceSubgroup k H I :=
  (congruenceSubgroupEquivCotangentHom k H hI).symm.toMonoidHom.comp <|
    (LinearMap.lcomp k I s).toAddMonoidHom.toMultiplicative.comp
      (congruenceSubgroupEquivCotangentHom k H' hI).toMonoidHom

/-- On the linear maps from the cotangent spaces to `I`, the homomorphism
`congruenceSubgroupMapOfCotangent` is composition with `s`. -/
@[simp]
theorem congruenceSubgroupEquivCotangentHom_congruenceSubgroupMapOfCotangent
    (x : congruenceSubgroup k H' I) :
    congruenceSubgroupEquivCotangentHom k H hI (congruenceSubgroupMapOfCotangent hI s x) =
      .ofAdd ((congruenceSubgroupEquivCotangentHom k H' hI x).toAdd ∘ₗ s) := by
  simp only [congruenceSubgroupMapOfCotangent, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply, AddMonoidHom.coe_toMultiplicative, Function.comp_apply,
    LinearMap.toAddMonoidHom_coe, LinearMap.lcomp_apply']

/-- The identity of the cotangent space gives the identity homomorphism. -/
@[simp]
theorem congruenceSubgroupMapOfCotangent_id :
    congruenceSubgroupMapOfCotangent hI (LinearMap.id : CotangentSpace k H →ₗ[k] _) =
      MonoidHom.id (congruenceSubgroup k H I) := by
  refine MonoidHom.ext fun x ↦ (congruenceSubgroupEquivCotangentHom k H hI).injective ?_
  rw [congruenceSubgroupEquivCotangentHom_congruenceSubgroupMapOfCotangent, LinearMap.comp_id,
    ofAdd_toAdd, MonoidHom.id_apply]

/-- A composite of linear maps of cotangent spaces gives the composite of the homomorphisms in the
opposite order. -/
theorem congruenceSubgroupMapOfCotangent_comp {H'' : Type*} [CommRing H'']
    [_root_.HopfAlgebra k H''] (s' : CotangentSpace k H' →ₗ[k] CotangentSpace k H'') :
    congruenceSubgroupMapOfCotangent (R := R) hI (s' ∘ₗ s) =
      (congruenceSubgroupMapOfCotangent hI s).comp (congruenceSubgroupMapOfCotangent hI s') := by
  refine MonoidHom.ext fun x ↦ (congruenceSubgroupEquivCotangentHom k H hI).injective ?_
  simp only [MonoidHom.comp_apply,
    congruenceSubgroupEquivCotangentHom_congruenceSubgroupMapOfCotangent, toAdd_ofAdd,
    LinearMap.comp_assoc]

/-- The tangent vector of the image is the composition of the linear map of `x` with `s`. -/
theorem congruenceTangentVector_congruenceSubgroupMapOfCotangent (x : congruenceSubgroup k H' I) :
    congruenceTangentVector hI (congruenceSubgroupMapOfCotangent hI s x) =
      cotangentLinearEquiv
        (cotangentLinearEquiv.symm (congruenceTangentVector hI x) ∘ₗ s) := by
  rw [congruenceTangentVector_def, congruenceTangentVector_def, LinearEquiv.symm_apply_apply,
    congruenceSubgroupEquivCotangentHom_congruenceSubgroupMapOfCotangent, toAdd_ofAdd,
    LinearMap.comp_assoc]

/-- The value of the image at `h`, if `s` sends the class of `h` to the class of `h'`. -/
theorem congruenceSubgroupMapOfCotangent_apply (x : congruenceSubgroup k H' I) (h : H) (h' : H')
    (hs : s (cotangentMap k H h) = cotangentMap k H' h') :
    (congruenceSubgroupMapOfCotangent hI s x).val.ofConv h - algebraMap k R (Coalgebra.counit h) =
      x.val.ofConv h' - algebraMap k R (Coalgebra.counit h') := by
  rw [← congruenceTangentVector_apply hI, congruenceTangentVector_congruenceSubgroupMapOfCotangent,
    cotangentLinearEquiv_apply_apply, LinearMap.comp_apply, hs, congruenceTangentVector_def,
    LinearEquiv.symm_apply_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    Submodule.subtype_apply]
  -- The coefficient synonym `CounitAlgebra k H R` has the values of `R`.
  exact coe_congruenceSubgroupEquivCotangentHom_apply_cotangentMap hI x h'

/-- For the cotangent map of `φ`, the homomorphism is the map of points of `φ`. -/
theorem coe_congruenceSubgroupMapOfCotangent_cotangentSpaceMap (φ : H →ₐc[k] H')
    (x : congruenceSubgroup k H' I) :
    (congruenceSubgroupMapOfCotangent hI (cotangentSpaceMap φ) x).val =
      BialgHom.mapDomain φ x.val := by
  refine ofConv_injective (AlgHom.ext fun h ↦ ?_)
  have h₁ := congruenceSubgroupMapOfCotangent_apply hI (cotangentSpaceMap φ) x h (φ h)
    (cotangentSpaceMap_cotangentMap φ h)
  have hc : (Coalgebra.counit (φ h) : k) = Coalgebra.counit h :=
    CoalgHomClass.counit_comp_apply φ h
  rw [hc] at h₁
  rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply]
  exact sub_left_injective h₁

/-- The homomorphism is natural in the ring of values. -/
theorem congruenceSubgroupMapOfCotangent_mapValue {B : Type*} [CommRing B] [Algebra k B]
    {J : Ideal B} (hJ : J * J ≤ ⊥) (f : R →ₐ[k] B) (x : congruenceSubgroup k H' I)
    (y : congruenceSubgroup k H' J) (hxy : y.val = AlgHom.mapValue f x.val) :
    (congruenceSubgroupMapOfCotangent hJ s y).val =
      AlgHom.mapValue f (congruenceSubgroupMapOfCotangent hI s x).val := by
  refine ofConv_injective (AlgHom.ext fun h ↦ ?_)
  obtain ⟨h', hh'⟩ := cotangentMap_surjective k H' (s (cotangentMap k H h))
  have hx := congrArg f (congruenceSubgroupMapOfCotangent_apply hI s x h h' hh'.symm)
  have hy := congruenceSubgroupMapOfCotangent_apply hJ s y h h' hh'.symm
  rw [hxy] at hy
  simp only [map_sub, AlgHom.commutes, AlgHom.mapValue_apply, ofConv_toConv,
    AlgHom.comp_apply] at hx hy ⊢
  exact sub_left_injective (hy.trans hx.symm)

/-- If `s` is a section of the cotangent map of `φ`, then the homomorphism is a retraction of the
map of points of `φ`. -/
theorem congruenceSubgroupMapOfCotangent_mapDomain (φ : H' →ₐc[k] H)
    (hs : cotangentSpaceMap φ ∘ₗ s = LinearMap.id) (x : congruenceSubgroup k H I)
    (y : congruenceSubgroup k H' I) (hxy : y.val = BialgHom.mapDomain φ x.val) :
    congruenceSubgroupMapOfCotangent hI s y = x := by
  have hy : y = congruenceSubgroupMapOfCotangent hI (cotangentSpaceMap φ) x :=
    Subtype.ext (hxy.trans
      (coe_congruenceSubgroupMapOfCotangent_cotangentSpaceMap hI φ x).symm)
  rw [hy, ← MonoidHom.comp_apply, ← congruenceSubgroupMapOfCotangent_comp, hs,
    congruenceSubgroupMapOfCotangent_id, MonoidHom.id_apply]

end TangentVector

variable (k H) in
/-- **The successive quotients of the congruence filtration.** If `J ≤ I`, `I * I ≤ J` and points
lift along `R → R ⧸ J`, then `G(R)_I / G(R)_J` is isomorphic to the additive group of `k`-linear
maps from the cotangent space `ker ε / (ker ε)²` at the identity to `I / J`. -/
noncomputable def congruenceQuotientEquiv (hIJ : I * I ≤ J) (hJI : J ≤ I)
    (hlift : Function.Surjective
      ((Ideal.Quotient.mkₐ k J).comp : (H →ₐ[k] R) → H →ₐ[k] R ⧸ J)) :
    congruenceSubgroup k H I ⧸ (congruenceSubgroup k H J).subgroupOf (congruenceSubgroup k H I) ≃*
      Multiplicative (CotangentSpace k H →ₗ[k] I.map (Ideal.Quotient.mk J)) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_congruenceCotangentHom hIJ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _
      (congruenceCotangentHom_surjective hIJ hJI hlift))

/-- The isomorphism `congruenceQuotientEquiv` sends the class of `x` to the linear map
`congruenceCotangentHom x`. -/
@[simp]
theorem congruenceQuotientEquiv_mk (hIJ : I * I ≤ J) (hJI : J ≤ I)
    (hlift : Function.Surjective
      ((Ideal.Quotient.mkₐ k J).comp : (H →ₐ[k] R) → H →ₐ[k] R ⧸ J))
    (x : congruenceSubgroup k H I) :
    congruenceQuotientEquiv k H hIJ hJI hlift x = congruenceCotangentHom k H hIJ x := by
  simp only [congruenceQuotientEquiv, MulEquiv.trans_apply]
  exact QuotientGroup.kerLift_mk (congruenceCotangentHom k H hIJ) x

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {H : Type*} [CommRing H] [_root_.HopfAlgebra O H]

/-- **Indices of the congruence filtration of a smooth group.** Let `𝒢 = Spec H` be an affine group
over a complete discrete valuation ring `O` with maximal ideal `m` and residue field `κ`, with `H`
formally smooth and of finite type over `O`, and let `d` be the rank of the free `O`-module
`ker ε / (ker ε)²`. For `n ≥ 1`, the quotient `𝒢(O)_n / 𝒢(O)_{n+1}` of successive congruence
subgroups has `|κ| ^ d` elements. When `κ` is infinite and `d ≠ 0`, both sides are `0`. -/
theorem natCard_quotient_congruenceSubgroup_pow_succ [IsAdicComplete (maximalIdeal O) O]
    [Algebra.FormallySmooth O H] [Algebra.FiniteType O H] {n : ℕ} (hn : n ≠ 0) :
    Nat.card (congruenceSubgroup O H (maximalIdeal O ^ n) ⧸
        (congruenceSubgroup O H (maximalIdeal O ^ (n + 1))).subgroupOf
          (congruenceSubgroup O H (maximalIdeal O ^ n))) =
      Nat.card (ResidueField O) ^ Module.finrank O (CotangentSpace O H) := by
  have hIJ : maximalIdeal O ^ n * maximalIdeal O ^ n ≤ maximalIdeal O ^ (n + 1) := by
    rw [← pow_add]
    exact Ideal.pow_le_pow_right (by omega)
  have hJI : maximalIdeal O ^ (n + 1) ≤ maximalIdeal O ^ n := Ideal.pow_le_pow_right n.le_succ
  have : IsAdicComplete (maximalIdeal O ^ (n + 1)) O := IsAdicComplete.pow n.succ_ne_zero
  -- The cotangent space is finite projective, hence free over the local ring `O`.
  have : Module.Free O (CotangentSpace O H) := Module.free_of_flat_of_isLocalRing
  rw [Nat.card_congr (congruenceQuotientEquiv O H hIJ hJI
      Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete).toEquiv,
    Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr ((Module.finBasis O (CotangentSpace O H)).constr O).symm.toEquiv,
    Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin,
    TauCeti.IsDiscreteValuationRing.natCard_map_maximalIdeal_pow]

end DiscreteValuationRing

section LocalField

open ValuativeRel

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {H : Type*} [CommRing H] [_root_.HopfAlgebra 𝒪[E] H]

/-- **Indices of the congruence filtration over a local field.** Let `𝒢 = Spec H` be a smooth affine
group over the valuation ring `O = 𝒪[E]` of a nonarchimedean local field whose residue field has `q`
elements, and let `d` be the rank of the free `O`-module `ker ε / (ker ε)²`, the dimension of the
Lie algebra of `𝒢`. For `n ≥ 1`, `𝒢(O)_n / 𝒢(O)_{n+1}` has `q ^ d` elements. -/
theorem natCard_quotient_congruenceSubgroup_pow_succ_integer [Algebra.FormallySmooth 𝒪[E] H]
    [Algebra.FiniteType 𝒪[E] H] {n : ℕ} (hn : n ≠ 0) :
    Nat.card (congruenceSubgroup 𝒪[E] H (𝓂[E] ^ n) ⧸
        (congruenceSubgroup 𝒪[E] H (𝓂[E] ^ (n + 1))).subgroupOf
          (congruenceSubgroup 𝒪[E] H (𝓂[E] ^ n))) =
      Nat.card 𝓀[E] ^ Module.finrank 𝒪[E] (CotangentSpace 𝒪[E] H) :=
  natCard_quotient_congruenceSubgroup_pow_succ hn

end LocalField

end HopfAlgebra

end TauCeti
