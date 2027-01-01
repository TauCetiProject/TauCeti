/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.ModN
import TauCeti.Algebra.Group.Prod

/-!
# Coordinates, maps and product equivalences for `G / nG`

For a `ℤ`-basis `b` of a free `ℤ`-module `G` and `n ≠ 0`, Mathlib's `ModN.basis b` is the basis of
`ModN G n = G / nG` over `ℤ / n` formed by the classes of the vectors of `b`. This file records
that the coordinates of the class of `v` in this basis are the coordinates of `v` in `b`, reduced
modulo `n`, and shows that `ModN · n` commutes `ZMod n`-linearly with binary and arbitrary indexed
products of additive commutative groups. An additive homomorphism `f : G →+ H` induces a
`ZMod n`-linear map `ModN G n → ModN H n`, and an additive equivalence a `ZMod n`-linear
equivalence.

## Main definitions and statements

* `ModN.basis_repr_mkQ`, `ModN.basis_repr_mk`: `(ModN.basis b).repr [v] i = (b.repr v i : ℤ / n)`.
* `LinearMap.range_lsmul_toAddSubgroup_eq_range_nsmulAddMonoidHom`,
  `ModN.quotientRangeNSMulAddEquiv`: identification of `ModN G n` with
  `G ⧸ (nsmulAddMonoidHom n).range`.
* `ModN.prodLinearEquiv`: `ModN (G × H) n ≃ₗ[ZMod n] ModN G n × ModN H n`.
* `ModN.piLinearEquiv`: `ModN (∀ i, G i) n ≃ₗ[ZMod n] ∀ i, ModN (G i) n`.
* `ModN.liftEquiv'_symm_apply_mkQ`: the linear map given by the universal property of `G / nG`
  sends the class of `x` to the value at `x`.
* `ModN.map`, `ModN.map_mkQ`: the `ZMod n`-linear map `G / nG → H / nH` induced by `f : G →+ H`,
  sending the class of `x` to the class of `f x`.
* `ModN.congr`, `ModN.congr_mkQ`, `ModN.congr_symm_mkQ`: the `ZMod n`-linear equivalence
  `G / nG ≃ H / nH` induced by `e : G ≃+ H`.
* `ModN.mkQ_eq_zero_iff`: the class of `x` vanishes exactly when `x` is divisible by `n`, and
  `ModN.mkQ_eq_mkQ_iff`: two classes agree exactly when their representatives differ by a multiple
  of `n`.
* `ModN.forall_periodic_iff_exists_comp_mkQ`: the functions on `G` with all the periods `n • z` are
  the functions on `G / nG`; by `ModN.finite_range_of_periodic` they take finitely many values if
  `G / nG` is finite.
* `ModN.sum_eq_sum_of_bijOn_mkQ`: a function with all the periods `n • z` has the same sum over
  any two finite sets of representatives of the same classes.
-/

@[expose] public section

open Module

namespace ModN

variable {G ι : Type*} [AddCommGroup G] {n : ℕ} [NeZero n]

/-- The coordinates of the class of `v` in `ModN.basis b` are the coordinates of `v` in `b`,
reduced modulo `n`. -/
@[simp]
theorem basis_repr_mkQ (b : Basis ι ℤ G) (v : G) (i : ι) :
    (basis b).repr (mkQ n v) i = (b.repr v i : ZMod n) := by
  -- Both sides are additive in `v` and agree on the vectors of `b`, by `basis_apply_eq_mkQ`.
  let f : G →+ ZMod n :=
    (FunLike.evalAddMonoidHom _ i).comp ((basis b).repr.toAddMonoidHom.comp (mkQ n))
  let g : G →+ ZMod n :=
    (Int.castAddHom _).comp ((FunLike.evalAddMonoidHom _ i).comp b.repr.toAddMonoidHom)
  refine DFunLike.congr_fun (AddMonoidHom.toIntLinearMap_injective
    (b.ext (f₁ := f.toIntLinearMap) (f₂ := g.toIntLinearMap) fun j ↦ ?_)) v
  obtain rfl | hji := eq_or_ne j i <;> simp [f, g, ← basis_apply_eq_mkQ, *]

/-- The coordinates of the class of `v` in `ModN.basis b` are the coordinates of `v` in `b`,
reduced modulo `n`: the form of `ModN.basis_repr_mkQ` for `Submodule.Quotient.mk`. -/
@[simp]
theorem basis_repr_mk (b : Basis ι ℤ G) (v : G) (i : ι) :
    (basis b).repr (Submodule.Quotient.mk v : ModN G n) i = (b.repr v i : ZMod n) :=
  basis_repr_mkQ b v i

end ModN

end

public section

namespace LinearMap

/-- The `ℤ`-linear multiplication-by-`n` range equals the additive range of
`nsmulAddMonoidHom n`. -/
theorem range_lsmul_toAddSubgroup_eq_range_nsmulAddMonoidHom (G : Type*) [AddCommGroup G]
    (n : ℕ) :
    (LinearMap.range (LinearMap.lsmul ℤ G (n : ℤ))).toAddSubgroup =
      (nsmulAddMonoidHom (α := G) n).range := by
  ext x
  simp [natCast_zsmul]

end LinearMap

namespace ModN

/-- Every class modulo `n` has a representative in `G`. -/
theorem mkQ_surjective {G : Type*} [AddCommGroup G] (n : ℕ) :
    Function.Surjective (mkQ (G := G) n) :=
  -- `mkQ` is the additive homomorphism underlying the submodule quotient map.
  Submodule.mkQ_surjective _

/-- The lift of a homomorphism with `n`-torsion values computes on representatives. -/
@[simp]
theorem liftEquiv_symm_mkQ {G M : Type*} [AddCommGroup G] [AddMonoid M] {n : ℕ}
    (φ : {f : G →+ M // ∀ x, n • f x = 0}) (x : G) :
    ModN.liftEquiv.symm φ (mkQ n x) = φ.val x :=
  -- The submodule class `mkQ n x` is definitionally the additive quotient class
  -- on which the `QuotientAddGroup.lift` in `liftEquiv.symm` evaluates.
  (rfl)

/-- Canonical additive equivalence identifying `ModN G n` with
`G ⧸ (nsmulAddMonoidHom (α := G) n).range`. -/
noncomputable def quotientRangeNSMulAddEquiv (G : Type*) [AddCommGroup G] (n : ℕ) :
    ModN G n ≃+ G ⧸ (nsmulAddMonoidHom (α := G) n).range :=
  QuotientAddGroup.quotientAddEquivOfEq
    (LinearMap.range_lsmul_toAddSubgroup_eq_range_nsmulAddMonoidHom G n)

/-- `ModN.quotientRangeNSMulAddEquiv` maps `mkQ n x` to the quotient class of `x`. -/
@[simp]
theorem quotientRangeNSMulAddEquiv_mkQ (G : Type*) [AddCommGroup G] (n : ℕ) (x : G) :
    quotientRangeNSMulAddEquiv G n (mkQ n x) =
      (x : G ⧸ (nsmulAddMonoidHom (α := G) n).range) :=
  QuotientAddGroup.quotientAddEquivOfEq_mk
    (LinearMap.range_lsmul_toAddSubgroup_eq_range_nsmulAddMonoidHom G n) x

/-- The inverse of `ModN.quotientRangeNSMulAddEquiv` maps the quotient class of `x` to
`mkQ n x`. -/
@[simp]
theorem quotientRangeNSMulAddEquiv_symm_mk (G : Type*) [AddCommGroup G] (n : ℕ) (x : G) :
    (quotientRangeNSMulAddEquiv G n).symm
        (x : G ⧸ (nsmulAddMonoidHom (α := G) n).range) =
      mkQ n x := by
  rw [AddEquiv.symm_apply_eq, quotientRangeNSMulAddEquiv_mkQ]

private noncomputable def prodAddEquiv (G H : Type*) [AddCommGroup G] [AddCommGroup H] (n : ℕ) :
    ModN (G × H) n ≃+ ModN G n × ModN H n :=
  (quotientRangeNSMulAddEquiv (G × H) n).trans <|
    (QuotientAddGroup.quotientAddEquivOfEq
      (AddSubgroup.range_nsmulAddMonoidHom_prod (A := G) (B := H) n)).trans <|
      (QuotientAddGroup.prodAddEquiv _ _).trans
        ((quotientRangeNSMulAddEquiv G n).symm.prodCongr (quotientRangeNSMulAddEquiv H n).symm)

/-- `ModN · n` distributes `ZMod n`-linearly over binary products of additive commutative groups. -/
noncomputable def prodLinearEquiv (G H : Type*) [AddCommGroup G] [AddCommGroup H] (n : ℕ) :
    ModN (G × H) n ≃ₗ[ZMod n] ModN G n × ModN H n :=
  (prodAddEquiv G H n).toLinearEquiv (ZMod.map_smul _)

/-- `ModN.prodLinearEquiv` sends the class of `x` to `(mkQ n x.1, mkQ n x.2)`. -/
@[simp]
theorem prodLinearEquiv_mkQ (G H : Type*) [AddCommGroup G] [AddCommGroup H] (n : ℕ) (x : G × H) :
    prodLinearEquiv G H n (mkQ n x) = (mkQ n x.1, mkQ n x.2) := by
  simp [prodLinearEquiv, prodAddEquiv, QuotientAddGroup.prodAddEquiv_apply]

/-- The inverse of `ModN.prodLinearEquiv` sends `(mkQ n x, mkQ n y)` to `mkQ n (x, y)`. -/
@[simp]
theorem prodLinearEquiv_symm_mkQ (G H : Type*) [AddCommGroup G] [AddCommGroup H] (n : ℕ)
    (x : G) (y : H) :
    (prodLinearEquiv G H n).symm (mkQ n x, mkQ n y) = mkQ n (x, y) := by
  rw [LinearEquiv.symm_apply_eq, prodLinearEquiv_mkQ]

private noncomputable def piAddEquiv {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)]
    (n : ℕ) :
    ModN (∀ i, G i) n ≃+ ∀ i, ModN (G i) n :=
  (quotientRangeNSMulAddEquiv (∀ i, G i) n).trans <|
    (QuotientAddGroup.addEquivPiModRangeNSMulAddMonoidHom G n).trans
      (AddEquiv.piCongrRight fun i ↦ (quotientRangeNSMulAddEquiv (G i) n).symm)

/-- `ModN · n` distributes `ZMod n`-linearly over indexed products of additive commutative
groups. -/
noncomputable def piLinearEquiv {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)] (n : ℕ) :
    ModN (∀ i, G i) n ≃ₗ[ZMod n] ∀ i, ModN (G i) n :=
  (piAddEquiv G n).toLinearEquiv (ZMod.map_smul _)

/-- `ModN.piLinearEquiv` sends the class of `x` to `fun i ↦ mkQ n (x i)`. -/
@[simp]
theorem piLinearEquiv_mkQ {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)] (n : ℕ)
    (x : ∀ i, G i) :
    piLinearEquiv G n (mkQ n x) = fun i ↦ mkQ n (x i) := by
  ext i
  simp [piLinearEquiv, piAddEquiv]

/-- The inverse of `ModN.piLinearEquiv` sends `fun i ↦ mkQ n (x i)` to `mkQ n x`. -/
@[simp]
theorem piLinearEquiv_symm_mkQ {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)] (n : ℕ)
    (x : ∀ i, G i) :
    (piLinearEquiv G n).symm (fun i ↦ mkQ n (x i)) = mkQ n x := by
  rw [LinearEquiv.symm_apply_eq, piLinearEquiv_mkQ]

/-- The `ZMod n`-linear map that the universal property `ModN.liftEquiv'` attaches to an additive
homomorphism `φ` with `n`-torsion values sends the class of `x` to `φ x`. -/
@[simp]
theorem liftEquiv'_symm_apply_mkQ {G H : Type*} [AddCommGroup G] [AddCommGroup H] {n : ℕ}
    [Module (ZMod n) H] (φ : {φ : G →+ H // ∀ g, n • φ g = 0}) (x : G) :
    ModN.liftEquiv'.symm φ (mkQ n x) = (φ : G →+ H) x :=
  -- Mathlib has no computation lemma for `ModN.liftEquiv'`: its inverse is a
  -- `QuotientAddGroup.lift`, which computes on classes by definition.
  (rfl)

/-- The `ZMod n`-linear map `G / nG → H / nH` induced by an additive homomorphism `f : G →+ H`
(`ModN.map_mkQ`), given by the universal property `ModN.liftEquiv'`. -/
noncomputable def map {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (n : ℕ) :
    ModN G n →ₗ[ZMod n] ModN H n :=
  ModN.liftEquiv'.symm ⟨(mkQ n).comp f, fun _ ↦ ZModModule.char_nsmul_eq_zero n _⟩

/-- `ModN.map f n` sends the class of `x` to the class of `f x`. -/
@[simp]
theorem map_mkQ {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (n : ℕ) (x : G) :
    map f n (mkQ n x) = mkQ n (f x) := by
  simp [map]

/-- The `ZMod n`-linear equivalence `G / nG ≃ H / nH` induced by an additive equivalence
`e : G ≃+ H` (`ModN.congr_mkQ`), with inverse induced by `e.symm` (`ModN.congr_symm_mkQ`). -/
noncomputable def congr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (n : ℕ) :
    ModN G n ≃ₗ[ZMod n] ModN H n :=
  LinearEquiv.ofLinearMap (map e.toAddMonoidHom n) (map e.symm.toAddMonoidHom n)
    (LinearMap.ext fun c ↦ by
      obtain ⟨y, rfl⟩ : ∃ y, mkQ n y = c := Submodule.mkQ_surjective _ c
      simp)
    (LinearMap.ext fun c ↦ by
      obtain ⟨x, rfl⟩ : ∃ x, mkQ n x = c := Submodule.mkQ_surjective _ c
      simp)

/-- `ModN.congr e n` sends the class of `x` to the class of `e x`. -/
@[simp]
theorem congr_mkQ {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (n : ℕ) (x : G) :
    congr e n (mkQ n x) = mkQ n (e x) := by
  simp [congr]

/-- The inverse of `ModN.congr e n` sends the class of `y` to the class of `e.symm y`. -/
@[simp]
theorem congr_symm_mkQ {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (n : ℕ)
    (y : H) : (congr e n).symm (mkQ n y) = mkQ n (e.symm y) := by
  simp [congr]

/-- The class of `x` in `G / nG` vanishes exactly when `x` is divisible by `n`. -/
theorem mkQ_eq_zero_iff {G : Type*} [AddCommGroup G] {n : ℕ} {x : G} :
    mkQ n x = 0 ↔ ∃ y, n • y = x := by
  simp [mkQ, Submodule.Quotient.mk_eq_zero]

section Periodic

variable {G : Type*} [AddCommGroup G] {n : ℕ}

/-- Two elements have the same class in `G / nG` exactly when they differ by a multiple of `n`. -/
theorem mkQ_eq_mkQ_iff {x y : G} : mkQ n x = mkQ n y ↔ ∃ z, y + n • z = x := by
  rw [← sub_eq_zero, ← map_sub, mkQ_eq_zero_iff]
  simp only [eq_sub_iff_add_eq']

/-- A function with all the periods `n • z` takes the same value at two elements with the same
class in `G / nG`. -/
theorem apply_eq_of_mkQ_eq {α : Type*} {f : G → α} (hf : ∀ z, Function.Periodic f (n • z))
    {x y : G} (h : mkQ n x = mkQ n y) : f x = f y := by
  obtain ⟨z, rfl⟩ := mkQ_eq_mkQ_iff.mp h
  exact hf z y

/-- A function on `G` has all the periods `n • z` exactly when it factors through `G / nG`. -/
theorem forall_periodic_iff_exists_comp_mkQ {α : Type*} {f : G → α} :
    (∀ z, Function.Periodic f (n • z)) ↔ ∃ g : ModN G n → α, f = g ∘ mkQ n := by
  have : Nonempty α := ⟨f 0⟩
  rw [← Function.factorsThrough_iff]
  exact ⟨fun hf _ _ ↦ apply_eq_of_mkQ_eq hf, fun hf z x ↦ hf (mkQ_eq_mkQ_iff.mpr ⟨z, rfl⟩)⟩

/-- If `G / nG` is finite, for instance if `G` is finitely generated and `n ≠ 0`, a function with
all the periods `n • z` takes finitely many values. -/
theorem finite_range_of_periodic {α : Type*} [Finite (ModN G n)] {f : G → α}
    (hf : ∀ z, Function.Periodic f (n • z)) : (Set.range f).Finite := by
  obtain ⟨g, rfl⟩ := forall_periodic_iff_exists_comp_mkQ.mp hf
  exact (Set.finite_range g).subset (Set.range_comp_subset_range _ _)

/-- A function with all the periods `n • z` has the same sum over any two finite sets of
representatives of the same classes in `G / nG`. -/
theorem sum_eq_sum_of_bijOn_mkQ {M : Type*} [AddCommMonoid M] {f : G → M}
    (hf : ∀ z, Function.Periodic f (n • z)) {s t : Finset G} {A : Set (ModN G n)}
    (hs : Set.BijOn (mkQ n) s A) (ht : Set.BijOn (mkQ n) t A) :
    ∑ x ∈ s, f x = ∑ x ∈ t, f x := by
  have h := (ht.symm ht.invOn_invFunOn.symm).comp hs
  exact Finset.sum_nbij _ h.mapsTo h.injOn h.surjOn fun x hx ↦
    apply_eq_of_mkQ_eq hf (Function.invFunOn_eq (ht.surjOn (hs.mapsTo hx))).symm

end Periodic

end ModN

end
