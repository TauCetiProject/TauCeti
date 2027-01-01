/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
import Mathlib.RingTheory.Smooth.AdicCompletion
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Quotient
import TauCeti.Algebra.AlgebraicGroup.Tangent.Smooth
import TauCeti.Algebra.Group.Action.TwistedConj
import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Affine
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.AdicCompletion.Semilinear.FixedPoints
import TauCeti.RingTheory.LocalRing.Frobenius.Lift

/-!
# Lang's theorem for smooth groups over complete local rings

Let `O` be a complete local ring with finitely generated maximal ideal `𝔪` and separably closed
residue field `κ` of characteristic `p`, and let `φ` be an endomorphism of `O` which lifts the
`q`-power Frobenius of `κ`, where `q ≠ 1` is a power of `p`. Let `𝒢 = Spec H` be a formally smooth
affine group over a ring `R` with a map to `O` whose image is fixed by `φ` and lies, modulo `𝔪`, in
a subfield `k` of `κ` with `q` elements. This file shows that the Lang map `x ↦ x⁻¹ φ(x)` of `𝒢(O)`
is surjective, if the fibre of `𝒢` over `k` is geometrically connected.

Lang's theorem for the special fibre solves the equation `x⁻¹ φ(x) = y` modulo `𝔪`. The solution
lifts to `𝒢(O)` because `𝒢` is smooth, and it is then corrected step by step. On the quotient of two
successive congruence subgroups, which is `Hom(ω, 𝔪 ^ n / 𝔪 ^ (n + 1))` for the cotangent space `ω`
at the identity, the Lang map is the additive map `φ - 1`. This map is surjective: the vector space
`𝔪 ^ n / 𝔪 ^ (n + 1)` over `κ` is finite-dimensional, because `𝔪` is finitely generated, and `φ` is
Frobenius-semilinear on it. The corrections converge because `O` is complete.

## Main results

* `TauCeti.HopfAlgebra.exists_inv_mul_mapValue_eq_of_mem`: a solution of `x⁻¹ φ(x) = y` modulo `𝔪`
  is congruent to a solution in `𝒢(O)`. This needs no connectedness.
* `TauCeti.HopfAlgebra.exists_inv_mul_mapValue_eq`: the Lang map of `𝒢(O)` is surjective if the
  special fibre of `𝒢` is geometrically connected.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555-563.
* M. J. Greenberg, *Schemata over local rings II*, Ann. of Math. 78 (1963), 256-266.
-/

public section

open IsLocalRing WithConv CategoryTheory TensorProduct
open scoped Pointwise

namespace TauCeti.HopfAlgebra

section Lift

variable {R H O : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H] [CommRing O]
  [IsLocalRing O] [Algebra R O] {p f : ℕ} [CharP (ResidueField O) p] {φ : O →ₐ[R] O}

/-- The map `φ - 1` is surjective on the successive quotients `𝔪 ^ (n + 1) / 𝔪 ^ (n + 2)`, viewed
as ideals of `O / 𝔪 ^ (n + 2)`. -/
private theorem exists_linearMap_surjective_sub_id [IsAdicComplete (maximalIdeal O) O]
    [IsSepClosed (ResidueField O)] (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (n : ℕ)
    (hφJ : maximalIdeal O ^ (n + 2) ≤ (maximalIdeal O ^ (n + 2)).comap φ) :
    ∃ Φ : (maximalIdeal O ^ (n + 1)).map (Ideal.Quotient.mk (maximalIdeal O ^ (n + 2))) →ₗ[R]
        (maximalIdeal O ^ (n + 1)).map (Ideal.Quotient.mk (maximalIdeal O ^ (n + 2))),
      (∀ z, (Φ z : O ⧸ maximalIdeal O ^ (n + 2)) = Ideal.quotientMapₐ _ φ hφJ z) ∧
        Function.Surjective (Φ - LinearMap.id : _ →ₗ[R] _) := by
  have : Fact p.Prime :=
    ⟨IsLocalRing.prime_of_residue_eq_pow (φ := φ.toRingHom) hf hφ⟩
  set I := maximalIdeal O ^ (n + 1)
  set J := maximalIdeal O ^ (n + 2)
  let φJ : O ⧸ J →ₐ[R] O ⧸ J := Ideal.quotientMapₐ J φ hφJ
  have hN (z : I.map (Ideal.Quotient.mk J)) : φJ z ∈ I.map (Ideal.Quotient.mk J) := by
    obtain ⟨a, ha, haz⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 z.property
    rw [← haz]
    exact Ideal.mem_map_of_mem _
      (IsLocalRing.maximalIdeal_pow_le_comap_of_residue_eq_pow hφ (n + 1) ha)
  refine ⟨{ toFun z := ⟨φJ z, hN z⟩
            map_add' a b := Subtype.ext (by simp)
            map_smul' r a := Subtype.ext (by simp) }, fun _ ↦ rfl, ?_⟩
  rintro ⟨z, hz⟩
  obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hz
  obtain ⟨b, hb, hba⟩ := LinearMap.surjOn_sub_id_pow_smul_top_of_residue_eq_pow h𝔪 hf hφ
    (φ : O →+* O).toSemilinearMap (n + 1) (by simpa using ha)
  -- `RingHom.toSemilinearMap` has the same underlying function by definition
  have hba' : φ b - b = a := hba
  have hφb : φJ (Ideal.Quotient.mk J b) = Ideal.Quotient.mk J (φ b) := by simp [φJ]
  refine ⟨⟨Ideal.Quotient.mk J b, Ideal.mem_map_of_mem _ (by simpa using hb)⟩, Subtype.ext ?_⟩
  rw [LinearMap.sub_apply, LinearMap.id_apply, AddSubgroupClass.coe_sub, LinearMap.coe_mk,
    AddHom.coe_mk]
  dsimp only
  rw [hφb, ← map_sub, hba']

variable [IsAdicComplete (maximalIdeal O) O] [IsSepClosed (ResidueField O)]
  [Algebra.FormallySmooth R H]

/-- The Lang map is surjective on the successive quotients of the congruence filtration. -/
private theorem exists_mem_congruenceSubgroup_inv_mul_mem (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (n : ℕ) {y : WithConv (H →ₐ[R] O)}
    (hy : y ∈ congruenceSubgroup R H (maximalIdeal O ^ (n + 1))) :
    ∃ x ∈ congruenceSubgroup R H (maximalIdeal O ^ (n + 1)),
      (x⁻¹ * AlgHom.mapValue φ x)⁻¹ * y ∈ congruenceSubgroup R H (maximalIdeal O ^ (n + 2)) := by
  set I := maximalIdeal O ^ (n + 1)
  set J := maximalIdeal O ^ (n + 2)
  have hJI : J ≤ I := Ideal.pow_le_pow_right (by lia)
  have hIJ : I * I ≤ J := (pow_add _ _ _).symm.trans_le (Ideal.pow_le_pow_right (by lia))
  have : IsAdicComplete J O := IsAdicComplete.pow (by lia)
  have hφI : congruenceSubgroup R H I ≤ (congruenceSubgroup R H I).comap (AlgHom.mapValue φ) :=
    congruenceSubgroup_le_comap_mapValue φ
      (IsLocalRing.maximalIdeal_pow_le_comap_of_residue_eq_pow hφ (n + 1))
  have hφJ : J ≤ J.comap φ :=
    IsLocalRing.maximalIdeal_pow_le_comap_of_residue_eq_pow hφ (n + 2)
  have hφmk (a : O) : Ideal.quotientMapₐ J φ hφJ (Ideal.Quotient.mk J a) =
      Ideal.Quotient.mk J (φ a) := by simp
  obtain ⟨Φ, hΦφ, hΦ⟩ := exists_linearMap_surjective_sub_id (R := R) h𝔪 hf hφ n hφJ
  -- lift the class of `y` in `Hom(ω, I / J)` along `φ - 1`, and then to a point
  let c := congruenceCotangentHom R H hIJ
  obtain ⟨D, hD⟩ :=
    Module.projective_lifting_property (Φ - LinearMap.id : _ →ₗ[R] _) (c ⟨y, hy⟩).toAdd hΦ
  obtain ⟨x, hx⟩ := congruenceCotangentHom_surjective_of_formallySmooth hIJ hJI (.ofAdd D)
  have hφx : c ⟨_, hφI x.property⟩ = .ofAdd (Φ ∘ₗ D) := by
    refine Multiplicative.toAdd.injective (LinearMap.ext fun d ↦ Subtype.ext ?_)
    obtain ⟨h, rfl⟩ := Bialgebra.cotangentMap_surjective R H d
    have hxh := coe_congruenceCotangentHom_apply_cotangentMap hIJ x h
    rw [hx] at hxh
    rw [toAdd_ofAdd] at hxh
    rw [coe_congruenceCotangentHom_apply_cotangentMap, toAdd_ofAdd, LinearMap.comp_apply, hΦφ, hxh,
      hφmk]
    simp
  refine ⟨x, x.property, ?_⟩
  have hker : (x⁻¹ * ⟨_, hφI x.property⟩)⁻¹ * ⟨y, hy⟩ ∈ c.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_inv, hφx, inv_mul_eq_one,
      show c x = .ofAdd D from hx]
    refine Multiplicative.toAdd.injective ?_
    rw [← hD, LinearMap.sub_comp, LinearMap.id_comp]
    simp [sub_eq_neg_add]
  rw [ker_congruenceCotangentHom] at hker
  simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] using hker

omit [IsSepClosed (ResidueField O)] [Algebra.FormallySmooth R H] in
/-- The partial products of elements `g n` of the congruence subgroups of levels `𝔪 ^ (n + 1)`
converge. -/
private theorem exists_forall_prod_inv_mul_mem_congruenceSubgroup {g : ℕ → WithConv (H →ₐ[R] O)}
    (hg : ∀ n, g n ∈ congruenceSubgroup R H (maximalIdeal O ^ (n + 1))) :
    ∃ x, ∀ n, ((List.range n).map g).prod⁻¹ * x ∈
      congruenceSubgroup R H (maximalIdeal O ^ (n + 1)) := by
  have hP (n : ℕ) : ((List.range (n + 1)).map g).prod * ((List.range n).map g).prod⁻¹ ∈
      congruenceSubgroup R H (maximalIdeal O ^ (n + 1)) := by
    rw [List.prod_range_succ]
    exact (congruenceSubgroup_normal _).conj_mem _ (hg n) _
  obtain ⟨x, hx, -⟩ := existsUnique_forall_mul_inv_mem_congruenceSubgroup
    (g := fun n ↦ ((List.range n).map g).prod) fun n ↦
      congruenceSubgroup_mono _ _ _ (Ideal.pow_le_pow_right n.le_succ) (hP n)
  exact ⟨x, fun n ↦ (congruenceSubgroup_normal _).mem_comm
    (by simpa [mul_assoc] using mul_mem (hx (n + 1)) (hP n))⟩

/-- **Successive approximation for the Lang map.** Let `O` be a complete local ring with finitely
generated maximal ideal `𝔪` and separably closed residue field of characteristic `p`, let `φ` be an
endomorphism of the `R`-algebra `O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`, and let
`𝒢 = Spec H` be a formally smooth affine group over `R`. If `z⁻¹ φ(z)` is congruent to `y` modulo
`𝔪`, for `y z ∈ 𝒢(O)`, then `y = x⁻¹ φ(x)` for some `x ∈ 𝒢(O)` congruent to `z` modulo `𝔪`. -/
theorem exists_inv_mul_mapValue_eq_of_mem (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) {y z : WithConv (H →ₐ[R] O)}
    (hyz : z⁻¹ * AlgHom.mapValue φ z * y⁻¹ ∈ congruenceSubgroup R H (maximalIdeal O)) :
    ∃ x, x * z⁻¹ ∈ congruenceSubgroup R H (maximalIdeal O) ∧
      x⁻¹ * AlgHom.mapValue φ x = y := by
  let F (n : ℕ) := congruenceSubgroup R H (maximalIdeal O ^ (n + 1))
  have hF (n : ℕ) : (F n).Normal := congruenceSubgroup_normal _
  have hFle (n : ℕ) : F n ≤ congruenceSubgroup R H (maximalIdeal O ^ n) :=
    congruenceSubgroup_mono _ _ _ (Ideal.pow_le_pow_right n.le_succ)
  have hφF (n : ℕ) : F n ≤ (F n).comap (AlgHom.mapValue φ) :=
    congruenceSubgroup_le_comap_mapValue φ
      (IsLocalRing.maximalIdeal_pow_le_comap_of_residue_eq_pow hφ (n + 1))
  -- `y = x⁻¹ φ(x)` for `x = g⁻¹ z` if `g` moves `z y φ(z)⁻¹` to `1` by twisted conjugation
  have hc : z * y * (AlgHom.mapValue φ z)⁻¹ ∈ (F 0 : Set (WithConv (H →ₐ[R] O))) * 1 := by
    have hyz₀ : z⁻¹ * AlgHom.mapValue φ z * y⁻¹ ∈ F 0 := by rwa [← pow_one (maximalIdeal O)] at hyz
    rw [mul_one, SetLike.mem_coe]
    convert (hF 0).conj_mem _ (inv_mem hyz₀) z using 1
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
  have h : ∃ g ∈ F 0, (AlgHom.mapValue φ).twistedConjugate (z * y * (AlgHom.mapValue φ z)⁻¹) g ∈
      (1 : Set (WithConv (H →ₐ[R] O))) := by
    refine MonoidHom.exists_twistedConjugate_mem_of_forall_exists_prod_inv_mul_mem
      (fun _ ↦ exists_forall_prod_inv_mul_mem_congruenceSubgroup) (fun a ha ↦ ?_)
      (fun n a ha ↦ ?_) hc
    · -- the congruence subgroups have trivial intersection
      have haF (n : ℕ) : a ∈ F n := by
        obtain ⟨g, hg, hga⟩ := ha n
        rw [mul_one, SetLike.mem_coe, MonoidHom.twistedConjugate_apply] at hga
        exact ((F n).mul_mem_cancel_left (inv_mem hg)).1
          (((F n).mul_mem_cancel_right (hφF n hg)).1 hga)
      exact (existsUnique_forall_mul_inv_mem_congruenceSubgroup (I := maximalIdeal O)
        (g := fun _ ↦ 1) fun n ↦ by simp).unique (fun n ↦ by simpa using hFle n (haF n))
        fun n ↦ by simp
    · rw [mul_one, SetLike.mem_coe] at ha
      obtain ⟨x, hx, hxa⟩ := exists_mem_congruenceSubgroup_inv_mul_mem (φ := φ) h𝔪 hf hφ n ha
      refine ⟨x⁻¹, inv_mem hx, ?_⟩
      rw [mul_one, SetLike.mem_coe]
      convert (hF (n + 1)).conj_mem _ hxa (AlgHom.mapValue φ x) using 1
      rw [MonoidHom.twistedConjugate_apply, map_inv]
      group
  obtain ⟨g, hg, hgy⟩ := h
  refine ⟨g⁻¹ * z, by simpa [F] using hg, ?_⟩
  rw [Set.mem_one, MonoidHom.twistedConjugate_apply] at hgy
  have hzy : z * y * (AlgHom.mapValue φ z)⁻¹ = g * (AlgHom.mapValue φ g)⁻¹ :=
    eq_mul_inv_of_mul_eq (by rwa [mul_assoc, inv_mul_eq_one, eq_comm] at hgy)
  rw [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc g, ← hzy]
  group

end Lift

section Connected

universe u

variable {R O k : Type u} [CommRing R] [CommRing O] [IsLocalRing O] [Algebra R O]
  [IsAdicComplete (maximalIdeal O) O] [IsSepClosed (ResidueField O)] [Field k]
  [Algebra R k] [Algebra k (ResidueField O)] [IsScalarTower R k (ResidueField O)]

/-- **Lang's theorem for a smooth group over a complete local ring.** Let `O` be a complete local
ring with finitely generated maximal ideal and separably closed residue field `κ`, and let `φ` be
an endomorphism of the `R`-algebra `O` which lifts the `q`-power Frobenius, where `q` is the
cardinality of a subfield `k` of `κ` containing the image of `R`. Let `𝒢 = Spec H` be a
formally smooth affine group over `R` whose fibre over `k` is geometrically connected. Then every
`y ∈ 𝒢(O)` is of the form `x⁻¹ φ(x)`. -/
theorem exists_inv_mul_mapValue_eq (H : _root_.CommHopfAlgCat.{u} R) [Algebra.FormallySmooth R H]
    (hH : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.baseChange (K := k) H))
    (h𝔪 : (maximalIdeal O).FG) {φ : O →ₐ[R] O}
    (hφ : ∀ x, residue O (φ x) = residue O x ^ Nat.card k) (y : WithConv (H →ₐ[R] O)) :
    ∃ x : WithConv (H →ₐ[R] O), x⁻¹ * AlgHom.mapValue φ x = y := by
  -- if `k` were infinite, then `Nat.card k = 0`, and `hφ` would say that `0 = 1`
  have : Finite k := Nat.finite_of_card_ne_zero fun h ↦ by simpa [h] using hφ 0
  have := Fintype.ofFinite k
  obtain ⟨p, hp⟩ := CharP.exists k
  obtain ⟨f, -, hf⟩ := FiniteField.card k p
  have : CharP (ResidueField O) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  -- solve the equation over the residue field, and lift the solution
  let r : O →ₐ[R] ResidueField O := IsScalarTower.toAlgHom R O (ResidueField O)
  have hr (b : O) : r b = residue O b := by
    rw [IsScalarTower.toAlgHom_apply, ResidueField.algebraMap_eq]
  let e := AlgHom.baseChangePointsMulEquiv (k := R) (K := k) (A := H) (R := ResidueField O)
  obtain ⟨x, hx⟩ := FiniteField.exists_inv_mul_frobeniusPoints_eq hH (e (AlgHom.mapValue r y))
  obtain ⟨z, hz⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := maximalIdeal O) (e.symm x).ofConv
  -- `residue O` is by definition the quotient map `O → O ⧸ maximalIdeal O`
  have hza (a : H) : residue O (z a) = (e.symm x).ofConv a := DFunLike.congr_fun hz a
  have hzx : AlgHom.mapValue r (toConv z) = e.symm x := by
    rw [AlgHom.mapValue_apply]
    exact ofConv_injective (AlgHom.ext fun a ↦ (hr (z a)).trans (hza a))
  have hφz : AlgHom.mapValue r (AlgHom.mapValue φ (toConv z)) =
      e.symm (FiniteField.frobeniusPoints k 1 x) := by
    rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply]
    refine ofConv_injective (AlgHom.ext fun a ↦ ((hr _).trans (hφ (z a))).trans ?_)
    rw [hza]
    simp [e]
  have hzy : AlgHom.mapValue r ((toConv z)⁻¹ * AlgHom.mapValue φ (toConv z) * y⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, map_inv, hzx, hφz, ← map_inv, ← map_mul, hx,
      MulEquiv.symm_apply_apply, mul_inv_cancel]
  obtain ⟨w, -, hw⟩ := exists_inv_mul_mapValue_eq_of_mem (φ := φ) (y := y) (z := toConv z) h𝔪
    f.ne_zero (fun x ↦ by rw [hφ, Nat.card_eq_fintype_card, hf])
    (mem_congruenceSubgroup_iff.2 fun a ↦ by
      rw [← residue_eq_zero_iff, ← hr]
      exact RingHom.mem_ker.1 ((mapValue_eq_one_iff r).1 hzy a))
  exact ⟨w, hw⟩

end Connected

end TauCeti.HopfAlgebra
