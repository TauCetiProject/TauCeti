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
import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Affine
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.AdicCompletion.Semilinear.FixedPoints
import TauCeti.RingTheory.Ideal.Maps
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

namespace TauCeti.HopfAlgebra

section Lift

variable {R H O : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H] [CommRing O]
  [IsLocalRing O] [Algebra R O] {p f : ℕ} [CharP (ResidueField O) p] {φ : O →ₐ[R] O}

/-- A lift of a power map of the residue field preserves the powers of the maximal ideal. -/
private theorem maximalIdeal_pow_le_comap {q : ℕ} (hq : q ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ q) (n : ℕ) :
    maximalIdeal O ^ n ≤ (maximalIdeal O ^ n).comap φ := by
  refine Ideal.pow_le_comap_pow_of_le_comap φ (fun x hx ↦ ?_) n
  rw [Ideal.mem_comap, ← residue_eq_zero_iff]
  exact (hφ x).trans (by rw [(residue_eq_zero_iff x).2 hx, zero_pow hq])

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
  have hp := IsLocalRing.prime_of_residue_eq_pow (φ := φ.toRingHom) hf hφ
  have : Fact p.Prime := ⟨hp⟩
  set I := maximalIdeal O ^ (n + 1)
  set J := maximalIdeal O ^ (n + 2)
  let φJ : O ⧸ J →ₐ[R] O ⧸ J := Ideal.quotientMapₐ J φ hφJ
  have hN (z : I.map (Ideal.Quotient.mk J)) : φJ z ∈ I.map (Ideal.Quotient.mk J) := by
    obtain ⟨a, ha, haz⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 z.property
    rw [← haz]
    exact Ideal.mem_map_of_mem _
      (maximalIdeal_pow_le_comap (pow_ne_zero f hp.ne_zero) hφ (n + 1) ha)
  refine ⟨{ toFun z := ⟨φJ z, hN z⟩
            map_add' a b := Subtype.ext (by simp)
            map_smul' r a := Subtype.ext (by simp) }, fun _ ↦ rfl, ?_⟩
  rintro ⟨z, hz⟩
  obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hz
  obtain ⟨b, hb, hba⟩ := LinearMap.surjOn_sub_id_pow_smul_top_of_residue_eq_pow h𝔪 hf hφ
    (φ : O →+* O).toSemilinearMap (n + 1) (by simpa using ha)
  exact ⟨⟨Ideal.Quotient.mk J b, Ideal.mem_map_of_mem _ (by simpa using hb)⟩,
    Subtype.ext (congrArg (Ideal.Quotient.mk J) hba)⟩

variable [IsAdicComplete (maximalIdeal O) O] [IsSepClosed (ResidueField O)]
  [Algebra.FormallySmooth R H]

/-- The Lang map is surjective on the successive quotients of the congruence filtration. -/
private theorem exists_mem_congruenceSubgroup_inv_mul_mem (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (n : ℕ) {y : WithConv (H →ₐ[R] O)}
    (hy : y ∈ congruenceSubgroup R H (maximalIdeal O ^ (n + 1))) :
    ∃ x ∈ congruenceSubgroup R H (maximalIdeal O ^ (n + 1)),
      (x⁻¹ * AlgHom.mapValue φ x)⁻¹ * y ∈ congruenceSubgroup R H (maximalIdeal O ^ (n + 2)) := by
  have hp := IsLocalRing.prime_of_residue_eq_pow (φ := φ.toRingHom) hf hφ
  have hq : p ^ f ≠ 0 := pow_ne_zero f hp.ne_zero
  set I := maximalIdeal O ^ (n + 1)
  set J := maximalIdeal O ^ (n + 2)
  have hJI : J ≤ I := Ideal.pow_le_pow_right (by lia)
  have hIJ : I * I ≤ J := (pow_add _ _ _).symm.trans_le (Ideal.pow_le_pow_right (by lia))
  have : IsAdicComplete J O := IsAdicComplete.pow (by lia)
  have hφI : congruenceSubgroup R H I ≤ (congruenceSubgroup R H I).comap (AlgHom.mapValue φ) :=
    congruenceSubgroup_le_comap_mapValue φ (maximalIdeal_pow_le_comap hq hφ _)
  have hφJ := maximalIdeal_pow_le_comap hq hφ (n + 2)
  let φJ : O ⧸ J →ₐ[R] O ⧸ J := Ideal.quotientMapₐ J φ hφJ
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
    refine (coe_congruenceCotangentHom_apply_cotangentMap hIJ _ h).trans ?_
    refine Eq.trans ?_ ((hΦφ _).trans (congrArg φJ hxh)).symm
    simp [φJ]
  refine ⟨x, x.property, ?_⟩
  have hker : (x⁻¹ * ⟨_, hφI x.property⟩)⁻¹ * ⟨y, hy⟩ ∈ c.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_inv, hφx, inv_mul_eq_one,
      show c x = .ofAdd D from hx]
    refine Multiplicative.toAdd.injective ?_
    rw [← hD, LinearMap.sub_comp, LinearMap.id_comp]
    simp [sub_eq_neg_add]
  rw [ker_congruenceCotangentHom] at hker
  exact hker

/-- A solution of `x⁻¹ φ(x) = y` modulo `𝔪 ^ (n + 1)` is congruent modulo `𝔪 ^ (n + 1)` to a
solution modulo `𝔪 ^ (n + 2)`. -/
private theorem exists_mul_inv_mem_congruenceSubgroup (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (n : ℕ) {x y : WithConv (H →ₐ[R] O)}
    (hx : x⁻¹ * AlgHom.mapValue φ x * y⁻¹ ∈ congruenceSubgroup R H (maximalIdeal O ^ (n + 1))) :
    ∃ x', x'⁻¹ * AlgHom.mapValue φ x' * y⁻¹ ∈ congruenceSubgroup R H (maximalIdeal O ^ (n + 2)) ∧
      x' * x⁻¹ ∈ congruenceSubgroup R H (maximalIdeal O ^ (n + 1)) := by
  obtain ⟨u, hu, hux⟩ := exists_mem_congruenceSubgroup_inv_mul_mem (φ := φ) h𝔪 hf hφ n
    ((congruenceSubgroup_normal _).conj_mem _ (inv_mem hx) x)
  refine ⟨u * x, ?_, by simpa using hu⟩
  convert (congruenceSubgroup_normal _).conj_mem _ (inv_mem hux)
    (x⁻¹ * (u⁻¹ * AlgHom.mapValue φ u)) using 1
  rw [map_mul]
  group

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
  have hq : p ^ f ≠ 0 :=
    pow_ne_zero f (IsLocalRing.prime_of_residue_eq_pow (φ := φ.toRingHom) hf hφ).ne_zero
  let K (n : ℕ) := congruenceSubgroup R H (maximalIdeal O ^ (n + 1))
  let F (n : ℕ) := AlgHom.mapValue (H := H) (Ideal.Quotient.mkₐ R (maximalIdeal O ^ (n + 1)))
  have hF {n : ℕ} {a b : WithConv (H →ₐ[R] O)} : F n a = F n b ↔ a * b⁻¹ ∈ K n := by
    rw [mem_congruenceSubgroup_iff_mapValue_eq_one, map_mul, map_inv, mul_inv_eq_one]
  have hφK (n : ℕ) : K n ≤ (K n).comap (AlgHom.mapValue φ) :=
    congruenceSubgroup_le_comap_mapValue φ (maximalIdeal_pow_le_comap hq hφ _)
  have step (n : ℕ) (x : {x // x⁻¹ * AlgHom.mapValue φ x * y⁻¹ ∈ K n}) :
      ∃ x' : {x // x⁻¹ * AlgHom.mapValue φ x * y⁻¹ ∈ K (n + 1)}, x'.val * x.val⁻¹ ∈ K n := by
    obtain ⟨x', hx', hxx'⟩ := exists_mul_inv_mem_congruenceSubgroup h𝔪 hf hφ n x.property
    exact ⟨⟨x', hx'⟩, hxx'⟩
  choose t ht using step
  let s (n : ℕ) : {x // x⁻¹ * AlgHom.mapValue φ x * y⁻¹ ∈ K n} :=
    Nat.rec ⟨z, by simpa [K] using hyz⟩ t n
  have hs {m n : ℕ} (h : m ≤ n) : F m (s n).val = F m (s m).val := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      have hK : K n ≤ K m := congruenceSubgroup_mono _ _ _ (Ideal.pow_le_pow_right (by lia))
      exact (hF.2 (hK (ht n (s n)))).trans ih
  -- the limit of the solutions
  let x : WithConv (H →ₐ[R] O) := toConv <| IsAdicComplete.liftAlgHomSucc (maximalIdeal O)
    (fun n ↦ (F n (s n).val).ofConv) fun {m n} h ↦ by
      rw [← hs h]
      ext a
      simp [F]
  have hx (n : ℕ) : F n x = F n (s n).val :=
    ofConv_injective (AlgHom.ext fun a ↦ by
      rw [AlgHom.mapValue_apply]
      exact IsAdicComplete.mk_liftAlgHomSucc _ _ _ n a)
  refine ⟨x, by simpa [K, s] using hF.1 (hx 0), ?_⟩
  have hxy (n : ℕ) : F n (x⁻¹ * AlgHom.mapValue φ x) = F n y := by
    have h : F n (AlgHom.mapValue φ x) = F n (AlgHom.mapValue φ (s n).val) :=
      hF.2 (by simpa only [Subgroup.mem_comap, map_mul, map_inv] using hφK n (hF.1 (hx n)))
    rw [map_mul, map_inv, hx, h, ← map_inv, ← map_mul]
    exact hF.2 (s n).property
  generalize x⁻¹ * AlgHom.mapValue φ x = w at hxy
  refine ofConv_injective (IsAdicComplete.algHom_ext (maximalIdeal O) fun n ↦ AlgHom.ext fun a ↦ ?_)
  have h := congrArg ofConv (hxy n)
  rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply] at h
  exact Ideal.Quotient.eq.2 (Ideal.pow_le_pow_right n.le_succ
    (Ideal.Quotient.eq.1 (DFunLike.congr_fun h a)))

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
  let e := AlgHom.baseChangePointsMulEquiv (k := R) (K := k) (A := H) (R := ResidueField O)
  obtain ⟨x, hx⟩ := FiniteField.exists_inv_mul_frobeniusPoints_eq hH (e (AlgHom.mapValue r y))
  obtain ⟨z, hz⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := maximalIdeal O) (e.symm x).ofConv
  have hza (a : H) : residue O (z a) = (e.symm x).ofConv a := DFunLike.congr_fun hz a
  have hzx : AlgHom.mapValue r (toConv z) = e.symm x := by
    rw [AlgHom.mapValue_apply]
    exact ofConv_injective (AlgHom.ext hza)
  have hφz : AlgHom.mapValue r (AlgHom.mapValue φ (toConv z)) =
      e.symm (FiniteField.frobeniusPoints k 1 x) := by
    rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply]
    refine ofConv_injective (AlgHom.ext fun a ↦ (hφ (z a)).trans ?_)
    rw [hza]
    simp [e]
  have hzy : AlgHom.mapValue r ((toConv z)⁻¹ * AlgHom.mapValue φ (toConv z) * y⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, map_inv, hzx, hφz, ← map_inv, ← map_mul, hx,
      MulEquiv.symm_apply_apply, mul_inv_cancel]
  obtain ⟨w, -, hw⟩ := exists_inv_mul_mapValue_eq_of_mem (φ := φ) (y := y) (z := toConv z) h𝔪
    f.ne_zero (fun x ↦ by rw [hφ, Nat.card_eq_fintype_card, hf])
    (mem_congruenceSubgroup_iff.2 fun a ↦ by
      rw [AlgHom.mapValue_apply] at hzy
      rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
      exact DFunLike.congr_fun (congrArg ofConv hzy) a)
  exact ⟨w, hw⟩

end Connected

end TauCeti.HopfAlgebra
