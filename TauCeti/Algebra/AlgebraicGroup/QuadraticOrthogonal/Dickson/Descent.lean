/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Basic
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Congruence.Split
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.LocalHom

/-!
# The Dickson invariant of a quadratic form that splits after a faithfully flat extension

Let `R` be a commutative ring, `n ≥ 1` and `q` a quadratic form on `R^{2n}`. A matrix
`P ∈ GL_{2n}(A)` over an `R`-algebra `A` *splits* `q` when it carries `q_A` to the standard split
form `q_{2n}(x) = Σ_{i < n} x_i x_{2n-1-i}` (`QuadraticForm.IsSplitting`), and `q` is
*flat-locally split* when such a `P` exists over a faithfully flat `R`-algebra
(`QuadraticForm.IsFlatLocallySplit`). This file constructs the Dickson invariant
```text
D_q : O(q) → ℤ/2ℤ
```
of the orthogonal group scheme of a flat-locally split form, by descent from that of the split form
(`TauCeti.QuadraticOrthogonal.splitDicksonMap`).

If `P` splits `q` over `A`, a point `g` of `O(q)` with values in `A` gives the point `P g P⁻¹` of
`O(q_{2n})`, which has a Dickson invariant. A second matrix splitting `q` over `A` differs from `P`
by a point of `O(q_{2n})`, so it changes `P g P⁻¹` by a conjugation, and the Dickson invariant is a
homomorphism to a commutative group. Hence the Dickson invariant of `P g P⁻¹` does not depend on
`P`. Since `q` splits over a faithfully flat extension of the coordinate ring of `O(q)`, this
describes a unique homomorphism of group schemes, by faithfully flat descent
(`TauCeti.CommHopfAlgCat.exists_forall_mapDomain_eq_of_local`).

Nothing is assumed of `2`. The conjugation `g ↦ P g P⁻¹` is
`TauCeti.QuadraticOrthogonal.splitConj`.

## Main definitions

* `TauCeti.QuadraticOrthogonal.dicksonMap`: the coordinate morphism `O(ℤ/2ℤ) ⟶ O(O(q))` of the
  Dickson invariant.

## Main results

* `TauCeti.QuadraticOrthogonal.mapDomain_dicksonMap_eq_splitDicksonMap_splitConj`: over every
  `R`-algebra `A` over which some `P` splits `q`, the invariant `D_q(g)` is the Dickson invariant of
  `P g P⁻¹`.
* `TauCeti.QuadraticOrthogonal.eq_dicksonMap_of_forall_splitConj`: this property characterizes
  `D_q`.
* `TauCeti.QuadraticOrthogonal.dicksonMap_splitForm`: for the split form it is `splitDicksonMap`.
* `TauCeti.QuadraticOrthogonal.det_eq_one_sub_two_mul_dicksonMap_delta`: `det = (-1)^{D_q}`.
* `TauCeti.QuadraticOrthogonal.mapDomain_dicksonMap_eq_one_of_eq_scalar`: scalars in `O(q)` have
  trivial Dickson invariant.
* `TauCeti.QuadraticOrthogonal.exists_mapDomain_dicksonMap_eq_mapValue`: `D_q` is surjective
  locally for the faithfully flat topology.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §§C.2 and C.3, for the Dickson invariant of a
  nondegenerate quadratic space of even rank.
-/

public section

open CategoryTheory Matrix WithConv
open QuadraticForm (IsFlatLocallySplit IsSplitting isFlatLocallySplit_iff isSplitting_one)
open TauCeti.QuadraticForm (splitForm)
open scoped TensorProduct

namespace TauCeti.QuadraticOrthogonal

universe u v w

local notation "τ" => (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))

/-! ### The Dickson invariant over an algebra which splits the form -/

section Local

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] {q : QuadraticForm R (Fin (2 * n) → R)}
  {A : Type w} [CommRing A] [Algebra R A]

/-- The coordinate Hopf algebra of the constant group `ℤ/2ℤ`. -/
local notation3 "ℤ₂" => ConstantGroup.coordinateRing R (Multiplicative (ZMod 2))

/-- The Dickson invariant of `P g P⁻¹`, for a splitting `P` of `q` over `A`. -/
private noncomputable def localDickson {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P) :
    WithConv (coordinateHopfAlgebra R (2 * n) q →ₐ[R] A) →* WithConv (ℤ₂ →ₐ[R] A) :=
  (BialgHom.mapDomain (A := A) (splitDicksonMap R n).hom).comp (splitConj hP).toMonoidHom

private theorem localDickson_apply {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P)
    (p : WithConv (coordinateHopfAlgebra R (2 * n) q →ₐ[R] A)) :
    localDickson hP p = BialgHom.mapDomain (A := A) (splitDicksonMap R n).hom (splitConj hP p) :=
  rfl

/-- **Conjugation invariance**: the Dickson invariant of `P g P⁻¹` does not depend on the splitting
`P`. -/
private theorem localDickson_congr {P P' : GL (Fin (2 * n)) A} (hP : IsSplitting q P)
    (hP' : IsSplitting q P') (p : WithConv (coordinateHopfAlgebra R (2 * n) q →ₐ[R] A)) :
    localDickson hP p = localDickson hP' p := by
  -- `P' g P'⁻¹` is the conjugate of `P g P⁻¹` by the point `P' P⁻¹` of `O(q_{2n})`
  set s := (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A).symm
    ⟨P' * P⁻¹, hP.mul_inv_mem_pointsSubgroup hP'⟩
  have hs : splitConj hP' p * s = s * splitConj hP p := by
    refine (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A).injective (Subtype.ext ?_)
    rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, coe_pointsMulEquiv_splitConj,
      coe_pointsMulEquiv_splitConj, MulEquiv.apply_symm_apply]
    group
  set D := BialgHom.mapDomain (A := A) (splitDicksonMap R n).hom
  have hD : D (splitConj hP' p) * D s = D (splitConj hP p) * D s := by
    rw [← map_mul, hs, map_mul, mul_comm]
  -- instance search finds no cancellation on the points of `ℤ/2ℤ`, but `D s` is the image of a unit
  exact (((Group.isUnit s).map D).mul_right_cancel hD).symm

private theorem mapValue_localDickson {B : Type*} [CommRing B] [Algebra R B]
    {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P) (φ : A →ₐ[R] B)
    (p : WithConv (coordinateHopfAlgebra R (2 * n) q →ₐ[R] A)) :
    AlgHom.mapValue (H := ℤ₂) φ (localDickson hP p) =
      localDickson (hP.map φ) (AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) q) φ p) := by
  rw [localDickson_apply, localDickson_apply, ← mapValue_splitConj hP,
    BialgHom.mapDomain_mapValue_apply]

/-! ### Descent -/

variable (hq : IsFlatLocallySplit q)

/-- A faithfully flat `R`-algebra over which `q` splits. -/
private abbrev Cover : Type u := (isFlatLocallySplit_iff.mp hq).choose

private noncomputable instance : CommRing (Cover hq) :=
  (isFlatLocallySplit_iff.mp hq).choose_spec.choose

private noncomputable instance : Algebra R (Cover hq) :=
  (isFlatLocallySplit_iff.mp hq).choose_spec.choose_spec.choose

private instance : Module.FaithfullyFlat R (Cover hq) :=
  (isFlatLocallySplit_iff.mp hq).choose_spec.choose_spec.choose_spec.choose_spec.1

omit [NeZero n] in
/-- A splitting of `q` over the cover. -/
private theorem exists_isSplitting_cover_self :
    ∃ P : GL (Fin (2 * n)) (Cover hq), IsSplitting q P :=
  (isFlatLocallySplit_iff.mp hq).choose_spec.choose_spec.choose_spec.imp fun _ h ↦ h.2

omit [NeZero n] in
variable (A) in
/-- A splitting of `q` over the scalar extension of the cover to `A`. -/
private theorem exists_isSplitting_cover :
    ∃ P : GL (Fin (2 * n)) (A ⊗[R] Cover hq), IsSplitting q P :=
  ⟨_, (exists_isSplitting_cover_self hq).choose_spec.map Algebra.TensorProduct.includeRight⟩

include hq in
/-- The Dickson invariant exists: over an algebra which `P` splits, it is that of `P g P⁻¹`. -/
private theorem exists_dicksonMap :
    ∃ f : _root_.CommHopfAlgCat.of R ℤ₂ ⟶ coordinateHopfAlgebra R (2 * n) q,
      ∀ (A : Type u) [CommRing A] [Algebra R A]
        (p : WithConv (coordinateHopfAlgebra R (2 * n) q →ₐ[R] A)) (k : WithConv (ℤ₂ →ₐ[R] A)),
        (∃ (P : GL (Fin (2 * n)) A) (hP : IsSplitting q P), localDickson hP p = k) →
        BialgHom.mapDomain (A := A) f.hom p = k := by
  apply CommHopfAlgCat.exists_forall_mapDomain_eq_of_local
  · rintro A B _ _ _ _ φ p _ ⟨P, hP, rfl⟩
    exact ⟨_, hP.map φ, (mapValue_localDickson hP φ p).symm⟩
  · rintro A _ _ p _ _ ⟨P, hP, rfl⟩ ⟨P', hP', rfl⟩
    exact localDickson_congr hP hP' p
  · rintro A _ _ p p' _ _ ⟨P, hP, rfl⟩ ⟨P', hP', rfl⟩
    exact ⟨P, hP, by rw [map_mul, localDickson_congr hP hP' p']⟩
  · obtain ⟨P, hP⟩ := exists_isSplitting_cover (coordinateHopfAlgebra R (2 * n) q) hq
    exact ⟨coordinateHopfAlgebra R (2 * n) q ⊗[R] Cover hq, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, _, P, hP, rfl⟩

/-- **The Dickson invariant of the orthogonal group scheme of a flat-locally split form `q`** of
rank `2n ≥ 2`: the coordinate morphism `O(ℤ/2ℤ) ⟶ O(O(q))` of the homomorphism of group schemes
`D_q : O(q) → ℤ/2ℤ` descended from that of the split form. Over an algebra over which `P`
splits `q`, it is the Dickson invariant of `P g P⁻¹`
(`TauCeti.QuadraticOrthogonal.mapDomain_dicksonMap_eq_splitDicksonMap_splitConj`). -/
noncomputable def dicksonMap :
    _root_.CommHopfAlgCat.of R ℤ₂ ⟶ coordinateHopfAlgebra R (2 * n) q :=
  (exists_dicksonMap hq).choose

/-- **The Dickson invariant over an algebra which splits `q`**: if `P` splits `q` over `A`, then
`D_q(g)` is the Dickson invariant of the point `P g P⁻¹` of the split orthogonal group, for every
`A`-point `g` of `O(q)`. -/
theorem mapDomain_dicksonMap_eq_splitDicksonMap_splitConj {P : GL (Fin (2 * n)) A}
    (hP : IsSplitting q P)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    BialgHom.mapDomain (A := A) (dicksonMap hq).hom p =
      BialgHom.mapDomain (A := A) (splitDicksonMap R n).hom (splitConj hP p) := by
  -- over `A ⊗[R] Cover hq`, the point `p` is a specialization of the generic point, whose value
  -- algebra `H ⊗[R] Cover hq` lies in the universe of `R`
  let H := coordinateHopfAlgebra R (2 * n) q
  let ι : A →ₐ[R] A ⊗[R] Cover hq := IsScalarTower.toAlgHom R A _
  let p₀ : WithConv (H →ₐ[R] H ⊗[R] Cover hq) := toConv (IsScalarTower.toAlgHom R H _)
  let ψ : H ⊗[R] Cover hq →ₐ[R] A ⊗[R] Cover hq :=
    Algebra.TensorProduct.map p.ofConv (AlgHom.id R _)
  have hp : AlgHom.mapValue (H := H) ψ p₀ = AlgHom.mapValue (H := H) ι p := by
    rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply]
    refine congrArg toConv (AlgHom.ext fun x ↦ ?_)
    simp [ψ, ι, p₀, Algebra.TensorProduct.algebraMap_apply]
  obtain ⟨P₀, hP₀⟩ := exists_isSplitting_cover H hq
  apply AlgHom.mapValue_injective (H := ℤ₂) (φ := ι)
    (FaithfulSMul.algebraMap_injective A (A ⊗[R] Cover hq))
  rw [← localDickson_apply, mapValue_localDickson, ← BialgHom.mapDomain_mapValue_apply, ← hp,
    BialgHom.mapDomain_mapValue_apply, dicksonMap,
    (exists_dicksonMap hq).choose_spec _ p₀ _ ⟨P₀, hP₀, rfl⟩, mapValue_localDickson]
  exact localDickson_congr _ _ _

/-- **The Dickson invariant as an idempotent**: over an algebra over which `P` splits `q`, the
indicator function of the nontrivial element of `ℤ/2ℤ` pulls back along `D_q` to the Dickson
invariant of the orthogonal automorphism `P g P⁻¹` of the split even space. -/
theorem dicksonMap_delta_eq_splitEvenDickson {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    p.ofConv ((dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) =
      splitEvenDickson (splitPointsMulEquiv R n A (splitConj hP p)) := by
  rw [← splitDicksonMap_delta, ← BialgHom.mapDomain_apply_apply, ← BialgHom.mapDomain_apply_apply,
    mapDomain_dicksonMap_eq_splitDicksonMap_splitConj hq hP]

/-- **Characterization of the Dickson invariant**: `D_q` is the only homomorphism `O(q) → ℤ/2ℤ`
whose value on a point `g`, over any algebra over which some `P` splits `q`, is the Dickson
invariant of `P g P⁻¹`. In particular `D_q` does not depend on the cover used to define it. -/
theorem eq_dicksonMap_of_forall_splitConj
    (φ : _root_.CommHopfAlgCat.of R ℤ₂ ⟶ coordinateHopfAlgebra R (2 * n) q)
    (hφ : ∀ (A : Type u) [CommRing A] [Algebra R A] (P : GL (Fin (2 * n)) A) (hP : IsSplitting q P)
      (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
        (CommAlgCat.of R A)),
      BialgHom.mapDomain (A := A) φ.hom p =
        BialgHom.mapDomain (A := A) (splitDicksonMap R n).hom (splitConj hP p)) :
    φ = dicksonMap hq := by
  -- compare the two morphisms at the generic point, after the faithfully flat extension
  obtain ⟨P, hP⟩ := exists_isSplitting_cover (coordinateHopfAlgebra R (2 * n) q) hq
  exact CommHopfAlgCat.eq_of_mapDomain_toAlgHom_eq
    (B := coordinateHopfAlgebra R (2 * n) q ⊗[R] Cover hq) ((hφ _ P hP _).trans
      (mapDomain_dicksonMap_eq_splitDicksonMap_splitConj hq hP _).symm)

/-- For the split form, the descended Dickson invariant is
`TauCeti.QuadraticOrthogonal.splitDicksonMap`. -/
@[simp]
theorem dicksonMap_splitForm (h : IsFlatLocallySplit (splitForm R (2 * n))) :
    dicksonMap h = splitDicksonMap R n := by
  refine (eq_dicksonMap_of_forall_splitConj h _ fun A _ _ P hP p ↦ ?_).symm
  have h1 : splitConj (isSplitting_one (A := A)) p = p := by
    refine (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A).injective (Subtype.ext ?_)
    rw [coe_pointsMulEquiv_splitConj, one_mul, inv_one, mul_one]
  rw [← localDickson_apply hP, localDickson_congr hP isSplitting_one, localDickson_apply, h1]

/-! ### Determinant, kernel and local surjectivity -/

/-- **`det = (-1)^{D_q}` on `O(q)`**: the determinant of a point `g` of `O(q)` with values in any
`R`-algebra is `1 - 2 D_q(g)`. Nothing is assumed of `2`. -/
theorem det_eq_one_sub_two_mul_dicksonMap_delta
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    ((pointsMulEquiv R (2 * n) q A p : GL (Fin (2 * n)) A) :
        Matrix (Fin (2 * n)) (Fin (2 * n)) A).det =
      1 - 2 * p.ofConv
        ((dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) := by
  let ι : A →ₐ[R] A ⊗[R] Cover hq := IsScalarTower.toAlgHom R A _
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective A (A ⊗[R] Cover hq)
  obtain ⟨P, hP⟩ := exists_isSplitting_cover A hq
  apply hι
  have h := det_eq_one_sub_two_mul_splitDicksonMap_delta
    (splitConj hP (AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) q) ι p))
  rw [splitDicksonMap_delta, ← dicksonMap_delta_eq_splitEvenDickson hq hP,
    coe_pointsMulEquiv_splitConj, coe_pointsMulEquiv_mapValue] at h
  rw [map_sub, map_mul, map_one, map_ofNat]
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply] at h
  refine Eq.trans ?_ h
  rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj]
  exact AlgHom.map_det ι _

/-- **When `2` is invertible, `D_q` is determined by `det`**: `D_q(g) = (1 - det g) / 2`. -/
theorem dicksonMap_delta_eq_invOf_two_mul [Invertible (2 : A)]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    p.ofConv ((dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) =
      ⅟2 * (1 - ((pointsMulEquiv R (2 * n) q A p : GL (Fin (2 * n)) A) :
        Matrix (Fin (2 * n)) (Fin (2 * n)) A).det) := by
  rw [det_eq_one_sub_two_mul_dicksonMap_delta hq]
  simp

/-- A point of `O(q)` lies in the kernel of `D_q` exactly when its Dickson invariant is `0`. -/
theorem mapDomain_dicksonMap_eq_one_iff
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    BialgHom.mapDomain (A := A) (dicksonMap hq).hom p = 1 ↔
      p.ofConv ((dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) = 0 := by
  rw [ConstantGroup.zmodTwo_point_eq_one_iff, BialgHom.mapDomain_apply_apply]

/-- **Scalars in `O(q)` have trivial Dickson invariant**: a point of `O(q)` whose matrix is a scalar
lies in the kernel of `D_q`. Such a scalar has square `1`; over a ring in which `2` is not
invertible there can be more of them than `1` and `-1`. -/
theorem mapDomain_dicksonMap_eq_one_of_eq_scalar
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) {s : Aˣ}
    (hp : (pointsMulEquiv R (2 * n) q A p : GL (Fin (2 * n)) A) =
      GeneralLinearGroup.scalar (Fin (2 * n)) s) :
    BialgHom.mapDomain (A := A) (dicksonMap hq).hom p = 1 := by
  rw [mapDomain_dicksonMap_eq_one_iff]
  obtain ⟨P, hP⟩ := exists_isSplitting_cover A hq
  let ι : A →ₐ[R] A ⊗[R] Cover hq := IsScalarTower.toAlgHom R A _
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective A (A ⊗[R] Cover hq)
  apply hι
  have h := dicksonMap_delta_eq_splitEvenDickson hq hP
    (AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) q) ι p)
  -- a scalar matrix is its own conjugate by the splitting `P`
  have hconj : (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) (A ⊗[R] Cover hq)
      (splitConj hP (AlgHom.mapValue (H := coordinateHopfAlgebra R (2 * n) q) ι p)) :
        GL (Fin (2 * n)) (A ⊗[R] Cover hq)) =
      GeneralLinearGroup.scalar (Fin (2 * n)) (Units.map (ι : A →+* A ⊗[R] Cover hq) s) := by
    rw [coe_pointsMulEquiv_splitConj, coe_pointsMulEquiv_mapValue, hp,
      GeneralLinearGroup.map_scalar, ← GeneralLinearGroup.scalar_commute, mul_assoc,
      mul_inv_cancel, mul_one]
  rw [splitEvenDickson_eq_zero_of_eq_smul (s := ι s) _ fun v ↦ by
    rw [splitPointsMulEquiv_apply, hconj]
    simp, AlgHom.mapValue_apply] at h
  exact h.trans (map_zero ι).symm

/-- Over an algebra which splits `q`, every point of `ℤ/2ℤ` is a value of `D_q`. -/
theorem _root_.QuadraticForm.IsSplitting.mapDomain_dicksonMap_surjective
    {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P) :
    Function.Surjective (BialgHom.mapDomain (A := A) (dicksonMap hq).hom) := by
  intro x
  obtain ⟨y, rfl⟩ := mapDomain_splitDicksonMap_surjective (n := n) x
  exact ⟨(splitConj hP).symm y, by
    rw [mapDomain_dicksonMap_eq_splitDicksonMap_splitConj hq hP, MulEquiv.apply_symm_apply]⟩

/-- **`D_q` is surjective for the faithfully flat topology**: every point `x` of `ℤ/2ℤ` with values
in an `R`-algebra `A` is, over some faithfully flat `A`-algebra, a value of `D_q`. -/
theorem exists_mapDomain_dicksonMap_eq_mapValue (x : WithConv (ℤ₂ →ₐ[R] A)) :
    ∃ (B : Type max u w) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra A B)
      (_ : IsScalarTower R A B) (_ : Module.FaithfullyFlat A B)
      (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q)
        (CommAlgCat.of R B)),
      BialgHom.mapDomain (A := B) (dicksonMap hq).hom p =
        AlgHom.mapValue (H := ℤ₂) (IsScalarTower.toAlgHom R A B) x := by
  obtain ⟨P, hP⟩ := exists_isSplitting_cover A hq
  obtain ⟨p, hp⟩ := hP.mapDomain_dicksonMap_surjective hq
    (AlgHom.mapValue (H := ℤ₂) (IsScalarTower.toAlgHom R A (A ⊗[R] Cover hq)) x)
  exact ⟨A ⊗[R] Cover hq, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, p, hp⟩

end Local

end TauCeti.QuadraticOrthogonal
