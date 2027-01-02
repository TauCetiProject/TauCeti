/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Divisible
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CentralPushout.Hom
public import TauCeti.Algebra.AlgebraicGroup.Product
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.ComoduleAlgebra
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Points
import TauCeti.Algebra.AlgebraicGroup.Product.CentralPoint
import TauCeti.Algebra.DirectSum.HomogeneousExtend
import TauCeti.GroupTheory.Divisible.Extension
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Points of `(G × D(Y)) / D(X)`

Let `D(X) → G = Spec H` be a central homomorphism with coordinate map `ε`, let `p : Y → X` be a
surjective homomorphism of commutative groups, and let `(G × D(Y)) / D(X)` be the affine group with
coordinate ring `TauCeti.DiagonalizableGroup.centralPushout`. For a commutative algebra `A` over
the base ring, a point `g ∈ G(A)` and a character `χ : Y → Aˣ`, that is, a point of `D(Y)`, have a
class `[(g, χ)]` in the `A`-points of the quotient. This file determines when a class is trivial,
which points are classes, and the kernel of the homomorphism to `D(Z)` given by an exact sequence
`Z → Y → X → 1`. Not every point of the quotient is a class for general `A`, but every point is if
the group `Aˣ` is divisible, for example if `A` is an algebraically closed field.

## Main definitions

* `TauCeti.DiagonalizableGroup.CentralPushout.mk`: the class `[(g, χ)]`.

## Main results

* `TauCeti.DiagonalizableGroup.CentralPushout.mk_eq_one_iff`: `[(g, χ)]` is trivial exactly when
  `(g, χ)` is the image of a point of `D(X)`.
* `TauCeti.DiagonalizableGroup.CentralPushout.isCentralPoint_inr` and
  `TauCeti.DiagonalizableGroup.CentralPushout.isCentralPoint_mk_one_mk`: `D(Y)` is central in the
  quotient.
* `TauCeti.DiagonalizableGroup.CentralPushout.range_mapDomain_inl`: `G(A)` is the kernel of the
  homomorphism from the points of the quotient to `D(Z)(A)`.
* `TauCeti.DiagonalizableGroup.CentralPushout.exists_mk_eq_iff`: a point of the quotient is a class
  `[(g, χ)]` exactly when its image in `D(Z)(A)` lifts to `D(Y)(A)`.
* `TauCeti.DiagonalizableGroup.CentralPushout.mk_surjective`: if `Aˣ` is divisible, every point is a
  class.
* `TauCeti.DiagonalizableGroup.CentralPushout.mapValue_mk`: classes are natural in the value
  algebra.
* `TauCeti.DiagonalizableGroup.CentralPushout.mapDomain_map_mk`: a homomorphism `f : G' → G` under
  `D(X)` sends the class of `(g, χ)` to the class of `(f g, χ)`.
* `TauCeti.DiagonalizableGroup.CentralPushout.pointsAction_mapAut_mk`: an action on `G` that fixes
  `D(X)` acts on classes through the first component.

## References

* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §5.3.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti.DiagonalizableGroup.CentralPushout

universe u v w x

variable {R : Type u} {Y : Type w} {X : Type x} [CommRing R] [CommGroup X] [CommGroup Y]
  {p : Y →* X}

section Points

variable {H : Type v} [CommRing H] [HopfAlgebra R H] [Module.Flat R H]
  {ε : H →ₐc[R] MonoidAlgebra R X}
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom)) (hp : Function.Surjective p)
  {A : Type*} [CommRing A] [Algebra R A]

variable {hε hp} in
/-- Two points of `(G × D(Y)) / D(X)` are equal if they have the same values at the functions
`h ⊗ y`. -/
theorem points_ext {q q' : WithConv (centralPushout hε hp →ₐ[R] A)}
    (h : ∀ y h, q.ofConv (ofWeight hε hp y h) = q'.ofConv (ofWeight hε hp y h)) : q = q' :=
  ofConv_injective <| AlgHom.toLinearMap_injective <| linearMap_ext hε hp fun y b ↦ by
    simpa using h y b

/-- The class of `(g, χ)` in the points of `(G × D(Y)) / D(X)`, for a point `g` of `G` and a point
of `D(Y)`, given as a character `χ` of `Y`. -/
noncomputable def mk :
    WithConv (H →ₐ[R] A) × (Y →* Aˣ) →* WithConv (centralPushout hε hp →ₐ[R] A) :=
  (BialgHom.mapDomain (ι hε hp)).comp <|
    (AffineGroup.Product.pointsMulEquiv (R := R) (H₁ := H) (H₂ := MonoidAlgebra R Y)
      (A := A)).symm.toMonoidHom.comp <|
        (MonoidHom.id _).prodMap (pointsMulEquiv (R := R) (A := A) (G := Y)).symm.toMonoidHom

/-- The class of `(g, χ)` is the image of the point `(g, χ)` of `G × D(Y)` under the projection. -/
theorem mk_apply (x : WithConv (H →ₐ[R] A) × (Y →* Aˣ)) :
    mk hε hp x = BialgHom.mapDomain (ι hε hp)
      (AffineGroup.Product.pointsMulEquiv.symm (x.1, pointsMulEquiv.symm x.2)) :=
  (rfl)

-- The simp lemmas below on images under `BialgHom.mapDomain` have priority `high`: otherwise the
-- general simp lemma `BialgHom.mapDomain_apply` rewrites their left sides first.
/-- The homomorphism out of `(G × D(Y)) / D(X)` given by a homomorphism out of `G × D(Y)` has the
same value at the class of `(g, χ)` as the latter at `(g, χ)`. -/
@[simp high]
theorem mapDomain_lift_mk {B : Type*} [Semiring B] [Bialgebra R B]
    (f : B →ₐc[R] H ⊗[R] MonoidAlgebra R Y)
    (hf : (antidiagonal ε p).comp f =
      (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp (Bialgebra.counitBialgHom R B))
    (x : WithConv (H →ₐ[R] A) × (Y →* Aˣ)) :
    BialgHom.mapDomain (lift hε hp f hf) (mk hε hp x) = BialgHom.mapDomain f
      (AffineGroup.Product.pointsMulEquiv.symm (x.1, pointsMulEquiv.symm x.2)) := by
  rw [mk_apply, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ι_comp_lift]

/-- The value of the function `h ⊗ y` at the class of `(g, χ)` is `h(g) * χ(y)`. -/
@[simp]
theorem mk_ofWeight (x : WithConv (H →ₐ[R] A) × (Y →* Aˣ)) (y : Y)
    (h : weightSpace H ε.toCoalgHom (p y)) :
    (mk hε hp x).ofConv (ofWeight hε hp y h) = x.1.ofConv h * x.2 y := by
  simp [mk, BialgHom.mapDomain_apply]

/-- The homomorphism `G → (G × D(Y)) / D(X)` sends `g` to the class of `(g, 1)`. -/
@[simp high]
theorem mapDomain_inl (g : WithConv (H →ₐ[R] A)) :
    BialgHom.mapDomain (inl hε hp) g = mk hε hp (g, 1) := by
  rw [inl_def, AffineGroup.Product.mapDomain_projectLeft_comp, mk_apply, map_one]

/-- The homomorphism `D(Y) → (G × D(Y)) / D(X)` sends `t` to the class of `(1, t)`. -/
@[simp high]
theorem mapDomain_inr (t : WithConv (MonoidAlgebra R Y →ₐ[R] A)) :
    BialgHom.mapDomain (inr hε hp) t = mk hε hp (1, pointsMulEquiv t) := by
  rw [inr_def, AffineGroup.Product.mapDomain_projectRight_comp, mk_apply,
    MulEquiv.symm_apply_apply]

/-- The homomorphism `D(Y) → (G × D(Y)) / D(X)` is central. -/
theorem isCentralPoint_inr : HopfAlgebra.IsCentralPoint (toConv (inr hε hp).toAlgHom) := by
  have h : HopfAlgebra.IsCentralPoint
      (toConv (TauCeti.Bialgebra.TensorProduct.projectRight
        (R := R) (H₁ := H) (H₂ := MonoidAlgebra R Y)).toAlgHom) := by
    rw [HopfAlgebra.isCentralPoint_tensorProduct_iff]
    refine ⟨?_, HopfAlgebra.isCentralPoint_of_isCocomm _⟩
    convert HopfAlgebra.isCentralPoint_one using 1
    exact ofConv_injective (AlgHom.ext fun h ↦ by
      simp [BialgHom.mapDomain_apply, Algebra.algebraMap_eq_smul_one])
  convert h.mapDomain_of_injective (ι_injective hε hp) using 1
  rw [BialgHom.mapDomain_apply, inr_def, BialgHom.comp_toAlgHom, ofConv_toConv]

/-- The class of `(1, χ)` is central. -/
theorem isCentralPoint_mk_one_mk (χ : Y →* Aˣ) :
    HopfAlgebra.IsCentralPoint (mk hε hp (1, χ)) := by
  have h := (isCentralPoint_inr hε hp).mapValue (point χ)
  convert h using 1
  obtain ⟨t, rfl⟩ := (pointsMulEquiv (R := R)).surjective χ
  rw [← mapDomain_inr, BialgHom.mapDomain_apply, AlgHom.mapValue_apply, ofConv_toConv,
    pointsMulEquiv_apply, point_charOfPoint]

/-- The class of `(g, χ)` is the product of the classes of `(g, 1)` and `(1, χ)`. -/
theorem mk_eq_mk_mk_one_mul_mk_one_mk (g : WithConv (H →ₐ[R] A)) (χ : Y →* Aˣ) :
    mk hε hp (g, χ) = mk hε hp (g, 1) * mk hε hp (1, χ) := by
  rw [← map_mul, Prod.mk_mul_mk, mul_one]
  congr 2
  ext; simp

/-- The class of `(g, χ)` is natural in the value algebra. -/
@[simp high]
theorem mapValue_mk {B : Type*} [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (x : WithConv (H →ₐ[R] A) × (Y →* Aˣ)) :
    AlgHom.mapValue f (mk hε hp x) =
      mk hε hp (AlgHom.mapValue f x.1, (Units.map (f : A →* B)).comp x.2) :=
  points_ext fun y h ↦ by simp [AlgHom.mapValue_apply]

/-- **The class of `(g, χ)` is trivial exactly when `(g, χ)` lies in the subgroup `D(X)`**, that is,
if there is a point `ξ` of `D(X)` such that `g` is the image of `ξ` and `χ` is the inverse of
`ξ ∘ p`. -/
theorem mk_eq_one_iff {g : WithConv (H →ₐ[R] A)} {χ : Y →* Aˣ} :
    mk hε hp (g, χ) = 1 ↔
      ∃ ξ : X →* Aˣ, g = BialgHom.mapDomain ε (pointsMulEquiv.symm ξ) ∧ χ = (ξ.comp p)⁻¹ := by
  classical
  have hξ (ξ : X →* Aˣ) {x : X} {a : H} (ha : a ∈ weightSpace H ε.toCoalgHom x) :
      (BialgHom.mapDomain ε (pointsMulEquiv.symm ξ)).ofConv a =
        algebraMap R A (Coalgebra.counit (R := R) a) * ξ x := by
    rw [ofConv_mapDomain_of_mem_weightSpace ε _ ha, Algebra.smul_def, ← pointsMulEquiv_apply,
      MulEquiv.apply_symm_apply]
  constructor
  · intro h
    have key (y : Y) (a : H) (ha : a ∈ weightSpace H ε.toCoalgHom (p y)) :
        g.ofConv a * χ y = algebraMap R A (Coalgebra.counit (R := R) a) := by
      simpa [AlgHom.convOne_apply] using
        congrArg (fun q ↦ q.ofConv (ofWeight hε hp y ⟨a, ha⟩)) (h.trans (map_one (mk hε hp)).symm)
    have hker : p.ker ≤ χ⁻¹.ker := fun y hy ↦ by
      simpa using key y 1 ((MonoidHom.mem_ker.mp hy).symm ▸ one_mem_weightSpace ε)
    let ξ : X →* Aˣ := p.liftOfSurjective hp ⟨χ⁻¹, hker⟩
    have hξp (y : Y) : ξ (p y) = (χ y)⁻¹ := p.liftOfRightInverse_comp_apply _ _ ⟨χ⁻¹, hker⟩ y
    refine ⟨ξ, ofConv_injective <| AlgHom.toLinearMap_injective ?_, MonoidHom.ext fun y ↦ ?_⟩
    · refine Submodule.hom_ext_of_iSup_eq_top
        (isInternal_weightSpace H ε.toCoalgHom).submodule_iSup_eq_top fun x a ha ↦ ?_
      obtain ⟨y, rfl⟩ := hp x
      refine .trans ?_ (hξ ξ ha).symm
      rw [hξp, ← key y a ha, Units.mul_inv_cancel_right, AlgHom.toLinearMap_apply]
    · simp [hξp]
  · rintro ⟨ξ, rfl, rfl⟩
    rw [← map_one (mk hε hp)]
    refine points_ext fun y h ↦ ?_
    rw [mk_ofWeight, hξ ξ h.property]
    simp [AlgHom.convOne_apply]

/-! ### The homomorphism to `D(Z)` -/

variable {Z : Type*} [Group Z] {j : Z →* Y} (hj : p.comp j = 1)

/-- The homomorphism `(G × D(Y)) / D(X) → D(Z)` sends the class of `(g, χ)` to `χ ∘ j`. -/
@[simp high]
theorem mapDomain_toDiagonalizable_mk (x : WithConv (H →ₐ[R] A) × (Y →* Aˣ)) :
    BialgHom.mapDomain (toDiagonalizable hε hp hj) (mk hε hp x) =
      (pointsMulEquiv (R := R)).symm (x.2.comp j) := by
  rw [MulEquiv.eq_symm_apply]
  ext z
  simp [BialgHom.mapDomain_apply]

/-- If `Z → Y → X` is exact, a point of `(G × D(Y)) / D(X)` that is trivial in `D(Z)` is a point of
`G`. -/
theorem exists_mapDomain_inl_eq (hjp : p.ker ≤ j.range)
    {q : WithConv (centralPushout hε hp →ₐ[R] A)}
    (hq : BialgHom.mapDomain (toDiagonalizable hε hp hj) q = 1) :
    ∃ g, BialgHom.mapDomain (inl hε hp) g = q := by
  classical
  -- The point `q` takes the same values at `h ⊗ y` and `h ⊗ y'`.
  have hq₁ (y y' : Y) (hy : p y = p y') (a : H) (ha : a ∈ weightSpace H ε.toCoalgHom (p y))
      (ha' : a ∈ weightSpace H ε.toCoalgHom (p y')) :
      q.ofConv (ofWeight hε hp y ⟨a, ha⟩) = q.ofConv (ofWeight hε hp y' ⟨a, ha'⟩) := by
    obtain ⟨z, hz⟩ := hjp (show y * y'⁻¹ ∈ p.ker by simp [hy])
    have h₁ : q.ofConv (toDiagonalizable hε hp hj (MonoidAlgebra.single z 1)) = 1 := by
      simpa [BialgHom.mapDomain_apply, AlgHom.convOne_apply] using
        congrArg (fun q ↦ q.ofConv (MonoidAlgebra.single z 1)) hq
    have h₂ : ofWeight hε hp y ⟨a, ha⟩ =
        toDiagonalizable hε hp hj (MonoidAlgebra.single z 1) * ofWeight hε hp y' ⟨a, ha'⟩ :=
      ι_injective hε hp <| by simp [hz]
    rw [h₂, map_mul, h₁, one_mul]
  -- The linear section `h ↦ h ⊗ s x`, for `h` of weight `x`, of the restriction to `G`.
  choose s hs using id hp
  let := (isInternal_weightSpace H ε.toCoalgHom).chooseDecomposition
  let S : H →ₗ[R] centralPushout hε hp :=
    _root_.DirectSum.homogeneousExtend (weightSpace H ε.toCoalgHom) fun x ↦
      (ofWeight hε hp (s x)).comp (Submodule.inclusion (by rw [hs]))
  have hS (x : X) (a : H) (ha : a ∈ weightSpace H ε.toCoalgHom x) :
      S a = ofWeight hε hp (s x) ⟨a, by rwa [hs]⟩ := by
    rw [_root_.DirectSum.homogeneousExtend_of_mem _ _ ha, LinearMap.comp_apply,
      Submodule.inclusion_apply]
  -- The point `q` is unchanged by the section, so it factors through the restriction to `G`.
  have hqS : q.ofConv.toLinearMap ∘ₗ S ∘ₗ (inl hε hp : centralPushout hε hp →ₗ[R] H) =
      q.ofConv.toLinearMap := linearMap_ext hε hp fun y h ↦ by
    have := hS (p y) h h.property
    simpa [this] using hq₁ _ _ (hs (p y)) h _ h.property
  have hker : RingHom.ker (inl hε hp).toAlgHom.toRingHom ≤ RingHom.ker q.ofConv.toRingHom :=
    fun u hu ↦ by
      have hu' : inl hε hp u = 0 := RingHom.mem_ker.mp hu
      have := LinearMap.congr_fun hqS u
      simpa [hu'] using this.symm
  refine ⟨toConv (AlgHom.liftOfSurjective _ (inl_surjective hε hp) _ hker), ?_⟩
  rw [BialgHom.mapDomain_apply]
  exact ofConv_injective (AlgHom.liftOfSurjective_comp ..)

/-- **`G(A)` is the kernel of the homomorphism from the points of `(G × D(Y)) / D(X)` to the points
of `D(Z)`**, if `Z → Y → X` is exact. -/
theorem range_mapDomain_inl (hjp : p.ker ≤ j.range) :
    (BialgHom.mapDomain (A := A) (inl hε hp)).range =
      (BialgHom.mapDomain (toDiagonalizable hε hp hj)).ker := by
  refine le_antisymm ?_ fun q hq ↦ exists_mapDomain_inl_eq hε hp hj hjp hq
  rintro _ ⟨g, rfl⟩
  rw [MonoidHom.mem_ker, mapDomain_inl, mapDomain_toDiagonalizable_mk, MonoidHom.one_comp, map_one]

/-- A point of `(G × D(Y)) / D(X)` is the class of a pair `(g, χ)` exactly when its image in `D(Z)`
lifts to `D(Y)`, if `Z → Y → X` is exact. -/
theorem exists_mk_eq_iff (hjp : p.ker ≤ j.range) {q : WithConv (centralPushout hε hp →ₐ[R] A)} :
    (∃ x, mk hε hp x = q) ↔ ∃ χ : Y →* Aˣ,
      pointsMulEquiv (BialgHom.mapDomain (toDiagonalizable hε hp hj) q) = χ.comp j := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.2, by rw [mapDomain_toDiagonalizable_mk, MulEquiv.apply_symm_apply]⟩
  · rintro ⟨χ, hχ⟩
    obtain ⟨g, hg⟩ := exists_mapDomain_inl_eq hε hp hj hjp (q := q * (mk hε hp (1, χ))⁻¹) <| by
      rw [← map_eq_one_iff (pointsMulEquiv (R := R) (A := A) (G := Z)) pointsMulEquiv.injective,
        map_mul, map_inv, map_mul, map_inv, hχ, mapDomain_toDiagonalizable_mk,
        MulEquiv.apply_symm_apply, mul_inv_cancel]
    refine ⟨(g, 1) * (1, χ), ?_⟩
    rw [map_mul, ← mapDomain_inl, hg, inv_mul_cancel_right]

/-- **Every point of `(G × D(Y)) / D(X)` with values in `A` is the class of a pair if the group `Aˣ`
is divisible**, for example if `A` is an algebraically closed field. -/
theorem mk_surjective [IsRootableBy Aˣ ℕ] : Function.Surjective (mk (A := A) hε hp) := by
  intro q
  have hj : p.comp p.ker.subtype = 1 := MonoidHom.ext fun z ↦ z.property
  obtain ⟨χ, hχ⟩ := MonoidHom.exists_comp_eq_of_injective_of_isRootableBy
    p.ker.subtype_injective
    (pointsMulEquiv (BialgHom.mapDomain (toDiagonalizable hε hp hj) q))
  exact (exists_mk_eq_iff hε hp hj p.ker.range_subtype.ge).mpr ⟨χ, hχ.symm⟩

end Points

section Map

variable {H H' : Type*} [CommRing H] [HopfAlgebra R H] [Module.Flat R H]
  [CommRing H'] [HopfAlgebra R H'] [Module.Flat R H']
  {ε : H →ₐc[R] MonoidAlgebra R X} {ε' : H' →ₐc[R] MonoidAlgebra R X}
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom))
  (hε' : HopfAlgebra.IsCentralPoint (toConv ε'.toAlgHom))
  (hp : Function.Surjective p) {A : Type*} [CommRing A] [Algebra R A]

/-- The homomorphism `(G' × D(Y)) / D(X) → (G × D(Y)) / D(X)` given by a homomorphism `G' → G` under
`D(X)` acts on the class of `(g, χ)` through `g`. -/
@[simp high]
theorem mapDomain_map_mk (f : H →ₐc[R] H') (hf : ε'.comp f = ε)
    (x : WithConv (H' →ₐ[R] A) × (Y →* Aˣ)) :
    BialgHom.mapDomain (map hε hε' hp f hf) (mk hε' hp x) =
      mk hε hp (BialgHom.mapDomain f x.1, x.2) :=
  points_ext fun y h ↦ by simp [BialgHom.mapDomain_apply]

end Map

section Action

variable {H : CommHopfAlgCat.{v} R} [Module.Flat R H] {ε : H →ₐc[R] MonoidAlgebra R X}
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom)) (hp : Function.Surjective p)
  {W : Type*} [Group W] (σ : W →* Aut H) (hσ : ∀ w, ε.comp (σ w).asIso.hom.hom = ε)
  {A : Type*} [CommRing A] [Algebra R A]

/-- An action on `G` that fixes `D(X)` acts on the class of `(g, χ)` through `g`. -/
@[simp]
theorem pointsAction_mapAut_mk (w : W) (x : WithConv (H →ₐ[R] A) × (Y →* Aˣ)) :
    CommHopfAlgCat.pointsAction (mapAut hε hp σ hσ) A w (mk hε hp x) =
      mk hε hp (CommHopfAlgCat.pointsAction σ A w x.1, x.2) := by
  rw [CommHopfAlgCat.pointsAction_apply, CommHopfAlgCat.pointsAction_apply, ← map_inv, ← map_inv,
    mapAut_apply_asIso_hom_hom, mapDomain_map_mk]

/-- The homomorphism `(G × D(Y)) / D(X) → D(Z)` is invariant under an action on `G` that fixes
`D(X)`. -/
@[simp high]
theorem mapDomain_toDiagonalizable_pointsAction_mapAut {Z : Type*} [Monoid Z] {j : Z →* Y}
    (hj : p.comp j = 1) (w : W) (q : WithConv (centralPushout hε hp →ₐ[R] A)) :
    BialgHom.mapDomain (toDiagonalizable hε hp hj)
      (CommHopfAlgCat.pointsAction (mapAut hε hp σ hσ) A w q) =
        BialgHom.mapDomain (toDiagonalizable hε hp hj) q := by
  rw [CommHopfAlgCat.pointsAction_apply, ← map_inv, mapAut_apply_asIso_hom_hom,
    ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, map_comp_toDiagonalizable]

end Action

end TauCeti.DiagonalizableGroup.CentralPushout
