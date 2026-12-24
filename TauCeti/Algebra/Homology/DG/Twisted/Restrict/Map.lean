/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Restrict
public import TauCeti.Algebra.Homology.DG.Twisted.RestrictedCoefficients

/-!
# Restricting twisting cocycles along a morphism of DG algebras

Let `f : A → B` be a morphism of differential graded algebras and `m` a twisting cocycle over `A`
on generators `P`. Restricting `m` to a set `S` of generators (`TauCeti.TwistingCocycle.restrict`)
commutes with pushing it forward along `f` (`TauCeti.TwistingCocycle.map`):
`(f ∘ m)|_S = f ∘ (m|_S)` (`TauCeti.TwistingCocycle.restrict_map`).

For a DG right module `M` over `B`, the twisted complex of `m` with coefficients in the restriction
of scalars `f^* M` is the twisted complex of `f ∘ m` with coefficients in `M`
(`TauCeti.TwistingCocycle.twistedCochainComplexRestrictScalarsObjIso`). This file shows that these
identifications, for `m` and for its restrictions, commute with the inclusion of a subcomplex
(`TauCeti.ContinuationCocycle.ofRestrict`) and with the projection onto a quotient complex
(`TauCeti.ContinuationCocycle.toRestrict`), once `(f ∘ m)|_S` and `f ∘ (m|_S)` are matched by the
Kronecker continuation cocycle between equal cocycles (`TauCeti.ContinuationCocycle.ofEq`). This is
what is needed to restrict to subcomplexes and quotient complexes a morphism of twisted complexes
that is a continuation map followed by such an identification of pulled-back coefficients.

## Main results

* `TauCeti.TwistingCocycle.map_m_eq_zero_of_forall_eq_zero`,
  `TauCeti.TwistingCocycle.map_m_eq_zero_of_forall_eq_zero'`: if `m` never leaves a set of
  generators, or never enters it from outside, neither does `f ∘ m`.
* `TauCeti.TwistingCocycle.restrict_map`: restriction commutes with pushing forward.
* `TauCeti.TwistingCocycle.map_restrict_eq`: the same, for a cocycle `m₁` with `f ∘ m = m₁`.
* `ofRestrict_continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv`, in
  `TauCeti.ContinuationCocycle`: the identifications of restricted coefficients commute with the
  inclusions of subcomplexes.
* `toRestrict_continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv`, in
  `TauCeti.ContinuationCocycle`: they commute with the projections onto quotient complexes.
* `ofRestrict_continuationHom_comp_twistedCochainComplexIsoOfMapEq_hom` and
  `toRestrict_continuationHom_comp_twistedCochainComplexIsoOfMapEq_hom`, in
  `TauCeti.ContinuationCocycle`: the same for the identifications through a given image cocycle
  (`TauCeti.TwistingCocycle.twistedCochainComplexIsoOfMapEq`).
-/

public section

open CategoryTheory

namespace TauCeti

universe uR uA uB uM uP

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {P : Type uP} [Fintype P] {ind : P → ℤ}
  (f : DGAlgHom hA hB) (m : TwistingCocycle 𝒜 dA P ind)

namespace TwistingCocycle

/-- If the twisted differential of `m` never leaves `S`, neither does that of its image under
`f`. -/
theorem map_m_eq_zero_of_forall_eq_zero {S : Set P} (hS : ∀ x y, x ∈ S → y ∉ S → m.m x y = 0) :
    ∀ x y, x ∈ S → y ∉ S → (m.map f).m x y = 0 :=
  fun x y hx hy ↦ by rw [map_m, hS x y hx hy, _root_.map_zero]

/-- If the twisted differential of `m` never enters `T` from outside, neither does that of its
image under `f`. -/
theorem map_m_eq_zero_of_forall_eq_zero' {T : Set P} (hT : ∀ x y, x ∉ T → y ∈ T → m.m x y = 0) :
    ∀ x y, x ∉ T → y ∈ T → (m.map f).m x y = 0 :=
  fun x y hx hy ↦ by rw [map_m, hT x y hx hy, _root_.map_zero]

/-- If no product `m x y * m y z` with `x, z ∈ S` passes outside `S`, the same holds for the
image of `m` under `f`. -/
theorem map_mul_eq_zero_of_mul_eq_zero {S : Set P}
    (hS : ∀ x y z, x ∈ S → z ∈ S → y ∉ S → m.m x y * m.m y z = 0) :
    ∀ x y z, x ∈ S → z ∈ S → y ∉ S → (m.map f).m x y * (m.map f).m y z = 0 :=
  fun x y z hx hz hy ↦ by rw [map_m, map_m, ← _root_.map_mul, hS x y z hx hz hy, _root_.map_zero]

/-- **Restriction commutes with pushing forward**: the restriction to `S` of the image of `m`
under `f` is the image under `f` of the restriction of `m` to `S`. -/
theorem restrict_map (S : Set P) [DecidablePred (· ∈ S)]
    (hS : ∀ x y z, x ∈ S → z ∈ S → y ∉ S → m.m x y * m.m y z = 0) :
    (m.map f).restrict S (m.map_mul_eq_zero_of_mul_eq_zero f hS) = (m.restrict S hS).map f :=
  ext fun x y ↦ by simp only [restrict_m, map_m]

variable {m} {m₁ : TwistingCocycle ℬ dB P ind}

/-- If `m₁` is the image of `m` under `f`, the restriction of `m₁` to a set `S` of generators is the
image of the restriction of `m`. -/
theorem map_restrict_eq (e : m.map f = m₁) (S : Set P) [DecidablePred (· ∈ S)]
    (hS : ∀ x y z, x ∈ S → z ∈ S → y ∉ S → m.m x y * m.m y z = 0)
    (hS₁ : ∀ x y z, x ∈ S → z ∈ S → y ∉ S → m₁.m x y * m₁.m y z = 0) :
    (m.restrict S hS).map f = m₁.restrict S hS₁ := by
  subst e
  exact (m.restrict_map f S hS).symm

end TwistingCocycle

namespace ContinuationCocycle

variable [DecidableEq P] (M : DGRightModuleCat.{uR, uB, uM} hB)

/-- **The identifications of restricted coefficients commute with the inclusions of subcomplexes.**
For a set `S` of generators which `m` never leaves, the inclusion of the twisted complex of
`(f ∘ m)|_S` with coefficients `M`, followed by the identification of the twisted complex of
`f ∘ m` with that of `m` with coefficients `f^* M`, is the identification of `(f ∘ m)|_S` with
`f ∘ (m|_S)` (`TauCeti.TwistingCocycle.restrict_map`), then of its twisted complex with that of
`m|_S` with coefficients `f^* M`, followed by the inclusion of the latter. -/
@[reassoc]
theorem ofRestrict_continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv
    (S : Set P) [DecidablePred (· ∈ S)] (hS : ∀ x y, x ∈ S → y ∉ S → m.m x y = 0) :
    (ofRestrict (m.map f) hB.map_one_eq_zero S
        (m.map_m_eq_zero_of_forall_eq_zero f hS)).continuationHom M.isDGRightModule ≫
        (m.twistedCochainComplexRestrictScalarsObjIso f M).inv =
      (ofEq hB.map_one_eq_zero
          (m.restrict_map f S (m.mul_eq_zero_of_forall_eq_zero hS))).continuationHom
          M.isDGRightModule ≫
        (TwistingCocycle.twistedCochainComplexRestrictScalarsObjIso f
          (m.restrict S (m.mul_eq_zero_of_forall_eq_zero hS)) M).inv ≫
        (ofRestrict m hA.map_one_eq_zero S hS).continuationHom
          ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule := by
  rw [← continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv, ← Category.assoc,
    ← continuationHom_comp]
  congr 2
  ext x y
  have h₁ : ∀ i j, (ofEq hB.map_one_eq_zero
      (m.restrict_map f S (m.mul_eq_zero_of_forall_eq_zero hS))).ν i j = if i = j then 1 else 0 :=
    fun i j ↦ by rw [ofEq_ν, Matrix.one_apply]
  simp only [comp_ν, Matrix.mul_apply, Matrix.of_apply, h₁, map_ν, ofRestrict_ν, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, apply_ite f, map_one]
  rw [_root_.map_zero]

/-- **The identifications of restricted coefficients commute with the projections onto quotient
complexes.** For a set `T` of generators which `m` never enters from outside, the projection of the
twisted complex of `f ∘ m` with coefficients `M` onto that of `(f ∘ m)|_T`, followed by the
identification of `(f ∘ m)|_T` with `f ∘ (m|_T)` (`TauCeti.TwistingCocycle.restrict_map`) and of its
twisted complex with that of `m|_T` with coefficients `f^* M`, is the identification of the twisted
complex of `f ∘ m` with that of `m` with coefficients `f^* M`, followed by the projection. -/
@[reassoc]
theorem toRestrict_continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv
    (T : Set P) [DecidablePred (· ∈ T)] (hT : ∀ x y, x ∉ T → y ∈ T → m.m x y = 0) :
    (toRestrict (m.map f) hB.map_one_eq_zero T
        (m.map_m_eq_zero_of_forall_eq_zero' f hT)).continuationHom M.isDGRightModule ≫
        (ofEq hB.map_one_eq_zero
          (m.restrict_map f T (m.mul_eq_zero_of_forall_eq_zero' hT))).continuationHom
          M.isDGRightModule ≫
        (TwistingCocycle.twistedCochainComplexRestrictScalarsObjIso f
          (m.restrict T (m.mul_eq_zero_of_forall_eq_zero' hT)) M).inv =
      (m.twistedCochainComplexRestrictScalarsObjIso f M).inv ≫
        (toRestrict m hA.map_one_eq_zero T hT).continuationHom
          ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule := by
  rw [← continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv, ← Category.assoc,
    ← continuationHom_comp]
  congr 2
  ext x y
  have h₁ : ∀ i j, (ofEq hB.map_one_eq_zero
      (m.restrict_map f T (m.mul_eq_zero_of_forall_eq_zero' hT))).ν i j = if i = j then 1 else 0 :=
    fun i j ↦ by rw [ofEq_ν, Matrix.one_apply]
  simp only [comp_ν, Matrix.mul_apply, Matrix.of_apply, h₁, map_ν, toRestrict_ν, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, apply_ite f, map_one]
  rw [_root_.map_zero]

end ContinuationCocycle

namespace ContinuationCocycle

variable {m} {m₁ : TwistingCocycle ℬ dB P ind} [DecidableEq P] (e : m.map f = m₁)
  (M : DGRightModuleCat.{uR, uB, uM} hB)

/-- Reading restricted coefficients through an image cocycle commutes with the inclusions of
subcomplexes: both are extension by zero of the underlying functions. -/
@[reassoc]
theorem ofRestrict_continuationHom_comp_twistedCochainComplexIsoOfMapEq_hom (S : Set P)
    [DecidablePred (· ∈ S)] (hS : ∀ x y, x ∈ S → y ∉ S → m.m x y = 0)
    (hS₁ : ∀ x y, x ∈ S → y ∉ S → m₁.m x y = 0) :
    (ofRestrict m hA.map_one_eq_zero S hS).continuationHom
          ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule ≫
        (TwistingCocycle.twistedCochainComplexIsoOfMapEq f e M).hom =
      (TwistingCocycle.twistedCochainComplexIsoOfMapEq f
          (TwistingCocycle.map_restrict_eq f e S (m.mul_eq_zero_of_forall_eq_zero hS)
            (m₁.mul_eq_zero_of_forall_eq_zero hS₁)) M).hom ≫
        (ofRestrict m₁ hB.map_one_eq_zero S hS₁).continuationHom M.isDGRightModule :=
  TwistingCocycle.twistedCochainComplex_hom_ext _ _ fun n a ↦ by
    funext y
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfMapEq_hom_f,
      continuationHom_f_apply, continuationMap_ofRestrict_apply]
    split_ifs
    · rfl
    · exact _root_.map_zero _

/-- Reading restricted coefficients through an image cocycle commutes with the projections onto
quotient complexes: both are restriction of the underlying functions. -/
@[reassoc]
theorem toRestrict_continuationHom_comp_twistedCochainComplexIsoOfMapEq_hom (T : Set P)
    [DecidablePred (· ∈ T)] (hT : ∀ x y, x ∉ T → y ∈ T → m.m x y = 0)
    (hT₁ : ∀ x y, x ∉ T → y ∈ T → m₁.m x y = 0) :
    (toRestrict m hA.map_one_eq_zero T hT).continuationHom
          ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule ≫
        (TwistingCocycle.twistedCochainComplexIsoOfMapEq f
          (TwistingCocycle.map_restrict_eq f e T (m.mul_eq_zero_of_forall_eq_zero' hT)
            (m₁.mul_eq_zero_of_forall_eq_zero' hT₁)) M).hom =
      (TwistingCocycle.twistedCochainComplexIsoOfMapEq f e M).hom ≫
        (toRestrict m₁ hB.map_one_eq_zero T hT₁).continuationHom M.isDGRightModule :=
  TwistingCocycle.twistedCochainComplex_hom_ext _ _ fun n a ↦ by
    funext y
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfMapEq_hom_f,
      continuationHom_f_apply, continuationMap_toRestrict_apply]

end ContinuationCocycle

end TauCeti
