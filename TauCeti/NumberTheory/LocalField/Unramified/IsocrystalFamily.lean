/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FrobeniusTorsor.Trivial
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange
public import TauCeti.Algebra.Category.CommAlgCat.Perfect
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet
public import TauCeti.NumberTheory.LocalField.Unramified.RamifiedWittVector
public import TauCeti.RingTheory.WittVector.Ramified.Functor

import TauCeti.Algebra.Algebra.Equiv
import TauCeti.CategoryTheory.Functor.Basic
import TauCeti.RingTheory.Perfect.Basic

/-!
# Families of `G`-isocrystals

Let `E` be a nonarchimedean local field with uniformizer `π` and residue field `𝔽_q`, and let `G` be
an affine group over `E` with coordinate ring `H`. For a perfect `𝔽_q`-algebra `R` let
`L_R = E ⊗ W_π(R)`, the ring of ramified Witt vectors of `R` with `π` inverted, and let `σ_R` be its
Frobenius. In equal characteristic `L_R` is `R((π))`. A **family of `G`-isocrystals** over `R` is a
`G`-torsor over `L_R` with an isomorphism to its pullback along `σ_R`. Families can be pulled back
along maps of perfect algebras, and they form a pseudofunctor
`TauCeti.MaxUnramifiedCompletion.isocrystalPrestack`, with groupoids as values.

Let `R` be the residue field of `Breve E`, an algebraic closure of `𝔽_q`. Then `L_R` is
`Breve E` and `σ_R` is the arithmetic Frobenius. So the families over `R` are the `G`-torsors over
`Breve E` with a Frobenius. For a linear algebraic group `G`, these correspond to the isocrystals
with `G`-structure of Kottwitz by the Tannakian formalism, which is not used here.

A point `b` of `G` with values in `Breve E` defines the trivial torsor with Frobenius `b σ`. This is
a fully faithful functor from the groupoid of representatives of Kottwitz's set `B(G)` to the
families over `R`, and a family is in its essential image if and only if its torsor has a section.
Such a family has a class in `B(G)`. For a connected reductive group `G` every torsor over `Breve E`
has a section, by a theorem of Steinberg, Borel and Springer, which is not proved here.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.coefficientFunctor π`: the functor `R ↦ L_R`, with its Frobenius
  `TauCeti.MaxUnramifiedCompletion.coefficientFrobenius π`.
* `TauCeti.MaxUnramifiedCompletion.isocrystalPrestack π H`: the pseudofunctor of families of
  `G`-isocrystals.
* `TauCeti.MaxUnramifiedCompletion.coefficientEquiv π`: the isomorphism `L_R ≃ Breve E` for the
  residue field `R` of `Breve E`.
* `TauCeti.MaxUnramifiedCompletion.kottwitzFunctor π`: the functor from the groupoid of `B(G)` to
  the families over the residue field of `Breve E`.
* `TauCeti.MaxUnramifiedCompletion.kottwitzClass π P hP`: the class in `B(G)` of a family `P` over
  the residue field of `Breve E` whose torsor has a section.

## Main results

* `TauCeti.MaxUnramifiedCompletion.coefficientEquiv_frobenius`: the isomorphism `L_R ≃ Breve E`
  respects the Frobenii.
* `TauCeti.MaxUnramifiedCompletion.nonempty_iso_kottwitzFunctor_obj_iff`: the isocrystals of `b` and
  `c` are isomorphic if and only if `b` and `c` have the same class in `B(G)`.
* `TauCeti.MaxUnramifiedCompletion.kottwitzClass_eq_iff_nonempty_iso`: two families whose torsors
  have sections are isomorphic if and only if they have the same class in `B(G)`.
* `TauCeti.MaxUnramifiedCompletion.kottwitzClass_eq_mk_iff`: the class of a family is that of `b` if
  and only if the family is isomorphic to the isocrystal of `b`.
* `TauCeti.MaxUnramifiedCompletion.nonempty_map_ofPoint_iso_kottwitzFunctor_obj`: the pullback to a
  geometric point of the trivial torsor with Frobenius `b σ` is the isocrystal of the image of `b`.
* `TauCeti.MaxUnramifiedCompletion.kottwitzClass_map`: the class at a geometric point of a family
  whose torsor has a section is the image of the class of the family.
* `TauCeti.MaxUnramifiedCompletion.kottwitzClass_map_ofPoint`: the class at a geometric point of the
  trivial torsor with Frobenius `b σ` is the class of the image of `b`.

## References

* R. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985).
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §III.2.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math. 185
  (2017).
-/

public section

open CategoryTheory Bicategory IsLocalRing TensorProduct ValuativeRel

namespace TauCeti

universe u v w

namespace MaxUnramifiedCompletion

open RamifiedWittVector

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] (π : 𝒪[E]) [Fact (𝓂[E] = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors 𝒪[E])]

-- The body is exposed so that the rings `(coefficientFunctor π).obj R` are seen to be
-- `E ⊗ W_π(R)`.
/-- The functor `R ↦ L_R = E ⊗ W_π(R)` on the perfect algebras over the residue field of `E`. The
characteristic of these algebras is that of the residue field. -/
@[expose]
noncomputable def coefficientFunctor :
    CommAlgCat.PerfectFpAlgCat.{w} (ringChar 𝓀[E]) 𝓀[E] ⥤ CommAlgCat.{max u w} E :=
  (CommAlgCat.isPerfectFpAlgebra (ringChar 𝓀[E])).ι ⋙ CommAlgCat.restrictScalars (residue 𝒪[E]) ⋙
    functor π ⋙ CommAlgCat.extendScalars 𝒪[E] E

/-- The value of the coefficient functor at `R` is `E ⊗ W_π(R)`, where `𝒪[E]` acts on `R` through
the residue field of `E`. -/
theorem coefficientFunctor_obj (R : CommAlgCat.PerfectFpAlgCat.{w} (ringChar 𝓀[E]) 𝓀[E]) :
    (coefficientFunctor π).obj R =
      .of E (E ⊗[𝒪[E]] RamifiedWittVector π (CommAlgCat.restrictScalarsObj (residue 𝒪[E]) R.obj)) :=
  (rfl)

/-- The coefficient functor sends `f` to `id ⊗ W_π(f)`. -/
theorem coefficientFunctor_map_hom {R S : CommAlgCat.PerfectFpAlgCat.{w} (ringChar 𝓀[E]) 𝓀[E]}
    (f : R ⟶ S) :
    ((coefficientFunctor π).map f).hom = Algebra.TensorProduct.map (AlgHom.id E E)
      (RamifiedWittVector.map (π := π)
        (CommAlgCat.restrictScalarsMap (residue 𝒪[E]) f.hom).hom) :=
  (rfl)

-- This lemma and `coefficientFrobenius_app_hom_tmul` are not `@[simp]`: `simp` indexes the type of
-- `x` by unfolding `CommAlgCat.restrictScalarsObj`, and then does not find them for a general `R`.
/-- The coefficient functor sends `f` to the map `c ⊗ x ↦ c ⊗ W_π(f) x`. -/
theorem coefficientFunctor_map_hom_tmul
    {R S : CommAlgCat.PerfectFpAlgCat.{w} (ringChar 𝓀[E]) 𝓀[E]} (f : R ⟶ S) (c : E)
    (x : RamifiedWittVector π (CommAlgCat.restrictScalarsObj (residue 𝒪[E]) R.obj)) :
    ((coefficientFunctor π).map f).hom
        (c ⊗ₜ x : E ⊗[𝒪[E]]
          RamifiedWittVector π (CommAlgCat.restrictScalarsObj (residue 𝒪[E]) R.obj)) =
      (c ⊗ₜ RamifiedWittVector.map (CommAlgCat.restrictScalarsMap (residue 𝒪[E]) f.hom).hom x :
        E ⊗[𝒪[E]] RamifiedWittVector π (CommAlgCat.restrictScalarsObj (residue 𝒪[E]) S.obj)) := by
  rw [coefficientFunctor_map_hom]
  exact Algebra.TensorProduct.map_tmul ..

/-- The Frobenius `σ_R` of `L_R`, naturally in `R`. -/
noncomputable def coefficientFrobenius :
    coefficientFunctor.{u, w} π ⟶ coefficientFunctor.{u, w} π :=
  Functor.whiskerLeft _ (Functor.whiskerLeft _
    (Functor.whiskerRight (frobeniusHom π) _))

/-- The Frobenius `σ_R` of `L_R = E ⊗ W_π(R)` is `id ⊗ F`, for the Frobenius `F` of `W_π(R)`. -/
theorem coefficientFrobenius_app_hom
    (R : CommAlgCat.PerfectFpAlgCat.{w} (ringChar 𝓀[E]) 𝓀[E]) :
    ((coefficientFrobenius π).app R).hom =
      Algebra.TensorProduct.map (AlgHom.id E E) (RamifiedWittVector.frobenius (π := π)) := by
  rw [coefficientFrobenius, Functor.whiskerLeft_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  exact (CommAlgCat.extendScalars_map_hom ..).trans (congrArg _ (frobeniusHom_app_hom π _))

/-- The Frobenius `σ_R` of `L_R = E ⊗ W_π(R)` sends `c ⊗ x` to `c ⊗ F x`. -/
theorem coefficientFrobenius_app_hom_tmul
    (R : CommAlgCat.PerfectFpAlgCat.{w} (ringChar 𝓀[E]) 𝓀[E]) (c : E)
    (x : RamifiedWittVector π (CommAlgCat.restrictScalarsObj (residue 𝒪[E]) R.obj)) :
    ((coefficientFrobenius π).app R).hom
        (c ⊗ₜ x : E ⊗[𝒪[E]]
          RamifiedWittVector π (CommAlgCat.restrictScalarsObj (residue 𝒪[E]) R.obj)) =
      (c ⊗ₜ RamifiedWittVector.frobenius x :
        E ⊗[𝒪[E]] RamifiedWittVector π (CommAlgCat.restrictScalarsObj (residue 𝒪[E]) R.obj)) := by
  rw [coefficientFrobenius_app_hom]
  exact Algebra.TensorProduct.map_tmul ..

/-- **Families of `G`-isocrystals.** The pseudofunctor sending a perfect algebra `R` over the
residue field of `E` to the groupoid of `G`-torsors over `L_R` with a Frobenius over `σ_R`. -/
noncomputable abbrev isocrystalPrestack (H : Type v) [Semiring H] [Bialgebra E H] :
    LocallyDiscrete (CommAlgCat.PerfectFpAlgCat.{w} (ringChar 𝓀[E]) 𝓀[E]) ⥤ᵖ
      Cat.{max u v w, max u v w + 1} :=
  FrobeniusTorsor.pseudofunctor H (coefficientFunctor π) (coefficientFrobenius π)

variable (E) in
/-- The residue field of `Breve E` is a perfect algebra over that of `E`. -/
theorem isPerfectFpAlgebra_residueField (p : ℕ) [CharP 𝓀[E] p] :
    CommAlgCat.isPerfectFpAlgebra p (.of 𝓀[E] 𝓀[Breve E]) := by
  have : Fact p.Prime := ⟨CharP.char_is_prime 𝓀[E] p⟩
  exact CommAlgCat.isPerfectFpAlgebra_iff_perfectRing.2 (inferInstanceAs (PerfectRing 𝓀[Breve E] p))

variable (E) in
/-- The residue field of `Breve E`, an algebraic closure of that of `E`, as a perfect algebra. -/
noncomputable abbrev geometricPoint : CommAlgCat.PerfectFpAlgCat.{u} (ringChar 𝓀[E]) 𝓀[E] :=
  ⟨.of 𝓀[E] 𝓀[Breve E], isPerfectFpAlgebra_residueField E _⟩

variable (E) in
/-- The residue field of `Breve E`, with the action of `𝒪[E]` through the residue field of `E`, is
the residue field of `Breve E` with its own action of `𝒪[E]`. The map is the identity. -/
noncomputable def geometricPointResidueEquiv :
    CommAlgCat.restrictScalarsObj (residue 𝒪[E]) (geometricPoint E).obj ≃ₐ[𝒪[E]] 𝓀[Breve E] :=
  AlgEquiv.ofCommutes
    (A₁ := CommAlgCat.restrictScalarsObj (residue 𝒪[E]) (geometricPoint E).obj)
    (RingEquiv.refl 𝓀[Breve E]) fun r ↦
      (RingEquiv.refl_apply 𝓀[Breve E] _).trans <|
        (CommAlgCat.algebraMap_restrictScalarsObj (residue 𝒪[E]) (geometricPoint E).obj r).trans
          (IsScalarTower.algebraMap_apply 𝒪[E] 𝓀[E] 𝓀[Breve E] r).symm

-- This lemma and `geometricPointResidueEquiv_symm_apply`, `coefficientEquiv_tmul` and
-- `coefficientEquiv_symm_coe` below are not `@[simp]`: on their left-hand sides `simp` starts
-- instance searches over `𝒪[Breve E]` which time out when many modules are imported.
/-- The map `geometricPointResidueEquiv E` is the identity on elements. -/
theorem geometricPointResidueEquiv_apply (a : 𝓀[Breve E]) :
    geometricPointResidueEquiv E a = a :=
  (rfl)

/-- The inverse of `geometricPointResidueEquiv E` is the identity on elements. -/
theorem geometricPointResidueEquiv_symm_apply (a : 𝓀[Breve E]) :
    (geometricPointResidueEquiv E).symm a = a :=
  (rfl)

/-- For the residue field `R` of `Breve E`, the ring `W_π(R)` is a strict lift of that field through
the zeroth coordinate. -/
theorem isStrictLift_geometricPoint :
    IsStrictLift π ((geometricPointResidueEquiv E : _ →ₐ[𝒪[E]] 𝓀[Breve E]).comp
      (ghostComponent 0 : RamifiedWittVector π (CommAlgCat.restrictScalarsObj (residue 𝒪[E])
        (geometricPoint E).obj) →ₐ[𝒪[E]] _)) :=
  let e := geometricPointResidueEquiv E
  have h := isStrictLift_integer (π := π) Fact.out
  have := h.perfectRing
  have := e.symm.toMulEquiv.perfectRing (Nat.card 𝓀[E])
  (isStrictLift_ghostComponent_zero
    (by rw [← e.symm.commutes, h.algebraMap_eq_zero, map_zero])).algEquiv_comp e

/-- **The coefficient ring `L_R` at the residue field `R` of `Breve E` is `Breve E`.** -/
noncomputable def coefficientEquiv :
    (coefficientFunctor.{u, u} π).obj (geometricPoint E) ≃ₐ[E] Breve E :=
  (isStrictLift_geometricPoint π).tensorEquiv

/-- The coefficient ring `L_R` at the residue field `R` of `Breve E` is local, since it is
isomorphic to the field `Breve E` (`TauCeti.MaxUnramifiedCompletion.coefficientEquiv`). -/
instance : IsLocalRing ((coefficientFunctor.{u, u} π).obj (geometricPoint E)) :=
  have : Nontrivial ((coefficientFunctor.{u, u} π).obj (geometricPoint E)) :=
    (coefficientEquiv π).toEquiv.nontrivial
  IsLocalRing.of_surjective' (coefficientEquiv π).symm.toRingHom
    (coefficientEquiv π).symm.surjective

/-- The isomorphism `L_R ≃ Breve E` extends the isomorphism of `W_π(R)` with the ring of integers of
`Breve E`, for the residue field `R` of `Breve E`. -/
theorem coefficientEquiv_tmul (c : E) (x : RamifiedWittVector π
    (CommAlgCat.restrictScalarsObj (residue 𝒪[E]) (geometricPoint E).obj)) :
    coefficientEquiv π (c ⊗ₜ x : E ⊗[𝒪[E]] RamifiedWittVector π
        (CommAlgCat.restrictScalarsObj (residue 𝒪[E]) (geometricPoint E).obj)) =
      c • ((isStrictLift_geometricPoint π).breveIntegerEquiv x : Breve E) := by
  rw [coefficientEquiv]
  exact IsStrictLift.tensorEquiv_tmul _ c x

/-- The inverse of the isomorphism `L_R ≃ Breve E` on the ring of integers of `Breve E`. -/
theorem coefficientEquiv_symm_coe (y : 𝒪[Breve E]) :
    (coefficientEquiv π).symm (y : Breve E) =
      (1 ⊗ₜ (isStrictLift_geometricPoint π).breveIntegerEquiv.symm y : E ⊗[𝒪[E]]
        RamifiedWittVector π (CommAlgCat.restrictScalarsObj (residue 𝒪[E])
          (geometricPoint E).obj)) := by
  rw [coefficientEquiv]
  exact IsStrictLift.tensorEquiv_symm_coe _ y

/-- The isomorphism `L_R ≃ Breve E` carries the Frobenius to the arithmetic Frobenius. -/
@[simp]
theorem coefficientEquiv_frobenius
    (x : (coefficientFunctor.{u, u} π).obj (geometricPoint E)) :
    coefficientEquiv π (((coefficientFrobenius π).app (geometricPoint E)).hom x) =
      frobenius E (coefficientEquiv π x) := by
  rw [coefficientFrobenius_app_hom, coefficientEquiv]
  have hσ (s : RamifiedWittVector π (CommAlgCat.restrictScalarsObj (residue 𝒪[E])
      (geometricPoint E).obj)) :
      geometricPointResidueEquiv E (ghostComponent 0 (RamifiedWittVector.frobenius s)) =
        geometricPointResidueEquiv E (ghostComponent 0 s) ^ Nat.card 𝓀[E] := by
    have hπ := (isStrictLift_geometricPoint π).algebraMap_eq_zero
    rw [← (geometricPointResidueEquiv E).commutes, map_eq_zero_iff _ (AlgEquiv.injective _)] at hπ
    rw [ghostComponent_zero, ghostComponent_zero, coeff_frobenius_of_algebraMap_eq_zero hπ, map_pow]
  exact IsStrictLift.tensorEquiv_frobenius _ hσ x

/-! ### The isocrystals of points and Kottwitz's set -/

section KottwitzSet

open MonoidHom.TwistedConjGroupoid (conjugator conjugator_mul_mul_inv objEquiv)

variable {H : Type v} [CommRing H] [HopfAlgebra E H]

/-- The inverse `Breve E ≃ L_R` of `coefficientEquiv π` carries the arithmetic Frobenius to the
Frobenius of `L_R`. -/
theorem coefficientEquiv_symm_comp_frobenius :
    ((coefficientEquiv π).symm : Breve E →ₐ[E] _).comp (frobenius E : Breve E →ₐ[E] Breve E) =
      ((coefficientFrobenius.{u, u} π).app (geometricPoint E)).hom.comp
        ((coefficientEquiv π).symm : Breve E →ₐ[E] _) :=
  (coefficientEquiv π).symm_comp_eq_comp_symm_iff.2 (AlgHom.ext (coefficientEquiv_frobenius π))

/-- **From the groupoid of `B(G)` to isocrystals over the geometric point.** The functor sends a
point `b` of `G` with values in `Breve E` to the trivial `G`-torsor with Frobenius `b σ`, as a
family of `G`-isocrystals over the residue field of `Breve E`. It is fully faithful. -/
noncomputable def kottwitzFunctor : KottwitzGroupoid E H ⥤
    FrobeniusTorsor H ((coefficientFrobenius.{u, u} π).app (geometricPoint E)).hom :=
  (AlgHom.TwistedConjGroupoid.congrValue (coefficientEquiv π).symm
    (coefficientEquiv_symm_comp_frobenius π)).functor ⋙ FrobeniusTorsor.ofPointFunctor _

/-- The isocrystal of `b` is the trivial torsor with Frobenius `b σ`, for the point of `G` with
values in `L_R` that corresponds to `b`. -/
@[simp]
theorem kottwitzFunctor_obj (b : KottwitzGroupoid E H) :
    (kottwitzFunctor π).obj b = FrobeniusTorsor.ofPoint _
      (AlgHom.mapValue ((coefficientEquiv π).symm : Breve E →ₐ[E] _) ((objEquiv _).symm b)) := by
  rw [kottwitzFunctor, Functor.comp_obj, AlgHom.TwistedConjGroupoid.congrValue_functor,
    FrobeniusTorsor.ofPointFunctor_obj, MonoidHom.TwistedConjGroupoid.objEquiv_symm_map_obj]

/-- The functor `kottwitzFunctor π` sends an arrow `b ⟶ c`, given by a point `g` with
`g * b * (σ g)⁻¹ = c`, to the left translation by the point of `G` with values in `L_R` that
corresponds to `g`. -/
@[simp]
theorem kottwitzFunctor_map {b c : KottwitzGroupoid E H} (g : b ⟶ c) :
    (kottwitzFunctor π).map g = eqToHom (kottwitzFunctor_obj π b) ≫
      FrobeniusTorsor.ofPointMap
        (AlgHom.mapValue ((coefficientEquiv π).symm : Breve E →ₐ[E] _) (conjugator g))
        (by
          rw [MonoidHom.map_mul_map_mul_inv_eq_map
            (AlgHom.mapValue_comp_mapValue_eq (coefficientEquiv_symm_comp_frobenius π))
            (conjugator_mul_mul_inv g)]) ≫
      eqToHom (kottwitzFunctor_obj π c).symm := by
  unfold kottwitzFunctor
  rw [Functor.comp_map, FrobeniusTorsor.ofPointFunctor_map, FrobeniusTorsor.ofPointMap_congr
    (b' := AlgHom.mapValue ((coefficientEquiv π).symm : Breve E →ₐ[E] _) ((objEquiv _).symm b))
    (c' := AlgHom.mapValue ((coefficientEquiv π).symm : Breve E →ₐ[E] _) ((objEquiv _).symm c))
    (by simp) (by simp) (AlgHom.TwistedConjGroupoid.conjugator_congrValue_functor_map _ _ g) _]
  simp

instance : (kottwitzFunctor (H := H) π).Full := by
  unfold kottwitzFunctor
  infer_instance

instance : (kottwitzFunctor (H := H) π).Faithful := by
  unfold kottwitzFunctor
  infer_instance

/-- **The isocrystals of `b` and `c` are isomorphic if and only if `b` and `c` have the same class
in `B(G)`.** -/
theorem nonempty_iso_kottwitzFunctor_obj_iff {b c : WithConv (H →ₐ[E] Breve E)} :
    Nonempty ((kottwitzFunctor π).obj (objEquiv _ b) ≅ (kottwitzFunctor π).obj (objEquiv _ c)) ↔
      (.mk _ b : KottwitzSet E H) = .mk _ c :=
  (Functor.FullyFaithful.ofFullyFaithful (kottwitzFunctor π)).nonempty_iso_obj_iff.trans
    MonoidHom.TwistedConjGroupoid.isIsomorphic_objEquiv_iff

/-- A family of `G`-isocrystals over the geometric point comes from a point of `G` with values in
`Breve E` if and only if its torsor has a section. -/
theorem essImage_kottwitzFunctor_iff
    {P : FrobeniusTorsor H ((coefficientFrobenius.{u, u} π).app (geometricPoint E)).hom} :
    (kottwitzFunctor π).essImage P ↔
      Nonempty (P.carrier →ₐ[(coefficientFunctor.{u, u} π).obj (geometricPoint E)]
        (coefficientFunctor.{u, u} π).obj (geometricPoint E)) := by
  rw [kottwitzFunctor, Functor.essImage_comp_apply_of_essSurj,
    FrobeniusTorsor.essImage_ofPointFunctor_iff]

/-- **The class in `B(G)` of a family over the geometric point** whose torsor has a section. It is
the class of every point `b` of `G` with values in `Breve E` whose isocrystal is isomorphic to the
family (`kottwitzClass_eq_mk_iff`), and is obtained from the class of the torsor in the
`σ`-conjugacy classes of `G(L_R)` by the isomorphism `L_R ≃ Breve E`. -/
noncomputable def kottwitzClass
    (P : FrobeniusTorsor H ((coefficientFrobenius.{u, u} π).app (geometricPoint E)).hom)
    (hP : Nonempty (P.carrier →ₐ[(coefficientFunctor.{u, u} π).obj (geometricPoint E)]
      (coefficientFunctor.{u, u} π).obj (geometricPoint E))) : KottwitzSet E H :=
  .map (AlgHom.mapValue (coefficientEquiv π : _ →ₐ[E] Breve E))
    (AlgHom.mapValue_comp_mapValue_eq (AlgHom.ext (coefficientEquiv_frobenius π)))
    (P.twistedConjClass hP)

/-- The class in `B(G)` is the image of the class in the `σ`-conjugacy classes of `G(L_R)`. -/
theorem kottwitzClass_def
    {P : FrobeniusTorsor H ((coefficientFrobenius.{u, u} π).app (geometricPoint E)).hom}
    (hP : Nonempty (P.carrier →ₐ[(coefficientFunctor.{u, u} π).obj (geometricPoint E)]
      (coefficientFunctor.{u, u} π).obj (geometricPoint E))) :
    kottwitzClass π P hP = .map (AlgHom.mapValue (coefficientEquiv π : _ →ₐ[E] Breve E))
      (AlgHom.mapValue_comp_mapValue_eq (AlgHom.ext (coefficientEquiv_frobenius π)))
      (P.twistedConjClass hP) :=
  (rfl)

/-- The class of the trivial torsor with Frobenius `b σ`, for a point `b` of `G` with values in
`L_R`, is the class of the corresponding point with values in `Breve E`. -/
@[simp]
theorem kottwitzClass_ofPoint
    (b : WithConv (H →ₐ[E] (coefficientFunctor.{u, u} π).obj (geometricPoint E))) :
    kottwitzClass π (FrobeniusTorsor.ofPoint _ b)
        (FrobeniusTorsor.exists_nonempty_iso_ofPoint_iff.1 ⟨b, ⟨Iso.refl _⟩⟩) =
      .mk _ (AlgHom.mapValue (coefficientEquiv π : _ →ₐ[E] Breve E) b) := by
  rw [kottwitzClass_def, FrobeniusTorsor.twistedConjClass_ofPoint,
    MonoidHom.TwistedConjClasses.map_mk]

/-- The class of a family is the class of `b` if and only if the family is isomorphic to the
isocrystal of `b`. -/
theorem kottwitzClass_eq_mk_iff
    {P : FrobeniusTorsor H ((coefficientFrobenius.{u, u} π).app (geometricPoint E)).hom}
    (hP : Nonempty (P.carrier →ₐ[(coefficientFunctor.{u, u} π).obj (geometricPoint E)]
      (coefficientFunctor.{u, u} π).obj (geometricPoint E))) {b : WithConv (H →ₐ[E] Breve E)} :
    kottwitzClass π P hP = .mk _ b ↔ Nonempty ((kottwitzFunctor π).obj (objEquiv _ b) ≅ P) := by
  obtain ⟨b', ⟨e⟩⟩ := FrobeniusTorsor.exists_nonempty_iso_ofPoint_iff.2 hP
  have hb' : (kottwitzFunctor π).obj
      (objEquiv _ (AlgHom.mapValue (coefficientEquiv π : _ →ₐ[E] Breve E) b')) =
        FrobeniusTorsor.ofPoint _ b' := by
    rw [kottwitzFunctor_obj, Equiv.symm_apply_apply, ← MonoidHom.comp_apply,
      ← AlgHom.mapValue_comp, AlgEquiv.symm_comp, AlgHom.mapValue_id, MonoidHom.id_apply]
  rw [kottwitzClass_def, (FrobeniusTorsor.twistedConjClass_eq_mk_iff hP).2 ⟨e⟩,
    MonoidHom.TwistedConjClasses.map_mk, ← nonempty_iso_kottwitzFunctor_obj_iff π, hb']
  exact ⟨fun ⟨f⟩ ↦ ⟨f.symm ≪≫ e.symm⟩, fun ⟨f⟩ ↦ ⟨e.symm ≪≫ f.symm⟩⟩

/-- The class of the isocrystal of `b` is the class of `b`. -/
theorem kottwitzClass_kottwitzFunctor_obj (b : WithConv (H →ₐ[E] Breve E)) :
    kottwitzClass π ((kottwitzFunctor π).obj (objEquiv _ b))
      ((essImage_kottwitzFunctor_iff π).1 ((kottwitzFunctor π).obj_mem_essImage _)) = .mk _ b :=
  (kottwitzClass_eq_mk_iff π _).2 ⟨Iso.refl _⟩

/-- **Two families have the same class in `B(G)` if and only if they are isomorphic.** -/
theorem kottwitzClass_eq_iff_nonempty_iso
    {P Q : FrobeniusTorsor H ((coefficientFrobenius.{u, u} π).app (geometricPoint E)).hom}
    (hP : Nonempty (P.carrier →ₐ[(coefficientFunctor.{u, u} π).obj (geometricPoint E)]
      (coefficientFunctor.{u, u} π).obj (geometricPoint E)))
    (hQ : Nonempty (Q.carrier →ₐ[(coefficientFunctor.{u, u} π).obj (geometricPoint E)]
      (coefficientFunctor.{u, u} π).obj (geometricPoint E))) :
    kottwitzClass π P hP = kottwitzClass π Q hQ ↔ Nonempty (P ≅ Q) := by
  obtain ⟨b, hb⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ (kottwitzClass π Q hQ)
  obtain ⟨e⟩ := (kottwitzClass_eq_mk_iff π hQ).1 hb.symm
  rw [← hb, kottwitzClass_eq_mk_iff]
  exact ⟨fun ⟨f⟩ ↦ ⟨f.symm ≪≫ e⟩, fun ⟨f⟩ ↦ ⟨e ≪≫ f.symm⟩⟩

/-- **The isocrystal of a loop group element at a geometric point.** For a point `b` of `G` with
values in `L_R` and a map `x` from `R` to the residue field of `Breve E`, the pullback along `x` of
the trivial torsor with Frobenius `b σ` is the isocrystal of the image of `b` in `G(Breve E)`. -/
theorem nonempty_map_ofPoint_iso_kottwitzFunctor_obj
    {R : CommAlgCat.PerfectFpAlgCat.{u} (ringChar 𝓀[E]) 𝓀[E]} (x : R ⟶ geometricPoint E)
    (b : WithConv (H →ₐ[E] (coefficientFunctor.{u, u} π).obj R)) :
    Nonempty (((isocrystalPrestack π H).map x.toLoc).toFunctor.obj
        (FrobeniusTorsor.ofPoint ((coefficientFrobenius π).app R).hom b) ≅
      (kottwitzFunctor π).obj (objEquiv _ (AlgHom.mapValue
        ((coefficientEquiv π : _ →ₐ[E] Breve E).comp ((coefficientFunctor π).map x).hom) b))) := by
  rw [kottwitzFunctor_obj, Equiv.symm_apply_apply, FrobeniusTorsor.pseudofunctor_map_toFunctor]
  refine ⟨(FrobeniusTorsor.pullbackOfPoint _ _ ?_).symm⟩
  rw [← MonoidHom.comp_apply, ← AlgHom.mapValue_comp, ← AlgHom.comp_assoc, AlgEquiv.symm_comp,
    AlgHom.id_comp, Quiver.Hom.toLoc_as]

/-- For a map `x` from `R` to the residue field of `Breve E`, the map `L_R → Breve E` that it
induces commutes with the Frobenii. -/
theorem coefficientEquiv_comp_map_comp_coefficientFrobenius
    {R : CommAlgCat.PerfectFpAlgCat.{u} (ringChar 𝓀[E]) 𝓀[E]} (x : R ⟶ geometricPoint E) :
    ((coefficientEquiv π : _ →ₐ[E] Breve E).comp ((coefficientFunctor π).map x).hom).comp
        ((coefficientFrobenius π).app R).hom =
      (frobenius E : Breve E →ₐ[E] Breve E).comp
        ((coefficientEquiv π : _ →ₐ[E] Breve E).comp ((coefficientFunctor π).map x).hom) := by
  have h : ((coefficientFrobenius.{u, u} π).app (geometricPoint E)).hom.comp
      ((coefficientFunctor π).map x).hom =
        ((coefficientFunctor π).map x).hom.comp ((coefficientFrobenius π).app R).hom :=
    congrArg CommAlgCat.Hom.hom ((coefficientFrobenius π).naturality x)
  have h' : (coefficientEquiv π : _ →ₐ[E] Breve E).comp
      ((coefficientFrobenius.{u, u} π).app (geometricPoint E)).hom =
        (frobenius E : Breve E →ₐ[E] Breve E).comp (coefficientEquiv π : _ →ₐ[E] Breve E) :=
    AlgHom.ext (coefficientEquiv_frobenius π)
  rw [AlgHom.comp_assoc, ← h, ← AlgHom.comp_assoc, h', AlgHom.comp_assoc]

/-- **The class in `B(G)` at a geometric point** `x` of a family `P` over `R` whose torsor has a
section is the image of the class of `P` under the map `L_R → Breve E` that `x` induces. -/
theorem kottwitzClass_map
    {R : CommAlgCat.PerfectFpAlgCat.{u} (ringChar 𝓀[E]) 𝓀[E]} (x : R ⟶ geometricPoint E)
    {P : FrobeniusTorsor H ((coefficientFrobenius.{u, u} π).app R).hom}
    (hP : Nonempty (P.carrier →ₐ[(coefficientFunctor.{u, u} π).obj R]
      (coefficientFunctor.{u, u} π).obj R)) :
    kottwitzClass π (((isocrystalPrestack π H).map x.toLoc).toFunctor.obj P)
        (FrobeniusTorsor.nonempty_algHom_pullback hP _ _) =
      .map (AlgHom.mapValue
          ((coefficientEquiv π : _ →ₐ[E] Breve E).comp ((coefficientFunctor π).map x).hom))
        (AlgHom.mapValue_comp_mapValue_eq
          (coefficientEquiv_comp_map_comp_coefficientFrobenius π x)) (P.twistedConjClass hP) := by
  obtain ⟨b, hb⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ (P.twistedConjClass hP)
  -- The family at `x` is by definition the pullback of `P`: see
  -- `FrobeniusTorsor.pseudofunctor_map_toFunctor`. This cannot be a rewriting step, since the type
  -- of `P` depends on the prestack.
  refine (kottwitzClass_def π _).trans ((congrArg _ (FrobeniusTorsor.twistedConjClass_pullback hP
    ((coefficientFunctor π).map x).hom _)).trans ?_)
  rw [← hb, MonoidHom.TwistedConjClasses.map_mk, MonoidHom.TwistedConjClasses.map_mk,
    MonoidHom.TwistedConjClasses.map_mk, AlgHom.mapValue_mapValue]

/-- **The class in `B(G)` of a loop group element at a geometric point.** For a point `b` of `G`
with values in `L_R` and a map `x` from `R` to the residue field of `Breve E`, the class at `x` of
the trivial torsor with Frobenius `b σ` is the class of the image of `b` in `G(Breve E)`. -/
theorem kottwitzClass_map_ofPoint
    {R : CommAlgCat.PerfectFpAlgCat.{u} (ringChar 𝓀[E]) 𝓀[E]} (x : R ⟶ geometricPoint E)
    (b : WithConv (H →ₐ[E] (coefficientFunctor.{u, u} π).obj R)) :
    kottwitzClass π (((isocrystalPrestack π H).map x.toLoc).toFunctor.obj
        (FrobeniusTorsor.ofPoint ((coefficientFrobenius π).app R).hom b))
        (FrobeniusTorsor.nonempty_algHom_pullback
          (FrobeniusTorsor.exists_nonempty_iso_ofPoint_iff.1 ⟨b, ⟨Iso.refl _⟩⟩) _ _) =
      .mk _ (AlgHom.mapValue
        ((coefficientEquiv π : _ →ₐ[E] Breve E).comp ((coefficientFunctor π).map x).hom) b) := by
  rw [kottwitzClass_map π x (FrobeniusTorsor.exists_nonempty_iso_ofPoint_iff.1 ⟨b, ⟨Iso.refl _⟩⟩),
    FrobeniusTorsor.twistedConjClass_ofPoint, MonoidHom.TwistedConjClasses.map_mk]

end KottwitzSet

end MaxUnramifiedCompletion

end TauCeti
