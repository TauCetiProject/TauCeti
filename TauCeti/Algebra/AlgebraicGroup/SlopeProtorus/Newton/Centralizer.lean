/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.PointsHom
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedCentralizer
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Basic
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Weight
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.SlopeSpace.Centralizer
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Coalgebra.Comodule.PointSeparation
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# The central Newton morphism of the `σ`-centralizer

Let `L` be an extension of a field `E` with an `E`-algebra endomorphism `σ`, let `G` be an affine
group over `E`, and let `b ∈ G(L)`. The `σ`-centralizer `J_b` of `b` is the group-valued functor on
commutative `E`-algebras with

`J_b(A) = {g ∈ G(A ⊗[E] L) | b σ(g) = g b}`.

In Lean the group `J_b(A)` is `AlgHom.twistedCentralizerBaseChange σ A b`, the value at `A` of the
functor `AlgHom.twistedCentralizerFunctor σ b`.

Fix `π ≠ 0` in `L` with `σ π = π`; slopes are taken with respect to `π`. Suppose that `L ⊗[E] H`,
for the coordinate ring `H` of `G`, is the direct sum of the slope spaces of `b ∘ (σ ⊗ id)`, so that
the Newton morphism `ν_b : D → G` is defined over `L` (`TauCeti.SlopeProtorus.newtonHom`). The
values of `ν_b` act on slope spaces by scalars. The operator `b ∘ (σ ⊗ id)` preserves the slope
spaces, and so does every element of `J_b`. Therefore `ν_b` descends to a homomorphism `D → J_b`
over `E`, whose image is central. This file constructs it on points, as a homomorphism
`D(A) → J_b(A)` natural in the `E`-algebra `A`. It does not use a conjugate of `ν_b` which is
defined over `E`.

If a multiple `r ν_b` is a cocharacter `l` of `G` over `L`, then `l` descends in the same way to a
central homomorphism `𝔾ₘ → J_b`, on points `Aˣ → J_b(A)`. If `G` is of finite type, such a multiple
exists by `TauCeti.SlopeProtorus.exists_pos_existsUnique_character_one_comp_eq`. For `A = E` and
`π ∈ Eˣ` the image of `π` is the central element `(r ν_b)(π)` of `J_b(E)`.

Both cases are instances of one construction, `TauCeti.DiagonalizableGroup.sigmaCentralizerHom`, for
a diagonalizable group `D(X)` and a homomorphism `D(X) → G` over `L` for which the vectors of slope
`q` in `L ⊗[E] H` have a weight `χ q`, for every `q`.

## Main definitions

* `TauCeti.DiagonalizableGroup.sigmaCentralizerHom`: the homomorphism `D(X)(A) → J_b(A)` given by a
  homomorphism `D(X) → G` over `L` for which every slope space consists of weight vectors.
* `TauCeti.SlopeProtorus.newtonCentralizerHom`: the homomorphism `D(A) → J_b(A)` given by `ν_b`.
* `TauCeti.SlopeProtorus.cocharacterCentralizerHom`: the homomorphism `Aˣ → J_b(A)` given by a
  cocharacter `l = r ν_b`.

## Main results

* `TauCeti.SlopeProtorus.newtonCentralizerHom_mem_center`,
  `TauCeti.SlopeProtorus.cocharacterCentralizerHom_mem_center`: the images are central.
* `TauCeti.SlopeProtorus.mapValue_map_newtonCentralizerHom`,
  `TauCeti.SlopeProtorus.mapValue_map_cocharacterCentralizerHom`: naturality in `A`.
* `TauCeti.SlopeProtorus.mapValue_productMap_newtonCentralizerHom`: for an `L`-algebra `B`, the
  composite `D(B) → J_b(B) → G(B)` is `ν_b` on points, so the homomorphism descends `ν_b`.
* `TauCeti.SlopeProtorus.twistedCentralizerBaseChangeCongr_newtonCentralizerHom`: compatibility with
  the isomorphism `J_b ≃ J_{g b σ(g)⁻¹}` given by conjugation with `g`. For a cocharacter `r ν_b`
  this is `TauCeti.SlopeProtorus.twistedCentralizerBaseChangeCongr_cocharacterCentralizerHom`.
* `TauCeti.SlopeProtorus.newtonCentralizerHom_mapDomain_scale`: if `l = r ν_b`, the value of `ν_b`
  at `r z` is the value of `l` at the image of `z ∈ D(A)` under the character of slope `1`.
* `TauCeti.SlopeProtorus.newtonCentralizerHom_pow`: if `l = n ν_b`, the `n`-th power of the value at
  `z ∈ D(A)` is the value of `l` at the image of `z` under the character of slope `1`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition V.3.6.
* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §3.
-/

public section

open Algebra.TensorProduct Multiplicative WithConv
open AlgHom (mapValue mapValue_mapValue)
open scoped TensorProduct

namespace TauCeti

variable {E L H X : Type*}

namespace DiagonalizableGroup

variable {A A' : Type*} [CommSemiring E] [Field L] [Algebra E L] [CommSemiring H]
  [HopfAlgebra E H] [CommGroup X] [CommSemiring A] [Algebra E A] [CommSemiring A'] [Algebra E A']
  {σ : L →ₐ[E] L} {b : WithConv (H →ₐ[E] L)} {π : L} {ν : L ⊗[E] H →ₐc[L] MonoidAlgebra L X}
  {χ : ℚ → X}

attribute [local instance] Comodule.baseChange

/-- Let `σ` fix `π`, let the slope spaces of `b ∘ (σ ⊗ id)` on `L ⊗[E] H` span, and let
`ν : D(X)_L → G_L` be a homomorphism for which the vectors of slope `q` have a weight `χ q`. Then
the value of `ν` at a point `z` of `D(X)` with values in `A` is in the `σ`-centralizer of `b`. -/
theorem pointsHomOfBaseChange_mem_twistedCentralizerBaseChange (hσπ : σ π = π)
    (hs : ⨆ q, (Comodule.semilinearEndOfPoint H σ b).slopeSpace π q = ⊤)
    (hν : ∀ q, (Comodule.semilinearEndOfPoint H σ b).slopeSpace π q ≤
      weightSpace (L ⊗[E] H) ν.toCoalgHom (χ q))
    (z : WithConv (MonoidAlgebra E X →ₐ[E] A)) :
    pointsHomOfBaseChange ν (includeRight : L →ₐ[E] A ⊗[E] L)
      (mapValue (includeLeft : A →ₐ[E] A ⊗[E] L) z) ∈
        AlgHom.twistedCentralizerBaseChange σ A b := by
  refine (AlgHom.mem_twistedCentralizerBaseChange_iff _).2 (Eq.symm ?_)
  refine Comodule.mul_mapValue_eq_mul_of_endOfPoint_slopeSpace includeRight
    (map_comp_includeRight _ _) hσπ hs (c := fun q ↦ z.ofConv (MonoidAlgebra.single (χ q) 1) ⊗ₜ 1)
    (fun q v hv ↦ ?_) (fun q ↦ by simp)
  simpa using endOfPoint_pointsHomOfBaseChange_rTensor ν includeRight
    (mapValue (includeLeft : A →ₐ[E] A ⊗[E] L) z) (hν q hv)

variable (A) in
/-- **The homomorphism to the `σ`-centralizer.** Let `σ` fix `π`, let the slope spaces of
`b ∘ (σ ⊗ id)` on `L ⊗[E] H` span, and let `ν : D(X)_L → G_L` be a homomorphism for which the
vectors of slope `q` have a weight `χ q`. This is the homomorphism `D(X)(A) → J_b(A)` which sends
`z` to the value of `ν` at `z` in `G(A ⊗[E] L)`. -/
noncomputable def sigmaCentralizerHom (hσπ : σ π = π)
    (hs : ⨆ q, (Comodule.semilinearEndOfPoint H σ b).slopeSpace π q = ⊤)
    (hν : ∀ q, (Comodule.semilinearEndOfPoint H σ b).slopeSpace π q ≤
      weightSpace (L ⊗[E] H) ν.toCoalgHom (χ q)) :
    WithConv (MonoidAlgebra E X →ₐ[E] A) →* AlgHom.twistedCentralizerBaseChange σ A b :=
  ((pointsHomOfBaseChange ν (includeRight : L →ₐ[E] A ⊗[E] L)).comp
    (mapValue (includeLeft : A →ₐ[E] A ⊗[E] L))).codRestrict _ fun z ↦ by
      rw [MonoidHom.comp_apply]
      exact pointsHomOfBaseChange_mem_twistedCentralizerBaseChange hσπ hs hν z

variable (hσπ : σ π = π)
  (hs : ⨆ q, (Comodule.semilinearEndOfPoint H σ b).slopeSpace π q = ⊤)
  (hν : ∀ q, (Comodule.semilinearEndOfPoint H σ b).slopeSpace π q ≤
    weightSpace (L ⊗[E] H) ν.toCoalgHom (χ q))

/-- The underlying point of `sigmaCentralizerHom` is the value of `ν` at `z`. -/
@[simp]
theorem coe_sigmaCentralizerHom_apply (z : WithConv (MonoidAlgebra E X →ₐ[E] A)) :
    (sigmaCentralizerHom A hσπ hs hν z : WithConv (H →ₐ[E] A ⊗[E] L)) =
      pointsHomOfBaseChange ν (includeRight : L →ₐ[E] A ⊗[E] L)
        (mapValue (includeLeft : A →ₐ[E] A ⊗[E] L) z) :=
  (rfl)

/-- For a representation `V` of `G`, the value of `sigmaCentralizerHom` at `z` acts on the image in
`(A ⊗[E] L) ⊗[E] V` of a vector of weight `x` for `ν` by the scalar `z(x)`. -/
theorem endOfPoint_sigmaCentralizerHom {V : Type*} [AddCommMonoid V] [Module E V]
    [Comodule E H V] (z : WithConv (MonoidAlgebra E X →ₐ[E] A)) {x : X}
    {v : L ⊗[E] V} (hv : v ∈ weightSpace (L ⊗[E] V) ν.toCoalgHom x) :
    Comodule.endOfPoint V
        (sigmaCentralizerHom A hσπ hs hν z : WithConv (H →ₐ[E] A ⊗[E] L)).ofConv
        ((includeRight : L →ₐ[E] A ⊗[E] L).toLinearMap.rTensor V v) =
      (z.ofConv (MonoidAlgebra.single x 1) ⊗ₜ[E] (1 : L)) •
        (includeRight : L →ₐ[E] A ⊗[E] L).toLinearMap.rTensor V v := by
  simpa using endOfPoint_pointsHomOfBaseChange_rTensor ν includeRight
    (mapValue (includeLeft : A →ₐ[E] A ⊗[E] L) z) hv

/-- **The image of `sigmaCentralizerHom` is central** in the `σ`-centralizer. -/
theorem sigmaCentralizerHom_mem_center (z : WithConv (MonoidAlgebra E X →ₐ[E] A)) :
    sigmaCentralizerHom A hσπ hs hν z ∈
      Subgroup.center (AlgHom.twistedCentralizerBaseChange σ A b) := by
  refine Subgroup.mem_center_iff.2 fun g ↦ Subtype.ext (Commute.symm ?_).eq
  let : Algebra L (A ⊗[E] L) := rightAlgebra
  have hφ : IsScalarTower.toAlgHom E L (A ⊗[E] L) = includeRight :=
    AlgHom.ext fun a ↦ right_algebraMap_apply a
  -- The space `A ⊗[E] L` has a basis over `L` of elements `a ⊗ 1`, and `σ` fixes these.
  obtain ⟨S, e, he⟩ := exists_basis_forall_eq_one_tmul E L A
  refine Comodule.commute_of_endOfPoint_slopeSpace (τ := map (AlgHom.id E A) σ)
    (e.map (commRight E L A).toLinearEquiv) (fun j ↦ ?_)
    (fun a ↦ by simp [right_algebraMap_apply]) hs
    (c := fun q ↦ z.ofConv (MonoidAlgebra.single (χ q) 1) ⊗ₜ 1) (fun q v hv ↦ ?_) ?_
  · obtain ⟨a, ha⟩ := he j
    simp [ha]
  · rw [hφ]
    exact endOfPoint_sigmaCentralizerHom hσπ hs hν z (hν q hv)
  · rw [hφ]
    exact ((AlgHom.mem_twistedCentralizerBaseChange_iff _).1 g.property).symm

/-- `sigmaCentralizerHom` is natural in the `E`-algebra `A`. -/
theorem mapValue_map_sigmaCentralizerHom (f : A →ₐ[E] A')
    (z : WithConv (MonoidAlgebra E X →ₐ[E] A)) :
    mapValue (map f (AlgHom.id E L))
        (sigmaCentralizerHom A hσπ hs hν z : WithConv (H →ₐ[E] A ⊗[E] L)) =
      sigmaCentralizerHom A' hσπ hs hν (mapValue f z) := by
  rw [coe_sigmaCentralizerHom_apply, coe_sigmaCentralizerHom_apply, mapValue_pointsHomOfBaseChange,
    mapValue_mapValue, mapValue_mapValue, map_comp_includeRight, map_comp_includeLeft,
    AlgHom.comp_id]

/-- Let `B` be an `L`-algebra and let `ψ : A ⊗[E] L → B` be a homomorphism which is the structure
map on `L`. Then `ψ` carries the value of `sigmaCentralizerHom` at `z` to the value of `ν` at the
image of `z` in `D(X)(B)`. -/
theorem mapValue_sigmaCentralizerHom {B : Type*} [CommSemiring B] [Algebra E B] [Algebra L B]
    [IsScalarTower E L B] (ψ : A ⊗[E] L →ₐ[E] B)
    (hψ : ψ.comp includeRight = IsScalarTower.toAlgHom E L B)
    (z : WithConv (MonoidAlgebra E X →ₐ[E] A)) :
    mapValue ψ (sigmaCentralizerHom A hσπ hs hν z : WithConv (H →ₐ[E] A ⊗[E] L)) =
      (AlgHom.baseChangePointsMulEquiv (K := L)).symm (BialgHom.mapDomain ν
        ((pointsMulEquiv (R := L)).symm
          (pointsMulEquiv (R := E) (mapValue (ψ.comp includeLeft) z)))) := by
  rw [coe_sigmaCentralizerHom_apply, mapValue_pointsHomOfBaseChange, hψ, mapValue_mapValue,
    pointsHomOfBaseChange_toAlgHom]

end DiagonalizableGroup

namespace SlopeProtorus

section Bialgebra

variable [Field E] [Field L] [Algebra E L] [Semiring H] [Bialgebra E H] {σ : L →ₐ[E] L}
  {b : WithConv (H →ₐ[E] L)} {π : L}

attribute [local instance] Comodule.baseChange

/-- If `l = r ν_b`, the vectors of slope `q` have weight `⌊q r⌋` for `l`: if there is one which is
not `0`, then `q r` is an integer. Here `l` is regarded as a homomorphism from the diagonalizable
group with character group `ℤ`. -/
private theorem slopeSpace_le_weightSpace_toMultiplicative_comp (hπ : π ≠ 0) (hσπ : σ π = π)
    (h : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ b).slopeSpace π)) {r : ℚ}
    {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}
    (hl : (character L 1).comp l = (scale L r).comp (newtonHom hπ hσπ h)) (q : ℚ) :
    (Comodule.semilinearEndOfPoint H σ b).slopeSpace π q ≤
      DiagonalizableGroup.weightSpace (L ⊗[E] H)
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv L L ℤ).toBialgHom.comp l).toCoalgHom
          (ofAdd ⌊q * r⌋) := by
  rw [← BialgHom.cocharacterWeightSpace_def,
    cocharacterWeightSpace_eq_iSup_slopeSpace H hπ hσπ h hl]
  by_cases hq : (Comodule.semilinearEndOfPoint H σ b).slopeSpace π q = ⊥
  · exact hq ▸ bot_le
  · rw [← weightSpace_newtonHom H hπ hσπ h] at hq
    obtain ⟨m, hm⟩ := exists_intCast_eq_mul_of_weightSpace_ne_bot _ hl hq
    exact le_iSup₂_of_le q (by rw [← hm, Int.floor_intCast]) le_rfl

end Bialgebra

variable {A A' : Type*} [Field E] [Field L] [Algebra E L] [CommSemiring H] [HopfAlgebra E H]
  [CommSemiring A] [Algebra E A] [CommSemiring A'] [Algebra E A'] {σ : L →ₐ[E] L}
  {b : WithConv (H →ₐ[E] L)} {π : L} (hπ : π ≠ 0) (hσπ : σ π = π)
  (h : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ b).slopeSpace π))

variable (A) in
/-- **The central Newton morphism of the `σ`-centralizer**, on points: the homomorphism
`D(A) → J_b(A)` given by the Newton morphism `ν_b`, for a commutative `E`-algebra `A`. Here
`J_b(A) = {g ∈ G(A ⊗[E] L) | b σ(g) = g b}`. -/
noncomputable def newtonCentralizerHom :
    WithConv (CoordinateRing E →ₐ[E] A) →* AlgHom.twistedCentralizerBaseChange σ A b :=
  DiagonalizableGroup.sigmaCentralizerHom A hσπ h.submodule_iSup_eq_top
    (slopeSpace_le_weightSpace_newtonHom H hπ hσπ h)

/-- The underlying point of `newtonCentralizerHom` is the value of `ν_b` at `z`. -/
@[simp]
theorem coe_newtonCentralizerHom_apply (z : WithConv (CoordinateRing E →ₐ[E] A)) :
    (newtonCentralizerHom A hπ hσπ h z : WithConv (H →ₐ[E] A ⊗[E] L)) =
      DiagonalizableGroup.pointsHomOfBaseChange (newtonHom hπ hσπ h)
        (includeRight : L →ₐ[E] A ⊗[E] L) (mapValue (includeLeft : A →ₐ[E] A ⊗[E] L) z) :=
  (rfl)

/-- For a representation `V` of `G`, the value of `newtonCentralizerHom` at `z` acts on the image in
`(A ⊗[E] L) ⊗[E] V` of a vector of slope `q` by the scalar `z([q])`. -/
theorem endOfPoint_newtonCentralizerHom {V : Type*} [AddCommMonoid V] [Module E V]
    [Comodule E H V] (z : WithConv (CoordinateRing E →ₐ[E] A)) {q : ℚ} {v : L ⊗[E] V}
    (hv : v ∈ (Comodule.semilinearEndOfPoint V σ b).slopeSpace π q) :
    Comodule.endOfPoint V
        (newtonCentralizerHom A hπ hσπ h z : WithConv (H →ₐ[E] A ⊗[E] L)).ofConv
        ((includeRight : L →ₐ[E] A ⊗[E] L).toLinearMap.rTensor V v) =
      (z.ofConv (MonoidAlgebra.single (ofAdd q) 1) ⊗ₜ[E] (1 : L)) •
        (includeRight : L →ₐ[E] A ⊗[E] L).toLinearMap.rTensor V v :=
  DiagonalizableGroup.endOfPoint_sigmaCentralizerHom _ _ _ z
    (slopeSpace_le_weightSpace_newtonHom V hπ hσπ h q hv)

/-- **The image of `D(A) → J_b(A)` is central**: the values of `ν_b` commute with `J_b(A)`. -/
theorem newtonCentralizerHom_mem_center (z : WithConv (CoordinateRing E →ₐ[E] A)) :
    newtonCentralizerHom A hπ hσπ h z ∈
      Subgroup.center (AlgHom.twistedCentralizerBaseChange σ A b) :=
  DiagonalizableGroup.sigmaCentralizerHom_mem_center _ _ _ z

/-- **Naturality in `A`** of the homomorphism `D(A) → J_b(A)`. -/
theorem mapValue_map_newtonCentralizerHom (f : A →ₐ[E] A')
    (z : WithConv (CoordinateRing E →ₐ[E] A)) :
    mapValue (map f (AlgHom.id E L))
        (newtonCentralizerHom A hπ hσπ h z : WithConv (H →ₐ[E] A ⊗[E] L)) =
      newtonCentralizerHom A' hπ hσπ h (mapValue f z) :=
  DiagonalizableGroup.mapValue_map_sigmaCentralizerHom _ _ _ f z

/-- **The homomorphism `D → J_b` descends `ν_b`**: for an `L`-algebra `B`, its composite with the
homomorphism `J_b(B) → G(B)` given by the multiplication `B ⊗[E] L → B` is `ν_b` on points. -/
theorem mapValue_productMap_newtonCentralizerHom {B : Type*} [CommSemiring B] [Algebra E B]
    [Algebra L B] [IsScalarTower E L B] (z : WithConv (CoordinateRing E →ₐ[E] B)) :
    mapValue (productMap (AlgHom.id E B) (IsScalarTower.toAlgHom E L B))
        (newtonCentralizerHom B hπ hσπ h z : WithConv (H →ₐ[E] B ⊗[E] L)) =
      (AlgHom.baseChangePointsMulEquiv (K := L)).symm (BialgHom.mapDomain (newtonHom hπ hσπ h)
        ((DiagonalizableGroup.pointsMulEquiv (R := L)).symm
          (DiagonalizableGroup.pointsMulEquiv (R := E) z))) := by
  rw [newtonCentralizerHom, DiagonalizableGroup.mapValue_sigmaCentralizerHom _ _ _ _
    (productMap_right _ _), productMap_left, AlgHom.mapValue_id, MonoidHom.id_apply]

/-- For `b = 1` the homomorphism `D → J_b` is trivial. -/
@[simp]
theorem newtonCentralizerHom_one
    (h : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H σ (1 : WithConv (H →ₐ[E] L))).slopeSpace π)) :
    newtonCentralizerHom A hπ hσπ h = 1 := by
  refine MonoidHom.ext fun z ↦ Subtype.ext ?_
  rw [coe_newtonCentralizerHom_apply, newtonHom_one,
    DiagonalizableGroup.pointsHomOfBaseChange_unitBialgHom_comp_counitBialgHom]
  simp

/-- **Functoriality in the group**: a homomorphism `G → G'`, given by a morphism `f` of coordinate
rings, carries the homomorphism `D → J_b` to the one for the image of `b` in `G'(L)`. -/
theorem mapDomain_newtonCentralizerHom {H' : Type*} [CommSemiring H'] [HopfAlgebra E H']
    (f : H' →ₐc[E] H)
    (h' : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H' σ (BialgHom.mapDomain f b)).slopeSpace π))
    (z : WithConv (CoordinateRing E →ₐ[E] A)) :
    BialgHom.mapDomain f (newtonCentralizerHom A hπ hσπ h z : WithConv (H →ₐ[E] A ⊗[E] L)) =
      newtonCentralizerHom A hπ hσπ h' z := by
  rw [coe_newtonCentralizerHom_apply, coe_newtonCentralizerHom_apply,
    DiagonalizableGroup.mapDomain_pointsHomOfBaseChange, newtonHom_comp_map hπ hσπ h f h']

/-- **Transport under `σ`-conjugation**: the isomorphism `J_b(A) ≃ J_{g b σ(g)⁻¹}(A)` given by
conjugation with `g ∈ G(L)` carries the homomorphism `D(A) → J_b(A)` to the one for
`g b σ(g)⁻¹`. -/
theorem twistedCentralizerBaseChangeCongr_newtonCentralizerHom (g : WithConv (H →ₐ[E] L))
    (h' : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ
      (g * b * (mapValue σ g)⁻¹)).slopeSpace π)) (z : WithConv (CoordinateRing E →ₐ[E] A)) :
    (AlgHom.twistedCentralizerBaseChangeCongr σ A g rfl
        (newtonCentralizerHom A hπ hσπ h z) : WithConv (H →ₐ[E] A ⊗[E] L)) =
      newtonCentralizerHom A hπ hσπ h' z := by
  rw [AlgHom.coe_twistedCentralizerBaseChangeCongr_apply, newtonCentralizerHom,
    newtonCentralizerHom,
    DiagonalizableGroup.coe_sigmaCentralizerHom_apply,
    DiagonalizableGroup.coe_sigmaCentralizerHom_apply, newtonHom_mul_mul_mapValue_inv hπ hσπ h g h',
    DiagonalizableGroup.pointsHomOfBaseChange_comp_pointConjugationBialgEquiv]

section Cocharacter

variable {r : ℚ} {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}
  (hl : (character L 1).comp l = (scale L r).comp (newtonHom hπ hσπ h))

attribute [local instance] Comodule.baseChange

variable (A) in
/-- **The homomorphism to the `σ`-centralizer given by a cocharacter `l = r ν_b`**, on points. For
a cocharacter `l` of `G` over `L` which is a multiple `r ν_b`, this is the homomorphism
`Aˣ → J_b(A)` which sends `u` to `l(u)`, for a commutative `E`-algebra `A`. -/
noncomputable def cocharacterCentralizerHom : Aˣ →* AlgHom.twistedCentralizerBaseChange σ A b :=
  (DiagonalizableGroup.sigmaCentralizerHom A hσπ h.submodule_iSup_eq_top
    (slopeSpace_le_weightSpace_toMultiplicative_comp hπ hσπ h hl)).comp
      (Cocharacter.pointsHom A (AddMonoidAlgebra.toMultiplicativeBialgEquiv E E ℤ).symm.toBialgHom)

private theorem cocharacterCentralizerHom_apply (u : Aˣ) :
    cocharacterCentralizerHom A hπ hσπ h hl u =
      DiagonalizableGroup.sigmaCentralizerHom A hσπ h.submodule_iSup_eq_top
        (slopeSpace_le_weightSpace_toMultiplicative_comp hπ hσπ h hl)
        (Cocharacter.pointsHom A
          (AddMonoidAlgebra.toMultiplicativeBialgEquiv E E ℤ).symm.toBialgHom u) := by
  rw [cocharacterCentralizerHom, MonoidHom.comp_apply]

/-- The underlying point of `cocharacterCentralizerHom` is the value of `l` at `u`. Here `l` is
regarded as a homomorphism from the diagonalizable group with character group `ℤ`, and `u` as a
point of this group. -/
@[simp]
theorem coe_cocharacterCentralizerHom_apply (u : Aˣ) :
    (cocharacterCentralizerHom A hπ hσπ h hl u : WithConv (H →ₐ[E] A ⊗[E] L)) =
      DiagonalizableGroup.pointsHomOfBaseChange
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv L L ℤ).toBialgHom.comp l)
        (includeRight : L →ₐ[E] A ⊗[E] L) (mapValue (includeLeft : A →ₐ[E] A ⊗[E] L)
          (Cocharacter.pointsHom A
            (AddMonoidAlgebra.toMultiplicativeBialgEquiv E E ℤ).symm.toBialgHom u)) := by
  rw [cocharacterCentralizerHom_apply, DiagonalizableGroup.coe_sigmaCentralizerHom_apply]

/-- For a representation `V` of `G`, the value of `cocharacterCentralizerHom` at `u` acts on the
image in `(A ⊗[E] L) ⊗[E] V` of a vector of weight `m` for `l` by the scalar `u ^ m`. -/
theorem endOfPoint_cocharacterCentralizerHom {V : Type*} [AddCommMonoid V] [Module E V]
    [Comodule E H V] (u : Aˣ) {m : ℤ} {v : L ⊗[E] V}
    (hv : v ∈ l.cocharacterWeightSpace (L ⊗[E] V) m) :
    Comodule.endOfPoint V
        (cocharacterCentralizerHom A hπ hσπ h hl u : WithConv (H →ₐ[E] A ⊗[E] L)).ofConv
        ((includeRight : L →ₐ[E] A ⊗[E] L).toLinearMap.rTensor V v) =
      (((u ^ m : Aˣ) : A) ⊗ₜ[E] (1 : L)) •
        (includeRight : L →ₐ[E] A ⊗[E] L).toLinearMap.rTensor V v := by
  rw [BialgHom.cocharacterWeightSpace_def] at hv
  rw [cocharacterCentralizerHom_apply,
    DiagonalizableGroup.endOfPoint_sigmaCentralizerHom _ _ _ _ hv,
    ← DiagonalizableGroup.charOfPoint_apply_coe, ← DiagonalizableGroup.pointsMulEquiv_apply,
    DiagonalizableGroup.pointsMulEquiv_pointsHom_toMultiplicativeBialgEquiv_symm,
    zpowersHom_apply, toAdd_ofAdd]

/-- **The values of the homomorphism `Aˣ → J_b(A)` given by `l = r ν_b` are central.** For `A = E`
this says that `(r ν_b)(u)` is central in `J_b(E)` for every `u ∈ Eˣ`, for instance for a
uniformizer. -/
theorem cocharacterCentralizerHom_mem_center (u : Aˣ) :
    cocharacterCentralizerHom A hπ hσπ h hl u ∈
      Subgroup.center (AlgHom.twistedCentralizerBaseChange σ A b) := by
  rw [cocharacterCentralizerHom_apply]
  exact DiagonalizableGroup.sigmaCentralizerHom_mem_center _ _ _ _

/-- **Naturality in `A`** of the homomorphism `Aˣ → J_b(A)`. -/
theorem mapValue_map_cocharacterCentralizerHom (f : A →ₐ[E] A') (u : Aˣ) :
    mapValue (map f (AlgHom.id E L))
        (cocharacterCentralizerHom A hπ hσπ h hl u : WithConv (H →ₐ[E] A ⊗[E] L)) =
      cocharacterCentralizerHom A' hπ hσπ h hl (Units.map f.toMonoidHom u) := by
  rw [cocharacterCentralizerHom_apply, cocharacterCentralizerHom_apply,
    DiagonalizableGroup.mapValue_map_sigmaCentralizerHom, Cocharacter.mapValue_pointsHom]

/-- Let `B` be an `L`-algebra and let `ψ : A ⊗[E] L → B` be a homomorphism which is the structure
map on `L`. Then `ψ` carries the value of `cocharacterCentralizerHom` at `u` to the value of `l` at
the image of `u` in `Bˣ`. So the homomorphism `𝔾ₘ → J_b` descends `l`. -/
theorem mapValue_cocharacterCentralizerHom {B : Type*} [CommSemiring B] [Algebra E B]
    [Algebra L B] [IsScalarTower E L B] (ψ : A ⊗[E] L →ₐ[E] B)
    (hψ : ψ.comp includeRight = IsScalarTower.toAlgHom E L B) (u : Aˣ) :
    mapValue ψ
        (cocharacterCentralizerHom A hπ hσπ h hl u : WithConv (H →ₐ[E] A ⊗[E] L)) =
      (AlgHom.baseChangePointsMulEquiv (K := L)).symm (Cocharacter.pointsHom B l
        (Units.map (ψ.comp (includeLeft : A →ₐ[E] A ⊗[E] L)).toMonoidHom u)) := by
  -- The isomorphisms of `𝔾ₘ` with the diagonalizable group with character group `ℤ` cancel.
  have hl' : (AddMonoidAlgebra.toMultiplicativeBialgEquiv L L ℤ).symm.toBialgHom.comp
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv L L ℤ).toBialgHom.comp l) = l :=
    BialgHom.ext fun x ↦ by simp
  rw [cocharacterCentralizerHom_apply,
    DiagonalizableGroup.mapValue_sigmaCentralizerHom _ _ _ ψ hψ, Cocharacter.mapValue_pointsHom,
    DiagonalizableGroup.pointsMulEquiv_symm_pointsMulEquiv_pointsHom, Cocharacter.pointsHom_apply,
    Cocharacter.pointsHom_apply, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, hl']

/-- If `r ν_b` is the base change of a cocharacter `l₀` of `G` over `E`, then the homomorphism
`Aˣ → J_b(A) ⊆ G(A ⊗[E] L)` sends `u` to the image of `l₀(u) ∈ G(A)`. -/
theorem coe_cocharacterCentralizerHom_baseChangeCocharacter {l₀ : H →ₐc[E] LaurentPolynomial E}
    (hl₀ : (character L 1).comp (l₀.baseChangeCocharacter L) =
      (scale L r).comp (newtonHom hπ hσπ h)) (u : Aˣ) :
    (cocharacterCentralizerHom A hπ hσπ h hl₀ u : WithConv (H →ₐ[E] A ⊗[E] L)) =
      mapValue (includeLeft : A →ₐ[E] A ⊗[E] L) (Cocharacter.pointsHom A l₀ u) := by
  let _ : Algebra L (A ⊗[E] L) := Algebra.TensorProduct.rightAlgebra
  have h₀ := mapValue_cocharacterCentralizerHom hπ hσπ h hl₀ (AlgHom.id E (A ⊗[E] L))
    (AlgHom.ext fun _ ↦ rfl) u
  rw [AlgHom.mapValue_id, MonoidHom.id_apply, AlgHom.id_comp] at h₀
  rw [h₀, MulEquiv.symm_apply_eq, Cocharacter.mapValue_pointsHom,
    Cocharacter.baseChangePointsMulEquiv_pointsHom]

/-- For `b = 1` the homomorphism `𝔾ₘ → J_b` given by `l = r ν_b` is trivial. -/
@[simp]
theorem cocharacterCentralizerHom_one
    (h : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H σ (1 : WithConv (H →ₐ[E] L))).slopeSpace π))
    (hl : (character L 1).comp l = (scale L r).comp (newtonHom hπ hσπ h)) :
    cocharacterCentralizerHom A hπ hσπ h hl = 1 := by
  -- `l` is trivial, since its composite with the character of slope `1` is.
  have hl₀ : l = (Bialgebra.unitBialgHom L (LaurentPolynomial L)).comp
      (Bialgebra.counitBialgHom L (L ⊗[E] H)) :=
    character_comp_injective L one_ne_zero <| hl.trans <| BialgHom.ext fun x ↦ by
      simp only [newtonHom_one, BialgHom.comp_apply, Bialgebra.unitBialgHom_apply,
        AlgHomClass.commutes]
  have hl₁ : (AddMonoidAlgebra.toMultiplicativeBialgEquiv L L ℤ).toBialgHom.comp l =
      (Bialgebra.unitBialgHom L _).comp (Bialgebra.counitBialgHom L (L ⊗[E] H)) :=
    BialgHom.ext fun x ↦ by
      simp only [hl₀, BialgHom.comp_apply, Bialgebra.unitBialgHom_apply, AlgHomClass.commutes]
  refine MonoidHom.ext fun u ↦ Subtype.ext ?_
  rw [coe_cocharacterCentralizerHom_apply, hl₁,
    DiagonalizableGroup.pointsHomOfBaseChange_unitBialgHom_comp_counitBialgHom]
  simp

/-- **Functoriality in the group**: a homomorphism `G → G'`, given by a morphism `f` of coordinate
rings, carries the homomorphism `𝔾ₘ → J_b` given by `l = r ν_b` to the one given by the cocharacter
`l' = r ν_{b'}`, for the image `b'` of `b` in `G'(L)`. -/
theorem mapDomain_cocharacterCentralizerHom {H' : Type*} [CommSemiring H'] [HopfAlgebra E H']
    (f : H' →ₐc[E] H)
    (h' : DirectSum.IsInternal
      ((Comodule.semilinearEndOfPoint H' σ (BialgHom.mapDomain f b)).slopeSpace π))
    {l' : L ⊗[E] H' →ₐc[L] LaurentPolynomial L}
    (hl' : (character L 1).comp l' = (scale L r).comp (newtonHom hπ hσπ h')) (u : Aˣ) :
    BialgHom.mapDomain f
        (cocharacterCentralizerHom A hπ hσπ h hl u : WithConv (H →ₐ[E] A ⊗[E] L)) =
      cocharacterCentralizerHom A hπ hσπ h' hl' u := by
  have hll' : l' = l.comp (Bialgebra.TensorProduct.map (BialgHom.id L L) f) :=
    character_comp_injective L one_ne_zero <| hl'.trans <| by
      rw [← newtonHom_comp_map hπ hσπ h f h', ← BialgHom.comp_assoc, ← hl, BialgHom.comp_assoc]
  rw [coe_cocharacterCentralizerHom_apply, coe_cocharacterCentralizerHom_apply,
    DiagonalizableGroup.mapDomain_pointsHomOfBaseChange, hll', BialgHom.comp_assoc]

/-- **Transport under `σ`-conjugation**: the isomorphism `J_b(A) ≃ J_{b'}(A)` given by conjugation
with `g ∈ G(L)`, for `b' = g b σ(g)⁻¹`, carries the homomorphism `Aˣ → J_b(A)` given by `l = r ν_b`
to the one given by the cocharacter `l' = r ν_{b'}`. -/
theorem twistedCentralizerBaseChangeCongr_cocharacterCentralizerHom (g : WithConv (H →ₐ[E] L))
    (h' : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ
      (g * b * (mapValue σ g)⁻¹)).slopeSpace π))
    {l' : L ⊗[E] H →ₐc[L] LaurentPolynomial L}
    (hl' : (character L 1).comp l' = (scale L r).comp (newtonHom hπ hσπ h')) (u : Aˣ) :
    (AlgHom.twistedCentralizerBaseChangeCongr σ A g rfl
        (cocharacterCentralizerHom A hπ hσπ h hl u) : WithConv (H →ₐ[E] A ⊗[E] L)) =
      cocharacterCentralizerHom A hπ hσπ h' hl' u := by
  have hll' : l' = l.comp (HopfAlgebra.pointConjugationBialgEquiv
      (AlgHom.baseChangePointsMulEquiv (K := L) g)).toBialgHom :=
    character_comp_injective L one_ne_zero <| hl'.trans <| by
      rw [newtonHom_mul_mul_mapValue_inv hπ hσπ h g h', ← BialgHom.comp_assoc, ← hl,
        BialgHom.comp_assoc]
  rw [AlgHom.coe_twistedCentralizerBaseChangeCongr_apply, coe_cocharacterCentralizerHom_apply,
    coe_cocharacterCentralizerHom_apply, hll', ← BialgHom.comp_assoc,
    DiagonalizableGroup.pointsHomOfBaseChange_comp_pointConjugationBialgEquiv]

/-- **Comparison of `ν_b` and `r ν_b` in `J_b`.** Let `l = r ν_b` for a rational number `r`. The
value of `D(A) → J_b(A)` at the multiple `r z` of `z` is the value of `Aˣ → J_b(A)` at `z([1])`, the
image of `z` under the character of `D` of slope `1`. -/
theorem newtonCentralizerHom_mapDomain_scale (z : WithConv (CoordinateRing E →ₐ[E] A)) :
    newtonCentralizerHom A hπ hσπ h (BialgHom.mapDomain (scale E r) z) =
      cocharacterCentralizerHom A hπ hσπ h hl
        (DiagonalizableGroup.pointsMulEquiv (R := E) z (ofAdd 1)) := by
  refine Subtype.ext <| ofConv_injective <|
    Comodule.eq_of_endOfPoint_rTensor_eq (includeRight : L →ₐ[E] A ⊗[E] L) h.submodule_iSup_eq_top
      (fun q v hv ↦ ?_) Comodule.regular_matrixCoefficientSubalgebra_eq_top
  -- Both sides act on the vectors of slope `q` by a scalar. If there is one which is not `0`, then
  -- `q r` is an integer `m`.
  obtain rfl | hv₀ := eq_or_ne v 0
  · simp only [map_zero]
  obtain ⟨m, hm⟩ := exists_intCast_eq_mul_of_weightSpace_ne_bot _ hl
    ((Submodule.ne_bot_iff _).2 ⟨v, slopeSpace_le_weightSpace_newtonHom H hπ hσπ h q hv, hv₀⟩)
  have hvm : v ∈ l.cocharacterWeightSpace (L ⊗[E] H) m := by
    rw [cocharacterWeightSpace_eq_iSup_slopeSpace H hπ hσπ h hl]
    exact Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hm.symm hv)
  -- The two scalars are the values at `z` of the characters `[q r]` and `[1] ^ m`.
  have hz : (BialgHom.mapDomain (scale E r) z).ofConv (MonoidAlgebra.single (ofAdd q) 1) =
      ((DiagonalizableGroup.pointsMulEquiv (R := E) z (ofAdd 1) ^ m : Aˣ) : A) := by
    rw [BialgHom.mapDomain_apply_apply, scale_single, toAdd_ofAdd, ← hm,
      ← DiagonalizableGroup.charOfPoint_apply_coe, ← DiagonalizableGroup.pointsMulEquiv_apply,
      ← map_zpow, ← ofAdd_zsmul, zsmul_one]
  rw [endOfPoint_cocharacterCentralizerHom _ _ _ _ _ hvm,
    endOfPoint_newtonCentralizerHom _ _ _ _ hv, hz]

/-- **Comparison of `ν_b` and `n ν_b` in `J_b`.** Let `l = n ν_b` for a natural number `n`. The
`n`-th power of the value of `D(A) → J_b(A)` at `z` is the value of `Aˣ → J_b(A)` at `z([1])`, the
image of `z` under the character of `D` of slope `1`. -/
theorem newtonCentralizerHom_pow {n : ℕ}
    (hl : (character L 1).comp l = (scale L n).comp (newtonHom hπ hσπ h))
    (z : WithConv (CoordinateRing E →ₐ[E] A)) :
    newtonCentralizerHom A hπ hσπ h z ^ n =
      cocharacterCentralizerHom A hπ hσπ h hl
        (DiagonalizableGroup.pointsMulEquiv (R := E) z (ofAdd 1)) := by
  rw [← newtonCentralizerHom_mapDomain_scale, mapDomain_scale_natCast, map_pow]

end Cocharacter

end SlopeProtorus

end TauCeti
