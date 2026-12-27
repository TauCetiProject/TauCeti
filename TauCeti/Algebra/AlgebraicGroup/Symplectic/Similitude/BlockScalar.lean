/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.RankOne
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.BlockScalar
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.ShortExact
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Simple
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# The block-scalar homomorphism `GL₂ → GSp₂ₘ`

The homomorphism of affine groups `GL₂ → GSp₂ₘ`, `g ↦ (g ⊗ 1, det g)`, is the action of `GL₂` on the
first factor of the symplectic space `R² ⊗ Rᵐ`. For `m = 1` it is the isomorphism `GL₂ ≅ GSp₂`.

Over an infinite field `K` a normal subgroup of `GSp₂ₘ(K)` containing the image of `GL₂(K)` is the
whole group: `Sp₂ₘ(K)` is simple modulo its center, and the multiplier of `diag(1, c) ⊗ 1` is `c`.
So a homomorphism from `GSp₂ₘ` over a field is trivial once it is trivial on the image of `GL₂`.

## Main definitions

* `TauCeti.SymplecticSimilitude.blockScalarPoints`: the homomorphism on points.
* `TauCeti.SymplecticSimilitude.blockScalarMap`: the homomorphism `GL₂ → GSp₂ₘ`, in coordinates.

## Main results

* `TauCeti.SymplecticSimilitude.pointsMulEquiv_mapDomain_blockScalarMap`: its action on points.
* `TauCeti.SymplecticSimilitude.eq_top_of_normal_of_blockScalarPoints_mem`: the image of `GL₂(K)`
  generates `GSp₂ₘ(K)` as a normal subgroup.
* `TauCeti.SymplecticSimilitude.eq_unit_comp_counit_of_comp_blockScalarMap`: a homomorphism from
  `GSp₂ₘ` which is trivial on `GL₂` is trivial.
* `TauCeti.SymplecticSimilitude.blockScalarMap_one`: the case `m = 1`.
-/

public section

open CategoryTheory Matrix WithConv

namespace TauCeti.SymplecticSimilitude

universe u w

variable (R : Type u) [CommRing R] (m : ℕ)

section Points

variable (A : Type w) [CommRing A] [Algebra R A]

/-- **The block-scalar homomorphism on points**, `GL₂(A) → GSp₂ₘ(A)`, `g ↦ (g ⊗ 1, det g)`. -/
def blockScalarPoints : GL (Fin 2) A →* pointsSubgroup R m A :=
  ((GSp.blockScalarFin m).prod GeneralLinearGroup.det).codRestrict _ fun g ↦
    (mem_pointsSubgroup_iff _).2 (GSp.blockScalarFin_mul_JFin_mul_transpose g)

variable {R m A}

/-- The similitude `blockScalarPoints R m A g` is `(g ⊗ 1, det g)`. -/
@[simp]
theorem coe_blockScalarPoints (g : GL (Fin 2) A) :
    (blockScalarPoints R m A g : GL (Fin (m + m)) A × Aˣ) =
      (GSp.blockScalarFin m g, GeneralLinearGroup.det g) :=
  (rfl)

/-- The block-scalar homomorphism carries `diag(1, c)` to the value `(μ(c), c)` of the section of
the multiplier. -/
theorem blockScalarPoints_diagonal_one (c : Aˣ) :
    blockScalarPoints R m A (GeneralLinearGroup.diagonal ![1, c]) =
      siegelCocharacterPoints R m A c := by
  refine Subtype.ext (Prod.ext ?_ (Units.ext ?_))
  · simp [GSp.blockScalarFin_diagonal_one]
  · simp

/-- The block-scalar homomorphism is natural in the value algebra. -/
theorem pointsSubgroupMap_blockScalarPoints {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (g : GL (Fin 2) A) :
    ConstantFormSimilitude.pointsSubgroupMap R (m + m) (JFin m R) φ (blockScalarPoints R m A g) =
      blockScalarPoints R m B (GeneralLinearGroup.map (φ : A →+* B) g) := by
  refine Subtype.ext (Prod.ext ?_ (Units.ext ?_))
  · simp
  · simpa [GeneralLinearGroup.val_det_apply] using (φ : A →+* B).map_det g.val

/-- **A normal subgroup of `GSp₂ₘ(K)` containing the block-scalar similitudes is everything**, over
an infinite field `K`. -/
theorem eq_top_of_normal_of_blockScalarPoints_mem {K : Type w} [Field K] [Infinite K] [Algebra R K]
    (N : Subgroup (pointsSubgroup R m K)) [N.Normal] (hN : ∀ g, blockScalarPoints R m K g ∈ N) :
    N = ⊤ := by
  let ι : GLSymplecticFin m K →* pointsSubgroup R m K :=
    ((MonoidHom.inl _ _).comp (GLSymplecticFin m K).subtype).codRestrict _ fun h ↦
      mk_one_mem_pointsSubgroup h.property
  -- The symplectic group is simple modulo its center, and `[[1, 1], [0, 1]] ⊗ 1` is not central.
  have hSp : N.comap ι = ⊤ := by
    by_contra hne
    rcases eq_or_ne m 0 with rfl | hm
    · have := GLSymplecticFin.subsingleton_zero K
      exact hne (Subsingleton.elim _ _)
    let u : GL (Fin 2) K := GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp)
    have hdet : GeneralLinearGroup.det u = 1 := Units.ext (by
      simp [u, GeneralLinearGroup.val_det_apply, GeneralLinearGroup.mkOfDetNeZero])
    have hmem : (⟨GSp.blockScalarFin m u, ((mem_ker_multiplierPoints_iff
        (blockScalarPoints R m K u)).1 (by simp [hdet])).1⟩ : GLSymplecticFin m K) ∈
          N.comap ι := by
      rw [Subgroup.mem_comap]
      convert hN u using 1
      exact Subtype.ext (Prod.ext rfl hdet.symm)
    obtain ⟨c, hc, -⟩ := (GLSymplecticFin.mem_center_iff _).1
      (GLSymplecticFin.le_center_of_normal_of_ne_top GLSymplecticFin.commutator_eq_top_of_infinite _
        hne hmem)
    have i : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    have hij := congrFun (congrFun hc (finSumFinEquiv (.inl i))) (finSumFinEquiv (.inr i))
    rw [GSp.coe_blockScalarFin, Matrix.scalar_apply,
      Matrix.diagonal_apply_ne _ (finSumFinEquiv.injective.ne Sum.inl_ne_inr), submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hij
    simp [u, GeneralLinearGroup.mkOfDetNeZero] at hij
  refine eq_top_iff.2 fun p _ ↦ ?_
  -- Divide `p` by the similitude `diag(1, c) ⊗ 1` with the same multiplier.
  let σ := blockScalarPoints R m K (GeneralLinearGroup.diagonal ![1, multiplierPoints R m K p])
  have hσ : multiplierPoints R m K σ = multiplierPoints R m K p := by
    rw [show σ = _ from blockScalarPoints_diagonal_one _, multiplierPoints_siegelCocharacterPoints]
  have hker := (mem_ker_multiplierPoints_iff (p * σ⁻¹)).1
    (by rw [MonoidHom.mem_ker, map_mul, map_inv, hσ, mul_inv_cancel])
  have hp : ι ⟨_, hker.1⟩ ∈ N := Subgroup.mem_comap.1 (hSp ▸ Subgroup.mem_top _)
  have hι : ι ⟨_, hker.1⟩ = p * σ⁻¹ := Subtype.ext (Prod.ext rfl hker.2.symm)
  exact (N.mul_mem_cancel_right (N.inv_mem (hN _))).1 (hι ▸ hp)

end Points

/-- The block-scalar homomorphism on the points of `GL₂` with values in a fixed algebra. -/
private noncomputable def blockScalarPointsHom (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := GeneralLinear.coordinateHopfAlgebra R 2)
        (CommAlgCat.of R A) →*
      HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R A) :=
  (pointsMulEquiv R m A).symm.toMonoidHom.comp
    ((blockScalarPoints R m A).comp (GeneralLinear.pointsMulEquiv 2).toMonoidHom)

private theorem pointsMulEquiv_blockScalarPointsHom (A : Type w) [CommRing A] [Algebra R A]
    (q : HopfAlgebra.points (R := R) (H := GeneralLinear.coordinateHopfAlgebra R 2)
      (CommAlgCat.of R A)) :
    pointsMulEquiv R m A (blockScalarPointsHom R m A q) =
      blockScalarPoints R m A (GeneralLinear.pointsMulEquiv 2 q) :=
  (pointsMulEquiv R m A).apply_symm_apply _

private theorem mapValue_blockScalarPointsHom {A : Type w} [CommRing A] [Algebra R A]
    {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (q : HopfAlgebra.points (R := R) (H := GeneralLinear.coordinateHopfAlgebra R 2)
      (CommAlgCat.of R A)) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R m) φ (blockScalarPointsHom R m A q) =
      blockScalarPointsHom R m B
        (AlgHom.mapValue (H := GeneralLinear.coordinateHopfAlgebra R 2) φ q) := by
  apply (pointsMulEquiv R m B).injective
  rw [pointsMulEquiv_mapValue, pointsMulEquiv_blockScalarPointsHom,
    pointsMulEquiv_blockScalarPointsHom, pointsSubgroupMap_blockScalarPoints,
    GeneralLinear.pointsMulEquiv_mapValue]

/-- The block-scalar homomorphism, naturally on the functor of points of `GL₂`. -/
private noncomputable def blockScalarPointsMap :
    HopfAlgebra.pointsFunctor.{u, u, u} (R := R) (H := GeneralLinear.coordinateHopfAlgebra R 2) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R m) where
  app A := GrpCat.ofHom (blockScalarPointsHom R m A)
  naturality {A B} f := by
    ext q
    -- Evaluate categorical composition before rewriting the functor's action on points.
    change blockScalarPointsHom R m B ((HopfAlgebra.pointsFunctor.map f) q) =
      (HopfAlgebra.pointsFunctor.map f) (blockScalarPointsHom R m A q)
    exact (congrArg (blockScalarPointsHom R m B)
      (HopfAlgebra.pointsFunctor_map_eq_mapValue f q)).trans
      ((mapValue_blockScalarPointsHom R m f.hom q).symm.trans
        (HopfAlgebra.pointsFunctor_map_eq_mapValue f (blockScalarPointsHom R m A q)).symm)

/-- **The block-scalar homomorphism `GL₂ → GSp₂ₘ`, in coordinates**: the morphism of coordinate Hopf
algebras `O(GSp₂ₘ) ⟶ O(GL₂)` of `g ↦ (g ⊗ 1, det g)`. -/
noncomputable def blockScalarMap :
    coordinateHopfAlgebra R m ⟶ GeneralLinear.coordinateHopfAlgebra R 2 :=
  CommHopfAlgCat.homOfPointsMap (blockScalarPointsMap R m)

variable {A : Type w} [CommRing A] [Algebra R A]

/-- **On points, `blockScalarMap` is `g ↦ (g ⊗ 1, det g)`**, for value algebras in any universe. -/
theorem pointsMulEquiv_mapDomain_blockScalarMap
    (q : HopfAlgebra.points (R := R) (H := GeneralLinear.coordinateHopfAlgebra R 2)
      (CommAlgCat.of R A)) :
    pointsMulEquiv R m A (BialgHom.mapDomain (blockScalarMap R m).hom q) =
      blockScalarPoints R m A (GeneralLinear.pointsMulEquiv 2 q) := by
  have h := CommHopfAlgCat.mapPointsFunctor_homOfPointsMap_app (blockScalarPointsMap R m)
    (CommAlgCat.of R A) q
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ← BialgHom.mapDomain_apply] at h
  -- The component of `blockScalarPointsMap` is `GrpCat.ofHom (blockScalarPointsHom R m _)`; its
  -- source and target are spelled as values of `HopfAlgebra.pointsFunctor`, so the lemma is given
  -- as a term.
  have happ : (blockScalarPointsMap R m).app
      (CommAlgCat.of R (GeneralLinear.coordinateHopfAlgebra R 2))
      (toConv (AlgHom.id R (GeneralLinear.coordinateHopfAlgebra R 2))) =
      blockScalarPointsHom R m (GeneralLinear.coordinateHopfAlgebra R 2)
        (toConv (AlgHom.id R (GeneralLinear.coordinateHopfAlgebra R 2))) :=
    GrpCat.ofHom_apply (blockScalarPointsHom R m (GeneralLinear.coordinateHopfAlgebra R 2)) _
  rw [blockScalarMap, h, happ, mapValue_blockScalarPointsHom, pointsMulEquiv_blockScalarPointsHom]
  simp

/-- **`GL₂` generates `GSp₂ₘ` as a normal subgroup**: over a field, a homomorphism from `GSp₂ₘ`
which is trivial on the block-scalar similitudes is trivial. -/
theorem eq_unit_comp_counit_of_comp_blockScalarMap {k : Type u} [Field k]
    {Q : _root_.CommHopfAlgCat.{u} k} (f : Q ⟶ coordinateHopfAlgebra k m)
    (h : f ≫ blockScalarMap k m = _root_.CommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k Q))) :
    f = _root_.CommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k Q)) := by
  let K := AlgebraicClosure k
  let F : pointsSubgroup k m K →* WithConv (Q →ₐ[k] K) :=
    (BialgHom.mapDomain f.hom).comp (pointsMulEquiv k m K).symm.toMonoidHom
  have hF : F.ker = ⊤ := by
    refine eq_top_of_normal_of_blockScalarPoints_mem _ fun g ↦ ?_
    obtain ⟨q, rfl⟩ := (GeneralLinear.pointsMulEquiv (R := k) 2).surjective g
    rw [MonoidHom.mem_ker, ← pointsMulEquiv_mapDomain_blockScalarMap]
    refine ofConv_injective (AlgHom.ext fun x ↦ ?_)
    have hx := congrArg (fun φ ↦ q.ofConv (φ.hom x)) h
    simpa [F, AlgHom.convOne_apply, BialgHom.mapDomain_apply_apply] using hx
  have := isReduced_of_smooth k (coordinateHopfAlgebra k m)
  refine _root_.CommHopfAlgCat.hom_ext (BialgHom.coe_toAlgHom_injective (AlgHom.ext fun x ↦ ?_))
  rw [← sub_eq_zero]
  refine ((forall_algHom_apply_eq_zero_iff_isNilpotent (k := k) (K := K) _).1 fun p ↦ ?_).eq_zero
  have hp : F (pointsMulEquiv k m K (toConv p)) = 1 := by
    rw [← MonoidHom.mem_ker, hF]
    exact Subgroup.mem_top _
  have hx := DFunLike.congr_fun (congrArg ofConv hp) x
  simpa [F, AlgHom.convOne_apply, BialgHom.mapDomain_apply_apply, sub_eq_zero] using hx

/-- For `m = 1` the block-scalar homomorphism is the isomorphism `GL₂ ≅ GSp₂`. -/
theorem blockScalarMap_one : blockScalarMap R 1 = (coordinateIsoGLTwo R).hom := by
  rw [← cancel_epi (coordinateIsoGLTwo R).inv, Iso.inv_hom_id, coordinateIsoGLTwo_inv]
  let q := toConv (AlgHom.id R (GeneralLinear.coordinateHopfAlgebra R 2))
  -- The generic point of `GL₂` goes to `(g ⊗ 1, det g)` and back to `g ⊗ 1 = g`.
  have h := (GeneralLinear.pointsMulEquiv 2).injective
    ((ConstantFormSimilitude.pointsMulEquiv_matrixProjection R 2 (JFin 1 R)
      (CommAlgCat.of R (GeneralLinear.coordinateHopfAlgebra R 2))
      (BialgHom.mapDomain (blockScalarMap R 1).hom q)).trans
        ((congrArg (fun p ↦ p.val.1) (pointsMulEquiv_mapDomain_blockScalarMap R 1 q)).trans
          (GSp.blockScalarFin_one _)))
  refine _root_.CommHopfAlgCat.hom_ext (BialgHom.coe_toAlgHom_injective (AlgHom.ext fun x ↦ ?_))
  have hx := DFunLike.congr_fun (congrArg ofConv h) x
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at hx
  exact (BialgHom.mapDomain_apply_apply _ _ _).symm.trans hx

end TauCeti.SymplecticSimilitude
