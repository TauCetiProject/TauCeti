/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.RankOne
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.BlockScalar
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
import TauCeti.Algebra.AlgebraicGroup.Hopf.PointSeparation
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.ShortExact
import TauCeti.Algebra.Group.Subgroup.Prod
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Simple
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# The block-scalar homomorphism `GL₂ → GSp₂ₘ`

The homomorphism of affine groups `GL₂ → GSp₂ₘ`, `g ↦ (g ⊗ 1, det g)`, is the action of `GL₂` on the
first factor of the symplectic space `R² ⊗ Rᵐ`. For `m = 1` it is the isomorphism `GL₂ ≅ GSp₂`.

Let `K` be a field for which `Sp₂ₘ(K)` is perfect, for example an infinite field. Then a normal
subgroup of `GSp₂ₘ(K)` containing the image of `GL₂(K)` is the whole group. For `m = 0` the
multiplier identifies `GSp₂ₘ(K)` with `Kˣ`, and `diag(1, c)` goes to the pair `(diag(1, c) ⊗ 1, c)`
with multiplier `c`. For `m > 0` one uses moreover that `Sp₂ₘ(K)` is simple modulo its center. So a
homomorphism from `GSp₂ₘ` over a field is trivial once it is trivial on the image of `GL₂`.

## Main definitions

* `TauCeti.SymplecticSimilitude.blockScalarPoints`: the homomorphism on points.
* `TauCeti.SymplecticSimilitude.blockScalarMap`: the homomorphism `GL₂ → GSp₂ₘ`, in coordinates.

## Main results

* `TauCeti.SymplecticSimilitude.pointsMulEquiv_mapDomain_blockScalarMap`: its action on points.
* `TauCeti.SymplecticSimilitude.eq_top_of_normal_of_blockScalarPoints_mem`: the image of `GL₂(K)`
  generates `GSp₂ₘ(K)` as a normal subgroup, if `Sp₂ₘ(K)` is perfect.
* `TauCeti.SymplecticSimilitude.eq_unit_comp_counit_of_comp_blockScalarMap`: a homomorphism from
  `GSp₂ₘ` which is trivial on `GL₂` is trivial.
* `TauCeti.SymplecticSimilitude.blockScalarMap_one_eq_coordinateIsoGLTwo_hom`: the case `m = 1`.

## References

The coordinate morphism and the proof of its action on points follow
`TauCeti.ConstantFormSimilitude.scalarMulMap` and
`TauCeti.ConstantFormSimilitude.pointsMulEquiv_toConv_comp_scalarMulMap`, the case of multiplication
by scalars.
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

/-- The block-scalar homomorphism is injective on points, for `m ≠ 0`. -/
theorem blockScalarPoints_injective [NeZero m] : Function.Injective (blockScalarPoints R m A) :=
  fun g h hgh ↦ GSp.blockScalarFin_injective (m := m) <| by
    simpa only [coe_blockScalarPoints] using congrArg (fun p ↦ p.val.1) hgh

/-- The block-scalar homomorphism carries `diag(1, c)` to the value `(μ(c), c)` of the section of
the multiplier. -/
theorem blockScalarPoints_diagonal_eq_siegelCocharacterPoints (c : Aˣ) :
    blockScalarPoints R m A (GeneralLinearGroup.diagonal ![1, c]) =
      siegelCocharacterPoints R m A c := by
  refine Subtype.ext (Prod.ext ?_ (Units.ext ?_))
  · simp [GSp.blockScalarFin_diagonal_eq_siegelCocharacterFin]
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
a field `K` for which `Sp₂ₘ(K)` is perfect. This holds when `K` has at least four elements
(`TauCeti.GLSymplecticFin.commutator_eq_top_of_four_le_enatCard`). -/
theorem eq_top_of_normal_of_blockScalarPoints_mem {K : Type w} [Field K] [Algebra R K]
    (hperfect : commutator (GLSymplecticFin m K) = ⊤) (N : Subgroup (pointsSubgroup R m K))
    [N.Normal] (hN : ∀ g, blockScalarPoints R m K g ∈ N) : N = ⊤ := by
  -- The similitudes with multiplier `1` are the symplectic matrices.
  let E : (multiplierPoints R m K).ker ≃* GLSymplecticFin m K :=
    Subgroup.kerSndEquiv multiplierPoints_apply fun h ↦ by
      rw [mem_pointsSubgroup_iff, Units.val_one, one_smul, GLSymplecticFin.mem_iff]
  let ι := (multiplierPoints R m K).ker.subtype.comp E.symm.toMonoidHom
  have hι (p) : ι (E p) = p := by
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
      Subgroup.subtype_apply]
  -- For `m > 0` the symplectic group is simple modulo its center, and `[[1, 1], [0, 1]] ⊗ 1` is not
  -- central. For `m = 0` it is trivial.
  have hSp : N.comap ι = ⊤ := by
    by_contra hne
    rcases eq_or_ne m 0 with rfl | hm
    · have := GLSymplecticFin.subsingleton_zero K
      exact hne (Subsingleton.elim _ _)
    let u : GL (Fin 2) K := GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp)
    have hu : blockScalarPoints R m K u ∈ (multiplierPoints R m K).ker := by
      rw [MonoidHom.mem_ker, multiplierPoints_apply, coe_blockScalarPoints]
      exact Units.ext (by simp [u, GeneralLinearGroup.val_det_apply])
    have hmem : E ⟨_, hu⟩ ∈ N.comap ι := Subgroup.mem_comap.2 ((hι ⟨_, hu⟩).symm ▸ hN u)
    obtain ⟨c, hc, -⟩ := (GLSymplecticFin.mem_center_iff _).1
      (GLSymplecticFin.le_center_of_normal_of_ne_top hperfect _ hne hmem)
    have i : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    have hij := congrFun (congrFun hc (finSumFinEquiv (.inl i))) (finSumFinEquiv (.inr i))
    rw [Subgroup.coe_kerSndEquiv_apply, coe_blockScalarPoints, GSp.coe_blockScalarFin,
      Matrix.scalar_apply,
      Matrix.diagonal_apply_ne _ (finSumFinEquiv.injective.ne Sum.inl_ne_inr), submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hij
    simp [u] at hij
  refine eq_top_iff.2 fun p _ ↦ ?_
  -- Divide `p` by the image of `diag(1, c)`, where `c` is the multiplier of `p`.
  have hσ := multiplierPoints_siegelCocharacterPoints (R := R) (m := m) (multiplierPoints R m K p)
  rw [← blockScalarPoints_diagonal_eq_siegelCocharacterPoints] at hσ
  set σ := blockScalarPoints R m K (GeneralLinearGroup.diagonal ![1, multiplierPoints R m K p])
  have hker : p * σ⁻¹ ∈ (multiplierPoints R m K).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hσ, mul_inv_cancel]
  have hp : ι (E ⟨_, hker⟩) ∈ N := Subgroup.mem_comap.1 (hSp ▸ Subgroup.mem_top _)
  rw [hι] at hp
  exact (N.mul_mem_cancel_right (N.inv_mem (hN _))).1 hp

end Points

/-- The block-scalar homomorphism is natural in the value algebra, in the form used by
`CommHopfAlgCat.homOfPoints`. -/
private theorem blockScalarPoints_mapValue_eq {A : Type w} [CommRing A] [Algebra R A]
    {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (q : HopfAlgebra.points (R := R) (H := GeneralLinear.coordinateHopfAlgebra R 2)
      (CommAlgCat.of R A))
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R A))
    (h : blockScalarPoints R m A (GeneralLinear.pointsMulEquiv 2 q) = pointsMulEquiv R m A p) :
    blockScalarPoints R m B (GeneralLinear.pointsMulEquiv 2
        (AlgHom.mapValue (H := GeneralLinear.coordinateHopfAlgebra R 2) φ q)) =
      pointsMulEquiv R m B (AlgHom.mapValue (H := coordinateHopfAlgebra R m) φ p) := by
  rw [pointsMulEquiv_mapValue, ← h, pointsSubgroupMap_blockScalarPoints,
    GeneralLinear.pointsMulEquiv_mapValue]

/-- **The block-scalar homomorphism `GL₂ → GSp₂ₘ`, in coordinates**: the morphism of coordinate Hopf
algebras `O(GSp₂ₘ) ⟶ O(GL₂)` of `g ↦ (g ⊗ 1, det g)`. -/
noncomputable def blockScalarMap :
    coordinateHopfAlgebra R m ⟶ GeneralLinear.coordinateHopfAlgebra R 2 :=
  CommHopfAlgCat.homOfPoints (fun A ↦ pointsSubgroup R m A)
    (fun A ↦ ((blockScalarPoints R m A).comp (GeneralLinear.pointsMulEquiv 2).toMonoidHom).toMulHom)
    (fun A ↦ pointsMulEquiv R m A)
    fun f ↦ blockScalarPoints_mapValue_eq R m f.hom

variable {A : Type w} [CommRing A] [Algebra R A]

/-- **On points, `blockScalarMap` is `g ↦ (g ⊗ 1, det g)`**, for value algebras in any universe. -/
-- Simplify before `BialgHom.mapDomain` is unfolded.
@[simp↓]
theorem pointsMulEquiv_mapDomain_blockScalarMap
    (q : HopfAlgebra.points (R := R) (H := GeneralLinear.coordinateHopfAlgebra R 2)
      (CommAlgCat.of R A)) :
    pointsMulEquiv R m A (BialgHom.mapDomain (blockScalarMap R m).hom q) =
      blockScalarPoints R m A (GeneralLinear.pointsMulEquiv 2 q) := by
  rw [BialgHom.mapDomain_apply]
  unfold blockScalarMap
  exact CommHopfAlgCat.apply_comp_homOfPoints (A := CommAlgCat.of R A) _ _ _
    (fun f ↦ blockScalarPoints_mapValue_eq R m f.hom)
    (fun q ↦ blockScalarPoints R m A (GeneralLinear.pointsMulEquiv 2 q))
    (pointsMulEquiv R m A) (fun _ φ ↦ blockScalarPoints_mapValue_eq R m φ) q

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
    refine eq_top_of_normal_of_blockScalarPoints_mem
      GLSymplecticFin.commutator_eq_top_of_infinite _ fun g ↦ ?_
    obtain ⟨q, rfl⟩ := (GeneralLinear.pointsMulEquiv (R := k) 2).surjective g
    rw [MonoidHom.mem_ker, ← pointsMulEquiv_mapDomain_blockScalarMap, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, ← MonoidHom.comp_apply,
      ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp, h,
      _root_.CommHopfAlgCat.hom_ofHom, BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom]
  have := isReduced_of_smooth k (coordinateHopfAlgebra k m)
  refine _root_.CommHopfAlgCat.hom_ext
    (BialgHom.eq_unit_comp_counit_of_forall_mapDomain_eq_one K fun p ↦ ?_)
  have hp : F (pointsMulEquiv k m K p) = 1 := MonoidHom.mem_ker.1 (hF ▸ Subgroup.mem_top _)
  rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at hp

/-- For `m = 1` the block-scalar homomorphism is the isomorphism `GL₂ ≅ GSp₂`. -/
theorem blockScalarMap_one_eq_coordinateIsoGLTwo_hom :
    blockScalarMap R 1 = (coordinateIsoGLTwo R).hom := by
  rw [← cancel_epi (coordinateIsoGLTwo R).inv, Iso.inv_hom_id, coordinateIsoGLTwo_inv]
  refine CommHopfAlgCat.hom_ext_of_apply_points (fun _ ↦ GeneralLinear.pointsMulEquiv 2)
    (fun _ ↦ (GeneralLinear.pointsMulEquiv 2).injective) fun A q ↦ ?_
  -- A point `g` of `GL₂` goes to `(g ⊗ 1, det g)` and back to `g ⊗ 1 = g`.
  have h := (ConstantFormSimilitude.pointsMulEquiv_matrixProjection R 2 (JFin 1 R) A
    (BialgHom.mapDomain (blockScalarMap R 1).hom q)).trans
      ((congrArg (fun p ↦ p.val.1) (pointsMulEquiv_mapDomain_blockScalarMap R 1 q)).trans
        ((congrArg Prod.fst (coe_blockScalarPoints _)).trans (GSp.blockScalarFin_fin_one _)))
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ← BialgHom.mapDomain_apply] at h
  rw [← BialgHom.mapDomain_apply, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, h, _root_.CommHopfAlgCat.hom_id, AlgHom.comp_id, toConv_ofConv]

end TauCeti.SymplecticSimilitude
