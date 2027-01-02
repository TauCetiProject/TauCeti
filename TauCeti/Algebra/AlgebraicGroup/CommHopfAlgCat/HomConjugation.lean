/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.GroupTheory.GroupAction.Defs
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Conjugation

/-!
# Conjugation on affine group homomorphisms

The ground-ring points of an affine group act on algebraic homomorphisms into it by
postcomposition with inner automorphisms. In Hopf coordinates these homomorphisms are arrows
out of the coordinate algebra of the target. Composition with a group homomorphism is equivariant
relative to its map on points, and central points act trivially.
-/

public section

open CategoryTheory TauCeti

namespace CommHopfAlgCat

universe u v

variable {R : Type u} [CommRing R] {H K L : CommHopfAlgCat.{u} R}

/-- Ground-ring points act on algebraic homomorphisms into their group by conjugation.
The opposite endomorphism monoid accounts for contravariance of Hopf coordinates. -/
noncomputable instance instMulActionHom :
    MulAction (HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R))
    (H ⟶ L) :=
  MulAction.compHom (H ⟶ L) (M := (End H)ᵐᵒᵖ)
    { toFun := fun g ↦ MulOpposite.op (End.of (H.innerConjugationIso g).hom)
      map_one' := congrArg (fun e : H ≅ H ↦ MulOpposite.op (End.of e.hom))
        H.innerConjugationIso_one
      map_mul' := fun g g' ↦ congrArg (fun e : H ≅ H ↦ MulOpposite.op (End.of e.hom))
        (H.innerConjugationIso_mul g g') }

/-- Conjugation acts by precomposition in Hopf coordinates. -/
theorem smul_hom_def (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R))
    (h : H ⟶ L) : g • h = (H.innerConjugationIso g).hom ≫ h :=
  (rfl)

/-- Conjugation fixes the trivial affine group homomorphism. -/
-- Match the trivial homomorphism before `ofHom_comp` expands it into two arrows.
@[simp↓]
theorem smul_hom_unit_comp_counit
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    g • ofHom ((Bialgebra.unitBialgHom R L).comp (Bialgebra.counitBialgHom R H)) =
      ofHom ((Bialgebra.unitBialgHom R L).comp (Bialgebra.counitBialgHom R H)) := by
  rw [smul_hom_def]
  apply hom_ext
  ext x
  simp [Bialgebra.counitBialgHom_apply]

/-- Evaluation of a conjugated algebraic homomorphism on any algebra of points. -/
theorem Hom.mapDomain_smul_apply (h : H ⟶ L)
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R))
    (A : CommAlgCat.{v} R) (s : HopfAlgebra.points (R := R) (H := L) A) :
    BialgHom.mapDomain (A := A) (g • h).hom s =
      HopfAlgebra.extendPoint H A g * BialgHom.mapDomain h.hom s *
        (HopfAlgebra.extendPoint H A g)⁻¹ := by
  have hmap : BialgHom.mapDomain h.hom s = h.mapPointsFunctor.app A s :=
    (BialgHom.mapDomain_apply h.hom s).trans (h.mapPointsFunctor_app_apply A s).symm
  calc
    _ = (g • h).mapPointsFunctor.app A s :=
      (BialgHom.mapDomain_apply (g • h).hom s).trans
        (Hom.mapPointsFunctor_app_apply (g • h) A s).symm
    _ = _ := by
      rw [smul_hom_def, Hom.mapPointsFunctor_comp_app_apply,
        mapPointsFunctor_innerConjugationIso_hom]
      exact hmap ▸ HopfAlgebra.innerConjugationPointNatIso_hom_app_apply H g A
        (BialgHom.mapDomain h.hom s)

/-- Evaluation of a conjugated algebraic homomorphism on ground-ring points: conjugating a
homomorphism by `g` conjugates its values by `g`. -/
-- `HopfAlgebra.points` at `CommAlgCat.of R R` is the group of `R`-points by definition. The action
-- on homomorphisms is stated for that spelling.
theorem Hom.mapDomain_smul_apply_self (h : H ⟶ L)
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R))
    (s : WithConv (L →ₐ[R] R)) :
    BialgHom.mapDomain (g • h).hom s =
      (g : WithConv (H →ₐ[R] R)) * BialgHom.mapDomain h.hom s * (g : WithConv (H →ₐ[R] R))⁻¹ := by
  have hg := h.mapDomain_smul_apply g (CommAlgCat.of R R) s
  rwa [HopfAlgebra.extendPoint_self] at hg

/-- A morphism of target groups intertwines conjugation along its map on ground-ring points. -/
theorem Hom.comp_smul (f : K ⟶ H)
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) (h : H ⟶ L) :
    f ≫ (g • h) = BialgHom.mapDomain f.hom g • (f ≫ h) := by
  have hmap : BialgHom.mapDomain f.hom g = f.mapPointsFunctor.app (CommAlgCat.of R R) g :=
    (BialgHom.mapDomain_apply f.hom g).trans (f.mapPointsFunctor_app_apply _ g).symm
  rw [smul_hom_def g, smul_hom_def (BialgHom.mapDomain f.hom g)]
  exact (congrArg (fun p : HopfAlgebra.points (R := R) (H := K) (CommAlgCat.of R R) ↦
    (K.innerConjugationIso p).hom ≫ f ≫ h) hmap).trans
      (f.innerConjugationIso_hom_comp_assoc g h) |>.symm

/-- Conjugation of an algebraic homomorphism by a point of its target commutes with restriction
along a homomorphism to its source. -/
theorem Hom.smul_comp {M : CommHopfAlgCat.{u} R}
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) (h : H ⟶ L) (f : L ⟶ M) :
    (g • h) ≫ f = g • (h ≫ f) := by
  rw [smul_hom_def, smul_hom_def, Category.assoc]

/-- A ground-ring point stabilizes an algebraic homomorphism exactly when its extension to the
coordinate algebra of the source commutes with the image of the universal point. -/
theorem Hom.mem_stabilizer_iff_commute_universal (h : H ⟶ L)
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    g ∈ MulAction.stabilizer _ h ↔
      Commute (HopfAlgebra.extendPoint H (CommAlgCat.of R L) g)
        (BialgHom.mapDomain (A := CommAlgCat.of R L) h.hom (WithConv.toConv (AlgHom.id R L))) := by
  -- The value of `h` at the universal point is `h` itself.
  have hx : BialgHom.mapDomain (A := L) h.hom (WithConv.toConv (AlgHom.id R L)) =
      WithConv.toConv h.hom.toAlgHom := by
    rw [BialgHom.mapDomain_toConv, AlgHom.mapValue_id, MonoidHom.id_apply]
  -- In coordinates, `g` acts on `h` by precomposition with the conjugation by `g`.
  have hsmul : (g • h).hom.toAlgHom =
      h.hom.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g) := by
    rw [smul_hom_def, hom_comp, BialgHom.comp_toAlgHom, innerConjugationIso_hom_toAlgHom]
  rw [hx, HopfAlgebra.extendPoint_apply, ← AlgHom.mapValue_apply,
    HopfAlgebra.commute_mapValue_iff_comp_pointConjugationAlgHom_eq, WithConv.ofConv_toConv,
    ← hsmul]
  exact ⟨fun hg ↦ by rw [MulAction.mem_stabilizer_iff.mp hg],
    fun hg ↦ hom_ext (BialgHom.coe_toAlgHom_injective hg)⟩

/-- A ground-ring point stabilizes an algebraic homomorphism exactly when its extensions
commute with the image on every algebra of points. The universal source point already
detects this condition (`CommHopfAlgCat.Hom.mem_stabilizer_iff_commute_universal`). -/
theorem Hom.mem_stabilizer_iff (h : H ⟶ L)
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    g ∈ MulAction.stabilizer _ h ↔
      ∀ (A : CommAlgCat.{u} R) (s : HopfAlgebra.points (R := R) (H := L) A),
        Commute (HopfAlgebra.extendPoint H A g) (BialgHom.mapDomain (A := A) h.hom s) :=
  ⟨fun hg A s ↦ mul_inv_eq_iff_eq_mul.mp <| by
      rw [← Hom.mapDomain_smul_apply, MulAction.mem_stabilizer_iff.mp hg],
    fun hg ↦ (h.mem_stabilizer_iff_commute_universal g).mpr (hg _ _)⟩

/-- Conjugation fixes a homomorphism whose image of the universal point is central. -/
-- Match the action before simplification of the homomorphism changes the centrality goal.
@[simp↓]
theorem smul_hom_of_isCentralPoint
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) (h : H ⟶ L)
    (hh : HopfAlgebra.IsCentralPoint (WithConv.toConv h.hom.toAlgHom)) : g • h = h := by
  apply hom_ext
  apply BialgHom.coe_toAlgHom_injective
  rw [smul_hom_def, hom_comp, BialgHom.comp_toAlgHom, innerConjugationIso_hom_toAlgHom]
  exact hh.comp_pointConjugationAlgHom_eq_self g

/-- Conjugation is trivial on homomorphisms into a commutative affine group. -/
@[simp]
theorem smul_hom_of_isCocomm [Coalgebra.IsCocomm R H]
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) (h : H ⟶ L) :
    g • h = h :=
  MulAction.mem_stabilizer_iff.mp <| (h.mem_stabilizer_iff g).mpr
    fun A s ↦ Commute.all (HopfAlgebra.extendPoint H A g) (BialgHom.mapDomain h.hom s)

/-- **Central points act trivially by conjugation** on the homomorphisms into their group. -/
theorem _root_.TauCeti.HopfAlgebra.IsCentralPoint.smul_hom
    {g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)}
    (hg : HopfAlgebra.IsCentralPoint g) (h : H ⟶ L) : g • h = h :=
  MulAction.mem_stabilizer_iff.mp <| (h.mem_stabilizer_iff g).mpr fun A s ↦ by
    rw [HopfAlgebra.extendPoint_apply, ← AlgHom.mapValue_apply]
    exact hg.commute_mapValue (Algebra.ofId R A) (BialgHom.mapDomain h.hom s)

end CommHopfAlgCat

namespace TauCeti.CommHopfAlgCat

open WithConv

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {H L : _root_.CommHopfAlgCat.{u} R}

/-- Extending the scalars of a homomorphism conjugated by an `R`-point gives the conjugate
of its scalar extension by the corresponding `S`-point. -/
theorem baseChangeMap_smul
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) (f : H ⟶ L) :
    baseChangeMap (K := S) (g • f) =
      ((baseChange (K := S) H).innerConjugationIso (AlgHom.pointsBaseChange S g)).hom ≫
        baseChangeMap (K := S) f := by
  apply _root_.CommHopfAlgCat.hom_ext
  apply _root_.BialgHom.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext'
  intro s x
  have hf := AlgHom.congr_fun (H.innerConjugationIso_hom_toAlgHom g) x
  have hS := AlgHom.congr_fun
    ((baseChange (K := S) H).innerConjugationIso_hom_toAlgHom (AlgHom.pointsBaseChange S g))
    (s ⊗ₜ x)
  rw [HopfAlgebra.pointConjugationAlgHom_pointsBaseChange_tmul, ← hf] at hS
  simp only [BialgHom.coe_toAlgHom] at hS ⊢
  rw [baseChangeMap_apply_tmul, _root_.CommHopfAlgCat.smul_hom_def,
    _root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply,
    BialgHom.comp_apply, hS, baseChangeMap_apply_tmul]

/-- The scalar extension of conjugation by a rational point is conjugation by its scalar
extension. -/
theorem baseChangeMap_innerConjugationIso_hom
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    baseChangeMap (K := S) (H.innerConjugationIso g).hom =
      ((baseChange (K := S) H).innerConjugationIso (AlgHom.pointsBaseChange S g)).hom := by
  have h := baseChangeMap_smul (S := S) g (𝟙 H)
  rwa [_root_.CommHopfAlgCat.smul_hom_def, Category.comp_id, baseChangeMap_id,
    Category.comp_id] at h

/-- The scalar extension of conjugation by a rational point, as an isomorphism, is conjugation by
its scalar extension. -/
theorem baseChangeFunctor_mapIso_innerConjugationIso
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    (baseChangeFunctor (K := S)).mapIso (H.innerConjugationIso g) =
      (baseChange (K := S) H).innerConjugationIso (AlgHom.pointsBaseChange S g) := by
  ext1
  rw [Functor.mapIso_hom, baseChangeFunctor_map, baseChangeMap_innerConjugationIso_hom]

end TauCeti.CommHopfAlgCat
