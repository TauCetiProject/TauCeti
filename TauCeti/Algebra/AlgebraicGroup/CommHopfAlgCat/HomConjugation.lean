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

/-!
# Conjugation on affine group homomorphisms

The ground-ring points of an affine group act on algebraic homomorphisms into it by
postcomposition with inner automorphisms. In Hopf coordinates these homomorphisms are arrows
out of the coordinate algebra of the target. Composition with a group homomorphism is equivariant
relative to its map on points.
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

/-- A ground-ring point stabilizes an algebraic homomorphism exactly when its extension to the
coordinate algebra of the source commutes with the image of the universal point. -/
theorem Hom.mem_stabilizer_iff_commute_universal (h : H ⟶ L)
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    g ∈ MulAction.stabilizer _ h ↔
      Commute (HopfAlgebra.extendPoint H (CommAlgCat.of R L) g)
        (BialgHom.mapDomain (A := CommAlgCat.of R L) h.hom (WithConv.toConv (AlgHom.id R L))) := by
  rw [MulAction.mem_stabilizer_iff]
  let A := CommAlgCat.of R L
  let s : HopfAlgebra.points (R := R) (H := L) A := WithConv.toConv (AlgHom.id R L)
  constructor
  · intro hg
    exact mul_inv_eq_iff_eq_mul.mp (by rw [← Hom.mapDomain_smul_apply, hg])
  · intro hg
    have heval : BialgHom.mapDomain (A := A) (g • h).hom s = BialgHom.mapDomain h.hom s :=
      (h.mapDomain_smul_apply g A s).trans (mul_inv_eq_iff_eq_mul.mpr hg.eq)
    apply CommHopfAlgCat.hom_ext
    apply BialgHom.ext
    intro x
    simpa only [BialgHom.mapDomain_apply_apply, s, WithConv.ofConv_toConv, AlgHom.id_apply] using
      congrArg (fun p : HopfAlgebra.points (R := R) (H := H) A ↦ p.ofConv x) heval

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
  let A := CommAlgCat.of S (baseChange (K := S) L)
  let t : HopfAlgebra.points (R := S) (H := baseChange (K := S) L) A :=
    toConv (AlgHom.id S (baseChange (K := S) L))
  let e := baseChangePointsMulEquiv (K := S) A H
  let gS : HopfAlgebra.points (R := S) (H := baseChange (K := S) H) (CommAlgCat.of S S) :=
    AlgHom.pointsBaseChange S g
  -- Restricting the extended conjugating point gives the original point over the same algebra.
  have hext :
      e (HopfAlgebra.extendPoint (baseChange (K := S) H) A gS) =
        HopfAlgebra.extendPoint H (CommAlgCat.restrictScalarsObj (algebraMap R S) A) g := by
    apply WithConv.ext
    refine DFunLike.ext _ _ fun x ↦ ?_
    dsimp only [e, gS]
    rw [baseChangePointsMulEquiv_apply_apply, HopfAlgebra.extendPoint_ofConv_apply,
      AlgHom.pointsBaseChange_apply_tmul, one_mul, HopfAlgebra.extendPoint_ofConv_apply,
      CommAlgCat.algebraMap_restrictScalarsObj]
  -- Evaluation at the universal point tests equality of the two coordinate maps.
  have heval :
      BialgHom.mapDomain (A := A) (baseChangeMap (K := S) (g • f)).hom t =
        BialgHom.mapDomain (A := A)
          (((baseChange (K := S) H).innerConjugationIso gS).hom ≫
            baseChangeMap (K := S) f).hom t := by
    apply e.injective
    dsimp only [e]
    rw [baseChangePointsMulEquiv_mapDomain, _root_.CommHopfAlgCat.Hom.mapDomain_smul_apply,
      ← _root_.CommHopfAlgCat.smul_hom_def gS,
      _root_.CommHopfAlgCat.Hom.mapDomain_smul_apply]
    rw [map_mul, map_mul, map_inv, hext, baseChangePointsMulEquiv_mapDomain]
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.ext
  intro x
  simpa only [BialgHom.mapDomain_apply_apply, t, ofConv_toConv, AlgHom.id_apply] using
    congrArg (fun p : HopfAlgebra.points (R := S) (H := baseChange (K := S) H) A ↦
      p.ofConv x) heval

end TauCeti.CommHopfAlgCat
