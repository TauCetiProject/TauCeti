/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Pair.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corepresentable

/-!
# Simultaneous conjugation of pairs as a coaction

Over a commutative ring `R`, the group scheme `GL₂` acts on `SL₂ × SL₂` by simultaneous conjugation.
This file expresses the action as a coaction of `𝒪(GL₂)` on the coordinate ring of `SL₂ × SL₂`. The
functions invariant under conjugation by matrices over all `R`-algebras in the universe of `R`
(`TauCeti.IsGL2ConjugationInvariant`) are then the coinvariants: those `f` whose image under the
coaction is `f ⊗ 1`.

## Main definitions

* `TauCeti.sl2PairConjugationAction`: the right action `(A, B) · P = (P⁻¹ A P, P⁻¹ B P)`.

## Main results

* `TauCeti.coinvariants_sl2PairConjugationAction`: the coinvariants are the invariant functions.
* `TauCeti.isGL2ConjugationInvariant_iff_coactAlgHom`: a function is invariant if and only if the
  coaction sends it to `f ⊗ 1`.

## References

* W. Y. Chen, *Nonabelian level structures, Nielsen equivalence, and Markoff triples*, Ann. of Math.
  (2) 199 (2024), 301–443, Section 5.2.
-/

public section

open CategoryTheory Matrix WithConv TauCeti.ComoduleAlgebra
open Matrix.SpecialLinearGroup (toGLExtension)
open scoped TensorProduct MatrixGroups

namespace TauCeti

universe u

variable (R : Type u) [CommRing R]

/-- The functor sending a commutative `R`-algebra `S` in the universe of `R` to the set of pairs of
matrices in `SL(2, S)`. -/
private def sl2PairFunctor : CommAlgCat.{u} R ⥤ Type u where
  obj S := SL(2, S) × SL(2, S)
  map f := ↾(Prod.map (SpecialLinearGroup.map (f.hom : _ →+* _))
    (SpecialLinearGroup.map (f.hom : _ →+* _)))

/-- The pair of matrices that a homomorphism out of the coordinate ring defines is natural in the
value algebra. -/
private theorem evalSL2PairEquiv_symm_comp {S T : Type u} [CommRing S] [Algebra R S] [CommRing T]
    [Algebra R T] (φ : S →ₐ[R] T) (ψ : SL2PairCoord R →ₐ[R] S) :
    (evalSL2PairEquiv R T).symm (φ.comp ψ) =
      Prod.map (SpecialLinearGroup.map (φ : S →+* T)) (SpecialLinearGroup.map (φ : S →+* T))
        ((evalSL2PairEquiv R S).symm ψ) := by
  simp only [evalSL2PairEquiv_symm_apply, AlgHom.comp_toRingHom, ← SpecialLinearGroup.map_comp_map,
    MonoidHom.comp_apply, Prod.map_apply]

/-- The coordinate ring of `SL₂ × SL₂` corepresents the functor of pairs of determinant-one
matrices, by evaluation at pairs. -/
private noncomputable def sl2PairCorepresentableBy :
    (sl2PairFunctor R).CorepresentableBy (CommAlgCat.of R (SL2PairCoord R)) where
  homEquiv {S} := ConcreteCategory.homEquiv.trans (evalSL2PairEquiv R S).symm
  -- `by exact` delays elaboration until `homEquiv` is known
  homEquiv_comp f g := by exact evalSL2PairEquiv_symm_comp R f.hom g.hom

/-- The pair corresponding to evaluation at `(A, B)` is `(A, B)`. -/
private theorem sl2PairCorepresentableBy_homEquiv_evalSL2Pair {S : Type u} [CommRing S]
    [Algebra R S] (A B : SL(2, S)) :
    (sl2PairCorepresentableBy R).homEquiv (Y := .of R S) (CommAlgCat.ofHom (evalSL2Pair R A B)) =
      (A, B) :=
  (evalSL2PairEquiv_symm_apply _).trans
    (Prod.ext (map_evalSL2Pair_fst R A B) (map_evalSL2Pair_snd R A B))

/-- Conjugation of pairs by the matrix of a point commutes with a change of the value algebra. -/
private theorem map_conjAct_pair {S T : CommAlgCat.{u} R} (f : S ⟶ T) (p : (sl2PairFunctor R).obj S)
    (g : WithConv (GeneralLinear.coordinateHopfAlgebra R 2 →ₐ[R] S)) :
    (sl2PairFunctor R).map f
        ((toGLExtension (Fin 2) S).conjAct (GeneralLinear.pointsMulEquiv 2 g)⁻¹ p.1,
          (toGLExtension (Fin 2) S).conjAct (GeneralLinear.pointsMulEquiv 2 g)⁻¹ p.2) =
      ((toGLExtension (Fin 2) T).conjAct
          (GeneralLinear.pointsMulEquiv 2 (AlgHom.mapValue f.hom g))⁻¹
          ((sl2PairFunctor R).map f p).1,
        (toGLExtension (Fin 2) T).conjAct
          (GeneralLinear.pointsMulEquiv 2 (AlgHom.mapValue f.hom g))⁻¹
          ((sl2PairFunctor R).map f p).2) := by
  have h (A : SL(2, S)) : SpecialLinearGroup.map (f.hom : S →+* T)
      ((toGLExtension (Fin 2) S).conjAct (GeneralLinear.pointsMulEquiv 2 g)⁻¹ A) =
      (toGLExtension (Fin 2) T).conjAct (GeneralLinear.pointsMulEquiv 2 (AlgHom.mapValue f.hom g))⁻¹
        (SpecialLinearGroup.map (f.hom : S →+* T) A) := by
    rw [SpecialLinearGroup.map_toGLExtension_conjAct, GeneralLinear.pointsMulEquiv_mapValue,
      map_inv]
  exact Prod.ext (h p.1) (h p.2)

/-- The right action of `GL₂` on `SL₂ × SL₂` by simultaneous conjugation. The point `P` sends the
pair `(A, B)` to `(P⁻¹ A P, P⁻¹ B P)`. -/
noncomputable def sl2PairConjugationAction :
    NaturalAction R (GeneralLinear.coordinateHopfAlgebra R 2) (SL2PairCoord R) :=
  .ofCorepresentableBy (sl2PairCorepresentableBy R)
    (fun S p g ↦
      ((toGLExtension (Fin 2) S).conjAct (GeneralLinear.pointsMulEquiv 2 g)⁻¹ p.1,
        (toGLExtension (Fin 2) S).conjAct (GeneralLinear.pointsMulEquiv 2 g)⁻¹ p.2))
    (fun _ p ↦ Prod.ext (by simp) (by simp))
    (fun _ p g h ↦ Prod.ext (by simp) (by simp))
    (map_conjAct_pair R)

variable {R}

/-- The action on the point of `SL₂ × SL₂` that a pair defines. -/
@[simp]
theorem sl2PairConjugationAction_act_evalSL2Pair {S : Type u} [CommRing S] [Algebra R S]
    (A B : SL(2, S)) (g : WithConv (GeneralLinear.coordinateHopfAlgebra R 2 →ₐ[R] S)) :
    (sl2PairConjugationAction R).act (evalSL2Pair R A B) g =
      evalSL2Pair R
        ((toGLExtension (Fin 2) S).conjAct (GeneralLinear.pointsMulEquiv 2 g)⁻¹ A)
        ((toGLExtension (Fin 2) S).conjAct (GeneralLinear.pointsMulEquiv 2 g)⁻¹ B) := by
  refine congrArg CommAlgCat.Hom.hom (a₁ := CommAlgCat.ofHom _) (a₂ := CommAlgCat.ofHom _)
    ((sl2PairCorepresentableBy R).homEquiv.injective ?_)
  refine (NaturalAction.homEquiv_ofCorepresentableBy_act (sl2PairCorepresentableBy R) _ _ _
    (map_conjAct_pair R) (S := .of R S) (CommAlgCat.ofHom (evalSL2Pair R A B)) g).trans ?_
  rw [sl2PairCorepresentableBy_homEquiv_evalSL2Pair, sl2PairCorepresentableBy_homEquiv_evalSL2Pair]

/-- A function on `SL₂ × SL₂` is invariant under simultaneous conjugation by `GL₂` if and only if
the conjugation coaction sends it to `f ⊗ 1`. -/
theorem isGL2ConjugationInvariant_iff_coactAlgHom {f : SL2PairCoord R} :
    IsGL2ConjugationInvariant f ↔ (sl2PairConjugationAction R).coactAlgHom f = f ⊗ₜ[R] 1 := by
  rw [isGL2ConjugationInvariant_iff]
  refine ⟨fun h ↦ ?_, fun h S _ _ P A B ↦ ?_⟩
  · have h' := h (SL2PairCoord R ⊗[R] GeneralLinear.coordinateHopfAlgebra R 2)
      (GeneralLinear.pointsMulEquiv 2 (toConv Algebra.TensorProduct.includeRight))⁻¹
      (SpecialLinearGroup.map (Algebra.TensorProduct.includeLeft : SL2PairCoord R →ₐ[R]
        SL2PairCoord R ⊗[R] GeneralLinear.coordinateHopfAlgebra R 2) (SL2PairCoord.fst R))
      (SpecialLinearGroup.map (Algebra.TensorProduct.includeLeft : SL2PairCoord R →ₐ[R]
        SL2PairCoord R ⊗[R] GeneralLinear.coordinateHopfAlgebra R 2) (SL2PairCoord.snd R))
    rw [← sl2PairConjugationAction_act_evalSL2Pair, evalSL2Pair_map_fst_map_snd] at h'
    rwa [NaturalAction.coactAlgHom_def]
  · have h' := (sl2PairConjugationAction R).act_eq_lift_comp_coactAlgHom (evalSL2Pair R A B)
      ((GeneralLinear.pointsMulEquiv 2).symm P⁻¹)
    rw [sl2PairConjugationAction_act_evalSL2Pair, MulEquiv.apply_symm_apply, inv_inv] at h'
    rw [h', AlgHom.comp_apply, h]
    simp

variable (R) in
/-- The functions on `SL₂ × SL₂` invariant under simultaneous conjugation by `GL₂` are the
coinvariants of the conjugation coaction. -/
theorem coinvariants_sl2PairConjugationAction :
    letI := (sl2PairConjugationAction R).toComoduleAlgebra
    coinvariants R (GeneralLinear.coordinateHopfAlgebra R 2) (SL2PairCoord R) =
      gl2ConjugationInvariants R := by
  let := (sl2PairConjugationAction R).toComoduleAlgebra
  ext f
  rw [mem_coinvariants, NaturalAction.coact_toComoduleAlgebra, mem_gl2ConjugationInvariants,
    isGL2ConjugationInvariant_iff_coactAlgHom]

end TauCeti
