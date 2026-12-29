/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.Coalgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Finite
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Structure
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import TauCeti.Algebra.Coalgebra.Hom
import TauCeti.Algebra.Coalgebra.Subcoalgebra.Saturation
import TauCeti.LinearAlgebra.TensorProduct.Finiteness

/-!
# Coalgebras with enough split finite projective subcoalgebras

Let `B` be a coalgebra over a commutative semiring `R`. We say that `B` *has split finite
subcoalgebras* if every finitely generated submodule of `B` lies in a subcoalgebra `D` whose
underlying module is finite, projective and a retract of `B`; if `R` is a ring, a retract is the
same as a direct summand. Then a comodule over `B` which is finite over `R` is a comodule over one
such `D`.

Over a principal ideal domain every coalgebra which is free as a module has this property. A
finitely generated submodule lies in a finite subcoalgebra `D₀`, and the saturation of `D₀` is a
subcoalgebra which is a finitely generated direct summand of `B`
(`TauCeti.Subcoalgebra.saturation`).

The property passes to tensor products and to arbitrary extensions of scalars. So it holds for
`S ⊗[R] B` over any commutative algebra `S` over a principal ideal domain `R`, if `B` is free over
`R`; here `S ⊗[R] B` need not be free over a principal ideal domain, and `S` can have torsion.

## Main declarations

* `TauCeti.HasSplitFiniteSubcoalgebras`: the property.
* `TauCeti.HasSplitFiniteSubcoalgebras.of_equiv`: transport along an isomorphism of coalgebras.
* `TauCeti.HasSplitFiniteSubcoalgebras.of_free`: free coalgebras over a principal ideal domain.
* `TauCeti.HasSplitFiniteSubcoalgebras.tensorProduct`, with the more precise
  `TauCeti.HasSplitFiniteSubcoalgebras.exists_split_tensorProduct_of_fg`: tensor products.
* `TauCeti.HasSplitFiniteSubcoalgebras.baseChange`: extension of scalars.
* `TauCeti.exists_coalgHom_comp_eq_of_isIdempotentElem`: the image of an idempotent endomorphism
  which commutes with the comultiplication on both sides is a split finite projective subcoalgebra,
  if it is finitely generated.
* `TauCeti.exists_fg_forall_le_range_coalgebraMap`,
  `TauCeti.exists_fg_forall_le_range_coalgebraMap_id`: a finitely generated submodule of a tensor
  product or of an extension of scalars lies in the image of `i ⊗ j` or of `id ⊗ i`, if the images
  of `i` and `j` are large enough.

## References

* M. Sweedler, *Hopf Algebras*, Chapter 2, for the finiteness theorem over a field.
* J.-P. Serre, *Groupes de Grothendieck des schémas en groupes réductifs déployés*, Publications
  Mathématiques de l'IHÉS 34 (1968), §1, for coalgebras over a principal ideal domain.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w

/-- A coalgebra `B` over `R` has split finite subcoalgebras if every finitely generated submodule of
`B` lies in the image of a coalgebra map `i : D → B` which has a linear retraction, where `D` is
finite and projective over `R`. The map `i` identifies `D` with a subcoalgebra of `B` which is a
retract of `B` as a module, so a direct summand if `R` is a ring. -/
class HasSplitFiniteSubcoalgebras (R : Type u) (B : Type v) [CommSemiring R] [AddCommMonoid B]
    [Module R B] [Coalgebra R B] : Prop where
  /-- Every finitely generated submodule lies in a split finite projective subcoalgebra. -/
  exists_split_of_fg (N : Submodule R B) (hN : N.FG) :
    ∃ (D : Type v) (_ : AddCommMonoid D) (_ : Module R D) (_ : Coalgebra R D)
      (i : D →ₗc[R] B) (r : B →ₗ[R] D), Module.Finite R D ∧ Module.Projective R D ∧
        Function.LeftInverse r i ∧ N ≤ LinearMap.range i.toLinearMap

/-- A finite projective coalgebra has split finite subcoalgebras: take the whole coalgebra. -/
instance (priority := low) HasSplitFiniteSubcoalgebras.of_finite_of_projective (R : Type u)
    (B : Type v) [CommSemiring R] [AddCommMonoid B] [Module R B] [Coalgebra R B]
    [Module.Finite R B] [Module.Projective R B] :
    HasSplitFiniteSubcoalgebras R B where
  exists_split_of_fg _ _ := ⟨B, _, _, _, .id R B, .id, inferInstance, inferInstance, fun _ ↦ rfl,
    fun x _ ↦ LinearMap.mem_range.mpr ⟨x, rfl⟩⟩

/-- A coalgebra isomorphic to one with split finite subcoalgebras has split finite subcoalgebras. -/
theorem HasSplitFiniteSubcoalgebras.of_equiv {R : Type u} {B B' : Type v} [CommSemiring R]
    [AddCommMonoid B] [Module R B] [Coalgebra R B] [AddCommMonoid B'] [Module R B']
    [Coalgebra R B'] [HasSplitFiniteSubcoalgebras R B] (e : B ≃ₗc[R] B') :
    HasSplitFiniteSubcoalgebras R B' where
  exists_split_of_fg N hN := by
    obtain ⟨D, _, _, _, i, r, hD, hD', hr, hi⟩ :=
      HasSplitFiniteSubcoalgebras.exists_split_of_fg _ (hN.map (e.symm : B' ≃ₗ[R] B).toLinearMap)
    refine ⟨D, _, _, _, e.toCoalgHom.comp i, r ∘ₗ (e.symm : B' ≃ₗ[R] B).toLinearMap, hD, hD',
      fun d ↦ ?_, fun x hx ↦ ?_⟩
    · simpa using hr d
    · obtain ⟨d, hd⟩ := LinearMap.mem_range.mp (hi (Submodule.mem_map_of_mem hx))
      exact LinearMap.mem_range.mpr ⟨d, by simpa using congrArg e hd⟩

/-- Let `P` be an idempotent linear endomorphism of a projective coalgebra `B` which commutes with
the comultiplication on both sides. If its image is finitely generated, then the image is a split
finite projective subcoalgebra, with `P` as the projection. -/
theorem exists_coalgHom_comp_eq_of_isIdempotentElem {R : Type u} {B : Type v} [CommSemiring R]
    [AddCommMonoid B] [Module R B] [Coalgebra R B] [Module.Projective R B] {P : Module.End R B}
    (hP : IsIdempotentElem P)
    (hl : ∀ x, Coalgebra.comul (R := R) (P x) = P.rTensor B (Coalgebra.comul x))
    (hr : ∀ x, Coalgebra.comul (R := R) (P x) = P.lTensor B (Coalgebra.comul x))
    (hfg : (LinearMap.range P).FG) :
    ∃ (D : Type v) (_ : AddCommMonoid D) (_ : Module R D) (_ : Coalgebra R D)
      (i : D →ₗc[R] B) (r : B →ₗ[R] D), Module.Finite R D ∧ Module.Projective R D ∧
        Function.LeftInverse r i ∧ i.toLinearMap ∘ₗ r = P := by
  have hP' (x : B) : P (P x) = P x := LinearMap.congr_fun hP x
  let D : Subcoalgebra R B := .ofSubmodule (LinearMap.range P) <| by
    rintro - ⟨x, rfl⟩
    have h : LinearMap.range P ≤ LinearMap.range (LinearMap.range P).subtype :=
      (LinearMap.range P).range_subtype.ge
    refine TensorProduct.range_map_mono h h ⟨Coalgebra.comul x, ?_⟩
    rw [← hP', hl, hr, ← LinearMap.comp_apply (P.rTensor B), LinearMap.rTensor_comp_lTensor]
  have hrs : P.rangeRestrict ∘ₗ D.toSubmodule.subtype = .id := by
    ext ⟨-, x, rfl⟩
    exact hP' x
  have : Module.Projective R D.toSubmodule := .of_split _ _ hrs
  let := D.coalgebra
  exact ⟨D.toSubmodule, inferInstance, inferInstance, D.coalgebra, D.subtypeCoalgHom,
    P.rangeRestrict, Module.Finite.iff_fg.mpr hfg, inferInstance,
    fun x ↦ (congrArg _ (D.subtypeCoalgHom_apply x)).trans (LinearMap.congr_fun hrs x),
    LinearMap.ext fun x ↦ D.subtypeCoalgHom_apply (P.rangeRestrict x)⟩

section Free

variable (R : Type u) (B : Type v) [CommRing R] [AddCommMonoid B] [Module R B] [Coalgebra R B]

/-- A coalgebra over a principal ideal domain which is free as a module has split finite
subcoalgebras. -/
instance (priority := low) HasSplitFiniteSubcoalgebras.of_free [IsDomain R]
    [IsPrincipalIdealRing R] [Module.Free R B] :
    HasSplitFiniteSubcoalgebras R B where
  exists_split_of_fg N hN := by
    -- Saturations are available for additive groups.
    let := Module.addCommMonoidToAddCommGroup R (M := B)
    have : Module.Finite R N := Module.Finite.iff_fg.mpr hN
    obtain ⟨D, hD, hND⟩ := Subcoalgebra.exists_finite_subcoalgebra_of_finite_submodule N
    have hD' : D.toSubmodule.FG := Module.Finite.iff_fg.mp hD
    let T := D.saturation
    obtain ⟨r, hr⟩ := Subcoalgebra.exists_leftInverse_subtype_saturation hD'
    have : Module.Finite R T.toSubmodule :=
      Module.Finite.iff_fg.mpr (Subcoalgebra.saturation_toSubmodule_fg hD')
    let := T.coalgebra
    exact ⟨T.toSubmodule, inferInstance, inferInstance, T.coalgebra, T.subtypeCoalgHom, r,
      inferInstance, inferInstance,
      fun x ↦ (congrArg r (T.subtypeCoalgHom_apply x)).trans (LinearMap.congr_fun hr x),
      fun x hx ↦ LinearMap.mem_range.mpr
        ⟨⟨x, D.le_saturation (hND hx)⟩, T.subtypeCoalgHom_apply _⟩⟩

end Free

section TensorProduct

variable (R : Type u) (A : Type w) (B : Type v) [CommSemiring R]
  [AddCommMonoid A] [Module R A] [Coalgebra R A] [AddCommMonoid B] [Module R B] [Coalgebra R B]

variable {R A B} in
/-- For a finitely generated submodule `N` of `A ⊗[R] B` there are finitely generated submodules
`M₁` of `A` and `M₂` of `B` such that the image of `i ⊗ j` contains `N` for all coalgebra maps `i`
and `j` whose images contain `M₁` and `M₂`. -/
theorem exists_fg_forall_le_range_coalgebraMap {N : Submodule R (A ⊗[R] B)} (hN : N.FG) :
    ∃ (M₁ : Submodule R A) (M₂ : Submodule R B), M₁.FG ∧ M₂.FG ∧
      ∀ {D : Type w} [AddCommMonoid D] [Module R D] [Coalgebra R D]
        {E : Type v} [AddCommMonoid E] [Module R E] [Coalgebra R E]
        (i : D →ₗc[R] A) (j : E →ₗc[R] B),
        M₁ ≤ LinearMap.range i.toLinearMap → M₂ ≤ LinearMap.range j.toLinearMap →
          N ≤ LinearMap.range (Coalgebra.TensorProduct.map i j).toLinearMap := by
  obtain ⟨t, rfl⟩ := hN
  obtain ⟨M₁, M₂, h₁, h₂, ht⟩ :=
    TensorProduct.exists_finite_submodule_of_setFinite _ t.finite_toSet
  refine ⟨M₁, M₂, Module.Finite.iff_fg.mp h₁, Module.Finite.iff_fg.mp h₂,
    fun i j hi hj ↦ ?_⟩
  rw [CoalgHom.toLinearMap_eq_ofClass, Coalgebra.TensorProduct.map_toLinearMap,
    TensorProduct.AlgebraTensorModule.map_eq]
  exact Submodule.span_le.mpr <| ht.trans <| TensorProduct.range_map_mono
    (by rwa [Submodule.range_subtype]) (by rwa [Submodule.range_subtype])

variable [HasSplitFiniteSubcoalgebras R A] [HasSplitFiniteSubcoalgebras R B]

variable {R A B} in
/-- If `A` and `B` have split finite projective subcoalgebras, then every finitely generated
submodule of `A ⊗[R] B` lies in the image of `D ⊗[R] E` for two such subcoalgebras `D` of `A` and
`E` of `B`. -/
theorem HasSplitFiniteSubcoalgebras.exists_split_tensorProduct_of_fg {N : Submodule R (A ⊗[R] B)}
    (hN : N.FG) :
    ∃ (D : Type w) (_ : AddCommMonoid D) (_ : Module R D) (_ : Coalgebra R D)
      (i : D →ₗc[R] A) (r : A →ₗ[R] D)
      (E : Type v) (_ : AddCommMonoid E) (_ : Module R E) (_ : Coalgebra R E)
      (j : E →ₗc[R] B) (s : B →ₗ[R] E),
      Module.Finite R D ∧ Module.Projective R D ∧ Module.Finite R E ∧ Module.Projective R E ∧
      Function.LeftInverse r i ∧ Function.LeftInverse s j ∧
      N ≤ LinearMap.range (Coalgebra.TensorProduct.map i j).toLinearMap := by
  obtain ⟨M₁, M₂, h₁, h₂, h⟩ := exists_fg_forall_le_range_coalgebraMap hN
  obtain ⟨D, _, _, _, i, r, hD, hD', hr, hi⟩ :=
    HasSplitFiniteSubcoalgebras.exists_split_of_fg M₁ h₁
  obtain ⟨E, _, _, _, j, s, hE, hE', hs, hj⟩ :=
    HasSplitFiniteSubcoalgebras.exists_split_of_fg M₂ h₂
  exact ⟨D, _, _, _, i, r, E, _, _, _, j, s, hD, hD', hE, hE', hr, hs, h i j hi hj⟩

/-- The tensor product of two coalgebras with split finite subcoalgebras has split finite
subcoalgebras. -/
instance HasSplitFiniteSubcoalgebras.tensorProduct :
    HasSplitFiniteSubcoalgebras R (A ⊗[R] B) where
  exists_split_of_fg N hN := by
    obtain ⟨D, _, _, _, i, r, E, _, _, _, j, s, _, _, _, _, hr, hs, h⟩ :=
      HasSplitFiniteSubcoalgebras.exists_split_tensorProduct_of_fg hN
    exact ⟨D ⊗[R] E, _, _, _, Coalgebra.TensorProduct.map i j,
      TensorProduct.AlgebraTensorModule.map r s, inferInstance, inferInstance,
      Coalgebra.TensorProduct.leftInverse_map hr hs, h⟩

end TensorProduct

section BaseChange

variable (R : Type u) (S : Type w) (B : Type v) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid B] [Module R B] [Coalgebra R B]

variable {R S B} in
/-- For a finitely generated submodule `N` of `S ⊗[R] B` there is a finitely generated submodule `M`
of `B` such that the image of `id ⊗ i` contains `N` for every coalgebra map `i` whose image contains
`M`. -/
theorem exists_fg_forall_le_range_coalgebraMap_id {N : Submodule S (S ⊗[R] B)} (hN : N.FG) :
    ∃ M : Submodule R B, M.FG ∧
      ∀ {D : Type v} [AddCommMonoid D] [Module R D] [Coalgebra R D] (i : D →ₗc[R] B),
        M ≤ LinearMap.range i.toLinearMap →
          N ≤ LinearMap.range (Coalgebra.TensorProduct.map (.id S S) i).toLinearMap := by
  have : Module.Finite S N := Module.Finite.iff_fg.mpr hN
  obtain ⟨M, hM, hNM⟩ := N.subtype.exists_fg_forall_mem_range_lTensor
  refine ⟨M, hM, fun i hi x hx ↦ ?_⟩
  -- By definition, the underlying linear map of `id ⊗ i` is `i.toLinearMap.baseChange S`.
  have hmap : ⇑(Coalgebra.TensorProduct.map (.id S S) i) = i.toLinearMap.lTensor S :=
    LinearMap.baseChange_eq_lTensor i.toLinearMap
  have hle : LinearMap.range (M.subtype.lTensor S) ≤ LinearMap.range (i.toLinearMap.lTensor S) :=
    TensorProduct.range_map_mono le_rfl (by rwa [Submodule.range_subtype])
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (hle (hNM ⟨x, hx⟩))
  exact LinearMap.mem_range.mpr ⟨y, (congrFun hmap y).trans hy⟩

variable [HasSplitFiniteSubcoalgebras R B]

/-- An extension of scalars of a coalgebra with split finite subcoalgebras has split finite
subcoalgebras. -/
instance HasSplitFiniteSubcoalgebras.baseChange :
    HasSplitFiniteSubcoalgebras S (S ⊗[R] B) where
  exists_split_of_fg N hN := by
    obtain ⟨M, hM, h⟩ := exists_fg_forall_le_range_coalgebraMap_id hN
    obtain ⟨D, _, _, _, i, r, _, _, hr, hi⟩ :=
      HasSplitFiniteSubcoalgebras.exists_split_of_fg M hM
    exact ⟨S ⊗[R] D, _, _, _, Coalgebra.TensorProduct.map (.id S S) i,
      TensorProduct.AlgebraTensorModule.map .id r, inferInstance, inferInstance,
      Coalgebra.TensorProduct.leftInverse_map (fun _ ↦ rfl) hr, h i hi⟩

end BaseChange

end TauCeti
