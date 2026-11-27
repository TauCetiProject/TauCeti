/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import TauCeti.Algebra.Homology.Embedding.DownNatAdd
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.EquivariantMap
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Resolution
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Rep.Ihom
import TauCeti.Algebra.Homology.Embedding.MapExtend

/-!
# The singular chains twisted by a character

Let a group `G` act on a space `Y` and let `χ : G →* kˣ` be a character with values in the units of
a commutative ring `k`. Tensoring the equivariant singular chains of `Y`
(`TauCeti.singularChainsRep`) with the one-dimensional representation `k_χ` of `χ` gives the
complex of representations `k_χ ⊗ C(Y; k)`, the singular chains of `Y` twisted by `χ`.

Forgetting the action of `G`, the twisted chains are the singular chains of `Y`: in each degree,
`k ⊗ C_q(Y) ≅ C_q(Y)` by the left unitor (`TauCeti.singularChainsRepTwistForget₂Iso`), also after
placing both complexes `n` degrees higher (`TauCeti.singularChainsRepTwistExtendForget₂Iso`).
These identifications are natural: forgetting the action, the twisted equivariant chain map of an
equivariant map `f : E ⟶ F` (`TauCeti.singularChainsRepMap`) is the singular chain map of `f`
(`TauCeti.map_map_singularChainsRepMap_comp_singularChainsRepTwistForget₂Iso_hom`), also after
placing both complexes `n` degrees higher. If `G` acts freely on `Y`, the twisted chains are
projective representations (`TauCeti.projective_tensorLeft_singularChainsRep_X`), as the
untwisted ones are.

## Main definitions

* `TauCeti.singularChainsRepTwistForget₂Iso`: forgetting the action, the twisted chains of `Y` are
  the singular chains of `Y`.
* `TauCeti.singularChainsRepTwistExtendForget₂Iso`: forgetting the action, the twisted chains of
  `Y` placed `n` degrees higher are the singular chains of `Y` placed `n` degrees higher.

## Main results

* `TauCeti.map_extendMap_map_singularChainsRepMap_comp_singularChainsRepTwistExtendForget₂Iso_hom`:
  forgetting the action, the twisted and shifted equivariant chain map is the shifted singular
  chain map.
* `TauCeti.projective_tensorLeft_singularChainsRep_X`: the twisted singular chains of a free
  `G`-space are projective representations.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Sections I.4 and III.1.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti

variable {k : Type u} [CommRing k] {Y : TopCat.{u}}

section Monoid

variable {G : Type u} [Monoid G] [MulAction G Y] [ContinuousConstSMul G Y] (χ : G →* kˣ)

variable (k Y) in
/-- **Forgetting the action, the twisted chains are the singular chains.** Forgetting the action
of `G`, the singular chains of `Y` twisted by the character `χ` are the singular chains of `Y`: in
each degree, `k ⊗ C_q(Y) ≅ C_q(Y)` by the left unitor. -/
def singularChainsRepTwistForget₂Iso :
    ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapHomologicalComplex _).obj
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (singularChainsRep k Y G)) ≅
      (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of k k) :=
  HomologicalComplex.Hom.isoOfComponents (fun q ↦ (TensorProduct.lid k
    (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of k k)).X q)).toModuleIso) fun i j _ ↦ by
      refine ModuleCat.hom_ext (TensorProduct.ext' fun (a : k)
        (x : ((singularChains k).obj Y).X i) ↦ ?_)
      -- evaluate on `a ⊗ x`: the differential of the twist is `𝟙 ⊗ ∂`
      change ((singularChains k).obj Y).d i j (a • x) =
        a • ((singularChainsRep k Y G).d i j).hom x
      rw [singularChainsRep_d_hom_apply k Y G i j x, map_smul]
      -- the two sides differ only in the module structure on the twisted carrier
      rfl

/-- In each degree, `TauCeti.singularChainsRepTwistForget₂Iso` is the left unitor
`k ⊗ C_q(Y) ≅ C_q(Y)`. -/
@[simp]
theorem singularChainsRepTwistForget₂Iso_hom_f (q : ℕ) :
    (singularChainsRepTwistForget₂Iso k Y χ).hom.f q =
      (TensorProduct.lid k
        (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of k k)).X q)).toModuleIso.hom :=
  (rfl)

variable (k Y) in
/-- **Forgetting the action, the twisted shifted chains are the shifted singular chains.**
Forgetting the action of `G`, the singular chains of `Y` twisted by the character `χ` and placed
`n` degrees higher are the singular chains of `Y` placed `n` degrees higher. -/
def singularChainsRepTwistExtendForget₂Iso (n : ℕ) :
    ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapHomologicalComplex _).obj
        ((((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n)) ≅
      ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of k k)).extend
        (ComplexShape.embeddingDownNatAdd n) :=
  HomologicalComplex.mapExtendIso _ _ _ ≪≫
    ((ComplexShape.embeddingDownNatAdd n).extendFunctor _).mapIso
      (singularChainsRepTwistForget₂Iso k Y χ)

/-- In degree `q + n`, `TauCeti.singularChainsRepTwistExtendForget₂Iso` is
`TauCeti.singularChainsRepTwistForget₂Iso` in degree `q`, up to the identifications of the
terms of both shifted complexes. -/
@[simp]
theorem singularChainsRepTwistExtendForget₂Iso_hom_f (n q : ℕ) :
    (singularChainsRepTwistExtendForget₂Iso k Y χ n).hom.f (q + n) =
      (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).map
          (HomologicalComplex.extendXIso _ (ComplexShape.embeddingDownNatAdd n)
            (ComplexShape.embeddingDownNatAdd_f n q)).hom ≫
        (singularChainsRepTwistForget₂Iso k Y χ).hom.f q ≫
          (HomologicalComplex.extendXIso _ (ComplexShape.embeddingDownNatAdd n)
            (ComplexShape.embeddingDownNatAdd_f n q)).inv := by
  rw [singularChainsRepTwistExtendForget₂Iso, Iso.trans_hom, HomologicalComplex.comp_f,
    HomologicalComplex.mapExtendIso_hom_f _ _ _ (ComplexShape.embeddingDownNatAdd_f n q),
    Functor.mapIso_hom, ComplexShape.Embedding.extendFunctor_map,
    HomologicalComplex.extendMap_f _ _ (ComplexShape.embeddingDownNatAdd_f n q), Category.assoc,
    Iso.inv_hom_id_assoc]

end Monoid

section Map

variable (k) {G : Type u} [Monoid G] {E F : TopCat.{u}} [MulAction G E] [MulAction G F]
  [ContinuousConstSMul G E] [ContinuousConstSMul G F] (f : E ⟶ F)
  (hf : ∀ (g : G) x, f (g • x) = g • f x) (χ : G →* kˣ)

/-- Forgetting the action, the equivariant chain map of `f` twisted by a character `χ` is the
singular chain map of `f`, through the identifications `k ⊗ C_q ≅ C_q` of
`TauCeti.singularChainsRepTwistForget₂Iso`. -/
@[reassoc]
theorem map_map_singularChainsRepMap_comp_singularChainsRepTwistForget₂Iso_hom :
    ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapHomologicalComplex _).map
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).map
          (singularChainsRepMap k G f hf)) ≫ (singularChainsRepTwistForget₂Iso k F χ).hom =
      (singularChainsRepTwistForget₂Iso k E χ).hom ≫
        SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of k k) := by
  ext q : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    singularChainsRepTwistForget₂Iso_hom_f, singularChainsRepTwistForget₂Iso_hom_f]
  refine ModuleCat.hom_ext
    (TensorProduct.ext' fun (a : k) (x : ((singularChains k).obj E).X q) ↦ ?_)
  -- evaluate on `a ⊗ x`: the twisted map is `𝟙 ⊗ f_*`, and the identifications are left unitors.
  -- `change` rather than `rw` or `simp`: the components of `singularChainsRepTwistForget₂Iso` have
  -- as source the forgotten twisted representation, which is `k ⊗ C_q` only after unfolding
  -- `forget₂`, so the composite is not type-correct at the transparency at which `rw` and `simp`
  -- match, and neither `ModuleCat.hom_comp` nor the evaluation lemmas apply to it
  change TensorProduct.lid k _ (a ⊗ₜ[k] ((singularChainsRepMap k G f hf).f q).hom x) = _
  rw [TensorProduct.lid_tmul, singularChainsRepMap_f_hom_apply]
  -- the right side is `f_* (a • x)`, read on the singular chains of `E` written through
  -- `TopCat.toSSet` rather than `singularChains`, so the composite is evaluated by `exact`
  exact (map_smul (((singularChains k).map f).f q).hom a x).symm

variable (n : ℕ)

/-- Forgetting the action, the equivariant chain map of `f` twisted by a character `χ` and placed
`n` degrees higher is the singular chain map of `f` placed `n` degrees higher. -/
@[reassoc]
theorem map_extendMap_map_singularChainsRepMap_comp_singularChainsRepTwistExtendForget₂Iso_hom :
    ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapHomologicalComplex _).map
        (HomologicalComplex.extendMap
          (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).map
            (singularChainsRepMap k G f hf)) (ComplexShape.embeddingDownNatAdd n)) ≫
        (singularChainsRepTwistExtendForget₂Iso k F χ n).hom =
      (singularChainsRepTwistExtendForget₂Iso k E χ n).hom ≫
        HomologicalComplex.extendMap (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of k k))
          (ComplexShape.embeddingDownNatAdd n) := by
  ext m : 1
  rcases lt_or_ge m n with hm | hm
  · exact (HomologicalComplex.isZero_extend_embeddingDownNatAdd_X _ hm).eq_of_tgt _ _
  · obtain ⟨q, rfl⟩ : ∃ q, m = q + n := ⟨m - n, by omega⟩
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      singularChainsRepTwistExtendForget₂Iso_hom_f, singularChainsRepTwistExtendForget₂Iso_hom_f,
      Functor.mapHomologicalComplex_map_f,
      HomologicalComplex.extendMap_f _ _ (ComplexShape.embeddingDownNatAdd_f n q),
      HomologicalComplex.extendMap_f _ _ (ComplexShape.embeddingDownNatAdd_f n q)]
    have h := HomologicalComplex.congr_hom
      (map_map_singularChainsRepMap_comp_singularChainsRepTwistForget₂Iso_hom k f hf χ) q
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f] at h
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc, Iso.inv_hom_id_assoc,
      reassoc_of% h]

end Map

section Group

variable {G : Type u} [Group G] [MulAction G Y] [ContinuousConstSMul G Y] (χ : G →* kˣ)

/-- **The twisted singular chains of a free `G`-space are projective**: twisting by the
one-dimensional representation of `χ` keeps the free representations of the singular chains
projective. -/
instance projective_tensorLeft_singularChainsRep_X [IsCancelSMul G Y] (q : ℕ) :
    Projective ((((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex
      _).obj (singularChainsRep k Y G)).X q) :=
  Rep.projective_tensorObj _ _

end Group

end TauCeti
