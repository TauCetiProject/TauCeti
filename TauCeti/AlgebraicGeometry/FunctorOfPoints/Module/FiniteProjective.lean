/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.FpqcStack
public import TauCeti.CategoryTheory.Sites.Descent.ObjectProperty
import TauCeti.RingTheory.Flat.Descent
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Fpqc descent of finite projective modules on the affine test category

The finitely generated projective modules form a full subpseudofunctor of the module pseudofunctor
`TauCeti.CommAlgCat.moduleFamily R` on `(CommAlgCat R)ᵒᵖ`: they are preserved by extension of
scalars. Being finitely generated projective is moreover local for the fpqc topology, because
finite presentation and flatness are. So finitely generated projective modules satisfy effective
fpqc descent. The rank at a prime is compatible with extension of scalars, and every prime of `A`
lies under a prime of some member of an fpqc covering of `A`, so the same holds for the finitely
generated projective modules of constant rank `n`.

## Main declarations

* `TauCeti.CommAlgCat.finiteProjective`: the finitely generated projective modules, as a property
  of the objects of `moduleFamily R`. It is stable under extension of scalars, invariant under
  isomorphism and local for the fpqc topology.
* `TauCeti.CommAlgCat.finiteProjectiveOfRank`: the finitely generated projective modules of
  constant rank `n`, with the same properties.

Hence `(finiteProjective R).fullsubcategory` and `(finiteProjectiveOfRank R n).fullsubcategory` are
stacks for the fpqc topology, by the instance
`CategoryTheory.Pseudofunctor.ObjectProperty.isStack_fullsubcategory`.

## References

* The Stacks Project, Proposition 35.5.2 (Tag 023T), descent of quasi-coherent modules along fpqc
  coverings, and Lemma 35.7.6 (Tag 05B2), descent of finite locally free modules.
-/

public section

universe v u

open CategoryTheory Opposite

namespace TauCeti.CommAlgCat

variable (R : Type u) [CommRing R]

-- The bodies of the two properties are exposed so that the fibres of `fullsubcategory` are
-- definitionally the full subcategories of `ModuleCat A` on these modules.
/-- The property of being a finitely generated projective module, on the objects of the module
pseudofunctor `moduleFamily R`. -/
@[expose]
def finiteProjective : (moduleFamily.{v} R).ObjectProperty where
  prop S := finiteProjectiveModules S.as.unop.unop

/-- The property of being a finitely generated projective module of constant rank `n`, on the
objects of the module pseudofunctor `moduleFamily R`. -/
@[expose]
def finiteProjectiveOfRank (n : ℕ) : (moduleFamily.{v} R).ObjectProperty where
  prop S := fun M : ModuleCat.{v} S.as.unop.unop ↦ finiteProjectiveModules S.as.unop.unop M ∧
    ∀ q, Module.rankAtStalk (R := S.as.unop.unop) M q = n

variable {R} {S : LocallyDiscrete ((CommAlgCat.{v} R)ᵒᵖ)ᵒᵖ}

@[simp]
theorem finiteProjective_prop_iff {M : ModuleCat.{v} S.as.unop.unop} :
    (finiteProjective.{v} R).prop S M ↔
      Module.Finite S.as.unop.unop M ∧ Module.Projective S.as.unop.unop M :=
  finiteProjectiveModules_iff

@[simp]
theorem finiteProjectiveOfRank_prop_iff {n : ℕ} {M : ModuleCat.{v} S.as.unop.unop} :
    (finiteProjectiveOfRank.{v} R n).prop S M ↔
      (Module.Finite S.as.unop.unop M ∧ Module.Projective S.as.unop.unop M) ∧
        ∀ q, Module.rankAtStalk (R := S.as.unop.unop) M q = n :=
  and_congr_left' finiteProjectiveModules_iff

/-- Finite projectivity is stable under extension of scalars. -/
instance : (finiteProjective.{v} R).IsClosedUnderMapObj where
  map_obj {S T M} hM f := by
    let M : ModuleCat.{v} S.as.unop.unop := M
    have ⟨_, _⟩ : Module.Finite S.as.unop.unop M ∧ Module.Projective S.as.unop.unop M :=
      finiteProjective_prop_iff.1 hM
    exact finiteProjective_prop_iff.2
      ⟨ModuleCat.finite_extendScalars_obj f.as.unop.unop.hom.toRingHom M,
        ModuleCat.projective_extendScalars_obj f.as.unop.unop.hom.toRingHom M⟩

instance : (finiteProjective.{v} R).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms S :=
    inferInstanceAs (finiteProjectiveModules S.as.unop.unop).IsClosedUnderIsomorphisms

/-- A module is finitely generated projective if its extensions of scalars along a finite family
`fᵢ : A → Bᵢ` with `A → ∏ Bᵢ` faithfully flat are. -/
private theorem finite_and_projective_of_extendScalars {ι : Type*} [_root_.Finite ι] {A : Type u}
    {B : ι → Type u} [CommRing A] [∀ i, CommRing (B i)] {f : ∀ i, A →+* B i}
    (hf : (RingHom.pi f).FaithfullyFlat) {M : ModuleCat.{u} A}
    (h : ∀ i, Module.Finite (B i) ((ModuleCat.extendScalars (f i)).obj M) ∧
      Module.Projective (B i) ((ModuleCat.extendScalars (f i)).obj M)) :
    Module.Finite A M ∧ Module.Projective A M := by
  let (i : ι) : Algebra A (B i) := (f i).toAlgebra
  have := (faithfullyFlat_pi_iff_module f).1 hf
  -- `algebraMap A (B i)` is `f i` by definition of `RingHom.toAlgebra`.
  let e (i : ι) := (ModuleCat.extendScalarsAlgebraMapIso (R := A) (S := B i) M).toLinearEquiv
  have (i : ι) : Module.Finite (B i) (TensorProduct A (B i) M) :=
    have := (h i).1
    .equiv (e i)
  have (i : ι) : Module.Projective (B i) (TensorProduct A (B i) M) :=
    have := (h i).2
    .of_equiv (e i)
  exact Module.finite_and_projective_of_tensorProduct_of_faithfullyFlat_pi (B := B)

/-- **Finite projectivity is local for the fpqc topology.** -/
instance : (finiteProjective R).IsLocal (fpqcTopology R) where
  prop_of_covering {U M S} hS h := by
    obtain ⟨n, B, f, hf, hSf⟩ := mem_fpqcTopology_iff.1 hS
    exact finiteProjective_prop_iff.2 <| finite_and_projective_of_extendScalars hf fun i ↦
      finiteProjective_prop_iff.1 (h _ (hSf i))

variable {n : ℕ}

/-- Finite projectivity of constant rank `n` is stable under extension of scalars. -/
instance : (finiteProjectiveOfRank.{v} R n).IsClosedUnderMapObj where
  map_obj {S T M} hM f := by
    let M : ModuleCat.{v} S.as.unop.unop := M
    have ⟨h, hr⟩ := finiteProjectiveOfRank_prop_iff.1 hM
    have ⟨_, _⟩ : Module.Finite S.as.unop.unop M ∧ Module.Projective S.as.unop.unop M := h
    exact finiteProjectiveOfRank_prop_iff.2
      ⟨finiteProjective_prop_iff.1 <|
          (finiteProjective.{v} R).map_obj (finiteProjective_prop_iff.2 h) f,
        fun q ↦ (Module.rankAtStalk_extendScalars_obj f.as.unop.unop.hom.toRingHom M q).trans
          (hr _)⟩

instance : (finiteProjectiveOfRank.{v} R n).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms S :=
    ⟨fun {M N : ModuleCat.{v} S.as.unop.unop} (e : M ≅ N) hM ↦
      ⟨(finiteProjectiveModules _).prop_of_iso e hM.1, fun q ↦
        (congrFun (Module.rankAtStalk_eq_of_equiv e.toLinearEquiv) q).symm.trans (hM.2 q)⟩⟩

/-- **Finite projectivity of constant rank `n` is local for the fpqc topology.** -/
instance : (finiteProjectiveOfRank R n).IsLocal (fpqcTopology R) where
  prop_of_covering {U M S} hS h := by
    have hM := finiteProjective_prop_iff.1 <|
      Pseudofunctor.ObjectProperty.IsLocal.prop_of_covering (P := finiteProjective R) hS
        fun V f hf ↦ (h f hf).1
    refine finiteProjectiveOfRank_prop_iff.2 ⟨hM, fun q ↦ ?_⟩
    obtain ⟨_, _⟩ := hM
    obtain ⟨k, B, f, hf, hSf⟩ := mem_fpqcTopology_iff.1 hS
    -- The prime `q` lies under a prime `q'` of some member of the covering, where the rank is `n`.
    obtain ⟨i, q', rfl⟩ := ((faithfullyFlat_pi_iff _).1 hf).2 q
    exact (Module.rankAtStalk_extendScalars_obj _ _ q').symm.trans ((h _ (hSf i)).2 q')

end TauCeti.CommAlgCat
