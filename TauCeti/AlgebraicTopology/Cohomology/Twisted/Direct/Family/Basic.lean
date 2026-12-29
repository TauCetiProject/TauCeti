/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback

/-!
# Cochains vanishing on a family of subspaces

`TauCeti.LocalCoefficientSystem.familyRelativeCochainComplex` is the complex of cochains vanishing
on every member of the family. The intersection of the kernels of the restrictions
to each member is a cochain subcomplex.
Its inclusion is monic and admits a lift for maps that vanish on every member.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped Simplicial

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v}}

section Complex

variable (L : LocalCoefficientSystem.{u, v, max v w} R X) {ι : Type*} (U : ι → Set X)

/-- The cochains of `X` with values in `L` restricting to zero on every member of the family `U`,
in degree `n`. -/
private def familyRelativeCochains (n : ℕ) : Submodule R (L.cochainComplex.X n) :=
  ⨅ i, LinearMap.ker
    ((cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) L).f n).hom

/-- A cochain is relative to the family `U` when it restricts to zero on every member. -/
private lemma mem_familyRelativeCochains_iff {n : ℕ} {c : L.cochainComplex.X n} :
    c ∈ familyRelativeCochains L U n ↔
      ∀ i, (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) L).f n c =
        0 := by
  simp only [familyRelativeCochains, Submodule.mem_iInf, LinearMap.mem_ker]

/-- The differential preserves the cochains relative to a family. -/
private lemma d_mem_familyRelativeCochains {n : ℕ} (m : ℕ) {c : L.cochainComplex.X n}
    (hc : c ∈ familyRelativeCochains L U n) :
    L.cochainComplex.d n m c ∈ familyRelativeCochains L U m := by
  rw [mem_familyRelativeCochains_iff] at hc ⊢
  intro i
  rw [← HomologicalComplex.Hom.comm_apply, hc i, map_zero]

/-- **The cochains of `X` relative to a family of subsets**, with values in `L`: the cochains
restricting to zero on every member of `U`, that is vanishing on every singular simplex lying in a
member. -/
def familyRelativeCochainComplex : CochainComplex (ModuleCat.{max v w} R) ℕ where
  X n := ModuleCat.of R (familyRelativeCochains L U n)
  d n m := ModuleCat.ofHom <| (L.cochainComplex.d n m).hom.restrict
    fun _ hc ↦ d_mem_familyRelativeCochains L U m hc
  shape n m h := ModuleCat.hom_ext <| LinearMap.ext fun c ↦ Subtype.ext <|
    congrArg (fun f ↦ f.hom c.val) (L.cochainComplex.shape n m h)
  d_comp_d' n m k _ _ := ModuleCat.hom_ext <| LinearMap.ext fun c ↦ Subtype.ext <|
    L.cochainComplex.d_comp_d_apply n m k c.val

/-- The inclusion of the cochains relative to a family into the cochains of `X`. -/
def familyRelativeCochainComplexι : familyRelativeCochainComplex L U ⟶ L.cochainComplex where
  f n := ModuleCat.ofHom (familyRelativeCochains L U n).subtype

/-- Family-relative cochains vanish upon restriction to each member. -/
@[reassoc (attr := simp)]
lemma familyRelativeCochainComplexι_comp_cochainComplexPullback (i : ι) :
    familyRelativeCochainComplexι L U ≫
      cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) L = 0 := by
  ext n c : 3
  exact (mem_familyRelativeCochains_iff L U).mp c.property i

/-- The inclusion of the cochains relative to a family into the cochains of `X` is injective in
every degree. -/
lemma familyRelativeCochainComplexι_f_injective (n : ℕ) :
    Function.Injective ((familyRelativeCochainComplexι L U).f n) :=
  Subtype.val_injective

instance mono_familyRelativeCochainComplexι : Mono (familyRelativeCochainComplexι L U) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦
    (ModuleCat.mono_iff_injective _).2 (familyRelativeCochainComplexι_f_injective L U n)

/-- A cochain of `X` with values in `L` comes from a cochain relative to the family `U` exactly when
it restricts to zero on every member. -/
theorem exists_familyRelativeCochainComplexι_f_apply_eq_iff (n : ℕ) (c : L.cochainComplex.X n) :
    (∃ c', (familyRelativeCochainComplexι L U).f n c' = c) ↔
      ∀ i, (cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) L).f n c =
        0 := by
  rw [← mem_familyRelativeCochains_iff]
  exact ⟨fun ⟨c', hc'⟩ ↦ hc' ▸ c'.property, fun hc ↦ ⟨⟨c, hc⟩, rfl⟩⟩

variable {L U} in
/-- A morphism into the cochains of `X` whose restriction to every member of `U` is zero lifts to
the cochains relative to `U`. -/
def familyRelativeCochainComplexLift {C : CochainComplex (ModuleCat.{max v w} R) ℕ}
    (f : C ⟶ L.cochainComplex)
    (hf : ∀ i, f ≫ cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) L = 0) :
    C ⟶ familyRelativeCochainComplex L U where
  f n := ModuleCat.ofHom <| (f.f n).hom.codRestrict _ fun x ↦
    (mem_familyRelativeCochains_iff L U).2 fun i ↦ by
      rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, hf i]
      simp
  comm' n m _ := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <|
    HomologicalComplex.Hom.comm_apply f n m x

variable {L U} in
/-- The lift to the cochains relative to `U`, read in the cochains of `X`, is the original
morphism. -/
@[reassoc (attr := simp)]
lemma familyRelativeCochainComplexLift_ι {C : CochainComplex (ModuleCat.{max v w} R) ℕ}
    (f : C ⟶ L.cochainComplex)
    (hf : ∀ i, f ≫ cochainComplexPullback (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) L = 0) :
    familyRelativeCochainComplexLift f hf ≫ familyRelativeCochainComplexι L U = f := (rfl)

end Complex

end TauCeti.LocalCoefficientSystem
