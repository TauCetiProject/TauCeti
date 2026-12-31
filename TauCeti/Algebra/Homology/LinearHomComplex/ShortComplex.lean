/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Linear Hom complexes out of a degreewise split short exact sequence

Let `C` be an `R`-linear preadditive category and `S` a short complex `X₁ ⟶ X₂ ⟶ X₃` of cochain
complexes in `C`. Precomposition turns it into the short complex
`CategoryTheory.ShortComplex.linearHomComplex R S M`

```text
Hom(X₃, M) ⟶ Hom(X₂, M) ⟶ Hom(X₁, M)
```

of `R`-linear Hom complexes into any cochain complex `M`. If `S` is split in each degree, so is
this short complex (`CategoryTheory.ShortComplex.linearHomComplexSplitting`): the degreewise
sections and retractions of `S` are cochains of degree `0`, not morphisms of complexes, and
precomposition with them splits the cochain modules in each degree. In particular the short
complex of Hom complexes is short exact (`CategoryTheory.ShortComplex.shortExact_linearHomComplex`),
which gives the long exact cohomology sequence relating the Hom complexes out of the three terms.

Applied twice, the splitting gives the degreewise split short complex of double Hom complexes
`Hom(Hom(Xᵢ, M), M)`, through which the signed evaluation
`CochainComplex.linearHomComplexEval` passes to extensions
(`CochainComplex.quasiIso_linearHomComplexEval_of_splitting`).
-/

public section

noncomputable section

open CategoryTheory Limits CochainComplex.HomComplex

namespace TauCeti

universe v u w

section Precomp

variable (R : Type w) [Ring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

/-- Precomposition with a cochain of degree `0`, as a linear map of cochain modules. -/
private def cochainPrecompLinearMap {K₁ K₂ : CochainComplex C ℤ} (z : Cochain K₁ K₂ 0)
    (M : CochainComplex C ℤ) (n : ℤ) : Cochain K₂ M n →ₗ[R] Cochain K₁ M n where
  toFun γ := z.comp γ (zero_add n)
  map_add' _ _ := Cochain.comp_add _ _ _ _
  map_smul' _ _ := Cochain.comp_smul _ _ _ _

private lemma cochainPrecompLinearMap_apply_v {K₁ K₂ : CochainComplex C ℤ}
    (z : Cochain K₁ K₂ 0) (M : CochainComplex C ℤ) (n : ℤ) (γ : Cochain K₂ M n) (p q : ℤ)
    (hpq : p + n = q) :
    (cochainPrecompLinearMap R z M n γ).v p q hpq = z.v p p (add_zero p) ≫ γ.v p q hpq :=
  Cochain.zero_cochain_comp_v _ _ _ _ _

end Precomp

end TauCeti

namespace CategoryTheory.ShortComplex

open TauCeti

variable (R : Type w) [Ring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

/-- The Hom complexes into `M` turn a short complex `X₁ ⟶ X₂ ⟶ X₃` of cochain complexes into the
short complex `Hom(X₃, M) ⟶ Hom(X₂, M) ⟶ Hom(X₁, M)` of precompositions. -/
@[expose, simps]
def linearHomComplex (S : ShortComplex (CochainComplex C ℤ)) (M : CochainComplex C ℤ) :
    ShortComplex (CochainComplex (ModuleCat.{v} R) ℤ) where
  X₁ := CochainComplex.linearHomComplex R S.X₃ M
  X₂ := CochainComplex.linearHomComplex R S.X₂ M
  X₃ := CochainComplex.linearHomComplex R S.X₁ M
  f := linearHomComplexPrecomp R S.g M
  g := linearHomComplexPrecomp R S.f M
  zero := by rw [← linearHomComplexPrecomp_comp, S.zero, linearHomComplexPrecomp_zero]

variable {R}

/-- A splitting of a short complex `S` of cochain complexes in each degree induces a splitting in
each degree of the short complex of Hom complexes into `M`: its retraction and its section are
precomposition with the sections and with the retractions of `S`. -/
def linearHomComplexSplitting (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ i, (S.map (HomologicalComplex.eval C (.up ℤ) i)).Splitting) (M : CochainComplex C ℤ)
    (n : ℤ) :
    ((S.linearHomComplex R M).map (HomologicalComplex.eval _ (.up ℤ) n)).Splitting where
  r := ModuleCat.ofHom (cochainPrecompLinearMap R (Cochain.ofHoms fun p ↦ (σ p).s) M n)
  s := ModuleCat.ofHom (cochainPrecompLinearMap R (Cochain.ofHoms fun p ↦ (σ p).r) M n)
  f_r := ModuleCat.hom_ext <| LinearMap.ext fun (γ : Cochain S.X₃ M n) ↦
    Cochain.ext _ _ fun p q hpq ↦ by
      change (cochainPrecompLinearMap R _ M n
        (((linearHomComplexPrecomp R S.g M).f n).hom γ)).v p q hpq = γ.v p q hpq
      rw [cochainPrecompLinearMap_apply_v, linearHomComplexPrecomp_f_apply_v, Cochain.ofHoms_v]
      exact (σ p).s_g_assoc _
  s_g := ModuleCat.hom_ext <| LinearMap.ext fun (γ : Cochain S.X₁ M n) ↦
    Cochain.ext _ _ fun p q hpq ↦ by
      change (((linearHomComplexPrecomp R S.f M).f n).hom
        (cochainPrecompLinearMap R _ M n γ) : Cochain S.X₁ M n).v p q hpq = γ.v p q hpq
      rw [linearHomComplexPrecomp_f_apply_v, cochainPrecompLinearMap_apply_v, Cochain.ofHoms_v]
      exact (σ p).f_r_assoc _
  id := ModuleCat.hom_ext <| LinearMap.ext fun (γ : Cochain S.X₂ M n) ↦
    Cochain.ext _ _ fun p q hpq ↦ by
      change (((linearHomComplexPrecomp R S.g M).f n).hom
          (cochainPrecompLinearMap R _ M n γ) : Cochain S.X₂ M n).v p q hpq +
        (cochainPrecompLinearMap R _ M n
          (((linearHomComplexPrecomp R S.f M).f n).hom γ)).v p q hpq = γ.v p q hpq
      rw [linearHomComplexPrecomp_f_apply_v, cochainPrecompLinearMap_apply_v,
        cochainPrecompLinearMap_apply_v, linearHomComplexPrecomp_f_apply_v, Cochain.ofHoms_v,
        Cochain.ofHoms_v, ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, add_comm]
      exact ((σ p).id =≫ _).trans (Category.id_comp _)

/-- If a short complex of cochain complexes is split in each degree, the short complex of its Hom
complexes into any complex `M` is short exact. -/
theorem shortExact_linearHomComplex (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ i, (S.map (HomologicalComplex.eval C (.up ℤ) i)).Splitting) (M : CochainComplex C ℤ) :
    (S.linearHomComplex R M).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    (S.linearHomComplexSplitting σ M n).shortExact

end CategoryTheory.ShortComplex

