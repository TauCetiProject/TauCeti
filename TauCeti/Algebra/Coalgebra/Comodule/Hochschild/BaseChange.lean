/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.Complex
public import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Extension of scalars for the Hochschild complex of a comodule

Let `H` be a bialgebra over a commutative ring `R`, `M` a right `H`-comodule and `A` a
commutative `R`-algebra. Then `A ⊗[R] H` is a bialgebra over `A` and `A ⊗[R] M` is a comodule over
it (`TauCeti.Comodule.baseChange`). For the coordinate ring of an affine group scheme `G` this is
the representation `A ⊗[R] M` of the base change `G_A`.

Extension of scalars distributes over the tensor factors of the Hochschild cochains
`M ⊗ H ⊗ ⋯ ⊗ H`, which gives an `A`-linear equivalence
`A ⊗[R] Cⁿ(H, M) ≃ Cⁿ(A ⊗[R] H, A ⊗[R] M)` in each degree. It carries the extension of scalars of
each coface and codegeneracy of `M` to the corresponding coface and codegeneracy of `A ⊗[R] M`,
and hence commutes with the Hochschild differentials. So the extension of scalars of the
Hochschild complex of `M`, computed degreewise by `ModuleCat.extendScalars`, is isomorphic to the
Hochschild complex of `A ⊗[R] M`. None of this needs a flatness hypothesis on `A`, `H` or `M`.

When `A` is flat over `R`, extension of scalars is exact, so it commutes with the cohomology of
the Hochschild complex: `A ⊗[R] Hⁿ(H, M) ≅ Hⁿ(A ⊗[R] H, A ⊗[R] M)`. In particular it preserves
exactness of the Hochschild complex in a given degree. When `A` is faithfully flat, for instance
an extension of a field `R`, the Hochschild complex of `A ⊗[R] M` is exact in a given degree
exactly when that of `M` is, so vanishing of the cohomology can be tested after extension of
scalars. Flatness cannot be dropped: for the coordinate ring of the constant group
`C₂` over `ℤ` and the trivial comodule `ℤ`, the first cohomology is `Hom(C₂, ℤ) = 0`, while
after extension of scalars to `𝔽₂` it is `Hom(C₂, 𝔽₂) = 𝔽₂`.

## Main declarations

* `TauCeti.Comodule.hochschildCochainsBaseChangeEquiv`: the `A`-linear equivalence
  `A ⊗[R] Cⁿ(H, M) ≃ Cⁿ(A ⊗[R] H, A ⊗[R] M)`.
* `TauCeti.Comodule.hochschildCochainsBaseChangeEquiv_baseChange_hochschildCoface`,
  `TauCeti.Comodule.hochschildCochainsBaseChangeEquiv_baseChange_hochschildCodegeneracy` and
  `TauCeti.Comodule.hochschildCochainsBaseChangeEquiv_baseChange_hochschildDifferential`: it
  commutes with the cofaces, the codegeneracies and the differential.
* `TauCeti.Comodule.hochschildComplexBaseChangeIso`: the isomorphism between the extension of
  scalars of the Hochschild complex of `M` and the Hochschild complex of `A ⊗[R] M`.
* `TauCeti.Comodule.hochschildComplexHomologyBaseChangeIso`: flat base change for the cohomology
  of the Hochschild complex.
* `TauCeti.Comodule.exactAt_hochschildComplex_baseChange`: flat extension of scalars preserves
  exactness of the Hochschild complex in a given degree.
* `TauCeti.Comodule.exactAt_hochschildComplex_baseChange_iff`: over a faithfully flat algebra,
  exactness of the Hochschild complex in a given degree can be tested after extension of scalars.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, §4.13 for base change of the
  cohomology along a flat algebra, and §§4.14–4.16 for the Hochschild complex.
* The degreewise comparison and the isomorphism of complexes follow the formalization of the
  same statements for the Chevalley–Eilenberg complex of a Lie module, in
  `TauCeti.Algebra.Lie.Cohomology.BaseChange`.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.Comodule

universe u v w x

variable (R : Type u) (A : Type x) (H : Type v) (M : Type (max v w))
variable [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]

section Cochains

variable [AddCommMonoid H] [Module R H]

/-- Extension of scalars of the Hochschild cochains of `M` is the module of Hochschild cochains
of the extended comodule `A ⊗[R] M` over `A ⊗[R] H`: the `A`-linear equivalence
`A ⊗[R] (M ⊗ H ⊗ ⋯ ⊗ H) ≃ (A ⊗[R] M) ⊗ (A ⊗[R] H) ⊗ ⋯ ⊗ (A ⊗[R] H)` with the tensor products
on the right taken over `A`, which sends `a ⊗ (m ⊗ h₁ ⊗ ⋯ ⊗ hₙ)` to
`(a ⊗ m) ⊗ (1 ⊗ h₁) ⊗ ⋯ ⊗ (1 ⊗ hₙ)`. -/
noncomputable def hochschildCochainsBaseChangeEquiv :
    ∀ n, A ⊗[R] hochschildCochains R H M n ≃ₗ[A]
      hochschildCochains.{x, max x v, w} A (A ⊗[R] H) (A ⊗[R] M) n
  | 0 => LinearEquiv.refl A (A ⊗[R] M)
  | n + 1 =>
    (TensorProduct.AlgebraTensorModule.distribBaseChange R A (hochschildCochains R H M n) H).trans
      (TensorProduct.congr (hochschildCochainsBaseChangeEquiv n) (LinearEquiv.refl A (A ⊗[R] H)))

/-- In degree zero the comparison is the identity of `A ⊗[R] M`. -/
@[simp]
theorem hochschildCochainsBaseChangeEquiv_zero :
    hochschildCochainsBaseChangeEquiv R A H M 0 = LinearEquiv.refl A (A ⊗[R] M) :=
  (rfl)

/-- In degree `n + 1` the comparison sends `a ⊗ (c ⊗ h)` to the image of `a ⊗ c` tensored
with `1 ⊗ h`. -/
@[simp]
theorem hochschildCochainsBaseChangeEquiv_succ_tmul (n : ℕ) (a : A)
    (c : hochschildCochains R H M n) (h : H) :
    hochschildCochainsBaseChangeEquiv R A H M (n + 1) (a ⊗ₜ[R] (c ⊗ₜ[R] h)) =
      hochschildCochainsBaseChangeEquiv R A H M n (a ⊗ₜ[R] c) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] h) := by
  rw [hochschildCochainsBaseChangeEquiv, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply]

/-- The comparison in degree `n + 1` unfolds to the distributivity of extension of scalars over
the last tensor factor, followed by the comparison in degree `n` on the first factor. -/
theorem hochschildCochainsBaseChangeEquiv_succ (n : ℕ) :
    hochschildCochainsBaseChangeEquiv R A H M (n + 1) =
      (TensorProduct.AlgebraTensorModule.distribBaseChange R A
          (hochschildCochains R H M n) H).trans
        (TensorProduct.congr (hochschildCochainsBaseChangeEquiv R A H M n)
          (LinearEquiv.refl A (A ⊗[R] H))) :=
  (rfl)

/-- The inverse of the comparison in degree `n + 1` sends `c ⊗ (b ⊗ h)` to the image, under the
inverse of the distributivity of extension of scalars over the last tensor factor, of the inverse
image of `c` in degree `n` tensored with `b ⊗ h`. -/
@[simp]
theorem hochschildCochainsBaseChangeEquiv_symm_succ_tmul (n : ℕ)
    (c : hochschildCochains.{x, max x v, w} A (A ⊗[R] H) (A ⊗[R] M) n) (b : A) (h : H) :
    (hochschildCochainsBaseChangeEquiv R A H M (n + 1)).symm (c ⊗ₜ[A] (b ⊗ₜ[R] h)) =
      (TensorProduct.AlgebraTensorModule.distribBaseChange R A
          (hochschildCochains R H M n) H).symm
        ((hochschildCochainsBaseChangeEquiv R A H M n).symm c ⊗ₜ[A] (b ⊗ₜ[R] h)) := by
  simp [hochschildCochainsBaseChangeEquiv_succ]

/-- The extension of scalars `ModuleCat.extendScalars` of the module of Hochschild `n`-cochains
of `M` is the module of Hochschild `n`-cochains of the extended comodule `A ⊗[R] M`, through
`hochschildCochainsBaseChangeEquiv`. -/
noncomputable def hochschildCochainsBaseChangeIso (n : ℕ) :
    (ModuleCat.extendScalars (algebraMap R A)).obj (hochschildCochains R H M n) ≅
      hochschildCochains.{x, max x v, w} A (A ⊗[R] H) (A ⊗[R] M) n :=
  ModuleCat.extendScalarsAlgebraMapIso _ ≪≫
    (hochschildCochainsBaseChangeEquiv R A H M n).toModuleIso

open scoped ChangeOfRings in
/-- The comparison `hochschildCochainsBaseChangeIso` sends `a ⊗ c` to the image of `a ⊗ c` under
`hochschildCochainsBaseChangeEquiv`. -/
@[simp]
theorem hochschildCochainsBaseChangeIso_hom_tmul (n : ℕ) (a : A)
    (c : hochschildCochains R H M n) :
    (hochschildCochainsBaseChangeIso R A H M n).hom
        (a ⊗ₜ[R, algebraMap R A] c) =
      hochschildCochainsBaseChangeEquiv R A H M n (a ⊗ₜ[R] c) := by
  rw [← ModuleCat.extendScalarsAlgebraMapIso_hom_tmul (S := A)
    (hochschildCochains R H M n) a c, hochschildCochainsBaseChangeIso, Iso.trans_hom]
  exact ModuleCat.comp_apply _ _ _

/-- The inverse of the comparison `hochschildCochainsBaseChangeIso` is the inverse of
`hochschildCochainsBaseChangeEquiv` followed by the inverse of
`ModuleCat.extendScalarsAlgebraMapIso`. -/
@[simp]
theorem hochschildCochainsBaseChangeIso_inv_apply (n : ℕ)
    (c : hochschildCochains.{x, max x v, w} A (A ⊗[R] H) (A ⊗[R] M) n) :
    (hochschildCochainsBaseChangeIso R A H M n).inv c =
      (ModuleCat.extendScalarsAlgebraMapIso (hochschildCochains R H M n)).inv
        ((hochschildCochainsBaseChangeEquiv R A H M n).symm c) := by
  rw [hochschildCochainsBaseChangeIso, Iso.trans_inv]
  exact ModuleCat.comp_apply _ _ _

/-- The comparison carries a map of cochains tensored with `H` to the corresponding map of
cochains of the extended comodule tensored with `A ⊗[R] H`. -/
private theorem hochschildCochainsBaseChangeEquiv_comp_baseChange_rTensor {m n : ℕ}
    (f : hochschildCochains R H M m →ₗ[R] hochschildCochains R H M n)
    (g : hochschildCochains.{x, max x v, w} A (A ⊗[R] H) (A ⊗[R] M) m →ₗ[A]
      hochschildCochains.{x, max x v, w} A (A ⊗[R] H) (A ⊗[R] M) n)
    (hfg : ∀ c, hochschildCochainsBaseChangeEquiv R A H M n (f.baseChange A c) =
      g (hochschildCochainsBaseChangeEquiv R A H M m c)) :
    (hochschildCochainsBaseChangeEquiv R A H M (n + 1)).toLinearMap ∘ₗ
        (f.rTensor H).baseChange A =
      g.rTensor (A ⊗[R] H) ∘ₗ (hochschildCochainsBaseChangeEquiv R A H M (m + 1)).toLinearMap := by
  -- Compare the two sides after the inverse comparison, on pure tensors over `A`: there the
  -- claim is the naturality of `distribBaseChange` in its first tensor factor.
  refine (LinearEquiv.comp_toLinearMap_symm_eq _ _).1 (TensorProduct.ext' fun x y ↦ ?_)
  have h := TensorProduct.AlgebraTensorModule.distribBaseChange_symm_baseChange_tmul_baseChange
    (A := A) f (LinearMap.id : H →ₗ[R] H) ((hochschildCochainsBaseChangeEquiv R A H M m).symm x) y
  simp [hochschildCochainsBaseChangeEquiv_succ, LinearMap.rTensor_def, ← h, hfg]

variable [Coalgebra R H]

/-- The comparison carries the counit on the last factor `H` to the counit on the last factor
`A ⊗[R] H`. -/
private theorem hochschildCochainsBaseChangeEquiv_comp_baseChange_cofreeCounit (n : ℕ) :
    (hochschildCochainsBaseChangeEquiv R A H M n).toLinearMap ∘ₗ
        (cofreeCounit R H (hochschildCochains R H M n)).baseChange A =
      cofreeCounit A (A ⊗[R] H) (hochschildCochains.{x, max x v, w} A (A ⊗[R] H) (A ⊗[R] M) n) ∘ₗ
        (hochschildCochainsBaseChangeEquiv R A H M (n + 1)).toLinearMap := by
  refine LinearMap.ext_one_tmul_tmul fun c h ↦ ?_
  -- On the right the counit of `h` acts through `A`: move it inside the comparison and onto the
  -- first tensor factor, where the left side has it.
  simp [hochschildCochainsBaseChangeEquiv_succ, TensorProduct.smul_tmul', ← map_smul]

/-- The comparison carries the comultiplication on the last factor `H` to the comultiplication
on the last factor `A ⊗[R] H`. -/
private theorem hochschildCochainsBaseChangeEquiv_comp_baseChange_cofreeCoact (n : ℕ) :
    (hochschildCochainsBaseChangeEquiv R A H M (n + 2)).toLinearMap ∘ₗ
        (cofreeCoact R H (hochschildCochains R H M n)).baseChange A =
      cofreeCoact A (A ⊗[R] H) (hochschildCochains.{x, max x v, w} A (A ⊗[R] H) (A ⊗[R] M) n) ∘ₗ
        (hochschildCochainsBaseChangeEquiv R A H M (n + 1)).toLinearMap := by
  refine LinearMap.ext_one_tmul_tmul fun c h ↦ ?_
  -- Both sides are additive in the comultiplication of `h`: compare them with an arbitrary
  -- tensor `z` of `H ⊗[R] H` in its place, for which pure tensors suffice.
  have key (z : H ⊗[R] H) :
      hochschildCochainsBaseChangeEquiv R A H M (n + 2)
          (1 ⊗ₜ[R] (TensorProduct.assoc R (hochschildCochains R H M n) H H).symm (c ⊗ₜ[R] z)) =
        (TensorProduct.assoc A _ (A ⊗[R] H) (A ⊗[R] H)).symm
          (hochschildCochainsBaseChangeEquiv R A H M n (1 ⊗ₜ[R] c) ⊗ₜ[A]
            TensorProduct.AlgebraTensorModule.distribBaseChange R A H H (1 ⊗ₜ[R] z)) := by
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | tmul h₁ h₂ => simp [hochschildCochainsBaseChangeEquiv_succ]
  calc hochschildCochainsBaseChangeEquiv R A H M (n + 2)
        ((cofreeCoact R H (hochschildCochains R H M n)).baseChange A (1 ⊗ₜ[R] (c ⊗ₜ[R] h)))
    _ = hochschildCochainsBaseChangeEquiv R A H M (n + 2) (1 ⊗ₜ[R]
          (TensorProduct.assoc R (hochschildCochains R H M n) H H).symm
            (c ⊗ₜ[R] Coalgebra.comul h)) := by
      rw [LinearMap.baseChange_tmul, cofreeCoact_tmul]
    _ = (TensorProduct.assoc A _ (A ⊗[R] H) (A ⊗[R] H)).symm
          (hochschildCochainsBaseChangeEquiv R A H M n (1 ⊗ₜ[R] c) ⊗ₜ[A]
            TensorProduct.AlgebraTensorModule.distribBaseChange R A H H
              (1 ⊗ₜ[R] Coalgebra.comul h)) := key (Coalgebra.comul h)
    _ = cofreeCoact A (A ⊗[R] H) (hochschildCochains.{x, max x v, w} A (A ⊗[R] H) (A ⊗[R] M) n)
          (hochschildCochainsBaseChangeEquiv R A H M (n + 1) (1 ⊗ₜ[R] (c ⊗ₜ[R] h))) := by
      -- The comultiplication of `1 ⊗ h` is `distribBaseChange` of `1 ⊗` that of `h`.
      rw [hochschildCochainsBaseChangeEquiv_succ_tmul, cofreeCoact_tmul,
        TauCeti.Coalgebra.baseChange_comul_tmul]

/-- **Extension of scalars commutes with the codegeneracies.** The comparison of cochain modules
carries the extension of scalars of each codegeneracy of `M` to the corresponding codegeneracy of
the extended comodule `A ⊗[R] M`. -/
theorem hochschildCochainsBaseChangeEquiv_baseChange_hochschildCodegeneracy (n : ℕ)
    (i : Fin (n + 1)) (c : A ⊗[R] hochschildCochains R H M (n + 1)) :
    hochschildCochainsBaseChangeEquiv R A H M n
        ((hochschildCodegeneracy R H M n i).baseChange A c) =
      hochschildCodegeneracy.{x, max x v, w} A (A ⊗[R] H) (A ⊗[R] M) n i
        (hochschildCochainsBaseChangeEquiv R A H M (n + 1) c) := by
  induction n with
  | zero =>
    induction i using Fin.lastCases with
    | last =>
      rw [hochschildCodegeneracy_last, hochschildCodegeneracy_last]
      exact LinearMap.congr_fun
        (hochschildCochainsBaseChangeEquiv_comp_baseChange_cofreeCounit R A H M 0) c
    | cast j => exact j.elim0
  | succ n ih =>
    induction i using Fin.lastCases with
    | last =>
      rw [hochschildCodegeneracy_last, hochschildCodegeneracy_last]
      exact LinearMap.congr_fun
        (hochschildCochainsBaseChangeEquiv_comp_baseChange_cofreeCounit R A H M (n + 1)) c
    | cast j =>
      rw [hochschildCodegeneracy_succ_castSucc, hochschildCodegeneracy_succ_castSucc]
      exact LinearMap.congr_fun
        (hochschildCochainsBaseChangeEquiv_comp_baseChange_rTensor R A H M _ _ (ih j)) c

end Cochains

variable [Semiring H] [Bialgebra R H] [Comodule R H M]

attribute [local instance] Comodule.baseChange

/-- The comparison carries the last coface, which appends the unit of `H`, to the last coface
of the extended comodule. -/
private theorem hochschildCochainsBaseChangeEquiv_comp_baseChange_hochschildCoface_last (n : ℕ) :
    (hochschildCochainsBaseChangeEquiv R A H M (n + 1)).toLinearMap ∘ₗ
        (hochschildCoface R H M n (Fin.last (n + 1))).baseChange A =
      hochschildCoface.{x, max x v, w} A (A ⊗[R] H) (A ⊗[R] M) n (Fin.last (n + 1)) ∘ₗ
        (hochschildCochainsBaseChangeEquiv R A H M n).toLinearMap := by
  refine LinearMap.ext fun c ↦ ?_
  simp [hochschildCochainsBaseChangeEquiv_succ, hochschildCoface_last,
    TensorProduct.AlgebraTensorModule.distribBaseChange_baseChange_mk_flip,
    Algebra.TensorProduct.one_def]

/-- **Extension of scalars commutes with the cofaces.** The comparison of cochain modules carries
the extension of scalars of each coface of `M` to the corresponding coface of the extended
comodule `A ⊗[R] M` over the extended bialgebra `A ⊗[R] H`. -/
theorem hochschildCochainsBaseChangeEquiv_baseChange_hochschildCoface (n : ℕ) (i : Fin (n + 2))
    (c : A ⊗[R] hochschildCochains R H M n) :
    hochschildCochainsBaseChangeEquiv R A H M (n + 1)
        ((hochschildCoface R H M n i).baseChange A c) =
      hochschildCoface.{x, max x v, w} A (A ⊗[R] H) (A ⊗[R] M) n i
        (hochschildCochainsBaseChangeEquiv R A H M n c) := by
  induction n with
  | zero =>
    induction i using Fin.lastCases with
    | last =>
      exact LinearMap.congr_fun
        (hochschildCochainsBaseChangeEquiv_comp_baseChange_hochschildCoface_last R A H M 0) c
    | cast i =>
      -- Both cofaces are coactions, and that of `A ⊗[R] M` is `baseChangeCoact`: the scalar
      -- extension of the coaction of `M` followed by `distribBaseChange`, which is the
      -- comparison in degree one.
      rw [hochschildCoface_zero_castSucc, hochschildCoface_zero_castSucc, baseChange_coact]
      simp [hochschildCochainsBaseChangeEquiv_succ, baseChangeCoact_apply]
  | succ n ih =>
    induction i using Fin.lastCases with
    | last =>
      exact LinearMap.congr_fun
        (hochschildCochainsBaseChangeEquiv_comp_baseChange_hochschildCoface_last R A H M (n + 1)) c
    | cast i =>
      induction i using Fin.lastCases with
      | last =>
        rw [hochschildCoface_succ_castSucc_last, hochschildCoface_succ_castSucc_last]
        exact LinearMap.congr_fun
          (hochschildCochainsBaseChangeEquiv_comp_baseChange_cofreeCoact R A H M n) c
      | cast j =>
        rw [hochschildCoface_succ_castSucc_castSucc, hochschildCoface_succ_castSucc_castSucc]
        exact LinearMap.congr_fun (hochschildCochainsBaseChangeEquiv_comp_baseChange_rTensor
          R A H M _ _ (ih j.castSucc)) c

/-- **Extension of scalars commutes with the Hochschild differential.** The comparison of
cochain modules carries the extension of scalars of the Hochschild differential of `M` to the
Hochschild differential of the extended comodule `A ⊗[R] M`. -/
theorem hochschildCochainsBaseChangeEquiv_baseChange_hochschildDifferential (n : ℕ)
    (c : A ⊗[R] hochschildCochains R H M n) :
    hochschildCochainsBaseChangeEquiv R A H M (n + 1)
        ((hochschildDifferential R H M n).baseChange A c) =
      hochschildDifferential.{x, max x v, w} A (A ⊗[R] H) (A ⊗[R] M) n
        (hochschildCochainsBaseChangeEquiv R A H M n c) := by
  -- The differential is the alternating sum of the cofaces, and scalar extension of linear maps
  -- is additive.
  have hd : (hochschildDifferential R H M n).baseChange A =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (hochschildCoface R H M n i).baseChange A := by
    rw [hochschildDifferential_def]
    exact (map_sum (LinearMap.baseChangeHom R A _ _) _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ map_zsmul (LinearMap.baseChangeHom R A _ _) _ _)
  rw [hd, hochschildDifferential_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg _ (hochschildCochainsBaseChangeEquiv_baseChange_hochschildCoface R A H M n i c)

section Complex

/-- The degreewise comparisons `hochschildCochainsBaseChangeIso` commute with the Hochschild
differentials. -/
@[reassoc]
theorem extendScalars_map_hochschildDifferential_comp_hochschildCochainsBaseChangeIso_hom
    (n : ℕ) :
    (ModuleCat.extendScalars (algebraMap R A)).map
          (ModuleCat.ofHom (hochschildDifferential R H M n)) ≫
        (hochschildCochainsBaseChangeIso R A H M (n + 1)).hom =
      (hochschildCochainsBaseChangeIso R A H M n).hom ≫
        ModuleCat.ofHom
          (hochschildDifferential.{x, max x v, w} A (A ⊗[R] H) (A ⊗[R] M) n) := by
  rw [hochschildCochainsBaseChangeIso, hochschildCochainsBaseChangeIso, Iso.trans_hom,
    Iso.trans_hom, Category.assoc, ModuleCat.extendScalarsAlgebraMapIso_hom_naturality_assoc]
  congr 1
  -- Both sides are `ModuleCat.ofHom` of a composite of linear maps.
  rw [LinearEquiv.toModuleIso_hom, LinearEquiv.toModuleIso_hom, ← ModuleCat.ofHom_comp,
    ← ModuleCat.ofHom_comp]
  exact congrArg ModuleCat.ofHom (LinearMap.ext
    (hochschildCochainsBaseChangeEquiv_baseChange_hochschildDifferential R A H M n))

/-- **Extension of scalars of the Hochschild complex.** The extension of scalars of the
Hochschild complex of a comodule `M` over a bialgebra `H` is isomorphic to the Hochschild
complex of the extended comodule `A ⊗[R] M` over the extended bialgebra `A ⊗[R] H`. -/
noncomputable def hochschildComplexBaseChangeIso :
    ((ModuleCat.extendScalars (algebraMap R A)).mapHomologicalComplex _).obj
        (hochschildComplex R H M) ≅
      hochschildComplex.{x, max x v, w} A (A ⊗[R] H) (A ⊗[R] M) :=
  HomologicalComplex.Hom.isoOfComponents (hochschildCochainsBaseChangeIso R A H M)
    (by
      rintro i j (rfl : i + 1 = j)
      simp only [Functor.mapHomologicalComplex_obj_d, hochschildComplex_d]
      exact (extendScalars_map_hochschildDifferential_comp_hochschildCochainsBaseChangeIso_hom
        R A H M i).symm)

/-- In degree `n`, `hochschildComplexBaseChangeIso` is `hochschildCochainsBaseChangeIso`. -/
@[simp]
theorem hochschildComplexBaseChangeIso_hom_f (n : ℕ) :
    (hochschildComplexBaseChangeIso R A H M).hom.f n =
      (hochschildCochainsBaseChangeIso R A H M n).hom :=
  (rfl)

/-- In degree `n`, the inverse of `hochschildComplexBaseChangeIso` is that of
`hochschildCochainsBaseChangeIso`. -/
@[simp]
theorem hochschildComplexBaseChangeIso_inv_f (n : ℕ) :
    (hochschildComplexBaseChangeIso R A H M).inv.f n =
      (hochschildCochainsBaseChangeIso R A H M n).inv :=
  (rfl)

end Complex

section Flat

variable [Module.Flat R A]

/-- **Flat base change for the cohomology of the Hochschild complex.** For a flat `R`-algebra
`A`, the extension of scalars of the cohomology of the Hochschild complex of `M` in degree `n`
is the cohomology in degree `n` of the Hochschild complex of the extended comodule `A ⊗[R] M`
over the extended bialgebra `A ⊗[R] H`. -/
noncomputable def hochschildComplexHomologyBaseChangeIso (n : ℕ) :
    (ModuleCat.extendScalars (algebraMap R A)).obj
        ((hochschildComplex R H M).homology n) ≅
      (hochschildComplex.{x, max x v, w} A (A ⊗[R] H) (A ⊗[R] M)).homology n :=
  (((ModuleCat.extendScalars (algebraMap R A)).mapHomologicalComplexCompHomologyFunctorIso
      (ComplexShape.up ℕ) n).app (hochschildComplex R H M)).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (hochschildComplexBaseChangeIso R A H M)

/-- `hochschildComplexHomologyBaseChangeIso` is the comparison
`CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso` of the homology of a complex
with that of its image under the exact functor `ModuleCat.extendScalars`, followed by the map
induced on cohomology by `hochschildComplexBaseChangeIso`. -/
theorem hochschildComplexHomologyBaseChangeIso_hom (n : ℕ) :
    (hochschildComplexHomologyBaseChangeIso R A H M n).hom =
      ((ModuleCat.extendScalars (algebraMap R A)).mapHomologicalComplexCompHomologyFunctorIso
          (ComplexShape.up ℕ) n).inv.app (hochschildComplex R H M) ≫
        HomologicalComplex.homologyMap (hochschildComplexBaseChangeIso R A H M).hom n :=
  (rfl)

/-- The inverse of `hochschildComplexHomologyBaseChangeIso` is the map induced on cohomology by
the inverse of `hochschildComplexBaseChangeIso`, followed by the comparison
`CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso` of the homology of a complex
with that of its image under the exact functor `ModuleCat.extendScalars`. -/
theorem hochschildComplexHomologyBaseChangeIso_inv (n : ℕ) :
    (hochschildComplexHomologyBaseChangeIso R A H M n).inv =
      HomologicalComplex.homologyMap (hochschildComplexBaseChangeIso R A H M).inv n ≫
        ((ModuleCat.extendScalars (algebraMap R A)).mapHomologicalComplexCompHomologyFunctorIso
          (ComplexShape.up ℕ) n).hom.app (hochschildComplex R H M) :=
  (rfl)

/-- Flat extension of scalars preserves exactness of the Hochschild complex: if the Hochschild
complex of `M` is exact in degree `n` and `A` is a flat `R`-algebra, then the Hochschild complex
of the extended comodule `A ⊗[R] M` over `A ⊗[R] H` is exact in degree `n`. -/
theorem exactAt_hochschildComplex_baseChange {n : ℕ} (h : (hochschildComplex R H M).ExactAt n) :
    (hochschildComplex.{x, max x v, w} A (A ⊗[R] H) (A ⊗[R] M)).ExactAt n :=
  (h.map (ModuleCat.extendScalars (algebraMap R A))).of_iso (hochschildComplexBaseChangeIso R A H M)

end Flat

/-- **Exactness of the Hochschild complex can be tested after faithfully flat extension of
scalars.** For a faithfully flat `R`-algebra `A`, for instance an extension of a field `R`, the
Hochschild complex of the extended comodule `A ⊗[R] M` over `A ⊗[R] H` is exact in degree `n`
if and only if the Hochschild complex of `M` is. -/
theorem exactAt_hochschildComplex_baseChange_iff [Module.FaithfullyFlat R A] (n : ℕ) :
    (hochschildComplex.{x, max x v, w} A (A ⊗[R] H) (A ⊗[R] M)).ExactAt n ↔
      (hochschildComplex R H M).ExactAt n :=
  Iff.trans
    ⟨fun h ↦ h.of_iso (hochschildComplexBaseChangeIso R A H M).symm,
      fun h ↦ h.of_iso (hochschildComplexBaseChangeIso R A H M)⟩
    ((RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance).extendScalars_map_exactAt_iff
      (hochschildComplex R H M) n)

end TauCeti.Comodule
